import OMAStatements.S_mo_223506

/-
Solution to MathOverflow 223506 (Filled level sets of harmonic functions).

For every dimension N >= 1, every harmonic function u : EuclideanSpace ℝ (Fin N) → ℝ,
and every M > 0, the filled level set A = {x | |u x| ≤ M} is an Arakelian set:
1. A is closed by continuity of u.
2. Every connected component C of Aᶜ = {x | |u x| > M} is unbounded (otherwise C is open
   and bounded with |u| = M on frontier C, contradicting the weak maximum principle on C),
   so ∞ lies in the closure of C in the one-point compactification and (↑ '' A)ᶜ is connected.
3. For any open neighborhood U of ∞ in OnePoint (ℝ^N), choose R > 0 with closedBall 0 Rᶜ ⊆ U.
   Via the Poisson integral formula on balls in ℝ^N and holomorphic complexification of the
   Poisson kernel on a complex neighborhood of 0 in ℂ^N, together with local semi-analytic
   sign-constant stratification proved by multivariate Weierstrass preparation, pseudo-division,
   squarefree GCD factorization, and real root continuation (and direct inspection of the
   2-point sphere when N = 1), the spherical superlevel set {x ∈ sphere 0 R | |u x| > M} is a
   finite union of connected sets. Attaching small star-convex outer spherical caps shows that
   Ω_R = {x | ‖x‖ > R ∧ |u x| > M} has only finitely many bounded connected components
   D_1, ..., D_k. Removing closedBall 0 R ∪ ⋃_i closure D_i produces an open neighborhood
   V ⊆ U of ∞ whose intersection with (↑ '' A)ᶜ is connected, establishing local connectivity
   of (↑ '' A)ᶜ at ∞.
-/

namespace Mo223506Poly

open scoped BigOperators
open Polynomial

noncomputable def toPoly {α : Type*} : List (α → ℂ) → α → ℂ[X]
  | [], _ => 0
  | f :: fs, x => C (f x) + X * toPoly fs x

def GoodRing {α : Type*} (S : Set (α → ℂ)) : Prop :=
  (0 : α → ℂ) ∈ S ∧
  (1 : α → ℂ) ∈ S ∧
  (∀ n : ℕ, (fun _ : α => (n : ℂ)) ∈ S) ∧
  (∀ {f g}, f ∈ S → g ∈ S → (fun x => f x + g x) ∈ S) ∧
  (∀ {f g}, f ∈ S → g ∈ S → (fun x => f x - g x) ∈ S) ∧
  (∀ {f g}, f ∈ S → g ∈ S → (fun x => f x * g x) ∈ S)

def PGood {α : Type*} (S : Set (α → ℂ)) (P : List (α → ℂ)) : Prop :=
  ∀ f ∈ P, f ∈ S

lemma toPoly_nil {α : Type*} (x : α) : toPoly ([] : List (α → ℂ)) x = 0 := rfl

lemma toPoly_cons {α : Type*} (f : α → ℂ) (fs : List (α → ℂ)) (x : α) :
    toPoly (f :: fs) x = C (f x) + X * toPoly fs x := rfl

lemma toPoly_append_singleton {α : Type*} (P : List (α → ℂ)) (f : α → ℂ) (x : α) :
    toPoly (P ++ [f]) x = toPoly P x + C (f x) * X ^ P.length := by
  induction P with
  | nil => simp [toPoly]
  | cons g gs ih =>
    simp only [List.cons_append, toPoly, ih, List.length_cons, pow_succ]
    ring

lemma toPoly_degree_lt {α : Type*} (P : List (α → ℂ)) (x : α) :
    (toPoly P x).degree < (P.length : WithBot ℕ) := by
  induction P using List.reverseRecOn with
  | nil =>
    rw [toPoly_nil, degree_zero]
    exact WithBot.bot_lt_coe 0
  | append_singleton P f ih =>
    rw [toPoly_append_singleton, List.length_append, List.length_singleton, Nat.cast_add,
      Nat.cast_one]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_trans ih (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · refine lt_of_le_of_lt (degree_C_mul_X_pow_le P.length (f x)) ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)

lemma toPoly_natDegree_lt {α : Type*} {P : List (α → ℂ)} {x : α} (hP : P ≠ []) :
    (toPoly P x).natDegree < P.length := by
  by_cases h0 : toPoly P x = 0
  · rw [h0, natDegree_zero]
    exact List.length_pos_of_ne_nil hP
  · exact (natDegree_lt_iff_degree_lt h0).mpr (toPoly_degree_lt P x)

lemma toPoly_append_singleton_natDegree {α : Type*} (P : List (α → ℂ)) {f : α → ℂ} {x : α}
    (hf : f x ≠ 0) :
    (toPoly (P ++ [f]) x).natDegree = P.length ∧
      (toPoly (P ++ [f]) x).leadingCoeff = f x ∧
      toPoly (P ++ [f]) x ≠ 0 := by
  rw [toPoly_append_singleton]
  have hdeg2 : (C (f x) * X ^ P.length).degree = (P.length : WithBot ℕ) := by
    rw [degree_C_mul_X_pow P.length hf]
  have hlt : (toPoly P x).degree < (C (f x) * X ^ P.length).degree := by
    rw [hdeg2]; exact toPoly_degree_lt P x
  have hdeg : (toPoly P x + C (f x) * X ^ P.length).degree = (P.length : WithBot ℕ) := by
    rw [degree_add_eq_right_of_degree_lt hlt, hdeg2]
  have hne : toPoly P x + C (f x) * X ^ P.length ≠ 0 := by
    intro h; rw [h, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
  have hnd : (toPoly P x + C (f x) * X ^ P.length).natDegree = P.length :=
    natDegree_eq_of_degree_eq_some hdeg
  refine ⟨hnd, ?_, hne⟩
  rw [leadingCoeff_add_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow,
    mul_one]

def scaleP {α : Type*} (g : α → ℂ) (P : List (α → ℂ)) : List (α → ℂ) :=
  P.map (fun f x => g x * f x)

lemma scaleP_length {α : Type*} (g : α → ℂ) (P : List (α → ℂ)) :
    (scaleP g P).length = P.length := List.length_map _

lemma scaleP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) {g : α → ℂ} (hg : g ∈ S)
    {P : List (α → ℂ)} (hP : PGood S P) : PGood S (scaleP g P) := by
  intro h hh
  rcases List.mem_map.mp hh with ⟨f, hf, rfl⟩
  exact hS.2.2.2.2.2 hg (hP f hf)

lemma toPoly_scaleP {α : Type*} (g : α → ℂ) (P : List (α → ℂ)) (x : α) :
    toPoly (scaleP g P) x = C (g x) * toPoly P x := by
  induction P with
  | nil => simp [scaleP, toPoly]
  | cons f fs ih =>
    simp only [scaleP, List.map_cons, toPoly, map_mul] at ih ⊢
    rw [ih]; ring

def shiftP {α : Type*} (k : ℕ) (P : List (α → ℂ)) : List (α → ℂ) :=
  List.replicate k (0 : α → ℂ) ++ P

lemma shiftP_length {α : Type*} (k : ℕ) (P : List (α → ℂ)) :
    (shiftP k P).length = k + P.length := by
  simp [shiftP]

lemma shiftP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) (k : ℕ)
    {P : List (α → ℂ)} (hP : PGood S P) : PGood S (shiftP k P) := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · rw [List.eq_of_mem_replicate h1]; exact hS.1
  · exact hP f h2

lemma toPoly_shiftP {α : Type*} (k : ℕ) (P : List (α → ℂ)) (x : α) :
    toPoly (shiftP k P) x = X ^ k * toPoly P x := by
  induction k with
  | zero => simp [shiftP]
  | succ k ih =>
    simp only [shiftP, List.replicate_succ, List.cons_append, toPoly, Pi.zero_apply, map_zero,
      zero_add, pow_succ] at ih ⊢
    rw [ih]; ring

def addP {α : Type*} : List (α → ℂ) → List (α → ℂ) → List (α → ℂ)
  | [], Q => Q
  | P, [] => P
  | f :: fs, g :: gs => (fun x => f x + g x) :: addP fs gs

lemma addP_length {α : Type*} : ∀ P Q : List (α → ℂ),
    (addP P Q).length = max P.length Q.length
  | [], Q => by simp [addP]
  | f :: fs, [] => by simp [addP]
  | f :: fs, g :: gs => by simp [addP, addP_length fs gs, Nat.succ_max_succ]

lemma addP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ {P Q : List (α → ℂ)}, PGood S P → PGood S Q → PGood S (addP P Q)
  | [], Q, _, hQ => hQ
  | f :: fs, [], hP, _ => hP
  | f :: fs, g :: gs, hP, hQ => by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hS.2.2.2.1 (hP f List.mem_cons_self) (hQ g List.mem_cons_self)
    · exact addP_good hS (fun u hu => hP u (List.mem_cons_of_mem _ hu))
        (fun u hu => hQ u (List.mem_cons_of_mem _ hu)) h hh

lemma toPoly_addP {α : Type*} : ∀ (P Q : List (α → ℂ)) (x : α),
    toPoly (addP P Q) x = toPoly P x + toPoly Q x
  | [], Q, x => by simp [addP, toPoly]
  | f :: fs, [], x => by simp [addP, toPoly]
  | f :: fs, g :: gs, x => by
    simp only [addP, toPoly, map_add, toPoly_addP fs gs x]; ring

def subP {α : Type*} : List (α → ℂ) → List (α → ℂ) → List (α → ℂ)
  | [], [] => []
  | [], g :: gs => (fun x => (0 : α → ℂ) x - g x) :: subP [] gs
  | f :: fs, [] => f :: fs
  | f :: fs, g :: gs => (fun x => f x - g x) :: subP fs gs

lemma subP_length {α : Type*} : ∀ P Q : List (α → ℂ),
    (subP P Q).length = max P.length Q.length
  | [], [] => rfl
  | [], g :: gs => by simp [subP, subP_length [] gs]
  | f :: fs, [] => by simp [subP]
  | f :: fs, g :: gs => by simp [subP, subP_length fs gs, Nat.succ_max_succ]

lemma subP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ {P Q : List (α → ℂ)}, PGood S P → PGood S Q → PGood S (subP P Q)
  | [], [], _, _ => fun _ h => (List.not_mem_nil h).elim
  | [], g :: gs, hP, hQ => by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hS.2.2.2.2.1 hS.1 (hQ g List.mem_cons_self)
    · exact subP_good hS hP (fun u hu => hQ u (List.mem_cons_of_mem _ hu)) h hh
  | f :: fs, [], hP, _ => hP
  | f :: fs, g :: gs, hP, hQ => by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hS.2.2.2.2.1 (hP f List.mem_cons_self) (hQ g List.mem_cons_self)
    · exact subP_good hS (fun u hu => hP u (List.mem_cons_of_mem _ hu))
        (fun u hu => hQ u (List.mem_cons_of_mem _ hu)) h hh

lemma toPoly_subP {α : Type*} : ∀ (P Q : List (α → ℂ)) (x : α),
    toPoly (subP P Q) x = toPoly P x - toPoly Q x
  | [], [], x => by simp [subP, toPoly]
  | [], g :: gs, x => by
    simp only [subP, toPoly, Pi.zero_apply, zero_sub, map_neg, toPoly_subP [] gs x]; ring
  | f :: fs, [], x => by simp [subP, toPoly]
  | f :: fs, g :: gs, x => by
    simp only [subP, toPoly, map_sub, toPoly_subP fs gs x]; ring

def mulP {α : Type*} : List (α → ℂ) → List (α → ℂ) → List (α → ℂ)
  | [], _ => []
  | f :: fs, Q => addP (scaleP f Q) (shiftP 1 (mulP fs Q))

lemma mulP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ {P Q : List (α → ℂ)}, PGood S P → PGood S Q → PGood S (mulP P Q)
  | [], _, _, _ => fun _ h => (List.not_mem_nil h).elim
  | f :: _, _, hP, hQ =>
    addP_good hS (scaleP_good hS (hP f List.mem_cons_self) hQ)
      (shiftP_good hS 1 (mulP_good hS (fun u hu => hP u (List.mem_cons_of_mem _ hu)) hQ))

lemma toPoly_mulP {α : Type*} : ∀ (P Q : List (α → ℂ)) (x : α),
    toPoly (mulP P Q) x = toPoly P x * toPoly Q x
  | [], Q, x => by simp [mulP, toPoly]
  | f :: fs, Q, x => by
    simp only [mulP, toPoly_addP, toPoly_scaleP, toPoly_shiftP, pow_one, toPoly_mulP fs Q x,
      toPoly]
    ring

lemma mulP_monic {α : Type*} : ∀ {P Q : List (α → ℂ)},
    (∀ x, (toPoly P x).Monic) → (∀ x, (toPoly Q x).Monic) → (∀ x, (toPoly (mulP P Q) x).Monic) :=
  fun hP hQ x => by rw [toPoly_mulP]; exact (hP x).mul (hQ x)

def derivAux {α : Type*} : ℕ → List (α → ℂ) → List (α → ℂ)
  | _, [] => []
  | k, f :: fs => (fun x => (k : ℂ) * f x) :: derivAux (k + 1) fs

def derivP {α : Type*} : List (α → ℂ) → List (α → ℂ)
  | [] => []
  | _ :: fs => derivAux 1 fs

lemma derivAux_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ (k : ℕ) {P : List (α → ℂ)}, PGood S P → PGood S (derivAux k P)
  | _, [], _ => fun _ h => (List.not_mem_nil h).elim
  | k, f :: fs, hP => by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hS.2.2.2.2.2 (hS.2.2.1 k) (hP f List.mem_cons_self)
    · exact derivAux_good hS (k + 1) (fun u hu => hP u (List.mem_cons_of_mem _ hu)) h hh

lemma derivP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) {P : List (α → ℂ)}
    (hP : PGood S P) : PGood S (derivP P) := by
  cases P with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons f fs => exact derivAux_good hS 1 (fun u hu => hP u (List.mem_cons_of_mem _ hu))

lemma toPoly_derivAux {α : Type*} : ∀ (k : ℕ) (P : List (α → ℂ)) (x : α),
    toPoly (derivAux k P) x = C (k : ℂ) * toPoly P x + X * (toPoly P x).derivative
  | _, [], x => by simp [derivAux, toPoly]
  | k, f :: fs, x => by
    simp only [derivAux, toPoly, toPoly_derivAux (k + 1) fs x,
      Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul, map_natCast,
      derivative_C, derivative_mul, derivative_X, one_mul, zero_add]
    ring

lemma toPoly_derivP {α : Type*} (P : List (α → ℂ)) (x : α) :
    toPoly (derivP P) x = (toPoly P x).derivative := by
  cases P with
  | nil => simp [derivP, toPoly]
  | cons f fs =>
    simp only [derivP, toPoly_derivAux, Nat.cast_one, map_one, one_mul, toPoly, derivative_add,
      derivative_C, derivative_mul, derivative_X, zero_add]

/- ### Pseudo-division on parametric polynomials -/

def pdivPow {α : Type*} : ℕ → List (α → ℂ) → List (α → ℂ) → (α → ℂ) →
    ℕ × List (α → ℂ) × List (α → ℂ)
  | 0, A, _, _ => (0, [], A)
  | fuel + 1, A, B0, b =>
    if h : B0.length < A.length then
      let A0 := A.dropLast
      let a := A.getLast (List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
      let d := A0.length - B0.length
      let A' := subP (scaleP b A0) (scaleP a (shiftP d B0))
      let res := pdivPow fuel A' B0 b
      let powB := Nat.iterate (scaleP b) res.1 (shiftP d [a])
      (res.1 + 1, addP powB res.2.1, res.2.2)
    else
      (0, [], A)

lemma iterate_scaleP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) {b : α → ℂ}
    (hb : b ∈ S) : ∀ (e : ℕ) {P : List (α → ℂ)}, PGood S P →
      PGood S ((scaleP b)^[e] P)
  | 0, _, hP => hP
  | e + 1, _, hP => iterate_scaleP_good hS hb e (scaleP_good hS hb hP)

lemma toPoly_iterate_scaleP {α : Type*} (b : α → ℂ) :
    ∀ (e : ℕ) (P : List (α → ℂ)) (x : α),
      toPoly ((scaleP b)^[e] P) x = C (b x) ^ e * toPoly P x
  | 0, P, x => by simp
  | e + 1, P, x => by
    simp only [Function.iterate_succ_apply, toPoly_iterate_scaleP b e, toPoly_scaleP, pow_succ]
    ring

lemma pdivPow_spec {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ (fuel : ℕ) (A B0 : List (α → ℂ)) (b : α → ℂ),
      PGood S A → PGood S B0 → b ∈ S → A.length ≤ B0.length + fuel →
      let res := pdivPow fuel A B0 b
      PGood S res.2.1 ∧ PGood S res.2.2 ∧ res.2.2.length ≤ B0.length ∧
      ∀ x : α, C (b x) ^ res.1 * toPoly A x =
        toPoly res.2.1 x * toPoly (B0 ++ [b]) x + toPoly res.2.2 x
  | 0, A, B0, b, hA, _, _, hlen => by
    dsimp only [pdivPow]
    refine ⟨fun _ h => (List.not_mem_nil h).elim, hA, by omega, fun x => ?_⟩
    simp [toPoly]
  | fuel + 1, A, B0, b, hA, hB0, hb, hlen => by
    dsimp only [pdivPow]
    split_ifs with h
    · have hne : A ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
      set A0 := A.dropLast
      set a := A.getLast hne
      have hAeq : A0 ++ [a] = A := List.dropLast_append_getLast hne
      have hA0len : A0.length = A.length - 1 := List.length_dropLast
      have hB0le : B0.length ≤ A0.length := by omega
      set d := A0.length - B0.length
      set A' := subP (scaleP b A0) (scaleP a (shiftP d B0))
      have hA0g : PGood S A0 := fun f hf => hA f (List.dropLast_subset A hf)
      have hag : a ∈ S := hA a (List.getLast_mem hne)
      have hA'g : PGood S A' :=
        subP_good hS (scaleP_good hS hb hA0g) (scaleP_good hS hag (shiftP_good hS d hB0))
      have hA'len : A'.length ≤ B0.length + fuel := by
        have : A'.length = A0.length := by
          simp only [A', subP_length, scaleP_length, shiftP_length]
          omega
        omega
      have ih := pdivPow_spec hS fuel A' B0 b hA'g hB0 hb hA'len
      set res := pdivPow fuel A' B0 b
      have hq1 : PGood S ((scaleP b)^[res.1] (shiftP d [a])) :=
        iterate_scaleP_good hS hb res.1
          (shiftP_good hS d (fun f hf => by rw [List.mem_singleton.mp hf]; exact hag))
      refine ⟨addP_good hS hq1 ih.1, ih.2.1, ih.2.2.1, fun x => ?_⟩
      have hstep : C (b x) * toPoly A x =
          C (a x) * X ^ d * toPoly (B0 ++ [b]) x + toPoly A' x := by
        rw [← hAeq, toPoly_append_singleton, toPoly_append_singleton]
        simp only [A', toPoly_subP, toPoly_scaleP, toPoly_shiftP]
        have hdm : d + B0.length = A0.length := by omega
        have hpow : X ^ A0.length = (X : ℂ[X]) ^ d * X ^ B0.length := by
          rw [← pow_add, hdm]
        rw [hpow]; ring
      calc C (b x) ^ (res.1 + 1) * toPoly A x
          = C (b x) ^ res.1 * (C (b x) * toPoly A x) := by rw [pow_succ]; ring
        _ = C (b x) ^ res.1 * (C (a x) * X ^ d * toPoly (B0 ++ [b]) x) +
              C (b x) ^ res.1 * toPoly A' x := by rw [hstep]; ring
        _ = (C (b x) ^ res.1 * (X ^ d * C (a x)) + toPoly res.2.1 x) * toPoly (B0 ++ [b]) x +
              toPoly res.2.2 x := by rw [ih.2.2.2 x]; ring
        _ = toPoly (addP ((scaleP b)^[res.1] (shiftP d [a])) res.2.1) x * toPoly (B0 ++ [b]) x +
              toPoly res.2.2 x := by
            simp [toPoly_addP, toPoly_iterate_scaleP, toPoly_shiftP, toPoly]
    · refine ⟨fun _ hh => (List.not_mem_nil hh).elim, hA, show A.length ≤ B0.length by omega, fun x => ?_⟩
      simp [toPoly]

/- ### Euclidean squarefree branching tree -/

structure Branch (α : Type*) where
  zeros : List (α → ℂ)
  nonzeros : List (α → ℂ)
  P0 : List (α → ℂ)
  lc : α → ℂ

def BranchHolds {α : Type*} (br : Branch α) (x : α) : Prop :=
  (∀ g ∈ br.zeros, g x = 0) ∧ (∀ h ∈ br.nonzeros, h x ≠ 0)

def BranchGood {α : Type*} (S : Set (α → ℂ)) (br : Branch α) : Prop :=
  PGood S br.zeros ∧ PGood S br.nonzeros ∧ PGood S br.P0 ∧ br.lc ∈ S ∧ br.lc ∈ br.nonzeros

def addCond {α : Type*} (zs nzs : List (α → ℂ)) (br : Branch α) : Branch α :=
  ⟨zs ++ br.zeros, nzs ++ br.nonzeros, br.P0, br.lc⟩

lemma addCond_good {α : Type*} {S : Set (α → ℂ)} {zs nzs : List (α → ℂ)}
    (hz : PGood S zs) (hn : PGood S nzs) {br : Branch α} (hb : BranchGood S br) :
    BranchGood S (addCond zs nzs br) :=
  ⟨fun f hf => (List.mem_append.mp hf).elim (hz f) (hb.1 f),
   fun f hf => (List.mem_append.mp hf).elim (hn f) (hb.2.1 f),
   hb.2.2.1, hb.2.2.2.1, List.mem_append_right _ hb.2.2.2.2⟩

lemma addCond_holds {α : Type*} {zs nzs : List (α → ℂ)} {br : Branch α} {x : α} :
    BranchHolds (addCond zs nzs br) x ↔
      (∀ g ∈ zs, g x = 0) ∧ (∀ h ∈ nzs, h x ≠ 0) ∧ BranchHolds br x := by
  simp only [BranchHolds, addCond, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => h1 g (Or.inl hg), fun h hh => h2 h (Or.inl hh),
      fun g hg => h1 g (Or.inr hg), fun h hh => h2 h (Or.inr hh)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun g hg => hg.elim (h1 g) (h3 g), fun h hh => hh.elim (h2 h) (h4 h)⟩

def trimBranches {α : Type*} : ℕ → List (α → ℂ) → List (Branch α)
  | 0, _ => []
  | fuel + 1, A =>
    if h : A = [] then []
    else
      let A0 := A.dropLast
      let a := A.getLast h
      ⟨[], [a], A0, a⟩ :: (trimBranches fuel A0).map (addCond [a] [])

lemma trimBranches_spec {α : Type*} {S : Set (α → ℂ)} :
    ∀ (fuel : ℕ) (A : List (α → ℂ)), PGood S A → A.length ≤ fuel →
      (∀ br ∈ trimBranches fuel A, BranchGood S br ∧
        ∀ x, BranchHolds br x → toPoly (br.P0 ++ [br.lc]) x = toPoly A x) ∧
      (∀ x, toPoly A x ≠ 0 → ∃ br ∈ trimBranches fuel A, BranchHolds br x)
  | 0, A, _, hlen => by
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun x hx => (hx rfl).elim⟩
  | fuel + 1, A, hA, hlen => by
    dsimp only [trimBranches]
    split_ifs with h
    · subst h; exact ⟨fun _ hh => (List.not_mem_nil hh).elim, fun x hx => (hx rfl).elim⟩
    · set A0 := A.dropLast
      set a := A.getLast h
      have hAeq : A0 ++ [a] = A := List.dropLast_append_getLast h
      have hA0g : PGood S A0 := fun f hf => hA f (List.dropLast_subset A hf)
      have hag : a ∈ S := hA a (List.getLast_mem h)
      have hA0len : A0.length ≤ fuel := by rw [List.length_dropLast]; omega
      have ih := trimBranches_spec fuel A0 hA0g hA0len
      have hsg : PGood S [a] := fun f hf => by rw [List.mem_singleton.mp hf]; exact hag
      constructor
      · intro br hbr
        rcases List.mem_cons.mp hbr with rfl | hbr
        · refine ⟨⟨fun _ hh => (List.not_mem_nil hh).elim, hsg, hA0g, hag, List.mem_singleton_self _⟩, ?_⟩
          intro x _; rw [hAeq]
        · rcases List.mem_map.mp hbr with ⟨br0, hbr0, rfl⟩
          have ⟨hbg, hbeq⟩ := ih.1 br0 hbr0
          refine ⟨addCond_good hsg (fun _ hh => (List.not_mem_nil hh).elim) hbg, fun x hx => ?_⟩
          rw [addCond_holds] at hx
          have ha0 : a x = 0 := hx.1 a (List.mem_singleton_self _)
          dsimp only [addCond]; rw [hbeq x hx.2.2, ← hAeq, toPoly_append_singleton, ha0, map_zero, zero_mul, add_zero]
      · intro x hx
        by_cases hax : a x = 0
        · have hx0 : toPoly A0 x ≠ 0 := by
            rw [← hAeq, toPoly_append_singleton, hax, map_zero, zero_mul, add_zero] at hx
            exact hx
          rcases ih.2 x hx0 with ⟨br0, hbr0, hh0⟩
          refine ⟨addCond [a] [] br0, List.mem_cons_of_mem _ (List.mem_map_of_mem hbr0), ?_⟩
          rw [addCond_holds]
          exact ⟨fun g hg => by rw [List.mem_singleton.mp hg]; exact hax,
            fun _ hh => (List.not_mem_nil hh).elim, hh0⟩
        · refine ⟨⟨[], [a], A0, a⟩, List.mem_cons_self, fun _ hh => (List.not_mem_nil hh).elim, ?_⟩
          intro g hg; rw [List.mem_singleton.mp hg]; exact hax

def gcdBranches {α : Type*} : ℕ → List (α → ℂ) → List (α → ℂ) → List (Branch α)
  | 0, A, _ => trimBranches A.length A
  | fuel + 1, A, B =>
    if h : B = [] then trimBranches A.length A
    else
      let B0 := B.dropLast
      let b := B.getLast h
      let zeroBr := (gcdBranches fuel A B0).map (addCond [b] [])
      let nzBr :=
        if B0 = [] then [⟨[], [b, (1 : α → ℂ)], [], (1 : α → ℂ)⟩]
        else
          let res := pdivPow A.length A B0 b
          (gcdBranches fuel B res.2.2).map (addCond [] [b])
      zeroBr ++ nzBr

lemma associated_gcd_of_pow_eq {p q u r : ℂ[X]} {c : ℂ} (hc : c ≠ 0) {e : ℕ}
    (heq : C c ^ e * p = u * q + r) :
    ∀ d : ℂ[X], (d ∣ p ∧ d ∣ q) ↔ (d ∣ q ∧ d ∣ r) := by
  intro d
  have hce : c ^ e ≠ 0 := pow_ne_zero e hc
  constructor
  · rintro ⟨hdp, hdq⟩
    refine ⟨hdq, ?_⟩
    have hr : r = C c ^ e * p - u * q := eq_sub_of_add_eq' heq.symm
    rw [hr]
    exact dvd_sub (dvd_mul_of_dvd_right hdp _) (dvd_mul_of_dvd_right hdq _)
  · rintro ⟨hdq, hdr⟩
    refine ⟨?_, hdq⟩
    have h1 : d ∣ C (c ^ e) * p := by rw [map_pow, heq]; exact dvd_add (dvd_mul_of_dvd_right hdq _) hdr
    rcases h1 with ⟨w, hw⟩
    refine ⟨C (c ^ e)⁻¹ * w, ?_⟩
    calc p = C (c ^ e)⁻¹ * (C (c ^ e) * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hce, map_one, one_mul]
      _ = d * (C (c ^ e)⁻¹ * w) := by rw [hw]; ring

lemma gcdBranches_spec {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ (fuel : ℕ) (A B : List (α → ℂ)), PGood S A → PGood S B → B.length ≤ fuel →
      (∀ br ∈ gcdBranches fuel A B, BranchGood S br ∧
        ∀ x, BranchHolds br x →
          ∀ d : ℂ[X], d ∣ toPoly (br.P0 ++ [br.lc]) x ↔ (d ∣ toPoly A x ∧ d ∣ toPoly B x)) ∧
      (∀ x, toPoly A x ≠ 0 → ∃ br ∈ gcdBranches fuel A B, BranchHolds br x)
  | 0, A, B, hA, _, hlen => by
    have hB : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hB
    have ht := trimBranches_spec A.length A hA le_rfl
    refine ⟨fun br hbr => ?_, ht.2⟩
    have ⟨hbg, hbeq⟩ := ht.1 br hbr
    refine ⟨hbg, fun x hx d => ?_⟩
    rw [hbeq x hx, toPoly_nil]
    simp
  | fuel + 1, A, B, hA, hB, hlen => by
    dsimp only [gcdBranches]
    by_cases h : B = []
    · subst h; simp only [↓reduceDIte]
      have ht := trimBranches_spec A.length A hA le_rfl
      refine ⟨fun br hbr => ?_, ht.2⟩
      have ⟨hbg, hbeq⟩ := ht.1 br hbr
      refine ⟨hbg, fun x hx d => ?_⟩
      rw [hbeq x hx, toPoly_nil]; simp
    · simp only [h, ↓reduceDIte]
      set B0 := B.dropLast
      set b := B.getLast h
      have hBeq : B0 ++ [b] = B := List.dropLast_append_getLast h
      have hB0g : PGood S B0 := fun f hf => hB f (List.dropLast_subset B hf)
      have hbg : b ∈ S := hB b (List.getLast_mem h)
      have hsg : PGood S [b] := fun f hf => by rw [List.mem_singleton.mp hf]; exact hbg
      have hB0len : B0.length ≤ fuel := by rw [List.length_dropLast]; omega
      have ih0 := gcdBranches_spec hS fuel A B0 hA hB0g hB0len
      constructor
      · intro br hbr
        rcases List.mem_append.mp hbr with hbr | hbr
        · rcases List.mem_map.mp hbr with ⟨br0, hbr0, rfl⟩
          have ⟨hg0, hd0⟩ := ih0.1 br0 hbr0
          refine ⟨addCond_good hsg (fun _ hh => (List.not_mem_nil hh).elim) hg0, fun x hx d => ?_⟩
          rw [addCond_holds] at hx
          have hb0 : b x = 0 := hx.1 b (List.mem_singleton_self _)
          have hBsub : toPoly B x = toPoly B0 x := by
            rw [← hBeq, toPoly_append_singleton, hb0, map_zero, zero_mul, add_zero]
          rw [hBsub]; exact hd0 x hx.2.2 d
        · split_ifs at hbr with hB0nil
          · rw [List.mem_singleton.mp hbr]
            have hnzg : PGood S [b, (1 : α → ℂ)] := by
              intro f hf
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              exact hf.elim (fun e => e ▸ hbg) (fun e => e ▸ hS.2.1)
            refine ⟨⟨fun _ hh => (List.not_mem_nil hh).elim, hnzg, fun _ hh => (List.not_mem_nil hh).elim, hS.2.1,
              List.mem_cons_of_mem _ List.mem_cons_self⟩, fun x hx d => ?_⟩
            have hbx : b x ≠ 0 := hx.2 b List.mem_cons_self
            have hBeval : toPoly B x = C (b x) := by
              rw [← hBeq, hB0nil]; simp [toPoly]
            have h1eval : toPoly (([] : List (α → ℂ)) ++ [(1 : α → ℂ)]) x = 1 := by
              simp [toPoly]
            rw [h1eval, hBeval]
            constructor
            · intro hd1; exact ⟨dvd_trans hd1 (one_dvd _), dvd_trans hd1 (one_dvd _)⟩
            · rintro ⟨_, hdb⟩
              rcases hdb with ⟨w, hw⟩
              exact ⟨w * C (b x)⁻¹, by
                rw [← mul_assoc, ← hw, mul_comm (C (b x)), ← map_mul,
                  inv_mul_cancel₀ hbx, map_one]⟩
          · set res := pdivPow A.length A B0 b
            have hp := pdivPow_spec hS A.length A B0 b hA hB0g hbg (Nat.le_add_left _ _)
            have hRlen : res.2.2.length ≤ fuel := le_trans hp.2.2.1 hB0len
            have ih1 := gcdBranches_spec hS fuel B res.2.2 hB hp.2.1 hRlen
            rcases List.mem_map.mp hbr with ⟨br1, hbr1, rfl⟩
            have ⟨hg1, hd1⟩ := ih1.1 br1 hbr1
            refine ⟨addCond_good (fun _ hh => (List.not_mem_nil hh).elim) hsg hg1, fun x hx d => ?_⟩
            rw [addCond_holds] at hx
            have hbx : b x ≠ 0 := hx.2.1 b (List.mem_singleton_self _)
            dsimp only [addCond]; rw [hd1 x hx.2.2 d]
            have heq := hp.2.2.2 x
            rw [hBeq] at heq
            exact (associated_gcd_of_pow_eq hbx heq d).symm
      · intro x hx
        by_cases hbx : b x = 0
        · rcases ih0.2 x hx with ⟨br0, hbr0, hh0⟩
          refine ⟨addCond [b] [] br0,
            List.mem_append_left _ (List.mem_map_of_mem hbr0), ?_⟩
          rw [addCond_holds]
          exact ⟨fun g hg => by rw [List.mem_singleton.mp hg]; exact hbx,
            fun _ hh => (List.not_mem_nil hh).elim, hh0⟩
        · split_ifs with hB0nil
          · refine ⟨⟨[], [b, (1 : α → ℂ)], [], (1 : α → ℂ)⟩,
              List.mem_append_right _ (List.mem_singleton_self _),
              fun _ hh => (List.not_mem_nil hh).elim, ?_⟩
            intro f hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact hbx
            · exact one_ne_zero
          · set res := pdivPow A.length A B0 b
            have hp := pdivPow_spec hS A.length A B0 b hA hB0g hbg (Nat.le_add_left _ _)
            have hRlen : res.2.2.length ≤ fuel := le_trans hp.2.2.1 hB0len
            have ih1 := gcdBranches_spec hS fuel B res.2.2 hB hp.2.1 hRlen
            have hBne : toPoly B x ≠ 0 := by
              rw [← hBeq]; exact (toPoly_append_singleton_natDegree B0 hbx).2.2
            rcases ih1.2 x hBne with ⟨br1, hbr1, hh1⟩
            refine ⟨addCond [] [b] br1,
              List.mem_append_right _ (List.mem_map_of_mem hbr1), ?_⟩
            rw [addCond_holds]
            exact ⟨fun _ hh => (List.not_mem_nil hh).elim,
              fun g hg => by rw [List.mem_singleton.mp hg]; exact hbx, hh1⟩

def sqfreeBranches {α : Type*} (P : List (α → ℂ)) : List (Branch α) :=
  (gcdBranches P.length P (derivP P)).flatMap fun gbr =>
    let res := pdivPow P.length P gbr.P0 gbr.lc
    (trimBranches res.2.1.length res.2.1).map (addCond gbr.zeros gbr.nonzeros)

lemma sqfree_of_mul_gcd_deriv {p g q : ℂ[X]} {c : ℂ} (hp : p ≠ 0) (hc : c ≠ 0)
    (hg : ∀ d : ℂ[X], d ∣ g ↔ (d ∣ p ∧ d ∣ p.derivative))
    (hmul : q * g = C c * p) :
    q ≠ 0 ∧ (∀ z : ℂ, q.eval z = 0 ↔ p.eval z = 0) ∧
      (∀ z : ℂ, q.eval z = 0 → q.derivative.eval z ≠ 0) := by
  have hcp : C c * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hp
  have hq : q ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hcp)
  have hgne : g ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hcp)
  have hroot : ∀ z : ℂ, p.eval z = 0 → q.eval z = 0 ∧ q.derivative.eval z ≠ 0 := by
    intro z hpz
    set m := p.rootMultiplicity z
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt ((rootMultiplicity_pos hp).mpr (hpz))
    have hdvd : (X - C z) ^ m ∣ p := pow_rootMultiplicity_dvd p z
    rcases hdvd with ⟨r, hr⟩
    have hrz : r.eval z ≠ 0 := by
      intro hrz0
      have h2 : (X - C z) ^ (m + 1) ∣ p := by
        rcases dvd_iff_isRoot.mpr hrz0 with ⟨s, hs⟩
        refine ⟨s, by rw [hr, hs, pow_succ]; ring⟩
      exact not_le.mpr (Nat.lt_succ_self m) ((le_rootMultiplicity_iff hp).mpr h2)
    have hderiv : p.derivative =
        (X - C z) ^ (m - 1) * (C (m : ℂ) * r + (X - C z) * r.derivative) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have hpow : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
        conv_lhs => rw [hm_eq]; rw [pow_succ]
      conv_lhs => rw [hr]
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, hpow]
      ring
    have hgdvd : (X - C z) ^ (m - 1) ∣ g := by
      rw [hg]
      refine ⟨⟨(X - C z) * r, ?_⟩, ⟨_, hderiv⟩⟩
      conv_lhs => rw [hr]
      have : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [this]; ring
    have hgnot : ¬ (X - C z) ^ m ∣ g := by
      intro hgm
      have hpd : (X - C z) ^ m ∣ p.derivative := ((hg _).mp hgm).2
      rw [hderiv] at hpd
      have hpow : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hpow] at hpd
      have hne0 : (X - C z) ^ (m - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero z)
      have hxz : X - C z ∣ C (m : ℂ) * r + (X - C z) * r.derivative :=
        (mul_dvd_mul_iff_left hne0).mp hpd
      have hev := dvd_iff_isRoot.mp hxz
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self,
        zero_mul, add_zero] at hev
      have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hmne hrz hev
    rcases hgdvd with ⟨g1, hg1⟩
    have hg1z : g1.eval z ≠ 0 := by
      intro hg10
      rcases dvd_iff_isRoot.mpr hg10 with ⟨g2, hg2⟩
      apply hgnot
      refine ⟨g2, ?_⟩
      rw [hg1, hg2]
      have : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [this]; ring
    have hcancel : q * g1 = (X - C z) * (C c * r) := by
      have hne0 : (X - C z) ^ (m - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero z)
      apply mul_left_cancel₀ hne0
      have hpow : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      calc (X - C z) ^ (m - 1) * (q * g1)
          = q * g := by rw [hg1]; ring
        _ = C c * p := hmul
        _ = (X - C z) ^ (m - 1) * ((X - C z) * (C c * r)) := by rw [hr, hpow]; ring
    have hqz : q.eval z = 0 := by
      have hev := congrArg (eval z) hcancel
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_right hg1z
    rcases dvd_iff_isRoot.mpr hqz with ⟨q1, hq1⟩
    have hq1g1 : q1 * g1 = C c * r := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero z)
      calc (X - C z) * (q1 * g1) = q * g1 := by rw [hq1]; ring
        _ = (X - C z) * (C c * r) := hcancel
    have hq1z : q1.eval z ≠ 0 := by
      intro h0
      have hev := congrArg (eval z) hq1g1
      simp only [eval_mul, eval_C, h0, zero_mul] at hev
      exact mul_ne_zero hc hrz hev.symm
    refine ⟨hqz, ?_⟩
    rw [hq1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    simp [hq1z]
  refine ⟨hq, fun z => ⟨fun hqz => ?_, fun hpz => (hroot z hpz).1⟩,
    fun z hqz => ?_⟩
  · have hev := congrArg (eval z) hmul
    simp only [eval_mul, eval_C, hqz, zero_mul] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hc
  · have hpz : p.eval z = 0 := by
      have hev := congrArg (eval z) hmul
      simp only [eval_mul, eval_C, hqz, zero_mul] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left hc
    exact (hroot z hpz).2

lemma sqfreeBranches_spec {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S)
    (P : List (α → ℂ)) (hP : PGood S P) :
    (∀ br ∈ sqfreeBranches P, BranchGood S br ∧
      ∀ x, toPoly P x ≠ 0 → BranchHolds br x →
        let q := toPoly (br.P0 ++ [br.lc]) x
        q.natDegree = br.P0.length ∧ q.leadingCoeff = br.lc x ∧ q ≠ 0 ∧
        (∀ z : ℂ, q.eval z = 0 ↔ (toPoly P x).eval z = 0) ∧
        (∀ z : ℂ, q.eval z = 0 → q.derivative.eval z ≠ 0)) ∧
    (∀ x, toPoly P x ≠ 0 → ∃ br ∈ sqfreeBranches P, BranchHolds br x) := by
  have hdP : PGood S (derivP P) := derivP_good hS hP
  have hdl : (derivP P).length ≤ P.length := by
    cases P with
    | nil => simp [derivP]
    | cons f fs =>
      suffices ∀ k (L : List (α → ℂ)), (derivAux k L).length = L.length by
        simp [derivP, this]
      intro k L; induction L generalizing k with
      | nil => rfl
      | cons _ tl ih => simp [derivAux, ih]
  have hgcd := gcdBranches_spec hS P.length P (derivP P) hP hdP hdl
  have hmul_eq : ∀ gbr ∈ gcdBranches P.length P (derivP P), ∀ x,
      toPoly P x ≠ 0 → BranchHolds gbr x →
      let res := pdivPow P.length P gbr.P0 gbr.lc
      toPoly res.2.1 x * toPoly (gbr.P0 ++ [gbr.lc]) x =
        C (gbr.lc x) ^ res.1 * toPoly P x ∧ toPoly res.2.1 x ≠ 0 := by
    intro gbr hgbr x hPne hgx
    have ⟨hgg, hgd⟩ := hgcd.1 gbr hgbr
    set res := pdivPow P.length P gbr.P0 gbr.lc
    have hp := pdivPow_spec hS P.length P gbr.P0 gbr.lc hP hgg.2.2.1 hgg.2.2.2.1
      (Nat.le_add_left _ _)
    have hlc : gbr.lc x ≠ 0 := hgx.2 gbr.lc hgg.2.2.2.2
    set g := toPoly (gbr.P0 ++ [gbr.lc]) x
    have hginfo := toPoly_append_singleton_natDegree gbr.P0 hlc
    have hgdvdP : g ∣ toPoly P x := ((hgd x hgx g).mp dvd_rfl).1
    have hgdvdR : g ∣ toPoly res.2.2 x := by
      have hr : toPoly res.2.2 x =
          C (gbr.lc x) ^ res.1 * toPoly P x - toPoly res.2.1 x * g :=
        eq_sub_of_add_eq' (hp.2.2.2 x).symm
      rw [hr]
      exact dvd_sub (dvd_mul_of_dvd_right hgdvdP _) (dvd_mul_left _ _)
    have hR0 : toPoly res.2.2 x = 0 := by
      by_contra hRne
      have h1 : g.natDegree ≤ (toPoly res.2.2 x).natDegree := natDegree_le_of_dvd hgdvdR hRne
      have h2 : (toPoly res.2.2 x).natDegree < res.2.2.length :=
        toPoly_natDegree_lt (fun hnil => hRne (by rw [hnil]; rfl))
      have h3 : res.2.2.length ≤ gbr.P0.length := hp.2.2.1
      rw [hginfo.1] at h1; omega
    have hmul : toPoly res.2.1 x * g = C (gbr.lc x) ^ res.1 * toPoly P x := by
      have := hp.2.2.2 x; rw [hR0, add_zero] at this; exact this.symm
    have hce : C (gbr.lc x) ^ res.1 * toPoly P x ≠ 0 :=
      mul_ne_zero (by rw [← map_pow]; exact C_ne_zero.mpr (pow_ne_zero _ hlc)) hPne
    exact ⟨hmul, left_ne_zero_of_mul (hmul.symm ▸ hce)⟩
  constructor
  · intro br hbr
    rcases List.mem_flatMap.mp hbr with ⟨gbr, hgbr, hbr2⟩
    have ⟨hgg, hgd⟩ := hgcd.1 gbr hgbr
    set res := pdivPow P.length P gbr.P0 gbr.lc
    have hp := pdivPow_spec hS P.length P gbr.P0 gbr.lc hP hgg.2.2.1 hgg.2.2.2.1
      (Nat.le_add_left _ _)
    have ht := trimBranches_spec res.2.1.length res.2.1 hp.1 le_rfl
    rcases List.mem_map.mp hbr2 with ⟨tbr, htbr, rfl⟩
    have ⟨htg, hteq⟩ := ht.1 tbr htbr
    refine ⟨addCond_good hgg.1 hgg.2.1 htg, fun x hPne hx => ?_⟩
    rw [addCond_holds] at hx
    have hgx : BranchHolds gbr x := ⟨hx.1, hx.2.1⟩
    have htx : BranchHolds tbr x := hx.2.2
    have ⟨hmul, _⟩ := hmul_eq gbr hgbr x hPne hgx
    have hqeq : toPoly (tbr.P0 ++ [tbr.lc]) x = toPoly res.2.1 x := hteq x htx
    have htlc : tbr.lc x ≠ 0 := htx.2 tbr.lc htg.2.2.2.2
    have hqinfo := toPoly_append_singleton_natDegree tbr.P0 htlc
    have hglc : gbr.lc x ≠ 0 := hgx.2 gbr.lc hgg.2.2.2.2
    have hmul' : toPoly (tbr.P0 ++ [tbr.lc]) x * toPoly (gbr.P0 ++ [gbr.lc]) x =
        C (gbr.lc x ^ res.1) * toPoly P x := by
      rw [hqeq, map_pow]; exact hmul
    have hgd' : ∀ d : ℂ[X], d ∣ toPoly (gbr.P0 ++ [gbr.lc]) x ↔
        (d ∣ toPoly P x ∧ d ∣ (toPoly P x).derivative) := by
      intro d; rw [← toPoly_derivP]; exact hgd x hgx d
    have hsf := sqfree_of_mul_gcd_deriv hPne (pow_ne_zero _ hglc) hgd' hmul'
    exact ⟨hqinfo.1, hqinfo.2.1, hqinfo.2.2, hsf.2.1, hsf.2.2⟩
  · intro x hPne
    rcases hgcd.2 x hPne with ⟨gbr, hgbr, hgx⟩
    have ⟨hgg, _⟩ := hgcd.1 gbr hgbr
    set res := pdivPow P.length P gbr.P0 gbr.lc
    have hp := pdivPow_spec hS P.length P gbr.P0 gbr.lc hP hgg.2.2.1 hgg.2.2.2.1
      (Nat.le_add_left _ _)
    have ht := trimBranches_spec res.2.1.length res.2.1 hp.1 le_rfl
    have ⟨_, hQne⟩ := hmul_eq gbr hgbr x hPne hgx
    rcases ht.2 x hQne with ⟨tbr, htbr, htx⟩
    refine ⟨addCond gbr.zeros gbr.nonzeros tbr,
      List.mem_flatMap.mpr ⟨gbr, hgbr, List.mem_map_of_mem htbr⟩, ?_⟩
    rw [addCond_holds]
    exact ⟨hgx.1, hgx.2, htx⟩

/- ### Continuous variation of simple real roots and connected band decomposition -/

noncomputable def realSign (t : ℝ) : ℤ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

lemma realSign_eq_of_connected {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsConnected A) {f : Z → ℝ} (hf : ContinuousOn f A) (hnz : ∀ z ∈ A, f z ≠ 0) :
    ∃ s : ℤ, ∀ z ∈ A, realSign (f z) = s := by
  rcases hA.1 with ⟨z0, hz0⟩
  by_cases hpos : 0 < f z0
  · refine ⟨1, fun z hz => ?_⟩
    have hzpos : 0 < f z := by
      by_contra hle
      have hlt : f z < 0 := lt_of_le_of_ne (not_lt.mp hle) (hnz z hz)
      have h0 : (0 : ℝ) ∈ f '' A :=
        (isPreconnected_iff_ordConnected.mp (hA.2.image f hf)).out ⟨z, hz, rfl⟩ ⟨z0, hz0, rfl⟩ ⟨hlt.le, hpos.le⟩
      rcases h0 with ⟨w, hw, hfw⟩
      exact hnz w hw hfw
    simp [realSign, hzpos]
  · have hneg : f z0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnz z0 hz0)
    refine ⟨-1, fun z hz => ?_⟩
    have hzneg : f z < 0 := by
      by_contra hge
      have hgt : 0 < f z := lt_of_le_of_ne (not_lt.mp hge) (hnz z hz).symm
      have h0 : (0 : ℝ) ∈ f '' A :=
        (isPreconnected_iff_ordConnected.mp (hA.2.image f hf)).out ⟨z0, hz0, rfl⟩ ⟨z, hz, rfl⟩ ⟨hneg.le, hgt.le⟩
      rcases h0 with ⟨w, hw, hfw⟩
      exact hnz w hw hfw
    simp [realSign, not_lt.mpr (le_of_lt hzneg), hzneg]

/-- Local minimum-modulus principle: a complex polynomial with a strictly positive local minimum
of `‖p.eval z‖` is constant. -/
lemma poly_no_pos_local_min {p : ℂ[X]} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hp0 : p.eval z₀ ≠ 0) (hmin : ∀ z ∈ Metric.ball z₀ r, ‖p.eval z₀‖ ≤ ‖p.eval z‖) :
    p.natDegree = 0 := by
  by_contra hnd
  set q := p.comp (X + C z₀)
  have hq_eval : ∀ w : ℂ, q.eval w = p.eval (w + z₀) := fun w => by simp [q]
  have hq0 : q.coeff 0 = p.eval z₀ := by
    rw [coeff_zero_eq_eval_zero, hq_eval 0, zero_add]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ q.coeff k ≠ 0 := by
    by_contra hall
    have hqC : q = C (p.eval z₀) := by
      ext k
      cases k with
      | zero => simpa using hq0
      | succ k =>
        simp only [coeff_C_succ]
        by_contra hne
        exact hall ⟨k + 1, Nat.succ_pos k, hne⟩
    have hpC : p = C (p.eval z₀) := by
      have : q.comp (X - C z₀) = C (p.eval z₀) := by rw [hqC, C_comp]
      simpa [q, comp_assoc] using this
    rw [hpC, natDegree_C] at hnd
    exact hnd rfl
  classical
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ q.coeff m ≠ 0 := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  have hcm : q.coeff m ≠ 0 := hm_spec.2
  have hlt : ∀ k, 1 ≤ k → k < m → q.coeff k = 0 := fun k hk1 hkm => by
    by_contra hne
    exact Nat.find_min hex hkm ⟨hk1, hne⟩
  have hdecomp : ∃ g : ℂ[X], q = C (p.eval z₀) + X ^ m * (C (q.coeff m) + X * g) := by
    set d := q.natDegree
    refine ⟨∑ j ∈ Finset.range (d - m), C (q.coeff (m + 1 + j)) * X ^ j, ?_⟩
    ext n
    simp only [coeff_add, coeff_C, coeff_X_pow_mul']
    by_cases hn0 : n = 0
    · subst hn0
      have : ¬ m ≤ 0 := by omega
      simp [this, hq0]
    · by_cases hnm : n < m
      · have h1 : ¬ m ≤ n := by omega
        simp [hn0, h1, hlt n (by omega) hnm]
      · by_cases hne : n = m
        · subst hne; simp [hn0]
        · have h1 : m ≤ n := by omega
          have h2 : n - m ≠ 0 := by omega
          have hsub : n - m = (n - (m + 1)) + 1 := by omega
          simp only [hn0, ↓reduceIte, zero_add, h1, hsub, coeff_X_mul,
            finsetSum_coeff, coeff_C_mul, coeff_X_pow]
          by_cases hnd2 : n ≤ d
          · have hmem : n - (m + 1) ∈ Finset.range (d - m) := Finset.mem_range.mpr (by omega)
            rw [Finset.sum_eq_single (n - (m + 1))]
            · simp [show m + 1 + (n - (m + 1)) = n by omega]
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact (h hmem).elim
          · rw [Finset.sum_eq_zero]
            · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < n by omega)]
            · intro b hb
              rw [Finset.mem_range] at hb
              have : n - (m + 1) ≠ b := by omega
              simp [this]
  rcases hdecomp with ⟨g, hg⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ m = -(p.eval z₀) / q.coeff m :=
    IsAlgClosed.exists_pow_nat_eq (-(p.eval z₀) / q.coeff m) (by omega)
  have hune : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow (by omega)] at hu
    exact div_ne_zero (neg_ne_zero.mpr hp0) hcm hu.symm
  have hum : u ^ m * q.coeff m = -(p.eval z₀) := by
    rw [hu, div_mul_cancel₀ _ hcm]
  have hcont : Continuous (fun t : ℝ => g.eval ((t : ℂ) * u)) :=
    g.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ => g.eval ((t : ℂ) * u)) hcont.continuousOn
  set M1 := max M 0 + 1
  have hM1pos : 0 < M1 := by positivity
  set t : ℝ := min (1 / 2) (min (r / (2 * ‖u‖)) (‖p.eval z₀‖ / (2 * (‖u‖ ^ (m + 1) * M1))))
  have htpos : 0 < t := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hune))
    · exact div_pos (norm_pos_iff.mpr hp0)
        (mul_pos two_pos (mul_pos (pow_pos (norm_pos_iff.mpr hune) _) hM1pos))
  have htle1 : t ≤ 1 / 2 := min_le_left _ _
  have htmpos : 0 < t ^ m := pow_pos htpos m
  have htmle1 : t ^ m < 1 := pow_lt_one₀ htpos.le (by linarith) (by omega)
  have htr : ‖(t : ℂ) * u‖ < r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    have : t ≤ r / (2 * ‖u‖) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : t * ‖u‖ ≤ r / 2 := by
      calc t * ‖u‖ ≤ r / (2 * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg u)
        _ = r / 2 := by
            have : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hune
            field_simp
    linarith
  have hmem : (t : ℂ) * u + z₀ ∈ Metric.ball z₀ r := by
    simpa [Metric.mem_ball, dist_eq_norm] using htr
  have hval : p.eval ((t : ℂ) * u + z₀) =
      ((1 - t ^ m : ℝ) : ℂ) * p.eval z₀ +
        ((t : ℂ) * u) ^ (m + 1) * g.eval ((t : ℂ) * u) := by
    rw [← hq_eval, hg]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_pow, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    calc p.eval z₀ + (t : ℂ) ^ m * u ^ m * (q.coeff m + (t : ℂ) * u * g.eval ((t : ℂ) * u))
        = p.eval z₀ + (t : ℂ) ^ m * (u ^ m * q.coeff m) +
            (t : ℂ) ^ m * u ^ m * ((t : ℂ) * u * g.eval ((t : ℂ) * u)) := by ring
      _
        = p.eval z₀ + (t : ℂ) ^ m * (-(p.eval z₀)) +
            (t : ℂ) ^ (m + 1) * u ^ (m + 1) * g.eval ((t : ℂ) * u) := by
          rw [hum, pow_succ, pow_succ]; ring
      _ = (1 - (t : ℂ) ^ m) * p.eval z₀ +
            (t : ℂ) ^ (m + 1) * u ^ (m + 1) * g.eval ((t : ℂ) * u) := by ring
  have hgbound : ‖g.eval ((t : ℂ) * u)‖ ≤ M1 := by
    have : t ∈ Set.Icc (0 : ℝ) 1 := ⟨htpos.le, by linarith⟩
    have h0 := hM t this
    have : M ≤ M1 := le_trans (le_max_left M 0) (by linarith)
    linarith
  have hrem : ‖((t : ℂ) * u) ^ (m + 1) * g.eval ((t : ℂ) * u)‖ ≤
      t ^ m * (‖p.eval z₀‖ / 2) := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le, mul_pow,
      pow_succ t]
    have ht3 : t ≤ ‖p.eval z₀‖ / (2 * (‖u‖ ^ (m + 1) * M1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc t ^ m * t * ‖u‖ ^ (m + 1) * ‖g.eval ((t : ℂ) * u)‖
        ≤ t ^ m * t * ‖u‖ ^ (m + 1) * M1 :=
          mul_le_mul_of_nonneg_left hgbound (by positivity)
      _ = t ^ m * (t * (‖u‖ ^ (m + 1) * M1)) := by ring
      _ ≤ t ^ m * (‖p.eval z₀‖ / (2 * (‖u‖ ^ (m + 1) * M1)) * (‖u‖ ^ (m + 1) * M1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht3 (by positivity)) htmpos.le
      _ = t ^ m * (‖p.eval z₀‖ / 2) := by
          have hne : ‖u‖ ^ (m + 1) * M1 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hune)) hM1pos.ne'
          field_simp
  have hnorm_lt : ‖p.eval ((t : ℂ) * u + z₀)‖ < ‖p.eval z₀‖ := by
    rw [hval]
    have h1mr : 0 ≤ 1 - t ^ m := by linarith
    have h1 : ‖((1 - t ^ m : ℝ) : ℂ) * p.eval z₀‖ = (1 - t ^ m) * ‖p.eval z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr]
    have hpos0 : 0 < ‖p.eval z₀‖ := norm_pos_iff.mpr hp0
    calc ‖((1 - t ^ m : ℝ) : ℂ) * p.eval z₀ +
            ((t : ℂ) * u) ^ (m + 1) * g.eval ((t : ℂ) * u)‖
        ≤ ‖((1 - t ^ m : ℝ) : ℂ) * p.eval z₀‖ +
            ‖((t : ℂ) * u) ^ (m + 1) * g.eval ((t : ℂ) * u)‖ := norm_add_le _ _
      _ ≤ (1 - t ^ m) * ‖p.eval z₀‖ + t ^ m * (‖p.eval z₀‖ / 2) := by linarith
      _ = ‖p.eval z₀‖ - t ^ m * (‖p.eval z₀‖ / 2) := by ring
      _ < ‖p.eval z₀‖ := by nlinarith
  exact not_le.mpr hnorm_lt (hmin _ hmem)

/-- Hurwitz-type root persistence for parametric complex polynomials of bounded degree. -/
lemma poly_root_persistence {Y : Type*} [MetricSpace Y] {C : Set Y} {D : ℕ}
    {p : Y → ℂ[X]} (hdeg : ∀ y ∈ C, (p y).natDegree ≤ D)
    (hcont : ∀ k ≤ D, ContinuousOn (fun y => (p y).coeff k) C)
    {y₀ : Y} (hy₀ : y₀ ∈ C) {z₀ : ℂ} (hz₀ : (p y₀).eval z₀ = 0)
    {η : ℝ} (hη : 0 < η) (hsph : ∀ z ∈ Metric.sphere z₀ η, (p y₀).eval z ≠ 0) :
    ∀ᶠ y in nhdsWithin y₀ C, ∃ z ∈ Metric.ball z₀ η, (p y).eval z = 0 := by
  have hcomp : IsCompact (Metric.sphere z₀ η) := isCompact_sphere z₀ η
  have hsne : (Metric.sphere z₀ η).Nonempty :=
    ⟨z₀ + η, by simp [abs_of_pos hη]⟩
  obtain ⟨zm, hzm, hmin_sph⟩ := hcomp.exists_isMinOn hsne
    (continuous_norm.comp (p y₀).continuous).continuousOn
  set c := ‖(p y₀).eval zm‖
  have hcpos : 0 < c := norm_pos_iff.mpr (hsph zm hzm)
  have heval_eq : ∀ y ∈ C, ∀ z : ℂ,
      (p y).eval z = ∑ k ∈ Finset.range (D + 1), (p y).coeff k * z ^ k := by
    intro y hy z
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg y hy))]
  set R := ‖z₀‖ + η + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg z₀]
  set δ := c / (4 * ((D + 1 : ℕ) : ℝ) * R ^ D)
  have hδpos : 0 < δ := by positivity
  have hev : ∀ᶠ y in nhdsWithin y₀ C, y ∈ C ∧
      ∀ k ∈ Finset.range (D + 1), ‖(p y).coeff k - (p y₀).coeff k‖ < δ := by
    refine Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩
    rw [Filter.eventually_all_finset]
    intro k hk
    have hck := (hcont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) y₀ hy₀
    exact (hck.eventually (Metric.ball_mem_nhds _ hδpos)).mono fun _ h => by simpa [dist_eq_norm] using h
  refine hev.mono fun y ⟨hy, hcoeff⟩ => ?_
  have hdiff : ∀ z ∈ Metric.closedBall z₀ η, ‖(p y).eval z - (p y₀).eval z‖ < c / 3 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      have : ‖z - z₀‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have : ‖z‖ ≤ ‖z₀‖ + η := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ η + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + η := add_comm _ _
      linarith
    rw [heval_eq y hy z, heval_eq y₀ hy₀ z, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    calc ‖∑ k ∈ Finset.range (D + 1), ((p y).coeff k - (p y₀).coeff k) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (D + 1), ‖((p y).coeff k - (p y₀).coeff k) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (D + 1), δ * R ^ D := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : ‖z‖ ^ k ≤ R ^ D :=
            le_trans (pow_le_pow_left₀ (norm_nonneg z) hzR k) (pow_le_pow_right₀ hR1 hkD)
          exact mul_le_mul (le_of_lt (hcoeff k hk)) hpow (by positivity) hδpos.le
      _ = c / 4 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ]
          have h1 : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : R ^ D ≠ 0 := by positivity
          field_simp
      _ < c / 3 := by linarith
  have hy0_small : ‖(p y).eval z₀‖ < c / 3 := by
    have := hdiff z₀ (Metric.mem_closedBall_self hη.le)
    simpa [hz₀] using this
  have hysph_big : ∀ z ∈ Metric.sphere z₀ η, 2 * c / 3 < ‖(p y).eval z‖ := by
    intro z hz
    have hc_le : c ≤ ‖(p y₀).eval z‖ := hmin_sph hz
    have hd := hdiff z (Metric.sphere_subset_closedBall hz)
    have htri : ‖(p y₀).eval z‖ ≤ ‖(p y).eval z - (p y₀).eval z‖ + ‖(p y).eval z‖ := by
      calc ‖(p y₀).eval z‖ = ‖(p y).eval z - ((p y).eval z - (p y₀).eval z)‖ := by ring_nf
        _ ≤ ‖(p y).eval z‖ + ‖(p y).eval z - (p y₀).eval z‖ := norm_sub_le _ _
        _ = ‖(p y).eval z - (p y₀).eval z‖ + ‖(p y).eval z‖ := add_comm _ _
    linarith
  obtain ⟨zw, hzw, hzw_min⟩ := (isCompact_closedBall z₀ η).exists_isMinOn
    ⟨z₀, Metric.mem_closedBall_self hη.le⟩
    (continuous_norm.comp (p y).continuous).continuousOn
  have hzw_le : ‖(p y).eval zw‖ ≤ ‖(p y).eval z₀‖ :=
    hzw_min (Metric.mem_closedBall_self hη.le)
  have hzw_ball : zw ∈ Metric.ball z₀ η := by
    rw [Metric.mem_ball]
    have hle : dist zw z₀ ≤ η := Metric.mem_closedBall.mp hzw
    refine lt_of_le_of_ne hle fun heq => ?_
    have := hysph_big zw (Metric.mem_sphere.mpr heq)
    linarith
  refine ⟨zw, hzw_ball, ?_⟩
  by_contra hne
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball zw hzw_ball
  have hnd0 : (p y).natDegree = 0 := poly_no_pos_local_min hr hne fun z hz =>
    hzw_min (Metric.ball_subset_closedBall (hrsub hz))
  rw [eq_C_of_natDegree_eq_zero hnd0] at hy0_small hysph_big
  rcases hsne with ⟨zs, hzs⟩
  have h1 := hysph_big zs hzs
  simp only [eval_C] at hy0_small h1
  linarith

/-- Uniform continuity helper for real parametric polynomials of bounded degree on `[-ε, ε]`. -/
lemma real_poly_uniform_close {Y : Type*} [MetricSpace Y] {C : Set Y} {D : ℕ}
    {q : Y → ℝ[X]} (hdeg : ∀ y ∈ C, (q y).natDegree ≤ D)
    (hcont : ∀ k ≤ D, ContinuousOn (fun y => (q y).coeff k) C)
    {y₀ : Y} (hy₀ : y₀ ∈ C) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ y in nhdsWithin y₀ C, ∀ t ∈ Set.Icc (-ε) ε,
      |(q y).eval t - (q y₀).eval t| < δ := by
  set R := ε + 1
  have hR1 : 1 ≤ R := by linarith
  set η := δ / (2 * ((D + 1 : ℕ) : ℝ) * R ^ D)
  have hη : 0 < η := by positivity
  have hev : ∀ᶠ y in nhdsWithin y₀ C, y ∈ C ∧
      ∀ k ∈ Finset.range (D + 1), |(q y).coeff k - (q y₀).coeff k| < η := by
    refine Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩
    rw [Filter.eventually_all_finset]
    intro k hk
    have hck := (hcont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) y₀ hy₀
    exact (hck.eventually (Metric.ball_mem_nhds _ hη)).mono fun _ h => by simpa [Real.dist_eq] using h
  refine hev.mono fun y ⟨hy, hc⟩ t ht => ?_
  have htR : |t| ≤ R := by
    have : |t| ≤ ε := abs_le.mpr ht
    linarith
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg y hy)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg y₀ hy₀)), ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  calc |∑ k ∈ Finset.range (D + 1), ((q y).coeff k - (q y₀).coeff k) * t ^ k|
      ≤ ∑ k ∈ Finset.range (D + 1), |((q y).coeff k - (q y₀).coeff k) * t ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (D + 1), η * R ^ D := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_pow]
        have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : |t| ^ k ≤ R ^ D :=
          le_trans (pow_le_pow_left₀ (abs_nonneg t) htR k) (pow_le_pow_right₀ hR1 hkD)
        exact mul_le_mul (le_of_lt (hc k hk)) hpow (by positivity) hη.le
    _ = δ / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, η]
        have h1 : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : R ^ D ≠ 0 := by positivity
        field_simp
    _ < δ := by linarith

/-- Sorted distinct real roots of a nonzero real polynomial. -/
noncomputable def sortedRealRoots (p : ℝ[X]) : List ℝ :=
  p.roots.toFinset.sort (· ≤ ·)

lemma sortedRealRoots_strictMono (p : ℝ[X]) :
    List.Pairwise (· < ·) (sortedRealRoots p) :=
  p.roots.toFinset.sortedLT_sort.pairwise

lemma mem_sortedRealRoots {p : ℝ[X]} (hp : p ≠ 0) {t : ℝ} :
    t ∈ sortedRealRoots p ↔ p.eval t = 0 := by
  simp [sortedRealRoots, mem_roots hp]

/-- Local stability of sorted simple real roots confined to `(-ε, ε)`. -/
lemma sortedRealRoots_local {Y : Type*} [MetricSpace Y] {C : Set Y} {D : ℕ}
    {q : Y → ℝ[X]} (hdeg : ∀ y ∈ C, (q y).natDegree ≤ D)
    (hqne : ∀ y ∈ C, q y ≠ 0)
    (hcont : ∀ k ≤ D, ContinuousOn (fun y => (q y).coeff k) C)
    {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ y ∈ C, ∀ t : ℝ, (q y).eval t = 0 → |t| < ε)
    (hsimple : ∀ y ∈ C, ∀ t : ℝ, (q y).eval t = 0 → (q y).derivative.eval t ≠ 0)
    {y₀ : Y} (hy₀ : y₀ ∈ C) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∀ᶠ y in nhdsWithin y₀ C,
      (sortedRealRoots (q y)).length = (sortedRealRoots (q y₀)).length ∧
      ∀ i : Fin (sortedRealRoots (q y₀)).length,
        |(sortedRealRoots (q y)).getD i.1 0 - (sortedRealRoots (q y₀)).get i| < η₀ := by
  set rs := sortedRealRoots (q y₀)
  set m := rs.length
  have hrs_lt : List.Pairwise (· < ·) rs := sortedRealRoots_strictMono (q y₀)
  have hrs_mono : ∀ {i j : Fin m}, i < j → rs.get i < rs.get j :=
    fun hij => List.pairwise_iff_get.mp hrs_lt _ _ hij
  have hrs_root : ∀ i : Fin m, (q y₀).eval (rs.get i) = 0 :=
    fun i => (mem_sortedRealRoots (hqne y₀ hy₀)).mp (List.get_mem rs i)
  have hrs_in : ∀ i : Fin m, |rs.get i| < ε := fun i => hbound y₀ hy₀ _ (hrs_root i)
  have hrs_der : ∀ i : Fin m, (q y₀).derivative.eval (rs.get i) ≠ 0 :=
    fun i => hsimple y₀ hy₀ _ (hrs_root i)
  -- For each i, choose η_i > 0 with [r_i - η_i, r_i + η_i] ⊆ (-ε, ε) and |(q y₀)'| ≥ d_i > 0
  have hex_η : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      (∀ i : Fin m, -ε < rs.get i - η ∧ rs.get i + η < ε) ∧
      (∀ i j : Fin m, i < j → rs.get i + η < rs.get j - η) ∧
      (∃ c₁ > 0, ∀ i : Fin m, ∀ t ∈ Set.Icc (rs.get i - η) (rs.get i + η),
        c₁ ≤ |(q y₀).derivative.eval t|) := by
    have h1 : ∀ i : Fin m, ∃ δ > 0, δ < ε - |rs.get i| ∧
        ∀ t ∈ Set.Icc (rs.get i - δ) (rs.get i + δ),
          |(q y₀).derivative.eval (rs.get i)| / 2 ≤ |(q y₀).derivative.eval t| := by
      intro i
      set di := |(q y₀).derivative.eval (rs.get i)|
      have hdi : 0 < di := abs_pos.mpr (hrs_der i)
      have hc := Metric.continuousAt_iff.mp ((q y₀).derivative.continuous.continuousAt (x := rs.get i)) (di / 2)
        (half_pos hdi)
      rcases hc with ⟨δ₁, hδ₁, hball⟩
      set δ := min (δ₁ / 2) ((ε - |rs.get i|) / 2)
      have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr (hrs_in i)))
      refine ⟨δ, hδ, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr (hrs_in i))),
        fun t ht => ?_⟩
      have hdist : dist t (rs.get i) < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have : δ ≤ δ₁ / 2 := min_le_left _ _
        refine ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd := hball hdist
      rw [Real.dist_eq] at hd
      have htri := abs_sub_abs_le_abs_sub ((q y₀).derivative.eval (rs.get i))
        ((q y₀).derivative.eval t)
      rw [abs_sub_comm] at htri
      have hhd := (abs_lt.mp hd).2
      have hdieq : |(q y₀).derivative.eval (rs.get i)| = di := rfl
      linarith
    choose δf hδpos hδin hδder using h1
    set S1 : Finset ℝ := Finset.univ.image δf
    set S2 : Finset ℝ := (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).image
      (fun p => (rs.get p.2 - rs.get p.1) / 3)
    set S : Finset ℝ := insert η₀ (S1 ∪ S2)
    have hSne : S.Nonempty := ⟨η₀, Finset.mem_insert_self _ _⟩
    set η := S.min' hSne
    have hηpos : 0 < η := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hη₀
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hδpos i
        · rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, hij, rfl⟩
          have : i < j := (Finset.mem_filter.mp hij).2
          linarith [hrs_mono this]
    refine ⟨η, hηpos, Finset.min'_le S η₀ (Finset.mem_insert_self _ _), ?_, ?_, ?_⟩
    · intro i
      have hle : η ≤ δf i := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

      have : |rs.get i| + η < ε := by linarith [hδin i]
      refine ⟨by linarith [neg_abs_le (rs.get i)], by linarith [le_abs_self (rs.get i)]⟩
    · intro i j hij
      have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : η ≤ (rs.get j - rs.get i) / 3 := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)))
      linarith [hrs_mono hij]
    · by_cases hm0 : m = 0
      · exact ⟨1, one_pos, fun i => (Fin.elim0 (hm0 ▸ i))⟩
      · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
        set Sd := Finset.univ.image fun i : Fin m => |(q y₀).derivative.eval (rs.get i)| / 2
        refine ⟨Sd.min' (hne.image _), ?_, fun i t ht => ?_⟩
        · exact (Finset.lt_min'_iff Sd (hne.image _)).mpr fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact half_pos (abs_pos.mpr (hrs_der i))
        · have hle : η ≤ δf i := Finset.min'_le S _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
          have ht' : t ∈ Set.Icc (rs.get i - δf i) (rs.get i + δf i) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact le_trans (Finset.min'_le Sd _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (hδder i t ht')
  rcases hex_η with ⟨η, hηpos, hηle, hηin, hηsep, c₁, hc₁pos, hηder⟩
  -- Compact complement K = [-ε, ε] \ ⋃ i, (r_i - η, r_i + η) has |q y₀| ≥ c₂ > 0
  set K : Set ℝ := Set.Icc (-ε) ε \ ⋃ i : Fin m, Set.Ioo (rs.get i - η) (rs.get i + η)
  have hKcomp : IsCompact K :=
    isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have hKnz : ∀ t ∈ K, (q y₀).eval t ≠ 0 := by
    intro t ⟨_, htnot⟩ h0
    have hmem : t ∈ rs := (mem_sortedRealRoots (hqne y₀ hy₀)).mpr h0
    rcases List.mem_iff_get.mp hmem with ⟨i, rfl⟩
    exact htnot (Set.mem_iUnion.mpr ⟨i, by linarith, by linarith⟩)
  have hKmin : ∃ c₂ > 0, ∀ t ∈ K, c₂ ≤ |(q y₀).eval t| := by
    by_cases hKne : K.Nonempty
    · obtain ⟨tm, htm, hmin⟩ := hKcomp.exists_isMinOn hKne
        (continuous_abs.comp (q y₀).continuous).continuousOn
      exact ⟨|(q y₀).eval tm|, abs_pos.mpr (hKnz tm htm), fun t ht => hmin ht⟩
    · exact ⟨1, one_pos, fun t ht => (hKne ⟨t, ht⟩).elim⟩
  rcases hKmin with ⟨c₂, hc₂pos, hKge⟩
  -- Note r_i ± η ∈ K.
  have hend_mem : ∀ i : Fin m, rs.get i - η ∈ K ∧ rs.get i + η ∈ K := by
    intro i
    have hdisj : ∀ (t : ℝ), (t = rs.get i - η ∨ t = rs.get i + η) → t ∈ K := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rcases ht with rfl | rfl
        · exact ⟨(hηin i).1.le, by linarith [(hηin i).2]⟩
        · exact ⟨by linarith [(hηin i).1], (hηin i).2.le⟩
      · intro hiu
        rcases Set.mem_iUnion.mp hiu with ⟨j, hj1, hj2⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := hηsep i j hij
          rcases ht with rfl | rfl <;> linarith
        · rcases ht with rfl | rfl <;> linarith
        · have := hηsep j i hji
          rcases ht with rfl | rfl <;> linarith
    exact ⟨hdisj _ (Or.inl rfl), hdisj _ (Or.inr rfl)⟩
  -- Derivative continuity of q
  have hddeg : ∀ y ∈ C, (q y).derivative.natDegree ≤ D :=
    fun y hy => le_trans (Polynomial.natDegree_derivative_le (q y)) (le_trans (Nat.sub_le _ _) (hdeg y hy))
  have hdcont : ∀ k ≤ D, ContinuousOn (fun y => (q y).derivative.coeff k) C := by
    intro k hk
    have : (fun y => (q y).derivative.coeff k) =
        fun y => (q y).coeff (k + 1) * ((k : ℝ) + 1) := by
      ext y; exact coeff_derivative (q y) k
    rw [this]
    by_cases hk1 : k + 1 ≤ D
    · exact (hcont (k + 1) hk1).mul continuousOn_const
    · have h0 : ∀ y ∈ C, (q y).coeff (k + 1) * ((k : ℝ) + 1) = 0 := by
        intro y hy
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg y hy) (by omega)), zero_mul]
      exact (continuousOn_const (c := (0 : ℝ))).congr fun y hy => h0 y hy
  have hev1 := real_poly_uniform_close hdeg hcont hy₀ hε (half_pos hc₂pos)
  have hev2 := real_poly_uniform_close hddeg hdcont hy₀ hε (half_pos hc₁pos)
  refine (Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
    Filter.eventually_and.mpr ⟨hev1, hev2⟩⟩).mono fun y ⟨hy, hqcl, hdcl⟩ => ?_
  -- 1. q y has no root in K (hence every root of q y lies in ⋃ i, (r_i - η, r_i + η))
  have hy_noK : ∀ t ∈ K, (q y).eval t ≠ 0 := by
    intro t ht h0
    have h1 := hKge t ht
    have h2 := hqcl t ht.1
    rw [h0, zero_sub, abs_neg] at h2
    linarith
  -- 2. For each i, (q y)' is nonzero on [r_i - η, r_i + η], and q y has a unique root ρ_i in (r_i - η, r_i + η)
  have hy_uniq : ∀ i : Fin m, ∃ ρ ∈ Set.Ioo (rs.get i - η) (rs.get i + η),
      (q y).eval ρ = 0 ∧
      ∀ t ∈ Set.Ioo (rs.get i - η) (rs.get i + η), (q y).eval t = 0 → t = ρ := by
    intro i
    set a := rs.get i - η
    set b := rs.get i + η
    have haI : a ∈ Set.Icc (-ε) ε := (hend_mem i).1.1
    have hbI : b ∈ Set.Icc (-ε) ε := (hend_mem i).2.1
    have hsubI : Set.Icc a b ⊆ Set.Icc (-ε) ε :=
      fun t ht => ⟨le_trans haI.1 ht.1, le_trans ht.2 hbI.2⟩
    have hder_nz : ∀ t ∈ Set.Icc a b, (q y).derivative.eval t ≠ 0 := by
      intro t ht h0
      have h1 := hηder i t ht
      have h2 := hdcl t (hsubI ht)
      rw [h0, zero_sub, abs_neg] at h2
      linarith
    -- Opposite signs of q y₀ at a and b via MVT from r_i.
    have hder0_nz : ∀ t ∈ Set.Icc a b, (q y₀).derivative.eval t ≠ 0 := by
      intro t ht h0
      have := hηder i t ht; rw [h0, abs_zero] at this; linarith
    have hopp0 : (q y₀).eval a < 0 ∧ 0 < (q y₀).eval b ∨
        (q y₀).eval b < 0 ∧ 0 < (q y₀).eval a := by
      have hmvt1 : ∃ ξ₁ ∈ Set.Ioo a (rs.get i),
          (q y₀).derivative.eval ξ₁ = ((q y₀).eval (rs.get i) - (q y₀).eval a) / (rs.get i - a) :=
        exists_hasDerivAt_eq_slope (fun t => (q y₀).eval t) (q y₀).derivative.eval
          (by linarith) (q y₀).continuous.continuousOn
          (fun t _ => (q y₀).hasDerivAt t)
      have hmvt2 : ∃ ξ₂ ∈ Set.Ioo (rs.get i) b,
          (q y₀).derivative.eval ξ₂ = ((q y₀).eval b - (q y₀).eval (rs.get i)) / (b - rs.get i) :=
        exists_hasDerivAt_eq_slope (fun t => (q y₀).eval t) (q y₀).derivative.eval
          (by linarith) (q y₀).continuous.continuousOn
          (fun t _ => (q y₀).hasDerivAt t)
      rcases hmvt1 with ⟨ξ₁, hξ₁, heq1⟩
      rcases hmvt2 with ⟨ξ₂, hξ₂, heq2⟩
      have hξ₁I : ξ₁ ∈ Set.Icc a b := ⟨hξ₁.1.le, by linarith [hξ₁.2]⟩
      have hξ₂I : ξ₂ ∈ Set.Icc a b := ⟨by linarith [hξ₂.1], hξ₂.2.le⟩
      have hsame : 0 < (q y₀).derivative.eval ξ₁ ∧ 0 < (q y₀).derivative.eval ξ₂ ∨
          (q y₀).derivative.eval ξ₁ < 0 ∧ (q y₀).derivative.eval ξ₂ < 0 := by
        obtain ⟨s, hs⟩ := realSign_eq_of_connected (isConnected_Icc (show a ≤ b by linarith))
          (q y₀).derivative.continuous.continuousOn hder0_nz
        have h1 := hs ξ₁ hξ₁I
        have h2 := hs ξ₂ hξ₂I
        have hn1 := hder0_nz ξ₁ hξ₁I
        have hn2 := hder0_nz ξ₂ hξ₂I
        by_cases hp1 : 0 < (q y₀).derivative.eval ξ₁
        · left
          refine ⟨hp1, ?_⟩
          by_contra hnp2
          have hlt2 : (q y₀).derivative.eval ξ₂ < 0 := lt_of_le_of_ne (not_lt.mp hnp2) hn2
          simp [realSign, hp1] at h1
          simp [realSign, not_lt.mpr hlt2.le, hlt2] at h2
          omega
        · right
          have hlt1 : (q y₀).derivative.eval ξ₁ < 0 := lt_of_le_of_ne (not_lt.mp hp1) hn1
          refine ⟨hlt1, ?_⟩
          by_contra hnp2
          have hp2 : 0 < (q y₀).derivative.eval ξ₂ := lt_of_le_of_ne (not_lt.mp hnp2) hn2.symm
          simp [realSign, not_lt.mpr hlt1.le, hlt1] at h1
          simp [realSign, hp2] at h2
          omega
      have hra : rs.get i - a = η := by simp [a]
      have hbr : b - rs.get i = η := by simp [b]
      rw [hrs_root i, zero_sub, hra, eq_div_iff hηpos.ne'] at heq1
      rw [hrs_root i, sub_zero, hbr, eq_div_iff hηpos.ne'] at heq2
      rcases hsame with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
      · right; exact ⟨by nlinarith, by nlinarith⟩
    -- Same sign preserved for q y at a and b.
    have hsign_pres : ∀ t ∈ K,
        (0 < (q y₀).eval t → 0 < (q y).eval t) ∧ ((q y₀).eval t < 0 → (q y).eval t < 0) := by
      intro t ht
      have h1 := hKge t ht
      have h2 := abs_lt.mp (hqcl t ht.1)
      constructor <;> intro h
      · rw [abs_of_pos h] at h1; linarith
      · rw [abs_of_neg h] at h1; linarith
    have hex_root : ∃ ρ ∈ Set.Icc a b, (q y).eval ρ = 0 := by
      rcases hopp0 with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
      · have hay : (q y).eval a < 0 := (hsign_pres a (hend_mem i).1).2 ha0
        have hby : 0 < (q y).eval b := (hsign_pres b (hend_mem i).2).1 hb0
        exact intermediate_value_Icc (by linarith) (q y).continuous.continuousOn ⟨hay.le, hby.le⟩
      · have hby : (q y).eval b < 0 := (hsign_pres b (hend_mem i).2).2 hb0
        have hay : 0 < (q y).eval a := (hsign_pres a (hend_mem i).1).1 ha0
        exact intermediate_value_Icc' (by linarith) (q y).continuous.continuousOn ⟨hby.le, hay.le⟩
    rcases hex_root with ⟨ρ, hρ, hρ0⟩
    have hρoo : ρ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hρ.1 (fun e => hy_noK a (hend_mem i).1 (e ▸ hρ0)),
       lt_of_le_of_ne hρ.2 (fun e => hy_noK b (hend_mem i).2 (e ▸ hρ0))⟩
    refine ⟨ρ, hρoo, hρ0, fun t ht ht0 => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_slope (fun s => (q y).eval s)
        (q y).derivative.eval hlt (q y).continuous.continuousOn (fun s _ => (q y).hasDerivAt s)
      rw [hρ0, ht0, sub_self, zero_div] at hξ0
      exact hder_nz ξ ⟨by linarith [ht.1, hξ.1], by linarith [hρoo.2, hξ.2]⟩ hξ0
    · obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_slope (fun s => (q y).eval s)
        (q y).derivative.eval hgt (q y).continuous.continuousOn (fun s _ => (q y).hasDerivAt s)
      rw [hρ0, ht0, sub_self, zero_div] at hξ0
      exact hder_nz ξ ⟨by linarith [hρoo.1, hξ.1], by linarith [ht.2, hξ.2]⟩ hξ0
  choose ρ hρin hρ0 hρuniq using hy_uniq
  have hρ_mono : StrictMono ρ := fun i j hij =>
    lt_trans (hρin i).2 (lt_trans (hηsep i j hij) (hρin j).1)
  set L : List ℝ := List.ofFn ρ
  have hL_eq : sortedRealRoots (q y) = L := by
    have hperm : (sortedRealRoots (q y)).Perm L :=
      (List.perm_ext_iff_of_nodup (sortedRealRoots_strictMono (q y)).nodup
        (List.pairwise_ofFn.mpr hρ_mono).nodup).mpr fun t => by
        rw [mem_sortedRealRoots (hqne y hy), List.mem_ofFn]
        constructor
        · intro ht0
          have htin : t ∈ Set.Icc (-ε) ε := by
            have := abs_lt.mp (hbound y hy t ht0); exact ⟨this.1.le, this.2.le⟩
          have hnotK : t ∉ K := fun hk => hy_noK t hk ht0
          have hiu : t ∈ ⋃ i : Fin m, Set.Ioo (rs.get i - η) (rs.get i + η) := by
            by_contra hni; exact hnotK ⟨htin, hni⟩
          rcases Set.mem_iUnion.mp hiu with ⟨i, hi⟩
          exact ⟨i, (hρuniq i t hi ht0).symm⟩
        · rintro ⟨i, rfl⟩; exact hρ0 i
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2))
      (sortedRealRoots_strictMono (q y)) (List.pairwise_ofFn.mpr hρ_mono)
  rw [hL_eq]
  refine ⟨List.length_ofFn, fun i => ?_⟩
  have hget : (List.ofFn ρ).getD i.1 0 = ρ i := by
    have hi : i.1 < m := i.2
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget, abs_lt]
  have := hρin i
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Connected band + graph decomposition over a connected base `C` for parametric real polynomials
sharing their complex roots with a separable polynomial `q` of bounded degree whose roots all lie
in `ball 0 ε`. -/
lemma fiber_sign_decomp {Y : Type*} [MetricSpace Y] {C : Set Y} (hC : IsConnected C)
    {D : ℕ} {q : Y → ℝ[X]} (hqdeg : ∀ y ∈ C, (q y).natDegree ≤ D)
    (hqne : ∀ y ∈ C, q y ≠ 0)
    (hqcont : ∀ k ≤ D, ContinuousOn (fun y => (q y).coeff k) C)
    {ε : ℝ} (hε : 0 < ε)
    (hqbound : ∀ y ∈ C, ∀ z : ℂ, ((q y).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < ε)
    (hqsimple : ∀ y ∈ C, ∀ z : ℂ, ((q y).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((q y).derivative.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    {ι : Type*} [Fintype ι] (ps : ι → Y → ℝ[X])
    (hpdeg : ∀ j, ∀ y ∈ C, (ps j y).natDegree ≤ D)
    (hpcont : ∀ j, ∀ k ≤ D, ContinuousOn (fun y => (ps j y).coeff k) C)
    (hproot : ∀ j, ∀ y ∈ C, ∀ z : ℂ,
      ((ps j y).map (algebraMap ℝ ℂ)).eval z = 0 → ((q y).map (algebraMap ℝ ℂ)).eval z = 0) :
    ∃ pieces : List (Set (Y × ℝ)),
      (∀ A ∈ pieces, IsConnected A ∧ (∀ p ∈ A, p.1 ∈ C ∧ |p.2| < ε) ∧
        ∀ j, ∃ s : ℤ, ∀ p ∈ A, realSign ((ps j p.1).eval p.2) = s) ∧
      (∀ p : Y × ℝ, p.1 ∈ C → |p.2| < ε → ∃ A ∈ pieces, p ∈ A) := by
  have hqr_bound : ∀ y ∈ C, ∀ t : ℝ, (q y).eval t = 0 → |t| < ε := by
    intro y hy t ht
    have h0 : ((q y).map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
      rw [← Complex.ofReal_zero, ← ht, (q y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
    simpa [Complex.norm_real] using hqbound y hy (t : ℂ) h0
  have hqr_simple : ∀ y ∈ C, ∀ t : ℝ, (q y).eval t = 0 → (q y).derivative.eval t ≠ 0 := by
    intro y hy t ht hd0
    have h0 : ((q y).map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
      rw [← Complex.ofReal_zero, ← ht, (q y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
    have hd : ((q y).derivative.map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
      rw [← Complex.ofReal_zero, ← hd0, ((q y).derivative).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
    exact hqsimple y hy (t : ℂ) h0 hd
  -- Helper: locally constant function on a connected set is constant
  have loc_const : ∀ {β : Type} (g : Y → β),
      (∀ y ∈ C, ∀ᶠ y' in nhdsWithin y C, g y' = g y) →
      ∀ y₁ ∈ C, ∀ y₂ ∈ C, g y₁ = g y₂ := by
    intro β g hloc y₁ hy₁ y₂ hy₂
    have hU : ∀ y ∈ C, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ y' ∈ C ∩ U, g y' = g y := by
      intro y hy
      rcases mem_nhdsWithin.mp (hloc y hy) with ⟨U, hUo, hyU, hsub⟩
      exact ⟨U, hUo, hyU, fun y' ⟨hy'C, hy'U⟩ => hsub ⟨hy'U, hy'C⟩⟩
    choose Uf hUopen hyUf hUeq using hU
    set O1 := ⋃ (z : Y) (h : z ∈ C ∧ g z = g y₁), Uf z h.1
    set O2 := ⋃ (z : Y) (h : z ∈ C ∧ g z ≠ g y₁), Uf z h.1
    have hO1 : IsOpen O1 := isOpen_iUnion fun z => isOpen_iUnion fun h => hUopen z h.1
    have hO2 : IsOpen O2 := isOpen_iUnion fun z => isOpen_iUnion fun h => hUopen z h.1
    have hcov : C ⊆ O1 ∪ O2 := fun z hz => by
      by_cases hgz : g z = g y₁
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, ⟨hz, hgz⟩, hyUf z hz⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨hz, hgz⟩, hyUf z hz⟩)
    have hdisj : ¬ (C ∩ (O1 ∩ O2)).Nonempty := by
      rintro ⟨w, hwC, hw1, hw2⟩
      rcases Set.mem_iUnion₂.mp hw1 with ⟨z1, ⟨hz1C, hz1eq⟩, hwz1⟩
      rcases Set.mem_iUnion₂.mp hw2 with ⟨z2, ⟨hz2C, hz2ne⟩, hwz2⟩
      have e1 : g w = g y₁ := (hUeq z1 hz1C w ⟨hwC, hwz1⟩).trans hz1eq
      have e2 : g w = g z2 := hUeq z2 hz2C w ⟨hwC, hwz2⟩
      exact hz2ne (e2.symm.trans e1)
    have h1 : (C ∩ O1).Nonempty :=
      ⟨y₁, hy₁, Set.mem_iUnion₂.mpr ⟨y₁, ⟨hy₁, rfl⟩, hyUf y₁ hy₁⟩⟩
    by_contra hne
    have h2 : (C ∩ O2).Nonempty :=
      ⟨y₂, hy₂, Set.mem_iUnion₂.mpr ⟨y₂, ⟨hy₂, Ne.symm hne⟩, hyUf y₂ hy₂⟩⟩
    rcases hC.2 O1 O2 hO1 hO2 hcov h1 h2 with ⟨w, hwC, hw12⟩
    exact hdisj ⟨w, hwC, hw12⟩
  -- Constant number of real roots m on connected C
  rcases hC.1 with ⟨y_base, hy_base⟩
  set m := (sortedRealRoots (q y_base)).length
  have hlen_const : ∀ y ∈ C, (sortedRealRoots (q y)).length = m := fun y hy =>
    loc_const (fun z => (sortedRealRoots (q z)).length)
      (fun z hz => (sortedRealRoots_local hqdeg hqne hqcont hε hqr_bound hqr_simple hz one_pos).mono
        fun _ h => h.1)
      y hy y_base hy_base
  -- Define r i y = i-th real root of q y, continuous on C
  let r : Fin m → Y → ℝ := fun i y => (sortedRealRoots (q y)).getD i.1 0
  have hr_get : ∀ (i : Fin m) {y : Y} (hy : y ∈ C),
      r i y = (sortedRealRoots (q y)).get ⟨i.1, (hlen_const y hy).symm ▸ i.2⟩ := by
    intro i y hy
    have hi : i.1 < (sortedRealRoots (q y)).length := by rw [hlen_const y hy]; exact i.2
    simp [r, List.getD_eq_getElem?_getD, hi]
  have hr_cont : ∀ i : Fin m, ContinuousOn (r i) C := by
    intro i y₀ hy₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro δ hδ
    refine (sortedRealRoots_local hqdeg hqne hqcont hε hqr_bound hqr_simple hy₀ hδ).mono
      fun y hy => ?_
    let i0 : Fin (sortedRealRoots (q y₀)).length := ⟨i.1, (hlen_const y₀ hy₀).symm ▸ i.2⟩
    have h := hy.2 i0
    rw [Real.dist_eq, hr_get i hy₀]
    exact h
  have hr_root : ∀ (i : Fin m) {y : Y} (hy : y ∈ C), (q y).eval (r i y) = 0 := by
    intro i y hy
    rw [hr_get i hy]
    exact (mem_sortedRealRoots (hqne y hy)).mp (List.get_mem _ _)
  have hr_in : ∀ (i : Fin m) {y : Y} (hy : y ∈ C), -ε < r i y ∧ r i y < ε := by
    intro i y hy
    exact abs_lt.mp (hqr_bound y hy _ (hr_root i hy))
  have hr_mono : ∀ {i j : Fin m}, i < j → ∀ {y : Y} (hy : y ∈ C), r i y < r j y := by
    intro i j hij y hy
    rw [hr_get i hy, hr_get j hy]
    exact List.pairwise_iff_get.mp (sortedRealRoots_strictMono (q y)) _ _ hij
  have hr_iff : ∀ {y : Y} (hy : y ∈ C) (t : ℝ),
      (q y).eval t = 0 ↔ ∃ i : Fin m, t = r i y := by
    intro y hy t
    rw [← mem_sortedRealRoots (hqne y hy), List.mem_iff_get]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k.1, hlen_const y hy ▸ k.2⟩, ?_⟩
      rw [hr_get _ hy]
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, (hlen_const y hy).symm ▸ i.2⟩, (hr_get i hy).symm⟩
  -- Graphs G i and open bands B k (k : Fin (m + 1))
  let G : Fin m → Set (Y × ℝ) := fun i => (fun y => (y, r i y)) '' C
  let lo : Fin (m + 1) → Y → ℝ := fun k y =>
    if hk : k.1 = 0 then -ε else r ⟨k.1 - 1, by omega⟩ y
  let hi : Fin (m + 1) → Y → ℝ := fun k y =>
    if hk : k.1 < m then r ⟨k.1, hk⟩ y else ε
  let B : Fin (m + 1) → Set (Y × ℝ) := fun k =>
    {p : Y × ℝ | p.1 ∈ C ∧ lo k p.1 < p.2 ∧ p.2 < hi k p.1}
  have hG_conn : ∀ i : Fin m, IsConnected (G i) := fun i =>
    hC.image _ (continuousOn_id.prodMk (hr_cont i))
  have hlo_cont : ∀ k : Fin (m + 1), ContinuousOn (lo k) C := fun k => by
    by_cases hk : k.1 = 0
    · have : lo k = fun _ => -ε := by ext y; simp only [lo, hk, ↓reduceDIte]
      rw [this]; exact continuousOn_const
    · have : lo k = r ⟨k.1 - 1, by omega⟩ := by ext y; simp only [lo, hk, ↓reduceDIte]
      rw [this]; exact hr_cont ⟨k.1 - 1, by omega⟩
  have hhi_cont : ∀ k : Fin (m + 1), ContinuousOn (hi k) C := fun k => by
    by_cases hk : k.1 < m
    · simp [hi, hk]; exact hr_cont ⟨k.1, hk⟩
    · simp [hi, hk]; exact continuousOn_const
  have hlohi : ∀ (k : Fin (m + 1)) {y : Y} (hy : y ∈ C),
      -ε ≤ lo k y ∧ lo k y < hi k y ∧ hi k y ≤ ε := by
    intro k y hy
    by_cases hk0 : k.1 = 0
    · by_cases hkm : 0 < m
      · simp only [lo, hi, hk0, hkm, ↓reduceDIte]
        have := hr_in ⟨0, hkm⟩ hy
        exact ⟨le_rfl, this.1, this.2.le⟩
      · simp only [lo, hi, hk0, hkm, ↓reduceDIte]
        exact ⟨le_rfl, by linarith, le_rfl⟩
    · by_cases hkm : k.1 < m
      · simp only [lo, hi, hk0, hkm, ↓reduceDIte]
        have h1 := hr_in ⟨k.1 - 1, by omega⟩ hy
        have h2 := hr_in ⟨k.1, hkm⟩ hy
        have hlt : r ⟨k.1 - 1, by omega⟩ y < r ⟨k.1, hkm⟩ y :=
          hr_mono (Fin.mk_lt_mk.mpr (by omega)) hy
        exact ⟨h1.1.le, hlt, h2.2.le⟩
      · simp only [lo, hi, hk0, hkm, ↓reduceDIte]
        have h1 := hr_in ⟨k.1 - 1, by omega⟩ hy
        exact ⟨h1.1.le, h1.2, le_rfl⟩
  have hB_conn : ∀ k : Fin (m + 1), IsConnected (B k) := by
    intro k
    have hprod : IsConnected (C ×ˢ Set.Ioo (0 : ℝ) 1) :=
      hC.prod (isConnected_Ioo zero_lt_one)
    let φ : Y × ℝ → Y × ℝ := fun p =>
      (p.1, (1 - p.2) * lo k p.1 + p.2 * hi k p.1)
    have hφ : ContinuousOn φ (C ×ˢ Set.Ioo (0 : ℝ) 1) := by
      refine continuousOn_fst.prodMk ?_
      refine ((continuousOn_const.sub continuousOn_snd).mul
        ((hlo_cont k).comp continuousOn_fst (fun p hp => hp.1))).add
        (continuousOn_snd.mul ((hhi_cont k).comp continuousOn_fst (fun p hp => hp.1)))
    have himg : φ '' (C ×ˢ Set.Ioo (0 : ℝ) 1) = B k := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨y', s⟩, ⟨hy', hs0, hs1⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hlt := (hlohi k hy').2.1
        exact ⟨hy', by nlinarith, by nlinarith⟩
      · rintro ⟨hy, h1, h2⟩
        have hlt := (hlohi k hy).2.1
        have hpos : 0 < hi k y - lo k y := sub_pos.mpr hlt
        refine ⟨(y, (t - lo k y) / (hi k y - lo k y)), ⟨hy, ?_, ?_⟩, ?_⟩
        · exact div_pos (sub_pos.mpr h1) hpos
        · rw [div_lt_one hpos]; linarith
        · simp only [φ, Prod.mk.injEq, true_and]
          have hne : hi k y - lo k y ≠ 0 := hpos.ne'
          field_simp; ring
    rw [← himg]
    exact hprod.image φ hφ
  -- Continuity of (y, t) ↦ (ps j y).eval t on C ×ˢ univ
  have hp_eval_cont : ∀ j : ι, ContinuousOn (fun p : Y × ℝ => (ps j p.1).eval p.2)
      {p : Y × ℝ | p.1 ∈ C} := by
    intro j
    have heq : ∀ p : Y × ℝ, p.1 ∈ C →
        (ps j p.1).eval p.2 =
          ∑ k ∈ Finset.range (D + 1), (ps j p.1).coeff k * p.2 ^ k := fun p hp =>
      (ps j p.1).eval_eq_sum_range' (Nat.lt_succ_of_le (hpdeg j p.1 hp)) p.2
    exact (continuousOn_finsetSum _ fun k hk =>
      ((hpcont j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).comp continuousOn_fst
        (fun p hp => hp)).mul (continuousOn_snd.pow k)).congr fun p hp => heq p hp
  -- Each B k has constant sign for every ps j
  have hB_sign : ∀ (k : Fin (m + 1)) (j : ι),
      ∃ s : ℤ, ∀ p ∈ B k, realSign ((ps j p.1).eval p.2) = s := by
    intro k j
    refine realSign_eq_of_connected (hB_conn k)
      ((hp_eval_cont j).mono fun p hp => hp.1) fun ⟨y, t⟩ ⟨hy, h1, h2⟩ h0 => ?_
    have hpc : ((ps j y).map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
      rw [← Complex.ofReal_zero, ← h0, (ps j y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
    have hqc : ((q y).map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := hproot j y hy (t : ℂ) hpc
    have hqr : (q y).eval t = 0 := by
      have hc : (algebraMap ℝ ℂ) ((q y).eval t) = 0 := by
        rw [← hqc, (q y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
      exact Complex.ofReal_eq_zero.mp hc
    dsimp only at hy h1 h2 h0
    rcases (hr_iff hy t).mp hqr with ⟨i, hteq⟩
    rw [hteq] at h1 h2
    by_cases hik : i.1 < k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hlo_eq : lo k y = r ⟨k.1 - 1, by omega⟩ y := by simp only [lo, hk0, ↓reduceDIte]
      rw [hlo_eq] at h1
      by_cases hieq : i.1 = k.1 - 1
      · have he : r i y = r ⟨k.1 - 1, by omega⟩ y := congrArg (fun idx => r idx y) (Fin.ext hieq)
        exact lt_irrefl _ (he ▸ h1)
      · have : r i y < r ⟨k.1 - 1, by omega⟩ y :=
          hr_mono (Fin.mk_lt_mk.mpr (by omega)) hy
        linarith
    · have hkm : k.1 < m := by omega
      have hhi_eq : hi k y = r ⟨k.1, hkm⟩ y := by simp [hi, hkm]
      rw [hhi_eq] at h2
      by_cases hieq : i.1 = k.1
      · have : i = ⟨k.1, hkm⟩ := Fin.ext hieq
        rw [this] at h2; exact lt_irrefl _ h2
      · have : r ⟨k.1, hkm⟩ y < r i y :=
          hr_mono (Fin.mk_lt_mk.mpr (by omega)) hy
        linarith
  -- Each G i has constant sign for every ps j (using Hurwitz persistence.)
  have hG_sign : ∀ (i : Fin m) (j : ι),
      ∃ s : ℤ, ∀ p ∈ G i, realSign ((ps j p.1).eval p.2) = s := by
    intro i j
    -- Show {y ∈ C | (ps j y).eval (r i y) = 0} is locally constant on C.
    have hzero_loc : ∀ y₀ ∈ C, ∀ᶠ y in nhdsWithin y₀ C,
        ((ps j y).eval (r i y) = 0) = ((ps j y₀).eval (r i y₀) = 0) := by
      intro y₀ hy₀
      by_cases hz0 : (ps j y₀).eval (r i y₀) = 0
      · -- Complex root persistence around z₀ = (r i y₀ : ℂ).
        set z₀ : ℂ := (r i y₀ : ℂ)
        set qC : Y → ℂ[X] := fun y => (q y).map (algebraMap ℝ ℂ)
        set pC : Y → ℂ[X] := fun y => (ps j y).map (algebraMap ℝ ℂ)
        have hq0_ne : qC y₀ ≠ 0 := Polynomial.map_ne_zero (hqne y₀ hy₀)
        -- Isolate z₀ from all other complex roots of qC y₀
        set others : Finset ℂ := (qC y₀).roots.toFinset.erase z₀
        have hex_η : ∃ η > 0, ∀ w ∈ Metric.closedBall z₀ η,
            w ≠ z₀ → (qC y₀).eval w ≠ 0 := by
          by_cases hone : others.Nonempty
          · set dists := others.image fun w => dist w z₀ / 2
            refine ⟨dists.min' (hone.image _), ?_, fun w hw hne hw0 => ?_⟩
            · refine (Finset.lt_min'_iff dists (hone.image _)).mpr fun d hd => ?_
              rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
              exact half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hw))
            · have hmem : w ∈ others := Finset.mem_erase.mpr
                ⟨hne, Multiset.mem_toFinset.mpr ((mem_roots hq0_ne).mpr hw0)⟩
              have hle : dists.min' (hone.image _) ≤ dist w z₀ / 2 :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
              have hdle : dist w z₀ ≤ dists.min' (hone.image _) := Metric.mem_closedBall.mp hw
              have hpos : 0 < dist w z₀ := dist_pos.mpr hne
              linarith
          · refine ⟨1, one_pos, fun w _ hne hw0 => hone ⟨w, Finset.mem_erase.mpr
              ⟨hne, Multiset.mem_toFinset.mpr ((mem_roots hq0_ne).mpr hw0)⟩⟩⟩
        rcases hex_η with ⟨η₁, hη₁, hiso⟩
        -- Also isolate z₀ from all roots of (qC y₀)' so qC y has ≤ 1 complex root in ball z₀ η.
        -- Complex uniqueness: (qC y₀)'(z₀) ≠ 0, so by Taylor / MVT on Re & Im:
        have hqd0 : (qC y₀).derivative.eval z₀ ≠ 0 := by
          have hz0e : (qC y₀).eval z₀ = 0 := by
            dsimp only [qC, z₀]
            rw [← Complex.ofReal_zero, ← hr_root i hy₀, (q y₀).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
          rw [show (qC y₀).derivative = (q y₀).derivative.map (algebraMap ℝ ℂ) from
            derivative_map (q y₀) (algebraMap ℝ ℂ)]
          exact hqsimple y₀ hy₀ z₀ hz0e
        set d0 := ‖(qC y₀).derivative.eval z₀‖
        have hd0_pos : 0 < d0 := norm_pos_iff.mpr hqd0
        have hd0_cont := Metric.continuousAt_iff.mp
          ((qC y₀).derivative.continuous.continuousAt (x := z₀)) (d0 / 4) (by positivity)
        rcases hd0_cont with ⟨η₂, hη₂, hd0_ball⟩
        set η := min (η₁ / 2) (η₂ / 2)
        have hη : 0 < η := lt_min (half_pos hη₁) (half_pos hη₂)
        have hpC_deg : ∀ y ∈ C, (pC y).natDegree ≤ D := fun y hy =>
          le_trans natDegree_map_le (hpdeg j y hy)
        have hpC_cont : ∀ k ≤ D, ContinuousOn (fun y => (pC y).coeff k) C := fun k hk => by
          have : (fun y => (pC y).coeff k) = fun y => ((ps j y).coeff k : ℂ) := by
            ext y; simp [pC]
          rw [this]; exact Complex.continuous_ofReal.comp_continuousOn (hpcont j k hk)
        have hp0z : (pC y₀).eval z₀ = 0 := by
          dsimp only [pC, z₀]; rw [← Complex.ofReal_zero, ← hz0, (ps j y₀).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
        have hpsph : ∀ w ∈ Metric.sphere z₀ η, (pC y₀).eval w ≠ 0 := by
          intro w hw h0
          have hne : w ≠ z₀ := by
            intro e; rw [e, Metric.mem_sphere, dist_self] at hw; linarith
          have hcb : w ∈ Metric.closedBall z₀ η₁ := by
            rw [Metric.mem_closedBall, Metric.mem_sphere.mp hw]
            have : η ≤ η₁ / 2 := min_le_left _ _
            linarith
          exact hiso w hcb hne (hproot j y₀ hy₀ w h0)
        have hev_pers := poly_root_persistence hpC_deg hpC_cont hy₀ hp0z hη hpsph
        have hev_ri : ∀ᶠ y in nhdsWithin y₀ C, |r i y - r i y₀| < η :=
          ((hr_cont i y₀ hy₀).eventually (Metric.ball_mem_nhds _ hη)).mono fun _ h => by simpa [Real.dist_eq] using h
        -- Ensure (qC y)' stays within d0/4 of (qC y₀)' on closedBall z₀ η
        have hqd_close : ∀ᶠ y in nhdsWithin y₀ C,
            ∀ w ∈ Metric.closedBall z₀ η,
              ‖(qC y).derivative.eval w - (qC y₀).derivative.eval w‖ < d0 / 4 := by
          set R := ‖z₀‖ + η + 1
          have hR1 : 1 ≤ R := by linarith [norm_nonneg z₀]
          set δc := d0 / (8 * ((D + 1 : ℕ) : ℝ) * R ^ D)
          have hδc : 0 < δc := by positivity
          have hdcont : ∀ k ≤ D, ContinuousOn (fun y => (q y).derivative.coeff k) C := by
            intro k hk
            have : (fun y => (q y).derivative.coeff k) =
                fun y => (q y).coeff (k + 1) * ((k : ℝ) + 1) := by
              ext y; exact coeff_derivative (q y) k
            rw [this]
            by_cases hk1 : k + 1 ≤ D
            · exact (hqcont (k + 1) hk1).mul continuousOn_const
            · exact (continuousOn_const (c := (0 : ℝ))).congr fun y hy => by
                rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hqdeg y hy) (by omega)),
                  zero_mul]
          have hevc : ∀ᶠ y in nhdsWithin y₀ C, y ∈ C ∧
              ∀ k ∈ Finset.range (D + 1), |(q y).derivative.coeff k -
                (q y₀).derivative.coeff k| < δc := by
            refine Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩
            rw [Filter.eventually_all_finset]
            intro k hk
            exact ((hdcont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y₀ hy₀).eventually (Metric.ball_mem_nhds _ hδc)).mono fun _ h => by simpa [Real.dist_eq] using h
          refine hevc.mono fun y ⟨hy, hc⟩ w hw => ?_
          have hwR : ‖w‖ ≤ R := by
            have : ‖w - z₀‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
            have : ‖w‖ ≤ ‖z₀‖ + η := by
              calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
                _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
                _ ≤ η + ‖z₀‖ := by linarith
                _ = ‖z₀‖ + η := add_comm _ _
            linarith
          have hd1 : (qC y).derivative.natDegree ≤ D :=
            le_trans (Polynomial.natDegree_derivative_le _)
              (le_trans (Nat.sub_le _ _) (le_trans natDegree_map_le (hqdeg y hy)))
          have hd2 : (qC y₀).derivative.natDegree ≤ D :=
            le_trans (Polynomial.natDegree_derivative_le _)
              (le_trans (Nat.sub_le _ _) (le_trans natDegree_map_le (hqdeg y₀ hy₀)))
          rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd1),
            eval_eq_sum_range' (Nat.lt_succ_of_le hd2), ← Finset.sum_sub_distrib]
          simp only [← sub_mul]
          calc ‖∑ k ∈ Finset.range (D + 1),
                  ((qC y).derivative.coeff k - (qC y₀).derivative.coeff k) * w ^ k‖
              ≤ ∑ k ∈ Finset.range (D + 1),
                  ‖((qC y).derivative.coeff k - (qC y₀).derivative.coeff k) * w ^ k‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.range (D + 1), δc * R ^ D := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hco : ∀ z, (qC z).derivative.coeff k = (((q z).derivative.coeff k : ℝ) : ℂ) :=
                  fun z => by dsimp only [qC]; rw [derivative_map, coeff_map]; rfl
                rw [norm_mul, norm_pow, hco y, hco y₀, ← Complex.ofReal_sub, Complex.norm_real,
                  Real.norm_eq_abs]
                have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact mul_le_mul (le_of_lt (hc k hk))
                  (le_trans (pow_le_pow_left₀ (norm_nonneg w) hwR k) (pow_le_pow_right₀ hR1 hkD))
                  (by positivity) hδc.le
            _ = d0 / 8 := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δc]
                have h1 : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have h2 : R ^ D ≠ 0 := by positivity
                field_simp
            _ < d0 / 4 := by linarith
        refine (Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
          Filter.eventually_and.mpr ⟨hev_pers,
            Filter.eventually_and.mpr ⟨hev_ri, hqd_close⟩⟩⟩).mono
          fun y ⟨hy, ⟨w, hw, hpw0⟩, hri, hqdc⟩ => ?_
        -- Show w = (r i y : ℂ), because qC y vanishes at both w and (r i y : ℂ) in ball z₀ η.
        have hqw0 : (qC y).eval w = 0 := hproot j y hy w hpw0
        set w₁ : ℂ := (r i y : ℂ)
        have hqw1 : (qC y).eval w₁ = 0 := by
          dsimp only [qC, w₁]; rw [← Complex.ofReal_zero, ← hr_root i hy, (q y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
        have hw1_ball : w₁ ∈ Metric.ball z₀ η := by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [w₁, z₀, ← Complex.ofReal_sub, Complex.norm_real] using hri
        have hweq : w = w₁ := by
          by_contra hne
          set A := (qC y₀).derivative.eval z₀
          -- Fundamental theorem of calculus along segment [w₁, w]:
          -- 0 = qC y w - qC y w₁ = (w - w₁) * ∫ t in 0..1, (qC y)'((1-t)w₁ + t w)
          let γ : ℝ → ℂ := fun t => w₁ + (t : ℂ) * (w - w₁)
          have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z₀ η := by
            intro t ⟨ht0, ht1⟩
            have hconv : Convex ℝ (Metric.closedBall z₀ η) := convex_closedBall z₀ η
            have heq : γ t = (1 - t) • w₁ + t • w := by
              simp [γ, Complex.real_smul]; ring
            rw [heq]
            exact hconv (Metric.ball_subset_closedBall hw1_ball)
              (Metric.ball_subset_closedBall hw) (by linarith) ht0 (by linarith)
          have hderiv_seg : ∀ t : ℝ,
              HasDerivAt (fun s : ℝ => (qC y).eval (γ s))
                ((qC y).derivative.eval (γ t) * (w - w₁)) t := by
            intro t
            have h1 : HasDerivAt γ (w - w₁) t := by
              simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - w₁)).const_add w₁
            exact ((qC y).hasDerivAt (γ t)).comp t h1
          have hint_cont : Continuous (fun t : ℝ => (qC y).derivative.eval (γ t) * (w - w₁)) :=
            ((qC y).derivative.continuous.comp (by fun_prop)).mul continuous_const
          have hftc : (∫ t in (0 : ℝ)..1, (qC y).derivative.eval (γ t) * (w - w₁)) =
              (qC y).eval (γ 1) - (qC y).eval (γ 0) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_seg t)
              (hint_cont.intervalIntegrable 0 1)
          have hγ0 : γ 0 = w₁ := by simp [γ]
          have hγ1 : γ 1 = w := by simp [γ]
          rw [hγ1, hγ0, hqw0, hqw1, sub_self, intervalIntegral.integral_mul_const] at hftc
          have hint0 : (∫ t in (0 : ℝ)..1, (qC y).derivative.eval (γ t)) = 0 :=
            (mul_eq_zero.mp hftc).resolve_right (sub_ne_zero.mpr hne)
          have hdiff_int :
              ‖(∫ t in (0 : ℝ)..1, (qC y).derivative.eval (γ t)) - A‖ ≤ d0 / 2 := by
            have hA : A = ∫ _t in (0 : ℝ)..1, A := by simp
            conv_lhs => rw [hA]
            have hc1 : IntervalIntegrable (fun t : ℝ => (qC y).derivative.eval (γ t))
                MeasureTheory.volume 0 1 :=
              ((qC y).derivative.continuous.comp (by fun_prop)).intervalIntegrable 0 1
            rw [← intervalIntegral.integral_sub hc1 intervalIntegrable_const]
            refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
              (C := d0 / 2) fun t ht => ?_) (by simp [abs_of_pos one_pos])
            have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
              rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
            have hcb := hγ_mem t htI
            have h1 := hqdc (γ t) hcb
            have hd2 : dist (γ t) z₀ < η₂ := by
              have : dist (γ t) z₀ ≤ η := Metric.mem_closedBall.mp hcb
              have : η ≤ η₂ / 2 := min_le_right _ _
              linarith
            have h2 : ‖(qC y₀).derivative.eval (γ t) - A‖ < d0 / 4 := by
              simpa [dist_eq_norm, A] using hd0_ball hd2
            calc ‖(qC y).derivative.eval (γ t) - A‖
                = ‖((qC y).derivative.eval (γ t) - (qC y₀).derivative.eval (γ t)) +
                    ((qC y₀).derivative.eval (γ t) - A)‖ := by ring_nf
              _ ≤ ‖(qC y).derivative.eval (γ t) - (qC y₀).derivative.eval (γ t)‖ +
                    ‖(qC y₀).derivative.eval (γ t) - A‖ := norm_add_le _ _
              _ ≤ d0 / 2 := by linarith
          rw [hint0, zero_sub, norm_neg] at hdiff_int
          have : ‖A‖ = d0 := rfl
          linarith
        rw [hweq] at hpw0
        have hy0 : (ps j y).eval (r i y) = 0 := by
          have : (((ps j y).eval (r i y) : ℝ) : ℂ) = 0 := by
            dsimp only [pC, w₁] at hpw0; rw [← hpw0, (ps j y).eval_eq_sum_range, eval_map, eval₂_eq_sum_range]; simp
          exact Complex.ofReal_eq_zero.mp this
        simp [hy0, hz0]
      · -- Nonzero is open by continuity.
        have hcg : ContinuousOn (fun y => (ps j y).eval (r i y)) C :=
          (hp_eval_cont j).comp (continuousOn_id.prodMk (hr_cont i)) (fun y hy => hy)
        have hev := (hcg y₀ hy₀).eventually_ne hz0
        exact hev.mono fun y hy => by simp [hy, hz0]
    by_cases hbase : (ps j y_base).eval (r i y_base) = 0
    · refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h0 : (ps j y).eval (r i y) = 0 := by
        have := loc_const (fun z => (ps j z).eval (r i z) = 0) hzero_loc y hy y_base hy_base
        exact this.mpr hbase
      simp [realSign, h0]
    · refine realSign_eq_of_connected (hG_conn i)
        ((hp_eval_cont j).mono fun p hp => by rcases hp with ⟨y, hy, rfl⟩; exact hy) ?_
      rintro _ ⟨y, hy, rfl⟩ h0
      have := loc_const (fun z => (ps j z).eval (r i z) = 0) hzero_loc y hy y_base hy_base
      exact hbase (this.mp h0)
  -- Collect all graphs and bands that match σ.
  classical
  let allPieces : List (Set (Y × ℝ)) :=
    (List.finRange m).map G ++ (List.finRange (m + 1)).map B
  have hall_conn : ∀ A ∈ allPieces, IsConnected A := by
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_map.mp hA with ⟨i, _, rfl⟩; exact hG_conn i
    · rcases List.mem_map.mp hA with ⟨k, _, rfl⟩; exact hB_conn k
  have hall_const : ∀ A ∈ allPieces, ∀ j : ι,
      ∃ s : ℤ, ∀ p ∈ A, realSign ((ps j p.1).eval p.2) = s := by
    intro A hA j
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_map.mp hA with ⟨i, _, rfl⟩; exact hG_sign i j
    · rcases List.mem_map.mp hA with ⟨k, _, rfl⟩; exact hB_sign k j
  have hall_sub : ∀ A ∈ allPieces, ∀ p ∈ A, p.1 ∈ C ∧ |p.2| < ε := by
    intro A hA p hp
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
      rcases hp with ⟨y, hy, rfl⟩
      exact ⟨hy, abs_lt.mpr (hr_in i hy)⟩
    · rcases List.mem_map.mp hA with ⟨k, _, rfl⟩
      rcases hp with ⟨hy, h1, h2⟩
      have hlh := hlohi k hy
      exact ⟨hy, abs_lt.mpr ⟨lt_of_le_of_lt hlh.1 h1, lt_of_lt_of_le h2 hlh.2.2⟩⟩
  have hall_cover : ∀ p : Y × ℝ, p.1 ∈ C → |p.2| < ε → ∃ A ∈ allPieces, p ∈ A := by
    rintro ⟨y, t⟩ hy ht
    rcases abs_lt.mp ht with ⟨ht1, ht2⟩
    by_cases hroot : ∃ i : Fin m, t = r i y
    · rcases hroot with ⟨i, rfl⟩
      exact ⟨G i, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)),
        ⟨y, hy, rfl⟩⟩
    · -- Let k be the number of i : Fin m with r i y < t
      let Slt : Finset (Fin m) := Finset.univ.filter fun i => r i y < t
      let k : Fin (m + 1) := ⟨Slt.card, Nat.lt_succ_of_le (by simpa using Slt.card_le_univ)⟩
      -- Every i < k has r i y < t, and every i ≥ k has t < r i y
      have hdown : ∀ i j : Fin m, i < j → j ∈ Slt → i ∈ Slt := fun i j hij hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          lt_trans (hr_mono hij hy) (Finset.mem_filter.mp hj).2⟩
      have hSlt_eq : Slt = Finset.univ.filter fun i : Fin m => i.1 < k.1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          have hsub : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) ⊆ Slt := by
            intro j hj
            have hle : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact Fin.ext heq ▸ hi
            · exact hdown j i (Fin.mk_lt_mk.mpr hlt) hi
          have hcard : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1).card = i.1 + 1 := by
            have : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1).image Fin.val =
                Finset.range (i.1 + 1) := by
              ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨j, hj, rfl⟩; omega
              · intro ha; exact ⟨⟨a, by omega⟩, show a ≤ i.1 by omega, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
          have := Finset.card_le_card hsub
          rw [hcard] at this
          exact this
        · have : (Finset.univ.filter fun i : Fin m => i.1 < k.1).image Fin.val =
              Finset.range k.1 := by
            ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      refine ⟨B k, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k)),
        hy, ?_, ?_⟩
      · by_cases hk0 : k.1 = 0
        · simp only [lo, hk0, ↓reduceDIte]; exact ht1
        · simp only [lo, hk0, ↓reduceDIte]
          have hmem : (⟨k.1 - 1, by omega⟩ : Fin m) ∈ Slt := by
            rw [hSlt_eq]; simp [show k.1 - 1 < k.1 by omega]
          exact (Finset.mem_filter.mp hmem).2
      · by_cases hkm : k.1 < m
        · simp only [hi, hkm, ↓reduceDIte]
          have hnmem : (⟨k.1, hkm⟩ : Fin m) ∉ Slt := by
            rw [hSlt_eq]; simp
          have hle : t ≤ r ⟨k.1, hkm⟩ y := not_lt.mp fun hlt =>
            hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact lt_of_le_of_ne hle fun heq => hroot ⟨⟨k.1, hkm⟩, heq⟩
        · simp [hi, hkm, ht2]
  exact ⟨allPieces, fun A hA => ⟨hall_conn A hA, hall_sub A hA, hall_const A hA⟩, hall_cover⟩

end Mo223506Poly

namespace Mo223506Weierstrass

open scoped BigOperators
open Polynomial

lemma monic_list_prod {L : List ℂ[X]} (h : ∀ p ∈ L, p.Monic) : L.prod.Monic := by
  induction L with
  | nil => exact monic_one
  | cons a tl ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/- ### Newton's identities: reconstructing a monic polynomial from power sums of its roots -/

/-- Recursive elementary symmetric values (with alternating signs `a_k = (-1)^k e_k`) from power
sums `s j = ∑_{r} α_r ^ j`: `a_0 = 1`, `a_k = -(1/k) * ∑_{j=1}^k a_{k-j} * s j`. -/
noncomputable def newtonCoeff (s : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => -(((k + 1 : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1),
        have : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
        newtonCoeff s (k - j) * s (j + 1))

lemma newtonCoeff_eq_of_roots : ∀ (roots : List ℂ) (k : ℕ),
    let p : ℂ[X] := (roots.map fun α => X - C α).prod
    let s : ℕ → ℂ := fun j => (roots.map fun α => α ^ j).sum
    k ≤ roots.length → newtonCoeff s k = p.coeff (roots.length - k) := by
  intro roots
  -- Algebraic proof via formal derivative: p' = ∑_{α ∈ roots} p / (X - C α),
  -- equating coeff of X^{m - 1 - k} in p' + ... using induction on roots and strong induction on k.
  set m := roots.length
  set p : ℂ[X] := (roots.map fun α => X - C α).prod
  set s : ℕ → ℂ := fun j => (roots.map fun α => α ^ j).sum
  have hp_monic : p.Monic := monic_list_prod ((List.forall_mem_map).mpr fun α _ => monic_X_sub_C α)
  have hp_deg : p.natDegree = m := by
    have : ∀ L : List ℂ, ((L.map fun α => (X : ℂ[X]) - C α).prod).natDegree = L.length := by
      intro L; induction L with
      | nil => simp
      | cons α tl ih =>
        have hm1 : (X - C α).Monic := monic_X_sub_C α
        have hm2 : ((tl.map fun β => X - C β).prod).Monic :=
          monic_list_prod ((List.forall_mem_map).mpr fun β _ => monic_X_sub_C β)
        rw [List.map_cons, List.prod_cons, hm1.natDegree_mul hm2, natDegree_X_sub_C, ih,
          List.length_cons, add_comm]
    exact this roots
  -- Prove Newton's identity directly for a_k := p.coeff (m - k):
  -- For 0 ≤ k < m: ((k + 1 : ℕ) : ℂ) * p.coeff (m - (k + 1)) + ∑_{j=0}^k p.coeff (m - (k - j)) * s (j + 1) = 0.
  have hnewton : ∀ k < m,
      ((k + 1 : ℕ) : ℂ) * p.coeff (m - (k + 1)) +
        ∑ j ∈ Finset.range (k + 1), p.coeff (m - (k - j)) * s (j + 1) = 0 := by
    -- Induction on roots.
    clear hp_monic hp_deg
    dsimp only [m, p, s]
    induction roots with
    | nil => intro k hk; simp at hk
    | cons α tl ih =>
      intro k hk
      set m0 := tl.length
      set q : ℂ[X] := (tl.map fun β => X - C β).prod
      set s0 : ℕ → ℂ := fun j => (tl.map fun β => β ^ j).sum
      have hq_monic : q.Monic :=
        monic_list_prod ((List.forall_mem_map).mpr fun β _ => monic_X_sub_C β)
      have hq_deg : q.natDegree = m0 := by
        suffices ∀ L : List ℂ, ((L.map fun β => (X : ℂ[X]) - C β).prod).natDegree = L.length from
          this tl
        intro L; induction L with
        | nil => simp
        | cons β tl2 ih2 =>
          rw [List.map_cons, List.prod_cons,
            (monic_X_sub_C β).natDegree_mul
              (monic_list_prod ((List.forall_mem_map).mpr fun γ _ => monic_X_sub_C γ)),
            natDegree_X_sub_C, ih2, List.length_cons, add_comm]
      have hq_top : q.coeff m0 = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
      have hp_eq : ((α :: tl).map fun β => X - C β).prod = (X - C α) * q := by simp [q]
      have hs_eq : ∀ j, ((α :: tl).map fun β => β ^ j).sum = α ^ j + s0 j := fun j => by simp [s0]
      have hml : (α :: tl).length = m0 + 1 := rfl
      have hcoeff : ∀ r ≤ k + 1,
          ((X - C α) * q).coeff (m0 + 1 - r) =
            (if r ≤ m0 then q.coeff (m0 - r) else 0) -
            (if r = 0 then 0 else α * q.coeff (m0 + 1 - r)) := by
        intro r hr
        have hcxm : ∀ n : ℕ, (X * q).coeff n = if n = 0 then 0 else q.coeff (n - 1) := fun n => by
          cases n with
          | zero => simp
          | succ n' => simp
        rw [sub_mul, coeff_sub, hcxm, coeff_C_mul]
        have hm_pos : r ≤ m0 + 1 := by rw [hml] at hk; omega
        by_cases hr0 : r = 0
        · subst hr0
          have hgt : q.natDegree < m0 + 1 := by omega
          simp [coeff_eq_zero_of_natDegree_lt hgt]
        · have hne : m0 + 1 - r + 1 ≠ 0 := by omega
          have h1 : m0 + 1 - r ≠ 0 ∨ r = m0 + 1 := by omega
          by_cases hrm : r ≤ m0
          · have hpos : m0 + 1 - r ≠ 0 := by omega
            have hsub : m0 + 1 - r - 1 = m0 - r := by omega
            simp [hpos, hsub, hrm, hr0]
          · have hreq : r = m0 + 1 := by omega
            subst hreq
            simp
      simp only [hp_eq, hs_eq, hml]
      rw [hcoeff (k + 1) le_rfl]
      have hsum_rw : ∑ j ∈ Finset.range (k + 1),
          ((X - C α) * q).coeff (m0 + 1 - (k - j)) * (α ^ (j + 1) + s0 (j + 1)) =
          (∑ j ∈ Finset.range (k + 1),
            (if k - j ≤ m0 then q.coeff (m0 - (k - j)) else 0) * s0 (j + 1)) +
          (∑ j ∈ Finset.range (k + 1), q.coeff (m0 - (k - j)) * α ^ (j + 1)) -
          (∑ j ∈ Finset.range (k + 1),
            (if k - j = 0 then 0 else α * q.coeff (m0 + 1 - (k - j))) * α ^ (j + 1)) -
          (∑ j ∈ Finset.range (k + 1),
            (if k - j = 0 then 0 else α * q.coeff (m0 + 1 - (k - j))) * s0 (j + 1)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hkm : k - j ≤ m0 := by rw [hml] at hk; omega
        rw [hcoeff (k - j) (by omega)]
        simp only [hkm, ↓reduceIte]
        ring
      rw [hsum_rw]
      -- Telescope the two α-power sums.
      have htel :
          (∑ j ∈ Finset.range (k + 1), q.coeff (m0 - (k - j)) * α ^ (j + 1)) -
          (∑ j ∈ Finset.range (k + 1),
            (if k - j = 0 then 0 else α * q.coeff (m0 + 1 - (k - j))) * α ^ (j + 1)) =
          α * q.coeff (m0 - k) := by
        clear ih
        induction k with
        | zero => simp [hq_top]
        | succ k' ihk =>
          have hk' : k' < (α :: tl).length := by omega
          rw [Finset.sum_range_succ' (fun j => q.coeff (m0 - (k' + 1 - j)) * α ^ (j + 1))]
          rw [Finset.sum_range_succ (fun j =>
            (if k' + 1 - j = 0 then 0 else α * q.coeff (m0 + 1 - (k' + 1 - j))) * α ^ (j + 1))]
          simp only [Nat.sub_self, ↓reduceIte, zero_mul, add_zero, Nat.sub_zero, zero_add, pow_one]
          have hmatch : ∑ j ∈ Finset.range (k' + 1),
              q.coeff (m0 - (k' + 1 - (j + 1))) * α ^ (j + 1 + 1) =
              ∑ j ∈ Finset.range (k' + 1),
                (if k' + 1 - j = 0 then 0 else α * q.coeff (m0 + 1 - (k' + 1 - j))) *
                  α ^ (j + 1) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hne : k' + 1 - j ≠ 0 := by omega
            have h1 : k' + 1 - (j + 1) = k' - j := by omega
            have h2 : m0 + 1 - (k' + 1 - j) = m0 - (k' - j) := by rw [hml] at hk; omega
            simp only [hne, ↓reduceIte, h1, h2, pow_succ]; ring
          rw [hmatch]; ring
      -- Simplify the α * s0 sum using ih (for k - 1 when k ≥ 1).
      have hα_part :
          -((k + 1 : ℕ) : ℂ) * (α * q.coeff (m0 + 1 - (k + 1))) + α * q.coeff (m0 - k) -
          (∑ j ∈ Finset.range (k + 1),
            (if k - j = 0 then 0 else α * q.coeff (m0 + 1 - (k - j))) * s0 (j + 1)) = 0 := by
        have hsub0 : m0 + 1 - (k + 1) = m0 - k := by omega
        rw [hsub0]
        cases k with
        | zero => simp
        | succ k' =>
          have hk'm : k' < m0 := by rw [hml] at hk; omega
          have hih' := ih k' hk'm
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, ↓reduceIte, zero_mul, add_zero]
          have hsrw : ∑ j ∈ Finset.range (k' + 1),
              (if k' + 1 - j = 0 then 0 else α * q.coeff (m0 + 1 - (k' + 1 - j))) *
                s0 (j + 1) =
              α * ∑ j ∈ Finset.range (k' + 1), q.coeff (m0 - (k' - j)) * s0 (j + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hne : k' + 1 - j ≠ 0 := by omega
            have h2 : m0 + 1 - (k' + 1 - j) = m0 - (k' - j) := by omega
            simp only [hne, ↓reduceIte, h2]; ring
          rw [hsrw]
          have hcast : ((k' + 1 + 1 : ℕ) : ℂ) = ((k' + 1 : ℕ) : ℂ) + 1 := by
            push_cast; ring
          rw [hcast]
          have hsub1 : m0 - (k' + 1) = m0 - (k' + 1) := rfl
          calc -(((k' + 1 : ℕ) : ℂ) + 1) * (α * q.coeff (m0 - (k' + 1))) +
                α * q.coeff (m0 - (k' + 1)) -
                α * ∑ j ∈ Finset.range (k' + 1), q.coeff (m0 - (k' - j)) * s0 (j + 1)
              = -α * (((k' + 1 : ℕ) : ℂ) * q.coeff (m0 - (k' + 1)) +
                  ∑ j ∈ Finset.range (k' + 1), q.coeff (m0 - (k' - j)) * s0 (j + 1)) := by ring
            _ = 0 := by rw [hih', mul_zero]
      -- Simplify the main q-part (using ih k when k < m0, or evaluating q(β) = 0 when k = m0).
      have hq_part :
          ((k + 1 : ℕ) : ℂ) * (if k + 1 ≤ m0 then q.coeff (m0 - (k + 1)) else 0) +
          (∑ j ∈ Finset.range (k + 1),
            (if k - j ≤ m0 then q.coeff (m0 - (k - j)) else 0) * s0 (j + 1)) = 0 := by
        have hsimpl : ∑ j ∈ Finset.range (k + 1),
            (if k - j ≤ m0 then q.coeff (m0 - (k - j)) else 0) * s0 (j + 1) =
            ∑ j ∈ Finset.range (k + 1), q.coeff (m0 - (k - j)) * s0 (j + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have : k - j ≤ m0 := by rw [hml] at hk; omega
          simp [this]
        rw [hsimpl]
        by_cases hkm : k + 1 ≤ m0
        · simp only [hkm, ↓reduceIte]
          exact ih k (by omega)
        · have hkeq : k = m0 := by rw [hml] at hk; omega
          rw [hkeq]
          simp only [show ¬ m0 + 1 ≤ m0 by omega, ↓reduceIte, mul_zero, zero_add]
          -- ∑_{j=0}^k q.coeff j * (∑_{β ∈ tl} β^(j+1)) = ∑_{β ∈ tl} β * q.eval β = 0.
          have hswap : ∀ L : List ℂ,
              (∀ β ∈ L, q.eval β = 0) →
              ∑ j ∈ Finset.range (k + 1), q.coeff (k - (k - j)) *
                (L.map fun β => β ^ (j + 1)).sum = 0 := by
            intro L hL
            induction L with
            | nil => simp
            | cons β L' ihL =>
              simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
              rw [ihL (fun γ hγ => hL γ (List.mem_cons_of_mem _ hγ)), add_zero]
              have hβ : q.eval β = 0 := hL β List.mem_cons_self
              have hev : ∑ j ∈ Finset.range (k + 1), q.coeff (k - (k - j)) * β ^ (j + 1) =
                  β * q.eval β := by
                rw [eval_eq_sum_range' (show q.natDegree < k + 1 by omega), Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [show k - (k - j) = j by omega, pow_succ]; ring
              rw [hev, hβ, mul_zero]
          rw [← hkeq]; refine hswap tl fun β hβ => ?_
          have hdvd : X - C β ∣ q := List.dvd_prod (List.mem_map_of_mem hβ)
          exact dvd_iff_isRoot.mp hdvd
      have hk10 : k + 1 ≠ 0 := by omega
      simp only [hk10, ↓reduceIte]
      linear_combination hq_part + hα_part + htel
  -- Conclude newtonCoeff s k = p.coeff (m - k) by strong induction on k.
  suffices ∀ k, k ≤ m → newtonCoeff s k = p.coeff (m - k) from this
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk
    cases k with
    | zero =>
      simp only [newtonCoeff, Nat.sub_zero]
      rw [← hp_deg]; exact hp_monic.leadingCoeff.symm
    | succ k' =>
      have hk'm : k' < m := by omega
      have hnew := hnewton k' hk'm
      simp only [newtonCoeff]
      have hsrw : ∑ j ∈ Finset.range (k' + 1), newtonCoeff s (k' - j) * s (j + 1) =
          ∑ j ∈ Finset.range (k' + 1), p.coeff (m - (k' - j)) * s (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ihk (k' - j) (by omega) (by omega)]
      rw [hsrw]
      have hne : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : ∑ j ∈ Finset.range (k' + 1), p.coeff (m - (k' - j)) * s (j + 1) =
          -(((k' + 1 : ℕ) : ℂ) * p.coeff (m - (k' + 1))) :=
        eq_neg_of_add_eq_zero_right hnew
      rw [heq, mul_neg, neg_neg, inv_mul_cancel_left₀ hne]

/- ### 1D logarithmic residue formula for power sums of zeros in a disc -/

/-- Factor a holomorphic function on a neighborhood of `closedBall 0 ε` with no zeros on
`sphere 0 ε` as `(∏_{α ∈ roots} (w - α)) * u w` with all `α ∈ ball 0 ε` and `u` nonvanishing
on a neighborhood of `closedBall 0 ε`. -/
lemma factor_zeros_in_ball {h : ℂ → ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hsph : ∀ w ∈ Metric.sphere (0 : ℂ) ε, h w ≠ 0) :
    ∃ (roots : List ℂ) (u : ℂ → ℂ) (R₁ : ℝ),
      ε < R₁ ∧ R₁ ≤ R ∧
      (∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε) ∧
      DifferentiableOn ℂ u (Metric.ball 0 R₁) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) ε, u w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R₁,
        h w = ((roots.map fun α => X - C α).prod).eval w * u w) := by
  have hana : AnalyticOnNhd ℂ h (Metric.ball 0 R) := hh.analyticOnNhd Metric.isOpen_ball
  have hnot_zero : ∀ w ∈ Metric.ball (0 : ℂ) R, ¬ h =ᶠ[nhds w] 0 := by
    intro w hw h0
    have heq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hw h0
    have hmem : (ε : ℂ) ∈ Metric.sphere (0 : ℂ) ε := by simp [abs_of_pos hε]
    have hmemB : (ε : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [abs_of_pos hε, hεR]
    exact hsph (ε : ℂ) hmem (heq hmemB)
  -- The zeros of h in closedBall 0 ε are isolated, hence finite by compactness.
  have hfin : {w ∈ Metric.closedBall (0 : ℂ) ε | h w = 0}.Finite := by
    set Z := {w ∈ Metric.closedBall (0 : ℂ) ε | h w = 0}
    have hiso : ∀ w ∈ Metric.closedBall (0 : ℂ) ε,
        ∃ r > 0, ∀ z ∈ Metric.ball w r, z ≠ w → h z ≠ 0 := by
      intro w hw
      have hwB : w ∈ Metric.ball (0 : ℂ) R :=
        Metric.closedBall_subset_ball hεR hw
      rcases (hana w hwB).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact (hnot_zero w hwB h0).elim
      · rw [eventually_nhdsWithin_iff] at hne
        rcases Metric.eventually_nhds_iff.mp hne with ⟨r, hr, hball⟩
        exact ⟨r, hr, fun z hz hzw => hball hz hzw⟩
    choose rf hrpos hriso using hiso
    obtain ⟨F, hFcov⟩ := (isCompact_closedBall (0 : ℂ) ε).elim_nhds_subcover'
      (fun w hw => Metric.ball w (rf w hw))
      (fun w hw => Metric.ball_mem_nhds w (hrpos w hw))
    have hZsub : Z ⊆ (F.image Subtype.val : Set ℂ) := by
      intro z ⟨hzcb, hz0⟩
      rcases Set.mem_iUnion₂.mp (hFcov hzcb) with ⟨w, hwF, hzw⟩
      by_cases hzweq : z = w.1
      · rw [hzweq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hwF)
      · exact (hriso w.1 w.2 z hzw hzweq hz0).elim
    exact (F.image Subtype.val).finite_toSet.subset hZsub
  -- Divide out each zero (with multiplicity = meromorphic/analytic order) one by one.
  have hdiv_one : ∀ {g : ℂ → ℂ} {R' : ℝ}, ε < R' →
      DifferentiableOn ℂ g (Metric.ball 0 R') →
      (∀ w ∈ Metric.sphere (0 : ℂ) ε, g w ≠ 0) →
      ∀ α ∈ Metric.ball (0 : ℂ) ε, g α = 0 →
      ∃ (k : ℕ) (g₁ : ℂ → ℂ), 1 ≤ k ∧
        DifferentiableOn ℂ g₁ (Metric.ball 0 R') ∧
        g₁ α ≠ 0 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) R', g w = (w - α) ^ k * g₁ w := by
    intro g R' hεR' hg hgs α hα hgα
    have hga : AnalyticOnNhd ℂ g (Metric.ball 0 R') := hg.analyticOnNhd Metric.isOpen_ball
    have hαB : α ∈ Metric.ball (0 : ℂ) R' :=
      Metric.ball_subset_ball hεR'.le hα
    have hne_order : analyticOrderAt g α ≠ ⊤ := fun htop => by
      have h0 : g =ᶠ[nhds α] 0 := analyticOrderAt_eq_top.mp htop
      have heq := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) R').isPreconnected hαB h0
      exact hgs (ε : ℂ) (by simp [abs_of_pos hε])
        (heq (by simp [abs_of_pos hε, hεR']))
    set k := analyticOrderNatAt g α
    obtain ⟨g₀, hg₀a, hg₀ne, hg₀eq⟩ := (hga α hαB).analyticOrderAt_ne_top.mp hne_order
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      have hself : g α = (α - α) ^ k * g₀ α := hg₀eq.self_of_nhds
      rw [hkz, pow_zero, one_mul, hgα] at hself
      exact hg₀ne hself.symm
    -- Define g₁ globally on ball 0 R' by dslope^[k] (or piecewise g(w)/(w-α)^k and g₀(α)).
    classical
    let g₁ : ℂ → ℂ := fun w => if w = α then g₀ α else g w / (w - α) ^ k
    have hg₁_nhds : g₁ =ᶠ[nhds α] g₀ := by
      refine hg₀eq.mono fun w hw => ?_
      by_cases hwa : w = α
      · simp [g₁, hwa]
      · have hne : (w - α) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hwa)
        dsimp only [g₁] at hw ⊢; rw [if_neg hwa, hw, smul_eq_mul, mul_div_cancel_left₀ _ hne]
    have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 R') := by
      intro w hw
      by_cases hwa : w = α
      · subst hwa
        exact (hg₀a.differentiableAt.congr_of_eventuallyEq hg₁_nhds).differentiableWithinAt
      · have hda : DifferentiableAt ℂ (fun z => g z / (z - α) ^ k) w :=
          (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).div
            ((differentiableAt_id.sub (differentiableAt_const α)).pow k)
            (pow_ne_zero k (sub_ne_zero.mpr hwa))
        have hev : g₁ =ᶠ[nhds w] fun z => g z / (z - α) ^ k :=
          (eventually_ne_nhds hwa).mono fun z hz => by simp [g₁, hz]
        exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
    refine ⟨k, g₁, hk1, hg₁_diff, by simp [g₁, hg₀ne], fun w hw => ?_⟩
    by_cases hwa : w = α
    · subst hwa; simp [hgα, zero_pow (show k ≠ 0 by omega)]
    · have hne : (w - α) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hwa)
      simp only [g₁, hwa, ↓reduceIte, mul_div_cancel₀ _ hne]
  -- Induct on the finite zero set hfin.toFinset.
  suffices ∀ (Z : Finset ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (Metric.ball 0 R) →
      (∀ w ∈ Metric.sphere (0 : ℂ) ε, g w ≠ 0) →
      (∀ w ∈ Metric.closedBall (0 : ℂ) ε, g w = 0 → w ∈ Z) →
      ∃ (roots : List ℂ) (u : ℂ → ℂ),
        (∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε) ∧
        DifferentiableOn ℂ u (Metric.ball 0 R) ∧
        (∀ w ∈ Metric.closedBall (0 : ℂ) ε, u w ≠ 0) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) R,
          g w = ((roots.map fun α => X - C α).prod).eval w * u w) by
    obtain ⟨roots, u, hr1, hu1, hu2, hu3⟩ :=
      this hfin.toFinset h hh hsph (fun w hw h0 => hfin.mem_toFinset.mpr ⟨hw, h0⟩)
    exact ⟨roots, u, R, hεR, le_rfl, hr1, hu1, hu2, hu3⟩
  classical
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro g hg _ hZ
    refine ⟨[], g, fun _ h => (List.not_mem_nil h).elim, hg, fun w hw h0 => (Finset.notMem_empty w (hZ w hw h0)).elim, fun w _ => ?_⟩
    simp
  | insert α Z' hαnot ih =>
    intro g hg hgs hZ
    by_cases hαin : α ∈ Metric.ball (0 : ℂ) ε ∧ g α = 0
    · obtain ⟨k, g₁, hk1, hg₁, hg₁α, hgeq⟩ := hdiv_one hεR hg hgs α hαin.1 hαin.2
      have hg₁s : ∀ w ∈ Metric.sphere (0 : ℂ) ε, g₁ w ≠ 0 := by
        intro w hw h0
        have hwB : w ∈ Metric.ball (0 : ℂ) R :=
          Metric.closedBall_subset_ball hεR (Metric.sphere_subset_closedBall hw)
        exact hgs w hw (by rw [hgeq w hwB, h0, mul_zero])
      have hg₁Z : ∀ w ∈ Metric.closedBall (0 : ℂ) ε, g₁ w = 0 → w ∈ Z' := by
        intro w hw h0
        have hwa : w ≠ α := fun e => hg₁α (e ▸ h0)
        have hwB : w ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hεR hw
        have hgw : g w = 0 := by rw [hgeq w hwB, h0, mul_zero]
        exact (Finset.mem_insert.mp (hZ w hw hgw)).resolve_left hwa
      obtain ⟨roots', u, hr', hu1, hu2, hu3⟩ := ih g₁ hg₁ hg₁s hg₁Z
      refine ⟨List.replicate k α ++ roots', u, ?_, hu1, hu2, fun w hw => ?_⟩
      · intro β hβ
        rcases List.mem_append.mp hβ with h1 | h2
        · rw [List.eq_of_mem_replicate h1]; exact hαin.1
        · exact hr' β h2
      · rw [hgeq w hw, hu3 w hw, List.map_append, List.prod_append, eval_mul, List.map_replicate,
          List.prod_replicate, eval_pow, eval_sub, eval_X, eval_C, mul_assoc]
    · refine ih g hg hgs fun w hw hgw => ?_
      rcases Finset.mem_insert.mp (hZ w hw hgw) with rfl | hmem
      · exfalso; apply hαin
        refine ⟨?_, hgw⟩
        rw [Metric.mem_ball]
        exact lt_of_le_of_ne (Metric.mem_closedBall.mp hw) fun e =>
          hgs w (Metric.mem_sphere.mpr e) hgw
      · exact hmem

/-- Power-sum logarithmic residue formula on `C(0, ε)`. -/
lemma circleIntegral_logDeriv_pow {h : ℂ → ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (_hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    {roots : List ℂ} {u : ℂ → ℂ}
    (hroots : ∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 R))
    (hunz : ∀ w ∈ Metric.closedBall (0 : ℂ) ε, u w ≠ 0)
    (hfac : ∀ w ∈ Metric.ball (0 : ℂ) R,
      h w = ((roots.map fun α => X - C α).prod).eval w * u w)
    (k : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ w in C((0 : ℂ), ε), w ^ k * (deriv h w / h w)) =
      (roots.map fun α => α ^ k).sum := by
  set P : ℂ[X] := (roots.map fun α => X - C α).prod
  have hlog : ∀ w ∈ Metric.sphere (0 : ℂ) ε,
      w ^ k * (deriv h w / h w) =
        (∑ i : Fin roots.length, (w - roots.get i)⁻¹ • w ^ k) +
          w ^ k * (deriv u w / u w) := by
    intro w hw
    have hwB : w ∈ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hεR (Metric.sphere_subset_closedBall hw)
    have hPne : ∀ α ∈ roots, w - α ≠ 0 := fun α hα e => by
      have : w = α := sub_eq_zero.mp e
      have h1 : ‖w‖ = ε := by simpa using hw
      have h2 : ‖α‖ < ε := by simpa using hroots α hα
      rw [this] at h1; linarith
    have hPev_ne : P.eval w ≠ 0 := by
      have : P.eval w = (roots.map fun α => w - α).prod := by
        suffices ∀ L : List ℂ, ((L.map fun α => X - C α).prod).eval w = (L.map fun α => w - α).prod from
          this roots
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp [ih]
      rw [this]
      exact List.prod_ne_zero fun h0 => by
        rcases List.mem_map.mp h0 with ⟨α, hα, he⟩
        exact hPne α hα he
    have huw_ne : u w ≠ 0 := hunz w (Metric.sphere_subset_closedBall hw)
    have hu_da : HasDerivAt u (deriv u w) w :=
      (hu.differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).hasDerivAt
    have hh_da : HasDerivAt h (P.derivative.eval w * u w + P.eval w * deriv u w) w := by
      have hmul := (P.hasDerivAt w).mul hu_da
      exact hmul.congr_of_eventuallyEq
        ((Filter.eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds hwB)).mono fun z hz =>
          hfac z hz)
    have hP_log : P.derivative.eval w / P.eval w =
        ∑ i : Fin roots.length, (w - roots.get i)⁻¹ := by
      clear hfac hh_da hPev_ne; dsimp only [P]
      induction roots with
      | nil => simp
      | cons a tl ih =>
        have hane : w - a ≠ 0 := hPne a List.mem_cons_self
        set Q : ℂ[X] := (tl.map fun α => X - C α).prod
        have hQne : Q.eval w ≠ 0 := by
          have : Q.eval w = (tl.map fun α => w - α).prod := by
            dsimp only [Q]; clear ih hPne hroots
            induction tl with
            | nil => simp
            | cons b tl2 ih2 => simp [ih2]
          rw [this]
          exact List.prod_ne_zero fun h0 => by
            rcases List.mem_map.mp h0 with ⟨α, hα, he⟩
            exact hPne α (List.mem_cons_of_mem _ hα) he
        simp only [List.map_cons, List.prod_cons, derivative_mul, derivative_sub, derivative_X,
          derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
        have hsplit : (Q.eval w + (w - a) * Q.derivative.eval w) / ((w - a) * Q.eval w) =
            (w - a)⁻¹ + Q.derivative.eval w / Q.eval w := by
          field_simp
        rw [hsplit, ih (fun α hα => hroots α (List.mem_cons_of_mem _ hα)) (fun α hα => hPne α (List.mem_cons_of_mem _ hα)), ]
        have hfin : (∑ i : Fin (a :: tl).length, (w - (a :: tl).get i)⁻¹) = (w - a)⁻¹ + ∑ i : Fin tl.length, (w - tl.get i)⁻¹ := Fin.sum_univ_succ _
        rw [hfin]
    rw [hh_da.deriv, hfac w hwB]
    have hdiv : (P.derivative.eval w * u w + P.eval w * deriv u w) / (P.eval w * u w) =
        P.derivative.eval w / P.eval w + deriv u w / u w := by
      field_simp
    rw [hdiv, hP_log, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_eq_mul, mul_comm]
  -- Integrate term by term around C(0, ε).
  rw [circleIntegral.integral_congr hε.le hlog]
  -- Continuity/integrability of each piece
  have h1_int : ∀ i : Fin roots.length,
      CircleIntegrable (fun w : ℂ => (w - roots.get i)⁻¹ • w ^ k) 0 ε := fun i => by
    refine ContinuousOn.circleIntegrable hε.le ?_
    refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw e => ?_).smul
      (continuousOn_id.pow k)
    have h1 : ‖w‖ = ε := by simpa using hw
    have h2 : ‖roots.get i‖ < ε := by simpa using hroots _ (List.get_mem _ i)
    rw [show w = roots.get i from sub_eq_zero.mp e] at h1; linarith
  -- u'/u is holomorphic on an open neighborhood of closedBall 0 ε.
  have hex_r1 : ∃ r₁, ε < r₁ ∧ r₁ ≤ R ∧ ∀ w ∈ Metric.ball (0 : ℂ) r₁, u w ≠ 0 := by
    by_contra hnot
    -- Compactness of closedBall 0 ε: cover by open balls in ball 0 R where u ≠ 0
    have hopen : IsOpen {w ∈ Metric.ball (0 : ℂ) R | u w ≠ 0} := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwB, huw⟩
      have hca : ContinuousAt u w :=
        (hu.differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).continuousAt
      obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hwB
      obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.eventually_nhds_iff.mp (hca.eventually_ne huw)
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz =>
        ⟨hb1 (show dist z w < δ₁ from lt_of_lt_of_le hz (min_le_left _ _)), hb2 (show dist z w < δ₂ from lt_of_lt_of_le hz (min_le_right _ _))⟩⟩
    obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) ε).exists_thickening_subset_open hopen
      (fun w hw => ⟨Metric.closedBall_subset_ball hεR hw, hunz w hw⟩)
    refine hnot ⟨min (ε + δ / 2) R, lt_min (by linarith) hεR, min_le_right _ _, fun w hw => ?_⟩
    have hw1 : ‖w‖ < ε + δ / 2 := by
      have : ‖w‖ < min (ε + δ / 2) R := by simpa using hw
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hmem : w ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) ε) := by
      rw [Metric.mem_thickening_iff]
      by_cases hwε : ‖w‖ ≤ ε
      · exact ⟨w, by simpa using hwε, by simpa using hδ⟩
      · have hwpos : 0 < ‖w‖ := lt_trans hε (not_le.mp hwε)
        refine ⟨((ε / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (div_pos hε hwpos), div_mul_cancel₀ _ hwpos.ne']
        · have : w - ((ε / ‖w‖ : ℝ) : ℂ) * w = ((1 - ε / ‖w‖ : ℝ) : ℂ) * w := by
            push_cast; ring
          rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ((div_le_one hwpos).mpr (not_le.mp hwε).le)),
            sub_mul, one_mul, div_mul_cancel₀ _ hwpos.ne']
          linarith
    exact (hthick hmem).2
  rcases hex_r1 with ⟨r₁, hεr₁, hr₁R, hur₁⟩
  have hu_smooth : ContDiffOn ℂ ⊤ u (Metric.ball 0 R) := hu.contDiffOn Metric.isOpen_ball
  have hdu_diff : DifferentiableOn ℂ (deriv u) (Metric.ball 0 R) := by
    have hcd : ContDiffOn ℂ 2 u (Metric.ball 0 R) := hu.contDiffOn Metric.isOpen_ball
    intro w hw
    exact ((hcd.deriv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero) w hw
  have hg2_diff : DifferentiableOn ℂ (fun w : ℂ => w ^ k * (deriv u w / u w))
      (Metric.ball 0 r₁) := by
    refine (differentiableOn_id.pow k).mul ?_
    exact (hdu_diff.mono (Metric.ball_subset_ball hr₁R)).div
      (hu.mono (Metric.ball_subset_ball hr₁R)) hur₁
  have hg2_dc : DiffContOnCl ℂ (fun w : ℂ => w ^ k * (deriv u w / u w)) (Metric.ball 0 ε) :=
    ⟨hg2_diff.mono (Metric.ball_subset_ball hεr₁.le),
     hg2_diff.continuousOn.mono (by
       rw [closure_ball (0 : ℂ) hε.ne']
       exact Metric.closedBall_subset_ball hεr₁)⟩
  have h2_zero : (∮ w in C((0 : ℂ), ε), w ^ k * (deriv u w / u w)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε.le Set.countable_empty
      (hg2_diff.continuousOn.mono (Metric.closedBall_subset_ball hεr₁)) fun w hw =>
      hg2_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hεr₁.le (Set.sdiff_subset hw)))
  have h2_int : CircleIntegrable (fun w : ℂ => w ^ k * (deriv u w / u w)) 0 ε :=
    (hg2_diff.continuousOn.mono fun w hw =>
      Metric.closedBall_subset_ball hεr₁ (Metric.sphere_subset_closedBall hw)).circleIntegrable
      hε.le
  have hsum_int : CircleIntegrable
      (fun w : ℂ => ∑ i : Fin roots.length, (w - roots.get i)⁻¹ • w ^ k) 0 ε := by
    have hs := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (Finset.univ : Finset (Fin roots.length))
      (f := fun i θ => (circleMap 0 ε θ - roots.get i)⁻¹ • circleMap 0 ε θ ^ k)
      (fun i _ => h1_int i)
    exact hs.congr fun θ _ => by simp only [Finset.sum_apply]
  rw [circleIntegral.integral_add hsum_int h2_int, h2_zero, add_zero]
  have hsum_eq : (∮ w in C((0 : ℂ), ε), ∑ i : Fin roots.length, (w - roots.get i)⁻¹ • w ^ k) =
      ∑ i : Fin roots.length, (2 * (Real.pi : ℂ) * Complex.I) * (roots.get i) ^ k := by
    trans ∑ i : Fin roots.length, ∮ w in C((0 : ℂ), ε), (w - roots.get i)⁻¹ • w ^ k
    · simp only [circleIntegral, Finset.smul_sum]
      refine intervalIntegral.integral_finsetSum fun i _ => ?_
      have hci : ContinuousOn (fun θ : ℝ => deriv (circleMap (0 : ℂ) ε) θ •
          ((circleMap (0 : ℂ) ε θ - roots.get i)⁻¹ • circleMap (0 : ℂ) ε θ ^ k))
          (Set.uIcc 0 (2 * Real.pi)) := ContinuousOn.smul
          (s := Set.uIcc 0 (2 * Real.pi))
          (f := fun θ => deriv (circleMap (0 : ℂ) ε) θ)
          (g := fun θ => (circleMap (0 : ℂ) ε θ - roots.get i)⁻¹ • circleMap (0 : ℂ) ε θ ^ k)
          (by
            have hd : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) ε) θ = circleMap 0 ε θ * Complex.I :=
              deriv_circleMap 0 ε
            simp_rw [hd]; exact ((continuous_circleMap 0 ε).mul continuous_const).continuousOn)
          (fun θ _ => (((ContinuousAt.sub (continuous_circleMap 0 ε).continuousAt continuousAt_const).inv₀
            (by
              intro e
              have h1 : ‖circleMap (0 : ℂ) ε θ‖ = ε := by
                simpa using circleMap_mem_sphere (0 : ℂ) hε.le θ
              have h2 : ‖roots.get i‖ < ε := by
                simpa using hroots _ (List.get_mem _ i)
              have he : circleMap (0 : ℂ) ε θ = roots.get i := sub_eq_zero.mp e
              rw [he] at h1
              exact (ne_of_lt h2) h1)).smul
            ((continuous_circleMap 0 ε).pow k).continuousAt).continuousWithinAt)
      exact hci.intervalIntegrable
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hdc : DiffContOnCl ℂ (fun w : ℂ => w ^ k) (Metric.ball 0 ε) :=
        ⟨differentiableOn_id.pow k, (continuous_id.pow k).continuousOn⟩
      simpa [smul_eq_mul] using hdc.circleIntegral_sub_inv_smul (hroots _ (List.get_mem _ i))
  rw [hsum_eq, ← Finset.mul_sum, inv_mul_cancel_left₀]
  · rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) fun i h1 h2 => by simp
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero

/- ### Holomorphic real-on-real functions on open polydiscs `Metric.ball 0 R ⊂ Fin d → ℂ` -/

def realVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i => (x i : ℂ)

lemma realVec_mem_ball {d : ℕ} {x : Fin d → ℝ} {R : ℝ} (hR : 0 < R) :
    realVec x ∈ Metric.ball (0 : Fin d → ℂ) R ↔ ∀ i, |x i| < R := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
  simp [realVec, Complex.norm_real]

def HoloReal (d : ℕ) (R : ℝ) : Set ((Fin d → ℂ) → ℂ) :=
  {f | DifferentiableOn ℂ f (Metric.ball 0 R) ∧
    ∀ x : Fin d → ℝ, (∀ i, |x i| < R) → (f (realVec x)).im = 0}

lemma holoReal_mono {d : ℕ} {R₁ R₂ : ℝ} (hle : R₁ ≤ R₂) :
    HoloReal d R₂ ⊆ HoloReal d R₁ := fun _ ⟨hd, hr⟩ =>
  ⟨hd.mono (Metric.ball_subset_ball hle), fun x hx => hr x fun i => lt_of_lt_of_le (hx i) hle⟩

lemma holoReal_const_real {d : ℕ} {R : ℝ} (c : ℝ) :
    (fun _ : Fin d → ℂ => (c : ℂ)) ∈ HoloReal d R :=
  ⟨differentiableOn_const _, fun _ _ => Complex.ofReal_im c⟩

lemma holoReal_add {d : ℕ} {R : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : f ∈ HoloReal d R) (hg : g ∈ HoloReal d R) :
    (fun z => f z + g z) ∈ HoloReal d R :=
  ⟨hf.1.add hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩

lemma holoReal_sub {d : ℕ} {R : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : f ∈ HoloReal d R) (hg : g ∈ HoloReal d R) :
    (fun z => f z - g z) ∈ HoloReal d R :=
  ⟨hf.1.sub hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩

lemma holoReal_neg {d : ℕ} {R : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hf : f ∈ HoloReal d R) : (fun z => -f z) ∈ HoloReal d R :=
  ⟨hf.1.neg, fun x hx => by simp [hf.2 x hx]⟩

lemma holoReal_mul {d : ℕ} {R : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : f ∈ HoloReal d R) (hg : g ∈ HoloReal d R) :
    (fun z => f z * g z) ∈ HoloReal d R :=
  ⟨hf.1.mul hg.1, fun x hx => by simp [Complex.mul_im, hf.2 x hx, hg.2 x hx]⟩

lemma holoReal_conj {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : f ∈ HoloReal (d + 1) R) {x : Fin d → ℝ} (hx : ∀ i, |x i| < R)
    {w : ℂ} (hw : ‖w‖ < R) :
    f (Fin.snoc (realVec x) (starRingEnd ℂ w)) =
      starRingEnd ℂ (f (Fin.snoc (realVec x) w)) := by
  let g : ℂ → ℂ := fun ζ => f (Fin.snoc (realVec x) ζ)
  let gbar : ℂ → ℂ := fun ζ => starRingEnd ℂ (g (starRingEnd ℂ ζ))
  have hsnoc_mem : ∀ {ζ : ℂ}, ‖ζ‖ < R → Fin.snoc (realVec x) ζ ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hζ
    · simpa [realVec, Complex.norm_real] using hx j
  have hsnoc_diff : ∀ ζ : ℂ, DifferentiableAt ℂ (fun ξ : ℂ => (Fin.snoc (realVec x) ξ : Fin (d + 1) → ℂ)) ζ := by
    intro ζ
    rw [differentiableAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := fun ζ hζ =>
    ((hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hsnoc_mem (by simpa using hζ)))).comp ζ (hsnoc_diff ζ)).differentiableWithinAt
  have hgbar_diff : DifferentiableOn ℂ gbar (Metric.ball 0 R) := by
    intro ζ hζ
    have hζc : starRingEnd ℂ ζ ∈ Metric.ball (0 : ℂ) R := by simpa using hζ
    have hda : HasDerivAt g (deriv g (starRingEnd ℂ ζ)) (starRingEnd ℂ ζ) :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζc)).hasDerivAt
    have hda2 : HasDerivAt gbar (starRingEnd ℂ (deriv g (starRingEnd ℂ ζ))) ζ := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hda ⊢
      have hcont : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) {0}ᶜ)
          (nhdsWithin (0 : ℂ) {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall fun t ht => (map_ne_zero (starRingEnd ℂ)).mpr ht)⟩
        have hc0 : Filter.Tendsto (starRingEnd ℂ) (nhds (0 : ℂ)) (nhds (starRingEnd ℂ 0)) :=
          Complex.continuous_conj.continuousAt.tendsto
        rw [map_zero] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      have hcomp := (Complex.continuous_conj.continuousAt.tendsto.comp (hda.comp hcont))
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply, gbar, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        Complex.conj_conj]
    exact hda2.differentiableAt.differentiableWithinAt
  have hdiff_ana : AnalyticOnNhd ℂ (fun ζ => g ζ - gbar ζ) (Metric.ball 0 R) :=
    (hg_diff.sub hgbar_diff).analyticOnNhd Metric.isOpen_ball
  have hreal_zero : ∀ t : ℝ, |t| < R → g (t : ℂ) - gbar (t : ℂ) = 0 := by
    intro t ht
    have hvec : Fin.snoc (realVec x) (t : ℂ) = realVec (Fin.snoc x t) := by
      ext i; refine Fin.lastCases (by simp [realVec]) (fun j => by simp [realVec]) i
    have him : (g (t : ℂ)).im = 0 := by
      dsimp only [g]; rw [hvec]
      refine hf.2 (Fin.snoc x t) fun i => ?_
      refine Fin.lastCases (by simpa using ht) (fun j => by simpa using hx j) i
    simp only [gbar, Complex.conj_ofReal, sub_eq_zero]
    exact (Complex.conj_eq_iff_im.mpr him).symm
  have hfreq : ∃ᶠ ζ in nhdsWithin (0 : ℂ) {0}ᶜ, g ζ - gbar ζ = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVo, h0V, hVU⟩
    rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨r, hr, hrV⟩
    set t := min (r / 2) (R / 2)
    have ht : 0 < t := lt_min (half_pos hr) (half_pos hR)
    refine ⟨(t : ℂ), hVU ⟨hrV ?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩, hreal_zero t ?_⟩
    · simp [abs_of_pos ht, show t < r by linarith [min_le_left (r / 2) (R / 2)]]
    · rw [abs_of_pos ht]; linarith [min_le_right (r / 2) (R / 2)]
  have hev0 : (fun ζ => g ζ - gbar ζ) =ᶠ[nhds (0 : ℂ)] 0 :=
    (hdiff_ana 0 (Metric.mem_ball_self hR)).frequently_zero_iff_eventually_zero.mp hfreq
  have hall := hdiff_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hev0
  have hres : g (starRingEnd ℂ w) - gbar (starRingEnd ℂ w) = 0 :=
    hall (by simpa using hw)
  simpa [g, gbar, sub_eq_zero] using hres

/- ### Linear shear making a real-nonvanishing `F ∈ HoloReal (d+1) R` nonzero along `(0, w)` -/

def shearC {d : ℕ} (v : Fin d → ℝ) (z : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  Fin.snoc (fun i => z (Fin.castSucc i) + z (Fin.last d) * (v i : ℂ)) (z (Fin.last d))

def shearR {d : ℕ} (v : Fin d → ℝ) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun i => x (Fin.castSucc i) + x (Fin.last d) * v i) (x (Fin.last d))

lemma shearR_inv {d : ℕ} (v : Fin d → ℝ) (x : Fin (d + 1) → ℝ) :
    shearR (-v) (shearR v x) = x := by
  ext i
  refine Fin.lastCases (by simp [shearR]) (fun j => by simp [shearR]) i

def shearR_homeo {d : ℕ} (v : Fin d → ℝ) : Homeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) where
  toFun := shearR v
  invFun := shearR (-v)
  left_inv := shearR_inv v
  right_inv x := by simpa using shearR_inv (-v) x
  continuous_toFun := by
    refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simpa [shearR] using continuous_apply (Fin.last d)
    · simp only [shearR, Fin.snoc_castSucc]
      exact (continuous_apply _).add ((continuous_apply _).mul continuous_const)
  continuous_invFun := by
    refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simpa [shearR] using continuous_apply (Fin.last d)
    · simp only [shearR, Fin.snoc_castSucc, Pi.neg_apply]
      exact (continuous_apply _).add ((continuous_apply _).mul continuous_const)

lemma shearC_realVec {d : ℕ} (v : Fin d → ℝ) (x : Fin (d + 1) → ℝ) :
    shearC v (realVec x) = realVec (shearR v x) := by
  ext i; refine Fin.lastCases (by simp [shearC, shearR, realVec])
    (fun j => by simp [shearC, shearR, realVec]) i

lemma shearC_holoReal {d : ℕ} {R R₁ : ℝ} (hR : 0 < R) (hR₁ : 0 < R₁) (hR₁le : R₁ ≤ R)
    (v : Fin d → ℝ) (hbound : ∀ i, R₁ * (1 + |v i|) ≤ R)
    {f : (Fin (d + 1) → ℂ) → ℂ} (hf : f ∈ HoloReal (d + 1) R) :
    (f ∘ shearC v) ∈ HoloReal (d + 1) R₁ := by
  have hmaps : Set.MapsTo (shearC v) (Metric.ball 0 R₁) (Metric.ball 0 R) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR₁] at hz
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [shearC, Fin.snoc_last]
      exact lt_of_lt_of_le (hz (Fin.last d)) hR₁le
    · simp only [shearC, Fin.snoc_castSucc]
      calc ‖z (Fin.castSucc j) + z (Fin.last d) * (v j : ℂ)‖
          ≤ ‖z (Fin.castSucc j)‖ + ‖z (Fin.last d)‖ * |v j| := by
            calc ‖z (Fin.castSucc j) + z (Fin.last d) * (v j : ℂ)‖ ≤ ‖z (Fin.castSucc j)‖ + ‖z (Fin.last d) * (v j : ℂ)‖ := norm_add_le _ _
              _ = ‖z (Fin.castSucc j)‖ + ‖z (Fin.last d)‖ * |v j| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ < R₁ + R₁ * |v j| := by
            have h1 := hz (Fin.castSucc j)
            have h2 := hz (Fin.last d)
            have h3 : ‖z (Fin.last d)‖ * |v j| ≤ R₁ * |v j| :=
              mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
            linarith
        _ = R₁ * (1 + |v j|) := by ring
        _ ≤ R := hbound j
  refine ⟨hf.1.comp (fun z _ => DifferentiableAt.differentiableWithinAt ?_) hmaps, fun x hx => ?_⟩
  · rw [differentiableAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [shearC, Fin.snoc_last]; exact differentiableAt_apply (Fin.last d) z
    · simp only [shearC, Fin.snoc_castSucc]
      exact (differentiableAt_apply (Fin.castSucc j) z).add
        ((differentiableAt_apply (Fin.last d) z).mul (differentiableAt_const _))
  · simp only [Function.comp_apply, shearC_realVec]
    refine hf.2 _ fun i => ?_
    have hz : realVec x ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R₁ :=
      (realVec_mem_ball hR₁).mpr hx
    have hz2 := hmaps hz
    rw [shearC_realVec, realVec_mem_ball hR] at hz2
    exact hz2 i

lemma exists_shear_axis_nonzero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {F : (Fin (d + 1) → ℂ) → ℂ} (hF : F ∈ HoloReal (d + 1) R)
    {x₀ : Fin (d + 1) → ℝ} (hx₀ : ∀ i, |x₀ i| < R) (hFx₀ : F (realVec x₀) ≠ 0) :
    ∃ (v : Fin d → ℝ) (R₁ : ℝ), 0 < R₁ ∧ R₁ ≤ R ∧
      (∀ i, R₁ * (1 + |v i|) ≤ R) ∧
      ¬ (fun w : ℂ => (F ∘ shearC v) (Fin.snoc 0 w)) =ᶠ[nhds (0 : ℂ)] 0 := by
  -- Perturb last coordinate of x₀ if zero so t₀ ≠ 0
  have hex_t : ∃ x₁ : Fin (d + 1) → ℝ, (∀ i, |x₁ i| < R) ∧
      x₁ (Fin.last d) ≠ 0 ∧ F (realVec x₁) ≠ 0 := by
    by_cases ht : x₀ (Fin.last d) ≠ 0
    · exact ⟨x₀, hx₀, ht, hFx₀⟩
    · have ht0 : x₀ (Fin.last d) = 0 := not_not.mp ht
      have hca : ContinuousAt (fun t : ℝ =>
          F (realVec (Function.update x₀ (Fin.last d) t))) 0 := by
        have hmem : realVec x₀ ∈ Metric.ball 0 R := (realVec_mem_ball hR).mpr hx₀
        have hFca := (hF.1.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).continuousAt
        have hupd : Function.update x₀ (Fin.last d) 0 = x₀ := by
          ext i; by_cases hi : i = Fin.last d
          · subst hi; simp [ht0]
          · simp [hi]
        have hmap : Continuous (fun t : ℝ => realVec (Function.update x₀ (Fin.last d) t)) := by
          refine continuous_pi fun i => ?_
          by_cases hi : i = Fin.last d
          · subst hi; simpa [realVec] using Complex.continuous_ofReal
          · simpa [realVec, hi] using continuous_const
        exact ContinuousAt.comp (by simpa [hupd] using hFca) hmap.continuousAt
      have h0ne : F (realVec (Function.update x₀ (Fin.last d) 0)) ≠ 0 := by
        have : Function.update x₀ (Fin.last d) 0 = x₀ := by
          ext i; by_cases hi : i = Fin.last d
          · subst hi; simp [ht0]
          · simp [hi]
        simpa [this] using hFx₀
      rcases Metric.eventually_nhds_iff.mp (hca.eventually_ne h0ne) with ⟨δ, hδ, hball⟩
      set s := min (δ / 2) (R / 2)
      have hs : 0 < s := lt_min (half_pos hδ) (half_pos hR)
      refine ⟨Function.update x₀ (Fin.last d) s, fun i => ?_, by simp [hs.ne'],
        hball (by simp [abs_of_pos hs, show s < δ by linarith [min_le_left (δ / 2) (R / 2)]])⟩
      by_cases hi : i = Fin.last d
      · subst hi; simp [abs_of_pos hs, show s < R by linarith [min_le_right (δ / 2) (R / 2)]]
      · simpa [hi] using hx₀ i
  rcases hex_t with ⟨x₁, hx₁, ht₁, hFx₁⟩
  set t₁ := x₁ (Fin.last d)
  let v : Fin d → ℝ := fun i => x₁ (Fin.castSucc i) / t₁
  set M : ℝ := 1 + ∑ i : Fin d, |v i|
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set R₁ := R / M
  have hR₁pos : 0 < R₁ := div_pos hR (by linarith)
  have hR₁le : R₁ ≤ R := div_le_self hR.le hM1
  have hbound : ∀ i : Fin d, R₁ * (1 + |v i|) ≤ R := fun i => by
    have hle : 1 + |v i| ≤ M := by
      have : |v i| ≤ ∑ j : Fin d, |v j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      linarith
    calc R₁ * (1 + |v i|) ≤ R₁ * M := mul_le_mul_of_nonneg_left hle hR₁pos.le
      _ = R := div_mul_cancel₀ R (by linarith)
  refine ⟨v, R₁, hR₁pos, hR₁le, hbound, fun hev0 => ?_⟩
  -- Analytic function g w := F (Fin.snoc (fun i => w * v i) w) on ball 0 r_line containing t₁.
  let vExt : Fin (d + 1) → ℝ := fun k => if h : k.1 < d then |v ⟨k.1, h⟩| else 1
  set V : ℝ := Finset.univ.sup' ⟨Fin.last d, Finset.mem_univ _⟩ vExt
  have hV1 : 1 ≤ V := by
    have h := Finset.le_sup' (f := vExt) (Finset.mem_univ (Fin.last d))
    simpa [vExt] using h
  set rl := R / V
  have hrl_pos : 0 < rl := div_pos hR (by linarith)
  have ht₁_lt : |t₁| < rl := by
    rw [lt_div_iff₀ (by linarith)]
    have : |t₁| * V = Finset.univ.sup' ⟨Fin.last d, Finset.mem_univ _⟩
        (fun j => |t₁| * vExt j) := by
      apply le_antisymm
      · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' ⟨Fin.last d, Finset.mem_univ _⟩ vExt
        rw [show V = vExt j from hjeq]
        exact Finset.le_sup' (f := fun k => |t₁| * vExt k) hj
      · exact Finset.sup'_le _ _ fun j hj => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := vExt) hj) (abs_nonneg t₁)
    rw [this]
    refine (Finset.sup'_lt_iff _).mpr ?_
    intro j _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [vExt] using hx₁ (Fin.last d)
    · simp only [vExt, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta, v, abs_div]
      rw [mul_div_cancel₀ _ (abs_ne_zero.mpr ht₁)]
      exact hx₁ (Fin.castSucc i)
  let line : ℂ → (Fin (d + 1) → ℂ) := fun w => (F ∘ shearC v) (Fin.snoc 0 w) |> fun _ =>
    shearC v (Fin.snoc 0 w)
  have hline_mem : ∀ w ∈ Metric.ball (0 : ℂ) rl, shearC v (Fin.snoc 0 w) ∈ Metric.ball 0 R := by
    intro w hw
    have hw' : ‖w‖ < rl := by simpa using hw
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [shearC, Fin.snoc_last]
      exact lt_of_lt_of_le hw' (div_le_self hR.le hV1)
    · simp only [shearC, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hvi : |v i| ≤ V := by
        have h := Finset.le_sup' (f := vExt) (Finset.mem_univ (Fin.castSucc i))
        simpa [vExt, i.2] using h
      calc ‖w‖ * |v i| ≤ ‖w‖ * V := mul_le_mul_of_nonneg_left hvi (norm_nonneg w)
        _ < rl * V := mul_lt_mul_of_pos_right hw' (by linarith)
        _ = R := div_mul_cancel₀ R (by linarith)
  have hg_diff : DifferentiableOn ℂ (fun w : ℂ => (F ∘ shearC v) (Fin.snoc 0 w))
      (Metric.ball 0 rl) := by
    intro w hw
    refine ((hF.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hline_mem w hw))).comp w
      ?_).differentiableWithinAt
    rw [differentiableAt_pi]
    intro j
    refine Fin.lastCases (by simp [shearC]) (fun _ => by simp [shearC]) j
  have hg_ana := hg_diff.analyticOnNhd Metric.isOpen_ball
  have hall := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) rl).isPreconnected (Metric.mem_ball_self hrl_pos) hev0
  have ht₁_mem : (t₁ : ℂ) ∈ Metric.ball (0 : ℂ) rl := by simpa [Complex.norm_real] using ht₁_lt
  have hval : (F ∘ shearC v) (Fin.snoc 0 (t₁ : ℂ)) = F (realVec x₁) := by
    dsimp only [Function.comp_apply]
    congr 1
    ext j
    refine Fin.lastCases (by simp [shearC, realVec, t₁]) (fun i => ?_) j
    simp only [shearC, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, zero_add, realVec, v,
      Complex.ofReal_div]
    exact mul_div_cancel₀ (x₁ (Fin.castSucc i) : ℂ) (Complex.ofReal_ne_zero.mpr ht₁)
  exact hFx₁ (hval ▸ hall ht₁_mem)

/- ### Parametric 1D Weierstrass Preparation Theorem -/

/-- Coordinate derivative with respect to the last coordinate `z (Fin.last d)`. -/
noncomputable def pderivLast {d : ℕ} (f : (Fin (d + 1) → ℂ) → ℂ) (z : Fin (d + 1) → ℂ) : ℂ :=
  fderiv ℂ f z (Pi.single (M := fun _ : Fin (d + 1) => ℂ) (Fin.last d) 1)

lemma pderivLast_eq_deriv {d : ℕ} {R : ℝ} {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {z' : Fin d → ℂ} {w : ℂ} (hmem : Fin.snoc z' w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R) :
    deriv (fun ζ : ℂ => f (Fin.snoc z' ζ)) w = pderivLast f (Fin.snoc z' w) := by
  have hfa : HasFDerivAt f (fderiv ℂ f (Fin.snoc z' w)) (Fin.snoc z' w) :=
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
  have hsa : HasDerivAt (fun ζ : ℂ => Fin.snoc z' ζ) (Pi.single (M := fun _ : Fin (d + 1) => ℂ) (Fin.last d) 1) w := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.lastCases (motive := fun i => HasDerivAt (fun ζ : ℂ => (@Fin.snoc d (fun _ => ℂ) z' ζ) i) ((Pi.single (M := fun _ : Fin (d + 1) => ℂ) (Fin.last d) 1) i) w) ?_ (fun j => ?_) i
    · have h1 : HasDerivAt (fun ζ : ℂ => ζ) 1 w := hasDerivAt_id' w
      simpa only [Fin.snoc_last, Pi.single_eq_same] using h1
    · simpa only [Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)] using hasDerivAt_const w (z' j)
  exact (hfa.comp_hasDerivAt w hsa).deriv

/-- Cauchy integral representation of the `i`-th complex coordinate derivative on a polydisc slice. -/
lemma holo_pderiv_eq_cauchy {n : ℕ} {R : ℝ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (i : Fin n)
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Metric.ball 0 R) :
    let ρ : ℝ := (R - ‖z₀‖) / 4
    ∀ z ∈ Metric.ball z₀ ρ,
      (fderiv ℂ f z) (Pi.single i 1) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap (z₀ i) (2 * ρ)) θ *
              ((circleMap (z₀ i) (2 * ρ) θ - z i) ^ 2)⁻¹ *
              f (Function.update z i (circleMap (z₀ i) (2 * ρ) θ)) := by
  have hz₀R : ‖z₀‖ < R := by simpa using hz₀
  intro ρ z hz
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hzz₀ : ‖z - z₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hzi : ‖z i - z₀ i‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm (z - z₀) i) hzz₀
  have hupd_mem : ∀ w : ℂ, ‖w - z₀ i‖ < 3 * ρ → Function.update z i w ∈ Metric.ball (0 : Fin n → ℂ) R := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff (by linarith [norm_nonneg z₀])).mpr fun j => ?_
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      have h1 : ‖w‖ ≤ ‖z₀ j‖ + ‖w - z₀ j‖ := norm_le_insert' w (z₀ j)
      have h2 : ‖z₀ j‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ j
      dsimp only [ρ] at hw; linarith
    · simp only [Function.update_of_ne hji]
      have h1 : ‖z j‖ ≤ ‖z₀ j‖ + ‖z j - z₀ j‖ := norm_le_insert' (z j) (z₀ j)
      have h2 : ‖z₀ j‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ j
      have h3 : ‖z j - z₀ j‖ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) j
      dsimp only [ρ] at hzz₀; linarith
  have hupd_has : ∀ w : ℂ, HasDerivAt (fun ζ : ℂ => Function.update z i ζ) (Pi.single i 1) w := by
    intro w
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji; simpa [Function.update_self] using hasDerivAt_id' w
    · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const w (z j)
  let g : ℂ → ℂ := fun w => f (Function.update z i w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (z₀ i) (3 * ρ)) := fun w hw => by
    have hwm : ‖w - z₀ i‖ < 3 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hfa : DifferentiableAt ℂ f (Function.update z i w) :=
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hupd_mem w hwm))
    exact (hfa.hasFDerivAt.comp_hasDerivAt w (hupd_has w)).differentiableAt.differentiableWithinAt
  have hpderiv : (fderiv ℂ f z) (Pi.single i 1) = deriv g (z i) := by
    have hfa : DifferentiableAt ℂ f z :=
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hupd_mem (z i) (by linarith)))
    have hcomp : HasDerivAt g ((fderiv ℂ f z) (Pi.single i 1)) (z i) := by
      have hfa' : HasFDerivAt f (fderiv ℂ f z) (Function.update z i (z i)) := by
        simpa only [Function.update_eq_self] using hfa.hasFDerivAt
      exact hfa'.comp_hasDerivAt (z i) (hupd_has (z i))
    exact hcomp.deriv.symm
  have hcauchy : ∀ ζ ∈ Metric.ball (z₀ i) (2 * ρ),
      g ζ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap (z₀ i) (2 * ρ)) θ *
            ((circleMap (z₀ i) (2 * ρ) θ - ζ)⁻¹ * g (circleMap (z₀ i) (2 * ρ) θ)) := by
    intro ζ hζ
    have hdc : DiffContOnCl ℂ g (Metric.ball (z₀ i) (2 * ρ)) :=
      (hg_diff.mono (by
        rw [closure_ball (z₀ i) (by positivity : (2 * ρ : ℝ) ≠ 0)]
        exact Metric.closedBall_subset_ball (by linarith))).diffContOnCl
    have hci := hdc.circleIntegral_sub_inv_smul hζ
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ w in C(z₀ i, 2 * ρ), (w - ζ)⁻¹ • g w) = g ζ := by
      rw [hci, smul_eq_mul, inv_mul_cancel_left₀ h2pi]
    rw [← h1, circleIntegral]
    simp only [smul_eq_mul]
  let c : ℝ → ℂ := circleMap (z₀ i) (2 * ρ)
  have hc_cont : Continuous c := continuous_circleMap (z₀ i) (2 * ρ)
  have hdc_cont : Continuous (deriv c) := by
    have heq : deriv c = fun θ => circleMap 0 (2 * ρ) θ * Complex.I := by
      ext θ; exact deriv_circleMap (z₀ i) (2 * ρ) θ
    rw [heq]; exact (continuous_circleMap 0 (2 * ρ)).mul continuous_const
  have hg_c_cont : Continuous (fun θ : ℝ => g (c θ)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hcm : ‖c θ - z₀ i‖ < 3 * ρ := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith : 0 < 2 * ρ)]; linarith
    exact (hg_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_eq_norm] using hcm))).comp hc_cont.continuousAt
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hg_c_cont.continuousOn
  have hsub_ge : ∀ θ : ℝ, ∀ ζ ∈ Metric.closedBall (z₀ i) ρ, ρ ≤ ‖c θ - ζ‖ := by
    intro θ ζ hζ
    have h1 : ‖c θ - z₀ i‖ = 2 * ρ := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith : 0 < 2 * ρ)]
    have h2 : ‖ζ - z₀ i‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have h3 : ‖c θ - z₀ i‖ ≤ ‖c θ - ζ‖ + ‖ζ - z₀ i‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (c θ - ζ) (ζ - z₀ i)
    linarith
  let H : ℂ → ℝ → ℂ := fun ζ θ => deriv c θ * ((c θ - ζ)⁻¹ * g (c θ))
  let H' : ℂ → ℝ → ℂ := fun ζ θ => deriv c θ * ((c θ - ζ) ^ 2)⁻¹ * g (c θ)
  have hH_cont : ∀ ζ ∈ Metric.closedBall (z₀ i) ρ, Continuous (H ζ) := fun ζ hζ =>
    hdc_cont.mul (((hc_cont.sub continuous_const).inv₀ fun θ e =>
      (not_lt_of_ge (hsub_ge θ ζ hζ))
        (by change c θ - ζ = 0 at e; rw [e, norm_zero]; exact hρ)).mul hg_c_cont)
  have hH'_cont : ∀ ζ ∈ Metric.closedBall (z₀ i) ρ, Continuous (H' ζ) := fun ζ hζ =>
    (hdc_cont.mul (((hc_cont.sub continuous_const).pow 2).inv₀ fun θ e =>
      (not_lt_of_ge (hsub_ge θ ζ hζ)) (by
        have e0 : c θ - ζ = 0 := eq_zero_of_pow_eq_zero e
        rw [e0, norm_zero]; exact hρ))).mul hg_c_cont
  let B : ℝ := (2 * ρ) * (ρ ^ 2)⁻¹ * (|Mg| + 1)
  have hhas_int : HasDerivAt (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H ζ θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H' (z i) θ) (z i) := by
    have hloc := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (x₀ := z i) (s := Metric.closedBall (z₀ i) ρ) (bound := fun _ => B)
      (F := H) (F' := H')
      (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hzi))
      (Filter.Eventually.mono
        (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hzi))
        fun ζ hζ => (hH_cont ζ hζ).aestronglyMeasurable)
      ((hH_cont (z i) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzi.le)).intervalIntegrable 0 (2 * Real.pi))
      (hH'_cont (z i) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzi.le)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ ζ hζ => by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
        dsimp only [H', B]
        rw [norm_mul, norm_mul, norm_inv, norm_pow]
        have hd_norm : ‖deriv c θ‖ = 2 * ρ := by
          rw [show deriv c θ = circleMap 0 (2 * ρ) θ * Complex.I from deriv_circleMap (z₀ i) (2 * ρ) θ,
            norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos (by linarith)]
        have hinv_le : (‖c θ - ζ‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hρ)
            (pow_le_pow_left₀ hρ.le (hsub_ge θ ζ hζ) 2)
        have hg_le : ‖g (c θ)‖ ≤ |Mg| + 1 :=
          le_trans (hMg θ ⟨hθ.1.le, hθ.2⟩) (by linarith [le_abs_self Mg])
        rw [hd_norm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity))
          hg_le (norm_nonneg _) (by positivity))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ζ hζ => by
        have hne : c θ - ζ ≠ 0 := fun e =>
          (not_lt_of_ge (hsub_ge θ ζ hζ)) (by rw [e, norm_zero]; exact hρ)
        have hsub : HasDerivAt (fun ξ : ℂ => c θ - ξ) (-1) ζ :=
          ((hasDerivAt_const ζ (c θ)).sub (hasDerivAt_id ζ)).congr_deriv (by ring)
        have hinv : HasDerivAt (fun ξ : ℂ => (c θ - ξ)⁻¹) (((c θ - ζ) ^ 2)⁻¹) ζ :=
          (hsub.inv hne).congr_deriv (by ring)
        exact ((hinv.mul_const (g (c θ))).const_mul (deriv c θ)).congr_deriv
          (by dsimp only [H']; ring))
    exact hloc.2
  have hev : g =ᶠ[nhds (z i)] fun ζ =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), H ζ θ :=
    Filter.Eventually.mono
      (Metric.ball_mem_nhds (z₀ i) (by linarith : 0 < 2 * ρ) |> fun _ =>
        Metric.isOpen_ball.mem_nhds (show z i ∈ Metric.ball (z₀ i) (2 * ρ) by
          rw [Metric.mem_ball, dist_eq_norm]; linarith))
      fun ζ hζ => hcauchy ζ hζ
  rw [hpderiv, hev.deriv_eq, (hhas_int.const_mul _).deriv]

/-- Every holomorphic function on `Metric.ball (0 : Fin n → ℂ) R` is `C^1` on that ball. -/
lemma holo_contDiffOn_one {n : ℕ} {R : ℝ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    ContDiffOn ℂ 1 f (Metric.ball 0 R) := by
  change ContDiffOn ℂ ((0 : WithTop ℕ∞) + 1) f (Metric.ball 0 R)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨hf, by simp, ?_⟩
  rw [contDiffOn_zero]
  have hfd_sum : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) R,
      fderiv ℂ f z = ∑ i : Fin n,
        ((fderiv ℂ f z) (Pi.single i 1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i := by
    intro z _
    ext v
    have hv : v = ∑ i : Fin n, v i • Pi.single (M := fun _ : Fin n => ℂ) i 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, mul_comm]
  have hpi_c : ∀ i : Fin n,
      ContinuousOn (fun z : Fin n → ℂ => (fderiv ℂ f z) (Pi.single i 1)) (Metric.ball 0 R) := by
    intro i z₀ hz₀
    have hz₀R : ‖z₀‖ < R := by simpa using hz₀
    set ρ : ℝ := (R - ‖z₀‖) / 4
    have hρ : 0 < ρ := by dsimp only [ρ]; linarith
    have hrep := holo_pderiv_eq_cauchy hf i hz₀
    let c : ℝ → ℂ := circleMap (z₀ i) (2 * ρ)
    have hc_cont : Continuous c := continuous_circleMap (z₀ i) (2 * ρ)
    have hdc_cont : Continuous (deriv c) := by
      have heq : deriv c = fun θ => circleMap 0 (2 * ρ) θ * Complex.I := by
        ext θ; exact deriv_circleMap (z₀ i) (2 * ρ) θ
      rw [heq]; exact (continuous_circleMap 0 (2 * ρ)).mul continuous_const
    let K : Set ((Fin n → ℂ) × ℝ) := Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 (2 * Real.pi)
    have hupd_in : ∀ p ∈ K, Function.update p.1 i (c p.2) ∈ Metric.ball (0 : Fin n → ℂ) R := by
      rintro ⟨z, θ⟩ ⟨hz, _⟩
      have hzz : ‖z - z₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_zero_right]
      refine (pi_norm_lt_iff (by linarith [norm_nonneg z₀])).mpr fun j => ?_
      by_cases hji : j = i
      · rw [hji, Function.update_self]
        have h1 : ‖c θ - z₀ i‖ = 2 * ρ := by
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
        have h2 : ‖c θ‖ ≤ ‖z₀ i‖ + ‖c θ - z₀ i‖ := norm_le_insert' (c θ) (z₀ i)
        have h3 : ‖z₀ i‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ i
        dsimp only [ρ] at h1; linarith
      · simp only [Function.update_of_ne hji]
        have h1 : ‖z j‖ ≤ ‖z₀ j‖ + ‖z j - z₀ j‖ := norm_le_insert' (z j) (z₀ j)
        have h2 : ‖z₀ j‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ j
        have h3 : ‖z j - z₀ j‖ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) j
        dsimp only [ρ] at hzz; linarith
    have hsub_ge : ∀ z ∈ Metric.closedBall z₀ (ρ / 2), ∀ θ : ℝ, ρ ≤ ‖c θ - z i‖ := by
      intro z hz θ
      have hzz : ‖z - z₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hzi : ‖z i - z₀ i‖ ≤ ρ / 2 := le_trans (norm_le_pi_norm (z - z₀) i) hzz
      have h1 : ‖c θ - z₀ i‖ = 2 * ρ := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
      have h2 : ‖c θ - z₀ i‖ ≤ ‖c θ - z i‖ + ‖z i - z₀ i‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (c θ - z i) (z i - z₀ i)
      linarith
    let G : (Fin n → ℂ) → ℝ → ℂ := fun z θ =>
      deriv c θ * ((c θ - z i) ^ 2)⁻¹ * f (Function.update z i (c θ))
    have hupd_cont : Continuous (fun p : (Fin n → ℂ) × ℝ => Function.update p.1 i (c p.2)) :=
      continuous_pi fun j => by
        by_cases hji : j = i
        · have he : (fun p : (Fin n → ℂ) × ℝ => Function.update p.1 i (c p.2) j) =
              fun p => c p.2 := funext fun p => by rw [hji, Function.update_self]
          rw [he]; exact hc_cont.comp continuous_snd
        · have he : (fun p : (Fin n → ℂ) × ℝ => Function.update p.1 i (c p.2) j) =
              fun p => p.1 j := funext fun p => Function.update_of_ne hji _ _
          rw [he]; exact (continuous_apply j).comp continuous_fst
    have hG_contK : ContinuousOn (fun p : (Fin n → ℂ) × ℝ => G p.1 p.2) K := by
      refine ContinuousOn.mul (ContinuousOn.mul (hdc_cont.comp continuous_snd).continuousOn ?_)
        (hf.continuousOn.comp hupd_cont.continuousOn hupd_in)
      refine ContinuousOn.inv₀
        (((hc_cont.comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).pow 2).continuousOn
        ?_
      rintro ⟨z, θ⟩ ⟨hz, _⟩ e
      exact (not_lt_of_ge (hsub_ge z hz θ)) (by have e0 : c θ - z i = 0 := eq_zero_of_pow_eq_zero e; rw [e0, norm_zero]; exact hρ)
    obtain ⟨MG, hMG⟩ := (isCompact_closedBall z₀ (ρ / 2) |>.prod isCompact_Icc).exists_bound_of_continuousOn
      hG_contK
    have hca_int : ContinuousAt (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ) z₀ := by
      have heq_fn : (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ) =
          fun z => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G z θ :=
        funext fun _ => intervalIntegral.integral_of_le Real.two_pi_pos.le
      rw [heq_fn]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => |MG| + 1)
        (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ (half_pos hρ)) fun z hz => ?_)
        (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ (half_pos hρ)) fun z hz => ?_)
        (MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => ?_)
      · have hzc : z ∈ Metric.closedBall z₀ (ρ / 2) := Metric.ball_subset_closedBall hz
        have hcI : ContinuousOn (G z) (Set.Icc 0 (2 * Real.pi)) := fun θ hθ =>
          ContinuousWithinAt.comp (g := fun p : (Fin n → ℂ) × ℝ => G p.1 p.2)
            (f := fun t : ℝ => (z, t))
            (hG_contK (z, θ) ⟨hzc, hθ⟩)
            (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
            (fun t ht => ⟨hzc, ht⟩)
        exact (hcI.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · have hzc : z ∈ Metric.closedBall z₀ (ρ / 2) := Metric.ball_subset_closedBall hz
        refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => ?_
        exact le_trans (hMG (z, θ) ⟨hzc, hθ.1.le, hθ.2⟩) (by linarith [le_abs_self MG])
      · have hcb : ContinuousOn (fun z => G z θ) (Metric.closedBall z₀ (ρ / 2)) := fun z hz =>
          ContinuousWithinAt.comp (g := fun p : (Fin n → ℂ) × ℝ => G p.1 p.2)
            (f := fun w : Fin n → ℂ => (w, θ))
            (hG_contK (z, θ) ⟨hz, hθ.1.le, hθ.2⟩)
            (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
            (fun w hw => ⟨hw, hθ.1.le, hθ.2⟩)
        exact hcb.continuousAt (Metric.closedBall_mem_nhds z₀ (half_pos hρ))
    have hca_mul : ContinuousAt (fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ) z₀ :=
      continuousAt_const.mul hca_int
    have hev : (fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ) =ᶠ[nhds z₀]
        (fun z => (fderiv ℂ f z) (Pi.single i 1)) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hρ) fun z hz => (hrep z hz).symm
    exact (hca_mul.congr hev).continuousWithinAt
  have hsum_c : ContinuousOn (fun z : Fin n → ℂ => ∑ i : Fin n,
      ((fderiv ℂ f z) (Pi.single i 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) (Metric.ball 0 R) :=
    continuousOn_finsetSum Finset.univ fun i _ => (hpi_c i).smul continuousOn_const
  exact hsum_c.congr hfd_sum

lemma pderivLast_diffOn {d : ℕ} {R : ℝ} {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    DifferentiableOn ℂ (pderivLast f) (Metric.ball 0 R) := by
  have hf_cd : ContDiffOn ℂ 1 f (Metric.ball 0 R) := holo_contDiffOn_one hf
  intro z₀ hz₀
  have hz₀R : ‖z₀‖ < R := by simpa using hz₀
  let i : Fin (d + 1) := Fin.last d
  set ρ : ℝ := (R - ‖z₀‖) / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hrep := holo_pderiv_eq_cauchy hf i hz₀
  let c : ℝ → ℂ := circleMap (z₀ i) (2 * ρ)
  have hc_cont : Continuous c := continuous_circleMap (z₀ i) (2 * ρ)
  have hdc_cont : Continuous (deriv c) := by
    have heq : deriv c = fun θ => circleMap 0 (2 * ρ) θ * Complex.I := by
      ext θ; exact deriv_circleMap (z₀ i) (2 * ρ) θ
    rw [heq]; exact (continuous_circleMap 0 (2 * ρ)).mul continuous_const
  let K : Set ((Fin (d + 1) → ℂ) × ℝ) := Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hupd_in : ∀ p ∈ K, Function.update p.1 i (c p.2) ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
    rintro ⟨z, θ⟩ ⟨hz, _⟩
    have hzz : ‖z - z₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff (by linarith [norm_nonneg z₀])).mpr fun j => ?_
    by_cases hji : j = i
    · rw [hji, Function.update_self]
      have h1 : ‖c θ - z₀ i‖ = 2 * ρ := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
      have h2 : ‖c θ‖ ≤ ‖z₀ i‖ + ‖c θ - z₀ i‖ := norm_le_insert' (c θ) (z₀ i)
      have h3 : ‖z₀ i‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ i
      dsimp only [ρ] at h1; linarith
    · simp only [Function.update_of_ne hji]
      have h1 : ‖z j‖ ≤ ‖z₀ j‖ + ‖z j - z₀ j‖ := norm_le_insert' (z j) (z₀ j)
      have h2 : ‖z₀ j‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ j
      have h3 : ‖z j - z₀ j‖ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) j
      dsimp only [ρ] at hzz; linarith
  have hsub_ge : ∀ z ∈ Metric.closedBall z₀ (ρ / 2), ∀ θ : ℝ, ρ ≤ ‖c θ - z i‖ := by
    intro z hz θ
    have hzz : ‖z - z₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzi : ‖z i - z₀ i‖ ≤ ρ / 2 := le_trans (norm_le_pi_norm (z - z₀) i) hzz
    have h1 : ‖c θ - z₀ i‖ = 2 * ρ := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
    have h2 : ‖c θ - z₀ i‖ ≤ ‖c θ - z i‖ + ‖z i - z₀ i‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (c θ - z i) (z i - z₀ i)
    linarith
  let proj_i : (Fin (d + 1) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i
  let zero_i : (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
    ContinuousLinearMap.id ℂ (Fin (d + 1) → ℂ) -
      (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i).comp proj_i
  have hupd_fderiv : ∀ z : Fin (d + 1) → ℂ, ∀ θ : ℝ,
      HasFDerivAt (fun w => Function.update w i (c θ)) zero_i z := by
    intro z θ
    have heq : (fun w : Fin (d + 1) → ℂ => Function.update w i (c θ)) =
        fun w => zero_i w + Pi.single i (c θ) := by
      ext w j; by_cases hji : j = i
      · subst hji; simp [zero_i, proj_i, Function.update_self]
      · simp [zero_i, proj_i, Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    rw [heq]
    simpa using zero_i.hasFDerivAt.add (hasFDerivAt_const (Pi.single i (c θ)) z)
  let G : (Fin (d + 1) → ℂ) → ℝ → ℂ := fun z θ =>
    deriv c θ * ((c θ - z i) ^ 2)⁻¹ * f (Function.update z i (c θ))
  let G' : (Fin (d + 1) → ℂ) → ℝ → ((Fin (d + 1) → ℂ) →L[ℂ] ℂ) := fun z θ =>
    (deriv c θ * ((c θ - z i) ^ 2)⁻¹) • ((fderiv ℂ f (Function.update z i (c θ))).comp zero_i) +
      (f (Function.update z i (c θ)) * (deriv c θ * (2 * ((c θ - z i) ^ 3)⁻¹))) • proj_i
  have hupd_cont : Continuous (fun p : (Fin (d + 1) → ℂ) × ℝ => Function.update p.1 i (c p.2)) :=
    continuous_pi fun j => by
      by_cases hji : j = i
      · have he : (fun p : (Fin (d + 1) → ℂ) × ℝ => Function.update p.1 i (c p.2) j) =
            fun p => c p.2 := funext fun p => by rw [hji, Function.update_self]
        rw [he]; exact hc_cont.comp continuous_snd
      · have he : (fun p : (Fin (d + 1) → ℂ) × ℝ => Function.update p.1 i (c p.2) j) =
            fun p => p.1 j := funext fun p => Function.update_of_ne hji _ _
        rw [he]; exact (continuous_apply j).comp continuous_fst
  have hfd_cont : ContinuousOn (fderiv ℂ f) (Metric.ball 0 R) :=
    (hf_cd.fderiv_of_isOpen Metric.isOpen_ball (m := (0 : ℕ)) (by norm_num)).continuousOn
  have hG_contK : ContinuousOn (fun p : (Fin (d + 1) → ℂ) × ℝ => G p.1 p.2) K := by
    refine ContinuousOn.mul (ContinuousOn.mul (hdc_cont.comp continuous_snd).continuousOn ?_)
      (hf.continuousOn.comp hupd_cont.continuousOn hupd_in)
    refine ContinuousOn.inv₀
      (((hc_cont.comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).pow 2).continuousOn
      ?_
    rintro ⟨z, θ⟩ ⟨hz, _⟩ e
    exact (not_lt_of_ge (hsub_ge z hz θ)) (by have e0 : c θ - z i = 0 := eq_zero_of_pow_eq_zero e; rw [e0, norm_zero]; exact hρ)
  have hG'_contK : ContinuousOn (fun p : (Fin (d + 1) → ℂ) × ℝ => G' p.1 p.2) K := by
    have hinv2 : ContinuousOn (fun p : (Fin (d + 1) → ℂ) × ℝ => ((c p.2 - p.1 i) ^ 2)⁻¹) K :=
      ContinuousOn.inv₀
        (((hc_cont.comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).pow 2).continuousOn
        fun ⟨z, θ⟩ ⟨hz, _⟩ e =>
          (not_lt_of_ge (hsub_ge z hz θ)) (by have e0 : c θ - z i = 0 := eq_zero_of_pow_eq_zero e; rw [e0, norm_zero]; exact hρ)
    have hinv3 : ContinuousOn (fun p : (Fin (d + 1) → ℂ) × ℝ => ((c p.2 - p.1 i) ^ 3)⁻¹) K :=
      ContinuousOn.inv₀
        (((hc_cont.comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).pow 3).continuousOn
        fun ⟨z, θ⟩ ⟨hz, _⟩ e =>
          (not_lt_of_ge (hsub_ge z hz θ)) (by have e0 : c θ - z i = 0 := eq_zero_of_pow_eq_zero e; rw [e0, norm_zero]; exact hρ)
    let postComp : ((Fin (d + 1) → ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin (d + 1) → ℂ) →L[ℂ] ℂ) :=
      (ContinuousLinearMap.compL ℂ (Fin (d + 1) → ℂ) (Fin (d + 1) → ℂ) ℂ).flip zero_i
    refine ContinuousOn.add
      (ContinuousOn.smul ((hdc_cont.comp continuous_snd).continuousOn.mul hinv2)
        (postComp.continuous.comp_continuousOn (hfd_cont.comp hupd_cont.continuousOn hupd_in)))
      (ContinuousOn.smul
        ((hf.continuousOn.comp hupd_cont.continuousOn hupd_in).mul
          ((hdc_cont.comp continuous_snd).continuousOn.mul (continuousOn_const.mul hinv3)))
        continuousOn_const)
  obtain ⟨MG', hMG'⟩ := (isCompact_closedBall z₀ (ρ / 2) |>.prod isCompact_Icc).exists_bound_of_continuousOn
    hG'_contK.norm
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hhas : HasFDerivAt (fun z => ∫ θ, G z θ ∂μ) (∫ θ, G' z₀ θ ∂μ) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.closedBall_mem_nhds z₀ (half_pos hρ))
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ (half_pos hρ)) fun z hz =>
        ((hG_contK.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ => ⟨Metric.ball_subset_closedBall hz, hθ⟩).mono
            Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hG_contK.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ => ⟨Metric.mem_closedBall_self (half_pos hρ).le, hθ⟩).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
      (((hG'_contK.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ => ⟨Metric.mem_closedBall_self (half_pos hρ).le, hθ⟩).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z hz =>
        by have hb0 : ‖G' z θ‖ ≤ MG' := by simpa using hMG' (z, θ) ⟨hz, hθ.1.le, hθ.2⟩
           linarith [le_abs_self MG'])
      (MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z hz => by
        have hne : c θ - z i ≠ 0 := fun e =>
          (not_lt_of_ge (hsub_ge z hz θ)) (by rw [e, norm_zero]; exact hρ)
        have hd1 : HasDerivAt (fun ξ : ℂ => c θ - ξ) (-1) (z i) :=
          ((hasDerivAt_const (z i) (c θ)).sub (hasDerivAt_id' (z i))).congr_deriv (by ring)
        have hsub1 : HasDerivAt (fun ξ : ℂ => (c θ - ξ) ^ 2) (-2 * (c θ - z i)) (z i) :=
          (hd1.pow 2).congr_deriv (by ring)
        have hinv1 : HasDerivAt (fun ξ : ℂ => ((c θ - ξ) ^ 2)⁻¹) (2 * ((c θ - z i) ^ 3)⁻¹) (z i) :=
          (hsub1.inv (pow_ne_zero 2 hne)).congr_deriv (by field_simp [hne])
        have ha : HasFDerivAt (fun w : Fin (d + 1) → ℂ => deriv c θ * ((c θ - w i) ^ 2)⁻¹)
            ((deriv c θ * (2 * ((c θ - z i) ^ 3)⁻¹)) • proj_i) z :=
          HasDerivAt.comp_hasFDerivAt
            (h₂ := fun ξ : ℂ => deriv c θ * ((c θ - ξ) ^ 2)⁻¹) z
            (hinv1.const_mul (deriv c θ)) proj_i.hasFDerivAt
        have hfa : DifferentiableAt ℂ f (Function.update z i (c θ)) :=
          hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hupd_in (z, θ) ⟨hz, hθ.1.le, hθ.2⟩))
        have hb : HasFDerivAt (fun w : Fin (d + 1) → ℂ => f (Function.update w i (c θ)))
            ((fderiv ℂ f (Function.update z i (c θ))).comp zero_i) z :=
          hfa.hasFDerivAt.comp z (hupd_fderiv z θ)
        have hm := ha.mul hb
        rwa [smul_smul] at hm)
  have hev : (fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ, G z θ ∂μ) =ᶠ[nhds z₀]
      pderivLast f :=
    Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hρ) fun z hz => by
      change _ = (fderiv ℂ f z) (Pi.single i 1)
      rw [hrep z hz, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact ((hhas.const_mul _).congr_of_eventuallyEq hev.symm).differentiableAt.differentiableWithinAt

/-- Power-sum coefficient `s_k(z') = (2πi)⁻¹ ∮_{C(0,ε)} w^k (∂_w f(z',w) / f(z',w)) dw` lies in
`HoloReal d δ` when `f` is nonvanishing on `ball 0 δ × sphere 0 ε`. -/
lemma powerSum_holoReal {d : ℕ} {R δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hδR : δ < R) (hεR : ε < R)
    {f : (Fin (d + 1) → ℂ) → ℂ} (hf : f ∈ HoloReal (d + 1) R)
    (hnz : ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
      ∀ w ∈ Metric.sphere (0 : ℂ) ε, f (Fin.snoc z' w) ≠ 0)
    (k : ℕ) :
    (fun z' : Fin d → ℂ =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C((0 : ℂ), ε),
          w ^ k * (deriv (fun ζ => f (Fin.snoc z' ζ)) w / f (Fin.snoc z' w))) ∈
      HoloReal d δ := by
  have hsnoc_mem : ∀ {z' : Fin d → ℂ} {w : ℂ},
      z' ∈ Metric.ball (0 : Fin d → ℂ) δ → ‖w‖ ≤ ε →
      Fin.snoc z' w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
    intro z' w hz' hw
    have hR : 0 < R := lt_trans hδ hδR
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ] at hz'
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
    intro i
    refine Fin.lastCases (by simpa using lt_of_le_of_lt hw hεR)
      (fun j => by simpa using lt_trans (hz' j) hδR) i
  let hsnoc_clm : (Fin d → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
    { toLinearMap :=
        { toFun := fun z' : Fin d → ℂ => fun i : Fin (d + 1) =>
            if h : i.1 < d then z' ⟨i.1, h⟩ else 0
          map_add' := fun a b => by ext i; by_cases hi : i.1 < d <;> simp [hi]
          map_smul' := fun c a => by ext i; by_cases hi : i.1 < d <;> simp [hi] }
      cont := continuous_pi fun i => by
        by_cases h : i.1 < d
        · simpa only [h, ↓reduceDIte] using continuous_apply (⟨i.1, h⟩ : Fin d)
        · simpa only [h, ↓reduceDIte] using (continuous_const : Continuous fun _ : Fin d → ℂ => (0 : ℂ)) }
  have hsnoc_eq : ∀ (z' : Fin d → ℂ) (w : ℂ),
      Fin.snoc z' w = hsnoc_clm z' + Pi.single (Fin.last d) w := by
    intro z' w; ext i
    refine Fin.lastCases (by simp [hsnoc_clm])
      (fun j => by simp [hsnoc_clm, Fin.castSucc_ne_last]) i
  -- Smooth integrand F z' θ for θ ∈ [0, 2π]
  let g : (Fin (d + 1) → ℂ) → ℂ := fun z => pderivLast f z / f z
  let F : (Fin d → ℂ) → ℝ → ℂ := fun z' θ =>
    deriv (circleMap (0 : ℂ) ε) θ *
      ((circleMap (0 : ℂ) ε θ) ^ k * g (Fin.snoc z' (circleMap (0 : ℂ) ε θ)))
  have hpdf : DifferentiableOn ℂ (pderivLast f) (Metric.ball 0 R) := pderivLast_diffOn hf.1
  have hpdf_cd : ContDiffOn ℂ 1 (pderivLast f) (Metric.ball 0 R) := holo_contDiffOn_one hpdf
  have hf_cd : ContDiffOn ℂ 1 f (Metric.ball 0 R) := holo_contDiffOn_one hf.1
  -- 1. DifferentiableOn ℂ on ball 0 δ via differentiation under ∫ θ in 0..2π
  have hdiff : DifferentiableOn ℂ
      (fun z' : Fin d → ℂ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C((0 : ℂ), ε),
            w ^ k * (deriv (fun ζ => f (Fin.snoc z' ζ)) w / f (Fin.snoc z' w)))
      (Metric.ball 0 δ) := by
    refine DifferentiableOn.const_mul (fun z₀' hz₀' => ?_) _
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z₀' hz₀'
    set r0 := r / 2
    have hr0 : 0 < r0 := half_pos hr
    have hcb_sub : Metric.closedBall z₀' r0 ⊆ Metric.ball 0 δ := fun z' hz' =>
      hrsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hz') (half_lt_self hr))
    let F' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] ℂ) := fun z' θ =>
      (deriv (circleMap (0 : ℂ) ε) θ * (circleMap (0 : ℂ) ε θ) ^ k) •
        ((fderiv ℂ g (Fin.snoc z' (circleMap (0 : ℂ) ε θ))).comp hsnoc_clm)
    have hcm_sph : ∀ θ : ℝ, circleMap (0 : ℂ) ε θ ∈ Metric.sphere (0 : ℂ) ε :=
      fun θ => circleMap_mem_sphere 0 hε.le θ
    have hg_diffAt : ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ, ∀ θ : ℝ,
        DifferentiableAt ℂ g (Fin.snoc z' (circleMap (0 : ℂ) ε θ)) := fun z' hz' θ => by
      have hcn : ‖circleMap (0 : ℂ) ε θ‖ = ε := by simpa using hcm_sph θ
      have hm := hsnoc_mem hz' hcn.le
      have c1 := hpdf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)
      have c2 := hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)
      exact (c1.div c2 (hnz z' hz' _ (hcm_sph θ))).differentiableAt one_ne_zero
    have hhasF : ∀ z' ∈ Metric.closedBall z₀' r0, ∀ θ : ℝ,
        HasFDerivAt (fun u => F u θ) (F' z' θ) z' := by
      intro z' hz' θ
      have h1 : HasFDerivAt (fun u : Fin d → ℂ => Fin.snoc (α := fun _ => ℂ) u (circleMap (0 : ℂ) ε θ)) hsnoc_clm z' := by
        have := (hsnoc_clm.hasFDerivAt (x := z')).add_const
          (Pi.single (M := fun _ : Fin (d + 1) => ℂ) (Fin.last d) (circleMap (0 : ℂ) ε θ))
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => hsnoc_eq u _)
      have h2 := (hg_diffAt z' (hcb_sub hz') θ).hasFDerivAt.comp z' h1
      have h3 := h2.const_mul (deriv (circleMap (0 : ℂ) ε) θ * (circleMap (0 : ℂ) ε θ) ^ k)
      simpa [F, F', mul_assoc] using h3
    -- Continuity of (z', θ) ↦ F' z' θ on compact closedBall z₀' r0 ×ˢ [0, 2π] gives uniform bound B.
    have hF'_cont : ContinuousOn (fun p : (Fin d → ℂ) × ℝ => F' p.1 p.2)
        (Metric.closedBall z₀' r0 ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hmap_cont : Continuous (fun p : (Fin d → ℂ) × ℝ =>
          Fin.snoc (α := fun _ => ℂ) p.1 (circleMap (0 : ℂ) ε p.2)) := by
        refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
        · have he : (fun p : (Fin d → ℂ) × ℝ => Fin.snoc (α := fun _ => ℂ) p.1 (circleMap 0 ε p.2) (Fin.last d)) =
              fun p => circleMap 0 ε p.2 := funext fun p => Fin.snoc_last _ _
          rw [he]; exact (continuous_circleMap 0 ε).comp continuous_snd
        · have he : (fun p : (Fin d → ℂ) × ℝ => Fin.snoc (α := fun _ => ℂ) p.1 (circleMap 0 ε p.2) (Fin.castSucc j)) =
              fun p => p.1 j := funext fun p => Fin.snoc_castSucc _ _ _
          rw [he]; exact (continuous_apply j).comp continuous_fst
      have hfg_cont : ContinuousOn (fderiv ℂ g)
          {z ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R | f z ≠ 0} := by
        have ho : IsOpen {z ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R | f z ≠ 0} := by
          rw [Metric.isOpen_iff]
          rintro z ⟨hzB, hzf⟩
          obtain ⟨d1, hd1, hb1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
          have hca : ContinuousAt f z := hf.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzB)
          obtain ⟨d2, hd2, hb2⟩ := Metric.eventually_nhds_iff.mp (hca.eventually_ne hzf)
          exact ⟨min d1 d2, lt_min hd1 hd2, fun w hw =>
            ⟨hb1 (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))),
             hb2 (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))⟩⟩
        have hcd_g : ContDiffOn ℂ 1 g {z ∈ Metric.ball 0 R | f z ≠ 0} := fun z hz => by
          have c1 := hpdf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz.1)
          have c2 := hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz.1)
          exact (c1.div c2 hz.2).contDiffWithinAt
        exact (hcd_g.fderiv_of_isOpen ho (m := (0 : ℕ)) (by norm_num)).continuousOn
      have hcomp_fg : ContinuousOn
          (fun p : (Fin d → ℂ) × ℝ => fderiv ℂ g (Fin.snoc p.1 (circleMap (0 : ℂ) ε p.2)))
          (Metric.closedBall z₀' r0 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        hfg_cont.comp hmap_cont.continuousOn fun p hp =>
          ⟨hsnoc_mem (hcb_sub hp.1) (by simpa using (hcm_sph p.2).le),
           hnz p.1 (hcb_sub hp.1) _ (hcm_sph p.2)⟩
      have hclm_post : Continuous
          (fun L : (Fin (d + 1) → ℂ) →L[ℂ] ℂ => L.comp hsnoc_clm) :=
        continuous_id.clm_comp continuous_const
      have hscalar_cont : Continuous (fun p : (Fin d → ℂ) × ℝ =>
          deriv (circleMap (0 : ℂ) ε) p.2 * (circleMap (0 : ℂ) ε p.2) ^ k) := by
        simp_rw [deriv_circleMap (0 : ℂ) ε]
        exact (((continuous_circleMap 0 ε).comp continuous_snd).mul continuous_const).mul
          (((continuous_circleMap 0 ε).comp continuous_snd).pow k)
      exact hscalar_cont.continuousOn.smul (hclm_post.comp_continuousOn hcomp_fg)
    have hK : IsCompact (Metric.closedBall z₀' r0 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall z₀' r0).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont
    have hF_cont : ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ, Continuous (F z') := fun z' hz' => by
      have hsn_c : Continuous (fun θ : ℝ => Fin.snoc (α := fun _ => ℂ) z' (circleMap (0 : ℂ) ε θ)) :=
        continuous_pi fun i => Fin.lastCases
          (by
            have he : (fun θ : ℝ => Fin.snoc (α := fun _ => ℂ) z' (circleMap 0 ε θ) (Fin.last d)) =
                circleMap 0 ε := funext fun _ => Fin.snoc_last _ _
            rw [he]; exact continuous_circleMap 0 ε)
          (fun j => by
            have he : (fun θ : ℝ => Fin.snoc (α := fun _ => ℂ) z' (circleMap 0 ε θ) (Fin.castSucc j)) =
                fun _ => z' j := funext fun _ => Fin.snoc_castSucc _ _ _
            rw [he]; exact continuous_const) i
      have hgc : Continuous (fun θ : ℝ => g (Fin.snoc z' (circleMap (0 : ℂ) ε θ))) :=
        continuous_iff_continuousAt.mpr fun θ =>
          ContinuousAt.comp (g := g) (x := θ) (hg_diffAt z' hz' θ).continuousAt hsn_c.continuousAt
      have hdc : Continuous (fun θ : ℝ => deriv (circleMap (0 : ℂ) ε) θ) := by
        simp_rw [deriv_circleMap (0 : ℂ) ε]
        exact (continuous_circleMap 0 ε).mul continuous_const
      exact hdc.mul (((continuous_circleMap 0 ε).pow k).mul hgc)
    set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := μ) (F := F) (F' := F') (x₀ := z₀') (s := Metric.closedBall z₀' r0)
      (bound := fun _ : ℝ => B)
      (Metric.closedBall_mem_nhds z₀' hr0)
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀' hr0) fun z' hz' =>
        (hF_cont z' (hcb_sub (Metric.ball_subset_closedBall hz'))).aestronglyMeasurable)
      ((hF_cont z₀' hz₀').integrableOn_Ioc)
      ((hF'_cont.comp (Continuous.prodMk_right z₀').continuousOn
        (fun θ hθ => ⟨Metric.mem_closedBall_self hr0.le, hθ⟩)).aestronglyMeasurable
        measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self)
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z' hz' =>
        hB (z', θ) ⟨hz', hθ.1.le, hθ.2⟩)
      (MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (Filter.Eventually.of_forall fun θ z' hz' => hhasF z' hz' θ)
    have hint_eq : ∀ᶠ z' in nhds z₀',
        (∮ w in C((0 : ℂ), ε),
          w ^ k * (deriv (fun ζ => f (Fin.snoc z' ζ)) w / f (Fin.snoc z' w))) =
          ∫ θ, F z' θ ∂μ := by
      refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz₀') fun z' hz' => ?_
      simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, μ, F, g,
        smul_eq_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hcn : ‖circleMap (0 : ℂ) ε θ‖ = ε := by simpa using circleMap_mem_sphere (0 : ℂ) hε.le θ
      rw [pderivLast_eq_deriv hf.1 (hsnoc_mem hz' hcn.le)]
    exact (hres.congr_of_eventuallyEq hint_eq).differentiableAt.differentiableWithinAt
  -- 2. Real on ℝ^d ∩ ball 0 δ: by residue formula, s_k(x') = ∑_{α} α^k is invariant under conj.
  refine ⟨hdiff, fun x' hx' => ?_⟩
  have hx'B : realVec x' ∈ Metric.ball (0 : Fin d → ℂ) δ := (realVec_mem_ball hδ).mpr hx'
  -- Set h w := f (Fin.snoc (realVec x') w), satisfying h (conj w) = conj (h w)
  let h : ℂ → ℂ := fun w => f (Fin.snoc (realVec x') w)
  set r₁ := (ε + R) / 2
  have hεr₁ : ε < r₁ := by dsimp only [r₁]; linarith [hεR]
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith [hεR]
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 r₁) := fun w hw => by
    have hwR : ‖w‖ < R := lt_trans (by simpa using hw) hr₁R
    have hm : Fin.snoc (realVec x') w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (lt_trans hδ hδR)]
      intro i
      refine Fin.lastCases (by simpa using hwR)
        (fun j => by simpa [realVec, Complex.norm_real] using lt_trans (hx' j) hδR) i
    refine ((hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).comp w ?_).differentiableWithinAt
    rw [differentiableAt_pi]
    intro i
    refine Fin.lastCases (by simp)
      (fun j => by simp) i
  have hh_conj : ∀ w : ℂ, ‖w‖ = ε → h (starRingEnd ℂ w) = starRingEnd ℂ (h w) := fun w hw =>
    holoReal_conj (lt_trans hδ hδR) hf (fun j => lt_trans (hx' j) hδR) (hw.symm ▸ hεR)
  have hdh_conj : ∀ w : ℂ, ‖w‖ = ε →
      deriv h (starRingEnd ℂ w) = starRingEnd ℂ (deriv h w) := by
    intro w hw
    have hwB : w ∈ Metric.ball (0 : ℂ) r₁ := by simp [hw, hεr₁]
    have hda : HasDerivAt h (deriv h w) w :=
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).hasDerivAt
    have hda2 : HasDerivAt h (starRingEnd ℂ (deriv h w)) (starRingEnd ℂ w) := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hda ⊢
      have hcont : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ))
          (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall fun t (ht : t ≠ 0) => (map_ne_zero (starRingEnd ℂ)).mpr ht)⟩
        have hca0 : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := Complex.continuous_conj.continuousAt
        have ht0 : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ))
            (nhds (starRingEnd ℂ (0 : ℂ))) := hca0.tendsto.mono_left nhdsWithin_le_nhds
        rwa [map_zero] at ht0
      have hcomp := Complex.continuous_conj.continuousAt.tendsto.comp (hda.comp hcont)
      have hev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ‖starRingEnd ℂ w + t‖ < R := by
        have : ‖starRingEnd ℂ w + 0‖ < R := by simp [hw, hεR]
        exact (((continuous_const.add continuous_id).norm.continuousAt).eventually
          (gt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
      refine hcomp.congr' (hev.mono fun t ht => ?_)
      simp only [Function.comp_apply, smul_eq_mul]
      rw [map_mul, map_inv₀, map_sub, Complex.conj_conj]
      have hc1 : h (starRingEnd ℂ w + t) = starRingEnd ℂ (h (w + starRingEnd ℂ t)) := by
        have hw2 : ‖w + starRingEnd ℂ t‖ < R := by
          have : starRingEnd ℂ (w + starRingEnd ℂ t) = starRingEnd ℂ w + t := by simp [map_add]
          rwa [← Complex.norm_conj, this]
        simpa [h, map_add] using holoReal_conj (lt_trans hδ hδR) hf
          (fun j => lt_trans (hx' j) hδR) hw2
      have hc2 : h (starRingEnd ℂ w) = starRingEnd ℂ (h w) := hh_conj w hw
      rw [hc1, hc2]
    exact hda2.deriv
  -- Show conj of the whole quantity equals itself using θ ↦ 2π - θ.
  rw [← Complex.conj_eq_iff_im]
  have hci : (∮ w in C((0 : ℂ), ε), w ^ k * (deriv h w / h w)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        circleMap 0 ε θ * Complex.I *
          ((circleMap 0 ε θ) ^ k * (deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ))) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [map_mul, map_inv₀]
  have hpi_conj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hpi_conj, inv_neg, neg_mul, hci]
  -- Move starRingEnd ℂ inside intervalIntegral via Complex.conjCLE
  have hfn_int : IntervalIntegrable (fun θ : ℝ =>
      circleMap 0 ε θ * Complex.I *
        ((circleMap 0 ε θ) ^ k * (deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ))))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hd2 : DifferentiableOn ℂ (deriv h) (Metric.ball 0 r₁) :=
      hh_diff.deriv Metric.isOpen_ball
    have hcm_in : ∀ θ : ℝ, circleMap (0 : ℂ) ε θ ∈ Metric.ball (0 : ℂ) r₁ := fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hε]; exact hεr₁
    have hdh_c : Continuous (fun θ : ℝ => deriv h (circleMap 0 ε θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (g := deriv h) (x := θ)
          (hd2.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcm_in θ)))
          (continuous_circleMap 0 ε).continuousAt
    have hh_c : Continuous (fun θ : ℝ => h (circleMap 0 ε θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (g := h) (x := θ)
          (hh_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcm_in θ)))
          (continuous_circleMap 0 ε).continuousAt
    have hdiv_c : Continuous (fun θ : ℝ => deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ)) :=
      hdh_c.div hh_c fun θ => hnz (realVec x') hx'B _ (circleMap_mem_sphere 0 hε.le θ)
    exact (((continuous_circleMap 0 ε).mul continuous_const).mul
      (((continuous_circleMap 0 ε).pow k).mul hdiv_c)).intervalIntegrable 0 (2 * Real.pi)
  have hconj_int : (starRingEnd ℂ) (∫ θ in (0 : ℝ)..(2 * Real.pi),
      circleMap 0 ε θ * Complex.I *
        ((circleMap 0 ε θ) ^ k * (deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ)
        (circleMap 0 ε θ * Complex.I *
          ((circleMap 0 ε θ) ^ k * (deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ)))) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hfn_int).symm
  rw [hconj_int, ← mul_neg, ← intervalIntegral.integral_neg]
  have hcm_conj : ∀ θ : ℝ, starRingEnd ℂ (circleMap 0 ε θ) = circleMap 0 ε (2 * Real.pi - θ) := by
    intro θ
    simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.conj_I, mul_neg, Complex.exp_neg]
    have h2p : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    rw [h2p, one_div]
  have hint_rw : ∀ θ : ℝ,
      -(starRingEnd ℂ) (circleMap 0 ε θ * Complex.I *
          ((circleMap 0 ε θ) ^ k * (deriv h (circleMap 0 ε θ) / h (circleMap 0 ε θ)))) =
      (fun u => circleMap 0 ε u * Complex.I *
          ((circleMap 0 ε u) ^ k * (deriv h (circleMap 0 ε u) / h (circleMap 0 ε u))))
        (2 * Real.pi - θ) := by
    intro θ
    have hn : ‖circleMap 0 ε θ‖ = ε := by simpa using circleMap_mem_sphere 0 hε.le θ
    simp only [map_mul, map_pow, map_div₀, Complex.conj_I, ← hdh_conj _ hn, ← hh_conj _ hn,
      hcm_conj θ]
    ring
  simp only [hint_rw]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u => circleMap 0 ε u * Complex.I *
      ((circleMap 0 ε u) ^ k * (deriv h (circleMap 0 ε u) / h (circleMap 0 ε u))))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  rw [hsub, ← hci]

/-- Simultaneous 1D Weierstrass Preparation Theorem for a finite family of `HoloReal (d+1) R`
functions each vanishing at `0` and not identically zero along `(0, w)`. -/
theorem weierstrass_prep_family {d : ℕ} {R : ℝ} (hR : 0 < R)
    {ι : Type*} [Fintype ι] (f : ι → (Fin (d + 1) → ℂ) → ℂ)
    (hf : ∀ j, f j ∈ HoloReal (d + 1) R)
    (hf0 : ∀ j, f j 0 = 0)
    (hfnz : ∀ j, ¬ (fun w : ℂ => f j (Fin.snoc 0 w)) =ᶠ[nhds (0 : ℂ)] 0) :
    ∃ (δ ε : ℝ) (P : ι → List ((Fin d → ℂ) → ℂ)) (m : ι → ℕ) (su : ι → ℤ),
      0 < δ ∧ δ < R ∧ 0 < ε ∧ ε < R ∧
      (∀ j, 1 ≤ m j ∧ (P j).length = m j + 1 ∧
        (∀ g ∈ P j, g ∈ HoloReal d δ) ∧
        (∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
          ∃ roots : List ℂ, roots.length = m j ∧
            (∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε) ∧
            (∑ l : Fin (P j).length, C ((P j).get l z') * X ^ (l : ℕ)) =
              (roots.map fun α => X - C α).prod ∧
            ∀ w ∈ Metric.ball (0 : ℂ) ε,
              f j (Fin.snoc z' w) = 0 ↔ w ∈ roots) ∧
        (su j = 1 ∨ su j = -1) ∧
        (∀ (x' : Fin d → ℝ), (∀ i, |x' i| < δ) → ∀ t : ℝ, |t| < ε →
          let fv := (f j (realVec (Fin.snoc x' t))).re
          let pv := ∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)
          (if 0 < fv then (1 : ℤ) else if fv < 0 then -1 else 0) =
            su j * (if 0 < pv then (1 : ℤ) else if pv < 0 then -1 else 0))) := by
  -- Step 1: Choose common ε ∈ (0, R / 2) with f j (Fin.snoc 0 w) ≠ 0 for all j and 0 < ‖w‖ ≤ ε
  have hex_εj : ∀ j : ι, ∃ εj > 0, εj ≤ R / 2 ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ εj → f j (Fin.snoc 0 w) ≠ 0 := by
    intro j
    let g0 : ℂ → ℂ := fun w => f j (Fin.snoc 0 w)
    have hg0_diff : DifferentiableOn ℂ g0 (Metric.ball 0 R) := fun w hw => by
      have hm : Fin.snoc (0 : Fin d → ℂ) w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
        intro i; refine Fin.lastCases (by simpa using hw) (fun _ => by simp [hR]) i
      refine (((hf j).1.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).comp w
        ?_).differentiableWithinAt
      rw [differentiableAt_pi]
      intro i; refine Fin.lastCases (by simp)
        (fun _ => by simp) i
    have hg0_ana : AnalyticAt ℂ g0 0 :=
      (hg0_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR)
    have hne := (hg0_ana.eventually_eq_zero_or_eventually_ne_zero).resolve_left (hfnz j)
    rw [eventually_nhdsWithin_iff] at hne
    rcases Metric.eventually_nhds_iff.mp hne with ⟨r, hr, hball⟩
    set εj := min (r / 2) (R / 2)
    refine ⟨εj, lt_min (half_pos hr) (half_pos hR), min_le_right _ _, fun w hw0 hw1 => ?_⟩
    refine hball ?_ (norm_pos_iff.mp hw0)
    simp [show ‖w‖ < r by linarith [min_le_left (r / 2) (R / 2)]]
  choose εf hεf_pos hεf_le hεf_nz using hex_εj
  classical
  set Sε : Finset ℝ := insert (R / 2) (Finset.univ.image εf)
  set ε : ℝ := Sε.min' ⟨R / 2, Finset.mem_insert_self _ _⟩
  have hεpos : 0 < ε :=
    (Finset.lt_min'_iff Sε ⟨R / 2, Finset.mem_insert_self _ _⟩).mpr fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact half_pos hR
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hεf_pos j
  have hεR : ε < R := lt_of_le_of_lt (Finset.min'_le Sε _ (Finset.mem_insert_self _ _))
    (half_lt_self hR)
  have hsph0 : ∀ j : ι, ∀ w ∈ Metric.sphere (0 : ℂ) ε, f j (Fin.snoc 0 w) ≠ 0 := by
    intro j w hw
    have hn : ‖w‖ = ε := by simpa using hw
    have hle : ε ≤ εf j := Finset.min'_le Sε _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact hεf_nz j w (hn ▸ hεpos) (hn ▸ hle)
  -- Step 2: Choose common δ ∈ (0, R / 2) so f j (Fin.snoc z' w) ≠ 0 on ball 0 δ × sphere 0 ε
  have hex_δj : ∀ j : ι, ∃ δj > 0, δj ≤ R / 2 ∧
      ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δj,
        ∀ w ∈ Metric.sphere (0 : ℂ) ε, f j (Fin.snoc z' w) ≠ 0 := by
    intro j
    have ho : IsOpen {p : (Fin d → ℂ) × ℂ |
        Fin.snoc p.1 p.2 ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R ∧ f j (Fin.snoc p.1 p.2) ≠ 0} := by
      have hsnoc_c : Continuous (fun p : (Fin d → ℂ) × ℂ => (@Fin.snoc d (fun _ => ℂ) p.1 p.2)) :=
        continuous_pi fun i => by
          by_cases hi : i.1 < d
          · have he : (fun p : (Fin d → ℂ) × ℂ => (@Fin.snoc d (fun _ => ℂ) p.1 p.2) i) = fun p => p.1 ⟨i.1, hi⟩ := by
              ext p; simp only [Fin.snoc, hi, ↓reduceDIte]; rfl
            rw [he]; exact (continuous_apply _).comp continuous_fst
          · have he : (fun p : (Fin d → ℂ) × ℂ => (@Fin.snoc d (fun _ => ℂ) p.1 p.2) i) = fun p => p.2 := by
              ext p; simp [Fin.snoc, hi]
            rw [he]; exact continuous_snd
      have ho0 : IsOpen {z ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R | f j z ≠ 0} := by
        rw [Metric.isOpen_iff]
        intro z ⟨hzB, hfz⟩
        obtain ⟨d1, hd1, hb1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
        obtain ⟨d2, hd2, hb2⟩ := Metric.eventually_nhds_iff.mp
          (((hf j).1.differentiableAt (Metric.isOpen_ball.mem_nhds hzB)).continuousAt.eventually_ne
            hfz)
        exact ⟨min d1 d2, lt_min hd1 hd2, fun u hu =>
          ⟨hb1 (show dist u z < d1 from lt_of_lt_of_le hu (min_le_left _ _)),
           hb2 (show dist u z < d2 from lt_of_lt_of_le hu (min_le_right _ _))⟩⟩
      exact ho0.preimage hsnoc_c
    have hK : IsCompact (({(0 : Fin d → ℂ)} : Set (Fin d → ℂ)) ×ˢ Metric.sphere (0 : ℂ) ε) :=
      isCompact_singleton.prod (isCompact_sphere 0 ε)
    obtain ⟨δ0, hδ0, hth⟩ := hK.exists_thickening_subset_open ho fun ⟨p1, p2⟩ ⟨hp1, hp2⟩ => by
      simp only [Set.mem_singleton_iff] at hp1; subst hp1
      refine ⟨?_, hsph0 j p2 hp2⟩
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
      intro i; refine Fin.lastCases (by simp only [Fin.snoc_last]; rw [show ‖p2‖ = ε by simpa using hp2]; exact hεR)
        (fun _ => by simp [hR]) i
    set δj := min δ0 (R / 2)
    refine ⟨δj, lt_min hδ0 (half_pos hR), min_le_right _ _, fun z' hz' w hw => ?_⟩
    have hmem : (z', w) ∈ Metric.thickening δ0
        (({(0 : Fin d → ℂ)} : Set (Fin d → ℂ)) ×ˢ Metric.sphere (0 : ℂ) ε) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(0, w), ⟨Set.mem_singleton 0, hw⟩, ?_⟩
      simp only [Prod.dist_eq, dist_self, max_lt_iff, hδ0, and_true]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hz') (min_le_left _ _)
    exact (hth hmem).2
  choose δf hδf_pos hδf_le hδf_nz using hex_δj
  set Sδ : Finset ℝ := insert (R / 2) (Finset.univ.image δf)
  set δ : ℝ := Sδ.min' ⟨R / 2, Finset.mem_insert_self _ _⟩
  have hδpos : 0 < δ :=
    (Finset.lt_min'_iff Sδ ⟨R / 2, Finset.mem_insert_self _ _⟩).mpr fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact half_pos hR
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hδf_pos j
  have hδR : δ < R := lt_of_le_of_lt (Finset.min'_le Sδ _ (Finset.mem_insert_self _ _))
    (half_lt_self hR)
  have hnz : ∀ j : ι, ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
      ∀ w ∈ Metric.sphere (0 : ℂ) ε, f j (Fin.snoc z' w) ≠ 0 := fun j z' hz' w hw =>
    hδf_nz j z' (Metric.ball_subset_ball
      (Finset.min'_le Sδ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) hz') w hw
  -- Step 3: For each j, construct power sums s j k ∈ HoloReal d δ, constant degree m j ≥ 1,
  -- and Weierstrass polynomial P j.
  let psum : ι → ℕ → (Fin d → ℂ) → ℂ := fun j k z' =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ w in C((0 : ℂ), ε),
        w ^ k * (deriv (fun ζ => f j (Fin.snoc z' ζ)) w / f j (Fin.snoc z' w))
  have hpsum_hr : ∀ j k, psum j k ∈ HoloReal d δ := fun j k =>
    powerSum_holoReal hδpos hεpos hδR hεR (hf j) (hnz j) k
  -- Factorization for every j and every z' ∈ ball 0 δ
  set r₁ := (ε + R) / 2
  have hεr₁ : ε < r₁ := by dsimp only [r₁]; linarith [hεR]
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith [hεR]
  have hslice_diff : ∀ j, ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
      DifferentiableOn ℂ (fun w => f j (Fin.snoc z' w)) (Metric.ball 0 r₁) := by
    intro j z' hz' w hw
    have hwR : ‖w‖ < R := lt_trans (by simpa using hw) hr₁R
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδpos] at hz'
    have hm : Fin.snoc z' w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
      intro i; refine Fin.lastCases (by simpa using hwR)
        (fun l => by simpa using lt_trans (hz' l) hδR) i
    refine (((hf j).1.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).comp w
      ?_).differentiableWithinAt
    rw [differentiableAt_pi]
    intro i; refine Fin.lastCases (by simp)
      (fun _ => by simp) i
  have hfac_all : ∀ j, ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
      ∃ (roots : List ℂ) (u : ℂ → ℂ),
        (∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε) ∧
        (∀ w ∈ Metric.closedBall (0 : ℂ) ε, u w ≠ 0) ∧
        (∀ w ∈ Metric.closedBall (0 : ℂ) ε,
          f j (Fin.snoc z' w) = ((roots.map fun α => X - C α).prod).eval w * u w) ∧
        (∀ k : ℕ, psum j k z' = (roots.map fun α => α ^ k).sum) := by
    intro j z' hz'
    obtain ⟨roots, u, R₁, hεR₁, hR₁le, hrb, hud, hunz, hfeq⟩ :=
      factor_zeros_in_ball hεpos hεr₁ (hslice_diff j z' hz') (hnz j z' hz')
    refine ⟨roots, u, hrb, hunz,
      fun w hw => hfeq w (Metric.closedBall_subset_ball hεR₁ hw), fun k => ?_⟩
    exact circleIntegral_logDeriv_pow hεpos hεR₁
      ((hslice_diff j z' hz').mono (Metric.ball_subset_ball hR₁le)) hrb hud hunz hfeq k
  -- Constant multiplicity m j ≥ 1 from psum j 0 z' = (roots.length : ℂ)
  have hex_m : ∀ j : ι, ∃ mj : ℕ, 1 ≤ mj ∧
      ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ, psum j 0 z' = (mj : ℂ) := by
    intro j
    have h0B : (0 : Fin d → ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδpos
    obtain ⟨r0, u0, _, hu0nz, hfeq0, hps0⟩ := hfac_all j 0 h0B
    set mj := r0.length
    have hmj0 : psum j 0 0 = (mj : ℂ) := by simpa [mj] using hps0 0
    have hmj1 : 1 ≤ mj := by
      by_contra h0
      have hnil : r0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv := hfeq0 0 (Metric.mem_closedBall_self hεpos.le)
      have hsn0 : @Fin.snoc d (fun _ => ℂ) 0 0 = 0 := by
        ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i
      rw [hsn0, hf0 j, hnil] at hv
      simp only [List.map_nil, List.prod_nil, eval_one, one_mul] at hv
      exact hu0nz 0 (Metric.mem_closedBall_self hεpos.le) hv.symm
    have hcont : ContinuousOn (psum j 0) (Metric.ball 0 δ) := (hpsum_hr j 0).1.continuousOn
    refine ⟨mj, hmj1, fun z' hz' => ?_⟩
    have hnat : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) δ, ∃ n : ℕ, psum j 0 w = (n : ℂ) := by
      intro w hw
      obtain ⟨rw', _, _, _, _, hpsw⟩ := hfac_all j w hw
      exact ⟨rw'.length, by simpa using hpsw 0⟩
    -- Continuous function from connected ball 0 δ to discrete {n : ℂ} is constant.
    have hconn : IsPreconnected (Metric.ball (0 : Fin d → ℂ) δ) :=
      (convex_ball (0 : Fin d → ℂ) δ).isPreconnected
    set O1 := {w : Fin d → ℂ | ‖psum j 0 w - (mj : ℂ)‖ < 1 / 2}
    set O2 := {w : Fin d → ℂ | 1 / 2 < ‖psum j 0 w - (mj : ℂ)‖}
    by_contra hne
    rcases hnat z' hz' with ⟨nz, hnz_eq⟩
    have hnm : nz ≠ mj := fun e => hne (by rw [hnz_eq, e])
    have hdist1 : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) δ,
        psum j 0 w = (mj : ℂ) ∨ 1 ≤ ‖psum j 0 w - (mj : ℂ)‖ := by
      intro w hw
      rcases hnat w hw with ⟨nw, hnw⟩
      by_cases he : nw = mj
      · exact Or.inl (by rw [hnw, he])
      · right
        rw [hnw]
        have : (1 : ℝ) ≤ |(nw : ℝ) - (mj : ℝ)| := by
          have h1 : ((nw : ℤ) - (mj : ℤ)) ≠ 0 := by omega
          have h2 : (1 : ℤ) ≤ |(nw : ℤ) - (mj : ℤ)| := Int.one_le_abs h1
          exact_mod_cast h2
        simpa [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real] using this
    -- Use preconnected image psum j 0 '' ball 0 δ.
    have himg : IsPreconnected ((fun w => ‖psum j 0 w - (mj : ℂ)‖) '' Metric.ball 0 δ) :=
      hconn.image _ (continuous_norm.comp_continuousOn (hcont.sub continuousOn_const))
    have h0m : (0 : ℝ) ∈ (fun w => ‖psum j 0 w - (mj : ℂ)‖) '' Metric.ball 0 δ :=
      ⟨0, h0B, by simp [hmj0]⟩
    have h1m : ‖psum j 0 z' - (mj : ℂ)‖ ∈
        (fun w => ‖psum j 0 w - (mj : ℂ)‖) '' Metric.ball 0 δ := ⟨z', hz', rfl⟩
    have hge1 : 1 ≤ ‖psum j 0 z' - (mj : ℂ)‖ := (hdist1 z' hz').resolve_left hne
    have hhalf : (1 / 2 : ℝ) ∈ (fun w => ‖psum j 0 w - (mj : ℂ)‖) '' Metric.ball 0 δ :=
      (isPreconnected_iff_ordConnected.mp himg).out h0m h1m ⟨by norm_num, by linarith⟩
    rcases hhalf with ⟨w, hw, hweq⟩
    rcases hdist1 w hw with he | hge
    · dsimp only at hweq; rw [he] at hweq; norm_num at hweq
    · linarith
  choose m hm1 hm_eq using hex_m
  -- Newton coefficients belong to HoloReal d δ
  have hnewton_hr : ∀ j k, (fun z' => newtonCoeff (fun l => psum j l z') k) ∈ HoloReal d δ := by
    intro j k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa [newtonCoeff] using holoReal_const_real (d := d) (R := δ) 1
      | succ k' =>
        simp only [newtonCoeff]
        refine holoReal_neg (holoReal_mul ?_ ?_)
        · simpa using holoReal_const_real (((k' + 1 : ℕ) : ℝ)⁻¹)
        · have hsum_hr : ∀ L : Finset ℕ, (∀ l ∈ L, l ≤ k') →
              (fun z' => ∑ l ∈ L, newtonCoeff (fun q => psum j q z') (k' - l) *
                psum j (l + 1) z') ∈ HoloReal d δ := by
            intro L
            induction L using Finset.induction_on with
            | empty => intro _; simpa using holoReal_const_real 0
            | insert a L' hanot ihL =>
              intro hL
              simp only [Finset.sum_insert hanot]
              exact holoReal_add
                (holoReal_mul (ih (k' - a) (by omega)) (hpsum_hr j (a + 1)))
                (ihL fun l hl => hL l (Finset.mem_insert_of_mem hl))
          exact hsum_hr (Finset.range (k' + 1)) fun l hl =>
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  let P : ι → List ((Fin d → ℂ) → ℂ) := fun j =>
    List.ofFn fun l : Fin (m j + 1) =>
      fun z' => newtonCoeff (fun q => psum j q z') (m j - l.1)
  have hP_spec : ∀ j, ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
      ∃ (roots : List ℂ) (u : ℂ → ℂ),
        roots.length = m j ∧
        (∀ α ∈ roots, α ∈ Metric.ball (0 : ℂ) ε) ∧
        (∀ w ∈ Metric.closedBall (0 : ℂ) ε, u w ≠ 0) ∧
        (∑ l : Fin (P j).length, C ((P j).get l z') * X ^ (l : ℕ)) =
          (roots.map fun α => X - C α).prod ∧
        (∀ w ∈ Metric.closedBall (0 : ℂ) ε,
          f j (Fin.snoc z' w) =
            (∑ l : Fin (P j).length, C ((P j).get l z') * X ^ (l : ℕ)).eval w * u w) := by
    intro j z' hz'
    obtain ⟨roots, u, hrb, hunz, hfeq, hps⟩ := hfac_all j z' hz'
    have hrlen : roots.length = m j := by
      have h1 := hm_eq j z' hz'
      have h2 : psum j 0 z' = (roots.length : ℂ) := by simpa using hps 0
      exact Nat.cast_injective (h2.symm.trans h1)
    have hpoly : (∑ l : Fin (P j).length, C ((P j).get l z') * X ^ (l : ℕ)) =
        (roots.map fun α => X - C α).prod := by
      set Q : ℂ[X] := (roots.map fun α => X - C α).prod
      have hQdeg : Q.natDegree = m j := by
        rw [← hrlen]; dsimp only [Q]; clear hfeq hps hunz hrb hrlen
        induction roots with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.prod_cons,
            (monic_X_sub_C a).natDegree_mul
              (monic_list_prod ((List.forall_mem_map).mpr fun β _ => monic_X_sub_C β)),
            natDegree_X_sub_C, ih, List.length_cons, add_comm]
      conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, hQdeg, ← Fin.sum_univ_eq_sum_range]
      have hPlen : (P j).length = m j + 1 := List.length_ofFn
      refine Finset.sum_bij (fun (l : Fin (P j).length) _ => (⟨l.1, hPlen ▸ l.2⟩ : Fin (m j + 1)))
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        (fun b _ => ⟨⟨b.1, hPlen.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩) fun l _ => ?_
      congr 2
      have hget : (P j).get l z' = newtonCoeff (fun q => psum j q z') (m j - l.1) := by
        simp [P]
      rw [hget]
      have hfun : (fun q => psum j q z') = fun q => (roots.map fun α => α ^ q).sum :=
        funext hps
      rw [hfun]
      have hnc := newtonCoeff_eq_of_roots roots (m j - l.1) (by omega)
      rw [hrlen, show m j - (m j - l.1) = l.1 by omega] at hnc
      exact hnc
    exact ⟨roots, u, hrlen, hrb, hunz, hpoly, fun w hw => by rw [hpoly]; exact hfeq w hw⟩
  -- Step 4: Constant sign su j ∈ {1, -1} of the nonvanishing unit u(x', t) on (-δ, δ)^d × (-ε, ε).
  have hex_su : ∀ j : ι, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ (x' : Fin d → ℝ), (∀ i, |x' i| < δ) → ∀ t : ℝ, |t| < ε →
        let fv := (f j (realVec (Fin.snoc x' t))).re
        let pv := ∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)
        (if 0 < fv then (1 : ℤ) else if fv < 0 then -1 else 0) =
          s * (if 0 < pv then (1 : ℤ) else if pv < 0 then -1 else 0) := by
    intro j
    -- Represent the unit globally via Cauchy integral on C(0, ε):
    -- U(x', t) = ((2πi)⁻¹ * ∮ ζ in C(0, ε), (ζ - t)⁻¹ • (f j (snoc x' ζ) / P_j(x', ζ))).re
    let Pev : (Fin d → ℂ) → ℂ → ℂ := fun z' ζ =>
      ∑ l : Fin (P j).length, (P j).get l z' * ζ ^ (l : ℕ)
    let U : (Fin d → ℝ) × ℝ → ℝ := fun p =>
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ ζ in C((0 : ℂ), ε),
          (ζ - (p.2 : ℂ))⁻¹ • (f j (Fin.snoc (realVec p.1) ζ) / Pev (realVec p.1) ζ)).re
    set Dom : Set ((Fin d → ℝ) × ℝ) :=
      {p | (∀ i, |p.1 i| < δ) ∧ |p.2| < ε}
    have hDom_conn : IsConnected Dom := by
      have h1 : IsConnected {x' : Fin d → ℝ | ∀ i, |x' i| < δ} :=
        ⟨⟨0, fun _ => by simp [hδpos]⟩,
         by
           have heq : {x' : Fin d → ℝ | ∀ i, |x' i| < δ} = Set.pi Set.univ (fun _ => Set.Ioo (-δ) δ) := by
             ext x'; simp [abs_lt]
           rw [heq]; exact (convex_pi fun _ _ => convex_Ioo (-δ) δ).isPreconnected⟩
      have h2 : IsConnected {t : ℝ | |t| < ε} := by
        have : {t : ℝ | |t| < ε} = Set.Ioo (-ε) ε := by ext s; simp [abs_lt]
        rw [this]; exact isConnected_Ioo (by linarith)
      exact h1.prod h2
    have hPev_eq : ∀ z' ζ,
        Pev z' ζ = (∑ l : Fin (P j).length, C ((P j).get l z') * X ^ (l : ℕ)).eval ζ := by
      intro z' ζ; simp [Pev, eval_finsetSum]
    have hU_spec : ∀ p ∈ Dom,
        U p ≠ 0 ∧
        (f j (realVec (Fin.snoc p.1 p.2))).re =
          (∑ l : Fin (P j).length, ((P j).get l (realVec p.1)).re * p.2 ^ (l : ℕ)) * U p := by
      rintro ⟨x', t⟩ ⟨hx', ht⟩
      have hx'B : realVec x' ∈ Metric.ball (0 : Fin d → ℂ) δ := (realVec_mem_ball hδpos).mpr hx'
      obtain ⟨roots, u, _, hrb, hunz, hpoly, hfeq⟩ := hP_spec j (realVec x') hx'B
      -- Get u differentiable on ball 0 r₁ too from factor_zeros_in_ball.
      obtain ⟨roots2, u2, R₁, hεR₁, _, hrb2, hu2d, hu2nz, hfeq2⟩ :=
        factor_zeros_in_ball hεpos hεr₁ (hslice_diff j (realVec x') hx'B)
          (hnz j (realVec x') hx'B)
      have hps2 : ∀ k, psum j k (realVec x') = (roots2.map fun α => α ^ k).sum := fun k =>
        circleIntegral_logDeriv_pow hεpos hεR₁
          ((hslice_diff j (realVec x') hx'B).mono (Metric.ball_subset_ball (by linarith)))
          hrb2 hu2d hu2nz hfeq2 k
      -- On sphere 0 ε, Pev (realVec x') ζ ≠ 0 and f j / Pev = u2 ζ.
      have hP2_eq : (roots2.map fun α => X - C α).prod =
          (roots.map fun α => X - C α).prod := by
        have hlen2 : roots2.length = m j := by
          have h1 := hm_eq j (realVec x') hx'B
          have h2 : psum j 0 (realVec x') = (roots2.length : ℂ) := by simpa using hps2 0
          exact Nat.cast_injective (h2.symm.trans h1)
        rw [← hpoly]
        set Q2 : ℂ[X] := (roots2.map fun α => X - C α).prod
        have hQ2d : Q2.natDegree = m j := by
          rw [← hlen2]; dsimp only [Q2]; clear hfeq2 hps2 hu2nz hrb2 hlen2
          induction roots2 with
          | nil => simp
          | cons a tl ih =>
            rw [List.map_cons, List.prod_cons,
              (monic_X_sub_C a).natDegree_mul
                (monic_list_prod ((List.forall_mem_map).mpr fun β _ => monic_X_sub_C β)),
              natDegree_X_sub_C, ih, List.length_cons, add_comm]
        conv_lhs => rw [Q2.as_sum_range_C_mul_X_pow, hQ2d, ← Fin.sum_univ_eq_sum_range]
        have hPlen : (P j).length = m j + 1 := List.length_ofFn
        symm
        refine Finset.sum_bij (fun (l : Fin (P j).length) _ => (⟨l.1, hPlen ▸ l.2⟩ : Fin (m j + 1)))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.1, hPlen.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩) fun l _ => ?_
        congr 2
        have hget : (P j).get l (realVec x') =
            newtonCoeff (fun q => psum j q (realVec x')) (m j - l.1) := by simp [P]
        rw [hget, funext hps2]
        have hnc := newtonCoeff_eq_of_roots roots2 (m j - l.1) (by omega)
        rw [hlen2, show m j - (m j - l.1) = l.1 by omega] at hnc
        exact hnc
      have hquot : ∀ ζ ∈ Metric.sphere (0 : ℂ) ε,
          (ζ - (t : ℂ))⁻¹ • (f j (Fin.snoc (realVec x') ζ) / Pev (realVec x') ζ) =
            (ζ - (t : ℂ))⁻¹ • u2 ζ := by
        intro ζ hζ
        have hPne : Pev (realVec x') ζ ≠ 0 := by
          rw [hPev_eq, hpoly]
          intro h0
          have : ∃ α ∈ roots, ζ = α := by
            suffices ∀ L : List ℂ, ((L.map fun α => X - C α).prod).eval ζ = 0 → ∃ α ∈ L, ζ = α from
              this roots h0
            intro L; induction L with
            | nil => intro h; simp at h
            | cons a tl ih =>
              intro h
              simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
                mul_eq_zero] at h
              exact h.elim (fun e => ⟨a, List.mem_cons_self, sub_eq_zero.mp e⟩)
                (fun h2 => let ⟨α, hα, he⟩ := ih h2; ⟨α, List.mem_cons_of_mem _ hα, he⟩)
          rcases this with ⟨α, hα, hζα⟩
          have h1 : ‖α‖ = ε := by rw [← hζα]; simpa using hζ
          have h2 : ‖α‖ < ε := by simpa using hrb α hα
          linarith
        have hfζ : f j (Fin.snoc (realVec x') ζ) = Pev (realVec x') ζ * u2 ζ := by
          rw [hfeq2 ζ (Metric.closedBall_subset_ball hεR₁ (Metric.sphere_subset_closedBall hζ)),
            hP2_eq, ← hpoly, ← hPev_eq]
        rw [hfζ, mul_div_cancel_left₀ _ hPne]
      have hu2_dc : DiffContOnCl ℂ u2 (Metric.ball 0 ε) :=
        ⟨hu2d.mono (Metric.ball_subset_ball hεR₁.le),
         hu2d.continuousOn.mono (by
           rw [closure_ball (0 : ℂ) hεpos.ne']; exact Metric.closedBall_subset_ball hεR₁)⟩
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by simpa [Complex.norm_real] using ht
      have hci : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ ζ in C((0 : ℂ), ε),
            (ζ - (t : ℂ))⁻¹ • (f j (Fin.snoc (realVec x') ζ) / Pev (realVec x') ζ)) =
          u2 (t : ℂ) := by
        rw [circleIntegral.integral_congr hεpos.le hquot,
          hu2_dc.circleIntegral_sub_inv_smul htB, smul_eq_mul, inv_mul_cancel_left₀]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      -- Show (u2 (t : ℂ)).im = 0.
      have hPreal : ∀ s : ℝ, Pev (realVec x') (s : ℂ) =
          ((∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * s ^ (l : ℕ)) : ℂ) := by
        intro s
        dsimp only [Pev]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        have hhr : (P j).get l ∈ HoloReal d δ := by
          simp only [P, List.get_ofFn]; exact hnewton_hr j _
        exact (Complex.ext rfl (by simpa using hhr.2 x' hx'))
      have hu2_im : (u2 (t : ℂ)).im = 0 := by
        have hreal_off : ∀ s : ℝ, |s| < ε → Pev (realVec x') (s : ℂ) ≠ 0 →
            (u2 (s : ℂ)).im = 0 := by
          intro s hs hPs
          have hfs := hfeq2 (s : ℂ) (by simp [Complex.norm_real, hs.trans hεR₁])
          rw [hP2_eq, ← hpoly, ← hPev_eq] at hfs
          have hsn : Fin.snoc (realVec x') (s : ℂ) = realVec (Fin.snoc x' s) := by
            ext i; exact Fin.lastCases (by simp [realVec]) (fun _ => by simp [realVec]) i
          have hfim : (f j (Fin.snoc (realVec x') (s : ℂ))).im = 0 := by
            rw [hsn]; refine (hf j).2 _ fun i => Fin.lastCases
              (by simpa using hs.trans hεR) (fun l => by simpa using (hx' l).trans hδR) i
          have hfr : f j (Fin.snoc (realVec x') (s : ℂ)) =
              ((f j (Fin.snoc (realVec x') (s : ℂ))).re : ℂ) :=
            Complex.ext rfl (by simpa using hfim)
          rw [hPreal s] at hPs hfs
          have hpr : (∑ l : Fin (P j).length,
              ((P j).get l (realVec x')).re * s ^ (l : ℕ)) ≠ 0 :=
            fun e => hPs (by simpa using congrArg Complex.ofReal e)
          have hu_eq : u2 (s : ℂ) = (((f j (Fin.snoc (realVec x') (s : ℂ))).re /
              ∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * s ^ (l : ℕ) : ℝ) : ℂ) := by
            have hpe : (((∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * s ^ (l : ℕ)) : ℝ) : ℂ) = ∑ l : Fin (P j).length, (((P j).get l (realVec x')).re : ℂ) * (s : ℂ) ^ (l : ℕ) := by simp
            rw [Complex.ofReal_div, ← hfr, hpe, hfs, mul_div_cancel_left₀ _ hPs]
          rw [hu_eq, Complex.ofReal_im]
        -- By continuity of u2 and finiteness of roots, take s_n → t avoiding roots.
        have hu2_ca : ContinuousAt (fun s : ℝ => (u2 (s : ℂ)).im) t :=
          Complex.continuous_im.continuousAt.comp
            ((hu2d.differentiableAt (Metric.isOpen_ball.mem_nhds
              (Metric.ball_subset_ball hεR₁.le htB))).continuousAt.comp
              Complex.continuous_ofReal.continuousAt)
        by_contra him_ne
        rcases Metric.eventually_nhds_iff.mp (hu2_ca.eventually_ne him_ne) with ⟨η, hη, hball⟩
        -- Infinitely many s ∈ (t - min η (ε-|t|), t + min η (ε-|t|)), only finitely many in roots.
        set η0 := min (η / 2) ((ε - |t|) / 2)
        have hη0 : 0 < η0 := lt_min (half_pos hη) (half_pos (sub_pos.mpr ht))
        have hinf : (Set.Ioo (t - η0) (t + η0)).Infinite := Set.Ioo_infinite (by linarith)
        have hfin_r : {s : ℝ | (s : ℂ) ∈ roots}.Finite :=
          (roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset fun s hs => List.mem_toFinset.mpr hs
        obtain ⟨s, hsI, hsnot⟩ := (hinf.sdiff hfin_r).nonempty
        have hsε : |s| < ε := by
          rw [abs_lt]
          have := abs_lt.mp ht
          have hle : η0 ≤ (ε - |t|) / 2 := min_le_right _ _
          exact ⟨by linarith [hsI.1, neg_abs_le t], by linarith [hsI.2, le_abs_self t]⟩
        have hPs : Pev (realVec x') (s : ℂ) ≠ 0 := by
          rw [hPev_eq, hpoly]
          intro h0
          apply hsnot
          suffices ∀ L : List ℂ, ((L.map fun α => X - C α).prod).eval (s : ℂ) = 0 → (s : ℂ) ∈ L from
            this roots h0
          intro L; induction L with
          | nil => intro h; simp at h
          | cons a tl ih =>
            intro h
            simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
              mul_eq_zero] at h
            exact h.elim (fun e => (sub_eq_zero.mp e).symm ▸ List.mem_cons_self)
              (fun h2 => List.mem_cons_of_mem _ (ih h2))
        have hdist : dist s t < η := by
          rw [Real.dist_eq, abs_lt]
          have : η0 ≤ η / 2 := min_le_left _ _
          exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
        exact hball hdist (hreal_off s hsε hPs)
      have hUeq : U (x', t) = (u2 (t : ℂ)).re := by dsimp only [U]; rw [hci]
      have hu2_real : u2 (t : ℂ) = (U (x', t) : ℂ) :=
        Complex.ext (by simp [hUeq]) (by simp [hu2_im])
      have hUne : U (x', t) ≠ 0 := fun e => by
        rw [e, Complex.ofReal_zero] at hu2_real
        exact hu2nz (t : ℂ) (Metric.ball_subset_closedBall htB) hu2_real
      refine ⟨hUne, ?_⟩
      have hft := hfeq2 (t : ℂ) (Metric.ball_subset_ball hεR₁.le htB)
      have hpt : Pev (realVec x') (t : ℂ) = (((∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)) : ℝ) : ℂ) := by
        rw [hPreal t]; simp
      rw [hP2_eq, ← hpoly, ← hPev_eq, hpt, hu2_real, ← Complex.ofReal_mul] at hft
      have hsn : Fin.snoc (realVec x') (t : ℂ) = realVec (Fin.snoc x' t) := by
        ext i; exact Fin.lastCases (by simp [realVec]) (fun _ => by simp [realVec]) i
      change (f j (realVec (Fin.snoc x' t))).re =
        (∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)) * U (x', t)
      rw [← hsn, hft, Complex.ofReal_re]
    -- Continuity of U on Dom via dominated convergence / parametric integral continuity.
    have hU_cont : ContinuousOn U Dom := by
      have hPne_sph : ∀ p ∈ Dom, ∀ ζ ∈ Metric.sphere (0 : ℂ) ε,
          Pev (realVec p.1) ζ ≠ 0 := by
        intro p hp ζ hζ h0
        obtain ⟨roots, _, _, hrb, _, hpoly, _⟩ :=
          hP_spec j (realVec p.1) ((realVec_mem_ball hδpos).mpr hp.1)
        rw [hPev_eq, hpoly] at h0
        have : ∃ α ∈ roots, ζ = α := by
          suffices ∀ L : List ℂ, ((L.map fun α => X - C α).prod).eval ζ = 0 → ∃ α ∈ L, ζ = α from
            this roots h0
          intro L; induction L with
          | nil => intro h; simp at h
          | cons a tl ih =>
            intro h
            simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
              mul_eq_zero] at h
            exact h.elim (fun e => ⟨a, List.mem_cons_self, sub_eq_zero.mp e⟩)
              (fun h2 => let ⟨α, hα, he⟩ := ih h2; ⟨α, List.mem_cons_of_mem _ hα, he⟩)
        rcases this with ⟨α, hα, hζα⟩
        have h1 : ‖α‖ = ε := by rw [← hζα]; simpa using hζ
        have h2 : ‖α‖ < ε := by simpa using hrb α hα
        linarith
      let G : ((Fin d → ℝ) × ℝ) → ℝ → ℂ := fun p θ =>
        circleMap 0 ε θ * Complex.I *
          ((circleMap 0 ε θ - (p.2 : ℂ))⁻¹ *
            (f j (Fin.snoc (realVec p.1) (circleMap 0 ε θ)) /
              Pev (realVec p.1) (circleMap 0 ε θ)))
      have hG_cont : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × ℝ => G q.1 q.2)
          (Dom ×ˢ Set.Icc 0 (2 * Real.pi)) := by
        have hcm : Continuous (fun q : ((Fin d → ℝ) × ℝ) × ℝ => circleMap 0 ε q.2) :=
          (continuous_circleMap 0 ε).comp continuous_snd
        have hrv : Continuous (fun q : ((Fin d → ℝ) × ℝ) × ℝ => realVec q.1.1) :=
          continuous_pi fun i =>
            Complex.continuous_ofReal.comp ((continuous_apply i).comp
              (continuous_fst.comp continuous_fst))
        have hsn : Continuous (fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            (@Fin.snoc d (fun _ => ℂ) (realVec q.1.1) (circleMap 0 ε q.2))) :=
          continuous_pi fun i => by
            by_cases hi : i.1 < d
            · have he : (fun q : ((Fin d → ℝ) × ℝ) × ℝ => (@Fin.snoc d (fun _ => ℂ) (realVec q.1.1) (circleMap 0 ε q.2)) i) =
                  fun q => realVec q.1.1 ⟨i.1, hi⟩ := by ext q; simp only [Fin.snoc, hi, ↓reduceDIte]; rfl
              rw [he]; exact (continuous_apply ⟨i.1, hi⟩).comp hrv
            · have he : (fun q : ((Fin d → ℝ) × ℝ) × ℝ => (@Fin.snoc d (fun _ => ℂ) (realVec q.1.1) (circleMap 0 ε q.2)) i) =
                  fun q => circleMap 0 ε q.2 := by ext q; simp [Fin.snoc, hi]
              rw [he]; exact hcm
        have hfc : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            f j (Fin.snoc (realVec q.1.1) (circleMap 0 ε q.2)))
            (Dom ×ˢ Set.Icc 0 (2 * Real.pi)) :=
          (hf j).1.continuousOn.comp hsn.continuousOn fun q hq => by
            rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
            intro i; refine Fin.lastCases
              (by simp only [Fin.snoc_last]; rw [show ‖circleMap 0 ε q.2‖ = ε by simpa using circleMap_mem_sphere 0 hεpos.le q.2]; exact hεR)
              (fun l => by simpa [realVec, Complex.norm_real] using (hq.1.1 l).trans hδR) i
        have hPc : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            Pev (realVec q.1.1) (circleMap 0 ε q.2))
            (Dom ×ˢ Set.Icc 0 (2 * Real.pi)) := by
          refine continuousOn_finsetSum _ fun l _ => ?_
          have hhr : (P j).get l ∈ HoloReal d δ := by
            simp only [P, List.get_ofFn]; exact hnewton_hr j _
          exact (hhr.1.continuousOn.comp hrv.continuousOn
            (fun q hq => (realVec_mem_ball hδpos).mpr hq.1.1)).mul (hcm.pow _).continuousOn
        have hinv : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            (circleMap 0 ε q.2 - (q.1.2 : ℂ))⁻¹) (Dom ×ˢ Set.Icc 0 (2 * Real.pi)) := by
          refine ContinuousOn.inv₀ (hcm.continuousOn.sub
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn)
            fun q hq e => ?_
          have h1 : ‖circleMap 0 ε q.2‖ = ε := by
            simpa using circleMap_mem_sphere 0 hεpos.le q.2
          have h2 : ‖(q.1.2 : ℂ)‖ < ε := by simpa [Complex.norm_real] using hq.1.2
          rw [show circleMap 0 ε q.2 = (q.1.2 : ℂ) from sub_eq_zero.mp e] at h1; linarith
        exact (hcm.mul continuous_const).continuousOn.mul
          (hinv.mul (hfc.div hPc fun q hq =>
            hPne_sph q.1 hq.1 _ (circleMap_mem_sphere 0 hεpos.le q.2)))
      have hDom_open : IsOpen Dom := by
        have ho1 : IsOpen {x : Fin d → ℝ | ∀ i, |x i| < δ} :=
          isOpen_pi_iff.mpr fun x hx =>
            ⟨Finset.univ, fun _ => Set.Ioo (-δ) δ,
             fun i _ => ⟨isOpen_Ioo, abs_lt.mp (hx i)⟩,
             fun y hy i => abs_lt.mpr (hy i (Finset.mem_univ i))⟩
        exact ho1.prod (isOpen_lt continuous_abs continuous_const)
      have hint_cont : ContinuousOn (fun p => ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ) Dom := by
        intro p₀ hp₀
        obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hDom_open p₀ hp₀
        set r0 := r / 2
        have hr0 : 0 < r0 := half_pos hr
        have hcb : Metric.closedBall p₀ r0 ⊆ Dom := fun p hp =>
          hrsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (half_lt_self hr))
        have hca : ContinuousAt (fun p => ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ) p₀ := by
          have hsubK : Metric.closedBall p₀ r0 ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi) ⊆
              Dom ×ˢ Set.Icc 0 (2 * Real.pi) := by
            rw [Set.uIcc_of_le Real.two_pi_pos.le]
            exact Set.prod_mono hcb Set.Subset.rfl
          have hK : IsCompact (Metric.closedBall p₀ r0 ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
            (isCompact_closedBall p₀ r0).prod isCompact_uIcc
          obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hG_cont.mono hsubK)
          exact intervalIntegral.continuousAt_of_dominated_interval
            (Filter.Eventually.mono (Metric.closedBall_mem_nhds p₀ hr0) fun p hp =>
              (hG_cont.comp (Continuous.prodMk_right p).continuousOn
                (fun θ hθ => hsubK ⟨hp, hθ⟩)).aestronglyMeasurable measurableSet_uIcc
                |>.mono_set Set.uIoc_subset_uIcc)
            (Filter.Eventually.mono (Metric.closedBall_mem_nhds p₀ hr0) fun p hp =>
              Filter.Eventually.of_forall fun θ hθ =>
                hB (p, θ) ⟨hp, Set.uIoc_subset_uIcc hθ⟩)
            intervalIntegrable_const
            (Filter.Eventually.of_forall fun θ hθ =>
              ((hG_cont.mono hsubK).comp (Continuous.prodMk_left θ).continuousOn
                (fun p hp => ⟨hp, Set.uIoc_subset_uIcc hθ⟩)).continuousAt
                (Metric.closedBall_mem_nhds p₀ hr0))
        exact hca.continuousWithinAt
      have hU_eq : ∀ p ∈ Dom,
          U p = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ).re := fun p _ => by
        simp [U, G, circleIntegral, deriv_circleMap, smul_eq_mul]
      exact (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul hint_cont)).congr hU_eq
    have h0D : ((0 : Fin d → ℝ), (0 : ℝ)) ∈ Dom :=
      ⟨fun _ => by simp [hδpos], by simp [hεpos]⟩
    by_cases hpos : 0 < U (0, 0)
    · refine ⟨1, Or.inl rfl, fun x' hx' t ht => ?_⟩
      have hUp : 0 < U (x', t) := by
        by_contra hle
        have hlt : U (x', t) < 0 :=
          lt_of_le_of_ne (not_lt.mp hle) (hU_spec (x', t) ⟨hx', ht⟩).1
        rcases (isPreconnected_iff_ordConnected.mp (hDom_conn.2.image U hU_cont)).out
          ⟨(x', t), ⟨hx', ht⟩, rfl⟩ ⟨(0, 0), h0D, rfl⟩ ⟨hlt.le, hpos.le⟩ with ⟨q, hq, hUq⟩
        exact (hU_spec q hq).1 hUq
      dsimp only
      rw [(hU_spec (x', t) ⟨hx', ht⟩).2, one_mul]
      set pv := ∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)
      rcases lt_trichotomy pv 0 with hn | hz | hp
      · have hmul : pv * U (x', t) < 0 := mul_neg_of_neg_of_pos hn hUp
        simp [not_lt.mpr hn.le, hn, not_lt.mpr hmul.le, hmul]
      · simp [hz]
      · have hmul : 0 < pv * U (x', t) := mul_pos hp hUp
        simp [hp, hmul]
    · have hneg : U (0, 0) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hU_spec (0, 0) h0D).1
      refine ⟨-1, Or.inr rfl, fun x' hx' t ht => ?_⟩
      have hUn : U (x', t) < 0 := by
        by_contra hge
        have hgt : 0 < U (x', t) :=
          lt_of_le_of_ne (not_lt.mp hge) (hU_spec (x', t) ⟨hx', ht⟩).1.symm
        rcases (isPreconnected_iff_ordConnected.mp (hDom_conn.2.image U hU_cont)).out
          ⟨(0, 0), h0D, rfl⟩ ⟨(x', t), ⟨hx', ht⟩, rfl⟩ ⟨hneg.le, hgt.le⟩ with ⟨q, hq, hUq⟩
        exact (hU_spec q hq).1 hUq
      dsimp only
      rw [(hU_spec (x', t) ⟨hx', ht⟩).2, neg_one_mul]
      set pv := ∑ l : Fin (P j).length, ((P j).get l (realVec x')).re * t ^ (l : ℕ)
      rcases lt_trichotomy pv 0 with hn | hz | hp
      · have hmul : 0 < pv * U (x', t) := mul_pos_of_neg_of_neg hn hUn
        simp [not_lt.mpr hn.le, hn, hmul]
      · simp [hz]
      · have hmul : pv * U (x', t) < 0 := mul_neg_of_pos_of_neg hp hUn
        simp [hp, not_lt.mpr hmul.le, hmul]
  choose su hsu_pm hsu_eq using hex_su
  refine ⟨δ, ε, P, m, su, hδpos, hδR, hεpos, hεR, fun j => ?_⟩
  refine ⟨hm1 j, List.length_ofFn, ?_, ?_, hsu_pm j, hsu_eq j⟩
  · intro g hg
    rcases List.mem_ofFn.mp hg with ⟨l, rfl⟩
    exact hnewton_hr j _
  · intro z' hz'
    obtain ⟨roots, u, hrlen, hrb, hunz, hpoly, hfeq⟩ := hP_spec j z' hz'
    refine ⟨roots, hrlen, hrb, hpoly, fun w hw => ?_⟩
    rw [hfeq w (Metric.ball_subset_closedBall hw), hpoly, mul_eq_zero]
    have hune : u w ≠ 0 := hunz w (Metric.ball_subset_closedBall hw)
    simp only [hune, or_false]
    clear hfeq hpoly hrlen hrb
    induction roots with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
        sub_eq_zero, List.mem_cons, ih]

end Mo223506Weierstrass

-- Paste-compatible standalone glue `Mo223506SemiAnalytic`: assumes only the exact signatures exported
-- by `Mo223506Poly` and `Mo223506Weierstrass` (or concatenated directly after them).
-- We test it by concatenating `m1_poly + m2_weierstrass + m3_semianalytic`.

namespace Mo223506SemiAnalytic

open scoped BigOperators
open Polynomial Mo223506Poly Mo223506Weierstrass

lemma holoReal_goodRing (d : ℕ) (R : ℝ) : GoodRing (HoloReal d R) :=
  ⟨holoReal_const_real 0,
   holoReal_const_real 1,
   fun n => by simpa using holoReal_const_real (d := d) (R := R) (n : ℝ),
   fun hf hg => holoReal_add hf hg,
   fun hf hg => holoReal_sub hf hg,
   fun hf hg => holoReal_mul hf hg⟩

lemma toPoly_eq_fin_sum {α : Type*} :
    ∀ (P : List (α → ℂ)) (x : α),
      toPoly P x = ∑ l : Fin P.length, C (P.get l x) * X ^ (l : ℕ)
  | [], _ => by simp [toPoly]
  | f :: fs, x => by
    rw [toPoly_cons, toPoly_eq_fin_sum fs x]
    have hfin : (∑ l : Fin (f :: fs).length, C ((f :: fs).get l x) * X ^ (l : ℕ)) =
        C (f x) + ∑ l : Fin fs.length, C (fs.get l x) * X ^ ((l : ℕ) + 1) := by
      refine (Fin.sum_univ_succ (fun l : Fin (fs.length + 1) => C ((f :: fs).get l x) * X ^ (l : ℕ))).trans ?_; simp only [Fin.val_zero, pow_zero, mul_one, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]; rfl
    rw [hfin]
    rw [Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_succ]; ring

noncomputable def listProdP {α : Type*} : List (List (α → ℂ)) → List (α → ℂ)
  | [] => [(1 : α → ℂ)]
  | P :: Ps => mulP P (listProdP Ps)

lemma listProdP_good {α : Type*} {S : Set (α → ℂ)} (hS : GoodRing S) :
    ∀ {L : List (List (α → ℂ))}, (∀ P ∈ L, PGood S P) → PGood S (listProdP L)
  | [], _ => fun g hg => by rw [List.mem_singleton.mp hg]; exact hS.2.1
  | P :: Ps, h =>
    mulP_good hS (h P List.mem_cons_self)
      (listProdP_good hS fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

lemma toPoly_listProdP {α : Type*} :
    ∀ (L : List (List (α → ℂ))) (x : α),
      toPoly (listProdP L) x = (L.map fun P => toPoly P x).prod
  | [], _ => by simp [listProdP, toPoly]
  | P :: Ps, x => by simp [listProdP, toPoly_mulP, toPoly_listProdP Ps x]

lemma realPoly_map_eq_toPoly {d : ℕ} {δ : ℝ} (P : List ((Fin d → ℂ) → ℂ))
    (hP : PGood (HoloReal d δ) P) {x' : Fin d → ℝ} (hx' : ∀ i, |x' i| < δ) :
    (∑ l : Fin P.length, Polynomial.C ((P.get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)).map
      (algebraMap ℝ ℂ) = toPoly P (realVec x') := by
  rw [toPoly_eq_fin_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have him : (P.get l (realVec x')).im = 0 := (hP _ (List.get_mem P l)).2 x' hx'
  have hc : ((P.get l (realVec x')).re : ℂ) = P.get l (realVec x') :=
    Complex.ext rfl (by simpa using him.symm)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  change C (((P.get l (realVec x')).re : ℂ)) * X ^ (l : ℕ) = C (P.get l (realVec x')) * X ^ (l : ℕ)
  rw [hc]

lemma holoReal_coeff_contOn {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {C : Set (Fin d → ℝ)}
    (hC : ∀ x ∈ C, ∀ i, |x i| < δ) (P : List ((Fin d → ℂ) → ℂ))
    (hP : PGood (HoloReal d δ) P) (k : ℕ) :
    ContinuousOn (fun x' : Fin d → ℝ =>
      (∑ l : Fin P.length, Polynomial.C ((P.get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)).coeff k) C := by
  have hrv : Continuous (realVec : (Fin d → ℝ) → (Fin d → ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  by_cases hk : k < P.length
  · let lk : Fin P.length := ⟨k, hk⟩
    have heq : ∀ x' : Fin d → ℝ,
        (∑ l : Fin P.length, Polynomial.C ((P.get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)).coeff k =
          (P.get lk (realVec x')).re := fun x' => by
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single lk]
      · exact if_pos rfl
      · intro b _ hb; exact if_neg fun e => hb (Fin.ext e.symm)
      · intro h; exact (h (Finset.mem_univ lk)).elim
    simp_rw [heq]
    have hg : P.get lk ∈ HoloReal d δ := hP _ (List.get_mem P lk)
    exact Complex.continuous_re.continuousOn.comp
      (hg.1.continuousOn.comp hrv.continuousOn fun x hx => (realVec_mem_ball hδ).mpr (hC x hx))
      (Set.mapsTo_univ _ _)
  · have heq : ∀ x' : Fin d → ℝ,
        (∑ l : Fin P.length, Polynomial.C ((P.get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)).coeff k = 0 :=
      fun x' => by
        simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        exact Finset.sum_eq_zero fun l _ => if_neg (by have := l.2; omega)
    simp_rw [heq]
    exact continuousOn_const

/-- Identity principle on real open sets: if `f ∈ HoloReal d R` is nonzero at some real point of
`(-R, R)^d`, then `f ∘ realVec` is nonzero on every nonempty open subset `U ⊆ (-R, R)^d`. -/
lemma holoReal_nonzero_on_open {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin d → ℂ) → ℂ} (hf : f ∈ HoloReal d R)
    {x₂ : Fin d → ℝ} (hx₂ : ∀ i, |x₂ i| < R) (hfx₂ : f (realVec x₂) ≠ 0)
    {U : Set (Fin d → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUsub : ∀ x ∈ U, ∀ i, |x i| < R) :
    ∃ x ∈ U, f (realVec x) ≠ 0 := by
  by_contra hall
  have hzero : ∀ x ∈ U, f (realVec x) = 0 := fun x hx => not_not.mp fun h => hall ⟨x, hx, h⟩
  rcases hUne with ⟨x₁, hx₁⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x₁ hx₁
  let γ : ℂ → (Fin d → ℂ) := fun w => realVec x₁ + w • realVec (x₂ - x₁)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_diff : Differentiable ℂ γ := fun w =>
    (differentiableAt_const (realVec x₁)).add ((differentiableAt_id (x := w)).smul_const (realVec (x₂ - x₁)))
  let Ω : Set ℂ := γ ⁻¹' Metric.ball (0 : Fin d → ℂ) R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage hγ_cont
  have hΩ_conv : Convex ℝ Ω := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    change γ (a • w1 + b • w2) ∈ Metric.ball 0 R
    have haff : γ (a • w1 + b • w2) = a • γ w1 + b • γ w2 := by
      ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -(realVec x₁ i) * hab'
    rw [haff]
    exact convex_ball (0 : Fin d → ℂ) R hw1 hw2 ha hb hab
  have h0Ω : (0 : ℂ) ∈ Ω := by
    change γ 0 ∈ Metric.ball 0 R
    simpa [γ] using (realVec_mem_ball hR).mpr (hUsub x₁ hx₁)
  have h1Ω : (1 : ℂ) ∈ Ω := by
    change γ 1 ∈ Metric.ball 0 R
    have hγ1 : γ 1 = realVec x₂ := by
      ext i; simp [γ, realVec]
    rw [hγ1]; exact (realVec_mem_ball hR).mpr hx₂
  have hg_diff : DifferentiableOn ℂ (f ∘ γ) Ω :=
    hf.1.comp hγ_diff.differentiableOn fun _ hw => hw
  have hg_ana : AnalyticOnNhd ℂ (f ∘ γ) Ω := hg_diff.analyticOnNhd hΩ_open
  have hfreq : ∃ᶠ w : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ, (f ∘ γ) w = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hWo, h0W, hWV⟩
    obtain ⟨δ, hδ, hbW⟩ := Metric.isOpen_iff.mp hWo 0 h0W
    set t : ℝ := min (δ / 2) (r / (2 * (‖x₂ - x₁‖ + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hr (by positivity))
    have htW : (t : ℂ) ∈ W := hbW (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have htV : (t : ℂ) ∈ V := hWV ⟨htW, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
    have hxtU : x₁ + t • (x₂ - x₁) ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have htle : t ≤ r / (2 * (‖x₂ - x₁‖ + 1)) := min_le_right _ _
      calc t * ‖x₂ - x₁‖ ≤ t * (‖x₂ - x₁‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ ≤ (r / (2 * (‖x₂ - x₁‖ + 1))) * (‖x₂ - x₁‖ + 1) :=
            mul_le_mul_of_nonneg_right htle (by positivity)
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr)
    have hγt : γ (t : ℂ) = realVec (x₁ + t • (x₂ - x₁)) := by
      ext i; simp [γ, realVec]
    exact ⟨(t : ℂ), htV, by simp [Function.comp, hγt, hzero _ hxtU]⟩
  have hev0 : (f ∘ γ) =ᶠ[nhds (0 : ℂ)] 0 :=
    (hg_ana 0 h0Ω).frequently_zero_iff_eventually_zero.mp hfreq
  have hall0 := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conv.isPreconnected h0Ω hev0
  have hγ1 : γ 1 = realVec x₂ := by ext i; simp [γ, realVec]
  have h10 : f (realVec x₂) = 0 := by simpa [Function.comp, hγ1] using hall0 h1Ω
  exact hfx₂ h10

lemma realBox_isOpen (d : ℕ) (R : ℝ) : IsOpen {x : Fin d → ℝ | ∀ i, |x i| < R} :=
  isOpen_pi_iff.mpr fun _ hx =>
    ⟨Finset.univ, fun _ => Set.Ioo (-R) R,
     fun i _ => ⟨isOpen_Ioo, abs_lt.mp (hx i)⟩,
     fun _ hy i => abs_lt.mpr (hy i (Finset.mem_univ i))⟩

lemma realBox_isConnected (d : ℕ) {R : ℝ} (hR : 0 < R) :
    IsConnected {x : Fin d → ℝ | ∀ i, |x i| < R} := by
  refine ⟨⟨0, fun _ => by simp [hR]⟩, ?_⟩
  have : {x : Fin d → ℝ | ∀ i, |x i| < R} = Set.pi Set.univ (fun _ => Set.Ioo (-R) R) := by
    ext x; simp [abs_lt]
  rw [this]; exact (convex_pi fun _ _ => convex_Ioo (-R) R).isPreconnected

lemma holoReal_prod_nonzero {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (f : Fin m → (Fin d → ℂ) → ℂ) (hf : ∀ j, f j ∈ HoloReal d R)
    (J : Finset (Fin m))
    (hnz : ∀ j ∈ J, ∃ x : Fin d → ℝ, (∀ i, |x i| < R) ∧ f j (realVec x) ≠ 0) :
    ∃ x₀ : Fin d → ℝ, (∀ i, |x₀ i| < R) ∧ (∏ j ∈ J, f j (realVec x₀)) ≠ 0 := by
  have hrv : Continuous (realVec : (Fin d → ℝ) → (Fin d → ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  suffices ∃ U : Set (Fin d → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, ∀ i, |x i| < R) ∧
      ∀ x ∈ U, ∀ j ∈ J, f j (realVec x) ≠ 0 by
    rcases this with ⟨U, _, ⟨x₀, hx₀⟩, hsub, hall⟩
    exact ⟨x₀, hsub x₀ hx₀, Finset.prod_ne_zero_iff.mpr fun j hj => hall x₀ hx₀ j hj⟩
  induction J using Finset.cons_induction with
  | empty =>
    exact ⟨{x | ∀ i, |x i| < R}, realBox_isOpen d R, ⟨0, fun _ => by simp [hR]⟩,
      fun x hx => hx, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | cons a s has ih =>
    obtain ⟨U, hUo, hUne, hUsub, hUall⟩ :=
      ih (fun j hj => hnz j (Finset.mem_cons_of_mem hj))
    obtain ⟨x₂, hx₂, hfx₂⟩ := hnz a (Finset.mem_cons_self a s)
    obtain ⟨x₁, hx₁U, hfx₁⟩ := holoReal_nonzero_on_open hR (hf a) hx₂ hfx₂ hUo hUne hUsub
    let U' : Set (Fin d → ℝ) := {x ∈ U | f a (realVec x) ≠ 0}
    have hU'o : IsOpen U' := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxU, hfx⟩
      obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hUo x hxU
      have hca : ContinuousAt (fun y : Fin d → ℝ => f a (realVec y)) x :=
        ((hf a).1.differentiableAt
          (Metric.isOpen_ball.mem_nhds ((realVec_mem_ball hR).mpr (hUsub x hxU)))).continuousAt.comp
          hrv.continuousAt
      obtain ⟨r2, hr2, hb2⟩ := Metric.eventually_nhds_iff.mp (hca.eventually_ne hfx)
      exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy =>
        ⟨hb1 (show dist y x < r1 from lt_of_lt_of_le hy (min_le_left _ _)),
         hb2 (show dist y x < r2 from lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
    refine ⟨U', hU'o, ⟨x₁, hx₁U, hfx₁⟩, fun x hx => hUsub x hx.1, fun x hx j hj => ?_⟩
    rcases Finset.mem_cons.mp hj with rfl | hjs
    · exact hx.2
    · exact hUall x hx.1 j hjs

/-- Local semi-analytic sign-partition theorem in dimension `d`: proved by induction on `d` using
simultaneous 1D Weierstrass preparation, the Euclidean separable-radical branching tree, and
fiberwise graph-and-band decomposition. -/
theorem semianalytic_local_partition :
    ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ (m : ℕ) (f : Fin m → (Fin d → ℂ) → ℂ),
      (∀ j, f j ∈ HoloReal d R) →
      ∃ (W : Set (Fin d → ℝ)) (pieces : List (Set (Fin d → ℝ))),
        IsOpen W ∧ (0 : Fin d → ℝ) ∈ W ∧ (∀ x ∈ W, ∀ i, |x i| < R) ∧
        (∀ A ∈ pieces, IsConnected A ∧ A ⊆ W ∧
          ∀ j, ∃ s : ℤ, ∀ x ∈ A, realSign ((f j (realVec x)).re) = s) ∧
        W = ⋃ A ∈ pieces, A
  | 0, R, _, m, f, _ => by
    refine ⟨Set.univ, [Set.univ], isOpen_univ, trivial, fun _ _ i => i.elim0, ?_, by simp⟩
    intro A hA
    rw [List.mem_singleton.mp hA]
    refine ⟨⟨⟨0, trivial⟩, Set.subsingleton_of_subsingleton.isPreconnected⟩, le_rfl, fun j => ?_⟩
    refine ⟨realSign ((f j (realVec 0)).re), fun x _ => ?_⟩
    rw [Subsingleton.elim x 0]
  | d + 1, R, hR, m, f, hf => by
    classical
    have hrv : Continuous (realVec : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℂ)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    -- Step 1: Partition Fin m into Z (identically 0 on (-R,R)^{d+1}), NZ (nonzero at 0), and J.
    let Z : Finset (Fin m) := Finset.univ.filter fun j =>
      ∀ x : Fin (d + 1) → ℝ, (∀ i, |x i| < R) → (f j (realVec x)).re = 0
    let NZ : Finset (Fin m) := Finset.univ.filter fun j => (f j 0).re ≠ 0
    have hex_rj : ∀ j : Fin m, ∃ rj > 0, rj ≤ R ∧
        (j ∈ NZ → ∀ x : Fin (d + 1) → ℝ, (∀ i, |x i| < rj) →
          realSign ((f j (realVec x)).re) = realSign ((f j 0).re)) := by
      intro j
      by_cases hj : j ∈ NZ
      · have hne : (f j 0).re ≠ 0 := (Finset.mem_filter.mp hj).2
        have h0eq : realVec (0 : Fin (d + 1) → ℝ) = 0 := by ext i; simp [realVec]
        have hca : ContinuousAt (fun x : Fin (d + 1) → ℝ => (f j (realVec x)).re) 0 :=
          Complex.continuous_re.continuousAt.comp
            (((hf j).1.differentiableAt (by rw [h0eq]; exact Metric.ball_mem_nhds 0 hR)).continuousAt.comp
              hrv.continuousAt)
        obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp
          (hca.eventually (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr (show (f j (realVec 0)).re ≠ 0 by rw [h0eq]; exact hne)))))
        set rj := min R (δ0 / 2)
        refine ⟨rj, lt_min hR (half_pos hδ0), min_le_left _ _, fun _ x hx => ?_⟩
        have hxd : dist x 0 < δ0 := by
          rw [dist_zero_right, pi_norm_lt_iff hδ0]
          intro i; rw [Real.norm_eq_abs]
          exact lt_of_lt_of_le (hx i) (le_trans (min_le_right _ _) (half_le_self hδ0.le))
        have hcl : |(f j (realVec x)).re - (f j 0).re| < |(f j 0).re| / 2 := by
          simpa [Real.dist_eq, h0eq] using hball hxd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (f j (realVec x)).re < 0 := by
            rw [abs_of_neg hlt] at hcl; linarith [(abs_lt.mp hcl).2]
          simp [realSign, not_lt.mpr h1.le, h1, not_lt.mpr hlt.le, hlt]
        · have h1 : 0 < (f j (realVec x)).re := by
            rw [abs_of_pos hgt] at hcl; linarith [(abs_lt.mp hcl).1]
          simp [realSign, h1, hgt]
      · exact ⟨R, hR, le_rfl, fun h => (hj h).elim⟩
    choose rjf hrjf_pos hrjf_le hrjf_sign using hex_rj
    let Sr : Finset ℝ := insert R (NZ.image rjf)
    set R' : ℝ := Sr.min' ⟨R, Finset.mem_insert_self _ _⟩
    have hR'_pos : 0 < R' := (Finset.lt_min'_iff Sr _).mpr fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hR
      · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩; exact hrjf_pos j
    have hR'_le : R' ≤ R := Finset.min'_le Sr R (Finset.mem_insert_self _ _)
    have hNZ_const : ∀ j ∈ NZ, ∀ x : Fin (d + 1) → ℝ, (∀ i, |x i| < R') →
        realSign ((f j (realVec x)).re) = realSign ((f j 0).re) := fun j hj x hx =>
      hrjf_sign j hj x fun i => lt_of_lt_of_le (hx i)
        (Finset.min'_le Sr (rjf j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rjf hj)))
    let J : Finset (Fin m) := Finset.univ.filter fun j => j ∉ Z ∧ j ∉ NZ
    by_cases hJne : J.Nonempty
    · -- Step 2: Active germs J vanish at 0 and are nonzero somewhere in (-R', R')^{d+1}.
      have hJ_zero : ∀ j ∈ J, f j 0 = 0 := by
        intro j hj
        have hnotNZ : j ∉ NZ := (Finset.mem_filter.mp hj).2.2
        have hre0 : (f j 0).re = 0 := not_not.mp fun h =>
          hnotNZ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have h0eq : realVec (0 : Fin (d + 1) → ℝ) = 0 := by ext i; simp [realVec]
        have him0 : (f j 0).im = 0 := by
          rw [← h0eq]; exact (hf j).2 0 fun _ => by simp [hR]
        exact Complex.ext hre0 him0
      have hJ_nz : ∀ j ∈ J, ∃ x : Fin (d + 1) → ℝ, (∀ i, |x i| < R') ∧ f j (realVec x) ≠ 0 := by
        intro j hj
        have hnotZ : j ∉ Z := (Finset.mem_filter.mp hj).2.1
        have hexR : ∃ x : Fin (d + 1) → ℝ, (∀ i, |x i| < R) ∧ f j (realVec x) ≠ 0 := by
          by_contra hall
          refine hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun x hx => ?_⟩)
          have h0 : f j (realVec x) = 0 := not_not.mp fun h => hall ⟨x, hx, h⟩
          simp [h0]
        rcases hexR with ⟨x₂, hx₂, hfx₂⟩
        exact holoReal_nonzero_on_open hR (hf j) hx₂ hfx₂ (realBox_isOpen (d + 1) R')
          ⟨0, fun _ => by simp [hR'_pos]⟩ (fun x hx i => lt_of_lt_of_le (hx i) hR'_le)
      -- Step 3: Shear coordinates so every g j = f j ∘ shearC v is non-identically-zero on (0, w).
      let F : (Fin (d + 1) → ℂ) → ℂ := fun z => ∏ j ∈ J, f j z
      have hF_hr : F ∈ HoloReal (d + 1) R' := by
        have hprod : ∀ s : Finset (Fin m), (fun z => ∏ j ∈ s, f j z) ∈ HoloReal (d + 1) R' := by
          intro s; induction s using Finset.cons_induction with
          | empty =>
            have h1 := holoReal_const_real (d := d + 1) (R := R') 1
            simpa only [Finset.prod_empty, Complex.ofReal_one] using h1
          | cons a s has ih =>
            have hm := holoReal_mul (holoReal_mono hR'_le (hf a)) ih
            simpa only [Finset.prod_cons has] using hm
        exact hprod J
      obtain ⟨x₀, hx₀, hFx₀⟩ :=
        holoReal_prod_nonzero hR'_pos f (fun j => holoReal_mono hR'_le (hf j)) J hJ_nz
      obtain ⟨v, R₁, hR₁_pos, hR₁_le, hv_bound, hF_axis⟩ :=
        exists_shear_axis_nonzero hR'_pos hF_hr hx₀ hFx₀
      let g : {j // j ∈ J} → (Fin (d + 1) → ℂ) → ℂ := fun j => f j.1 ∘ shearC v
      have hg_hr : ∀ j : {j // j ∈ J}, g j ∈ HoloReal (d + 1) R₁ := fun j =>
        shearC_holoReal hR'_pos hR₁_pos hR₁_le v hv_bound (holoReal_mono hR'_le (hf j.1))
      have hg0 : ∀ j : {j // j ∈ J}, g j 0 = 0 := fun j => by
        have hs0 : shearC v 0 = 0 := by
          ext i; exact Fin.lastCases (by simp [shearC]) (fun _ => by simp [shearC]) i
        simp [g, hs0, hJ_zero j.1 j.2]
      have hgnz : ∀ j : {j // j ∈ J}, ¬ (fun w : ℂ => g j (Fin.snoc 0 w)) =ᶠ[nhds (0 : ℂ)] 0 := by
        intro ⟨j, hj⟩ hev
        refine hF_axis (hev.mono fun w (hw : g ⟨j, hj⟩ (Fin.snoc 0 w) = 0) => ?_)
        change ∏ l ∈ J, f l (shearC v (Fin.snoc 0 w)) = 0
        exact Finset.prod_eq_zero hj hw
      -- Step 4: Simultaneous Weierstrass preparation of {g j | j ∈ J}.
      obtain ⟨δ, ε, P, deg, su, hδ_pos, hδ_lt, hε_pos, hε_lt, hP⟩ :=
        weierstrass_prep_family hR₁_pos g hg_hr hg0 hgnz
      have hSδ : GoodRing (HoloReal d δ) := holoReal_goodRing d δ
      let jList : List {j // j ∈ J} := Finset.univ.toList
      let Pprod : List ((Fin d → ℂ) → ℂ) := listProdP (jList.map P)
      have hPprod_good : PGood (HoloReal d δ) Pprod :=
        listProdP_good hSδ fun Q hQ => by
          rcases List.mem_map.mp hQ with ⟨j, _, rfl⟩
          exact (hP j).2.2.1
      have hPprod_spec : ∀ z' ∈ Metric.ball (0 : Fin d → ℂ) δ,
          toPoly Pprod z' ≠ 0 ∧
          (∀ w : ℂ, (toPoly Pprod z').eval w = 0 ↔ ∃ j : {j // j ∈ J}, (toPoly (P j) z').eval w = 0) ∧
          (∀ w : ℂ, (toPoly Pprod z').eval w = 0 → ‖w‖ < ε) := by
        intro z' hz'
        have hPj_ne : ∀ j : {j // j ∈ J}, toPoly (P j) z' ≠ 0 := fun j => by
          obtain ⟨roots, _, _, hpoly, _⟩ := (hP j).2.2.2.1 z' hz'
          rw [toPoly_eq_fin_sum, hpoly]
          exact (monic_list_prod (List.forall_mem_map.mpr fun α _ => monic_X_sub_C α)).ne_zero
        have hPj_bound : ∀ (j : {j // j ∈ J}) (w : ℂ),
            (toPoly (P j) z').eval w = 0 → ‖w‖ < ε := fun j w hw => by
          obtain ⟨roots, _, hrb, hpoly, _⟩ := (hP j).2.2.2.1 z' hz'
          rw [toPoly_eq_fin_sum, hpoly] at hw
          have hmem : w ∈ roots := by
            suffices ∀ L : List ℂ, ((L.map fun α => X - C α).prod).eval w = 0 → w ∈ L from
              this roots hw
            intro L; induction L with
            | nil => intro h; simp at h
            | cons a tl ih =>
              intro h
              simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
                mul_eq_zero] at h
              exact h.elim (fun e => (sub_eq_zero.mp e).symm ▸ List.mem_cons_self)
                (fun h2 => List.mem_cons_of_mem _ (ih h2))
          simpa using hrb w hmem
        have heval_iff : ∀ (L : List {j // j ∈ J}) (w : ℂ),
            ((L.map fun j => toPoly (P j) z').prod).eval w = 0 ↔
              ∃ j ∈ L, (toPoly (P j) z').eval w = 0 := by
          intro L w; induction L with
          | nil => simp
          | cons a tl ih => simp [eval_mul, ih]
        have hne : toPoly Pprod z' ≠ 0 := by
          rw [toPoly_listProdP, List.map_map]
          exact List.prod_ne_zero fun h0 => by
            rcases List.mem_map.mp h0 with ⟨j, _, hj0⟩; exact hPj_ne j hj0
        have hiff : ∀ w : ℂ, (toPoly Pprod z').eval w = 0 ↔
            ∃ j : {j // j ∈ J}, (toPoly (P j) z').eval w = 0 := fun w => by
          rw [toPoly_listProdP, List.map_map]; change ((jList.map fun j => toPoly (P j) z').prod).eval w = 0 ↔ _; rw [heval_iff]
          exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩,
            fun ⟨j, h⟩ => ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), h⟩⟩
        exact ⟨hne, hiff, fun w hw => let ⟨j, hj⟩ := (hiff w).mp hw; hPj_bound j w hj⟩
      -- Step 5: Euclidean separable radical tree + IH in dimension d on all branch conditions.
      let brs := sqfreeBranches Pprod
      have ⟨hbrs_good, hbrs_cover⟩ := sqfreeBranches_spec hSδ Pprod hPprod_good
      let conds : List ((Fin d → ℂ) → ℂ) := brs.flatMap fun br => br.zeros ++ br.nonzeros
      have hconds_hr : ∀ l : Fin conds.length, conds.get l ∈ HoloReal d δ := fun l => by
        have hmem : conds.get l ∈ conds := List.get_mem conds l
        rcases List.mem_flatMap.mp hmem with ⟨br, hbr, hzb⟩
        have hbg := (hbrs_good br hbr).1
        rcases List.mem_append.mp hzb with hz | hnz
        · exact hbg.1 _ hz
        · exact hbg.2.1 _ hnz
      obtain ⟨Wd, pieces_d, hWd_open, h0Wd, hWd_sub, hpd_spec, hWd_eq⟩ :=
        semianalytic_local_partition d hδ_pos conds.length conds.get hconds_hr
      -- Step 6: Over each C ∈ pieces_d, pick a valid branch br and decompose C × (-ε, ε).
      have hC_lift : ∀ C ∈ pieces_d,
          ∃ fp : List (Set ((Fin d → ℝ) × ℝ)),
            (∀ B ∈ fp, IsConnected B ∧ (∀ p ∈ B, p.1 ∈ C ∧ |p.2| < ε) ∧
              ∀ j : {j // j ∈ J}, ∃ s : ℤ, ∀ p ∈ B,
                realSign ((g j (realVec (Fin.snoc p.1 p.2))).re) = s) ∧
            (∀ p : (Fin d → ℝ) × ℝ, p.1 ∈ C → |p.2| < ε → ∃ B ∈ fp, p ∈ B) := by
        intro C hC
        have ⟨hC_conn, hC_sub, hC_const⟩ := hpd_spec C hC
        have hC_box : ∀ x' ∈ C, ∀ i, |x' i| < δ := fun x' hx' => hWd_sub x' (hC_sub hx')
        rcases hC_conn.1 with ⟨x₀', hx₀'⟩
        have hx₀'B : realVec x₀' ∈ Metric.ball (0 : Fin d → ℂ) δ :=
          (realVec_mem_ball hδ_pos).mpr (hC_box x₀' hx₀')
        obtain ⟨br, hbr, hbr_x₀⟩ := hbrs_cover (realVec x₀') (hPprod_spec _ hx₀'B).1
        have ⟨hbg, hbr_sqf⟩ := hbrs_good br hbr
        have hcond_zero_iff : ∀ h ∈ conds, ∀ x' ∈ C,
            h (realVec x') = 0 ↔ h (realVec x₀') = 0 := by
          intro h hh x' hx'
          obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hh
          rcases hC_const l with ⟨s, hs⟩
          have hsign_eq : realSign ((conds.get l (realVec x')).re) =
              realSign ((conds.get l (realVec x₀')).re) := (hs x' hx').trans (hs x₀' hx₀').symm
          have hz_iff : ∀ y' ∈ C, conds.get l (realVec y') = 0 ↔
              realSign ((conds.get l (realVec y')).re) = 0 := fun y' hy' => by
            have him : (conds.get l (realVec y')).im = 0 :=
              (hconds_hr l).2 y' (hC_box y' hy')
            constructor
            · intro h0; simp [h0, realSign]
            · intro hs0
              have hre : (conds.get l (realVec y')).re = 0 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · rw [realSign, if_neg (not_lt.mpr hlt.le), if_pos hlt] at hs0; norm_num at hs0
                · rw [realSign, if_pos hgt] at hs0; norm_num at hs0
              exact Complex.ext hre him
          rw [hz_iff x' hx', hz_iff x₀' hx₀', hsign_eq]
        have hbr_all : ∀ x' ∈ C, BranchHolds br (realVec x') := fun x' hx' =>
          ⟨fun h hh => (hcond_zero_iff h
              (List.mem_flatMap.mpr ⟨br, hbr, List.mem_append_left _ hh⟩) x' hx').mpr (hbr_x₀.1 h hh),
           fun h hh => mt (hcond_zero_iff h
              (List.mem_flatMap.mpr ⟨br, hbr, List.mem_append_right _ hh⟩) x' hx').mp (hbr_x₀.2 h hh)⟩
        let Qlist : List ((Fin d → ℂ) → ℂ) := br.P0 ++ [br.lc]
        have hQ_good : PGood (HoloReal d δ) Qlist := fun h hh => by
          rcases List.mem_append.mp hh with h1 | h2
          · exact hbg.2.2.1 h h1
          · rw [List.mem_singleton.mp h2]; exact hbg.2.2.2.1
        let qR : (Fin d → ℝ) → ℝ[X] := fun x' =>
          ∑ l : Fin Qlist.length, Polynomial.C ((Qlist.get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)
        let psR : {j // j ∈ J} → (Fin d → ℝ) → ℝ[X] := fun j x' =>
          ∑ l : Fin (P j).length, Polynomial.C (((P j).get l (realVec x')).re) * (X : ℝ[X]) ^ (l : ℕ)
        set D : ℕ := max Qlist.length (Finset.univ.sup fun j : {j // j ∈ J} => (P j).length)
        have hsum_deg : ∀ {K : ℕ} (a : Fin K → ℝ),
            (∑ l : Fin K, Polynomial.C (a l) * (X : ℝ[X]) ^ (l : ℕ)).natDegree ≤ K := fun {K} a => by
          refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
          exact le_trans (natDegree_C_mul_X_pow_le (a l) l.1) l.2.le
        have hqdeg : ∀ x' ∈ C, (qR x').natDegree ≤ D := fun x' _ =>
          le_trans (hsum_deg _) (le_max_left _ _)
        have hpdeg : ∀ (j : {j // j ∈ J}), ∀ x' ∈ C, (psR j x').natDegree ≤ D := fun j x' _ =>
          le_trans (hsum_deg _) (le_trans
            (Finset.le_sup (f := fun j : {j // j ∈ J} => (P j).length) (Finset.mem_univ j))
            (le_max_right _ _))
        have hqne : ∀ x' ∈ C, qR x' ≠ 0 := fun x' hx' h0 => by
          have hx'B := (realVec_mem_ball hδ_pos).mpr (hC_box x' hx')
          have hsq := hbr_sqf (realVec x') (hPprod_spec _ hx'B).1 (hbr_all x' hx')
          have hmap := realPoly_map_eq_toPoly Qlist hQ_good (hC_box x' hx')
          change (qR x').map (algebraMap ℝ ℂ) = toPoly Qlist (realVec x') at hmap
          rw [h0, Polynomial.map_zero] at hmap
          exact hsq.2.2.1 hmap.symm
        have hqcont : ∀ k ≤ D, ContinuousOn (fun x' => (qR x').coeff k) C :=
          fun k _ => holoReal_coeff_contOn hδ_pos hC_box Qlist hQ_good k
        have hpcont : ∀ (j : {j // j ∈ J}), ∀ k ≤ D, ContinuousOn (fun x' => (psR j x').coeff k) C :=
          fun j k _ => holoReal_coeff_contOn hδ_pos hC_box (P j) (hP j).2.2.1 k
        have hqbound : ∀ x' ∈ C, ∀ z : ℂ, ((qR x').map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < ε := by
          intro x' hx' z hz
          have hx'B := (realVec_mem_ball hδ_pos).mpr (hC_box x' hx')
          have ⟨hpne, _, hpbd⟩ := hPprod_spec _ hx'B
          have hsq := hbr_sqf (realVec x') hpne (hbr_all x' hx')
          rw [realPoly_map_eq_toPoly Qlist hQ_good (hC_box x' hx')] at hz
          exact hpbd z ((hsq.2.2.2.1 z).mp hz)
        have hqsimple : ∀ x' ∈ C, ∀ z : ℂ, ((qR x').map (algebraMap ℝ ℂ)).eval z = 0 →
            ((qR x').derivative.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
          intro x' hx' z hz
          have hx'B := (realVec_mem_ball hδ_pos).mpr (hC_box x' hx')
          have hsq := hbr_sqf (realVec x') (hPprod_spec _ hx'B).1 (hbr_all x' hx')
          have hmap : (qR x').map (algebraMap ℝ ℂ) = toPoly Qlist (realVec x') :=
            realPoly_map_eq_toPoly Qlist hQ_good (hC_box x' hx')
          rw [hmap] at hz
          rw [← derivative_map, hmap]
          exact hsq.2.2.2.2 z hz
        have hproot : ∀ (j : {j // j ∈ J}), ∀ x' ∈ C, ∀ z : ℂ,
            ((psR j x').map (algebraMap ℝ ℂ)).eval z = 0 →
              ((qR x').map (algebraMap ℝ ℂ)).eval z = 0 := by
          intro j x' hx' z hz
          have hx'B := (realVec_mem_ball hδ_pos).mpr (hC_box x' hx')
          have ⟨hpne, hpiff, _⟩ := hPprod_spec _ hx'B
          have hsq := hbr_sqf (realVec x') hpne (hbr_all x' hx')
          rw [realPoly_map_eq_toPoly (P j) (hP j).2.2.1 (hC_box x' hx')] at hz
          rw [realPoly_map_eq_toPoly Qlist hQ_good (hC_box x' hx')]
          exact (hsq.2.2.2.1 z).mpr ((hpiff z).mpr ⟨j, hz⟩)
        obtain ⟨fp, hfp_spec, hfp_cov⟩ :=
          fiber_sign_decomp hC_conn hqdeg hqne hqcont hε_pos hqbound hqsimple
            psR hpdeg hpcont hproot
        refine ⟨fp, fun B hB => ?_, hfp_cov⟩
        have ⟨hBc, hBsub, hBsgn⟩ := hfp_spec B hB
        refine ⟨hBc, hBsub, fun j => ?_⟩
        rcases hBsgn j with ⟨s, hs⟩
        refine ⟨su j * s, fun p hp => ?_⟩
        have ⟨hpC, hpt⟩ := hBsub p hp
        have hunit := (hP j).2.2.2.2.2 p.1 (hC_box p.1 hpC) p.2 hpt
        have hpeval : (psR j p.1).eval p.2 =
            ∑ l : Fin (P j).length, ((P j).get l (realVec p.1)).re * p.2 ^ (l : ℕ) := by
          simp [psR, eval_finsetSum]
        change realSign ((g j (realVec (Fin.snoc p.1 p.2))).re) = su j * s
        rw [← hs p hp, hpeval]
        exact hunit
      choose fpF hfpF_spec hfpF_cov using hC_lift
      -- Step 7: Transport back via shearR_homeo v.
      let snocHomeo : Homeomorph ((Fin d → ℝ) × ℝ) (Fin (d + 1) → ℝ) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun y => (Fin.init y, y (Fin.last d))
          left_inv := fun ⟨x', t⟩ => by simp
          right_inv := fun y => Fin.snoc_init_self y
          continuous_toFun := continuous_pi fun i => by
            by_cases hi : i.1 < d
            · have he : (fun p : (Fin d → ℝ) × ℝ => (@Fin.snoc d (fun _ => ℝ) p.1 p.2) i) =
                  fun p => p.1 ⟨i.1, hi⟩ := by ext p; simp only [Fin.snoc, hi, ↓reduceDIte]; rfl
              rw [he]; exact (continuous_apply _).comp continuous_fst
            · have he : (fun p : (Fin d → ℝ) × ℝ => (@Fin.snoc d (fun _ => ℝ) p.1 p.2) i) =
                  fun p => p.2 := by ext p; simp [Fin.snoc, hi]
              rw [he]; exact continuous_snd
          continuous_invFun :=
            (continuous_pi fun l => continuous_apply (Fin.castSucc l)).prodMk
              (continuous_apply (Fin.last d)) }
      let Φ : Homeomorph ((Fin d → ℝ) × ℝ) (Fin (d + 1) → ℝ) :=
        snocHomeo.trans (shearR_homeo v)
      let W0 : Set ((Fin d → ℝ) × ℝ) := Wd ×ˢ {t : ℝ | |t| < ε}
      have hW0_open : IsOpen W0 := hWd_open.prod (isOpen_lt continuous_abs continuous_const)
      let W : Set (Fin (d + 1) → ℝ) := Φ '' W0
      have hW_open : IsOpen W := Φ.isOpenMap W0 hW0_open
      have hΦ_apply : ∀ p : (Fin d → ℝ) × ℝ, Φ p = shearR v (Fin.snoc p.1 p.2) := fun _ => rfl
      have hΦ0 : Φ (0, 0) = 0 := by
        rw [hΦ_apply]; ext i
        exact Fin.lastCases (by simp [shearR]) (fun _ => by simp [shearR]) i
      have h0W : (0 : Fin (d + 1) → ℝ) ∈ W :=
        ⟨(0, 0), ⟨h0Wd, by simp [hε_pos]⟩, hΦ0⟩
      have hW_sub_R' : ∀ x ∈ W, ∀ i, |x i| < R' := by
        rintro _ ⟨⟨x', t⟩, ⟨hx'W, htε⟩, rfl⟩ i
        have hx'δ : ∀ l, |x' l| < δ := hWd_sub x' hx'W
        have htR₁ : |t| < R₁ := lt_trans htε hε_lt
        refine Fin.lastCases ?_ (fun l => ?_) i
        · simp only [hΦ_apply, shearR, Fin.snoc_last]
          exact lt_of_lt_of_le htR₁ hR₁_le
        · simp only [hΦ_apply, shearR, Fin.snoc_castSucc, Fin.snoc_last]
          have hxR₁ : |x' l| < R₁ := lt_trans (hx'δ l) hδ_lt
          have h1 : |x' l + t * v l| ≤ |x' l| + |t| * |v l| := by
            simpa [abs_mul] using abs_add_le (x' l) (t * v l)
          have h2 : |t| * |v l| ≤ R₁ * |v l| :=
            mul_le_mul_of_nonneg_right htR₁.le (abs_nonneg _)
          calc |x' l + t * v l| < R₁ + R₁ * |v l| := by linarith
            _ = R₁ * (1 + |v l|) := by ring
            _ ≤ R' := hv_bound l
      have hW_sub : ∀ x ∈ W, ∀ i, |x i| < R :=
        fun x hx i => lt_of_lt_of_le (hW_sub_R' x hx i) hR'_le
      let pieces : List (Set (Fin (d + 1) → ℝ)) :=
        pieces_d.attach.flatMap fun ⟨C, hC⟩ => (fpF C hC).map fun B => Φ '' B
      refine ⟨W, pieces, hW_open, h0W, hW_sub, ?_, ?_⟩
      · intro A hA
        rcases List.mem_flatMap.mp hA with ⟨⟨C, hC⟩, _, hAB⟩
        rcases List.mem_map.mp hAB with ⟨B, hB, rfl⟩
        have ⟨hBc, hBsub, hBsgn⟩ := hfpF_spec C hC B hB
        have hC_sub := (hpd_spec C hC).2.1
        have hAW : Φ '' B ⊆ W := Set.image_mono fun p hp =>
          ⟨hC_sub (hBsub p hp).1, (hBsub p hp).2⟩
        refine ⟨hBc.image Φ Φ.continuous.continuousOn, hAW, fun j => ?_⟩
        by_cases hjZ : j ∈ Z
        · refine ⟨0, fun x hx => ?_⟩
          rw [(Finset.mem_filter.mp hjZ).2 x (hW_sub x (hAW hx))]
          simp [realSign]
        · by_cases hjNZ : j ∈ NZ
          · exact ⟨realSign ((f j 0).re),
              fun x hx => hNZ_const j hjNZ x (hW_sub_R' x (hAW hx))⟩
          · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjZ, hjNZ⟩
            rcases hBsgn ⟨j, hjJ⟩ with ⟨s, hs⟩
            refine ⟨s, ?_⟩
            rintro _ ⟨p, hpB, rfl⟩
            have hge : (f j (realVec (Φ p))).re = (g ⟨j, hjJ⟩ (realVec (Fin.snoc p.1 p.2))).re := by
              simp [g, hΦ_apply, shearC_realVec]
            rw [hge]; exact hs p hpB
      · ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨p, ⟨hpWd, hpt⟩, rfl⟩
          have hmem : p.1 ∈ ⋃ C ∈ pieces_d, C := hWd_eq ▸ hpWd
          rcases Set.mem_iUnion₂.mp hmem with ⟨C, hC, hpC⟩
          obtain ⟨B, hB, hpB⟩ := (hfpF_spec C hC |> fun _ => hfpF_cov C hC p hpC hpt)
          refine ⟨Φ '' B, List.mem_flatMap.mpr ⟨⟨C, hC⟩, List.mem_attach _ _,
            List.mem_map_of_mem hB⟩, ⟨p, hpB, rfl⟩⟩
        · rintro ⟨A, hA, hxA⟩
          rcases List.mem_flatMap.mp hA with ⟨⟨C, hC⟩, _, hAB⟩
          rcases List.mem_map.mp hAB with ⟨B, hB, rfl⟩
          rcases hxA with ⟨p, hpB, rfl⟩
          have ⟨hpC, hpt⟩ := (hfpF_spec C hC B hB).2.1 p hpB
          exact ⟨p, ⟨(hpd_spec C hC).2.1 hpC, hpt⟩, rfl⟩
    · -- Trivial case J = ∅: every f j has constant sign on the entire open box (-R', R')^{d+1}.
      let W : Set (Fin (d + 1) → ℝ) := {x | ∀ i, |x i| < R'}
      refine ⟨W, [W], realBox_isOpen (d + 1) R', (fun _ => by simp [hR'_pos]),
        (fun x hx i => lt_of_lt_of_le (hx i) hR'_le), ?_, by simp⟩
      intro A hA
      rw [List.mem_singleton.mp hA]
      refine ⟨realBox_isConnected (d + 1) hR'_pos, le_rfl, fun j => ?_⟩
      by_cases hjZ : j ∈ Z
      · refine ⟨0, fun x hx => ?_⟩
        rw [(Finset.mem_filter.mp hjZ).2 x (fun i => lt_of_lt_of_le (hx i) hR'_le)]
        simp [realSign]
      · have hjNZ : j ∈ NZ := by
          by_contra hnot
          exact hJne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjZ, hnot⟩⟩
        exact ⟨realSign ((f j 0).re), fun x hx => hNZ_const j hjNZ x hx⟩

end Mo223506SemiAnalytic

/-
Harmonic functions, Poisson complexification, and Arakelian level sets:
1. Weak maximum principle for harmonic functions on bounded open sets in `EuclideanSpace ℝ (Fin N)`.
2. Normalized `O(N)`-invariant probability measure on `sphere 0 1` (`N ≥ 2`), Poisson kernel
   harmonicity, normalization `∫ K(x, ω) dσ(ω) = 1`, continuous boundary limit, Poisson integral
   identity, and local holomorphic complexification `harmonic_holo_ext`.
3. Local semi-analytic connectedness of `{x ∈ sphere 0 R | M < |u x|}` via hemisphere charts
   (taking `semianalytic_local_partition` as parameter; plugged in directly during assembly),
   implying `{x ∈ sphere 0 R | M < |u x|}` is a finite union of connected sets for every `R > 0`.
4. Full proof that `{x | |u x| ≤ M}` is an Arakelian set for every `N ≥ 1`, global harmonic `u`,
   and `M > 0`.
-/

namespace Mo223506Harmonic

open scoped BigOperators Topology
open MeasureTheory

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def stdBasis (N : ℕ) : OrthonormalBasis (Fin N) ℝ (Euc N) :=
  EuclideanSpace.basisFun (Fin N) ℝ

/- ### 1. Second directional derivative and weak maximum principle -/

lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hcd : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hcd1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ((hcdU.mono hball).deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
      (Metric.ball_mem_nhds 0 hr)
  have hhda : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hcd1.differentiableAt one_ne_zero).hasDerivAt
  by_contra hpos
  have hgt : 0 < deriv (deriv g) 0 := not_le.mp hpos
  have hev_diff : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g t := by
    obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hr) fun t ht =>
      ((hcdU.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)

  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < t → 0 < deriv g t := by
    have ht := hhda.tendsto_slope_zero_right
    have hev := Filter.eventually_and.mpr
      ⟨self_mem_nhdsWithin, ht.eventually (lt_mem_nhds (half_lt_self hgt))⟩
    rw [eventually_nhdsWithin_iff] at hev
    refine hev.mono fun t himp htpos => ?_
    obtain ⟨_, hslope⟩ := himp htpos
    simp only [hd0, sub_zero, smul_eq_mul] at hslope
    have hmul := mul_lt_mul_of_pos_left hslope htpos
    rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at hmul
    rw [zero_add] at hmul; exact lt_trans (mul_pos htpos (half_pos hgt)) hmul
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_and.mpr ⟨hmax, Filter.eventually_and.mpr ⟨hev_diff, hev_pos⟩⟩)
  set t₀ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) t₀, dist s 0 < δ := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; dsimp only [t₀] at hs; linarith [hs.2]
  have hcont_g : ContinuousOn g (Set.Icc 0 t₀) := fun s hs =>
    (hball (hsub s hs)).2.1.continuousAt.continuousWithinAt
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo 0 t₀) := fun s hs =>
    (hball (hsub s ⟨hs.1.le, hs.2.le⟩)).2.1.differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g ht₀_pos hcont_g hdiff_g
  have hcpos : 0 < deriv g c := (hball (hsub c ⟨hc.1.le, hc.2.le⟩)).2.2 hc.1
  have hgle : g t₀ ≤ g 0 := (hball (hsub t₀ ⟨ht₀_pos.le, le_rfl⟩)).1
  have hdiv : (g t₀ - g 0) / (t₀ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

lemma second_dir_deriv_eq_iteratedFDeriv {N : ℕ} {f : Euc N → ℝ} {x v : Euc N}
    (hcd : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  let γ : ℝ → Euc N := fun t => x + t • v
  have hγ_has : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    simpa only [one_smul] using (h1.smul_const v).const_add x
  obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hγ0 : γ 0 = x := by simp [γ]
  have hev_d1 : (fun t : ℝ => deriv (f ∘ γ) t) =ᶠ[nhds (0 : ℝ)]
      fun t => fderiv ℝ f (γ t) v := by
    have hγc : Filter.Tendsto γ (nhds 0) (nhds x) := hγ0 ▸ (hγ_has 0).continuousAt.tendsto
    refine (hγc.eventually (Metric.ball_mem_nhds x hr)).mono fun t ht => ?_
    have hfda : DifferentiableAt ℝ f (γ t) :=
      ((hcdU.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)
    exact (hfda.hasFDerivAt.comp_hasDerivAt t (hγ_has t)).deriv
  have hcd_fd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    ((hcdU.mono hball).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
      (Metric.ball_mem_nhds x hr)
  have hfd_has : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hcd_fd.differentiableAt one_ne_zero).hasFDerivAt
  have heval_clm : HasFDerivAt (fun L : Euc N →L[ℝ] ℝ => L v)
      (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have h1 : HasFDerivAt (fun y : Euc N => fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      heval_clm.comp x hfd_has
    have h1' : HasFDerivAt (fun y : Euc N => fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) (γ 0) := by
      rwa [hγ0]
    exact h1'.comp_hasDerivAt 0 (hγ_has 0)
  change deriv (fun t : ℝ => deriv (f ∘ γ) t) 0 = _
  rw [Filter.EventuallyEq.deriv_eq hev_d1, hcomp.deriv, iteratedFDeriv_two_apply]
  rfl

lemma laplacian_eq_sum_second_partial {N : ℕ} {f : Euc N → ℝ} {x : Euc N}
    (hcd : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x =
      ∑ i : Fin N, deriv (deriv (fun t : ℝ => f (x + t • stdBasis N i))) 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdBasis N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (second_dir_deriv_eq_iteratedFDeriv hcd).symm

lemma norm_sq_second_partial {N : ℕ} (x : Euc N) (i : Fin N) :
    deriv (deriv (fun t : ℝ => ‖x + t • stdBasis N i‖ ^ 2)) 0 = 2 := by
  have heq : (fun t : ℝ => ‖x + t • stdBasis N i‖ ^ 2) =
      fun t => ‖x‖ ^ 2 + 2 * inner ℝ x (stdBasis N i) * t + t ^ 2 := by
    ext t
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, (stdBasis N).norm_eq_one i, mul_one,
      sq_abs, inner_smul_right]
    ring
  rw [heq]
  have hd1 : deriv (fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x (stdBasis N i) * t + t ^ 2) =
      fun t => 2 * inner ℝ x (stdBasis N i) + 2 * t := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x (stdBasis N i) * s)
        (2 * inner ℝ x (stdBasis N i)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * inner ℝ x (stdBasis N i))).const_add (‖x‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact (h1.add h2).deriv
  rw [hd1]
  have h3 : HasDerivAt (fun t : ℝ => 2 * inner ℝ x (stdBasis N i) + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x (stdBasis N i))
  exact h3.deriv

lemma contDiff_norm_sq_euc (N : ℕ) : ContDiff ℝ ⊤ (fun x : Euc N => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc N => ‖x‖ ^ 2) = fun x => ∑ i : Fin N, (x i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

/-- Weak maximum principle: a function continuous on `closure Ω` and harmonic on a bounded open
set `Ω ⊂ ℝ^N` (`N ≥ 1`) satisfies `u x ≤ B` on `Ω` whenever `u y ≤ B` for all `y ∈ frontier Ω`. -/
theorem weak_max_principle {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Euc N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : Euc N → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_harm : ∀ x ∈ Ω, InnerProductSpace.HarmonicAt u x)
    {B : ℝ} (hfr : ∀ y ∈ frontier Ω, u y ≤ B) :
    ∀ x ∈ Ω, u x ≤ B := by
  intro x₀ hx₀
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨R, hR⟩ := hΩ_bdd.closure.subset_closedBall 0
  have hRnn : 0 ≤ R := le_trans (norm_nonneg x₀)
    (by simpa using hR (subset_closure hx₀))
  suffices ∀ ε > 0, u x₀ ≤ B + ε * (R ^ 2 + 1) by
    by_contra hgt
    have hd : 0 < u x₀ - B := sub_pos.mpr (not_le.mp hgt)
    set ε := (u x₀ - B) / (2 * (R ^ 2 + 1))
    have hden : 0 < R ^ 2 + 1 := by positivity
    have hε : 0 < ε := div_pos hd (by positivity)
    have hle := this ε hε
    have hmul : ε * (R ^ 2 + 1) = (u x₀ - B) / 2 := by
      dsimp only [ε]; field_simp
    linarith
  intro ε hε
  let v : Euc N → ℝ := fun x => u x + ε * ‖x‖ ^ 2
  have hv_cont : ContinuousOn v (closure Ω) :=
    hu_cont.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  obtain ⟨xm, hxm_mem, hxm_max⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hv_cont
  have hxm_not_Ω : xm ∉ Ω := by
    intro hxmΩ
    have ⟨hu_cd, hu_lap⟩ := hu_harm xm hxmΩ
    have hlap0 : Laplacian.laplacian u xm = 0 := hu_lap.self_of_nhds
    have hq_cd : ContDiffAt ℝ 2 (fun x : Euc N => ε * ‖x‖ ^ 2) xm :=
      contDiffAt_const.mul (((contDiff_norm_sq_euc N).of_le (by simp)).contDiffAt)
    have hv_cd : ContDiffAt ℝ 2 v xm := hu_cd.add hq_cd
    have hv_locmax : IsLocalMax v xm :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hxmΩ) fun y hy => hxm_max (subset_closure hy)
    have hsum_le : ∑ i : Fin N,
        deriv (deriv (fun t : ℝ => v (xm + t • stdBasis N i))) 0 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      have hγ_cd : ContDiffAt ℝ 2 (fun t : ℝ => xm + t • stdBasis N i) 0 :=
        contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      have hγ0 : xm + (0 : ℝ) • stdBasis N i = xm := by simp
      have hg_cd : ContDiffAt ℝ 2 (fun t : ℝ => v (xm + t • stdBasis N i)) 0 :=
        ContDiffAt.comp (g := v) 0 (by rwa [hγ0]) hγ_cd
      have hg_max : IsLocalMax (fun t : ℝ => v (xm + t • stdBasis N i)) 0 := by
        have hc : Filter.Tendsto (fun t : ℝ => xm + t • stdBasis N i) (nhds 0) (nhds xm) := by
          have h0 := hγ_cd.continuousAt.tendsto; rwa [hγ0] at h0
        exact (hc.eventually hv_locmax).mono fun t (ht : v (xm + t • stdBasis N i) ≤ v xm) => by
          simpa [hγ0] using ht
      exact second_deriv_nonpos_of_isLocalMax hg_cd hg_max
    have hsum_eq : ∑ i : Fin N,
        deriv (deriv (fun t : ℝ => v (xm + t • stdBasis N i))) 0 = 2 * ε * (N : ℝ) := by
      have hsplit : ∀ i : Fin N,
          deriv (deriv (fun t : ℝ => v (xm + t • stdBasis N i))) 0 =
            deriv (deriv (fun t : ℝ => u (xm + t • stdBasis N i))) 0 + 2 * ε := by
        intro i
        let γ : ℝ → Euc N := fun t => xm + t • stdBasis N i
        have hγ_cd : ∀ t : ℝ, ContDiffAt ℝ 2 γ t := fun t =>
          contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
        obtain ⟨U, hU, hcdU⟩ := hu_cd.contDiffOn (m := 2) le_rfl (by simp)
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        have hγ0 : γ 0 = xm := by simp [γ]
        have h1_cd : ContDiffAt ℝ 2 (u ∘ γ) 0 :=
          ContDiffAt.comp (g := u) 0 (by rwa [hγ0]) (hγ_cd 0)
        have h2_cd : ContDiffAt ℝ 2 (fun t : ℝ => ε * ‖γ t‖ ^ 2) 0 :=
          contDiffAt_const.mul
            ((((contDiff_norm_sq_euc N).of_le (by simp)).contDiffAt (x := γ 0)).comp 0 (hγ_cd 0))
        have hev_d : deriv (fun t : ℝ => u (γ t) + ε * ‖γ t‖ ^ 2) =ᶠ[nhds (0 : ℝ)]
            fun t => deriv (u ∘ γ) t + deriv (fun s => ε * ‖γ s‖ ^ 2) t := by
          have hc : Filter.Tendsto γ (nhds 0) (nhds xm) := hγ0 ▸ (hγ_cd 0).continuousAt.tendsto
          refine (hc.eventually (Metric.ball_mem_nhds xm hr)).mono fun t ht => ?_
          have hd1 : DifferentiableAt ℝ (u ∘ γ) t :=
            (((hcdU.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds ht)).comp t
              (hγ_cd t)).differentiableAt (by norm_num)
          have hd2 : DifferentiableAt ℝ (fun s : ℝ => ε * ‖γ s‖ ^ 2) t :=
            (contDiffAt_const.mul
              ((((contDiff_norm_sq_euc N).of_le (by simp)).contDiffAt (x := γ t)).comp t
                (hγ_cd t))).differentiableAt (by norm_num)
          exact deriv_add hd1 hd2
        have hd1_da : DifferentiableAt ℝ (deriv (u ∘ γ)) 0 := by
          obtain ⟨V, hV, hVcd⟩ := h1_cd.contDiffOn (m := 2) le_rfl (by simp)
          obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.mp hV
          exact (((hVcd.mono hb1).deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
            (Metric.ball_mem_nhds 0 hr1)).differentiableAt one_ne_zero
        have hd2_eq : deriv (fun s : ℝ => ε * ‖γ s‖ ^ 2) =
            fun s => ε * deriv (fun τ => ‖γ τ‖ ^ 2) s := by
          ext s
          have hds : DifferentiableAt ℝ (fun τ : ℝ => ‖γ τ‖ ^ 2) s :=
            ((((contDiff_norm_sq_euc N).of_le (by simp)).contDiffAt (x := γ s)).comp s
              (hγ_cd s)).differentiableAt (by norm_num)
          exact deriv_const_mul ε hds
        have hd2_da : DifferentiableAt ℝ (deriv (fun s : ℝ => ε * ‖γ s‖ ^ 2)) 0 := by
          obtain ⟨V, hV, hVcd⟩ := h2_cd.contDiffOn (m := 2) le_rfl (by simp)
          obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.mp hV
          exact (((hVcd.mono hb1).deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
            (Metric.ball_mem_nhds 0 hr1)).differentiableAt one_ne_zero
        have hd2_val : deriv (deriv (fun s : ℝ => ε * ‖γ s‖ ^ 2)) 0 = 2 * ε := by
          rw [hd2_eq]
          have hq0 : ContDiffAt ℝ 2 (fun τ : ℝ => ‖γ τ‖ ^ 2) 0 :=
            (((contDiff_norm_sq_euc N).of_le (by simp)).contDiffAt (x := γ 0)).comp 0 (hγ_cd 0)
          have hqda : DifferentiableAt ℝ (deriv (fun τ : ℝ => ‖γ τ‖ ^ 2)) 0 := by
            obtain ⟨V, hV, hVcd⟩ := hq0.contDiffOn (m := 2) le_rfl (by simp)
            obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.mp hV
            exact (((hVcd.mono hb1).deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
              (Metric.ball_mem_nhds 0 hr1)).differentiableAt one_ne_zero
          rw [deriv_const_mul ε hqda, norm_sq_second_partial xm i]
          ring
        change deriv (deriv (fun t : ℝ => u (γ t) + ε * ‖γ t‖ ^ 2)) 0 = _
        rw [Filter.EventuallyEq.deriv_eq hev_d, show (fun t => deriv (u ∘ γ) t + deriv (fun s => ε * ‖γ s‖ ^ 2) t) = deriv (u ∘ γ) + deriv (fun s => ε * ‖γ s‖ ^ 2) from rfl, deriv_add hd1_da hd2_da, hd2_val]
        rfl
      simp only [hsplit, Finset.sum_add_distrib, ← laplacian_eq_sum_second_partial hu_cd,
        hlap0, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have : 0 < 2 * ε * (N : ℝ) := by positivity
    linarith
  have hxm_fr : xm ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]; exact ⟨hxm_mem, hxm_not_Ω⟩
  have huxm : u xm ≤ B := hfr xm hxm_fr
  have hnxm : ‖xm‖ ≤ R := by simpa using hR hxm_mem
  have hsq : ‖xm‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg xm]) hnxm
  have hle : u x₀ + ε * ‖x₀‖ ^ 2 ≤ u xm + ε * ‖xm‖ ^ 2 := hxm_max (subset_closure hx₀)
  have h1 : ε * ‖xm‖ ^ 2 ≤ ε * (R ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h2 : 0 ≤ ε * ‖x₀‖ ^ 2 := by positivity
  linarith

/- ### 2. Normalized `O(N)`-invariant sphere measure & Poisson integral (`N ≥ 2`) -/

noncomputable def puncBall (N : ℕ) : Set (Euc N) :=
  Metric.ball (0 : Euc N) 1 \ {0}

noncomputable def radialProj (N : ℕ) (v : Euc N) : Euc N :=
  ‖v‖⁻¹ • v

noncomputable def sphereProb (N : ℕ) : Measure (Euc N) :=
  ((volume (puncBall N))⁻¹ • volume.restrict (puncBall N)).map (radialProj N)

lemma puncBall_measurable (N : ℕ) : MeasurableSet (puncBall N) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma volume_puncBall_pos_and_lt_top {N : ℕ} (hN : 1 ≤ N) :
    0 < volume (puncBall N) ∧ volume (puncBall N) < ⊤ := by
  have heq : volume (puncBall N) = volume (Metric.ball (0 : Euc N) 1) := by
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact measure_sdiff_null (measure_singleton (0 : Euc N))
  rw [heq]
  exact ⟨Metric.measure_ball_pos volume (0 : Euc N) one_pos, measure_ball_lt_top⟩

lemma radialProj_continuousOn (N : ℕ) : ContinuousOn (radialProj N) (puncBall N) := by
  intro v hv
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
  exact ((continuousAt_id.norm.inv₀ hne).smul continuousAt_id).continuousWithinAt

lemma radialProj_norm {N : ℕ} {v : Euc N} (hv : v ≠ 0) : ‖radialProj N v‖ = 1 := by
  rw [radialProj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma sphereProb_ae_sphere {N : ℕ} :
    ∀ᵐ ω ∂(sphereProb N), ω ∈ Metric.sphere (0 : Euc N) 1 := by
  have hm : MeasurableSet {ω : Euc N | ω ∉ Metric.sphere (0 : Euc N) 1} :=
    (Metric.isClosed_sphere (x := (0 : Euc N)) (ε := 1)).measurableSet.compl
  change sphereProb N {ω : Euc N | ω ∉ Metric.sphere (0 : Euc N) 1} = 0
  have hae : AEMeasurable (radialProj N)
      ((volume (puncBall N))⁻¹ • volume.restrict (puncBall N)) :=
    ((radialProj_continuousOn N).aemeasurable (puncBall_measurable N)).smul_measure _
  rw [sphereProb, Measure.map_apply_of_aemeasurable hae hm, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (puncBall_measurable N)]
  have hempty : radialProj N ⁻¹' {ω : Euc N | ω ∉ Metric.sphere (0 : Euc N) 1} ∩ puncBall N = ∅ := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_sphere,
      dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hv
    exact hnot (radialProj_norm hv.2)
  rw [hempty, measure_empty, mul_zero]

lemma sphereProb_univ {N : ℕ} (hN : 1 ≤ N) : sphereProb N Set.univ = 1 := by
  have ⟨hpos, hlt⟩ := volume_puncBall_pos_and_lt_top hN
  have hae : AEMeasurable (radialProj N)
      ((volume (puncBall N))⁻¹ • volume.restrict (puncBall N)) :=
    ((radialProj_continuousOn N).aemeasurable (puncBall_measurable N)).smul_measure _
  rw [sphereProb, Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hlt.ne]

lemma sphereProb_integral_const {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hN : 1 ≤ N) (c : E) :
    ∫ _ : Euc N, c ∂(sphereProb N) = c := by
  rw [integral_const, Measure.real, sphereProb_univ hN, ENNReal.toReal_one, one_smul]

lemma sphereProb_integrable_of_continuousOn {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hN : 1 ≤ N) {φ : Euc N → E} (hφ : ContinuousOn φ (Metric.sphere (0 : Euc N) 1)) :
    Integrable φ (sphereProb N) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Euc N) 1).exists_bound_of_continuousOn hφ
  have hmeas : AEStronglyMeasurable φ (sphereProb N) := by
    let ψ : Euc N → E := (Metric.sphere (0 : Euc N) 1).indicator φ
    have hψm : AEStronglyMeasurable ψ (sphereProb N) :=
      (aestronglyMeasurable_indicator_iff Metric.isClosed_sphere.measurableSet).mpr
        (hφ.aestronglyMeasurable Metric.isClosed_sphere.measurableSet)
    refine hψm.congr (sphereProb_ae_sphere.mono fun ω hω => ?_)
    exact Set.indicator_of_mem hω φ
  have hfin : Integrable (fun _ : Euc N => C) (sphereProb N) :=
    by have : IsFiniteMeasure (sphereProb N) := ⟨by rw [sphereProb_univ hN]; exact ENNReal.one_lt_top⟩; exact integrable_const _
  exact hfin.mono' hmeas (sphereProb_ae_sphere.mono fun ω hω => hC ω hω)

lemma sphereProb_map_isometry {N : ℕ} (O : Euc N ≃ₗᵢ[ℝ] Euc N) :
    (sphereProb N).map O = sphereProb N := by
  set μ0 := (volume (puncBall N))⁻¹ • volume.restrict (puncBall N)
  have hae : AEMeasurable (radialProj N) μ0 :=
    ((radialProj_continuousOn N).aemeasurable (puncBall_measurable N)).smul_measure _
  change ((μ0.map (radialProj N)).map O) = μ0.map (radialProj N)
  rw [AEMeasurable.map_map_of_aemeasurable O.continuous.aemeasurable hae]
  have hcomm : (O ∘ radialProj N) = (radialProj N ∘ O) := by
    ext v; simp [Function.comp, radialProj, O.norm_map, map_smul]
  have hmap_eq : μ0.map O = μ0 := by
    have hpre : O ⁻¹' puncBall N = puncBall N := by
      ext v
      simp only [Set.mem_preimage, puncBall, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
        Set.mem_singleton_iff, O.norm_map, map_eq_zero_iff O O.injective]
    have hmp : MeasurePreserving O volume volume := O.measurePreserving
    ext S hS
    rw [Measure.map_apply O.continuous.measurable hS]
    simp only [μ0, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (O.continuous.measurable hS), Measure.restrict_apply hS]
    congr 1
    have hinter : O ⁻¹' S ∩ puncBall N = O ⁻¹' (S ∩ puncBall N) := by
      rw [Set.preimage_inter, hpre]
    rw [hinter, hmp.measure_preimage (hS.inter (puncBall_measurable N)).nullMeasurableSet]
  have hae2 : AEMeasurable (radialProj N) (μ0.map O) := by rwa [hmap_eq]
  rw [hcomm, ← AEMeasurable.map_map_of_aemeasurable hae2 O.continuous.aemeasurable, hmap_eq]

lemma exists_isometry_eq_of_norm_eq {N : ℕ} {x y : Euc N} (h : ‖x‖ = ‖y‖) :
    ∃ O : Euc N ≃ₗᵢ[ℝ] Euc N, O x = y := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨LinearIsometryEquiv.refl ℝ (Euc N), rfl⟩
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hnpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
    set w : Euc N := ‖x - y‖⁻¹ • (x - y)
    have hw1 : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hnpos.ne']
    let f : Euc N →ₗ[ℝ] Euc N :=
      { toFun := fun z => z - (2 * inner ℝ w z) • w
        map_add' := fun a b => by simp [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun c a => by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 1; congr 1; ring }
    have hnorm : ∀ z : Euc N, ‖f z‖ = ‖z‖ := fun z => by
      have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
        change ‖z - (2 * inner ℝ w z) • w‖ ^ 2 = ‖z‖ ^ 2
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm z w, norm_smul, hw1, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hinv : ∀ z : Euc N, f (f z) = z := fun z => by
      have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw1, one_pow]
      change (z - (2 * inner ℝ w z) • w) - (2 * inner ℝ w (z - (2 * inner ℝ w z) • w)) • w = z
      rw [inner_sub_right, inner_smul_right, hww, mul_one]
      rw [show 2 * (inner ℝ w z - 2 * inner ℝ w z) = -(2 * inner ℝ w z) by ring, neg_smul]
      abel
    let O : Euc N ≃ₗᵢ[ℝ] Euc N :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
        norm_map' := hnorm }
    refine ⟨O, ?_⟩
    change x - (2 * inner ℝ w x) • w = y
    have h2 : 2 * inner ℝ (x - y) x = ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm y x, h]; ring
    have hwx : inner ℝ w x = ‖x - y‖⁻¹ * inner ℝ (x - y) x := by
      dsimp only [w]; rw [real_inner_smul_left]
    rw [hwx]; dsimp only [w]; rw [smul_smul]
    have hcoef : 2 * (‖x - y‖⁻¹ * inner ℝ (x - y) x) * ‖x - y‖⁻¹ = 1 := by
      rw [show 2 * (‖x - y‖⁻¹ * inner ℝ (x - y) x) * ‖x - y‖⁻¹ =
        (2 * inner ℝ (x - y) x) / (‖x - y‖ ^ 2) by ring, h2,
        div_self (pow_ne_zero 2 hnpos.ne')]
    rw [hcoef, one_smul, sub_sub_cancel]

/- ### Poisson kernel and its properties -/

noncomputable def poissonK (N : ℕ) (x ω : Euc N) : ℝ :=
  (1 - ‖x‖ ^ 2) * (‖x - ω‖ ^ 2) ^ (-(N : ℝ) / 2)

lemma norm_sub_pos_of_ball_sphere {N : ℕ} {x ω : Euc N}
    (hx : ‖x‖ < 1) (hω : ω ∈ Metric.sphere (0 : Euc N) 1) :
    1 - ‖x‖ ≤ ‖x - ω‖ ∧ 0 < ‖x - ω‖ := by
  have hω1 : ‖ω‖ = 1 := by simpa using hω
  have htri : ‖ω‖ ≤ ‖x‖ + ‖x - ω‖ := by
    simpa [norm_sub_rev] using norm_le_insert' ω x
  exact ⟨by linarith, by linarith⟩

lemma poissonK_pos {N : ℕ} {x ω : Euc N}
    (hx : ‖x‖ < 1) (hω : ω ∈ Metric.sphere (0 : Euc N) 1) :
    0 < poissonK N x ω := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 < ‖x - ω‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_of_ball_sphere hx hω).2
  exact mul_pos h1 (Real.rpow_pos_of_pos h2 _)

lemma poissonK_contDiff_pair {N : ℕ} {r : ℝ} (hr : r < 1) :
    ContDiffOn ℝ ⊤ (fun p : Euc N × Euc N => poissonK N p.1 p.2)
      (Metric.ball 0 r ×ˢ Metric.sphere 0 1) := by
  intro ⟨x, ω⟩ ⟨hx, hω⟩
  have hx1 : ‖x‖ < 1 := lt_trans (by simpa using hx) hr
  have hspos : 0 < ‖x - ω‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_of_ball_sphere hx1 hω).2
  have hcd1 : ContDiffAt ℝ ⊤ (fun p : Euc N × Euc N => 1 - ‖p.1‖ ^ 2) (x, ω) :=
    contDiffAt_const.sub ((contDiff_norm_sq_euc N).contDiffAt.comp (x, ω) contDiffAt_fst)
  have hcd_s : ContDiffAt ℝ ⊤ (fun p : Euc N × Euc N => ‖p.1 - p.2‖ ^ 2) (x, ω) :=
    (contDiff_norm_sq_euc N).contDiffAt.comp (x, ω) (contDiffAt_fst.sub contDiffAt_snd)
  have hcd2 : ContDiffAt ℝ ⊤
      (fun p : Euc N × Euc N => (‖p.1 - p.2‖ ^ 2) ^ (-(N : ℝ) / 2)) (x, ω) :=
    hcd_s.rpow_const_of_ne hspos.ne'
  exact (hcd1.mul hcd2).contDiffWithinAt

lemma poissonK_laplacian_zero {N : ℕ} {x ω : Euc N}
    (hx : ‖x‖ < 1) (hω : ω ∈ Metric.sphere (0 : Euc N) 1) :
    ∑ i : Fin N, deriv (deriv (fun t : ℝ => poissonK N (x + t • stdBasis N i) ω)) 0 = 0 := by
  have hω1 : ‖ω‖ = 1 := by simpa using hω
  set a : ℝ := 1 - ‖x‖ ^ 2
  set s : ℝ := ‖x - ω‖ ^ 2
  set p : ℝ := -(N : ℝ) / 2
  have hspos : 0 < s := sq_pos_of_pos (norm_sub_pos_of_ball_sphere hx hω).2
  have hterm : ∀ i : Fin N,
      deriv (deriv (fun t : ℝ => poissonK N (x + t • stdBasis N i) ω)) 0 =
        -2 * s ^ p + 2 * p * (-2 * x i) * (2 * (x i - ω i)) * s ^ (p - 1) +
          2 * p * a * s ^ (p - 1) +
          p * (p - 1) * a * (2 * (x i - ω i)) ^ 2 * s ^ (p - 2) := by
    intro i
    set b : ℝ := -2 * x i
    set c : ℝ := 2 * (x i - ω i)
    let A : ℝ → ℝ := fun t => a + b * t - t ^ 2
    let S : ℝ → ℝ := fun t => s + c * t + t ^ 2
    have hA_eq : ∀ t : ℝ, 1 - ‖x + t • stdBasis N i‖ ^ 2 = A t := fun t => by
      have hin : inner ℝ x (stdBasis N i) = x i := by simp [stdBasis, EuclideanSpace.inner_single_right]
      rw [norm_add_sq_real, inner_smul_right, hin, norm_smul, Real.norm_eq_abs,
        (stdBasis N).norm_eq_one i, mul_one, sq_abs]
      dsimp only [A, a, b]; ring
    have hS_eq : ∀ t : ℝ, ‖x + t • stdBasis N i - ω‖ ^ 2 = S t := fun t => by
      have hin : inner ℝ (x - ω) (stdBasis N i) = x i - ω i := by simp [stdBasis, EuclideanSpace.inner_single_right]
      rw [show x + t • stdBasis N i - ω = (x - ω) + t • stdBasis N i by abel,
        norm_add_sq_real, inner_smul_right, hin, norm_smul, Real.norm_eq_abs,
        (stdBasis N).norm_eq_one i, mul_one, sq_abs]
      dsimp only [S, s, c]; ring
    have hfeq : (fun t : ℝ => poissonK N (x + t • stdBasis N i) ω) =
        fun t => A t * (S t) ^ p := by
      ext t; simp only [poissonK, hA_eq, hS_eq, p]
    have hA_has : ∀ t : ℝ, HasDerivAt A (b - 2 * t) t := fun t => by
      have h1 : HasDerivAt (fun τ : ℝ => a + b * τ) b t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add a
      have h2 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact h1.sub h2
    have hS_has : ∀ t : ℝ, HasDerivAt S (c + 2 * t) t := fun t => by
      have h1 : HasDerivAt (fun τ : ℝ => s + c * τ) c t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).const_add s
      have h2 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact h1.add h2
    have hS_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < S t :=
      (hS_has 0).continuousAt.eventually (lt_mem_nhds (show 0 < S 0 by simpa [S] using hspos))
    let F1 : ℝ → ℝ := fun t =>
      (b - 2 * t) * (S t) ^ p + A t * (p * (S t) ^ (p - 1) * (c + 2 * t))
    have hd1 : deriv (fun t => A t * (S t) ^ p) =ᶠ[nhds (0 : ℝ)] F1 := by
      refine hS_pos.mono fun t ht => ?_
      have hSp : HasDerivAt (fun τ => (S τ) ^ p) (p * (S t) ^ (p - 1) * (c + 2 * t)) t := by
        have := HasDerivAt.rpow_const (p := p) (hS_has t) (Or.inl ht.ne')
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact ((hA_has t).mul hSp).deriv
    have hS0 : S 0 = s := by simp [S]
    have hA0 : A 0 = a := by simp [A]
    have hSp0 : HasDerivAt (fun τ => (S τ) ^ p) (p * s ^ (p - 1) * c) 0 :=
      (HasDerivAt.rpow_const (p := p) (hS_has 0)
        (Or.inl (by rw [hS0]; exact hspos.ne'))).congr_deriv (by rw [hS0]; ring)
    have hSp1 : HasDerivAt (fun τ => (S τ) ^ (p - 1)) ((p - 1) * s ^ (p - 2) * c) 0 :=
      (HasDerivAt.rpow_const (p := p - 1) (hS_has 0)
        (Or.inl (by rw [hS0]; exact hspos.ne'))).congr_deriv
        (by rw [hS0, show p - 1 - 1 = p - 2 by ring]; ring)
    have hb_has : HasDerivAt (fun t : ℝ => b - 2 * t) (-2) 0 :=
      ((hasDerivAt_const (0 : ℝ) b).sub ((hasDerivAt_id' (0 : ℝ)).const_mul 2)).congr_deriv
        (by ring)
    have hc_has : HasDerivAt (fun t : ℝ => c + 2 * t) 2 0 :=
      ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id' (0 : ℝ)).const_mul 2)).congr_deriv
        (by ring)
    have hpart1 : HasDerivAt (fun t => (b - 2 * t) * (S t) ^ p)
        ((-2) * s ^ p + b * (p * s ^ (p - 1) * c)) 0 :=
      (hb_has.mul hSp0).congr_deriv (by rw [hS0]; ring)
    have hinner : HasDerivAt (fun t => p * (S t) ^ (p - 1) * (c + 2 * t))
        ((p * ((p - 1) * s ^ (p - 2) * c)) * c + (p * s ^ (p - 1)) * 2) 0 :=
      ((hSp1.const_mul p).mul hc_has).congr_deriv (by rw [hS0]; ring)
    have hpart2 : HasDerivAt (fun t => A t * (p * (S t) ^ (p - 1) * (c + 2 * t)))
        (b * (p * s ^ (p - 1) * c) +
          a * ((p * ((p - 1) * s ^ (p - 2) * c)) * c + (p * s ^ (p - 1)) * 2)) 0 :=
      ((hA_has 0).mul hinner).congr_deriv (by rw [hA0, hS0]; ring)
    have hF1_has : HasDerivAt F1 (((-2) * s ^ p + b * (p * s ^ (p - 1) * c)) +
        (b * (p * s ^ (p - 1) * c) +
          a * ((p * ((p - 1) * s ^ (p - 2) * c)) * c + (p * s ^ (p - 1)) * 2))) 0 :=
      hpart1.add hpart2
    rw [hfeq, Filter.EventuallyEq.deriv_eq hd1, hF1_has.deriv]
    ring
  simp_rw [hterm]
  have hs1 : s ^ p = s ^ (p - 2) * s ^ 2 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hspos]; congr 1; push_cast; ring
  have hs2 : s ^ (p - 1) = s ^ (p - 2) * s := by
    have h1 : s ^ (p - 1) = s ^ ((p - 2) + 1) := by congr 1; ring
    rw [h1, Real.rpow_add_one hspos.ne']
  have hsum_sq : ∑ i : Fin N, (x i - ω i) ^ 2 = s := by
    dsimp only [s]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_prod : ∑ i : Fin N, x i * (x i - ω i) = ‖x‖ ^ 2 - inner ℝ x ω := by
    have hnx : ‖x‖ ^ 2 = ∑ i : Fin N, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hin : inner ℝ x ω = ∑ i : Fin N, x i * ω i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hnx, hin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hs_expand : s = ‖x‖ ^ 2 - 2 * inner ℝ x ω + 1 := by
    dsimp only [s]; rw [norm_sub_sq_real, hω1]; ring
  suffices (∑ i : Fin N,
      (-2 * s ^ 2 + 2 * p * (-2 * x i) * (2 * (x i - ω i)) * s + 2 * p * a * s +
        p * (p - 1) * a * (2 * (x i - ω i)) ^ 2)) * s ^ (p - 2) = 0 by
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs1, hs2]; ring
  refine mul_eq_zero_of_left ?_ _
  have hrew : ∀ i : Fin N,
      -2 * s ^ 2 + 2 * p * (-2 * x i) * (2 * (x i - ω i)) * s + 2 * p * a * s +
        p * (p - 1) * a * (2 * (x i - ω i)) ^ 2 =
      (-2 * s ^ 2 + 2 * p * a * s) + (-8 * p * s) * (x i * (x i - ω i)) +
        (4 * p * (p - 1) * a) * (x i - ω i) ^ 2 := fun _ => by ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsum_prod, hsum_sq]
  dsimp only [p, a]
  rw [hs_expand]
  ring

lemma poissonK_joint_contDiffAt_of_ne {N : ℕ} {y ω : Euc N} (hne : y ≠ ω) :
    ∀ᶠ q : Euc N × Euc N in nhds (y, ω),
      ContDiffAt ℝ (3 : ℕ) (fun p : Euc N × Euc N => poissonK N p.1 p.2) q := by
  have hpos : 0 < ‖y - ω‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hc : Continuous (fun p : Euc N × Euc N => ‖p.1 - p.2‖ ^ 2) :=
    ((continuous_fst.sub continuous_snd).norm).pow 2
  have hopen : ∀ᶠ q : Euc N × Euc N in nhds (y, ω), 0 < ‖q.1 - q.2‖ ^ 2 :=
    hc.continuousAt.eventually (lt_mem_nhds hpos)
  have hnsq : ContDiff ℝ (3 : ℕ) (fun z : Euc N => ‖z‖ ^ 2) :=
    (contDiff_norm_sq_euc N).of_le le_top
  refine hopen.mono fun q hq => ?_
  exact (contDiffAt_const.sub (hnsq.contDiffAt.comp q contDiffAt_fst)).mul
    ((hnsq.contDiffAt.comp q (contDiffAt_fst.sub contDiffAt_snd)).rpow_const_of_ne (ne_of_gt hq))

lemma poissonK_slice_contDiffOn {N : ℕ} {ω : Euc N} (hω : ω ∈ Metric.sphere (0 : Euc N) 1) :
    ContDiffOn ℝ (3 : ℕ) (fun y => poissonK N y ω) (Metric.ball 0 1) := by
  intro y hy
  have hy1 : ‖y‖ < 1 := by simpa using hy
  have hne : y ≠ ω := norm_sub_pos_iff.mp (norm_sub_pos_of_ball_sphere hy1 hω).2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (poissonK_joint_contDiffAt_of_ne hne)
  have hcd : ContDiffAt ℝ (3 : ℕ) (fun p : Euc N × Euc N => poissonK N p.1 p.2) (y, ω) :=
    hball (Metric.mem_ball_self hδ)
  exact (hcd.comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

lemma poissonK_fderiv1_contOn {N : ℕ} {r : ℝ} (hr : r < 1) :
    ContinuousOn (fun p : Euc N × Euc N => fderiv ℝ (fun z => poissonK N z p.2) p.1)
      (Metric.closedBall 0 r ×ˢ Metric.sphere 0 1) := by
  rintro ⟨y, ω⟩ ⟨hy, hω⟩
  have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy) hr
  have hne : y ≠ ω := norm_sub_pos_iff.mp (norm_sub_pos_of_ball_sphere hy1 hω).2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (poissonK_joint_contDiffAt_of_ne hne)
  have hcd_ball : ContDiffOn ℝ (3 : ℕ) (fun p : Euc N × Euc N => poissonK N p.1 p.2)
      (Metric.ball (y, ω) δ) := fun q hq => (hball hq).contDiffWithinAt
  have hfd_cont : ContinuousOn
      (fun q : Euc N × Euc N => fderiv ℝ (fun p : Euc N × Euc N => poissonK N p.1 p.2) q)
      (Metric.ball (y, ω) δ) :=
    (hcd_ball.fderiv_of_isOpen Metric.isOpen_ball (m := (2 : ℕ)) (by norm_num)).continuousOn
  let inlCLM : Euc N →L[ℝ] Euc N × Euc N := ContinuousLinearMap.inl ℝ (Euc N) (Euc N)
  let proj1 : ((Euc N × Euc N) →L[ℝ] ℝ) →L[ℝ] (Euc N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Euc N) (Euc N × Euc N) ℝ).flip inlCLM
  have heq : ∀ q ∈ Metric.ball (y, ω) δ,
      fderiv ℝ (fun z => poissonK N z q.2) q.1 =
        proj1 (fderiv ℝ (fun p : Euc N × Euc N => poissonK N p.1 p.2) q) := by
    intro q hq
    have hda := ((hball hq).differentiableAt (by norm_num)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : Euc N => (z, q.2)) inlCLM q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact (hda.comp q.1 hinl).fderiv
  have hcomp_c : ContinuousOn
      (fun q : Euc N × Euc N => proj1 (fderiv ℝ (fun p : Euc N × Euc N => poissonK N p.1 p.2) q))
      (Metric.ball (y, ω) δ) :=
    proj1.continuous.comp_continuousOn hfd_cont
  exact ((hcomp_c.congr heq).continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).continuousWithinAt

lemma poissonK_pderiv_fderiv_contOn {N : ℕ} (i : Fin N) {r : ℝ} (hr : r < 1) :
    ContinuousOn
      (fun p : Euc N × Euc N =>
        fderiv ℝ (fun z => (fderiv ℝ (fun w => poissonK N w p.2) z) (stdBasis N i)) p.1)
      (Metric.closedBall 0 r ×ˢ Metric.sphere 0 1) := by
  rintro ⟨y, ω⟩ ⟨hy, hω⟩
  have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy) hr
  have hne : y ≠ ω := norm_sub_pos_iff.mp (norm_sub_pos_of_ball_sphere hy1 hω).2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (poissonK_joint_contDiffAt_of_ne hne)
  have hcd_ball : ContDiffOn ℝ (3 : ℕ) (fun p : Euc N × Euc N => poissonK N p.1 p.2)
      (Metric.ball (y, ω) δ) := fun q hq => (hball hq).contDiffWithinAt
  let inlCLM : Euc N →L[ℝ] Euc N × Euc N := ContinuousLinearMap.inl ℝ (Euc N) (Euc N)
  let ev_i : ((Euc N × Euc N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (inlCLM (stdBasis N i))
  let proj1 : ((Euc N × Euc N) →L[ℝ] ℝ) →L[ℝ] (Euc N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Euc N) (Euc N × Euc N) ℝ).flip inlCLM
  let g1 : Euc N × Euc N → ℝ := fun q =>
    ev_i (fderiv ℝ (fun p : Euc N × Euc N => poissonK N p.1 p.2) q)
  have hg1_cd : ContDiffOn ℝ (2 : ℕ) g1 (Metric.ball (y, ω) δ) :=
    ev_i.contDiff.comp_contDiffOn (hcd_ball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num))
  have hg1_eq : ∀ q ∈ Metric.ball (y, ω) δ,
      (fderiv ℝ (fun w => poissonK N w q.2) q.1) (stdBasis N i) = g1 q := fun q hq => by
    have hda := ((hball hq).differentiableAt (by norm_num)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : Euc N => (z, q.2)) inlCLM q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact congrArg (fun L : Euc N →L[ℝ] ℝ => L (stdBasis N i)) (hda.comp q.1 hinl).fderiv
  have hg2_cont : ContinuousOn (fun q => proj1 (fderiv ℝ g1 q)) (Metric.ball (y, ω) δ) :=
    proj1.continuous.comp_continuousOn
      (hg1_cd.fderiv_of_isOpen Metric.isOpen_ball (m := (1 : ℕ)) (by norm_num)).continuousOn
  have hg2_eq : ∀ q ∈ Metric.ball (y, ω) δ,
      fderiv ℝ (fun z => (fderiv ℝ (fun w => poissonK N w q.2) z) (stdBasis N i)) q.1 =
        proj1 (fderiv ℝ g1 q) := fun q hq => by
    have hev : (fun z => (fderiv ℝ (fun w => poissonK N w q.2) z) (stdBasis N i)) =ᶠ[nhds q.1]
        fun z => g1 (z, q.2) := by
      have hzc : ContinuousAt (fun z : Euc N => (z, q.2)) q.1 :=
        continuousAt_id.prodMk continuousAt_const
      exact (hzc.eventually (Metric.isOpen_ball.mem_nhds hq)).mono fun z hz => hg1_eq (z, q.2) hz
    have hda := ((hg1_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : Euc N => (z, q.2)) inlCLM q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    rw [Filter.EventuallyEq.fderiv_eq hev]
    exact (hda.comp q.1 hinl).fderiv
  exact ((hg2_cont.congr hg2_eq).continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).continuousWithinAt

lemma poissonK_fderiv1_slice_contOn {N : ℕ} {z : Euc N} (hz : ‖z‖ < 1) :
    ContinuousOn (fun ω : Euc N => fderiv ℝ (fun w => poissonK N w ω) z) (Metric.sphere 0 1) := by
  intro ω hω
  have hzr : z ∈ Metric.closedBall (0 : Euc N) ‖z‖ := by simp
  have hcw := poissonK_fderiv1_contOn hz (z, ω) ⟨hzr, hω⟩
  have hpw : ContinuousWithinAt (fun w : Euc N => (z, w)) (Metric.sphere 0 1) ω :=
    (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
  exact ContinuousWithinAt.comp hcw hpw (fun w hw => ⟨hzr, hw⟩)

lemma poissonK_pderiv_fderiv_slice_contOn {N : ℕ} (i : Fin N) {z : Euc N} (hz : ‖z‖ < 1) :
    ContinuousOn
      (fun ω : Euc N => fderiv ℝ (fun u => (fderiv ℝ (fun w => poissonK N w ω) u) (stdBasis N i)) z)
      (Metric.sphere 0 1) := by
  intro ω hω
  have hzr : z ∈ Metric.closedBall (0 : Euc N) ‖z‖ := by simp
  have hcw := poissonK_pderiv_fderiv_contOn i hz (z, ω) ⟨hzr, hω⟩
  have hpw : ContinuousWithinAt (fun w : Euc N => (z, w)) (Metric.sphere 0 1) ω :=
    (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
  exact ContinuousWithinAt.comp hcw hpw (fun w hw => ⟨hzr, hw⟩)

lemma poissonK_omega_contOn {N : ℕ} {z : Euc N} (hz : ‖z‖ < 1) :
    ContinuousOn (fun ω : Euc N => poissonK N z ω) (Metric.sphere 0 1) := by
  intro ω hω
  have hne : ‖z - ω‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_sub_pos_of_ball_sphere hz hω).2)
  have hbase : ContinuousAt (fun w : Euc N => ‖z - w‖ ^ 2) ω :=
    ((continuous_const.sub continuous_id).norm.pow 2).continuousAt
  exact (continuousAt_const.mul (hbase.rpow_const (Or.inl hne))).continuousWithinAt

/-- Parametric differentiation twice under `sphereProb N` gives harmonicity of the Poisson
integral `x ↦ ∫ ω, poissonK N x ω * φ ω ∂sphereProb N` on `ball 0 1`. -/
lemma poissonInt_harmonicOn {N : ℕ} (hN : 1 ≤ N) {φ : Euc N → ℝ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : Euc N) 1)) :
    ∀ x ∈ Metric.ball (0 : Euc N) 1,
      InnerProductSpace.HarmonicAt
        (fun y => ∫ ω, poissonK N y ω * φ ω ∂(sphereProb N)) x := by
  obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : Euc N) 1).exists_bound_of_continuousOn hφ
  have hσ_int : ∀ {F : Type} [NormedAddCommGroup F] {g : Euc N → F},
      ContinuousOn g (Metric.sphere (0 : Euc N) 1) → Integrable g (sphereProb N) :=
    fun hg => sphereProb_integrable_of_continuousOn hN hg
  have hσ_ae : ∀ᵐ ω ∂(sphereProb N), ω ∈ Metric.sphere (0 : Euc N) 1 := sphereProb_ae_sphere
  have hσ_const : ∀ B : ℝ, Integrable (fun _ : Euc N => B) (sphereProb N) := fun B =>
    hσ_int (continuousOn_const (c := B))
  revert hσ_int hσ_ae hσ_const
  generalize (sphereProb N) = σ
  intro hσ_int hσ_ae hσ_const
  set P : Euc N → ℝ := fun y => ∫ ω, poissonK N y ω * φ ω ∂σ
  let F1 : Euc N → Euc N → (Euc N →L[ℝ] ℝ) := fun y ω =>
    φ ω • fderiv ℝ (fun z => poissonK N z ω) y
  let F1i : Fin N → Euc N → Euc N → ℝ := fun i y ω =>
    φ ω * (fderiv ℝ (fun z => poissonK N z ω) y) (stdBasis N i)
  let F2i : Fin N → Euc N → Euc N → (Euc N →L[ℝ] ℝ) := fun i y ω =>
    φ ω • fderiv ℝ (fun z => (fderiv ℝ (fun w => poissonK N w ω) z) (stdBasis N i)) y
  have hhas1 : ∀ y ∈ Metric.ball (0 : Euc N) 1, HasFDerivAt P (∫ ω, F1 y ω ∂σ) y := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    set r := (‖y‖ + 1) / 2
    have hr1 : r < 1 := by dsimp only [r]; linarith
    set δ := (1 - ‖y‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hsub : Metric.closedBall y δ ⊆ Metric.closedBall 0 r := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖z - y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := norm_le_insert' z y
      dsimp only [r, δ] at *; linarith
    obtain ⟨B1, hB1⟩ := ((isCompact_closedBall (0 : Euc N) r).prod
      (isCompact_sphere (0 : Euc N) 1)).exists_bound_of_continuousOn (poissonK_fderiv1_contOn hr1)
    have hF_meas : ∀ᶠ z in nhds y, AEStronglyMeasurable (fun ω => poissonK N z ω * φ ω) σ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds y hδ) fun z hz => by
        have hzr : ‖z‖ ≤ r := by simpa using hsub (Metric.ball_subset_closedBall hz)
        exact (hσ_int ((poissonK_omega_contOn (lt_of_le_of_lt hzr hr1)).mul hφ)).aestronglyMeasurable
    have hF_int : Integrable (fun ω => poissonK N y ω * φ ω) σ :=
      hσ_int ((poissonK_omega_contOn hy1).mul hφ)
    have hF'_meas : AEStronglyMeasurable (F1 y) σ :=
      (hσ_int (hφ.smul (poissonK_fderiv1_slice_contOn hy1))).aestronglyMeasurable
    have hbound1 : ∀ᵐ ω ∂σ, ∀ z ∈ Metric.closedBall y δ, ‖F1 z ω‖ ≤ (|Mφ| + 1) * (|B1| + 1) :=
      hσ_ae.mono fun ω hω z hz => by
        dsimp only [F1]; rw [norm_smul]
        exact mul_le_mul (le_trans (hMφ ω hω) (by linarith [le_abs_self Mφ]))
          (le_trans (hB1 (z, ω) ⟨hsub hz, hω⟩) (by linarith [le_abs_self B1]))
          (norm_nonneg _) (by positivity)
    have hderiv1 : ∀ᵐ ω ∂σ, ∀ z ∈ Metric.closedBall y δ,
        HasFDerivAt (fun w => poissonK N w ω * φ ω) (F1 z ω) z :=
      hσ_ae.mono fun ω hω z hz => by
        have hz1 : z ∈ Metric.ball (0 : Euc N) 1 :=
          Metric.mem_ball.mpr (lt_of_le_of_lt (hsub hz) hr1)
        have hda := (((poissonK_slice_contDiffOn hω).contDiffAt
          (Metric.isOpen_ball.mem_nhds hz1)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hda.const_smul (φ ω)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => mul_comm (poissonK N w ω) (φ ω))
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.closedBall_mem_nhds y hδ) hF_meas hF_int hF'_meas hbound1 (hσ_const _) hderiv1
  have hF1_apply : ∀ (i : Fin N), ∀ y ∈ Metric.ball (0 : Euc N) 1,
      (∫ ω, F1 y ω ∂σ) (stdBasis N i) = ∫ ω, F1i i y ω ∂σ := by
    intro i y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hint : Integrable (F1 y) σ := hσ_int (hφ.smul (poissonK_fderiv1_slice_contOn hy1))
    let ev_i : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
    exact (ev_i.integral_comp_comm hint).symm
  have hhas2i : ∀ (i : Fin N), ∀ y ∈ Metric.ball (0 : Euc N) 1,
      HasFDerivAt (fun z => ∫ ω, F1i i z ω ∂σ) (∫ ω, F2i i y ω ∂σ) y := by
    intro i y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    set r := (‖y‖ + 1) / 2
    have hr1 : r < 1 := by dsimp only [r]; linarith
    set δ := (1 - ‖y‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hsub : Metric.closedBall y δ ⊆ Metric.closedBall 0 r := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖z - y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := norm_le_insert' z y
      dsimp only [r, δ] at *; linarith
    obtain ⟨B2, hB2⟩ := ((isCompact_closedBall (0 : Euc N) r).prod
      (isCompact_sphere (0 : Euc N) 1)).exists_bound_of_continuousOn
        (poissonK_pderiv_fderiv_contOn i hr1)
    let ev_i : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
    have hFi_cont : ∀ {z : Euc N}, ‖z‖ < 1 → ContinuousOn (F1i i z) (Metric.sphere 0 1) :=
      fun hz1 => hφ.mul (ev_i.continuous.comp_continuousOn (poissonK_fderiv1_slice_contOn hz1))
    have hF_meas : ∀ᶠ z in nhds y, AEStronglyMeasurable (F1i i z) σ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds y hδ) fun z hz => by
        have hzr : ‖z‖ ≤ r := by simpa using hsub (Metric.ball_subset_closedBall hz)
        exact (hσ_int (hFi_cont (lt_of_le_of_lt hzr hr1))).aestronglyMeasurable
    have hbound2 : ∀ᵐ ω ∂σ, ∀ z ∈ Metric.closedBall y δ, ‖F2i i z ω‖ ≤ (|Mφ| + 1) * (|B2| + 1) :=
      hσ_ae.mono fun ω hω z hz => by
        dsimp only [F2i]; rw [norm_smul]
        exact mul_le_mul (le_trans (hMφ ω hω) (by linarith [le_abs_self Mφ]))
          (le_trans (hB2 (z, ω) ⟨hsub hz, hω⟩) (by linarith [le_abs_self B2]))
          (norm_nonneg _) (by positivity)
    have hderiv2 : ∀ᵐ ω ∂σ, ∀ z ∈ Metric.closedBall y δ,
        HasFDerivAt (fun w => F1i i w ω) (F2i i z ω) z :=
      hσ_ae.mono fun ω hω z hz => by
        have hz1 : z ∈ Metric.ball (0 : Euc N) 1 :=
          Metric.mem_ball.mpr (lt_of_le_of_lt (hsub hz) hr1)
        have hcd1 : ContDiffOn ℝ (2 : ℕ)
            (fun w => (fderiv ℝ (fun v => poissonK N v ω) w) (stdBasis N i)) (Metric.ball 0 1) :=
          ev_i.contDiff.comp_contDiffOn
            ((poissonK_slice_contDiffOn hω).fderiv_of_isOpen Metric.isOpen_ball (by norm_num))
        have hda := ((hcd1.contDiffAt (Metric.isOpen_ball.mem_nhds hz1)).differentiableAt
          (by norm_num)).hasFDerivAt
        exact hda.const_smul (φ ω)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.closedBall_mem_nhds y hδ) hF_meas (hσ_int (hFi_cont hy1))
      (hσ_int (hφ.smul (poissonK_pderiv_fderiv_slice_contOn i hy1))).aestronglyMeasurable
      hbound2 (hσ_const _) hderiv2
  have hF2i_cont : ∀ i : Fin N, ContinuousOn (fun y => ∫ ω, F2i i y ω ∂σ) (Metric.ball 0 1) := by
    intro i y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    set r := (‖y‖ + 1) / 2
    have hr1 : r < 1 := by dsimp only [r]; linarith
    set δ := (1 - ‖y‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hsub : Metric.closedBall y δ ⊆ Metric.closedBall 0 r := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖z - y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := norm_le_insert' z y
      dsimp only [r, δ] at *; linarith
    obtain ⟨B2, hB2⟩ := ((isCompact_closedBall (0 : Euc N) r).prod
      (isCompact_sphere (0 : Euc N) 1)).exists_bound_of_continuousOn
        (poissonK_pderiv_fderiv_contOn i hr1)
    refine (MeasureTheory.continuousAt_of_dominated (bound := fun _ => (|Mφ| + 1) * (|B2| + 1))
      (Filter.Eventually.mono (Metric.ball_mem_nhds y hδ) fun z hz => by
        have hzr : ‖z‖ ≤ r := by simpa using hsub (Metric.ball_subset_closedBall hz)
        exact (hσ_int (hφ.smul (poissonK_pderiv_fderiv_slice_contOn i
          (lt_of_le_of_lt hzr hr1)))).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds y hδ) fun z hz => hσ_ae.mono fun ω hω => by
        dsimp only [F2i]; rw [norm_smul]
        exact mul_le_mul (le_trans (hMφ ω hω) (by linarith [le_abs_self Mφ]))
          (le_trans (hB2 (z, ω) ⟨hsub (Metric.ball_subset_closedBall hz), hω⟩)
            (by linarith [le_abs_self B2]))
          (norm_nonneg _) (by positivity))
      (hσ_const _)
      (hσ_ae.mono fun ω hω => by
        refine ContinuousAt.const_smul ?_ (φ ω)
        have hslice : ContinuousOn
            (fun z : Euc N =>
              fderiv ℝ (fun u => (fderiv ℝ (fun w => poissonK N w ω) u) (stdBasis N i)) z)
            (Metric.closedBall 0 r) := fun z hz => by
          have hcw := poissonK_pderiv_fderiv_contOn i hr1 (z, ω) ⟨hz, hω⟩
          have hpw : ContinuousWithinAt (fun w : Euc N => (w, ω)) (Metric.closedBall 0 r) z :=
            (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
          exact ContinuousWithinAt.comp
            (g := fun p : Euc N × Euc N =>
              fderiv ℝ (fun u => (fderiv ℝ (fun w => poissonK N w p.2) u) (stdBasis N i)) p.1)
            (f := fun w : Euc N => (w, ω)) hcw hpw (fun w hw => ⟨hw, hω⟩)
        exact hslice.continuousAt
          (Metric.closedBall_mem_nhds_of_mem (by
            rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith)))).continuousWithinAt
  have hFi_cd1 : ∀ i : Fin N, ContDiffOn ℝ 1 (fun y => ∫ ω, F1i i y ω ∂σ) (Metric.ball 0 1) := by
    intro i
    change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun y => ∫ ω, F1i i y ω ∂σ) (Metric.ball 0 1)
    rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun y hy => (hhas2i i y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hF2i_cont i).congr fun y hy => (hhas2i i y hy).fderiv
  have hP_cd2 : ContDiffOn ℝ 2 P (Metric.ball 0 1) := by
    change ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) P (Metric.ball 0 1)
    rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun y hy => (hhas1 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hbasis_eq : ∀ y ∈ Metric.ball (0 : Euc N) 1,
        fderiv ℝ P y = ∑ i : Fin N,
          (∫ ω, F1i i y ω ∂σ) • (innerSL ℝ (stdBasis N i) : Euc N →L[ℝ] ℝ) := by
      intro y hy
      rw [(hhas1 y hy).fderiv]
      ext v
      have hv : v = ∑ i : Fin N, (@inner ℝ (Euc N) _ (stdBasis N i) v) • stdBasis N i :=
        ((stdBasis N).sum_repr' v).symm
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, hF1_apply _ y hy, mul_comm]
    have hsum_cd : ContDiffOn ℝ 1
        (fun y => ∑ i : Fin N, (∫ ω, F1i i y ω ∂σ) • (innerSL ℝ (stdBasis N i) : Euc N →L[ℝ] ℝ))
        (Metric.ball 0 1) :=
      ContDiffOn.sum fun i _ => (hFi_cd1 i).smul contDiffOn_const
    exact hsum_cd.congr hbasis_eq
  have hP_lap : ∀ y ∈ Metric.ball (0 : Euc N) 1, Laplacian.laplacian P y = 0 := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis P (stdBasis N)]
    have hterm_eq : ∀ i : Fin N,
        iteratedFDeriv ℝ 2 P y ![stdBasis N i, stdBasis N i] =
          ∫ ω, (F2i i y ω) (stdBasis N i) ∂σ := by
      intro i
      rw [iteratedFDeriv_two_apply]
      let ev_i : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
      have hda_fd : DifferentiableAt ℝ (fderiv ℝ P) y := by
        have hcd1 : ContDiffOn ℝ (1 : ℕ) (fderiv ℝ P) (Metric.ball 0 1) :=
          hP_cd2.fderiv_of_isOpen Metric.isOpen_ball (m := (1 : ℕ)) (by norm_num)
        exact (hcd1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
      have hcomp_has : HasFDerivAt (fun z => (fderiv ℝ P z) (stdBasis N i))
          (ev_i.comp (fderiv ℝ (fderiv ℝ P) y)) y :=
        ev_i.hasFDerivAt.comp y hda_fd.hasFDerivAt
      have hev : (fun z => (fderiv ℝ P z) (stdBasis N i)) =ᶠ[nhds y]
          fun z => ∫ ω, F1i i z ω ∂σ :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun z hz => by
          dsimp only; rw [(hhas1 z hz).fderiv, hF1_apply i z hz]
      have hfd_eq : ev_i.comp (fderiv ℝ (fderiv ℝ P) y) = ∫ ω, F2i i y ω ∂σ := by
        rw [← hcomp_has.fderiv, hev.fderiv_eq, (hhas2i i y hy).fderiv]
      have happ := congrArg (fun L : Euc N →L[ℝ] ℝ => L (stdBasis N i)) hfd_eq
      change ((fderiv ℝ (fderiv ℝ P) y) (stdBasis N i)) (stdBasis N i) =
        ev_i (∫ ω, F2i i y ω ∂σ) at happ
      have hint2 : Integrable (F2i i y) σ :=
        hσ_int (hφ.smul (poissonK_pderiv_fderiv_slice_contOn i hy1))
      exact happ.trans (ev_i.integral_comp_comm hint2).symm
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun i _ => by
      let ev_i : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
      exact ev_i.integrable_comp (hσ_int (hφ.smul (poissonK_pderiv_fderiv_slice_contOn i hy1)))]
    refine integral_eq_zero_of_ae (hσ_ae.mono fun ω hω => ?_)
    have hcd_ω : ContDiffAt ℝ 2 (fun w => poissonK N w ω) y :=
      ((poissonK_slice_contDiffOn hω).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by norm_num)
    have hda_ω : DifferentiableAt ℝ (fderiv ℝ (fun w => poissonK N w ω)) y := by
      have h1 : ContDiffOn ℝ (2 : ℕ) (fderiv ℝ (fun w => poissonK N w ω)) (Metric.ball 0 1) :=
        (poissonK_slice_contDiffOn hω).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
      exact (h1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    have heach : ∀ i : Fin N,
        (F2i i y ω) (stdBasis N i) =
          φ ω * deriv (deriv (fun t : ℝ => poissonK N (y + t • stdBasis N i) ω)) 0 := by
      intro i
      let ev_i : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
      have hfc : fderiv ℝ (fun z => (fderiv ℝ (fun w => poissonK N w ω) z) (stdBasis N i)) y =
          ev_i.comp (fderiv ℝ (fderiv ℝ (fun w => poissonK N w ω)) y) :=
        (ev_i.hasFDerivAt.comp y hda_ω.hasFDerivAt).fderiv
      rw [second_dir_deriv_eq_iteratedFDeriv hcd_ω, iteratedFDeriv_two_apply]
      dsimp only [F2i]; rw [hfc]; rfl
    simp_rw [heach, ← Finset.mul_sum, poissonK_laplacian_zero hy1 hω, mul_zero]; rfl
  intro x hx
  exact ⟨hP_cd2.contDiffAt (Metric.isOpen_ball.mem_nhds hx),
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx) fun y hy => hP_lap y hy⟩

/-- Normalization `∫ ω, poissonK N x ω ∂sphereProb N = 1` for every `N ≥ 2` and `‖x‖ < 1`, proved
by `O(N)`-invariance and integrating the radial ODE `r^{N-1} h'(r) = const = 0`. -/
lemma poissonInt_one {N : ℕ} (hN : 2 ≤ N) {x : Euc N} (hx : ‖x‖ < 1) :
    ∫ ω, poissonK N x ω ∂(sphereProb N) = 1 := by
  have hN1 : 1 ≤ N := by omega
  have hσ_harm : ∀ y ∈ Metric.ball (0 : Euc N) 1,
      InnerProductSpace.HarmonicAt (fun z => ∫ ω, poissonK N z ω ∂(sphereProb N)) y := by
    simpa only [mul_one] using poissonInt_harmonicOn hN1 (continuousOn_const (c := (1 : ℝ)))
  have hσ_map : ∀ O : Euc N ≃ₗᵢ[ℝ] Euc N, (sphereProb N).map O = sphereProb N :=
    sphereProb_map_isometry
  have hσ_int : ∀ {f : Euc N → ℝ}, ContinuousOn f (Metric.sphere 0 1) → Integrable f (sphereProb N) :=
    fun hf => sphereProb_integrable_of_continuousOn hN1 hf
  have hσ_ae : ∀ᵐ ω ∂(sphereProb N), ω ∈ Metric.sphere (0 : Euc N) 1 := sphereProb_ae_sphere
  have hσ_one : ∫ _ : Euc N, (1 : ℝ) ∂(sphereProb N) = 1 := sphereProb_integral_const hN1 1
  revert hσ_harm hσ_map hσ_int hσ_ae hσ_one
  generalize (sphereProb N) = σ
  intro hσ_harm hσ_map hσ_int hσ_ae hσ_one
  let g : Euc N → ℝ := fun y => ∫ ω, poissonK N y ω ∂σ
  have hg_harm : ∀ y ∈ Metric.ball (0 : Euc N) 1, InnerProductSpace.HarmonicAt g y := hσ_harm
  have hg_norm : ∀ {y z : Euc N}, ‖y‖ < 1 → ‖y‖ = ‖z‖ → g y = g z := by
    intro y z hy1 h
    obtain ⟨O, rfl⟩ := exists_isometry_eq_of_norm_eq h
    have hmap : σ.map O = σ := hσ_map O
    have hOy : ‖O y‖ < 1 := by rwa [O.norm_map]
    have hcont : ContinuousOn (fun ω => poissonK N (O y) ω) (Metric.sphere 0 1) := fun ω hω => by
      have hne : ‖O y - ω‖ ^ 2 ≠ 0 :=
        ne_of_gt (sq_pos_of_pos (norm_sub_pos_of_ball_sphere hOy hω).2)
      exact (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).norm.pow 2).rpow_const
          (Or.inl hne))).continuousWithinAt
    have hasm : AEStronglyMeasurable (fun ω => poissonK N (O y) ω) (σ.map O) := by
      rw [hmap]; exact (hσ_int hcont).aestronglyMeasurable
    have heq : ∀ ω : Euc N, poissonK N (O y) (O ω) = poissonK N y ω := fun ω => by
      simp only [poissonK, O.norm_map, ← map_sub O y ω]
    symm
    calc g (O y) = ∫ ω, poissonK N (O y) ω ∂(σ.map O) := by rw [hmap]
      _ = ∫ ω, poissonK N (O y) (O ω) ∂σ := integral_map O.continuous.aemeasurable hasm
      _ = g y := by dsimp only [g]; simp_rw [heq]
  let e0 : Euc N := stdBasis N ⟨0, by omega⟩
  have he0_norm : ‖e0‖ = 1 := (stdBasis N).norm_eq_one _
  let h : ℝ → ℝ := fun t => g (t • e0)
  have hg_eq_h : ∀ {y : Euc N}, ‖y‖ < 1 → g y = h ‖y‖ := fun {y} hy1 =>
    hg_norm hy1 (by rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (norm_nonneg y)])
  have hh0 : h 0 = 1 := by
    dsimp only [h, g]
    have : ∀ ω ∈ Metric.sphere (0 : Euc N) 1, poissonK N 0 ω = 1 := fun ω hω => by
      have hω1 : ‖ω‖ = 1 := by simpa using hω
      simp [poissonK, hω1]
    rw [zero_smul, integral_congr_ae (hσ_ae.mono fun ω hω => this ω hω)]
    exact hσ_one
  have hh_cd : ContDiffOn ℝ 2 h (Set.Ioo (-1) 1) := by
    intro t ht
    have hmem : t • e0 ∈ Metric.ball (0 : Euc N) 1 := by
      simp [norm_smul, he0_norm, abs_lt.mpr ht]
    exact ((hg_harm _ hmem).1.comp t
      (contDiffAt_id.smul contDiffAt_const)).contDiffWithinAt
  have hh_deriv_cd : ContDiffOn ℝ 1 (deriv h) (Set.Ioo (-1) 1) :=
    hh_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hh_ode : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv h) r + ((N : ℝ) - 1) * (deriv h r / r) = 0 := by
    intro r ⟨hr0, hr1⟩
    set xr : Euc N := r • e0
    have hxr_mem : xr ∈ Metric.ball (0 : Euc N) 1 := by
      simp [xr, norm_smul, he0_norm, abs_of_pos hr0, hr1]
    have ⟨hcd_xr, hlap_xr⟩ := hg_harm xr hxr_mem
    have hlap0 : ∑ i : Fin N, deriv (deriv (fun t : ℝ => g (xr + t • stdBasis N i))) 0 = 0 := by
      rw [← laplacian_eq_sum_second_partial hcd_xr]; exact hlap_xr.self_of_nhds
    let i0 : Fin N := ⟨0, by omega⟩
    have hi0 : deriv (deriv (fun t : ℝ => g (xr + t • stdBasis N i0))) 0 =
        deriv (deriv h) r := by
      have heq : (fun t : ℝ => g (xr + t • stdBasis N i0)) = fun t => h (r + t) := by
        ext t; dsimp only [h, xr, e0, i0]; rw [add_smul]
      have hd1 : deriv (fun t : ℝ => h (r + t)) = fun t => deriv h (r + t) := by
        ext t; exact deriv_comp_const_add h r t
      rw [heq, hd1, deriv_comp_const_add (deriv h) r 0, add_zero]
    have hine : ∀ i : Fin N, i ≠ i0 →
        deriv (deriv (fun t : ℝ => g (xr + t • stdBasis N i))) 0 = deriv h r / r := by
      intro i hi
      let sqf : ℝ → ℝ := fun t => Real.sqrt (r ^ 2 + t ^ 2)
      have hnorm_i : ∀ t : ℝ, ‖xr + t • stdBasis N i‖ = sqf t := fun t => by
        have horth : inner ℝ e0 (stdBasis N i) = 0 :=
          (stdBasis N).inner_eq_zero hi.symm
        have hsq : ‖xr + t • stdBasis N i‖ ^ 2 = r ^ 2 + t ^ 2 := by
          rw [norm_add_sq_real, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs,
            norm_smul, (stdBasis N).norm_eq_one i, mul_one, Real.norm_eq_abs, sq_abs]
          simp only [xr, inner_smul_left, inner_smul_right, horth, mul_zero, add_zero]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have heq : (fun t : ℝ => g (xr + t • stdBasis N i)) =ᶠ[nhds (0 : ℝ)] fun t => h (sqf t) := by
        have hlt1 : ∀ᶠ t : ℝ in nhds 0, ‖xr + t • stdBasis N i‖ < 1 := by
          have hc : Continuous (fun t : ℝ => ‖xr + t • stdBasis N i‖) :=
            (continuous_const.add (continuous_id.smul continuous_const)).norm
          have h0lt : ‖xr + (0 : ℝ) • stdBasis N i‖ < 1 := by
            simp [xr, norm_smul, he0_norm, abs_of_pos hr0, hr1]
          exact (hc.tendsto 0).eventually (gt_mem_nhds h0lt)
        exact hlt1.mono fun t ht => (hg_eq_h ht).trans (congrArg h (hnorm_i t))
      have hsq_pos : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t => by positivity
      have hsqf_pos : ∀ t : ℝ, 0 < sqf t := fun t => Real.sqrt_pos.mpr (hsq_pos t)
      have hsqf_has : ∀ t : ℝ, HasDerivAt sqf (t / sqf t) t := fun t => by
        have hp : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).const_add (r ^ 2)
        have hs := hp.sqrt (hsq_pos t).ne'
        convert hs using 1
        dsimp only [sqf]; ring
      have hsqf0 : sqf 0 = r := by simp [sqf, Real.sqrt_sq hr0.le]
      have hsqf_in : ∀ᶠ t in nhds (0 : ℝ), sqf t ∈ Set.Ioo (-1 : ℝ) 1 :=
        (hsqf_has 0).continuousAt.eventually
          (isOpen_Ioo.mem_nhds (by rw [hsqf0]; exact ⟨by linarith, hr1⟩))
      have hd1 : deriv (fun t => h (sqf t)) =ᶠ[nhds (0 : ℝ)]
          fun t => deriv h (sqf t) * (t / sqf t) := by
        refine hsqf_in.mono fun t ht => ?_
        have hda : DifferentiableAt ℝ h (sqf t) :=
          ((hh_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num))
        exact (hda.hasDerivAt.comp t (hsqf_has t)).deriv
      have hd_dh : HasDerivAt (fun t => deriv h (sqf t)) 0 0 := by
        have hda : DifferentiableAt ℝ (deriv h) (sqf 0) :=
          (hh_deriv_cd.contDiffAt (isOpen_Ioo.mem_nhds (by rw [hsqf0]; exact ⟨by linarith, hr1⟩))).differentiableAt
            one_ne_zero
        exact (hda.hasDerivAt.comp 0 (hsqf_has 0)).congr_deriv (by simp [zero_div])
      have hd_q : HasDerivAt (fun t => t / sqf t) (1 / r) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).div (hsqf_has 0) (hsqf_pos 0).ne').congr_deriv (by
          rw [zero_div, hsqf0]; have : r ≠ 0 := hr0.ne'; field_simp; ring)
      have hd2 : HasDerivAt (fun t => deriv h (sqf t) * (t / sqf t)) (deriv h r / r) 0 :=
        (hd_dh.mul hd_q).congr_deriv (by rw [zero_div, hsqf0]; ring)
      rw [(Filter.EventuallyEq.deriv heq).deriv_eq, Filter.EventuallyEq.deriv_eq hd1, hd2.deriv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0,
      Finset.sum_congr rfl (fun i hi => hine i (Finset.ne_of_mem_erase hi)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hN1, Nat.cast_one] at hlap0
    exact hlap0
  -- Integrate (r^{N-1} h'(r))' = 0 on (0, 1)
  let W : ℝ → ℝ := fun r => r ^ (N - 1) * deriv h r
  have hW0 : W 0 = 0 := by simp [W, zero_pow (show N - 1 ≠ 0 by omega)]
  have hW_cont : ContinuousOn W (Set.Ico 0 1) :=
    (continuousOn_pow (N - 1)).mul
      (hh_deriv_cd.continuousOn.mono fun r hr => ⟨by linarith [hr.1], hr.2⟩)
  have hW_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 r := by
    intro r hr
    have h1 : HasDerivAt (fun s : ℝ => s ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ (N - 2)) r := by
      have hp := hasDerivAt_pow (N - 1) r
      rwa [show N - 1 - 1 = N - 2 by omega] at hp
    have h2 : HasDerivAt (deriv h) (deriv (deriv h) r) r :=
      ((hh_deriv_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2⟩)).differentiableAt
        one_ne_zero).hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    have hode := hh_ode r hr
    have hrne : r ≠ 0 := hr.1.ne'
    have hpow : r ^ (N - 1) = r ^ (N - 2) * r := by
      rw [← pow_succ]; congr 1; omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
    have hdd : deriv (deriv h) r = -(((N : ℝ) - 1) * (deriv h r / r)) := eq_neg_of_add_eq_zero_left hode
    rw [hdd, hpow, hcast]
    field_simp
    ring
  have hdh_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv h r = 0 := by
    intro r hr
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope W hr.1
      (hW_cont.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
      (fun s hs => (hW_deriv s ⟨hs.1, lt_trans hs.2 hr.2⟩).differentiableAt.differentiableWithinAt)
    have hcd0 : deriv W c = 0 := (hW_deriv c ⟨hc.1, lt_trans hc.2 hr.2⟩).deriv
    rw [hW0, sub_zero, sub_zero] at hce
    rw [hcd0] at hce
    have hWr : W r = 0 := (div_eq_zero_iff.mp hce.symm).resolve_right hr.1.ne'
    exact (mul_eq_zero.mp hWr).resolve_left (pow_ne_zero _ hr.1.ne')
  change g x = 1
  rw [hg_eq_h hx]
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0, hh0]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope h hpos
      (hh_cd.continuousOn.mono fun s hs => ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hx⟩)
      (fun s hs => ((hh_cd.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], lt_trans hs.2 hx⟩)).differentiableAt
        (by norm_num)).differentiableWithinAt)
    rw [hdh_zero c ⟨hc.1, lt_trans hc.2 hx⟩, sub_zero] at hce
    have : h ‖x‖ - h 0 = 0 := (div_eq_zero_iff.mp hce.symm).resolve_right hpos.ne'
    linarith [hh0]

/-- Continuous boundary limit of the Poisson integral on `ball 0 1` (`N ≥ 2`). -/
lemma poissonInt_tendsto_sphere {N : ℕ} (hN : 2 ≤ N) {φ : Euc N → ℝ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : Euc N) 1))
    {ω₀ : Euc N} (hω₀ : ω₀ ∈ Metric.sphere (0 : Euc N) 1) :
    Filter.Tendsto (fun x => ∫ ω, poissonK N x ω * φ ω ∂(sphereProb N))
      (nhdsWithin ω₀ (Metric.ball 0 1)) (nhds (φ ω₀)) := by
  have hN1 : 1 ≤ N := by omega
  have hσ_int : ∀ {g : Euc N → ℝ}, ContinuousOn g (Metric.sphere 0 1) → Integrable g (sphereProb N) := fun hg => sphereProb_integrable_of_continuousOn hN1 hg
  have hσ_ae : ∀ᵐ ω ∂(sphereProb N), ω ∈ Metric.sphere (0 : Euc N) 1 := sphereProb_ae_sphere
  have hσ_one : ∀ {y : Euc N}, ‖y‖ < 1 → ∫ ω, poissonK N y ω ∂(sphereProb N) = 1 := fun hy => poissonInt_one hN hy
  have hσ_c : ∀ c : ℝ, ∫ _ : Euc N, c ∂(sphereProb N) = c := fun c => sphereProb_integral_const hN1 c
  have hσ_ci : ∀ c : ℝ, Integrable (fun _ : Euc N => c) (sphereProb N) := fun _ => hσ_int continuousOn_const
  set σ : Measure (Euc N) := sphereProb N; clear_value σ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hφ_close⟩ := Metric.continuousWithinAt_iff.mp (hφ ω₀ hω₀) (ε / 2) (half_pos hε)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : Euc N) 1).exists_bound_of_continuousOn
    (hφ.sub continuousOn_const)
  set M1 : ℝ := max Mφ 0 + 1
  have hM1_pos : 0 < M1 := by positivity
  set cδ : ℝ := ((δ₁ / 2) ^ 2) ^ (-(N : ℝ) / 2)
  have hcδ_pos : 0 < cδ := Real.rpow_pos_of_pos (sq_pos_of_pos (half_pos hδ₁)) _
  set δ₂ : ℝ := ε / (4 * M1 * cδ)
  have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂_pos, fun x hxB hxd => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa using hxB
  have hxd1 : ‖x - ω₀‖ < δ₁ / 2 :=
    lt_of_lt_of_le (by simpa [dist_eq_norm] using hxd) (min_le_left _ _)
  have hxd2 : ‖x - ω₀‖ < δ₂ :=
    lt_of_lt_of_le (by simpa [dist_eq_norm] using hxd) (min_le_right _ _)
  have h1mx : 1 - ‖x‖ < δ₂ :=
    lt_of_le_of_lt (norm_sub_pos_of_ball_sphere hx1 hω₀).1 hxd2
  have hK_cont : ContinuousOn (fun ω => poissonK N x ω) (Metric.sphere 0 1) := fun ω hω =>
    (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).norm.pow 2).rpow_const
      (Or.inl (ne_of_gt (sq_pos_of_pos (norm_sub_pos_of_ball_sphere hx1 hω).2))))).continuousWithinAt
  have hint1 : Integrable (fun ω => poissonK N x ω * φ ω) σ :=
    hσ_int (hK_cont.mul hφ)
  have hint2 : Integrable (fun ω => poissonK N x ω * φ ω₀) σ :=
    (hσ_int hK_cont).mul_const (φ ω₀)
  have hdiff_eq : (∫ ω, poissonK N x ω * φ ω ∂σ) - φ ω₀ =
      ∫ ω, poissonK N x ω * (φ ω - φ ω₀) ∂σ := by
    have hone : φ ω₀ = ∫ ω, poissonK N x ω * φ ω₀ ∂σ := by
      rw [integral_mul_const, hσ_one hx1, one_mul]
    conv_lhs => rw [hone]
    rw [← integral_sub hint1 hint2]
    congr 1; ext ω; ring
  rw [Real.dist_eq, hdiff_eq]
  have hpt : ∀ᵐ ω ∂σ,
      ‖poissonK N x ω * (φ ω - φ ω₀)‖ ≤
        (ε / 2) * poissonK N x ω + (1 - ‖x‖ ^ 2) * cδ * M1 := by
    refine hσ_ae.mono fun ω hω => ?_
    have hKpos : 0 < poissonK N x ω := poissonK_pos hx1 hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKpos]
    by_cases hnear : dist ω ω₀ < δ₁
    · have hcl : |φ ω - φ ω₀| < ε / 2 := by simpa [Real.dist_eq] using hφ_close hω hnear
      have hnn : 0 ≤ (1 - ‖x‖ ^ 2) * cδ * M1 :=
        mul_nonneg (mul_nonneg (by nlinarith [norm_nonneg x]) hcδ_pos.le) hM1_pos.le
      nlinarith
    · have hge : δ₁ ≤ ‖ω - ω₀‖ := by simpa [dist_eq_norm] using not_lt.mp hnear
      have htri : ‖ω - ω₀‖ ≤ ‖x - ω‖ + ‖x - ω₀‖ := by
        calc ‖ω - ω₀‖ = ‖(ω - x) + (x - ω₀)‖ := by congr 1; abel
          _ ≤ ‖ω - x‖ + ‖x - ω₀‖ := norm_add_le _ _
          _ = ‖x - ω‖ + ‖x - ω₀‖ := by rw [norm_sub_rev]
      have hxw : δ₁ / 2 ≤ ‖x - ω‖ := by linarith
      have hsq_le : (δ₁ / 2) ^ 2 ≤ ‖x - ω‖ ^ 2 :=
        sq_le_sq' (by linarith [half_pos hδ₁]) hxw
      have hrpow_le : (‖x - ω‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ cδ :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hδ₁)) hsq_le
          (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      have hKle : poissonK N x ω ≤ (1 - ‖x‖ ^ 2) * cδ :=
        mul_le_mul_of_nonneg_left hrpow_le (by nlinarith [norm_nonneg x])
      have hφle : |φ ω - φ ω₀| ≤ M1 := by
        have := hMφ ω hω; rw [Real.norm_eq_abs] at this
        exact le_trans this (by dsimp only [M1]; linarith [le_max_left Mφ 0])
      have hprod : poissonK N x ω * |φ ω - φ ω₀| ≤ (1 - ‖x‖ ^ 2) * cδ * M1 :=
        mul_le_mul hKle hφle (abs_nonneg _)
          (mul_nonneg (by nlinarith [norm_nonneg x]) hcδ_pos.le)
      have hnn : 0 ≤ (ε / 2) * poissonK N x ω := mul_nonneg (half_pos hε).le hKpos.le
      linarith
  have hdom_int : Integrable
      (fun ω => (ε / 2) * poissonK N x ω + (1 - ‖x‖ ^ 2) * cδ * M1) σ :=
    ((hσ_int hK_cont).const_mul (ε / 2)).add
      (hσ_ci _)
  have hle1 : |∫ ω, poissonK N x ω * (φ ω - φ ω₀) ∂σ| ≤
      ∫ ω, ((ε / 2) * poissonK N x ω + (1 - ‖x‖ ^ 2) * cδ * M1) ∂σ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le hdom_int hpt
  have hint_val : (∫ ω, ((ε / 2) * poissonK N x ω + (1 - ‖x‖ ^ 2) * cδ * M1) ∂σ) =
      ε / 2 + (1 - ‖x‖ ^ 2) * cδ * M1 := by
    rw [integral_add ((hσ_int hK_cont).const_mul (ε / 2))
      (hσ_ci _),
      integral_const_mul, hσ_one hx1, mul_one, hσ_c _]
  have h1mx2 : 1 - ‖x‖ ^ 2 < 2 * δ₂ := by
    have : 1 + ‖x‖ < 2 := by linarith
    have : 0 < 1 - ‖x‖ := by linarith
    nlinarith [norm_nonneg x]
  have htail : (1 - ‖x‖ ^ 2) * cδ * M1 < ε / 2 := by
    calc (1 - ‖x‖ ^ 2) * cδ * M1 < (2 * δ₂) * cδ * M1 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1mx2 hcδ_pos) hM1_pos
      _ = ε / 2 := by dsimp only [δ₂]; field_simp; ring
  linarith

/-- Poisson integral representation: for any global harmonic `u : Euc N → ℝ` (`N ≥ 2`), center
`x₀ ∈ Euc N`, and `x ∈ ball 0 1`, `u (x₀ + x) = ∫ ω, poissonK N x ω * u (x₀ + ω) ∂sphereProb N`. -/
lemma harmonic_eq_poissonInt {N : ℕ} (hN : 2 ≤ N) {u : Euc N → ℝ}
    (hu : ∀ y, InnerProductSpace.HarmonicAt u y) (x₀ : Euc N)
    {x : Euc N} (hx : x ∈ Metric.ball (0 : Euc N) 1) :
    u (x₀ + x) = ∫ ω, poissonK N x ω * u (x₀ + ω) ∂(sphereProb N) := by
  have hN1 : 1 ≤ N := by omega
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu y).1.continuousAt
  let φ : Euc N → ℝ := fun y => u (x₀ + y)
  have hφ_cont : Continuous φ := hu_cont.comp (continuous_const.add continuous_id)
  have hφ_harm : ∀ y : Euc N, InnerProductSpace.HarmonicAt φ y := by
    intro y
    have ⟨hcd, hlap⟩ := hu (x₀ + y)
    refine ⟨hcd.comp y (contDiffAt_const.add contDiffAt_id), ?_⟩
    have hca : ContinuousAt (fun z : Euc N => x₀ + z) y := continuousAt_const.add continuousAt_id
    refine (hca.eventually hlap).mono fun z (hz : Laplacian.laplacian u (x₀ + z) = 0) => ?_
    have hcd_z := (hu (x₀ + z)).1
    have hcd_φz : ContDiffAt ℝ 2 φ z := hcd_z.comp z (contDiffAt_const.add contDiffAt_id)
    rw [laplacian_eq_sum_second_partial hcd_φz]
    have : ∀ i : Fin N, (fun t : ℝ => φ (z + t • stdBasis N i)) =
        fun t => u ((x₀ + z) + t • stdBasis N i) := fun i => by ext t; simp [φ, add_assoc]
    simp_rw [this, ← laplacian_eq_sum_second_partial hcd_z]
    exact hz
  classical
  let Pbar : Euc N → ℝ := fun y =>
    if y ∈ Metric.ball (0 : Euc N) 1 then ∫ ω, poissonK N y ω * φ ω ∂(sphereProb N) else φ y
  have hPbar_harm : ∀ y ∈ Metric.ball (0 : Euc N) 1, InnerProductSpace.HarmonicAt Pbar y := by
    intro y hy
    have hev : Pbar =ᶠ[nhds y] fun z => ∫ ω, poissonK N z ω * φ ω ∂(sphereProb N) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun z hz => if_pos hz
    have ⟨hcd, hlap⟩ := poissonInt_harmonicOn hN1 hφ_cont.continuousOn y hy
    refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
    have hlap_eq : Laplacian.laplacian Pbar =ᶠ[nhds y]
        Laplacian.laplacian (fun z => ∫ ω, poissonK N z ω * φ ω ∂(sphereProb N)) := by
      refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun z hz => ?_
      have hevz : Pbar =ᶠ[nhds z] fun w => ∫ ω, poissonK N w ω * φ ω ∂(sphereProb N) :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun w hw => if_pos hw
      have hcd1 : ContDiffAt ℝ 2 (fun w => ∫ ω, poissonK N w ω * φ ω ∂(sphereProb N)) z :=
        (poissonInt_harmonicOn hN1 hφ_cont.continuousOn z hz).1
      have hcd2 : ContDiffAt ℝ 2 Pbar z := hcd1.congr_of_eventuallyEq hevz
      have hit : iteratedFDeriv ℝ 2 Pbar z = iteratedFDeriv ℝ 2 (fun w => ∫ ω, poissonK N w ω * φ ω ∂(sphereProb N)) z := (Filter.EventuallyEq.iteratedFDeriv ℝ hevz 2).self_of_nhds
      have hl1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Pbar (stdBasis N)) z
      have hl2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun w => ∫ ω, poissonK N w ω * φ ω ∂(sphereProb N)) (stdBasis N)) z
      change Laplacian.laplacian Pbar z = _
      rw [hl1, hl2, hit]
    exact hlap_eq.trans hlap
  have hPbar_cont : ContinuousOn Pbar (closure (Metric.ball (0 : Euc N) 1)) := by
    rw [closure_ball (0 : Euc N) one_ne_zero]
    intro y hy
    by_cases hyB : y ∈ Metric.ball (0 : Euc N) 1
    · exact ((hPbar_harm y hyB).1.continuousAt).continuousWithinAt
    · have hyS : y ∈ Metric.sphere (0 : Euc N) 1 := by
        simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
          dist_zero_right] at hy hyB ⊢
        linarith
      have hPy : Pbar y = φ y := if_neg hyB
      rw [Metric.continuousWithinAt_iff, hPy]
      intro ε hε
      have ht := Metric.tendsto_nhdsWithin_nhds.mp
        (poissonInt_tendsto_sphere hN hφ_cont.continuousOn hyS) ε hε
      rcases ht with ⟨δ₁, hδ₁, hb1⟩
      rcases Metric.continuousAt_iff.mp hφ_cont.continuousAt ε hε with ⟨δ₂, hδ₂, hb2⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z _ hzd => ?_⟩
      by_cases hzB : z ∈ Metric.ball (0 : Euc N) 1
      · dsimp only [Pbar]; rw [if_pos hzB]
        exact hb1 hzB (lt_of_lt_of_le hzd (min_le_left _ _))
      · dsimp only [Pbar]; rw [if_neg hzB]
        exact hb2 (lt_of_lt_of_le hzd (min_le_right _ _))
  have harm_sub : ∀ {f g : Euc N → ℝ} {y : Euc N},
      InnerProductSpace.HarmonicAt f y → InnerProductSpace.HarmonicAt g y →
        InnerProductSpace.HarmonicAt (fun z => f z - g z) y := by
    intro f g y ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    obtain ⟨U1, hU1, hcd1⟩ := hf1.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U2, hU2, hcd2⟩ := hg1.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hU1 hU2) (Filter.inter_mem hf2 hg2))
    refine ⟨hf1.sub hg1, Filter.Eventually.mono (Metric.ball_mem_nhds y hr) fun z hz => ?_⟩
    have ⟨⟨hzU1, hzU2⟩, hzf, hzg⟩ := hsub hz
    have hfz_cd : ContDiffAt ℝ 2 f z :=
      (hcd1.mono fun w hw => (hsub hw).1.1).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hgz_cd : ContDiffAt ℝ 2 g z :=
      (hcd2.mono fun w hw => (hsub hw).1.2).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hsub_eq : iteratedFDeriv ℝ 2 (fun w => f w - g w) z =
        iteratedFDeriv ℝ 2 f z - iteratedFDeriv ℝ 2 g z := by
      ext m
      change iteratedFDeriv ℝ 2 (fun w => f w - g w) z m =
        iteratedFDeriv ℝ 2 f z m - iteratedFDeriv ℝ 2 g z m
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hfev : fderiv ℝ (fun w => f w - g w) =ᶠ[nhds z] fun w => fderiv ℝ f w - fderiv ℝ g w :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
          have df := ((hcd1.mono fun q hq => (hsub hq).1.1).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
          have dg := ((hcd2.mono fun q hq => (hsub hq).1.2).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
          exact fderiv_sub df dg
      have hdf1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
        (((hcd1.mono fun q hq => (hsub hq).1.1).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
      have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
        (((hcd2.mono fun q hq => (hsub hq).1.2).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
      rw [hfev.fderiv_eq, fderiv_fun_sub hdf1 hdf2]; rfl
    have hlapf : Laplacian.laplacian f z =
        ∑ i : Fin N, iteratedFDeriv ℝ 2 f z ![stdBasis N i, stdBasis N i] :=
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdBasis N)) z
    have hlapg : Laplacian.laplacian g z =
        ∑ i : Fin N, iteratedFDeriv ℝ 2 g z ![stdBasis N i, stdBasis N i] :=
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (stdBasis N)) z
    have hlapfg : Laplacian.laplacian (fun w => f w - g w) z =
        ∑ i : Fin N, iteratedFDeriv ℝ 2 (fun w => f w - g w) z ![stdBasis N i, stdBasis N i] :=
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun w => f w - g w) (stdBasis N)) z
    rw [hlapfg, hsub_eq]
    change ∑ i : Fin N, (iteratedFDeriv ℝ 2 f z ![stdBasis N i, stdBasis N i] -
      iteratedFDeriv ℝ 2 g z ![stdBasis N i, stdBasis N i]) = 0
    rw [Finset.sum_sub_distrib, ← hlapf, ← hlapg, hzf, hzg, sub_self]
  have hfr_eq : ∀ y ∈ frontier (Metric.ball (0 : Euc N) 1), Pbar y = φ y := by
    intro y hy
    rw [frontier_ball (0 : Euc N) one_ne_zero] at hy
    have hnot : y ∉ Metric.ball (0 : Euc N) 1 := by
      simp only [Metric.mem_sphere, Metric.mem_ball, dist_zero_right] at hy ⊢; linarith
    exact if_neg hnot
  have hle1 : φ x - Pbar x ≤ 0 :=
    weak_max_principle hN1 Metric.isOpen_ball Metric.isBounded_ball
      (hφ_cont.continuousOn.sub hPbar_cont)
      (fun y hy => harm_sub (hφ_harm y) (hPbar_harm y hy))
      (fun y hy => by show φ y - Pbar y ≤ 0; rw [hfr_eq y hy, sub_self]) x hx
  have hle2 : Pbar x - φ x ≤ 0 :=
    weak_max_principle hN1 Metric.isOpen_ball Metric.isBounded_ball
      (hPbar_cont.sub hφ_cont.continuousOn)
      (fun y hy => harm_sub (hPbar_harm y hy) (hφ_harm y))
      (fun y hy => by show Pbar y - φ y ≤ 0; rw [hfr_eq y hy, sub_self]) x hx
  have hPx : Pbar x = ∫ ω, poissonK N x ω * φ ω ∂(sphereProb N) := if_pos hx
  linarith

/- ### 3. Holomorphic complexification of harmonic functions via Poisson kernel -/

noncomputable def complexPoissonK (N : ℕ) (z : Fin N → ℂ) (ω : Euc N) : ℂ :=
  (1 - ∑ i : Fin N, z i ^ 2) * (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2) ^ (-(N : ℂ) / 2)

lemma sum_sub_sq_re_gt {N : ℕ} (hN : 1 ≤ N) {z : Fin N → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin N → ℂ) (1 / (4 * (N : ℝ))))
    {ω : Euc N} (hω : ω ∈ Metric.sphere (0 : Euc N) 1) :
    (1 : ℝ) / 2 ≤ (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2).re := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
  have hzi : ∀ i : Fin N, ‖z i‖ < 1 / (4 * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrpos] at hz
    exact hz
  let xr : Euc N := WithLp.toLp 2 (fun i : Fin N => (z i).re)
  have hxr_norm : ‖xr‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have heach : ∀ i : Fin N, ‖(z i).re‖ ^ 2 ≤ (1 / (4 * (N : ℝ))) ^ 2 := fun i => by
      rw [Real.norm_eq_abs]
      have hle : |(z i).re| ≤ 1 / (4 * (N : ℝ)) := le_trans (Complex.abs_re_le_norm (z i)) (hzi i).le
      exact sq_le_sq' (by linarith [abs_nonneg (z i).re]) hle
    calc ∑ i : Fin N, ‖xr i‖ ^ 2 ≤ ∑ _i : Fin N, (1 / (4 * (N : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun i _ => heach i
      _ = (N : ℝ) * (1 / (4 * (N : ℝ))) ^ 2 := by simp [nsmul_eq_mul]
      _ = (1 / 16 : ℝ) / (N : ℝ) := by field_simp; ring
      _ ≤ (1 / 16 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos
          (by exact_mod_cast hN)
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num
  have hxr_le : ‖xr‖ ≤ 1 / 4 := by
    exact (abs_le_of_sq_le_sq' hxr_norm (by norm_num)).2
  have hsub_ge : (3 / 4 : ℝ) ≤ ‖xr - ω‖ := by
    have hω1 : ‖ω‖ = 1 := by simpa using hω
    have htri : ‖ω‖ ≤ ‖xr‖ + ‖xr - ω‖ := by simpa [norm_sub_rev] using norm_le_insert' ω xr
    linarith
  have hre_sum : ∑ i : Fin N, ((z i).re - ω i) ^ 2 = ‖xr - ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => by simp [xr, Real.norm_eq_abs, sq_abs]
  have him_sum : ∑ i : Fin N, (z i).im ^ 2 ≤ 1 / 16 := by
    calc ∑ i : Fin N, (z i).im ^ 2 ≤ ∑ _i : Fin N, (1 / (4 * (N : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hle : |(z i).im| ≤ 1 / (4 * (N : ℝ)) := le_trans (Complex.abs_im_le_norm (z i)) (hzi i).le
            rw [← sq_abs ((z i).im)]; exact sq_le_sq' (by linarith [abs_nonneg (z i).im]) hle
      _ = (1 / 16 : ℝ) / (N : ℝ) := by simp [nsmul_eq_mul]; field_simp; ring
      _ ≤ (1 / 16 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos
          (by exact_mod_cast hN)
      _ = 1 / 16 := by norm_num
  have hexpand : (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2).re =
      (∑ i : Fin N, ((z i).re - ω i) ^ 2) - ∑ i : Fin N, (z i).im ^ 2 := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have hsq9 : (9 / 16 : ℝ) ≤ ‖xr - ω‖ ^ 2 := by nlinarith
  rw [hexpand, hre_sum]
  linarith

/-- Every global harmonic function on `Euc N` (`N ≥ 2`) admits at every center `x₀` a local
holomorphic extension `U` on `ball (0 : Fin N → ℂ) (1 / (4 * N))` taking real values equal to
`u (x₀ + toLp x)` for real `x`. -/
theorem harmonic_holo_ext {N : ℕ} (hN : 2 ≤ N) {u : Euc N → ℝ}
    (hu : ∀ y, InnerProductSpace.HarmonicAt u y) (x₀ : Euc N) :
    let r : ℝ := 1 / (4 * (N : ℝ))
    ∃ U : (Fin N → ℂ) → ℂ,
      DifferentiableOn ℂ U (Metric.ball 0 r) ∧
      (∀ x : Fin N → ℝ, (∀ i, |x i| < r) →
        (U (fun i => (x i : ℂ))).im = 0 ∧
        (U (fun i => (x i : ℂ))).re = u (x₀ + WithLp.toLp 2 x)) := by
  have hN1 : 1 ≤ N := by omega
  set r : ℝ := 1 / (4 * (N : ℝ))
  have hrpos : 0 < r := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    positivity
  set σ := sphereProb N
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu y).1.continuousAt
  let φ : Euc N → ℂ := fun ω => (u (x₀ + ω) : ℂ)
  have hφ_cont : Continuous φ := Complex.continuous_ofReal.comp
    (hu_cont.comp (continuous_const.add continuous_id))
  obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : Euc N) 1).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  let U : (Fin N → ℂ) → ℂ := fun z => ∫ ω, complexPoissonK N z ω * φ ω ∂σ
  have hK_has : ∀ {z : Fin N → ℂ}, z ∈ Metric.ball (0 : Fin N → ℂ) r →
      ∀ {ω : Euc N}, ω ∈ Metric.sphere (0 : Euc N) 1 →
      let q := ∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2
      let p : ℂ := -(N : ℂ) / 2
      let L1 : (Fin N → ℂ) →L[ℂ] ℂ :=
        -(∑ i : Fin N, (2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i)
      let L2 : (Fin N → ℂ) →L[ℂ] ℂ :=
        ∑ i : Fin N, (2 * (z i - (ω i : ℂ))) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i
      HasFDerivAt (fun w => complexPoissonK N w ω)
        ((q ^ p) • L1 + ((1 - ∑ i : Fin N, z i ^ 2) * (p * q ^ (p - 1))) • L2) z := by
    intro z hz ω hω q p L1 L2
    have hq_slit : q ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num)
        (sum_sub_sq_re_gt hN1 hz hω)))
    have hf1 : HasFDerivAt (fun w : Fin N → ℂ => 1 - ∑ i : Fin N, w i ^ 2) L1 z := by
      have hs : HasFDerivAt (fun w : Fin N → ℂ => ∑ i : Fin N, w i ^ 2)
          (∑ i : Fin N, (2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) z := by
        have hterm : ∀ i : Fin N, HasFDerivAt (fun w : Fin N → ℂ => w i ^ 2)
            ((2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) z := fun i => by
          let pri := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i
          have hpr : HasFDerivAt (fun w : Fin N → ℂ => w i) pri z := pri.hasFDerivAt
          have hm : HasFDerivAt (fun w : Fin N → ℂ => w i * w i) ((2 * z i) • pri) z := by
            have heq : z i • pri + z i • pri = (2 * z i) • pri := by
              ext v
              change z i * v i + z i * v i = 2 * z i * v i
              ring
            exact heq ▸ hpr.mul hpr
          exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => sq (w i))
        have h0 := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N))) (fun i _ => hterm i)
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)
      have h0s := (hasFDerivAt_const (1 : ℂ) z).sub hs
      have hL1eq : (0 : (Fin N → ℂ) →L[ℂ] ℂ) -
          (∑ i : Fin N, (2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) =
          L1 := zero_sub _
      exact hL1eq ▸ h0s
    have hfq : HasFDerivAt (fun w : Fin N → ℂ => ∑ i : Fin N, (w i - (ω i : ℂ)) ^ 2) L2 z := by
      have hterm : ∀ i : Fin N, HasFDerivAt (fun w : Fin N → ℂ => (w i - (ω i : ℂ)) ^ 2)
          ((2 * (z i - (ω i : ℂ))) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i)
          z := fun i => by
        let pri := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i
        have hsub : HasFDerivAt (fun w : Fin N → ℂ => w i - (ω i : ℂ)) (pri - 0) z :=
          pri.hasFDerivAt.sub (hasFDerivAt_const (ω i : ℂ) z)
        have hm : HasFDerivAt (fun w : Fin N → ℂ => (w i - (ω i : ℂ)) * (w i - (ω i : ℂ)))
            ((2 * (z i - (ω i : ℂ))) • pri) z := by
          have heq : (z i - (ω i : ℂ)) • (pri - 0) + (z i - (ω i : ℂ)) • (pri - 0) =
              (2 * (z i - (ω i : ℂ))) • pri := by
            ext v
            change (z i - (ω i : ℂ)) * (v i - 0) + (z i - (ω i : ℂ)) * (v i - 0) =
              2 * (z i - (ω i : ℂ)) * v i
            ring
          exact heq ▸ hsub.mul hsub
        exact hm.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => sq (w i - (ω i : ℂ)))
      have h0 := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N))) (fun i _ => hterm i)
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)
    have hcp : HasDerivAt (fun ζ : ℂ => ζ ^ p) (p * q ^ (p - 1)) q :=
      ((hasDerivAt_id' q).cpow_const (c := p) hq_slit).congr_deriv (by ring)
    have hf2 : HasFDerivAt (fun w : Fin N → ℂ =>
        (∑ i : Fin N, (w i - (ω i : ℂ)) ^ 2) ^ p) ((p * q ^ (p - 1)) • L2) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun ζ : ℂ => ζ ^ p) z hcp hfq
    have hmul : HasFDerivAt (fun w : Fin N → ℂ =>
        (1 - ∑ i : Fin N, w i ^ 2) * (∑ i : Fin N, (w i - (ω i : ℂ)) ^ 2) ^ p)
        ((1 - ∑ i : Fin N, z i ^ 2) • ((p * q ^ (p - 1)) • L2) + (q ^ p) • L1) z :=
      hf1.mul hf2
    have hmeq : (1 - ∑ i : Fin N, z i ^ 2) • ((p * q ^ (p - 1)) • L2) + (q ^ p) • L1 =
        (q ^ p) • L1 + ((1 - ∑ i : Fin N, z i ^ 2) * (p * q ^ (p - 1))) • L2 := by
      rw [smul_smul, add_comm]
    exact hmeq ▸ hmul
  refine ⟨U, ?_, ?_⟩
  · intro z₀ hz₀
    have hz₀_lt : ‖z₀‖ < r := by simpa using hz₀
    set r0 := (r - ‖z₀‖) / 2
    have hr0 : 0 < r0 := by dsimp only [r0]; linarith
    have hcb_sub : Metric.closedBall z₀ r0 ⊆ Metric.ball 0 r := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z - z₀‖ ≤ r0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
      dsimp only [r0] at *; linarith
    set p : ℂ := -(N : ℂ) / 2
    let F' : (Fin N → ℂ) → Euc N → ((Fin N → ℂ) →L[ℂ] ℂ) := fun z ω =>
      let q := ∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2
      let L1 : (Fin N → ℂ) →L[ℂ] ℂ :=
        -(∑ i : Fin N, (2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i)
      let L2 : (Fin N → ℂ) →L[ℂ] ℂ :=
        ∑ i : Fin N, (2 * (z i - (ω i : ℂ))) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i
      φ ω • ((q ^ p) • L1 + ((1 - ∑ i : Fin N, z i ^ 2) * (p * q ^ (p - 1))) • L2)
    have hK_cont : ∀ z ∈ Metric.ball (0 : Fin N → ℂ) r,
        ContinuousOn (fun ω => complexPoissonK N z ω) (Metric.sphere 0 1) := by
      intro z hz ω hω
      have hqc : Continuous (fun w : Euc N => ∑ i : Fin N, (z i - (w i : ℂ)) ^ 2) :=
        continuous_finsetSum _ fun i _ =>
          (continuous_const.sub (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj i).continuous)).pow 2
      have hqs : (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num)
          (sum_sub_sq_re_gt hN1 hz hω)))
      have hcp_ca : ContinuousAt (fun ζ : ℂ => ζ ^ p) (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2) :=
        ((hasDerivAt_id' _).cpow_const (c := p) hqs).continuousAt
      exact (continuousAt_const.mul
        (ContinuousAt.comp (g := fun ζ : ℂ => ζ ^ p) (x := ω) hcp_ca hqc.continuousAt)).continuousWithinAt
    have hF'_cont : ContinuousOn (fun q : (Fin N → ℂ) × Euc N => F' q.1 q.2)
        (Metric.closedBall z₀ r0 ×ˢ Metric.sphere 0 1) := by
      have hqc : Continuous (fun q : (Fin N → ℂ) × Euc N =>
          ∑ i : Fin N, (q.1 i - (q.2 i : ℂ)) ^ 2) :=
        continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_fst).sub
            (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj i).continuous.comp continuous_snd))).pow 2
      have hq_cpow : ∀ e : ℂ, ContinuousOn (fun q : (Fin N → ℂ) × Euc N =>
          (∑ i : Fin N, (q.1 i - (q.2 i : ℂ)) ^ 2) ^ e)
          (Metric.closedBall z₀ r0 ×ˢ Metric.sphere 0 1) := fun e ⟨z, ω⟩ ⟨hz, hω⟩ => by
        have hqs : (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num)
            (sum_sub_sq_re_gt hN1 (hcb_sub hz) hω)))
        have hcp_ca : ContinuousAt (fun ζ : ℂ => ζ ^ e) (∑ i : Fin N, (z i - (ω i : ℂ)) ^ 2) :=
          ((hasDerivAt_id' _).cpow_const (c := e) hqs).continuousAt
        exact (ContinuousAt.comp (g := fun ζ : ℂ => ζ ^ e) (x := (z, ω))
          hcp_ca hqc.continuousAt).continuousWithinAt
      have hL1c : Continuous (fun q : (Fin N → ℂ) × Euc N =>
          -(∑ i : Fin N, (2 * q.1 i) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i)) :=
        (continuous_finsetSum _ fun i _ =>
          (continuous_const.mul ((continuous_apply i).comp continuous_fst)).smul
            continuous_const).neg
      have hL2c : Continuous (fun q : (Fin N → ℂ) × Euc N =>
          ∑ i : Fin N, (2 * (q.1 i - (q.2 i : ℂ))) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) :=
        continuous_finsetSum _ fun i _ =>
          (continuous_const.mul (((continuous_apply i).comp continuous_fst).sub
            (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj i).continuous.comp continuous_snd)))).smul continuous_const
      have h1c : Continuous (fun q : (Fin N → ℂ) × Euc N => (1 : ℂ) - ∑ i : Fin N, q.1 i ^ 2) :=
        continuous_const.sub (continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_fst).pow 2))
      intro q hq
      exact ContinuousWithinAt.smul (hφ_cont.comp continuous_snd).continuousWithinAt
        (((hq_cpow p q hq).smul hL1c.continuousWithinAt).add
          ((h1c.continuousWithinAt.mul (continuousWithinAt_const.mul (hq_cpow (p - 1) q hq))).smul
            hL2c.continuousWithinAt))
    obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ r0).prod
      (isCompact_sphere (0 : Euc N) 1)).exists_bound_of_continuousOn hF'_cont
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := σ) (F := fun z ω => complexPoissonK N z ω * φ ω) (F' := F')
      (x₀ := z₀) (s := Metric.closedBall z₀ r0) (bound := fun _ => B)
      (Metric.closedBall_mem_nhds z₀ hr0)
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr0) fun z hz =>
        (sphereProb_integrable_of_continuousOn hN1
          ((hK_cont z (hcb_sub (Metric.ball_subset_closedBall hz))).mul
            hφ_cont.continuousOn)).aestronglyMeasurable)
      (sphereProb_integrable_of_continuousOn hN1 ((hK_cont z₀ hz₀).mul hφ_cont.continuousOn))
      ((sphereProb_integrable_of_continuousOn hN1
        (hF'_cont.comp (Continuous.prodMk_right z₀).continuousOn
          fun ω hω => ⟨Metric.mem_closedBall_self hr0.le, hω⟩)).aestronglyMeasurable)
      (sphereProb_ae_sphere.mono fun ω hω z hz => hB (z, ω) ⟨hz, hω⟩)
      (by have : IsFiniteMeasure (sphereProb N) := ⟨by rw [sphereProb_univ hN1]; exact ENNReal.one_lt_top⟩; exact integrable_const _)
      (sphereProb_ae_sphere.mono fun ω hω z hz => by
        have hk := hK_has (hcb_sub hz) hω
        simpa only [F', mul_comm _ (φ ω)] using hk.const_mul (φ ω))
    exact hres.differentiableAt.differentiableWithinAt
  · intro x hx
    set xe : Euc N := WithLp.toLp 2 x
    have hxe_lt : ‖xe‖ < 1 := by
      have hsq : ‖xe‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        calc ∑ i : Fin N, ‖xe i‖ ^ 2 ≤ ∑ _i : Fin N, r ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                rw [Real.norm_eq_abs]
                have hle : |x i| ≤ r := (hx i).le; exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hle
          _ = (1 / 16 : ℝ) / (N : ℝ) := by
              dsimp only [r]; simp [nsmul_eq_mul]; field_simp; ring
          _ ≤ (1 / 16 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos
              (by exact_mod_cast hN1)
          _ = (1 / 4 : ℝ) ^ 2 := by norm_num
      have := (abs_le_of_sq_le_sq' hsq (by norm_num)).2
      linarith
    have hK_eq : ∀ ω ∈ Metric.sphere (0 : Euc N) 1,
        complexPoissonK N (fun i => (x i : ℂ)) ω * φ ω =
          ((poissonK N xe ω * u (x₀ + ω) : ℝ) : ℂ) := by
      intro ω hω
      have hspos : 0 < ‖xe - ω‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_of_ball_sphere hxe_lt hω).2
      have h1 : (1 : ℂ) - ∑ i : Fin N, (x i : ℂ) ^ 2 = ((1 - ‖xe‖ ^ 2 : ℝ) : ℂ) := by
        have : ‖xe‖ ^ 2 = ∑ i : Fin N, x i ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          simp [xe, Real.norm_eq_abs, sq_abs]
        rw [this]; push_cast; rfl
      have h2 : (∑ i : Fin N, ((x i : ℂ) - (ω i : ℂ)) ^ 2) = ((‖xe - ω‖ ^ 2 : ℝ) : ℂ) := by
        have : ‖xe - ω‖ ^ 2 = ∑ i : Fin N, (x i - ω i) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ => by simp [xe, Real.norm_eq_abs, sq_abs]
        rw [this]; push_cast; rfl
      have h3 : (((‖xe - ω‖ ^ 2 : ℝ) : ℂ) ^ (-(N : ℂ) / 2)) =
          (((‖xe - ω‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := by
        rw [show (-(N : ℂ) / 2) = ((-(N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hspos.le]
      simp only [complexPoissonK, poissonK, φ, h1, h2, h3]
      push_cast; rfl
    have hU_eq : U (fun i => (x i : ℂ)) = ((u (x₀ + xe) : ℝ) : ℂ) := by
      dsimp only [U]
      rw [integral_congr_ae (sphereProb_ae_sphere.mono fun ω hω => hK_eq ω hω)]
      have hof : (∫ ω, ((poissonK N xe ω * u (x₀ + ω) : ℝ) : ℂ) ∂σ) = ((∫ ω, poissonK N xe ω * u (x₀ + ω) ∂σ : ℝ) : ℂ) := integral_ofReal
      rw [hof, ← harmonic_eq_poissonInt hN hu x₀ (by simpa using hxe_lt)]
    rw [hU_eq]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩

/- ### 4. Finitely many connected pieces cover `{x ∈ sphere 0 R | M < |u x|}` -/

/-- Type of the local semi-analytic sign-partition theorem (proved in `m3_semianalytic`). -/
def SemiAnalyticProp : Prop :=
  ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ (m : ℕ) (f : Fin m → (Fin d → ℂ) → ℂ),
    (∀ j, DifferentiableOn ℂ (f j) (Metric.ball 0 R) ∧
      ∀ x : Fin d → ℝ, (∀ i, |x i| < R) → (f j (fun i => (x i : ℂ))).im = 0) →
    ∃ (W : Set (Fin d → ℝ)) (pieces : List (Set (Fin d → ℝ))),
      IsOpen W ∧ (0 : Fin d → ℝ) ∈ W ∧ (∀ x ∈ W, ∀ i, |x i| < R) ∧
      (∀ A ∈ pieces, IsConnected A ∧ A ⊆ W ∧
        ∀ j, ∃ s : ℤ, ∀ x ∈ A,
          (if 0 < (f j (fun i => (x i : ℂ))).re then (1 : ℤ)
           else if (f j (fun i => (x i : ℂ))).re < 0 then -1 else 0) = s) ∧
      W = ⋃ A ∈ pieces, A

/-- Using hemisphere charts and `harmonic_holo_ext`, for every `N ≥ 1`, global harmonic `u`,
`M : ℝ`, and `R > 0`, `{x ∈ sphere 0 R | M < |u x|}` is a finite union of connected sets. -/
theorem sphere_superlevel_finite_conn (hSA : SemiAnalyticProp) {N : ℕ} (hN : 1 ≤ N)
    {u : Euc N → ℝ} (hu : ∀ x, InnerProductSpace.HarmonicAt u x) (M : ℝ)
    {R : ℝ} (hR : 0 < R) :
    ∃ Es : List (Set (Euc N)),
      (∀ E ∈ Es, IsConnected E) ∧
      {x : Euc N | x ∈ Metric.sphere 0 R ∧ M < |u x|} = ⋃ E ∈ Es, E := by
  by_cases hN1 : N = 1
  · -- For N = 1, sphere 0 R consists of the two points ±R • stdBasis N 0.
    let e0 : Euc N := stdBasis N ⟨0, by omega⟩
    let cands : List (Euc N) := [R • e0, (-R) • e0]
    let Es : List (Set (Euc N)) :=
      cands.filterMap fun p => if M < |u p| then some {p} else none
    refine ⟨Es, fun E hE => ?_, ?_⟩
    · rcases List.mem_filterMap.mp hE with ⟨p, _, hif⟩
      split_ifs at hif; cases hif; exact isConnected_singleton
    · ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxS, hux⟩
        have hsq : (x ⟨0, by omega⟩) ^ 2 = R ^ 2 := by
          have hxn : ‖x‖ = R := by simpa using hxS
          rw [← hxn, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          have huniv : (Finset.univ : Finset (Fin N)) = {⟨0, by omega⟩} := by
            ext i; simp; exact Fin.ext (by omega)
          rw [huniv, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · have hxe : x = R • e0 := by
            ext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            subst hi; simp [e0, stdBasis, hpos]
          subst hxe
          exact ⟨{R • e0}, List.mem_filterMap.mpr ⟨R • e0, by simp [cands], if_pos hux⟩, rfl⟩
        · have hxe : x = (-R) • e0 := by
            ext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            subst hi; simp [e0, stdBasis, hneg]
          subst hxe
          exact ⟨{(-R) • e0}, List.mem_filterMap.mpr ⟨(-R) • e0, by simp [cands], if_pos hux⟩,
            rfl⟩
      · rintro ⟨E, hE, hxE⟩
        rcases List.mem_filterMap.mp hE with ⟨p, hp, hif⟩
        split_ifs at hif with hup
        cases hif
        rw [Set.mem_singleton_iff.mp hxE]
        refine ⟨?_, hup⟩
        have he0 : ‖e0‖ = 1 := (stdBasis N).norm_eq_one _
        simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          simp [norm_smul, he0, abs_of_pos hR]
  · -- N ≥ 2: write N = d + 1 with d ≥ 1 and cover compact sphere 0 R by hemisphere charts.
    have hN2 : 2 ≤ N := by omega
    set d : ℕ := N - 1
    have hdN : d + 1 = N := by omega
    have hlocal : ∀ p ∈ Metric.sphere (0 : Euc N) R,
        ∃ (O : Set (Euc N)) (Ps : List (Set (Euc N))),
          IsOpen O ∧ p ∈ O ∧ (∀ E ∈ Ps, IsConnected E) ∧
          {x : Euc N | x ∈ O ∩ Metric.sphere 0 R ∧ M < |u x|} = ⋃ E ∈ Ps, E := by
      intro p hp
      have hpR : ‖p‖ = R := by simpa using hp
      have hp_sum : ∑ i : Fin N, (p i) ^ 2 = R ^ 2 := by
        rw [← hpR, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      -- Choose coordinate k : Fin N with p k ≠ 0
      have hex_k : ∃ k : Fin N, p k ≠ 0 := by
        by_contra hall
        have h0 : ∀ i : Fin N, p i = 0 := fun i => not_not.mp fun h => hall ⟨i, h⟩
        simp [h0] at hp_sum
        linarith [sq_pos_of_pos hR]
      obtain ⟨k, hpk_ne⟩ := hex_k
      let k' : Fin (d + 1) := k.cast hdN.symm
      let idx : Fin d → Fin N := fun j => (k'.succAbove j).cast hdN
      have hidx_ne : ∀ j : Fin d, idx j ≠ k := fun j e =>
        Fin.succAbove_ne k' j (Fin.ext (by simpa [idx, k'] using congrArg Fin.val e))
      have hidx_inj : Function.Injective idx := fun j1 j2 e =>
        Fin.succAbove_right_injective (Fin.ext (by simpa [idx] using congrArg Fin.val e))
      have hother_sum : ∑ j : Fin d, (p (idx j)) ^ 2 = R ^ 2 - (p k) ^ 2 := by
        have huniv : (Finset.univ.erase k : Finset (Fin N)) = Finset.univ.image idx := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          constructor
          · intro hik
            let i' : Fin (d + 1) := i.cast hdN.symm
            have hi' : i' ≠ k' := fun e => hik (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
            exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩
          · rintro ⟨j, rfl⟩; exact hidx_ne j
        have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin N => (p i) ^ 2) (Finset.mem_univ k)
        rw [hp_sum, huniv, Finset.sum_image (fun a _ b _ h => hidx_inj h)] at hadd
        linarith
      set a : ℝ := |p k|
      have ha_pos : 0 < a := abs_pos.mpr hpk_ne
      set sgn : ℝ := if 0 < p k then 1 else -1
      have hsgn_mul : sgn * a = p k := by
        by_cases h : 0 < p k
        · simp [sgn, a, h, abs_of_pos h]
        · have hlt : p k < 0 := lt_of_le_of_ne (not_lt.mp h) hpk_ne
          simp [sgn, a, h, abs_of_neg hlt]
      have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 < p k <;> simp [sgn, h]
      -- Holomorphic extension of u around p on ball 0 r_u
      set r_u : ℝ := 1 / (4 * (N : ℝ))
      have hr_u_pos : 0 < r_u := by
        have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        positivity
      obtain ⟨U, hU_diff, hU_real⟩ := harmonic_holo_ext hN2 hu p
      -- Complex hemisphere displacement ΔC : (Fin d → ℂ) → (Fin N → ℂ)
      let QC : (Fin d → ℂ) → ℂ := fun w =>
        (a ^ 2 : ℂ) - ∑ j : Fin d, (2 * (p (idx j) : ℂ) * w j + w j ^ 2)
      let ΔC : (Fin d → ℂ) → (Fin N → ℂ) := fun w i =>
        if hi : i = k then
          (sgn : ℂ) * ((QC w) ^ ((1 / 2 : ℂ)) - (a : ℂ))
        else
          w (Classical.choose (show ∃ j : Fin d, idx j = i by
            let i' : Fin (d + 1) := i.cast hdN.symm
            have hi' : i' ≠ k' := fun e => hi (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
            exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩))
      -- Real hemisphere chart φR : (Fin d → ℝ) → Euc N
      let QR : (Fin d → ℝ) → ℝ := fun y =>
        R ^ 2 - ∑ j : Fin d, (p (idx j) + y j) ^ 2
      let φR : (Fin d → ℝ) → Euc N := fun y =>
        WithLp.toLp 2 fun i : Fin N =>
          if hi : i = k then sgn * Real.sqrt (QR y)
          else p i + y (Classical.choose (show ∃ j : Fin d, idx j = i by
            let i' : Fin (d + 1) := i.cast hdN.symm
            have hi' : i' ≠ k' := fun e => hi (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
            exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩))
      -- Choose small η > 0 so for ‖w‖ < η: Re(QC w) > a^2 / 2 and ‖ΔC w‖ < r_u.
      have hQC_cont : Continuous QC :=
        continuous_const.sub (continuous_finsetSum _ fun j _ =>
          (continuous_const.mul (continuous_apply j)).add ((continuous_apply j).pow 2))
      have hQC0 : QC 0 = (a ^ 2 : ℂ) := by simp [QC]
      have hQC_ev : ∀ᶠ w : Fin d → ℂ in nhds 0, a ^ 2 / 2 < (QC w).re := by
        have hc : Continuous (fun w => (QC w).re) := Complex.continuous_re.comp hQC_cont
        refine hc.continuousAt.eventually (lt_mem_nhds ?_)
        change a ^ 2 / 2 < (QC 0).re
        rw [hQC0, show ((a : ℂ) ^ 2).re = a ^ 2 by norm_cast]; exact half_lt_self (sq_pos_of_pos ha_pos)
      have hΔC0 : ΔC 0 = 0 := by
        ext i; dsimp only [ΔC]
        split_ifs with hi
        · rw [hQC0]
          have hcp : ((a : ℂ) ^ 2) ^ ((1 / 2 : ℂ)) = (a : ℂ) := by
            have h1 : ((a ^ 2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) = (((a ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
              (Complex.ofReal_cpow (sq_nonneg a) (1 / 2 : ℝ)).symm
            have h2 : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha_pos.le]
            have ha2 : ((a : ℂ) ^ 2) = ((a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            have hh2 : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
            rw [ha2, hh2, h1, h2]
          rw [hcp, sub_self, mul_zero]; rfl
        · simp
      have hΔC_ca : ContinuousAt ΔC 0 := by
        rw [continuousAt_pi]
        intro i; dsimp only [ΔC]
        split_ifs with hi
        · have hqs : QC 0 ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hQC0]; norm_cast; exact sq_pos_of_pos ha_pos))
          exact continuousAt_const.mul
            ((((hasDerivAt_id _ |>.cpow_const hqs).continuousAt.comp (x := 0) hQC_cont.continuousAt)).sub
              continuousAt_const)
        · exact (continuous_apply _).continuousAt
      have hΔC_ev : ∀ᶠ w : Fin d → ℂ in nhds 0, ΔC w ∈ Metric.ball (0 : Fin N → ℂ) r_u :=
        hΔC_ca.eventually (by rw [hΔC0]; exact Metric.ball_mem_nhds 0 hr_u_pos)
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp
        (Filter.eventually_and.mpr ⟨hQC_ev, hΔC_ev⟩)
      have hΔC_diff : DifferentiableOn ℂ ΔC (Metric.ball 0 η) := by
        intro w hw
        have hw' : dist w 0 < η := Metric.mem_ball.mp hw
        have hre : a ^ 2 / 2 < (QC w).re := (hη_ball hw').1
        have hqs : QC w ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans (half_pos (sq_pos_of_pos ha_pos)) hre))
        have hQC_da : DifferentiableAt ℂ QC w :=
          (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun j _ =>
            ((differentiableAt_const _).mul (differentiableAt_apply j w)).add
              ((differentiableAt_apply j w).pow 2))
        refine (differentiableAt_pi.mpr fun i => ?_).differentiableWithinAt
        dsimp only [ΔC]
        split_ifs with hi
        · exact (differentiableAt_const _).mul
            ((hQC_da.cpow_const hqs).sub (differentiableAt_const _))
        · exact differentiableAt_apply _ w
      have hQR_eq : ∀ y : Fin d → ℝ, (QC (fun j => (y j : ℂ))) = ((QR y : ℝ) : ℂ) := fun y => by
        have hr : a ^ 2 - ∑ j : Fin d, (2 * p (idx j) * y j + y j ^ 2) = QR y := by
          have ha2 : a ^ 2 = (p k) ^ 2 := sq_abs (p k)
          have hexp : ∑ j : Fin d, (p (idx j) + y j) ^ 2 =
              (∑ j : Fin d, (p (idx j)) ^ 2) + ∑ j : Fin d, (2 * p (idx j) * y j + y j ^ 2) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          dsimp only [QR]; rw [hexp, hother_sum, ha2]; ring
        dsimp only [QC]; rw [← hr]; push_cast; rfl
      have hΔC_real : ∀ y : Fin d → ℝ, (∀ j, |y j| < η) →
          ∃ Δy : Fin N → ℝ, (∀ i, |Δy i| < r_u) ∧
            ΔC (fun j => (y j : ℂ)) = (fun i => (Δy i : ℂ)) ∧
            p + WithLp.toLp 2 Δy = φR y ∧
            0 < QR y := by
        intro y hy
        have hyB : dist (fun j : Fin d => (y j : ℂ)) 0 < η := by
          rw [dist_zero_right, pi_norm_lt_iff hη_pos]
          intro j; simpa [Complex.norm_real] using hy j
        have ⟨hre, hΔin⟩ := hη_ball hyB
        rw [hQR_eq, Complex.ofReal_re] at hre
        have hQR_pos : 0 < QR y := lt_trans (half_pos (sq_pos_of_pos ha_pos)) hre
        let Δy : Fin N → ℝ := fun i => (φR y) i - p i
        have hΔeq : ΔC (fun j => (y j : ℂ)) = fun i => (Δy i : ℂ) := by
          ext i; dsimp only [ΔC, Δy, φR]
          split_ifs with hi
          · subst hi
            rw [hQR_eq]
            have hcp : ((QR y : ℂ) ^ ((1 / 2 : ℂ))) = ((Real.sqrt (QR y) : ℝ) : ℂ) := by
              rw [Real.sqrt_eq_rpow,
                show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
                Complex.ofReal_cpow hQR_pos.le]
            rw [hcp, ← hsgn_mul]; push_cast; ring
          · push_cast; ring
        have hΔbound : ∀ i : Fin N, |Δy i| < r_u := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_u_pos, hΔeq] at hΔin
          intro i; simpa [Complex.norm_real] using hΔin i
        have hpsum : p + WithLp.toLp 2 Δy = φR y := by
          ext i; simp [Δy]
        exact ⟨Δy, hΔbound, hΔeq, hpsum, hQR_pos⟩
      -- Apply SemiAnalyticProp to f 0 = (U ∘ ΔC) - M and f 1 = -(U ∘ ΔC) - M on ball 0 η.
      let f : Fin 2 → (Fin d → ℂ) → ℂ := fun l w =>
        if l.1 = 0 then U (ΔC w) - (M : ℂ) else -U (ΔC w) - (M : ℂ)
      have hf_hr : ∀ l : Fin 2, DifferentiableOn ℂ (f l) (Metric.ball 0 η) ∧
          ∀ y : Fin d → ℝ, (∀ j, |y j| < η) → (f l (fun j => (y j : ℂ))).im = 0 := by
        intro l
        have hcomp : DifferentiableOn ℂ (fun w => U (ΔC w)) (Metric.ball 0 η) :=
          hU_diff.comp hΔC_diff fun w hw => (hη_ball (by simpa using hw)).2
        refine ⟨?_, fun y hy => ?_⟩
        · by_cases hl : l.1 = 0
          · simp only [f, hl, ↓reduceIte]; exact hcomp.sub (differentiableOn_const _)
          · simp only [f, hl, ↓reduceIte]; exact hcomp.neg.sub (differentiableOn_const _)
        · obtain ⟨Δy, hΔb, hΔeq, _, _⟩ := hΔC_real y hy
          have him := (hU_real Δy hΔb).1
          by_cases hl : l.1 = 0 <;> simp only [f, hl, ↓reduceIte, hΔeq, Complex.sub_im, Complex.neg_im, him, Complex.ofReal_im, neg_zero, sub_self]
      obtain ⟨W, pieces, hW_open, h0W, hW_sub, hpieces, hW_eq⟩ := hSA d hη_pos 2 f hf_hr
      -- Define ambient open set O ⊂ Euc N whose intersection with sphere 0 R is exactly φR '' W.
      let πR : Euc N → (Fin d → ℝ) := fun x j => x (idx j) - p (idx j)
      have hπR_cont : Continuous πR :=
        continuous_pi fun j => ((EuclideanSpace.proj (idx j)).continuous).sub continuous_const
      let O : Set (Euc N) := {x : Euc N | πR x ∈ W ∧ 0 < sgn * x k}
      have hO_open : IsOpen O :=
        (hW_open.preimage hπR_cont).inter
          (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj k).continuous))
      have hpO : p ∈ O := by
        refine ⟨?_, ?_⟩
        · have : πR p = 0 := by ext j; simp [πR]
          rw [this]; exact h0W
        · rw [← hsgn_mul, ← mul_assoc, ← sq, hsgn_sq, one_mul]; exact ha_pos
      have hφR_cont : ContinuousOn φR W := by
        have hQR_c : Continuous QR :=
          continuous_const.sub (continuous_finsetSum _ fun j _ =>
            (continuous_const.add (continuous_apply j)).pow 2)
        refine (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn ?_
        rw [continuousOn_pi]
        intro i; dsimp only [φR]
        split_ifs with hi
        · exact continuousOn_const.mul (Real.continuous_sqrt.comp hQR_c).continuousOn
        · exact continuousOn_const.add (continuous_apply _).continuousOn
      have hφR_mem : ∀ y ∈ W, φR y ∈ O ∩ Metric.sphere 0 R := by
        intro y hy
        obtain ⟨_, _, _, _, hQR_pos⟩ := hΔC_real y (hW_sub y hy)
        have hπφ : πR (φR y) = y := by
          ext j; dsimp only [πR, φR]
          rw [dif_neg (hidx_ne j)]
          have hch := Classical.choose_spec (⟨j, rfl⟩ : ∃ j', idx j' = idx j)
          rw [hidx_inj hch]; ring
        have hpos_k : 0 < sgn * (φR y) k := by
          have hfk : (φR y) k = sgn * Real.sqrt (QR y) := by simp [φR]
          rw [hfk]
          rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
          exact Real.sqrt_pos.mpr hQR_pos
        have hsph : φR y ∈ Metric.sphere 0 R := by
          rw [Metric.mem_sphere, dist_zero_right]
          have hsq : ‖φR y‖ ^ 2 = R ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
            simp_rw [Real.norm_eq_abs, sq_abs]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
            have hk_val : ((φR y) k) ^ 2 = QR y := by
              have hfk : (φR y) k = sgn * Real.sqrt (QR y) := by simp [φR]
              rw [hfk]
              rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hQR_pos.le]
            have huniv : (Finset.univ.erase k : Finset (Fin N)) = Finset.univ.image idx := by
              ext i
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
              refine ⟨fun hik => ?_, fun ⟨j, hj⟩ => hj ▸ hidx_ne j⟩
              let i' : Fin (d + 1) := i.cast hdN.symm
              have hi' : i' ≠ k' := fun e => hik (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
              obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
              exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩
            rw [hk_val, huniv, Finset.sum_image (fun a _ b _ h => hidx_inj h)]
            have hrest : ∀ j : Fin d, ((φR y) (idx j)) ^ 2 = (p (idx j) + y j) ^ 2 := fun j => by
              have : (φR y) (idx j) = p (idx j) + y j := by
                have := congrFun hπφ j; dsimp only [πR] at this; linarith
              rw [this]
            simp_rw [hrest]; dsimp only [QR]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq
        exact ⟨⟨hπφ.symm ▸ hy, hpos_k⟩, hsph⟩
      have hφR_leftinv : ∀ x ∈ O ∩ Metric.sphere 0 R, φR (πR x) = x := by
        rintro x ⟨⟨hxW, hxk_pos⟩, hxS⟩
        have hx_sum : ∑ i : Fin N, (x i) ^ 2 = R ^ 2 := by
          have hxn : ‖x‖ = R := by simpa using hxS
          rw [← hxn, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          simp [Real.norm_eq_abs, sq_abs]
        have hQR_x : QR (πR x) = (x k) ^ 2 := by
          have huniv : (Finset.univ.erase k : Finset (Fin N)) = Finset.univ.image idx := by
            ext i
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
            refine ⟨fun hik => ?_, fun ⟨j, hj⟩ => hj ▸ hidx_ne j⟩
            let i' : Fin (d + 1) := i.cast hdN.symm
            have hi' : i' ≠ k' := fun e => hik (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
            exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩
          have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin N => (x i) ^ 2) (Finset.mem_univ k)
          rw [hx_sum, huniv, Finset.sum_image (fun a _ b _ h => hidx_inj h)] at hadd
          dsimp only [QR, πR]
          simp only [add_sub_cancel]
          linarith
        ext i; dsimp only [φR]
        split_ifs with hi
        · subst hi
          rw [hQR_x]
          have h1 : sgn * Real.sqrt ((x i) ^ 2) = sgn * |x i| := by rw [Real.sqrt_sq_eq_abs]
          rw [h1]
          have : |x i| = sgn * x i := by
            have hsq : (sgn * x i) ^ 2 = (x i) ^ 2 := by rw [mul_pow, hsgn_sq, one_mul]
            rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq hxk_pos.le]
          rw [this, ← mul_assoc, ← sq, hsgn_sq, one_mul]
        · have hexj : ∃ j : Fin d, idx j = i := by
            let i' : Fin (d + 1) := i.cast hdN.symm
            have hi' : i' ≠ k' := fun e => hi (Fin.ext (by simpa [i', k'] using congrArg Fin.val e))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
            exact ⟨j, Fin.ext (by simpa [idx, i'] using congrArg Fin.val hj)⟩
          set j := Classical.choose hexj
          have hj : idx j = i := Classical.choose_spec hexj
          dsimp only [πR]; rw [hj]; ring
      have hf_val : ∀ y ∈ W,
          (f 0 (fun j => (y j : ℂ))).re = u (φR y) - M ∧
          (f 1 (fun j => (y j : ℂ))).re = -u (φR y) - M := by
        intro y hy
        obtain ⟨Δy, hΔb, hΔeq, hpsum, _⟩ := hΔC_real y (hW_sub y hy)
        have hre := (hU_real Δy hΔb).2
        rw [hpsum] at hre
        exact ⟨by simp only [f, Fin.val_zero, ↓reduceIte, hΔeq, Complex.sub_re, hre, Complex.ofReal_re], by simp only [f, Fin.val_one, one_ne_zero, ↓reduceIte, hΔeq, Complex.sub_re, Complex.neg_re, hre, Complex.ofReal_re]⟩
      classical
      let Ps : List (Set (Euc N)) :=
        pieces.filterMap fun A => if ∃ y ∈ A, M < |u (φR y)| then some (φR '' A) else none
      refine ⟨O, Ps, hO_open, hpO, fun E hE => ?_, ?_⟩
      · rcases List.mem_filterMap.mp hE with ⟨A, hA, hif⟩
        split_ifs at hif; cases hif
        have ⟨hAc, hAW, _⟩ := hpieces A hA
        exact hAc.image φR (hφR_cont.mono hAW)
      · ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hxOS, hux⟩
          have hyW : πR x ∈ W := hxOS.1.1
          have hmemU : πR x ∈ ⋃ A ∈ pieces, A := hW_eq ▸ hyW
          rcases Set.mem_iUnion₂.mp hmemU with ⟨A, hA, hyA⟩
          have hxφ : φR (πR x) = x := hφR_leftinv x hxOS
          have hex : ∃ y ∈ A, M < |u (φR y)| := ⟨πR x, hyA, by rwa [hxφ]⟩
          exact ⟨φR '' A, List.mem_filterMap.mpr ⟨A, hA, if_pos hex⟩, πR x, hyA, hxφ⟩
        · rintro ⟨E, hE, hxE⟩
          rcases List.mem_filterMap.mp hE with ⟨A, hA, hif⟩
          split_ifs at hif with hex; cases hif
          rcases hxE with ⟨y, hyA, rfl⟩
          rcases hex with ⟨y0, hy0A, hy0u⟩
          have ⟨_, hAW, hconst⟩ := hpieces A hA
          refine ⟨hφR_mem y (hAW hyA), ?_⟩
          rcases lt_abs.mp hy0u with hpos | hneg
          · rcases hconst 0 with ⟨s, hs⟩
            have hs0 := hs y0 hy0A
            have hsy := hs y hyA
            rw [(hf_val y0 (hAW hy0A)).1, if_pos (by linarith)] at hs0
            rw [(hf_val y (hAW hyA)).1, ← hs0] at hsy
            have : 0 < u (φR y) - M := by
              by_contra hle
              split_ifs at hsy; all_goals omega
            exact lt_abs.mpr (Or.inl (by linarith))
          · rcases hconst 1 with ⟨s, hs⟩
            have hs0 := hs y0 hy0A
            have hsy := hs y hyA
            rw [(hf_val y0 (hAW hy0A)).2, if_pos (by linarith)] at hs0
            rw [(hf_val y (hAW hyA)).2, ← hs0] at hsy
            have : 0 < -u (φR y) - M := by
              by_contra hle
              split_ifs at hsy; all_goals omega
            exact lt_abs.mpr (Or.inr (by linarith))
    -- Compactness of sphere 0 R extracts a finite subcover.
    choose Of Psf hOopen hpOf hPs_conn hPs_eq using hlocal
    obtain ⟨F, hFcov⟩ := (isCompact_sphere (0 : Euc N) R).elim_nhds_subcover'
      (fun p hp => Of p hp) (fun p hp => (hOopen p hp).mem_nhds (hpOf p hp))
    let Es : List (Set (Euc N)) := F.toList.flatMap fun p => Psf p.1 p.2
    refine ⟨Es, fun E hE => ?_, ?_⟩
    · rcases List.mem_flatMap.mp hE with ⟨p, _, hEp⟩
      exact hPs_conn p.1 p.2 E hEp
    · ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxS, hux⟩
        rcases Set.mem_iUnion₂.mp (hFcov hxS) with ⟨p, hpF, hxOp⟩
        have hmem : x ∈ ⋃ E ∈ Psf p.1 p.2, E := by
          rw [← hPs_eq p.1 p.2]; exact ⟨⟨hxOp, hxS⟩, hux⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨E, hEp, hxE⟩
        exact ⟨E, List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr hpF, hEp⟩, hxE⟩
      · rintro ⟨E, hE, hxE⟩
        rcases List.mem_flatMap.mp hE with ⟨p, _, hEp⟩
        have hmem : x ∈ {y : Euc N | y ∈ Of p.1 p.2 ∩ Metric.sphere 0 R ∧ M < |u y|} := by
          rw [hPs_eq p.1 p.2]; exact Set.mem_iUnion₂.mpr ⟨E, hEp, hxE⟩
        exact ⟨hmem.1.2, hmem.2⟩

/- ### 5. Arakelian property of `{x | |u x| ≤ M}` for every global harmonic `u` and `M > 0` -/

lemma neg_harmonicAt {N : ℕ} {u : Euc N → ℝ} {x : Euc N}
    (hu : InnerProductSpace.HarmonicAt u x) :
    InnerProductSpace.HarmonicAt (fun y => -u y) x := by
  rcases hu with ⟨hcd, hlap⟩
  obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hlap)
  refine ⟨hcd.neg, Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun z hz => ?_⟩
  have hcz : ContDiffAt ℝ 2 u z :=
    (hcdU.mono fun w hw => (hsub hw).1).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => -u y) (stdBasis N)]
  have : ∀ i : Fin N, iteratedFDeriv ℝ 2 (fun y => -u y) z ![stdBasis N i, stdBasis N i] =
      -iteratedFDeriv ℝ 2 u z ![stdBasis N i, stdBasis N i] := fun i => by
    change iteratedFDeriv ℝ 2 (-u) z _ = _; rw [iteratedFDeriv_neg]; rfl
  have hlapu : Laplacian.laplacian u z =
      ∑ i : Fin N, iteratedFDeriv ℝ 2 u z ![stdBasis N i, stdBasis N i] :=
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (stdBasis N)) z
  simp_rw [this]; rw [Finset.sum_neg_distrib, ← hlapu, (hsub hz).2]; exact neg_zero

lemma abs_max_principle {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Euc N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : Euc N → ℝ}
    (hu : ∀ x, InnerProductSpace.HarmonicAt u x)
    {M : ℝ} (hfr : ∀ y ∈ frontier Ω, |u y| ≤ M) :
    ∀ x ∈ Ω, |u x| ≤ M := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).1.continuousAt
  intro x hx
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hm := weak_max_principle hN hΩ_open hΩ_bdd (u := fun y => -u y) hu_cont.neg.continuousOn
      (fun y _ => neg_harmonicAt (hu y))
      (fun y hy => show -u y ≤ M by linarith [(abs_le.mp (hfr y hy)).1]) x hx
    linarith
  · exact weak_max_principle hN hΩ_open hΩ_bdd hu_cont.continuousOn
      (fun y _ => hu y) (fun y hy => (abs_le.mp (hfr y hy)).2) x hx

lemma infty_mem_closure_of_unbounded {N : ℕ} {C : Set (Euc N)}
    (hunb : ¬ Bornology.IsBounded C) :
    (OnePoint.infty : OnePoint (Euc N)) ∈ closure (((↑) : Euc N → OnePoint (Euc N)) '' C) := by
  rw [mem_closure_iff]
  intro U hU hinfU
  have hK : IsCompact (((↑) : Euc N → OnePoint (Euc N)) ⁻¹' Uᶜ) :=
    (OnePoint.isOpen_iff_of_mem hinfU).mp hU |>.2
  have hnot_sub : ¬ C ⊆ ((↑) : Euc N → OnePoint (Euc N)) ⁻¹' Uᶜ :=
    fun hsub => hunb (hK.isBounded.subset hsub)
  obtain ⟨x, hxC, hxnot⟩ := Set.not_subset.mp hnot_sub
  exact ⟨(x : OnePoint (Euc N)), not_not.mp hxnot, x, hxC, rfl⟩

lemma isConnected_infty_union_unbounded {N : ℕ} {ι : Sort*} (F : ι → Set (Euc N))
    (hconn : ∀ i, IsConnected (F i)) (hunb : ∀ i, ¬ Bornology.IsBounded (F i)) :
    IsConnected ({(OnePoint.infty : OnePoint (Euc N))} ∪
      ⋃ i, (((↑) : Euc N → OnePoint (Euc N)) '' F i)) := by
  refine ⟨⟨OnePoint.infty, Or.inl rfl⟩, ?_⟩
  have hpiece : ∀ i, IsPreconnected
      ({(OnePoint.infty : OnePoint (Euc N))} ∪ (((↑) : Euc N → OnePoint (Euc N)) '' F i)) := by
    intro i
    have himg : IsPreconnected (((↑) : Euc N → OnePoint (Euc N)) '' F i) :=
      (hconn i).2.image _ OnePoint.continuous_coe.continuousOn
    have hsub : (((↑) : Euc N → OnePoint (Euc N)) '' F i) ⊆
        {(OnePoint.infty : OnePoint (Euc N))} ∪ (((↑) : Euc N → OnePoint (Euc N)) '' F i) :=
      Set.subset_union_right
    have hcl : {(OnePoint.infty : OnePoint (Euc N))} ∪ (((↑) : Euc N → OnePoint (Euc N)) '' F i) ⊆
        closure (((↑) : Euc N → OnePoint (Euc N)) '' F i) := by
      rintro z (rfl | hz)
      · exact infty_mem_closure_of_unbounded (hunb i)
      · exact subset_closure hz
    exact himg.subset_closure hsub hcl
  let 𝓢 : Set (Set (OnePoint (Euc N))) :=
    insert {(OnePoint.infty : OnePoint (Euc N))}
      (Set.range fun i => {OnePoint.infty} ∪ (((↑) : Euc N → OnePoint (Euc N)) '' F i))
  have hpc : IsPreconnected (⋃₀ 𝓢) := isPreconnected_sUnion (OnePoint.infty : OnePoint (Euc N)) 𝓢
    (fun T hT => by
      rcases hT with rfl | ⟨i, ht⟩
      · exact Set.mem_singleton _
      · rw [← ht]; exact Set.mem_union_left _ (Set.mem_singleton _))
    (fun T hT => by
      rcases hT with rfl | ⟨i, ht⟩
      · exact isPreconnected_singleton
      · rw [← ht]; exact hpiece i)
  have heq : ⋃₀ 𝓢 = {(OnePoint.infty : OnePoint (Euc N))} ∪
      ⋃ i, (((↑) : Euc N → OnePoint (Euc N)) '' F i) := by
    ext z; simp only [𝓢, Set.sUnion_insert, Set.sUnion_range, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro (rfl | ⟨i, rfl | hz⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hz⟩
    · rintro (rfl | ⟨i, hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Or.inr hz⟩
  rwa [heq] at hpc

/-- Main theorem of `mo-223506` (given `SemiAnalyticProp`): for every `N ≥ 1`, every global
harmonic function `u : EuclideanSpace ℝ (Fin N) → ℝ`, and every `M > 0`, `{x | |u x| ≤ M}` is an
Arakelian set. -/
theorem harmonic_sublevel_isArakelian (hSA : SemiAnalyticProp)
    (N : ℕ) (hN : 1 ≤ N) (u : Euc N → ℝ)
    (hu : ∀ x, InnerProductSpace.HarmonicAt u x) (M : ℝ) (_hM : 0 < M) :
    let A : Set (Euc N) := {x | |u x| ≤ M}
    let S : Set (OnePoint (Euc N)) := (((↑) : Euc N → OnePoint (Euc N)) '' A)ᶜ
    IsClosed A ∧ IsConnected S ∧
      (∀ U : Set (OnePoint (Euc N)), IsOpen U → OnePoint.infty ∈ U →
        ∃ V : Set (OnePoint (Euc N)), IsOpen V ∧ OnePoint.infty ∈ V ∧ V ⊆ U ∧
          IsConnected (V ∩ S)) := by
  intro A S
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).1.continuousAt
  have hA_closed : IsClosed A := isClosed_le hu_cont.abs continuous_const
  let Ω : Set (Euc N) := {x | M < |u x|}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hu_cont.abs
  have hS_iff : ∀ z : OnePoint (Euc N), z ∈ S ↔ z = OnePoint.infty ∨ ∃ x ∈ Ω, (x : OnePoint (Euc N)) = z := by
    intro z
    induction z using OnePoint.rec with
    | infty => simp [S]
    | coe x =>
      simp only [S, Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
        OnePoint.coe_ne_infty, false_or, A, Ω, Set.mem_ofPred_eq, not_le]
  -- Part 1: IsConnected S — every connected component of Ω is unbounded.
  have hΩ_comp_unb : ∀ x : Ω, ¬ Bornology.IsBounded (connectedComponentIn Ω x.1) := by
    rintro ⟨x, hx⟩ hbdd
    set C := connectedComponentIn Ω x
    have hC_open : IsOpen C := IsOpen.connectedComponentIn hΩ_open
    have hfr_le : ∀ y ∈ frontier C, |u y| ≤ M := by
      intro y ⟨hycl, hynot⟩
      rw [hC_open.interior_eq] at hynot
      by_contra hgt
      have hyΩ : y ∈ Ω := not_le.mp hgt
      have hCy : connectedComponentIn Ω y = C := by
        have hne : (connectedComponentIn Ω y ∩ C).Nonempty := by
          have ho : IsOpen (connectedComponentIn Ω y) := IsOpen.connectedComponentIn hΩ_open
          exact mem_closure_iff.mp hycl _ ho (mem_connectedComponentIn hyΩ)
        rcases hne with ⟨w, hw1, hw2⟩
        exact (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq (show w ∈ connectedComponentIn _ x from hw2)).symm
      exact hynot (hCy ▸ mem_connectedComponentIn hyΩ)
    have hle := abs_max_principle hN hC_open hbdd hu hfr_le x (mem_connectedComponentIn hx)
    have hgt : M < |u x| := hx
    linarith
  have hS_conn : IsConnected S := by
    have hS_eq : S = {(OnePoint.infty : OnePoint (Euc N))} ∪
        ⋃ x : Ω, (((↑) : Euc N → OnePoint (Euc N)) '' connectedComponentIn Ω x.1) := by
      ext z
      rw [hS_iff]
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, hx⟩, x, mem_connectedComponentIn hx, rfl⟩
      · rintro (rfl | ⟨⟨w, _⟩, x, hxC, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨x, connectedComponentIn_subset Ω w hxC, rfl⟩
    rw [hS_eq]
    exact isConnected_infty_union_unbounded
      (fun x : Ω => connectedComponentIn Ω x.1)
      (fun x => isConnected_connectedComponentIn_iff.mpr x.2)
      hΩ_comp_unb
  -- Part 2: LocallyConnectedAt S OnePoint.infty.
  refine ⟨hA_closed, hS_conn, fun U hU hinfU => ?_⟩
  have hK₀ : IsCompact (((↑) : Euc N → OnePoint (Euc N)) ⁻¹' Uᶜ) :=
    ((OnePoint.isOpen_iff_of_mem hinfU).mp hU).2
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall (0 : Euc N)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hK₀_sub : ((↑) : Euc N → OnePoint (Euc N)) ⁻¹' Uᶜ ⊆ Metric.closedBall 0 R :=
    fun x hx => Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hx)
  let ΩR : Set (Euc N) := {x | R < ‖x‖ ∧ M < |u x|}
  have hΩR_open : IsOpen ΩR :=
    (isOpen_lt continuous_const continuous_norm).inter hΩ_open
  -- Cover {z ∈ sphere 0 R | M < |u z|} by finitely many connected sets Es.
  obtain ⟨Es, hEs_conn, hEs_eq⟩ := sphere_superlevel_finite_conn hSA hN hu M hR_pos
  -- For every z with M < |u z|, pick 0 < εf z ≤ R / 2 with ball z (εf z) ⊆ Ω
  have hex_ε : ∀ z : Euc N, ∃ ε > 0, ε ≤ R / 2 ∧ (M < |u z| → Metric.ball z ε ⊆ Ω) := by
    intro z
    by_cases hz : M < |u z|
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hΩ_open z hz
      exact ⟨min ε (R / 2), lt_min hε (half_pos hR_pos), min_le_right _ _,
        fun _ w hw => hb (show dist w z < ε from lt_of_lt_of_le hw (min_le_left _ _))⟩
    · exact ⟨R / 2, half_pos hR_pos, le_rfl, fun h => (hz h).elim⟩
  choose εf hεf_pos hεf_le hεf_sub using hex_ε
  -- For every z ∈ sphere 0 R with M < |u z|, Bplus z := ball z (εf z) ∩ {w | R < ‖w‖} is open,
  -- contained in ΩR, has z in its closure, and is star-convex at (1 + εf z / (2 * R)) • z.
  let Bplus : Euc N → Set (Euc N) := fun z => Metric.ball z (εf z) ∩ {w | R < ‖w‖}
  have hBplus_spec : ∀ z ∈ Metric.sphere (0 : Euc N) R, M < |u z| →
      IsOpen (Bplus z) ∧ Bplus z ⊆ ΩR ∧ z ∈ closure (Bplus z) ∧ IsConnected (Bplus z) := by
    intro z hzS hzu
    have hzR : ‖z‖ = R := by simpa using hzS
    set r : ℝ := εf z
    have hr_pos : 0 < r := hεf_pos z
    have hr_le : r ≤ R / 2 := hεf_le z
    have ho : IsOpen (Bplus z) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
    have hsub : Bplus z ⊆ ΩR := fun w ⟨hw1, hw2⟩ => ⟨hw2, hεf_sub z hzu hw1⟩
    set t0 : ℝ := r / (2 * R)
    have ht0 : 0 < t0 := div_pos hr_pos (by positivity)
    have ht0_le : t0 ≤ 1 / 4 := by
      dsimp only [t0]; rw [div_le_iff₀ (by positivity)]; linarith
    set p0 : Euc N := (1 + t0) • z
    have hp0_mem : p0 ∈ Bplus z := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm,
          show p0 - z = t0 • z by dsimp only [p0]; rw [add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg ht0.le, hzR]
        have : t0 * R = r / 2 := by dsimp only [t0]; field_simp
        linarith
      · change R < ‖p0‖
        rw [show ‖p0‖ = (1 + t0) * R by
          simp [p0, norm_smul, hzR, abs_of_pos (by linarith : 0 < 1 + t0)]]
        nlinarith
    have hz_cl : z ∈ closure (Bplus z) := by
      rw [mem_closure_iff]
      intro W hW hzW
      obtain ⟨δ, hδ, hbW⟩ := Metric.isOpen_iff.mp hW z hzW
      set s : ℝ := min δ r / (2 * R)
      have hs : 0 < s := div_pos (lt_min hδ hr_pos) (by positivity)
      have hsR : s * R = min δ r / 2 := by dsimp only [s]; field_simp
      refine ⟨(1 + s) • z, ?_, ?_, ?_⟩
      · refine hbW ?_
        rw [Metric.mem_ball, dist_eq_norm,
          show (1 + s) • z - z = s • z by rw [add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg hs.le, hzR, hsR]
        linarith [min_le_left δ r, lt_min hδ hr_pos]
      · rw [Metric.mem_ball, dist_eq_norm,
          show (1 + s) • z - z = s • z by rw [add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg hs.le, hzR, hsR]
        linarith [min_le_right δ r, lt_min hδ hr_pos]
      · change R < ‖(1 + s) • z‖
        rw [norm_smul, hzR, Real.norm_of_nonneg (by linarith)]
        nlinarith
    have hstar : StarConvex ℝ p0 (Bplus z) := by
      intro w ⟨hwB, hwR⟩ τ σ hτ hσ hτσ
      have hball : τ • p0 + σ • w ∈ Metric.ball z r :=
        convex_ball z r hp0_mem.1 hwB hτ hσ hτσ
      refine ⟨hball, ?_⟩
      change R < ‖τ • p0 + σ • w‖
      by_cases hτ0 : τ = 0
      · subst hτ0
        have hσ1 : σ = 1 := by linarith
        subst hσ1; simpa using hwR
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
        set a : Euc N := w - z
        have ha_lt : ‖a‖ < r := by simpa [a, Metric.mem_ball, dist_eq_norm] using hwB
        have ha_sq_le : ‖a‖ ^ 2 ≤ r * (R / 2) := by
          calc ‖a‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg a]) ha_lt.le
            _ = r * r := sq r
            _ ≤ r * (R / 2) := mul_le_mul_of_nonneg_left hr_le hr_pos.le
        have hin : -‖a‖ ^ 2 < 2 * inner ℝ z a := by
          have h1 : R ^ 2 < ‖z + a‖ ^ 2 := by
            have hwR' : R < ‖w‖ := hwR
            have hza : z + a = w := by simp [a]
            rw [hza]; nlinarith
          rw [norm_add_sq_real, hzR] at h1; linarith
        set α : ℝ := 1 + τ * t0
        have hrew : τ • p0 + σ • w = α • z + σ • a := by
          have hσeq : σ = 1 - τ := by linarith
          dsimp only [p0, a, α]
          rw [hσeq]; module
        have hqsq : ‖τ • p0 + σ • w‖ ^ 2 =
            α ^ 2 * R ^ 2 + σ * α * (2 * inner ℝ z a) + σ ^ 2 * ‖a‖ ^ 2 := by
          have hαnn : 0 ≤ α := by dsimp only [α]; positivity
          rw [hrew, norm_add_sq_real, norm_smul, hzR, Real.norm_of_nonneg hαnn,
            norm_smul, Real.norm_of_nonneg hσ, real_inner_smul_left, real_inner_smul_right]
          ring
        have hge1 : α ^ 2 * R ^ 2 - σ * α * ‖a‖ ^ 2 + σ ^ 2 * ‖a‖ ^ 2 ≤
            ‖τ • p0 + σ • w‖ ^ 2 := by
          have : 0 ≤ σ * α := mul_nonneg hσ (by positivity)
          nlinarith
        have hcoef : σ * α - σ ^ 2 = τ * σ * (1 + t0) := by
          have : σ = 1 - τ := by linarith
          dsimp only [α]; rw [this]; ring
        have hsub_le : (σ * α - σ ^ 2) * ‖a‖ ^ 2 ≤ (5 / 8) * (τ * r * R) := by
          rw [hcoef]
          have hσ1 : σ ≤ 1 := by linarith
          have h1 : τ * σ * (1 + t0) ≤ τ * (5 / 4) := by
            calc τ * σ * (1 + t0) ≤ τ * 1 * (1 + 1 / 4) := by
                  have : σ * (1 + t0) ≤ 1 * (1 + 1 / 4) := mul_le_mul hσ1 (by linarith) (by linarith) zero_le_one
                  nlinarith
              _ = τ * (5 / 4) := by ring
          calc τ * σ * (1 + t0) * ‖a‖ ^ 2
              ≤ (τ * (5 / 4)) * (r * (R / 2)) :=
                mul_le_mul h1 ha_sq_le (sq_nonneg _) (by positivity)
            _ = (5 / 8) * (τ * r * R) := by ring
        have hα_ge : R ^ 2 + τ * r * R ≤ α ^ 2 * R ^ 2 := by
          have ht0R : t0 * R = r / 2 := by dsimp only [t0]; field_simp
          have : α ^ 2 * R ^ 2 = R ^ 2 + 2 * τ * (t0 * R) * R + (τ * (t0 * R)) ^ 2 := by
            dsimp only [α]; ring
          rw [this, ht0R]; nlinarith [sq_nonneg (τ * (r / 2))]
        have hgt_sq : R ^ 2 < ‖τ • p0 + σ • w‖ ^ 2 := by
          have : 0 < τ * r * R := by positivity
          nlinarith
        nlinarith [norm_nonneg (τ • p0 + σ • w)]
    exact ⟨ho, hsub, hz_cl, ⟨⟨p0, hp0_mem⟩, by
        have hseg : ∀ w ∈ Bplus z, IsPreconnected ((fun τ : ℝ => τ • p0 + (1 - τ) • w) '' Set.Icc 0 1) :=
          fun w _ => (convex_Icc (0 : ℝ) 1).isPreconnected.image _
            ((continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
        let 𝓣 : Set (Set (Euc N)) := Set.range fun w : Bplus z => (fun τ : ℝ => τ • p0 + (1 - τ) • w.1) '' Set.Icc 0 1
        have hpc : IsPreconnected (⋃₀ 𝓣) := isPreconnected_sUnion p0 𝓣
          (by rintro T ⟨w, rfl⟩; exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
          (by rintro T ⟨w, rfl⟩; exact hseg w.1 w.2)
        have heqT : ⋃₀ 𝓣 = Bplus z := by
          ext w; simp only [𝓣, Set.sUnion_range, Set.mem_iUnion, Set.mem_image]
          exact ⟨fun ⟨v, τ, hτ, he⟩ => he ▸ hstar v.2 hτ.1 (sub_nonneg.mpr hτ.2) (by ring),
            fun hw => ⟨⟨w, hw⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
        rwa [heqT] at hpc⟩⟩
  have hBplus_conn : ∀ E ∈ Es, IsConnected (⋃ z ∈ E, Bplus z) := by
    intro E hE
    have hEsub : E ⊆ {z : Euc N | z ∈ Metric.sphere 0 R ∧ M < |u z|} := fun z hz => by
      rw [hEs_eq]; exact Set.mem_iUnion₂.mpr ⟨E, hE, hz⟩
    rcases (hEs_conn E hE).1 with ⟨z0, hz0⟩
    have ⟨_, _, hz0_cl, hz0_c⟩ := hBplus_spec z0 (hEsub hz0).1 (hEsub hz0).2
    rcases hz0_c.1 with ⟨w0, hw0⟩
    refine ⟨⟨w0, Set.mem_iUnion₂.mpr ⟨z0, hz0, hw0⟩⟩, ?_⟩
    intro O1 O2 hO1 hO2 hcov h1 h2
    let U1 : Set (Euc N) := {z ∈ E | (Bplus z ∩ O1).Nonempty}
    let U2 : Set (Euc N) := {z ∈ E | (Bplus z ∩ O2).Nonempty}
    -- If some z ∈ E has Bplus z meeting both O1 and O2, connectedness of Bplus z wins.
    by_cases hboth : ∃ z ∈ E, (Bplus z ∩ O1).Nonempty ∧ (Bplus z ∩ O2).Nonempty
    · rcases hboth with ⟨z, hzE, hn1, hn2⟩
      have hcz := (hBplus_spec z (hEsub hzE).1 (hEsub hzE).2).2.2.2
      rcases hcz.2 O1 O2 hO1 hO2
        (fun w hw => hcov (Set.mem_iUnion₂.mpr ⟨z, hzE, hw⟩)) hn1 hn2 with ⟨w, hwB, hw12⟩
      exact ⟨w, Set.mem_iUnion₂.mpr ⟨z, hzE, hwB⟩, hw12⟩
    · -- Otherwise each z ∈ E has Bplus z ⊆ O1 or Bplus z ⊆ O2, giving open V1, V2 disconnecting E.
      let V1 : Set (Euc N) := ⋃ (z : Euc N) (_ : z ∈ E ∧ (Bplus z ∩ O1).Nonempty),
        Metric.ball z (εf z)
      let V2 : Set (Euc N) := ⋃ (z : Euc N) (_ : z ∈ E ∧ (Bplus z ∩ O2).Nonempty),
        Metric.ball z (εf z)
      have hV1 : IsOpen V1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hV2 : IsOpen V2 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hEcov : E ⊆ V1 ∪ V2 := fun z hzE => by
        have hcz := (hBplus_spec z (hEsub hzE).1 (hEsub hzE).2).2.2.2
        rcases hcz.1 with ⟨w, hwB⟩
        rcases hcov (Set.mem_iUnion₂.mpr ⟨z, hzE, hwB⟩) with hw1 | hw2
        · exact Or.inl (Set.mem_biUnion ⟨hzE, ⟨w, hwB, hw1⟩⟩
            (Metric.mem_ball_self (hεf_pos z)))
        · exact Or.inr (Set.mem_biUnion ⟨hzE, ⟨w, hwB, hw2⟩⟩
            (Metric.mem_ball_self (hεf_pos z)))
      have hEn1 : (E ∩ V1).Nonempty := by
        rcases h1 with ⟨w, hwU, hw1⟩
        rcases Set.mem_iUnion₂.mp hwU with ⟨z, hzE, hwB⟩
        exact ⟨z, hzE, Set.mem_biUnion ⟨hzE, ⟨w, hwB, hw1⟩⟩ (Metric.mem_ball_self (hεf_pos z))⟩
      have hEn2 : (E ∩ V2).Nonempty := by
        rcases h2 with ⟨w, hwU, hw2⟩
        rcases Set.mem_iUnion₂.mp hwU with ⟨z, hzE, hwB⟩
        exact ⟨z, hzE, Set.mem_biUnion ⟨hzE, ⟨w, hwB, hw2⟩⟩ (Metric.mem_ball_self (hεf_pos z))⟩
      rcases (hEs_conn E hE).2 V1 V2 hV1 hV2 hEcov hEn1 hEn2 with ⟨z, hzE, hzV1, hzV2⟩
      rcases Set.mem_iUnion₂.mp hzV1 with ⟨z1, ⟨hz1E, hn1⟩, hzz1⟩
      rcases Set.mem_iUnion₂.mp hzV2 with ⟨z2, ⟨hz2E, hn2⟩, hzz2⟩
      -- Since z ∈ ball z1 (εf z1) ∩ ball z2 (εf z2) and z ∈ closure (Bplus z), pick w ∈ Bplus z
      -- also in Bplus z1 ∩ Bplus z2.
      have hz_cl := (hBplus_spec z (hEsub hzE).1 (hEsub hzE).2).2.2.1
      rcases mem_closure_iff.mp hz_cl _
        (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨hzz1, hzz2⟩ with ⟨w, ⟨hw1, hw2⟩, hwBz⟩
      have hwB1 : w ∈ Bplus z1 := ⟨hw1, hwBz.2⟩
      have hwB2 : w ∈ Bplus z2 := ⟨hw2, hwBz.2⟩
      have hsub1 : Bplus z1 ⊆ O1 := fun v hv =>
        (hcov (Set.mem_iUnion₂.mpr ⟨z1, hz1E, hv⟩)).resolve_right fun hv2 =>
          hboth ⟨z1, hz1E, hn1, ⟨v, hv, hv2⟩⟩
      have hsub2 : Bplus z2 ⊆ O2 := fun v hv =>
        (hcov (Set.mem_iUnion₂.mpr ⟨z2, hz2E, hv⟩)).resolve_left fun hv1 =>
          hboth ⟨z2, hz2E, ⟨v, hv, hv1⟩, hn2⟩
      exact ⟨w, Set.mem_iUnion₂.mpr ⟨z, hzE, hwBz⟩, hsub1 hwB1, hsub2 hwB2⟩
  -- Pick one representative point w_E in ⋃ z ∈ E, Bplus z ⊆ ΩR for each E ∈ Es.
  have hHE_sub : ∀ E ∈ Es, (⋃ z ∈ E, Bplus z) ⊆ ΩR := by
    intro E hE w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨z, hzE, hwB⟩
    have hz : z ∈ {y : Euc N | y ∈ Metric.sphere 0 R ∧ M < |u y|} := by
      rw [hEs_eq]; exact Set.mem_iUnion₂.mpr ⟨E, hE, hzE⟩
    exact (hBplus_spec z hz.1 hz.2).2.1 hwB
  -- Finite list of bounded connected components of ΩR:
  classical
  let bddComps : List (Set (Euc N)) :=
    (Es.attach).filterMap fun ⟨E, hE⟩ =>
      let w := Classical.choose (hBplus_conn E hE).1
      let D := connectedComponentIn ΩR w
      if Bornology.IsBounded D then some D else none
  -- Every bounded connected component D of ΩR belongs to bddComps.
  have hbdd_mem : ∀ x ∈ ΩR, Bornology.IsBounded (connectedComponentIn ΩR x) →
      connectedComponentIn ΩR x ∈ bddComps := by
    intro x hx hbdd
    set D := connectedComponentIn ΩR x
    have hD_open : IsOpen D := IsOpen.connectedComponentIn hΩR_open
    have hD_sub : D ⊆ ΩR := connectedComponentIn_subset ΩR x
    -- By abs_max_principle, D has some frontier point z with M < |u z|.
    have hex_fr : ∃ z ∈ frontier D, M < |u z| := by
      by_contra hall
      have hle := abs_max_principle hN hD_open hbdd hu
        (fun z hz => not_lt.mp fun h => hall ⟨z, hz, h⟩) x (mem_connectedComponentIn hx)
      linarith [hx.2]
    rcases hex_fr with ⟨z, ⟨hzcl, hznot⟩, hzu⟩
    rw [hD_open.interior_eq] at hznot
    have hz_ge : R ≤ ‖z‖ := by
      have hclosed : IsClosed {w : Euc N | R ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
      exact closure_minimal (fun w hw => (hD_sub hw).1.le) hclosed hzcl
    have hz_not_gt : ¬ R < ‖z‖ := by
      intro hgt
      have hzΩR : z ∈ ΩR := ⟨hgt, hzu⟩
      have ho : IsOpen (connectedComponentIn ΩR z) := IsOpen.connectedComponentIn hΩR_open
      rcases mem_closure_iff.mp hzcl _ ho (mem_connectedComponentIn hzΩR) with ⟨w, hw1, hw2⟩
      have e1 : connectedComponentIn ΩR z = connectedComponentIn ΩR w := connectedComponentIn_eq hw1
      have e2 : D = connectedComponentIn ΩR w := connectedComponentIn_eq hw2
      have heq : connectedComponentIn ΩR z = D := e1.trans e2.symm
      exact hznot (heq ▸ mem_connectedComponentIn hzΩR)
    have hzS : z ∈ Metric.sphere (0 : Euc N) R := by
      simp [le_antisymm (not_lt.mp hz_not_gt) hz_ge]
    have hzEs : z ∈ ⋃ E ∈ Es, E := by rw [← hEs_eq]; exact ⟨hzS, hzu⟩
    rcases Set.mem_iUnion₂.mp hzEs with ⟨E, hE, hzE⟩
    -- Since z ∈ closure D, ball z (εf z) meets D at some q ∈ D ⊆ ΩR, so q ∈ Bplus z ⊆ H_E.
    rcases mem_closure_iff.mp hzcl _ Metric.isOpen_ball (Metric.mem_ball_self (hεf_pos z)) with
      ⟨q, hqball, hqD⟩
    have hqB : q ∈ Bplus z := ⟨hqball, (hD_sub hqD).1⟩
    have hqHE : q ∈ ⋃ y ∈ E, Bplus y := Set.mem_iUnion₂.mpr ⟨z, hzE, hqB⟩
    set wE := Classical.choose (hBplus_conn E hE).1
    have hwE_HE : wE ∈ ⋃ y ∈ E, Bplus y := Classical.choose_spec (hBplus_conn E hE).1
    have hHE_in_comp : (⋃ y ∈ E, Bplus y) ⊆ connectedComponentIn ΩR wE :=
      (hBplus_conn E hE).2.subset_connectedComponentIn hwE_HE (hHE_sub E hE)
    have hq_wE : q ∈ connectedComponentIn ΩR wE := hHE_in_comp hqHE
    have e1 : connectedComponentIn ΩR wE = connectedComponentIn ΩR q := connectedComponentIn_eq hq_wE
    have e2 : D = connectedComponentIn ΩR q := connectedComponentIn_eq hqD
    have hDeq : connectedComponentIn ΩR wE = D := e1.trans e2.symm
    refine List.mem_filterMap.mpr ⟨⟨E, hE⟩, List.mem_attach _ _, ?_⟩
    dsimp only; change (if Bornology.IsBounded (connectedComponentIn ΩR wE) then some (connectedComponentIn ΩR wE) else none) = some D
    rw [hDeq, if_pos hbdd]
  -- Define compact K' := closedBall 0 R ∪ ⋃ D ∈ bddComps, closure D and open V := (↑ '' K')ᶜ.
  let K' : Set (Euc N) := Metric.closedBall 0 R ∪ ⋃ D ∈ bddComps, closure D
  have hK'_compact : IsCompact K' := by
    refine (isCompact_closedBall (0 : Euc N) R).union ?_
    have hlist_cp : ∀ L : List (Set (Euc N)), (∀ D ∈ L, IsCompact (closure D)) →
        IsCompact (⋃ D ∈ L, closure D) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons A tl ih =>
        intro hL; have hcons : (⋃ D ∈ (A :: tl), closure D) = closure A ∪ ⋃ D ∈ tl, closure D := by ext x; simp
        rw [hcons]
        exact (hL A List.mem_cons_self).union (ih fun D hD => hL D (List.mem_cons_of_mem _ hD))
    refine hlist_cp bddComps fun D hDl => ?_
    rcases List.mem_filterMap.mp hDl with ⟨⟨E, hE⟩, _, hif⟩
    dsimp only at hif
    split_ifs at hif with hbdd
    cases hif
    exact hbdd.isCompact_closure
  let V : Set (OnePoint (Euc N)) := (((↑) : Euc N → OnePoint (Euc N)) '' K')ᶜ
  have hinfV : OnePoint.infty ∈ V := by simp [V]
  have hV_open : IsOpen V := by
    rw [OnePoint.isOpen_iff_of_mem hinfV]
    have hpre : (((↑) : Euc N → OnePoint (Euc N)) ⁻¹' V)ᶜ = K' := by
      ext x; simp [V, OnePoint.coe_injective.eq_iff]
    rw [hpre]
    exact ⟨hK'_compact.isClosed, hK'_compact⟩
  have hV_sub_U : V ⊆ U := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact hinfU
    | coe x =>
      have hxnotK' : x ∉ K' := fun h => hz ⟨x, h, rfl⟩
      have hxnotCB : x ∉ Metric.closedBall 0 R := fun h => hxnotK' (Or.inl h)
      by_contra hxnotU
      exact hxnotCB (hK₀_sub hxnotU)
  -- Finally, V ∩ S = {∞} ∪ ⋃ (unbounded components C of ΩR), hence connected.
  let UnbIdx := {x : Euc N // x ∈ ΩR ∧ ¬ Bornology.IsBounded (connectedComponentIn ΩR x)}
  have hVS_eq : V ∩ S = {(OnePoint.infty : OnePoint (Euc N))} ∪
      ⋃ p : UnbIdx, (((↑) : Euc N → OnePoint (Euc N)) '' connectedComponentIn ΩR p.1) := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [hinfV, (hS_iff OnePoint.infty).mpr (Or.inl rfl)]
    | coe x =>
      simp only [Set.mem_inter_iff, V, Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, hS_iff, OnePoint.coe_ne_infty, false_or, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨hxnotK', hxΩ⟩
        have hxR : R < ‖x‖ := not_le.mp fun hle => hxnotK' (Or.inl (by simpa using hle))
        have hyΩR : x ∈ ΩR := ⟨hxR, hxΩ⟩
        have hunb : ¬ Bornology.IsBounded (connectedComponentIn ΩR x) := fun hbdd =>
          hxnotK' (Or.inr (Set.mem_iUnion₂.mpr
            ⟨connectedComponentIn ΩR x, hbdd_mem x hyΩR hbdd,
             subset_closure (mem_connectedComponentIn hyΩR)⟩))
        exact ⟨⟨x, hyΩR, hunb⟩, mem_connectedComponentIn hyΩR⟩
      · rintro ⟨⟨p, hpΩR, hpunb⟩, hyC⟩
        set y := x
        have hyΩR : y ∈ ΩR := connectedComponentIn_subset ΩR p hyC
        refine ⟨?_, hyΩR.2⟩
        rintro (hyCB | hycl)
        · have : ‖y‖ ≤ R := by simpa using hyCB
          linarith [hyΩR.1]
        · rcases Set.mem_iUnion₂.mp hycl with ⟨D, hD, hyD⟩
          -- connectedComponentIn ΩR p is open, contains y ∈ closure D, so meets D.
          have ho : IsOpen (connectedComponentIn ΩR p) := IsOpen.connectedComponentIn hΩR_open
          rcases mem_closure_iff.mp hyD _ ho hyC with ⟨q, hqC, hqD⟩
          rcases List.mem_filterMap.mp hD with ⟨⟨E, hE⟩, _, hif⟩
          dsimp only at hif
          split_ifs at hif with hbdd
          cases hif
          set wE := Classical.choose (hBplus_conn E hE).1
          have e1 : connectedComponentIn ΩR p = connectedComponentIn ΩR q := connectedComponentIn_eq hqC
          have e2 : connectedComponentIn ΩR wE = connectedComponentIn ΩR q := connectedComponentIn_eq hqD
          have heq : connectedComponentIn ΩR p = connectedComponentIn ΩR wE := e1.trans e2.symm
          exact hpunb (heq.symm ▸ hbdd)
  refine ⟨V, hV_open, hinfV, hV_sub_U, ?_⟩
  rw [hVS_eq]
  exact isConnected_infty_union_unbounded
    (fun p : UnbIdx => connectedComponentIn ΩR p.1)
    (fun p => isConnected_connectedComponentIn_iff.mpr p.2.1)
    (fun p => p.2.2)

end Mo223506Harmonic

theorem OMA.solution : type_of% @OMA.S_mo_223506.main :=
  fun N hN u hu M hM =>
    Mo223506Harmonic.harmonic_sublevel_isArakelian
      (fun d _ hR m f hf => Mo223506SemiAnalytic.semianalytic_local_partition d hR m f hf)
      N hN u hu M hM
