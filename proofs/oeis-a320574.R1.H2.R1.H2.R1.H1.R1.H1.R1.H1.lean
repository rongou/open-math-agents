import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA_a320574_Even_Small_Aux

open Finset Equiv

/-! ### Part 1: Color set and D4 symmetry reductions -/

private def colors (n : ℕ) (τ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((τ p.1 : ℤ) - τ p.2) ^ 2)

private def GoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x ≠ y ∧
  (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
  4 ≤ (colors n (σ * Equiv.swap x y) \ colors n σ).card

private def HasGoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, GoodSwap n σ x y

private def CentralSym (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i.rev).val = n - 1 - (σ i).val

private lemma centralSym_of_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) : CentralSym n σ := by
  intro i
  have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => (τ i.rev).val) h
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at h1
  omega

private lemma centralSym_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm = Fin.revPerm * σ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  calc Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm
      = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by group
    _ = σ * Fin.revPerm := by rw [hrr, one_mul]
    _ = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by rw [hrr, one_mul]
    _ = Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) := by group
    _ = Fin.revPerm * σ := by rw [h]

private lemma centralSym_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ⁻¹ * Fin.revPerm = σ⁻¹ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right hrr
  calc Fin.revPerm * σ⁻¹ * Fin.revPerm
      = Fin.revPerm⁻¹ * σ⁻¹ * Fin.revPerm⁻¹ := by rw [hinv]
    _ = (Fin.revPerm * σ * Fin.revPerm)⁻¹ := by group
    _ = σ⁻¹ := by rw [h]

private lemma colors_rev_mul (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n (Fin.revPerm * τ) = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring

private lemma colors_inv (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n τ⁻¹ = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ⁻¹.injective h)) with hlt | hgt
    · refine ⟨(τ⁻¹ a, τ⁻¹ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
    · refine ⟨(τ⁻¹ b, τ⁻¹ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ.injective h)) with hlt | hgt
    · refine ⟨(τ a, τ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring
    · refine ⟨(τ b, τ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring

private lemma hasGoodSwap_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : HasGoodSwap n (Fin.revPerm * σ)) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨x, y, hxy, hrev, ?_⟩
  rw [mul_assoc, colors_rev_mul, colors_rev_mul] at hcard
  exact hcard

private lemma hasGoodSwap_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (h : HasGoodSwap n σ⁻¹) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨σ⁻¹ x, σ⁻¹ y, fun heq => hxy (σ⁻¹.injective heq), ?_, ?_⟩
  · intro i hi hri
    have hcomm_sig : ∀ u : Fin n, (σ u).rev = σ u.rev := fun u => by
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ u.rev) hsym
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
      exact h1
    have hsi : σ i = x ∨ σ i = y := by
      rcases hi with rfl | rfl <;> simp
    have hsri : (σ i).rev = x ∨ (σ i).rev = y := by
      rw [hcomm_sig]
      rcases hri with h1 | h1 <;> [left; right] <;> [rw [h1]; rw [h1]] <;> simp
    exact hrev (σ i) hsi hsri
  · have hswap : (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y))⁻¹ = σ⁻¹ * Equiv.swap x y := by
      ext t
      simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
      by_cases htx : t = x
      · subst htx; simp
      · by_cases hty : t = y
        · subst hty; simp
        · have h1 : σ⁻¹ t ≠ σ⁻¹ x := fun e => htx (σ⁻¹.injective e)
          have h2 : σ⁻¹ t ≠ σ⁻¹ y := fun e => hty (σ⁻¹.injective e)
          simp [Equiv.swap_apply_of_ne_of_ne, htx, hty, h1, h2]
    rw [← colors_inv n (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y)), ← colors_inv n σ, hswap]
    exact hcard

private lemma wlog_d4 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (σ : Equiv.Perm (Fin n))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (hmain : ∀ τ : Equiv.Perm (Fin n), CentralSym n τ →
      (τ ⟨0, by omega⟩).val < n / 2 →
      (τ ⟨0, by omega⟩).val ≤ (τ⁻¹ ⟨0, by omega⟩).val →
      (τ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - (τ ⟨0, by omega⟩).val →
      HasGoodSwap n τ) : HasGoodSwap n σ := by
  let a := min (σ ⟨0, by omega⟩).val (n - 1 - (σ ⟨0, by omega⟩).val)
  let b := min (σ⁻¹ ⟨0, by omega⟩).val (n - 1 - (σ⁻¹ ⟨0, by omega⟩).val)
  suffices hstep : ∀ ρ : Equiv.Perm (Fin n), Fin.revPerm * ρ * Fin.revPerm = ρ →
      min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) ≤
      min (ρ⁻¹ ⟨0, by omega⟩).val (n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val) →
      HasGoodSwap n ρ by
    by_cases hab : a ≤ b
    · exact hstep σ hsym hab
    · apply hasGoodSwap_inv hsym
      apply hstep σ⁻¹ (centralSym_inv hsym)
      simp only [inv_inv]
      dsimp only [a, b] at hab
      omega
  intro ρ hρsym hρle
  have hρ_inv_rev : ∀ u : Fin n, (((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u).val = n - 1 - (ρ⁻¹ u).val := by
    intro u
    have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_right (by ext i; simp)
    have h1 : ((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u = ρ⁻¹ u.rev := by
      rw [mul_inv_rev, hinv, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [h1]
    exact centralSym_of_eq (centralSym_inv hρsym) u
  by_cases hlt : (ρ ⟨0, by omega⟩).val < n / 2
  · have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (ρ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hlt1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain ρ (centralSym_of_eq hρsym) hlt hleL (by omega)
  · apply hasGoodSwap_rev_mul
    let τ := Fin.revPerm * ρ
    have hτ0 : (τ ⟨0, by omega⟩).val = n - 1 - (ρ ⟨0, by omega⟩).val := by
      simp only [τ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega
    have hτ0_lt : (τ ⟨0, by omega⟩).val < n / 2 := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    have hτ_inv0 : (τ⁻¹ ⟨0, by omega⟩).val = n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val := hρ_inv_rev ⟨0, by omega⟩
    have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (τ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hle1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain τ (centralSym_of_eq (centralSym_rev_mul hρsym)) hτ0_lt (by omega) (by omega)

/-! ### Part 2: Pure Nat certificate verifier and soundness proof -/

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def sqDist (a b c d : Nat) : Nat :=
  absDiff a b * absDiff a b + absDiff c d * absDiff c d

private lemma sqDist_comm (a b c d : Nat) : sqDist a b c d = sqDist b a d c := by
  have habs : ∀ x y : Nat, absDiff x y = absDiff y x := fun x y => by
    unfold absDiff; split_ifs <;> omega
  unfold sqDist
  rw [habs a b, habs c d]

private lemma sqDist_cast_eq (a b c d : Nat) :
    (sqDist a b c d : ℤ) = ((a : ℤ) - b) ^ 2 + ((c : ℤ) - d) ^ 2 := by
  have hsq : ∀ x y : Nat, ((absDiff x y : Nat) : ℤ) * ((absDiff x y : Nat) : ℤ) = ((x : ℤ) - y) ^ 2 := by
    intro x y
    unfold absDiff
    split_ifs with h
    · have h1 : ((y - x : Nat) : ℤ) = (y : ℤ) - x := by omega
      rw [h1]; ring
    · have h1 : ((x - y : Nat) : ℤ) = (x : ℤ) - y := by omega
      rw [h1]; ring
  unfold sqDist
  push_cast
  rw [hsq a b, hsq c d]

private def listMin : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl max x

private lemma foldl_min_le : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl min acc ≤ acc ∧ ∀ y ∈ xs, xs.foldl min acc ≤ y
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, acc => by
    have ⟨h1, h2⟩ := foldl_min_le xs (min acc x)
    refine ⟨le_trans h1 (Nat.min_le_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_trans h1 (Nat.min_le_right _ _)
    · exact h2 y hmem

private lemma foldl_max_ge : ∀ (xs : List Nat) (acc : Nat),
    acc ≤ xs.foldl max acc ∧ ∀ y ∈ xs, y ≤ xs.foldl max acc
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, acc => by
    have ⟨h1, h2⟩ := foldl_max_ge xs (max acc x)
    refine ⟨le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_trans (Nat.le_max_right _ _) h1
    · exact h2 y hmem

private lemma mem_listMin_listMax {L : List Nat} {x : Nat} (hx : x ∈ L) :
    listMin L ≤ x ∧ x ≤ listMax L := by
  cases L with
  | nil => simp at hx
  | cons a xs =>
    have hmin := foldl_min_le xs a
    have hmax := foldl_max_ge xs a
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨hmin.1, hmax.1⟩
    · exact ⟨hmin.2 x hmem, hmax.2 x hmem⟩

private lemma absDiff_le_max_ends {a b lo hi : Nat} (h1 : lo ≤ b) (h2 : b ≤ hi) :
    absDiff a b ≤ max (absDiff a lo) (absDiff a hi) := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_le_span {a b lo hi : Nat} (ha1 : lo ≤ a) (ha2 : a ≤ hi)
    (hb1 : lo ≤ b) (hb2 : b ≤ hi) : absDiff a b ≤ hi - lo := by
  unfold absDiff
  split_ifs <;> omega

private def fixedPairsNotEq : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (i, vi) :: rest, d =>
    rest.all (fun p => sqDist i p.1 vi p.2 != d) && fixedPairsNotEq rest d

private lemma fixedPairsNotEq_sound : ∀ (fixed : List (Nat × Nat)) (d : Nat),
    fixedPairsNotEq fixed d = true →
    ∀ p ∈ fixed, ∀ q ∈ fixed, p.1 ≠ q.1 → sqDist p.1 q.1 p.2 q.2 ≠ d
  | [], _, _ => fun _ hp => by simp at hp
  | (i, vi) :: rest, d, h => by
    simp only [fixedPairsNotEq, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    intro p hp q hq hne
    rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
    · exact (hne rfl).elim
    · exact h.1 q hqr
    · rw [sqDist_comm]
      exact h.1 p hpr
    · exact fixedPairsNotEq_sound rest d h.2 p hpr q hqr hne

private def valPairsNotEq (dx2 : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | u :: us, d =>
    us.all (fun v => dx2 + absDiff u v * absDiff u v != d) && valPairsNotEq dx2 us d

private lemma valPairsNotEq_sound : ∀ (dx2 : Nat) (fv : List Nat) (d : Nat),
    valPairsNotEq dx2 fv d = true →
    ∀ u ∈ fv, ∀ v ∈ fv, u ≠ v → dx2 + absDiff u v * absDiff u v ≠ d
  | _, [], _, _ => fun _ hu => by simp at hu
  | dx2, u :: us, d, h => by
    simp only [valPairsNotEq, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · exact (hne rfl).elim
    · exact h.1 b hbr
    · have hc : absDiff a b = absDiff b a := by unfold absDiff; split_ifs <;> omega
      rw [hc]
      exact h.1 a har
    · exact valPairsNotEq_sound dx2 us d h.2 a har b hbr hne

private def freePairsNotEq : List Nat → List Nat → Nat → Bool
  | [], _, _ => true
  | i :: is, fv, d =>
    is.all (fun j =>
      let dx2 := absDiff i j * absDiff i j
      dx2 > d || valPairsNotEq dx2 fv d) && freePairsNotEq is fv d

private lemma freePairsNotEq_sound : ∀ (fc fv : List Nat) (d : Nat),
    freePairsNotEq fc fv d = true →
    ∀ i ∈ fc, ∀ j ∈ fc, i ≠ j → ∀ u ∈ fv, ∀ v ∈ fv, u ≠ v → sqDist i j u v ≠ d
  | [], _, _, _ => fun _ hi => by simp at hi
  | i :: is, fv, d, h => by
    simp only [freePairsNotEq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    intro a ha b hb hab u hu v hv huv
    rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · exact (hab rfl).elim
    · rcases h.1 b hbr with hgt | hvp
      · unfold sqDist; omega
      · exact valPairsNotEq_sound _ fv d hvp u hu v hv huv
    · rw [sqDist_comm]
      rcases h.1 a har with hgt | hvp
      · unfold sqDist; omega
      · exact valPairsNotEq_sound _ fv d hvp v hv u hu huv.symm
    · exact freePairsNotEq_sound is fv d h.2 a har b hbr hab u hu v hv huv

private def notInPossible (fixed : List (Nat × Nat)) (fc fv : List Nat) (d : Nat) : Bool :=
  fixedPairsNotEq fixed d &&
  match fc, fv with
  | [], _ => true
  | _, [] => true
  | _, _ =>
    let cLo := listMin fc
    let cHi := listMax fc
    let vLo := listMin fv
    let vHi := listMax fv
    fixed.all (fun p =>
      let mdx := max (absDiff p.1 cLo) (absDiff p.1 cHi)
      let mdy := max (absDiff p.2 vLo) (absDiff p.2 vHi)
      mdx * mdx + mdy * mdy < d ||
      fc.all (fun j =>
        let dx2 := absDiff p.1 j * absDiff p.1 j
        dx2 > d || fv.all (fun v => dx2 + absDiff p.2 v * absDiff p.2 v != d))) &&
    ((cHi - cLo) * (cHi - cLo) + (vHi - vLo) * (vHi - vLo) < d || freePairsNotEq fc fv d)

private def lookupFixed : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (c, v) :: rest, k => if c == k then some v else lookupFixed rest k

private lemma lookupFixed_mem {fixed : List (Nat × Nat)} {k v : Nat}
    (h : lookupFixed fixed k = some v) : (k, v) ∈ fixed := by
  induction fixed with
  | nil => simp [lookupFixed] at h
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    simp only [lookupFixed] at h
    by_cases hck : c == k
    · rw [if_pos hck] at h
      have hc : c = k := beq_iff_eq.mp hck
      have hw : w = v := Option.some.inj h
      subst hc; subst hw
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [if_neg hck] at h
      exact List.mem_cons_of_mem _ (ih h)

private def checkLeaf (n : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat)
    (x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat) : Bool :=
  if x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4) then false
  else
    match lookupFixed fixed x, lookupFixed fixed y,
          lookupFixed fixed u1, lookupFixed fixed v1,
          lookupFixed fixed u2, lookupFixed fixed v2,
          lookupFixed fixed u3, lookupFixed fixed v3,
          lookupFixed fixed u4, lookupFixed fixed v4 with
    | some vx, some vy, some wu1, some wv1, some wu2, some wv2, some wu3, some wv3, some wu4, some wv4 =>
      let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
      let d1 := sqDist u1 v1 (sw u1 wu1) (sw v1 wv1)
      let d2 := sqDist u2 v2 (sw u2 wu2) (sw v2 wv2)
      let d3 := sqDist u3 v3 (sw u3 wu3) (sw v3 wv3)
      let d4 := sqDist u4 v4 (sw u4 wu4) (sw v4 wv4)
      d1 < d2 && d2 < d3 && d3 < d4 &&
        notInPossible fixed fc fv d1 &&
        notInPossible fixed fc fv d2 &&
        notInPossible fixed fc fv d3 &&
        notInPossible fixed fc fv d4
    | _, _, _, _, _, _, _, _, _, _ => false

mutual
  private inductive Cert where
    | L (x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat)
    | C (c : Nat) (ch : CertList)
    | V (v : Nat) (ch : CertList)

  private inductive CertList where
    | nil
    | cons (key : Nat) (val : Cert) (tail : CertList)
end

private def CertList.hasKey (k : Nat) : CertList → Bool
  | .nil => false
  | .cons k' _ tail => (k' == k) || tail.hasKey k

mutual
  private def checkCert (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) : Cert → Bool
    | .L x y u1 v1 u2 v2 u3 v3 u4 v4 => checkLeaf n fixed fc fv x y u1 v1 u2 v2 u3 v3 u4 v4
    | .C c ch =>
      (c < n) &&
      fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v) &&
      checkColList n v0 c fixed fc fv ch
    | .V v ch =>
      (v < n) &&
      fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c) &&
      checkValList n v0 v fixed fc fv ch

  private def checkColList (n v0 c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons v sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkColList n v0 c fixed fc fv tail

  private def checkValList (n v0 v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons c sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkValList n v0 v fixed fc fv tail
end

private def Matches (n : Nat) (σ : Equiv.Perm (Fin n))
    (fixed : List (Nat × Nat)) (fc fv : List Nat) : Prop :=
  (∀ p ∈ fixed, ∃ h : p.1 < n, (σ ⟨p.1, h⟩).val = p.2) ∧
  (∀ i : Fin n, (∃ p ∈ fixed, p.1 = i.val) ∨ i.val ∈ fc) ∧
  (∀ i : Fin n, i.val ∈ fc → (σ i).val ∈ fv) ∧
  (∀ i : Fin n, (σ i).val ∈ fv → i.val ∈ fc)

private lemma notInPossible_sound {n : Nat} {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} {d : Nat}
    (hm : Matches n σ fixed fc fv) (hcheck : notInPossible fixed fc fv d = true) :
    (d : ℤ) ∉ colors n σ := by
  intro hmem
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨⟨i, j⟩, hij, hd⟩
  dsimp only at hij hd
  have hsq : sqDist i.val j.val (σ i).val (σ j).val = d := by
    have h1 := sqDist_cast_eq i.val j.val (σ i).val (σ j).val
    exact_mod_cast (h1.trans hd)
  simp only [notInPossible, Bool.and_eq_true] at hcheck
  have hff := fixedPairsNotEq_sound fixed d hcheck.1
  have hrest := hcheck.2
  have hi_ne_j : i.val ≠ j.val := ne_of_lt hij
  have hsi_ne_sj : (σ i).val ≠ (σ j).val := fun e => ne_of_lt hij (σ.injective (Fin.ext e))
  rcases hm.2.1 i with ⟨p, hpf, hpi⟩ | hifc <;> rcases hm.2.1 j with ⟨q, hqf, hqj⟩ | hjfc
  · obtain ⟨hp1, hp2⟩ := hm.1 p hpf
    obtain ⟨hq1, hq2⟩ := hm.1 q hqf
    have hip : p.2 = (σ i).val := by
      rw [← hp2]; exact congrArg (fun x => (σ x).val) (Fin.ext hpi)
    have hjq : q.2 = (σ j).val := by
      rw [← hq2]; exact congrArg (fun x => (σ x).val) (Fin.ext hqj)
    have := hff p hpf q hqf (by omega)
    rw [hpi, hqj, hip, hjq] at this
    exact this hsq
  · have hjfv : (σ j).val ∈ fv := hm.2.2.1 j hjfc
    rcases fc with _ | ⟨c0, cs⟩
    · simp at hjfc
    · rcases fv with _ | ⟨v0, vs⟩
      · simp at hjfv
      · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hrest
        obtain ⟨hp1, hp2⟩ := hm.1 p hpf
        have hip : p.2 = (σ i).val := by
          rw [← hp2]; exact congrArg (fun x => (σ x).val) (Fin.ext hpi)
        rcases hrest.1 p hpf with hbox | hloop
        · have hjmm := mem_listMin_listMax hjfc
          have hvmm := mem_listMin_listMax hjfv
          have hdx := absDiff_le_max_ends (a := p.1) hjmm.1 hjmm.2
          have hdy := absDiff_le_max_ends (a := p.2) hvmm.1 hvmm.2
          have hdx2 := Nat.mul_le_mul hdx hdx
          have hdy2 := Nat.mul_le_mul hdy hdy
          unfold sqDist at hsq
          rw [← hpi, ← hip] at hsq
          omega
        · rcases hloop j.val hjfc with hdxgt | hinner
          · rw [hpi] at hdxgt; unfold sqDist at hsq; omega
          · have hne := hinner (σ j).val hjfv
            rw [hpi, hip] at hne
            exact hne hsq
  · have hifv : (σ i).val ∈ fv := hm.2.2.1 i hifc
    rcases fc with _ | ⟨c0, cs⟩
    · simp at hifc
    · rcases fv with _ | ⟨v0, vs⟩
      · simp at hifv
      · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hrest
        obtain ⟨hq1, hq2⟩ := hm.1 q hqf
        have hjq : q.2 = (σ j).val := by
          rw [← hq2]; exact congrArg (fun x => (σ x).val) (Fin.ext hqj)
        rw [sqDist_comm] at hsq
        rcases hrest.1 q hqf with hbox | hloop
        · have himm := mem_listMin_listMax hifc
          have hvmm := mem_listMin_listMax hifv
          have hdx := absDiff_le_max_ends (a := q.1) himm.1 himm.2
          have hdy := absDiff_le_max_ends (a := q.2) hvmm.1 hvmm.2
          have hdx2 := Nat.mul_le_mul hdx hdx
          have hdy2 := Nat.mul_le_mul hdy hdy
          unfold sqDist at hsq
          rw [← hqj, ← hjq] at hsq
          omega
        · rcases hloop i.val hifc with hdxgt | hinner
          · rw [hqj] at hdxgt; unfold sqDist at hsq; omega
          · have hne := hinner (σ i).val hifv
            rw [hqj, hjq] at hne
            exact hne hsq
  · have hifv : (σ i).val ∈ fv := hm.2.2.1 i hifc
    have hjfv : (σ j).val ∈ fv := hm.2.2.1 j hjfc
    rcases fc with _ | ⟨c0, cs⟩
    · simp at hifc
    · rcases fv with _ | ⟨v0, vs⟩
      · simp at hifv
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrest
        rcases hrest.2 with hbox | hfp
        · have himm := mem_listMin_listMax hifc
          have hjmm := mem_listMin_listMax hjfc
          have hu_mm := mem_listMin_listMax hifv
          have hv_mm := mem_listMin_listMax hjfv
          have hdx := absDiff_le_span himm.1 himm.2 hjmm.1 hjmm.2
          have hdy := absDiff_le_span hu_mm.1 hu_mm.2 hv_mm.1 hv_mm.2
          have hdx2 := Nat.mul_le_mul hdx hdx
          have hdy2 := Nat.mul_le_mul hdy hdy
          unfold sqDist at hsq
          omega
        · exact freePairsNotEq_sound (c0 :: cs) (v0 :: vs) d hfp i.val hifc j.val hjfc hi_ne_j
            (σ i).val hifv (σ j).val hjfv hsi_ne_sj hsq

private lemma checkLeaf_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat}
    (hm : Matches n σ fixed fc fv)
    (hcheck : checkLeaf n fixed fc fv x y u1 v1 u2 v2 u3 v3 u4 v4 = true) :
    HasGoodSwap n σ := by
  unfold checkLeaf at hcheck
  have hbad : ¬ ((x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4)) = true) := by
    intro h; rw [if_pos h] at hcheck; simp at hcheck
  rw [if_neg hbad] at hcheck
  have hxne : x ≠ y := by intro h; apply hbad; simp [h]
  have hxrev : x + y ≠ n - 1 := by intro h; apply hbad; simp [h]
  have hlt_u1v1 : u1 < v1 := by by_contra h; apply hbad; simp [h]
  have hlt_u2v2 : u2 < v2 := by by_contra h; apply hbad; simp [h]
  have hlt_u3v3 : u3 < v3 := by by_contra h; apply hbad; simp [h]
  have hlt_u4v4 : u4 < v4 := by by_contra h; apply hbad; simp [h]
  cases hx : lookupFixed fixed x with
  | none => rw [hx] at hcheck; simp at hcheck
  | some vx =>
  rw [hx] at hcheck
  cases hy : lookupFixed fixed y with
  | none => rw [hy] at hcheck; simp at hcheck
  | some vy =>
  rw [hy] at hcheck
  cases hu1 : lookupFixed fixed u1 with
  | none => rw [hu1] at hcheck; simp at hcheck
  | some wu1 =>
  rw [hu1] at hcheck
  cases hv1 : lookupFixed fixed v1 with
  | none => rw [hv1] at hcheck; simp at hcheck
  | some wv1 =>
  rw [hv1] at hcheck
  cases hu2 : lookupFixed fixed u2 with
  | none => rw [hu2] at hcheck; simp at hcheck
  | some wu2 =>
  rw [hu2] at hcheck
  cases hv2 : lookupFixed fixed v2 with
  | none => rw [hv2] at hcheck; simp at hcheck
  | some wv2 =>
  rw [hv2] at hcheck
  cases hu3 : lookupFixed fixed u3 with
  | none => rw [hu3] at hcheck; simp at hcheck
  | some wu3 =>
  rw [hu3] at hcheck
  cases hv3 : lookupFixed fixed v3 with
  | none => rw [hv3] at hcheck; simp at hcheck
  | some wv3 =>
  rw [hv3] at hcheck
  cases hu4 : lookupFixed fixed u4 with
  | none => rw [hu4] at hcheck; simp at hcheck
  | some wu4 =>
  rw [hu4] at hcheck
  cases hv4 : lookupFixed fixed v4 with
  | none => rw [hv4] at hcheck; simp at hcheck
  | some wv4 =>
  rw [hv4] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩ := hcheck
  obtain ⟨hx_lt, hσx⟩ := hm.1 (x, vx) (lookupFixed_mem hx)
  obtain ⟨hy_lt, hσy⟩ := hm.1 (y, vy) (lookupFixed_mem hy)
  obtain ⟨hu1_lt, hσu1⟩ := hm.1 (u1, wu1) (lookupFixed_mem hu1)
  obtain ⟨hv1_lt, hσv1⟩ := hm.1 (v1, wv1) (lookupFixed_mem hv1)
  obtain ⟨hu2_lt, hσu2⟩ := hm.1 (u2, wu2) (lookupFixed_mem hu2)
  obtain ⟨hv2_lt, hσv2⟩ := hm.1 (v2, wv2) (lookupFixed_mem hv2)
  obtain ⟨hu3_lt, hσu3⟩ := hm.1 (u3, wu3) (lookupFixed_mem hu3)
  obtain ⟨hv3_lt, hσv3⟩ := hm.1 (v3, wv3) (lookupFixed_mem hv3)
  obtain ⟨hu4_lt, hσu4⟩ := hm.1 (u4, wu4) (lookupFixed_mem hu4)
  obtain ⟨hv4_lt, hσv4⟩ := hm.1 (v4, wv4) (lookupFixed_mem hv4)
  let xf : Fin n := ⟨x, hx_lt⟩
  let yf : Fin n := ⟨y, hy_lt⟩
  refine ⟨xf, yf, fun heq => hxne (congrArg Fin.val heq), ?_, ?_⟩
  · intro i hi hri
    obtain ⟨m, rfl⟩ := heven
    rcases hi with rfl | rfl <;> rcases hri with h2 | h2 <;>
      (have hv := congrArg Fin.val h2; simp only [Fin.val_rev, xf, yf] at hv; omega)
  · let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
    have hsw_eq : ∀ (t : Fin n) (w : Nat), (σ t).val = w →
        ((σ * Equiv.swap xf yf) t).val = sw t.val w := by
      intro t w htw
      simp only [Equiv.Perm.mul_apply, sw]
      by_cases htx : t.val = x
      · have ht : t = xf := Fin.ext htx
        rw [if_pos (beq_iff_eq.mpr htx), ht, Equiv.swap_apply_left]
        exact hσy
      · rw [if_neg (by simp [htx])]
        by_cases hty : t.val = y
        · have ht : t = yf := Fin.ext hty
          rw [if_pos (beq_iff_eq.mpr hty), ht, Equiv.swap_apply_right]
          exact hσx
        · rw [if_neg (by simp [hty]),
            Equiv.swap_apply_of_ne_of_ne (fun e => htx (congrArg Fin.val e))
              (fun e => hty (congrArg Fin.val e))]
          exact htw
    have hmem_col : ∀ (u v wu wv : Nat) (hu_lt : u < n) (hv_lt : v < n),
        u < v → (σ ⟨u, hu_lt⟩).val = wu → (σ ⟨v, hv_lt⟩).val = wv →
        (sqDist u v (sw u wu) (sw v wv) : ℤ) ∈ colors n (σ * Equiv.swap xf yf) := by
      intro u v wu wv hu_lt hv_lt huv hsu hsv
      simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(⟨u, hu_lt⟩, ⟨v, hv_lt⟩), huv, ?_⟩
      rw [hsw_eq ⟨u, hu_lt⟩ wu hsu, hsw_eq ⟨v, hv_lt⟩ wv hsv]
      exact (sqDist_cast_eq u v (sw u wu) (sw v wv)).symm
    let d1 : ℤ := (sqDist u1 v1 (sw u1 wu1) (sw v1 wv1) : ℤ)
    let d2 : ℤ := (sqDist u2 v2 (sw u2 wu2) (sw v2 wv2) : ℤ)
    let d3 : ℤ := (sqDist u3 v3 (sw u3 wu3) (sw v3 wv3) : ℤ)
    let d4 : ℤ := (sqDist u4 v4 (sw u4 wu4) (sw v4 wv4) : ℤ)
    have hsub : ({d1, d2, d3, d4} : Finset ℤ) ⊆ colors n (σ * Equiv.swap xf yf) \ colors n σ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_sdiff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hmem_col u1 v1 wu1 wv1 hu1_lt hv1_lt hlt_u1v1 hσu1 hσv1, notInPossible_sound hm hn1⟩
      · exact ⟨hmem_col u2 v2 wu2 wv2 hu2_lt hv2_lt hlt_u2v2 hσu2 hσv2, notInPossible_sound hm hn2⟩
      · exact ⟨hmem_col u3 v3 wu3 wv3 hu3_lt hv3_lt hlt_u3v3 hσu3 hσv3, notInPossible_sound hm hn3⟩
      · exact ⟨hmem_col u4 v4 wu4 wv4 hu4_lt hv4_lt hlt_u4v4 hσu4 hσv4, notInPossible_sound hm hn4⟩
    have hcard_le := Finset.card_le_card hsub
    have hne12 : d1 ≠ d2 := by dsimp [d1, d2, sw]; omega
    have hne13 : d1 ≠ d3 := by dsimp [d1, d3, sw]; omega
    have hne14 : d1 ≠ d4 := by dsimp [d1, d4, sw]; omega
    have hne23 : d2 ≠ d3 := by dsimp [d2, d3, sw]; omega
    have hne24 : d2 ≠ d4 := by dsimp [d2, d4, sw]; omega
    have hne34 : d3 ≠ d4 := by dsimp [d3, d4, sw]; omega
    have hcard4 : ({d1, d2, d3, d4} : Finset ℤ).card = 4 := by
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
    omega

private lemma matches_step {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat}
    (hm : Matches n σ fixed fc fv) {c v : Nat} (hc : c < n) (hσc : (σ ⟨c, hc⟩).val = v) :
    Matches n σ ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed)
      (fc.filter (fun x => x != c && x != n - 1 - c))
      (fv.filter (fun x => x != v && x != n - 1 - v)) := by
  have hc2 : n - 1 - c < n := by omega
  have hσc2 : (σ ⟨n - 1 - c, hc2⟩).val = n - 1 - v := by
    have hrev : (⟨c, hc⟩ : Fin n).rev = ⟨n - 1 - c, hc2⟩ := by ext; simp [Fin.val_rev]; omega
    rw [← hrev, hsym ⟨c, hc⟩, hσc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hc, hσc⟩
    · rcases List.mem_cons.mp hp' with rfl | hpf
      · exact ⟨hc2, hσc2⟩
      · exact hm.1 p hpf
  · intro i
    by_cases h1 : i.val = c
    · exact Or.inl ⟨(c, v), List.mem_cons.mpr (Or.inl rfl), h1.symm⟩
    · by_cases h2 : i.val = n - 1 - c
      · exact Or.inl ⟨(n - 1 - c, n - 1 - v), List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h2.symm⟩
      · rcases hm.2.1 i with ⟨p, hpf, hpi⟩ | hifc
        · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpf), hpi⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hifc, by simp [h1, h2]⟩)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.1 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := σ.injective (Fin.ext (heq.trans hσc.symm))
      exact hi.2.1 (congrArg Fin.val this)
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := σ.injective (Fin.ext (heq.trans hσc2.symm))
      exact hi.2.2 (congrArg Fin.val this)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.2 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := Fin.ext heq
      exact hi.2.1 (by rw [this, hσc])
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := Fin.ext heq
      exact hi.2.2 (by rw [this, hσc2])

mutual
  private lemma checkCert_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (fixed : List (Nat × Nat)) (fc fv : List Nat) (cert : Cert)
      (hm : Matches n σ fixed fc fv)
      (hcheck : checkCert n v0 fixed fc fv cert = true) :
      HasGoodSwap n σ := by
    cases cert with
    | L x y u1 v1 u2 v2 u3 v3 u4 v4 =>
      exact checkLeaf_sound heven hm hcheck
    | C c ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hc, ⟨x, hmem_fc, hxc⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hxc] at hmem_fc
      let v := (σ ⟨c, hc⟩).val
      have hv_mem : v ∈ fv := hm.2.2.1 ⟨c, hc⟩ hmem_fc
      have hnot_d4 : ¬ (c < v0 ∧ (v = 0 ∨ v = n - 1)) := by
        rintro ⟨hcv0, hv0 | hvn⟩
        · have heq : σ⁻¹ ⟨0, by omega⟩ = ⟨c, hc⟩ := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ ⟨c, hc⟩
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = c := congrArg Fin.val heq
          omega
        · have hrev0 : (σ (⟨c, hc⟩ : Fin n).rev).val = 0 := by
            have h1 := hsym ⟨c, hc⟩
            change (σ (⟨c, hc⟩ : Fin n).rev).val = n - 1 - v at h1
            omega
          have heq : σ⁻¹ ⟨0, by omega⟩ = (⟨c, hc⟩ : Fin n).rev := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ (⟨c, hc⟩ : Fin n).rev
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hrev0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = n - 1 - c := by
            simp only [heq, Fin.val_rev, Fin.val_mk]; omega
          omega
      have hkey : ch.hasKey v = true := (hall v hv_mem).resolve_left hnot_d4
      exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv ch hm hch hkey rfl
    | V v ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hv, ⟨y, hmem_fv, hyv⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hyv] at hmem_fv
      let cf := σ⁻¹ ⟨v, hv⟩
      have hσcf : (σ cf).val = v := by simp [cf]
      have hcfc : cf.val ∈ fc := hm.2.2.2 cf (by rw [hσcf]; exact hmem_fv)
      have hnot_d4 : ¬ (v = 0 ∧ (cf.val < v0 ∨ n - 1 - v0 < cf.val)) := by
        rintro ⟨hv0, hbad⟩
        have hcf0 : cf = σ⁻¹ ⟨0, by omega⟩ := by
          dsimp [cf]; congr 1; exact Fin.ext hv0
        rw [hcf0] at hbad
        omega
      have hkey : ch.hasKey cf.val = true := (hall cf.val hcfc).resolve_left hnot_d4
      exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv ch hm hch cf.isLt hkey hσcf

  private lemma checkColList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkColList n v0 c fixed fc fv ch = true)
      {hc : c < n} {v : Nat} (hkey : ch.hasKey v = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons v' sub tail =>
      simp only [checkColList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv tail
          hm hch.2 htail hσc

  private lemma checkValList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkValList n v0 v fixed fc fv ch = true)
      {c : Nat} (hc : c < n) (hkey : ch.hasKey c = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons c' sub tail =>
      simp only [checkValList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv tail
          hm hch.2 hc htail hσc
end

private lemma matches_init {n v0 : Nat} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) (h0 : (σ ⟨0, by omega⟩).val = v0) :
    Matches n σ [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) := by
  have hm0 : Matches n σ [] (List.range n) (List.range n) := by
    refine ⟨fun _ h => by simp at h, fun i => Or.inr (List.mem_range.mpr i.isLt),
      fun i _ => List.mem_range.mpr (σ i).isLt, fun i _ => List.mem_range.mpr i.isLt⟩
  simpa using matches_step hsym hm0 (c := 0) (v := v0) (by omega) h0

private lemma solve_v0 (n v0 : Nat) (heven : Even n) (hn : 2 ≤ n) (cert : Cert)
    (hcert : checkCert n v0 [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) cert = true)
    (σ : Equiv.Perm (Fin n)) (hsym : CentralSym n σ)
    (h0 : (σ ⟨0, by omega⟩).val = v0)
    (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0) :
    HasGoodSwap n σ :=
  checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ cert (matches_init hn hsym h0) hcert

/-! ### Part 3: Pruned certificates for n = 6, 8, 10, 12 -/

private def cert_6_0 : Cert :=
  .C 1 (.cons 1 (.C 2 (.cons 2 (.L 0 1 0 2 0 3 0 4 0 5) (.cons 3 (.L 0 1 0 2 1 2 0 4 0 5) .nil))) (.cons 2
  (.L 0 1 0 4 1 4 0 5 1 5) (.cons 3 (.L 0 1 1 4 0 4 0 5 1 5) (.cons 4 (.L 0 1 1 4 0 4 0 5 1 5) .nil))))

private lemma check_6_0 : checkCert 6 0 [(0, 0), (5, 5)]
    ((List.range 6).filter (fun x => x != 0 && x != 5))
    ((List.range 6).filter (fun x => x != 0 && x != 5)) cert_6_0 = true := rfl

private def cert_6_1 : Cert :=
  .V 0 (.cons 1 (.C 2 (.cons 2 (.L 0 1 0 2 0 3 1 4 0 4) (.cons 3 (.L 0 1 1 2 0 2 1 4 0 4) .nil))) (.cons 2
  (.C 1 (.cons 2 (.L 0 1 0 2 0 4 0 3 0 5) (.cons 3 (.L 0 4 0 1 1 4 0 3 0 5) .nil))) (.cons 3 (.C 1 (.cons
  2 (.L 0 1 0 2 1 2 1 5 0 5) (.cons 3 (.L 0 3 3 4 1 3 0 2 0 5) .nil))) (.cons 4 (.C 2 (.cons 2 (.L 0 4 0 3
  1 4 0 1 0 5) (.cons 3 (.L 0 1 0 3 1 5 0 5 0 4) .nil))) .nil))))

private lemma check_6_1 : checkCert 6 1 [(0, 1), (5, 4)]
    ((List.range 6).filter (fun x => x != 0 && x != 5))
    ((List.range 6).filter (fun x => x != 1 && x != 4)) cert_6_1 = true := rfl

private def cert_6_2 : Cert :=
  .V 0 (.cons 2 (.C 1 (.cons 1 (.L 0 1 1 3 1 5 0 3 0 5) (.cons 4 (.L 0 1 0 3 1 3 0 2 0 4) .nil))) (.cons 3
  (.C 1 (.cons 1 (.L 0 1 1 3 1 2 0 4 0 5) (.cons 4 (.L 0 2 2 5 0 5 0 4 0 3) .nil))) .nil))

private lemma check_6_2 : checkCert 6 2 [(0, 2), (5, 3)]
    ((List.range 6).filter (fun x => x != 0 && x != 5))
    ((List.range 6).filter (fun x => x != 2 && x != 3)) cert_6_2 = true := rfl

private lemma solve_6 (σ : Equiv.Perm (Fin 6))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 6 σ := by
  apply wlog_d4 (by omega) ⟨3, rfl⟩ σ hsym
  intro τ hsym hlt hd1 hd2
  have hcases : (τ ⟨0, by omega⟩).val = 0 ∨ (τ ⟨0, by omega⟩).val = 1 ∨ (τ ⟨0, by omega⟩).val = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · exact solve_v0 6 0 ⟨3, rfl⟩ (by omega) cert_6_0 check_6_0 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 6 1 ⟨3, rfl⟩ (by omega) cert_6_1 check_6_1 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 6 2 ⟨3, rfl⟩ (by omega) cert_6_2 check_6_2 τ hsym h0 ⟨by omega, by omega⟩

private def cert_8_0 : Cert :=
  .C 1 (.cons 1 (.C 2 (.cons 2 (.C 3 (.cons 3 (.L 0 1 0 4 0 5 0 6 0 7) (.cons 4 (.L 0 1 1 3 0 5 0 6 0 7) .nil)))
  (.cons 3 (.L 0 2 0 6 2 6 0 7 2 7) (.cons 4 (.L 0 1 1 2 0 5 0 6 0 7) (.cons 5 (.L 0 1 0 2 1 2 0 6 0 7) .nil)))))
  (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 6 1 5 0 7 1 7) (.cons 3 (.L 0 1 1 4 1 6 0 7 1 7) (.cons 4 (.L 0 1 1 3
  1 6 0 7 1 7) (.cons 5 (.L 0 1 0 6 1 6 0 7 1 7) .nil))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 2 5 0 5 2 7 0 7)
  (.cons 3 (.L 0 1 1 6 1 4 0 7 1 7) (.cons 4 (.L 0 1 1 3 1 6 0 7 1 7) (.cons 5 (.L 0 1 0 5 1 2 0 7 1 7) .nil)))))
  (.cons 4 (.V 1 (.cons 2 (.L 0 1 0 6 1 5 0 7 1 7) (.cons 3 (.L 0 1 1 6 0 6 0 7 1 7) (.cons 4 (.L 0 1 0 6
  1 3 0 7 1 7) (.cons 5 (.L 0 5 0 2 1 5 5 7 0 7) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 6 1 5 0 7 1 7)
  (.cons 3 (.L 0 1 1 6 1 4 0 7 1 7) (.cons 4 (.L 0 1 1 6 0 4 0 7 1 7) (.cons 5 (.L 0 1 0 5 0 6 0 7 1 7) .nil)))))
  (.cons 6 (.C 2 (.cons 2 (.L 0 1 0 5 1 5 0 6 1 7) (.cons 3 (.L 0 1 0 5 1 5 0 6 1 7) (.cons 4 (.L 0 1 1 2
  1 6 0 6 1 7) (.cons 5 (.L 0 1 1 2 0 5 0 6 1 7) .nil))))) .nil))))))

private lemma check_8_0 : checkCert 8 0 [(0, 0), (7, 7)]
    ((List.range 8).filter (fun x => x != 0 && x != 7))
    ((List.range 8).filter (fun x => x != 0 && x != 7)) cert_8_0 = true := rfl

private def cert_8_1 : Cert :=
  .V 0 (.cons 1 (.C 2 (.cons 2 (.L 0 1 1 5 0 5 1 6 0 6) (.cons 3 (.L 0 2 0 5 2 7 0 6 0 7) (.cons 4 (.L 0 2
  0 6 2 7 2 6 0 7) (.cons 5 (.L 0 1 1 2 0 2 1 6 0 6) .nil))))) (.cons 2 (.C 1 (.cons 2 (.L 0 2 2 6 2 5 2 7
  0 7) (.cons 3 (.L 0 1 1 6 0 6 0 5 1 5) (.cons 4 (.L 0 1 0 5 0 6 1 5 0 7) (.cons 5 (.L 0 1 0 2 0 6 0 7 1
  5) .nil))))) (.cons 3 (.C 1 (.cons 2 (.L 0 1 0 4 1 4 1 7 0 7) (.cons 3 (.L 0 1 1 6 0 6 0 7 1 7) (.cons 4
  (.L 0 1 0 6 1 4 0 7 1 7) (.cons 5 (.L 0 3 0 6 3 7 0 4 0 7) .nil))))) (.cons 4 (.C 1 (.cons 2 (.L 0 1 1 3
  1 6 1 7 0 7) (.cons 3 (.L 0 1 0 6 1 3 0 7 1 7) (.cons 4 (.L 0 1 0 4 0 6 0 7 1 7) (.cons 5 (.L 0 1 1 6 1
  3 0 4 1 7) .nil))))) (.cons 5 (.C 1 (.cons 2 (.L 0 1 1 6 0 6 1 7 0 7) (.cons 3 (.L 0 1 0 2 0 5 1 2 1 7)
  (.cons 4 (.L 0 1 1 2 0 5 0 7 1 7) (.cons 5 (.L 0 5 1 5 2 5 0 2 0 7) .nil))))) (.cons 6 (.C 2 (.cons 2 (.L
  0 1 1 5 0 7 1 7 0 6) (.cons 3 (.L 0 1 1 6 0 7 1 7 0 6) (.cons 4 (.L 0 1 0 5 0 7 1 7 0 6) (.cons 5 (.L 0
  1 1 2 0 5 1 7 0 6) .nil))))) .nil))))))

private lemma check_8_1 : checkCert 8 1 [(0, 1), (7, 6)]
    ((List.range 8).filter (fun x => x != 0 && x != 7))
    ((List.range 8).filter (fun x => x != 1 && x != 6)) cert_8_1 = true := rfl

private def cert_8_2 : Cert :=
  .V 0 (.cons 2 (.C 1 (.cons 1 (.L 0 1 1 5 1 7 0 5 0 7) (.cons 3 (.L 0 1 1 6 0 5 1 7 0 7) (.cons 4 (.L 0 1
  0 2 0 5 1 5 1 7) (.cons 6 (.L 0 1 0 2 1 5 1 7 0 6) .nil))))) (.cons 3 (.C 1 (.cons 1 (.L 1 3 3 7 3 6 3 4
  1 6) (.cons 3 (.L 0 1 1 6 0 4 1 7 0 7) (.cons 4 (.L 0 3 0 1 0 6 0 4 0 7) (.cons 6 (.L 0 4 0 1 4 7 0 7 0
  6) .nil))))) (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 6 0 3 0 6 0 7) (.cons 3 (.L 0 1 1 4 1 3 1 7 0 7) (.cons 4
  (.L 0 1 0 3 1 3 0 4 1 7) (.cons 6 (.L 0 3 0 1 0 7 0 4 0 6) .nil))))) (.cons 5 (.C 1 (.cons 1 (.L 0 1 1 6
  1 7 0 6 0 7) (.cons 3 (.L 0 1 0 2 0 5 1 7 0 7) (.cons 4 (.L 0 1 1 5 0 5 1 7 0 7) (.cons 6 (.L 0 1 0 2 1
  2 1 7 0 5) .nil))))) .nil))))

private lemma check_8_2 : checkCert 8 2 [(0, 2), (7, 5)]
    ((List.range 8).filter (fun x => x != 0 && x != 7))
    ((List.range 8).filter (fun x => x != 2 && x != 5)) cert_8_2 = true := rfl

private def cert_8_3 : Cert :=
  .V 0 (.cons 3 (.C 1 (.cons 1 (.L 0 1 1 7 0 4 0 7 0 6) (.cons 2 (.L 0 1 1 4 0 4 0 6 0 7) (.cons 5 (.L 0 1
  0 4 1 4 1 6 0 6) (.cons 6 (.L 0 1 1 7 0 3 0 7 0 6) .nil))))) (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 6 1 7 0 7
  0 6) (.cons 2 (.L 0 1 1 4 1 3 0 6 0 7) (.cons 5 (.L 0 1 1 3 1 6 0 4 0 6) (.cons 6 (.L 0 1 1 7 0 4 0 7 0
  6) .nil))))) .nil))

private lemma check_8_3 : checkCert 8 3 [(0, 3), (7, 4)]
    ((List.range 8).filter (fun x => x != 0 && x != 7))
    ((List.range 8).filter (fun x => x != 3 && x != 4)) cert_8_3 = true := rfl

private lemma solve_8 (σ : Equiv.Perm (Fin 8))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 8 σ := by
  apply wlog_d4 (by omega) ⟨4, rfl⟩ σ hsym
  intro τ hsym hlt hd1 hd2
  have hcases : (τ ⟨0, by omega⟩).val = 0 ∨ (τ ⟨0, by omega⟩).val = 1 ∨ (τ ⟨0, by omega⟩).val = 2 ∨ (τ ⟨0, by omega⟩).val = 3 := by omega
  rcases hcases with h0 | h0 | h0 | h0
  · exact solve_v0 8 0 ⟨4, rfl⟩ (by omega) cert_8_0 check_8_0 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 8 1 ⟨4, rfl⟩ (by omega) cert_8_1 check_8_1 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 8 2 ⟨4, rfl⟩ (by omega) cert_8_2 check_8_2 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 8 3 ⟨4, rfl⟩ (by omega) cert_8_3 check_8_3 τ hsym h0 ⟨by omega, by omega⟩

private def cert_10_0 : Cert :=
  .C 1 (.cons 1 (.C 2 (.cons 2 (.C 3 (.cons 3 (.L 0 1 0 6 0 7 0 8 0 9) (.cons 4 (.L 0 1 0 3 0 7 0 8 0 9) (.cons
  5 (.L 0 1 0 6 0 7 0 8 0 9) (.cons 6 (.L 0 1 1 3 0 7 0 8 0 9) .nil))))) (.cons 3 (.L 0 2 0 8 2 8 0 9 2 9)
  (.cons 4 (.L 0 2 0 8 2 8 0 9 2 9) (.cons 5 (.L 0 2 0 8 0 9 2 8 2 9) (.cons 6 (.L 0 1 1 2 0 7 0 8 0 9) (.cons
  7 (.L 0 2 0 7 0 9 2 8 2 9) .nil))))))) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 8 1 7 0 9 1 9) (.cons 3 (.L 0 1
  1 6 1 8 0 9 1 9) (.cons 4 (.L 0 1 1 5 1 8 0 9 1 9) (.cons 5 (.L 0 1 0 8 1 8 0 9 1 9) (.cons 6 (.L 0 1 0
  8 1 8 0 9 1 9) (.cons 7 (.L 0 1 0 8 1 8 0 9 1 9) .nil))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 2 7 0 7 2 9
  0 9) (.cons 3 (.L 0 1 1 8 1 6 0 9 1 9) (.cons 4 (.L 0 1 0 8 1 5 0 9 1 9) (.cons 5 (.C 2 (.cons 2 (.L 0 1
  1 4 1 7 0 9 1 9) (.cons 4 (.L 0 1 1 7 1 4 0 9 1 9) (.cons 5 (.L 0 1 1 7 1 4 0 9 1 9) (.cons 7 (.L 0 1 1
  4 1 8 0 9 1 9) .nil))))) (.cons 6 (.L 0 1 1 3 1 8 0 9 1 9) (.cons 7 (.L 0 1 0 7 0 8 0 9 1 9) .nil)))))))
  (.cons 4 (.V 1 (.cons 2 (.L 0 2 0 8 0 7 2 9 0 9) (.cons 3 (.L 0 3 3 6 0 8 3 9 0 9) (.cons 4 (.L 0 1 1 8
  1 5 0 9 1 9) (.cons 5 (.L 0 1 1 4 1 8 0 9 1 9) (.cons 6 (.C 2 (.cons 2 (.L 0 1 1 8 1 7 0 9 1 9) (.cons 3
  (.L 0 1 1 3 1 7 0 9 1 9) (.cons 6 (.L 0 1 0 6 1 3 0 9 1 9) (.cons 7 (.L 0 1 1 3 1 8 0 9 1 9) .nil))))) (.cons
  7 (.L 0 2 0 8 0 9 0 7 2 9) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 2 2 7 0 7 2 9 0 9) (.cons 3 (.C 2 (.cons
  2 (.L 0 1 1 7 1 6 0 9 1 9) (.cons 3 (.L 0 1 1 7 1 6 0 9 1 9) (.cons 6 (.L 0 1 0 7 1 6 0 9 1 9) (.cons 7
  (.L 0 1 0 8 1 6 0 9 1 9) .nil))))) (.cons 4 (.L 0 4 0 8 0 5 4 9 0 9) (.cons 5 (.L 0 1 0 8 1 4 0 9 1 9) (.cons
  6 (.C 2 (.cons 2 (.L 0 1 1 3 1 7 0 9 1 9) (.cons 3 (.L 0 1 1 3 1 7 0 9 1 9) (.cons 6 (.L 0 1 0 7 1 3 0 9
  1 9) (.cons 7 (.L 0 1 0 8 1 3 0 9 1 9) .nil))))) (.cons 7 (.L 0 7 0 2 0 8 2 7 0 9) .nil))))))) (.cons 6
  (.V 1 (.cons 2 (.L 0 1 0 7 0 9 1 7 1 9) (.cons 3 (.L 0 3 0 8 0 6 3 9 0 9) (.cons 4 (.C 2 (.cons 2 (.L 0
  1 1 5 1 7 0 9 1 9) (.cons 4 (.L 0 1 1 7 1 5 0 9 1 9) (.cons 5 (.L 0 1 0 7 1 5 0 9 1 9) (.cons 7 (.L 0 1
  0 7 1 5 0 9 1 9) .nil))))) (.cons 5 (.C 2 (.cons 2 (.L 0 2 0 8 2 4 0 7 0 9) (.cons 4 (.L 0 1 1 2 1 7 0 9
  1 9) (.cons 5 (.L 0 1 1 7 0 7 0 9 1 9) (.cons 7 (.L 0 1 1 7 0 7 0 9 1 9) .nil))))) (.cons 6 (.L 0 1 0 6
  1 3 0 9 1 9) (.cons 7 (.L 0 2 0 9 0 8 0 7 2 9) .nil))))))) (.cons 7 (.V 1 (.cons 2 (.L 0 1 0 9 0 8 1 7 1
  9) (.cons 3 (.L 0 3 1 3 3 6 3 9 0 9) (.cons 4 (.L 0 8 5 8 8 9 1 8 0 9) (.cons 5 (.L 0 1 1 8 1 4 0 8 1 9)
  (.cons 6 (.L 0 1 1 8 0 6 0 8 1 9) (.cons 7 (.L 0 1 1 2 0 7 0 8 1 9) .nil))))))) (.cons 8 (.C 2 (.cons 2
  (.L 0 1 0 9 1 7 0 8 1 9) (.cons 3 (.L 0 1 1 7 0 9 0 8 1 9) (.cons 4 (.L 0 2 2 8 0 8 0 9 2 9) (.cons 5 (.L
  0 2 2 8 0 8 0 9 2 9) (.cons 6 (.L 0 1 1 2 0 9 0 8 1 9) (.cons 7 (.L 0 1 0 9 0 7 0 8 1 9) .nil))))))) .nil))))))))

private lemma check_10_0 : checkCert 10 0 [(0, 0), (9, 9)]
    ((List.range 10).filter (fun x => x != 0 && x != 9))
    ((List.range 10).filter (fun x => x != 0 && x != 9)) cert_10_0 = true := rfl

private def cert_10_1 : Cert :=
  .V 0 (.cons 1 (.C 2 (.cons 2 (.L 0 1 1 7 0 7 1 8 0 8) (.cons 3 (.L 1 2 1 8 1 9 2 9 2 8) (.cons 4 (.L 0 2
  0 8 0 9 2 9 2 8) (.cons 5 (.L 0 2 0 8 0 9 2 9 2 8) (.cons 6 (.L 0 2 0 8 0 9 2 9 2 8) (.cons 7 (.L 0 1 1
  2 0 2 1 8 0 8) .nil))))))) (.cons 2 (.C 1 (.cons 2 (.L 0 2 2 8 2 7 2 9 0 9) (.cons 3 (.L 0 1 0 8 1 8 0 7
  1 7) (.cons 4 (.V 2 (.cons 3 (.L 0 2 0 6 2 7 2 9 0 9) (.cons 4 (.L 0 1 0 8 0 7 0 9 1 7) (.cons 5 (.L 0 1
  0 8 0 7 0 9 1 7) (.cons 6 (.L 0 1 0 8 0 7 0 9 1 7) .nil))))) (.cons 5 (.L 0 2 0 8 2 7 2 9 0 9) (.cons 6
  (.L 0 1 0 2 0 8 0 9 1 7) (.cons 7 (.L 0 1 0 2 0 9 0 8 1 7) .nil))))))) (.cons 3 (.C 1 (.cons 2 (.L 0 1 0
  6 1 6 1 9 0 9) (.cons 3 (.L 0 1 0 8 1 8 0 9 1 9) (.cons 4 (.L 0 3 3 6 0 8 0 6 0 9) (.cons 5 (.C 2 (.cons
  2 (.L 0 1 1 8 1 7 1 6 1 9) (.cons 3 (.L 0 1 1 8 0 8 1 6 1 9) (.cons 6 (.L 0 1 1 8 0 8 1 6 1 9) (.cons 7
  (.L 0 1 0 7 0 8 1 6 1 9) .nil))))) (.cons 6 (.L 0 1 0 3 0 8 1 6 1 9) (.cons 7 (.L 0 3 3 6 3 9 0 6 0 9) .nil)))))))
  (.cons 4 (.C 1 (.cons 2 (.L 0 1 1 5 1 8 1 9 0 9) (.cons 3 (.L 0 1 1 8 1 5 0 9 1 9) (.cons 4 (.C 2 (.cons
  2 (.L 0 1 0 8 1 7 0 9 1 9) (.cons 3 (.L 0 1 1 7 0 8 0 9 1 9) (.cons 6 (.L 0 1 1 2 0 8 0 9 1 9) (.cons 7
  (.L 0 2 0 8 2 5 0 7 2 9) .nil))))) (.cons 5 (.L 0 1 0 8 1 5 0 9 1 9) (.cons 6 (.L 0 4 0 8 4 9 0 5 0 9) (.cons
  7 (.L 0 4 0 1 0 8 0 5 0 9) .nil))))))) (.cons 5 (.C 1 (.cons 2 (.L 0 1 1 8 0 8 1 9 0 9) (.cons 3 (.L 0 1
  1 4 1 8 0 9 1 9) (.cons 4 (.L 0 1 0 8 1 4 0 9 1 9) (.cons 5 (.C 2 (.cons 2 (.L 0 1 0 8 1 7 0 9 1 9) (.cons
  3 (.L 0 1 1 7 0 8 0 9 1 9) (.cons 6 (.L 0 1 1 8 0 8 0 9 1 9) (.cons 7 (.L 0 2 0 4 2 4 0 5 2 9) .nil)))))
  (.cons 6 (.C 2 (.cons 2 (.L 0 1 0 5 1 7 1 4 1 9) (.cons 4 (.L 0 1 0 5 1 4 0 9 1 9) (.cons 5 (.L 0 1 0 5
  1 4 0 9 1 9) (.cons 7 (.L 0 1 0 7 1 4 0 9 1 9) .nil))))) (.cons 7 (.L 0 1 1 8 1 4 0 8 1 9) .nil))))))) (.cons
  6 (.C 1 (.cons 2 (.L 0 1 1 8 0 8 1 9 0 9) (.cons 3 (.L 0 1 1 3 1 8 0 9 1 9) (.cons 4 (.C 2 (.cons 2 (.L
  0 1 1 3 1 7 0 9 1 9) (.cons 3 (.L 0 1 0 8 1 3 0 9 1 9) (.cons 6 (.L 0 1 0 8 1 3 0 9 1 9) (.cons 7 (.L 0
  1 0 7 1 3 0 9 1 9) .nil))))) (.cons 5 (.C 2 (.cons 2 (.L 0 1 0 8 1 3 1 7 1 9) (.cons 3 (.L 0 1 1 8 0 8 1
  3 1 9) (.cons 6 (.L 0 1 1 8 0 8 1 3 1 9) (.cons 7 (.L 0 1 0 7 0 6 1 3 1 9) .nil))))) (.cons 6 (.L 0 8 0
  3 1 8 3 8 0 9) (.cons 7 (.L 0 1 0 9 0 6 0 8 1 9) .nil))))))) (.cons 7 (.C 1 (.cons 2 (.L 0 1 1 8 0 8 1 9
  0 9) (.cons 3 (.L 0 1 0 2 0 8 1 8 1 9) (.cons 4 (.V 2 (.cons 3 (.L 0 1 1 6 1 2 0 9 1 9) (.cons 4 (.L 0 2
  2 5 0 4 0 9 2 9) (.cons 5 (.L 0 1 1 4 1 2 0 9 1 9) (.cons 6 (.L 0 3 0 6 0 9 3 9 0 7) .nil))))) (.cons 5
  (.L 0 7 0 8 0 2 2 7 0 9) (.cons 6 (.L 0 2 2 8 0 9 2 9 0 8) (.cons 7 (.L 0 1 0 9 0 8 0 7 1 9) .nil)))))))
  (.cons 8 (.C 2 (.cons 2 (.L 0 1 1 7 0 9 1 9 0 8) (.cons 3 (.L 0 1 0 2 0 9 1 9 0 8) (.cons 4 (.V 2 (.cons
  3 (.L 0 1 1 6 0 9 1 9 0 8) (.cons 4 (.L 0 1 1 8 0 9 1 9 0 8) (.cons 5 (.L 0 1 0 5 0 9 1 9 0 8) (.cons 6
  (.L 0 1 0 9 0 6 1 9 0 8) .nil))))) (.cons 5 (.V 2 (.cons 3 (.L 0 1 0 7 0 9 1 9 0 8) (.cons 4 (.L 0 1 0 7
  0 9 1 9 0 8) (.cons 5 (.L 0 1 0 5 0 9 1 9 0 8) (.cons 6 (.L 0 1 0 9 0 6 1 9 0 8) .nil))))) (.cons 6 (.L
  0 1 0 9 0 7 1 9 0 8) (.cons 7 (.L 0 1 0 9 0 7 1 9 0 8) .nil))))))) .nil))))))))

private lemma check_10_1 : checkCert 10 1 [(0, 1), (9, 8)]
    ((List.range 10).filter (fun x => x != 0 && x != 9))
    ((List.range 10).filter (fun x => x != 1 && x != 8)) cert_10_1 = true := rfl

private def cert_10_2 : Cert :=
  .V 0 (.cons 2 (.C 1 (.cons 1 (.L 0 1 1 7 1 9 0 7 0 9) (.cons 3 (.V 1 (.cons 3 (.L 0 1 0 8 0 7 1 9 0 9) (.cons
  4 (.L 0 1 1 8 0 7 1 9 0 9) (.cons 5 (.L 0 1 0 8 0 7 1 9 0 9) (.cons 6 (.L 0 1 0 8 0 7 1 9 0 9) .nil)))))
  (.cons 4 (.L 0 1 0 7 1 7 1 9 0 9) (.cons 5 (.V 1 (.cons 3 (.L 0 1 1 6 0 7 1 7 1 9) (.cons 4 (.L 0 1 1 8
  0 7 1 7 1 9) (.cons 5 (.L 0 1 1 8 0 7 1 7 1 9) (.cons 6 (.L 0 2 0 3 2 7 0 8 0 7) .nil))))) (.cons 6 (.V
  1 (.cons 3 (.L 0 1 0 8 0 9 1 7 1 9) (.cons 4 (.L 0 1 1 5 0 9 1 7 1 9) (.cons 5 (.L 0 1 0 8 0 9 1 7 1 9)
  (.cons 6 (.L 0 1 0 8 0 9 1 7 1 9) .nil))))) (.cons 8 (.L 0 1 0 9 1 7 1 9 0 8) .nil))))))) (.cons 3 (.C 1
  (.cons 1 (.L 1 3 3 9 3 6 3 8 1 8) (.cons 3 (.L 0 1 0 6 0 8 1 9 0 9) (.cons 4 (.V 1 (.cons 2 (.L 0 1 0 6
  0 7 1 7 1 9) (.cons 4 (.L 0 1 0 5 1 8 1 6 1 9) (.cons 5 (.L 0 1 1 8 0 6 1 6 1 9) (.cons 7 (.L 0 1 0 3 0
  7 0 6 1 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 7 0 8 1 7 1 9) (.cons 4 (.L 0 1 0 4 1 8 1 6 1 9)
  (.cons 5 (.L 0 1 1 4 1 8 1 6 1 9) (.cons 7 (.L 0 2 0 3 0 8 0 9 0 7) .nil))))) (.cons 6 (.L 0 1 0 3 0 8 0
  9 1 9) (.cons 8 (.L 0 1 1 6 0 9 1 9 0 8) .nil))))))) (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 8 0 5 0 8 0 9) (.cons
  3 (.V 1 (.cons 2 (.L 0 1 1 5 1 7 1 9 0 9) (.cons 3 (.L 0 1 1 5 0 8 1 9 0 9) (.cons 6 (.L 0 1 0 5 0 8 1 9
  0 9) (.cons 7 (.L 0 1 1 5 0 8 1 9 0 9) .nil))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 5 1 7 1 9 0 9) (.cons
  3 (.L 0 1 0 6 1 6 1 9 0 9) (.cons 6 (.L 0 3 3 5 3 9 0 4 0 6) (.cons 7 (.L 0 1 0 7 1 5 1 9 0 9) .nil)))))
  (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 7 1 5 1 7 1 9) (.cons 3 (.L 0 1 1 8 1 6 0 9 1 9) (.cons 6 (.L 0 1 0 6
  1 8 0 9 1 9) (.cons 7 (.L 0 1 1 8 1 5 0 9 1 9) .nil))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 4 0 7 1 7 1 9)
  (.cons 3 (.L 0 1 0 4 1 6 0 8 1 9) (.cons 6 (.L 0 1 0 4 0 6 0 8 1 9) (.cons 7 (.L 0 1 1 2 0 4 0 8 1 9) .nil)))))
  (.cons 8 (.C 2 (.cons 3 (.L 0 1 0 7 0 4 1 9 0 8) (.cons 4 (.L 0 5 5 9 0 9 0 4 0 8) (.cons 5 (.L 0 2 0 4
  2 5 0 8 0 9) (.cons 6 (.L 0 1 0 2 0 4 1 9 0 8) .nil))))) .nil))))))) (.cons 5 (.C 1 (.cons 1 (.L 0 1 1 8
  1 9 0 8 0 9) (.cons 3 (.V 1 (.cons 2 (.L 0 1 1 7 0 8 1 9 0 9) (.cons 3 (.L 0 1 0 6 0 8 1 9 0 9) (.cons 6
  (.L 0 1 0 4 0 8 1 9 0 9) (.cons 7 (.L 0 1 0 4 0 7 1 9 0 9) .nil))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 4
  1 7 1 9 0 9) (.cons 3 (.L 0 1 0 6 1 6 1 9 0 9) (.cons 6 (.L 0 3 0 1 3 9 0 6 0 5) (.cons 7 (.L 0 5 0 2 0
  8 0 4 0 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 1 8 1 4 1 7 1 9) (.cons 3 (.L 0 1 1 8 1 6 0 9 1 9)
  (.cons 6 (.L 0 1 0 6 1 8 0 9 1 9) (.cons 7 (.L 0 1 1 8 1 4 0 9 1 9) .nil))))) (.cons 6 (.V 1 (.cons 2 (.L
  0 1 0 5 1 7 0 8 1 9) (.cons 3 (.L 0 1 1 8 0 5 0 8 1 9) (.cons 6 (.L 0 5 5 9 0 3 0 4 0 9) (.cons 7 (.L 0
  2 2 8 2 4 0 5 0 7) .nil))))) (.cons 8 (.C 2 (.cons 3 (.L 0 1 0 7 1 4 0 5 0 8) (.cons 4 (.L 0 2 2 4 0 8 2
  9 0 9) (.cons 5 (.L 0 4 1 4 0 7 0 9 0 8) (.cons 6 (.L 0 1 1 4 0 7 0 5 0 8) .nil))))) .nil))))))) (.cons
  6 (.C 1 (.cons 1 (.L 0 1 1 8 1 9 0 8 0 9) (.cons 3 (.L 0 1 0 3 0 8 1 9 0 9) (.cons 4 (.V 1 (.cons 2 (.L
  0 1 1 2 1 3 1 7 1 9) (.cons 4 (.L 0 3 0 1 0 4 0 9 0 6) (.cons 5 (.L 0 1 0 4 1 4 1 3 1 9) (.cons 7 (.L 0
  1 0 6 1 3 0 8 1 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 1 3 0 6 1 7 1 9) (.cons 4 (.L 0 1 0 4 1 3 0
  9 1 9) (.cons 5 (.L 0 1 1 3 0 6 0 9 1 9) (.cons 7 (.L 0 1 0 6 0 7 0 9 1 9) .nil))))) (.cons 6 (.L 0 1 0
  6 0 8 0 9 1 9) (.cons 8 (.L 0 8 0 3 3 8 1 8 0 9) .nil))))))) (.cons 7 (.C 1 (.cons 1 (.L 0 1 1 8 1 9 0 8
  0 9) (.cons 3 (.L 0 7 2 7 0 2 0 8 0 9) (.cons 4 (.L 0 7 2 7 0 2 0 8 0 9) (.cons 5 (.L 0 2 2 9 0 9 0 8 0
  7) (.cons 6 (.L 0 2 2 9 0 9 0 8 0 7) (.cons 8 (.L 0 2 2 9 0 9 0 8 0 7) .nil))))))) .nil))))))

private lemma check_10_2 : checkCert 10 2 [(0, 2), (9, 7)]
    ((List.range 10).filter (fun x => x != 0 && x != 9))
    ((List.range 10).filter (fun x => x != 2 && x != 7)) cert_10_2 = true := rfl

private def cert_10_3 : Cert :=
  .V 0 (.cons 3 (.C 1 (.cons 1 (.L 0 1 1 8 0 6 0 9 0 8) (.cons 2 (.L 0 1 1 9 0 6 0 8 0 9) (.cons 4 (.V 1 (.cons
  2 (.L 0 1 0 6 0 7 1 9 0 9) (.cons 4 (.L 0 1 1 8 0 6 1 9 0 9) (.cons 5 (.L 0 1 1 8 0 6 1 9 0 9) (.cons 7
  (.L 0 1 0 7 0 6 1 9 0 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 7 1 6 1 9 0 9) (.cons 4 (.L 0 1 0 6
  1 6 1 9 0 9) (.cons 5 (.L 0 1 0 6 1 6 1 9 0 9) (.cons 7 (.L 0 1 0 3 1 6 1 9 0 9) .nil))))) (.cons 7 (.L
  0 1 1 6 1 9 0 9 0 8) (.cons 8 (.L 0 1 1 6 0 3 0 9 0 8) .nil))))))) (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 9 1
  8 0 9 0 8) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 5 0 7 0 8 0 9) (.cons 3 (.L 0 1 0 6 1 9 0 8 0 9) (.cons 6 (.L
  0 1 1 5 1 9 0 8 0 9) (.cons 7 (.L 0 1 1 5 1 9 0 8 0 9) .nil))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 4 0 4
  0 7 0 9) (.cons 3 (.L 0 1 0 3 0 4 1 9 0 9) (.cons 6 (.L 0 1 1 3 0 4 1 9 0 9) (.cons 7 (.L 0 1 0 7 0 8 1
  9 0 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 1 4 0 2 0 4 0 7) (.cons 3 (.L 0 3 0 8 0 6 0 5 0 9) (.cons
  6 (.L 0 4 0 3 0 8 0 5 0 9) (.cons 7 (.L 0 1 1 2 1 7 0 4 1 9) .nil))))) (.cons 7 (.V 1 (.cons 2 (.L 0 1 1
  4 0 7 1 5 0 8) (.cons 3 (.L 0 1 0 6 1 5 1 9 0 8) (.cons 6 (.L 0 1 1 5 0 6 1 9 0 8) (.cons 7 (.L 0 1 1 5
  1 9 0 7 0 8) .nil))))) (.cons 8 (.C 2 (.cons 2 (.L 0 1 1 8 0 4 0 9 0 8) (.cons 4 (.L 0 1 0 7 0 4 0 9 0 8)
  (.cons 5 (.L 0 1 0 7 0 4 0 9 0 8) (.cons 7 (.L 0 1 1 5 0 4 0 7 0 8) .nil))))) .nil))))))) (.cons 5 (.C 1
  (.cons 1 (.L 0 1 1 8 0 4 0 9 0 8) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 9 0 7 0 8 0 9) (.cons 3 (.L 0 1 0 6
  1 9 0 8 0 9) (.cons 6 (.L 0 1 0 4 1 9 0 8 0 9) (.cons 7 (.L 0 1 0 7 0 4 0 8 0 9) .nil))))) (.cons 4 (.V
  1 (.cons 2 (.L 0 1 1 7 0 7 1 9 0 9) (.cons 3 (.L 0 1 0 3 1 5 1 9 0 9) (.cons 6 (.L 0 1 1 3 0 4 1 9 0 9)
  (.cons 7 (.L 0 1 0 4 0 7 0 8 0 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 4 0 7 1 7 1 9) (.cons 3 (.L
  0 3 0 8 0 4 0 6 0 9) (.cons 6 (.L 0 1 0 3 1 3 0 4 1 9) (.cons 7 (.L 0 1 1 2 0 4 1 7 1 4) .nil))))) (.cons
  7 (.V 1 (.cons 2 (.L 0 1 0 7 1 7 1 9 0 8) (.cons 3 (.L 0 3 0 1 0 4 0 6 0 9) (.cons 6 (.L 0 3 3 4 0 6 0 5
  0 8) (.cons 7 (.L 0 1 1 4 1 8 0 7 0 8) .nil))))) (.cons 8 (.L 0 1 1 9 0 9 0 5 0 8) .nil))))))) (.cons 6
  (.C 1 (.cons 1 (.L 0 1 0 3 1 8 0 9 0 8) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 9 0 7 0 8 0 9) (.cons 4 (.L 0
  1 0 5 1 9 0 8 0 9) (.cons 5 (.L 0 1 1 8 1 9 0 8 0 9) (.cons 7 (.L 0 1 1 8 1 9 0 8 0 9) .nil))))) (.cons
  4 (.V 1 (.cons 2 (.L 0 1 0 3 1 7 1 9 0 9) (.cons 4 (.L 0 1 0 6 1 8 1 9 0 9) (.cons 5 (.L 0 1 0 6 1 8 1 9
  0 9) (.cons 7 (.L 0 1 0 7 0 8 1 9 0 9) .nil))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 7 0 6 1 9 0 9) (.cons
  4 (.L 0 1 1 5 0 6 1 9 0 9) (.cons 5 (.L 0 1 1 4 0 6 1 9 0 9) (.cons 7 (.L 0 1 1 6 0 6 1 9 0 9) .nil)))))
  (.cons 7 (.L 0 1 1 9 0 9 0 6 0 8) (.cons 8 (.L 0 1 1 9 0 9 0 6 0 8) .nil))))))) .nil))))

private lemma check_10_3 : checkCert 10 3 [(0, 3), (9, 6)]
    ((List.range 10).filter (fun x => x != 0 && x != 9))
    ((List.range 10).filter (fun x => x != 3 && x != 6)) cert_10_3 = true := rfl

private def cert_10_4 : Cert :=
  .V 0 (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 8 0 5 0 9 0 8) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 8 0 7 0 8 0 9) (.cons
  3 (.L 0 1 1 4 0 6 0 8 0 9) (.cons 6 (.L 0 3 3 5 0 4 0 6 0 9) (.cons 7 (.L 0 1 1 4 1 7 0 8 0 9) .nil)))))
  (.cons 3 (.V 1 (.cons 2 (.L 0 4 4 7 0 8 0 5 0 7) (.cons 3 (.L 0 1 0 5 1 9 0 8 0 9) (.cons 6 (.L 0 1 1 5
  0 5 0 8 0 9) (.cons 7 (.L 0 1 0 5 1 9 0 8 0 9) .nil))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 8 0 5 0 9 0 7)
  (.cons 3 (.L 0 1 0 3 0 6 1 5 0 8) (.cons 6 (.L 0 1 0 5 1 5 0 6 0 8) (.cons 7 (.L 0 2 0 4 0 8 0 9 0 7) .nil)))))
  (.cons 7 (.V 1 (.cons 2 (.L 0 1 1 7 1 8 0 9 0 8) (.cons 3 (.L 0 1 0 5 0 4 0 9 0 8) (.cons 6 (.L 0 1 0 5
  0 6 0 9 0 8) (.cons 7 (.L 0 1 1 8 0 4 0 7 0 8) .nil))))) (.cons 8 (.L 0 1 1 9 0 4 0 9 0 8) .nil))))))) (.cons
  5 (.C 1 (.cons 1 (.L 1 5 4 5 1 9 1 4 1 8) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 7 0 7 0 8 0 9) (.cons 3 (.L
  0 1 1 5 0 6 0 8 0 9) (.cons 6 (.L 0 1 1 5 0 4 0 8 0 9) (.cons 7 (.L 0 1 0 7 0 4 0 8 0 9) .nil))))) (.cons
  3 (.V 1 (.cons 2 (.L 0 2 0 4 0 8 0 9 0 7) (.cons 3 (.L 0 1 1 4 0 6 0 8 0 9) (.cons 6 (.L 0 1 0 6 1 9 0 8
  0 9) (.cons 7 (.L 0 1 0 2 1 5 1 9 0 9) .nil))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 2 1 5 0 5 0 8) (.cons
  3 (.L 0 1 0 3 0 6 0 5 0 8) (.cons 6 (.L 0 1 1 5 1 4 0 5 0 8) (.cons 7 (.L 0 2 2 4 0 5 0 9 0 7) .nil)))))
  (.cons 7 (.V 1 (.cons 2 (.L 0 1 1 7 1 8 0 9 0 8) (.cons 3 (.L 0 3 3 8 0 4 0 6 0 9) (.cons 6 (.L 0 1 1 5
  0 6 0 9 0 8) (.cons 7 (.L 0 1 1 7 1 8 0 7 0 8) .nil))))) (.cons 8 (.L 0 1 1 9 0 5 0 9 0 8) .nil))))))) .nil))

private lemma check_10_4 : checkCert 10 4 [(0, 4), (9, 5)]
    ((List.range 10).filter (fun x => x != 0 && x != 9))
    ((List.range 10).filter (fun x => x != 4 && x != 5)) cert_10_4 = true := rfl

private lemma solve_10 (σ : Equiv.Perm (Fin 10))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 10 σ := by
  apply wlog_d4 (by omega) ⟨5, rfl⟩ σ hsym
  intro τ hsym hlt hd1 hd2
  have hcases : (τ ⟨0, by omega⟩).val = 0 ∨ (τ ⟨0, by omega⟩).val = 1 ∨ (τ ⟨0, by omega⟩).val = 2 ∨ (τ ⟨0, by omega⟩).val = 3 ∨ (τ ⟨0, by omega⟩).val = 4 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0
  · exact solve_v0 10 0 ⟨5, rfl⟩ (by omega) cert_10_0 check_10_0 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 10 1 ⟨5, rfl⟩ (by omega) cert_10_1 check_10_1 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 10 2 ⟨5, rfl⟩ (by omega) cert_10_2 check_10_2 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 10 3 ⟨5, rfl⟩ (by omega) cert_10_3 check_10_3 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 10 4 ⟨5, rfl⟩ (by omega) cert_10_4 check_10_4 τ hsym h0 ⟨by omega, by omega⟩

private def cert_12_0 : Cert :=
  .C 1 (.cons 1 (.C 2 (.cons 2 (.C 3 (.cons 3 (.L 0 1 0 8 0 9 0 10 0 11) (.cons 4 (.L 0 3 0 10 3 10 0 11 3
  11) (.cons 5 (.L 0 3 0 10 3 10 0 11 3 11) (.cons 6 (.L 0 2 0 8 0 9 0 10 0 11) (.cons 7 (.L 0 1 0 8 0 9 0
  10 0 11) (.cons 8 (.L 0 1 1 3 0 9 0 10 0 11) .nil))))))) (.cons 3 (.L 0 2 0 10 2 10 0 11 2 11) (.cons 4
  (.L 0 2 0 10 2 10 0 11 2 11) (.cons 5 (.L 0 2 0 10 0 11 2 10 2 11) (.cons 6 (.L 0 2 0 10 0 11 2 10 2 11)
  (.cons 7 (.L 0 2 0 10 0 11 2 10 2 11) (.cons 8 (.L 0 9 9 10 9 11 0 10 0 11) (.cons 9 (.L 0 1 0 2 1 2 0 10
  0 11) .nil))))))))) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 10 1 9 0 11 1 11) (.cons 3 (.L 0 1 1 8 1 10 0 11 1
  11) (.cons 4 (.L 0 1 1 7 1 10 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 6 (.L 0 1 0 10 1 10
  0 11 1 11) (.cons 7 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 8 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 9 (.L 0 1
  0 10 1 10 0 11 1 11) .nil))))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 2 9 0 9 2 11 0 11) (.cons 3 (.L 0 1 1
  10 1 8 0 11 1 11) (.cons 4 (.L 0 1 0 10 1 7 0 11 1 11) (.cons 5 (.L 0 5 5 6 0 10 5 11 0 11) (.cons 6 (.L
  0 6 5 6 6 11 0 10 0 11) (.cons 7 (.L 0 1 1 4 0 10 0 11 1 11) (.cons 8 (.L 0 1 0 10 1 10 0 11 1 11) (.cons
  9 (.L 0 1 1 2 0 10 0 11 1 11) .nil))))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 0 10 1 9 0 11 1 11) (.cons 3
  (.L 0 3 3 8 0 10 3 11 0 11) (.cons 4 (.L 0 1 1 10 1 7 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 6 0 11 1 11) (.cons
  6 (.L 0 1 0 10 1 5 0 11 1 11) (.cons 7 (.L 0 1 1 4 1 10 0 11 1 11) (.cons 8 (.C 2 (.cons 2 (.L 0 1 1 10
  1 9 0 11 1 11) (.cons 3 (.L 0 1 1 3 1 9 0 11 1 11) (.cons 5 (.L 0 1 0 9 1 3 0 11 1 11) (.cons 6 (.L 0 1
  0 9 1 3 0 11 1 11) (.cons 8 (.L 0 1 0 9 1 3 0 11 1 11) (.cons 9 (.L 0 1 1 3 1 10 0 11 1 11) .nil)))))))
  (.cons 9 (.L 0 1 1 2 0 10 0 11 1 11) .nil))))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 0 11 1 9 1 11) (.cons
  3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 4 4 7 0 10 4 11 0 11) (.cons 5 (.L 0 1 1 10 1 6 0 11 1 11)
  (.cons 6 (.L 0 1 1 5 1 10 0 11 1 11) (.cons 7 (.L 0 1 0 10 1 4 0 11 1 11) (.cons 8 (.L 0 1 0 10 1 3 0 11
  1 11) (.cons 9 (.L 0 2 0 10 0 11 0 9 2 11) .nil))))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 10 0 11 1 9 1
  11) (.cons 3 (.L 0 1 0 10 0 11 1 8 1 11) (.cons 4 (.L 0 1 0 10 1 7 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 10
  0 11 1 11) (.cons 6 (.L 0 1 1 10 1 5 0 11 1 11) (.cons 7 (.L 0 1 0 10 1 4 0 11 1 11) (.cons 8 (.L 0 1 0
  10 1 3 0 11 1 11) (.cons 9 (.V 2 (.cons 3 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 4 (.L 0 1 0 9 1 7 0 11 1 11)
  (.cons 5 (.L 0 1 1 2 1 6 0 11 1 11) (.cons 6 (.L 0 1 1 5 1 2 0 11 1 11) (.cons 7 (.L 0 1 1 2 0 9 0 11 1
  11) (.cons 8 (.L 0 1 1 2 0 9 0 11 1 11) .nil))))))) .nil))))))))) (.cons 7 (.V 1 (.cons 2 (.L 0 1 0 10 0
  11 1 9 1 11) (.cons 3 (.L 0 1 0 10 0 11 1 8 1 11) (.cons 4 (.L 0 1 0 10 1 7 0 11 1 11) (.cons 5 (.L 0 1
  0 10 1 6 0 11 1 11) (.cons 6 (.L 0 6 5 6 0 10 6 11 0 11) (.cons 7 (.L 0 1 1 10 1 4 0 11 1 11) (.cons 8 (.C
  2 (.cons 2 (.L 0 1 1 3 0 11 1 9 1 11) (.cons 3 (.L 0 1 1 3 1 9 0 11 1 11) (.cons 5 (.L 0 1 0 9 1 3 0 11
  1 11) (.cons 6 (.L 0 2 2 3 0 10 0 11 2 11) (.cons 8 (.L 0 1 0 8 1 3 0 11 1 11) (.cons 9 (.L 0 1 1 10 1 3
  0 11 1 11) .nil))))))) (.cons 9 (.L 0 1 1 2 0 10 0 11 1 11) .nil))))))))) (.cons 8 (.V 1 (.cons 2 (.L 0
  2 2 9 0 9 2 11 0 11) (.cons 3 (.L 0 1 1 10 0 10 1 8 1 11) (.cons 4 (.C 2 (.cons 2 (.L 0 1 0 11 1 7 1 9 1
  11) (.cons 4 (.L 0 1 1 9 0 10 1 7 1 11) (.cons 5 (.L 0 1 0 10 0 11 1 7 1 11) (.cons 6 (.L 0 1 0 10 0 11
  1 7 1 11) (.cons 7 (.L 0 1 0 10 0 11 1 7 1 11) (.cons 9 (.L 0 1 0 10 0 11 1 7 1 11) .nil))))))) (.cons 5
  (.L 0 5 5 6 0 10 5 11 0 11) (.cons 6 (.L 0 6 5 6 0 10 6 11 0 11) (.cons 7 (.C 2 (.cons 2 (.L 0 1 0 10 0
  11 1 9 1 11) (.cons 4 (.L 0 1 0 7 1 9 0 10 1 11) (.cons 5 (.L 0 1 1 9 0 10 0 11 1 11) (.cons 6 (.L 0 1 0
  7 0 10 0 11 1 11) (.cons 7 (.L 0 1 0 7 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 9 0 10 0 11 1 11) .nil)))))))
  (.cons 8 (.L 0 1 1 3 0 8 0 10 1 11) (.cons 9 (.L 0 2 0 11 0 10 0 9 2 11) .nil))))))))) (.cons 9 (.V 1 (.cons
  2 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 3 (.L 0 3 0 10 3 8 3 11 0 11) (.cons 4 (.L 0 4 0 10 4 7 4 11 0 11)
  (.cons 5 (.L 0 10 6 10 10 11 1 10 0 11) (.cons 6 (.C 2 (.cons 3 (.L 0 1 1 5 1 9 0 10 1 11) (.cons 4 (.L
  0 2 2 9 2 5 0 11 2 11) (.cons 5 (.L 0 1 0 6 1 5 0 10 1 11) (.cons 6 (.L 0 1 0 6 1 5 0 10 1 11) (.cons 7
  (.L 0 1 0 9 1 5 0 10 1 11) (.cons 8 (.L 0 1 1 5 0 9 0 10 1 11) .nil))))))) (.cons 7 (.L 0 1 1 4 0 11 0 10
  1 11) (.cons 8 (.L 0 1 0 11 0 8 0 10 1 11) (.cons 9 (.L 0 1 0 11 0 9 0 10 1 11) .nil))))))))) (.cons 10
  (.L 0 1 1 10 0 11 0 10 1 11) .nil))))))))))

private lemma check_12_0 : checkCert 12 0 [(0, 0), (11, 11)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 0 && x != 11)) cert_12_0 = true := rfl

private def cert_12_1 : Cert :=
  .V 0 (.cons 1 (.C 2 (.cons 2 (.L 0 1 1 9 0 9 1 10 0 10) (.cons 3 (.L 1 2 1 10 1 11 2 11 2 10) (.cons 4 (.L
  0 2 0 10 0 11 2 11 2 10) (.cons 5 (.L 0 2 0 10 0 11 2 11 2 10) (.cons 6 (.L 0 2 0 10 0 11 2 11 2 10) (.cons
  7 (.L 1 9 0 9 9 11 9 10 1 11) (.cons 8 (.L 0 2 0 10 0 11 2 11 2 10) (.cons 9 (.L 0 2 0 11 0 9 2 11 2 10)
  .nil))))))))) (.cons 2 (.C 1 (.cons 2 (.L 0 2 2 10 2 9 2 11 0 11) (.cons 3 (.L 0 1 0 10 1 10 0 9 1 9) (.cons
  4 (.L 0 1 0 10 0 9 0 11 1 9) (.cons 5 (.L 0 2 0 10 2 9 2 11 0 11) (.cons 6 (.L 0 2 0 10 2 9 2 11 0 11) (.cons
  7 (.L 0 2 0 10 2 9 2 11 0 11) (.cons 8 (.L 0 2 0 10 2 9 2 11 0 11) (.cons 9 (.L 0 2 0 10 2 9 2 11 0 11)
  .nil))))))))) (.cons 3 (.C 1 (.cons 2 (.L 0 1 0 8 1 8 1 11 0 11) (.cons 3 (.L 0 1 0 8 1 10 0 11 1 11) (.cons
  4 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 10 1 8 1 11) (.cons 6 (.L 0 1 0 10 0 11 1 8 1 11)
  (.cons 7 (.L 0 3 0 10 3 8 0 8 0 11) (.cons 8 (.L 0 3 0 10 3 8 0 8 0 11) (.cons 9 (.L 0 1 1 10 0 11 1 8 1
  11) .nil))))))))) (.cons 4 (.C 1 (.cons 2 (.L 0 1 1 7 1 10 1 11 0 11) (.cons 3 (.L 0 1 0 10 1 7 0 11 1 11)
  (.cons 4 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 7 0 11 1 11) (.cons 6 (.L 0 1 0 10 1 7 0 11
  1 11) (.cons 7 (.C 2 (.cons 2 (.L 0 2 0 10 2 7 2 11 0 11) (.cons 3 (.L 0 2 0 7 2 7 2 11 0 11) (.cons 5 (.L
  0 2 0 10 2 7 0 11 2 11) (.cons 6 (.L 0 2 0 10 2 7 0 11 2 11) (.cons 8 (.L 0 2 0 9 0 10 2 7 2 11) (.cons
  9 (.L 0 2 0 4 0 11 2 7 2 11) .nil))))))) (.cons 8 (.C 2 (.cons 2 (.L 0 1 0 10 1 9 1 7 1 11) (.cons 4 (.L
  0 2 0 10 2 7 0 11 2 11) (.cons 5 (.L 0 1 0 4 0 10 1 7 1 11) (.cons 6 (.L 0 1 0 9 0 10 1 7 1 11) (.cons 7
  (.L 0 2 2 10 0 10 2 7 2 11) (.cons 9 (.L 0 1 0 9 0 10 1 7 1 11) .nil))))))) (.cons 9 (.L 0 1 1 10 0 11 1
  7 1 11) .nil))))))))) (.cons 5 (.C 1 (.cons 2 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 3 (.L 0 1 1 6 1 10 0 11
  1 11) (.cons 4 (.L 0 1 1 10 1 6 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 6 (.L 0 1 0 10 1
  6 0 11 1 11) (.cons 7 (.L 0 5 0 10 5 11 0 6 0 11) (.cons 8 (.L 0 5 5 6 0 10 0 6 0 11) (.cons 9 (.L 0 1 1
  10 1 6 0 10 1 11) .nil))))))))) (.cons 6 (.C 1 (.cons 2 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 3 (.L 0 1 1
  5 1 10 0 11 1 11) (.cons 4 (.L 0 1 1 5 1 10 0 11 1 11) (.cons 5 (.L 0 1 1 10 1 5 0 11 1 11) (.cons 6 (.L
  0 6 5 6 6 11 0 5 0 11) (.cons 7 (.L 0 6 5 6 0 10 0 5 0 11) (.cons 8 (.L 0 6 5 6 0 10 0 5 0 11) (.cons 9
  (.L 0 1 1 10 1 5 0 10 1 11) .nil))))))))) (.cons 7 (.C 1 (.cons 2 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 3
  (.L 0 1 1 4 0 10 0 11 1 11) (.cons 4 (.L 0 1 1 4 1 10 0 11 1 11) (.cons 5 (.L 0 1 0 10 1 4 0 11 1 11) (.cons
  6 (.L 0 1 0 10 1 4 0 11 1 11) (.cons 7 (.C 2 (.cons 2 (.L 0 2 0 4 2 4 2 11 0 11) (.cons 3 (.L 0 1 0 4 0
  7 1 9 1 11) (.cons 5 (.L 0 2 0 10 2 4 0 11 2 11) (.cons 6 (.L 0 4 0 9 0 11 0 10 0 7) (.cons 8 (.L 0 1 0
  4 1 9 0 7 1 11) (.cons 9 (.L 0 2 2 4 0 11 0 10 2 11) .nil))))))) (.cons 8 (.L 0 1 1 4 0 7 0 10 1 11) (.cons
  9 (.L 0 1 1 4 0 11 0 10 1 11) .nil))))))))) (.cons 8 (.C 1 (.cons 2 (.L 0 1 1 10 0 10 1 11 0 11) (.cons
  3 (.L 0 1 0 10 1 10 0 11 1 11) (.cons 4 (.C 2 (.cons 2 (.L 0 1 1 10 1 9 0 11 1 11) (.cons 3 (.L 0 1 1 3
  1 10 0 11 1 11) (.cons 5 (.L 0 1 1 3 1 10 0 11 1 11) (.cons 6 (.L 0 1 1 3 1 10 0 11 1 11) (.cons 8 (.L 0
  1 1 3 1 10 0 11 1 11) (.cons 9 (.L 0 1 0 3 1 3 0 11 1 11) .nil))))))) (.cons 5 (.L 0 1 0 10 1 3 1 10 1 11)
  (.cons 6 (.L 0 1 0 10 1 3 0 11 1 11) (.cons 7 (.C 2 (.cons 2 (.L 0 1 0 8 1 9 0 11 1 11) (.cons 3 (.L 0 2
  2 3 0 9 2 11 0 11) (.cons 5 (.L 0 3 0 11 3 11 0 10 0 8) (.cons 6 (.L 0 2 2 3 0 10 0 11 2 11) (.cons 8 (.L
  0 1 1 9 1 3 0 11 1 11) (.cons 9 (.L 0 1 0 9 0 8 0 11 1 11) .nil))))))) (.cons 8 (.C 2 (.cons 2 (.L 0 2 2
  3 0 9 2 11 0 11) (.cons 4 (.L 0 2 2 10 2 3 0 11 2 11) (.cons 5 (.L 0 3 0 11 3 11 0 10 0 8) (.cons 6 (.L
  0 2 2 10 2 3 0 11 2 11) (.cons 7 (.L 0 1 1 9 0 10 0 8 1 11) (.cons 9 (.L 0 2 0 9 0 10 0 8 2 11) .nil)))))))
  (.cons 9 (.L 0 1 0 11 0 8 0 10 1 11) .nil))))))))) (.cons 9 (.C 1 (.cons 2 (.L 0 1 1 10 0 10 1 11 0 11)
  (.cons 3 (.L 0 1 1 2 0 10 1 10 1 11) (.cons 4 (.L 0 1 1 2 0 10 0 11 1 11) (.cons 5 (.V 2 (.cons 3 (.L 0
  1 0 9 1 8 0 11 1 11) (.cons 4 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 5 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 6 (.L
  0 1 1 2 0 9 0 11 1 11) (.cons 7 (.L 0 4 0 10 0 11 4 11 0 9) (.cons 8 (.L 0 1 1 2 0 9 0 11 1 11) .nil)))))))
  (.cons 6 (.V 2 (.cons 3 (.L 0 1 1 8 0 9 0 11 1 11) (.cons 4 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 5 (.L 0 1
  1 2 0 9 0 11 1 11) (.cons 6 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 7 (.L 0 1 1 2 0 9 0 11 1 11) (.cons 8 (.L
  0 1 1 10 1 2 0 11 1 11) .nil))))))) (.cons 7 (.L 0 9 0 10 0 2 2 9 0 11) (.cons 8 (.L 0 1 1 2 0 10 0 9 1
  11) (.cons 9 (.L 0 1 0 11 0 10 0 9 1 11) .nil))))))))) (.cons 10 (.C 2 (.cons 2 (.L 0 1 0 11 1 9 1 11 0
  10) (.cons 3 (.L 0 1 1 10 0 11 1 11 0 10) (.cons 4 (.L 0 1 1 10 0 11 1 11 0 10) (.cons 5 (.L 0 1 1 10 0
  11 1 11 0 10) (.cons 6 (.L 0 1 1 10 0 11 1 11 0 10) (.cons 7 (.L 0 1 1 10 0 11 1 11 0 10) (.cons 8 (.L 0
  1 0 11 0 9 1 11 0 10) (.cons 9 (.L 0 1 0 11 0 9 1 11 0 10) .nil))))))))) .nil))))))))))

private lemma check_12_1 : checkCert 12 1 [(0, 1), (11, 10)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 1 && x != 10)) cert_12_1 = true := rfl

private def cert_12_2 : Cert :=
  .V 0 (.cons 2 (.C 1 (.cons 1 (.L 0 1 1 9 1 11 0 9 0 11) (.cons 3 (.L 0 1 1 10 0 9 1 11 0 11) (.cons 4 (.L
  0 1 0 9 1 9 0 11 1 11) (.cons 5 (.L 0 1 0 9 0 11 1 9 1 11) (.cons 6 (.V 1 (.cons 3 (.L 0 1 1 8 0 11 1 9
  1 11) (.cons 4 (.L 0 1 0 9 0 11 1 9 1 11) (.cons 5 (.L 0 1 0 9 0 11 1 9 1 11) (.cons 6 (.L 0 1 0 9 0 11
  1 9 1 11) (.cons 7 (.L 0 1 0 9 0 11 1 9 1 11) (.cons 8 (.L 0 1 1 10 0 11 1 9 1 11) .nil))))))) (.cons 7
  (.V 1 (.cons 3 (.L 0 1 1 8 0 11 1 9 1 11) (.cons 4 (.L 0 1 0 9 0 10 1 9 1 11) (.cons 5 (.L 0 1 0 10 0 11
  1 9 1 11) (.cons 6 (.L 0 1 0 9 0 11 1 9 1 11) (.cons 7 (.L 0 1 0 10 0 11 1 9 1 11) (.cons 8 (.L 0 1 0 10
  0 11 1 9 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 3 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 4 (.L 0 1 1 7 0 11
  1 9 1 11) (.cons 5 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 6 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 7 (.L 0 1 0 11
  0 10 1 9 1 11) (.cons 8 (.L 0 1 0 11 0 10 1 9 1 11) .nil))))))) (.cons 10 (.L 0 1 0 11 1 9 1 11 0 10) .nil)))))))))
  (.cons 3 (.C 1 (.cons 1 (.L 1 3 3 8 3 11 3 10 1 10) (.cons 3 (.L 0 1 0 10 0 8 1 11 0 11) (.cons 4 (.V 1
  (.cons 2 (.L 0 1 0 8 0 9 1 9 1 11) (.cons 4 (.L 0 1 1 10 0 10 1 8 1 11) (.cons 5 (.L 0 1 1 10 0 8 1 8 1
  11) (.cons 6 (.L 0 1 0 10 0 8 1 8 1 11) (.cons 7 (.L 0 1 0 10 0 8 1 8 1 11) (.cons 9 (.L 0 1 1 10 0 10 0
  8 1 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 9 1 9 0 11 1 11) (.cons 4 (.L 0 1 0 10 1 8 0 11 1
  11) (.cons 5 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 6 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 7 (.L 0 1 1 10 1 8
  0 11 1 11) (.cons 9 (.L 0 1 0 9 0 8 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 9 0 10 1 9
  1 11) (.cons 4 (.L 0 1 0 8 0 10 1 8 1 11) (.cons 5 (.L 0 1 1 10 0 10 1 8 1 11) (.cons 6 (.L 0 1 1 10 0 10
  1 8 1 11) (.cons 7 (.L 0 3 0 4 0 10 0 8 0 11) (.cons 9 (.L 0 2 2 8 0 11 0 10 0 9) .nil))))))) (.cons 7 (.V
  1 (.cons 2 (.L 0 1 0 10 0 11 1 9 1 11) (.cons 4 (.L 0 1 0 10 0 11 1 8 1 11) (.cons 5 (.L 0 1 1 6 0 11 1
  8 1 11) (.cons 6 (.L 0 1 0 10 0 11 1 8 1 11) (.cons 7 (.L 0 1 0 10 0 11 1 8 1 11) (.cons 9 (.L 0 1 0 10
  0 9 0 11 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 4 (.L 0 1 0 11 0 10
  1 8 1 11) (.cons 5 (.L 0 1 0 11 0 10 1 8 1 11) (.cons 6 (.L 0 1 0 11 0 10 1 8 1 11) (.cons 7 (.L 0 1 0 11
  0 10 1 8 1 11) (.cons 9 (.L 0 1 0 3 0 11 0 10 1 11) .nil))))))) (.cons 10 (.L 0 1 0 11 1 8 1 11 0 10) .nil)))))))))
  (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 10 0 7 0 10 0 11) (.cons 3 (.V 1 (.cons 2 (.L 0 1 1 7 1 9 1 11 0 11) (.cons
  3 (.L 0 1 1 7 0 10 1 11 0 11) (.cons 5 (.L 0 1 1 7 0 10 1 11 0 11) (.cons 6 (.L 0 1 1 7 0 10 1 11 0 11)
  (.cons 8 (.L 0 1 1 7 0 10 1 11 0 11) (.cons 9 (.L 0 1 1 7 0 10 1 11 0 11) .nil))))))) (.cons 4 (.V 1 (.cons
  2 (.L 0 1 1 7 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0 1 1 10 0 10 0 11 1 11)
  (.cons 6 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 8 (.L 0 1 0 7 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 10 1 7 0 11
  1 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 1 7 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11)
  (.cons 5 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 6 (.L 0 4 4 11 0 5 0 10 0 11) (.cons 8 (.L 0 1 0 8 1 10 0 11
  1 11) (.cons 9 (.L 0 1 0 10 1 7 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 10 1 7 1 9 1 11)
  (.cons 3 (.L 0 1 1 10 0 10 1 8 1 11) (.cons 5 (.L 0 4 4 11 0 10 0 6 0 11) (.cons 6 (.L 0 4 4 7 4 11 0 5
  0 11) (.cons 8 (.L 0 3 0 4 0 11 0 10 0 8) (.cons 9 (.L 0 1 0 10 0 9 1 7 1 11) .nil))))))) (.cons 7 (.V 1
  (.cons 2 (.L 0 1 0 10 1 7 1 9 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0 1 1 10 0 10 0 11
  1 11) (.cons 6 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 8 (.L 0 1 0 8 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 10 1
  7 0 11 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 1 7 0 11 1 9 1 11) (.cons 3 (.L 0 1 1 7 0 11 0
  10 1 11) (.cons 5 (.L 0 1 1 7 0 11 0 10 1 11) (.cons 6 (.L 0 1 1 7 0 11 0 10 1 11) (.cons 8 (.L 0 1 1 7
  0 11 0 10 1 11) (.cons 9 (.L 0 1 1 7 0 11 0 10 1 11) .nil))))))) (.cons 10 (.L 0 1 0 4 0 11 1 11 0 10) .nil)))))))))
  (.cons 5 (.C 1 (.cons 1 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.L 0 1 0 6 0 10 1 11 0 11) (.cons 4 (.V 1
  (.cons 2 (.L 0 1 0 10 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 8 1 8 0 11 1 11) (.cons 4 (.L 0 1 1 6 0 10 0 11
  1 11) (.cons 7 (.L 0 1 1 6 0 10 0 11 1 11) (.cons 8 (.L 0 5 0 3 0 10 0 6 0 11) (.cons 9 (.L 0 5 0 2 0 10
  0 6 0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 1 6 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11
  1 11) (.cons 4 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 7 (.L 0 1 0 6 1 10 0 11 1 11) (.cons 8 (.L 0 1 1 10 0
  10 0 11 1 11) (.cons 9 (.L 0 1 0 10 1 6 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 10 1 6
  1 9 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 4 0 10 0 7 0 6 0 11) (.cons 7 (.L 0 5 0 4
  0 10 0 6 0 11) (.cons 8 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 9 (.L 0 1 1 10 0 10 1 6 1 11) .nil))))))) (.cons
  7 (.V 1 (.cons 2 (.L 0 1 0 10 0 11 1 9 1 11) (.cons 3 (.L 0 3 3 11 0 6 0 8 0 11) (.cons 4 (.L 0 1 1 6 0
  10 0 11 1 11) (.cons 7 (.L 0 1 1 6 0 10 0 11 1 11) (.cons 8 (.L 0 1 0 8 0 10 0 11 1 11) (.cons 9 (.L 0 2
  2 6 0 5 0 10 0 9) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 0 9 0 10 1 9 1 11) (.cons 3 (.L 0 1 0 5 1
  8 0 10 1 11) (.cons 4 (.L 0 1 1 10 1 7 0 10 1 11) (.cons 7 (.L 0 1 1 10 0 7 0 10 1 11) (.cons 8 (.L 0 1
  0 5 0 8 0 10 1 11) (.cons 9 (.L 0 2 2 6 0 5 0 10 0 9) .nil))))))) (.cons 10 (.C 2 (.cons 3 (.L 0 1 1 6 0
  5 1 11 0 10) (.cons 4 (.L 0 1 0 9 0 5 1 11 0 10) (.cons 5 (.L 0 1 1 6 0 5 1 11 0 10) (.cons 6 (.L 0 1 1
  6 0 5 1 11 0 10) (.cons 7 (.L 0 1 1 6 0 5 1 11 0 10) (.cons 8 (.L 0 1 0 5 0 9 1 11 0 10) .nil))))))) .nil)))))))))
  (.cons 6 (.C 1 (.cons 1 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.V 1 (.cons 2 (.L 0 1 0 10 1 9 1 11 0 11)
  (.cons 3 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 4 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 7 (.L 0 1 1 10 0 10 1
  11 0 11) (.cons 8 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 9 (.L 0 1 1 10 0 10 1 11 0 11) .nil))))))) (.cons
  4 (.V 1 (.cons 2 (.L 0 1 0 9 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 1 0 7 0
  10 0 11 1 11) (.cons 7 (.L 0 4 4 11 0 10 0 7 0 6) (.cons 8 (.L 1 6 1 3 1 10 1 5 1 11) (.cons 9 (.L 0 1 1
  5 0 10 0 11 1 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10
  1 8 0 11 1 11) (.cons 4 (.L 0 4 4 11 0 5 0 7 0 11) (.cons 7 (.L 0 1 1 5 0 10 0 11 1 11) (.cons 8 (.L 0 1
  1 5 0 10 0 11 1 11) (.cons 9 (.L 0 1 1 5 0 10 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 1 5
  0 10 1 9 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 1 0 6 1 5 0 11 1 11) (.cons 7 (.L 0 1
  1 5 0 10 0 11 1 11) (.cons 8 (.L 0 1 1 5 0 10 0 11 1 11) (.cons 9 (.L 0 1 1 10 1 5 0 10 1 11) .nil)))))))
  (.cons 7 (.V 1 (.cons 2 (.L 0 1 1 5 0 11 1 9 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 1
  0 6 0 10 0 11 1 11) (.cons 7 (.L 0 1 0 6 0 10 0 11 1 11) (.cons 8 (.L 0 5 0 11 0 10 0 6 0 8) (.cons 9 (.L
  0 1 0 10 0 9 0 11 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 0 6 0 10 1 9 1 11) (.cons 3 (.L 0 1
  0 6 1 8 0 10 1 11) (.cons 4 (.L 0 1 1 10 0 6 0 10 1 11) (.cons 7 (.L 0 1 0 7 0 6 0 10 1 11) (.cons 8 (.L
  0 1 0 6 0 8 0 10 1 11) (.cons 9 (.L 0 1 1 5 0 6 0 10 1 11) .nil))))))) (.cons 10 (.C 2 (.cons 3 (.L 0 1
  1 9 0 6 1 11 0 10) (.cons 4 (.L 0 1 1 5 0 6 1 11 0 10) (.cons 5 (.L 0 1 1 10 0 6 1 11 0 10) (.cons 6 (.L
  0 1 1 5 0 6 1 11 0 10) (.cons 7 (.L 0 1 0 9 0 6 1 11 0 10) (.cons 8 (.L 0 1 0 9 0 6 1 11 0 10) .nil)))))))
  .nil))))))))) (.cons 7 (.C 1 (.cons 1 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.V 1 (.cons 2 (.L 0 1 0 10
  1 9 1 11 0 11) (.cons 3 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 5 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 6 (.L
  0 1 1 10 0 10 1 11 0 11) (.cons 8 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 9 (.L 0 1 1 4 1 10 1 11 0 11) .nil)))))))
  (.cons 4 (.V 1 (.cons 2 (.L 0 1 0 9 1 9 0 11 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0 1
  1 10 0 10 0 11 1 11) (.cons 6 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 8 (.L 0 3 3 11 0 11 0 8 0 7) (.cons 9
  (.L 0 1 1 10 0 10 0 11 1 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 9 1 9 0 11 1 11) (.cons 3 (.L
  0 1 1 4 1 8 0 11 1 11) (.cons 5 (.L 0 7 4 7 0 6 0 4 0 11) (.cons 6 (.L 0 1 1 4 0 10 0 11 1 11) (.cons 8
  (.L 0 1 1 4 0 10 0 11 1 11) (.cons 9 (.L 0 1 1 4 0 10 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L
  0 1 1 4 0 10 1 9 1 11) (.cons 3 (.L 0 1 0 8 1 4 1 8 1 11) (.cons 5 (.L 0 7 0 10 0 6 0 4 0 11) (.cons 6 (.L
  0 7 4 7 0 5 0 4 0 11) (.cons 8 (.L 0 3 0 11 0 10 0 8 0 7) (.cons 9 (.L 0 1 1 4 0 10 0 9 1 11) .nil)))))))
  (.cons 7 (.V 1 (.cons 2 (.L 0 1 0 10 0 11 1 9 1 11) (.cons 3 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0
  1 0 7 0 10 0 11 1 11) (.cons 6 (.L 0 1 0 7 0 10 0 11 1 11) (.cons 8 (.L 0 1 0 8 0 10 0 11 1 11) (.cons 9
  (.L 0 1 0 7 0 10 0 9 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 0 11 0 10 1 9 1 11) (.cons 3 (.L
  0 1 0 7 0 11 0 10 1 11) (.cons 5 (.L 0 1 0 7 0 11 0 10 1 11) (.cons 6 (.L 0 1 0 7 0 11 0 10 1 11) (.cons
  8 (.L 0 1 0 7 0 11 0 10 1 11) (.cons 9 (.L 0 2 2 4 0 11 0 7 0 9) .nil))))))) (.cons 10 (.L 1 4 1 11 4 7
  1 7 1 10) .nil))))))))) (.cons 8 (.C 1 (.cons 1 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.L 0 1 1 10 0 10
  1 11 0 11) (.cons 4 (.V 1 (.cons 2 (.L 0 1 0 10 0 9 1 9 1 11) (.cons 4 (.L 0 1 1 3 1 10 0 10 1 11) (.cons
  5 (.L 0 1 1 6 1 10 0 10 1 11) (.cons 6 (.L 0 3 3 11 0 10 0 6 0 8) (.cons 7 (.L 0 1 1 3 1 10 0 10 1 11) (.cons
  9 (.L 0 2 0 10 0 11 0 9 0 8) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 9 1 9 0 11 1 11) (.cons 4 (.L
  0 1 0 8 1 10 0 11 1 11) (.cons 5 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 6 (.L 0 1 1 10 0 10 0 11 1 11) (.cons
  7 (.L 0 1 1 10 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 9 0 10 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2
  (.L 0 1 0 9 0 8 1 9 1 11) (.cons 4 (.L 0 3 0 4 0 11 0 10 0 8) (.cons 5 (.L 0 1 1 6 0 10 0 11 1 11) (.cons
  6 (.L 0 1 0 6 0 10 0 11 1 11) (.cons 7 (.L 0 3 0 11 0 10 0 7 0 8) (.cons 9 (.L 0 1 0 8 0 10 0 9 1 11) .nil)))))))
  (.cons 7 (.V 1 (.cons 2 (.L 0 1 0 8 0 11 1 9 1 11) (.cons 4 (.L 0 1 1 3 0 10 0 11 1 11) (.cons 5 (.L 0 1
  0 10 0 8 0 11 1 11) (.cons 6 (.L 0 3 0 11 0 6 0 10 0 8) (.cons 7 (.L 0 1 0 10 0 8 0 11 1 11) (.cons 9 (.L
  0 1 0 8 0 9 0 11 1 11) .nil))))))) (.cons 8 (.L 0 1 0 11 0 10 0 8 1 11) (.cons 10 (.L 0 10 0 3 3 10 1 10
  0 11) .nil))))))))) (.cons 9 (.C 1 (.cons 1 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.V 1 (.cons 3 (.L 0 1
  1 10 0 10 1 11 0 11) (.cons 4 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 5 (.L 0 1 1 10 0 10 1 11 0 11) (.cons
  6 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 7 (.L 0 1 1 2 1 10 1 11 0 11) (.cons 8 (.L 0 1 1 10 0 10 1 11 0 11)
  .nil))))))) (.cons 4 (.L 1 9 2 9 1 2 1 10 1 11) (.cons 5 (.V 1 (.cons 3 (.L 0 1 1 10 1 8 0 11 1 11) (.cons
  4 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 5 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 6 (.L 0 1 0 10 0 9 0 11 1 11)
  (.cons 7 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 8 (.L 0 1 1 10 0 10 0 11 1 11) .nil))))))) (.cons 6 (.V 1 (.cons
  3 (.L 0 1 1 8 0 9 0 11 1 11) (.cons 4 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 5 (.L 0 1 0 10 0 9 0 11 1 11) (.cons
  6 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 7 (.L 0 1 0 10 0 9 0 11 1 11) (.cons 8 (.L 0 1 0 10 0 9 0 11 1 11)
  .nil))))))) (.cons 7 (.V 1 (.cons 3 (.L 0 1 0 10 0 11 0 9 1 11) (.cons 4 (.L 0 1 0 10 0 11 0 9 1 11) (.cons
  5 (.L 0 2 0 5 2 11 0 10 0 9) (.cons 6 (.L 0 1 0 10 0 11 0 9 1 11) (.cons 7 (.L 0 1 1 2 0 10 0 9 1 11) (.cons
  8 (.L 0 1 0 10 0 11 0 9 1 11) .nil))))))) (.cons 8 (.V 1 (.cons 3 (.L 0 1 0 11 0 10 0 9 1 11) (.cons 4 (.L
  0 1 0 11 0 10 0 9 1 11) (.cons 5 (.L 0 1 0 11 0 10 0 9 1 11) (.cons 6 (.L 0 1 0 11 0 10 0 9 1 11) (.cons
  7 (.L 0 1 0 7 0 11 0 9 1 11) (.cons 8 (.L 0 1 0 11 0 10 0 9 1 11) .nil))))))) (.cons 10 (.L 0 1 1 2 0 11
  1 11 0 9) .nil))))))))) .nil))))))))

private lemma check_12_2 : checkCert 12 2 [(0, 2), (11, 9)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 2 && x != 9)) cert_12_2 = true := rfl

private def cert_12_3 : Cert :=
  .V 0 (.cons 3 (.C 1 (.cons 1 (.L 0 1 1 10 0 8 0 11 0 10) (.cons 2 (.L 0 1 1 11 0 8 0 10 0 11) (.cons 4 (.V
  1 (.cons 2 (.L 0 1 0 8 0 9 1 11 0 11) (.cons 4 (.L 0 1 0 10 0 8 1 11 0 11) (.cons 5 (.L 1 3 1 6 1 10 1 11
  1 8) (.cons 6 (.L 0 1 0 10 0 8 1 11 0 11) (.cons 7 (.L 0 1 0 10 0 8 1 11 0 11) (.cons 9 (.L 0 1 0 10 0 8
  1 11 0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 0 9 1 8 1 11) (.cons 4 (.L 0 1 0 10 1 8 1 11
  0 11) (.cons 5 (.L 0 1 0 10 1 8 1 11 0 11) (.cons 6 (.L 0 1 0 10 1 8 1 11 0 11) (.cons 7 (.L 0 1 0 8 1 8
  1 11 0 11) (.cons 9 (.L 0 2 2 11 0 10 0 11 0 9) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 10 0 9 0 8
  0 11) (.cons 4 (.L 0 1 0 3 0 10 1 8 0 11) (.cons 5 (.L 0 1 0 8 0 10 1 8 0 11) (.cons 6 (.L 0 1 0 8 0 10
  1 8 0 11) (.cons 7 (.L 0 7 1 7 0 10 0 8 0 11) (.cons 9 (.L 0 2 2 11 0 3 0 10 0 9) .nil))))))) (.cons 7 (.V
  1 (.cons 2 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 4 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 5 (.L 0 1 0 6 1 8 0 11
  1 11) (.cons 6 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 7 (.L 0 1 0 10 1 8 0 11 1 11) (.cons 9 (.L 0 1 1 8 0 9
  0 11 1 11) .nil))))))) (.cons 9 (.L 0 1 1 8 0 11 1 11 0 10) (.cons 10 (.L 0 1 0 3 1 8 0 11 0 10) .nil)))))))))
  (.cons 4 (.C 1 (.cons 1 (.L 1 4 4 7 1 7 1 11 1 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 7 0 9 0 10 0 11) (.cons
  3 (.L 0 1 1 11 0 8 0 10 0 11) (.cons 5 (.L 0 1 0 6 1 11 0 10 0 11) (.cons 6 (.L 0 1 1 7 1 11 0 10 0 11)
  (.cons 8 (.L 0 1 1 7 1 11 0 10 0 11) (.cons 9 (.L 0 1 1 7 1 11 0 10 0 11) .nil))))))) (.cons 4 (.V 1 (.cons
  2 (.L 0 1 0 7 0 10 0 9 0 11) (.cons 3 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 5 (.L 0 1 0 6 0 10 1 11 0 11)
  (.cons 6 (.L 0 4 0 5 0 10 0 7 0 11) (.cons 8 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 9 (.L 0 1 0 7 0 10 1 11
  0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 2 2 11 0 7 0 9 0 11) (.cons 3 (.L 0 1 0 8 1 10 0 10 1 11)
  (.cons 5 (.L 1 4 4 10 1 6 1 7 1 11) (.cons 6 (.L 0 4 0 5 0 10 0 7 0 11) (.cons 8 (.L 0 3 3 11 0 4 0 11 0
  8) (.cons 9 (.L 0 1 1 9 1 10 0 10 1 11) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 10 0 7 0 9 0 11) (.cons
  3 (.L 0 3 3 11 0 8 0 7 0 11) (.cons 5 (.L 0 4 0 10 0 6 0 7 0 11) (.cons 6 (.L 0 4 0 1 0 5 0 7 0 11) (.cons
  8 (.L 0 3 3 11 0 4 0 10 0 8) (.cons 9 (.L 0 1 1 9 0 10 0 9 0 11) .nil))))))) (.cons 7 (.V 1 (.cons 2 (.L
  0 2 0 10 0 7 0 9 0 11) (.cons 3 (.L 0 3 0 10 0 8 0 7 0 11) (.cons 5 (.L 0 4 0 10 0 6 0 7 0 11) (.cons 6
  (.L 0 1 0 6 0 10 0 11 1 11) (.cons 8 (.L 0 1 1 3 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 10 0 9 0 11 1 11) .nil)))))))
  (.cons 9 (.V 1 (.cons 2 (.L 0 1 0 4 1 7 0 11 0 10) (.cons 3 (.L 0 1 1 7 0 11 1 11 0 10) (.cons 5 (.L 0 1
  1 7 0 11 1 11 0 10) (.cons 6 (.L 0 1 0 6 0 11 1 11 0 10) (.cons 8 (.L 0 1 0 11 1 11 0 8 0 10) (.cons 9 (.L
  0 1 0 11 1 11 0 9 0 10) .nil))))))) (.cons 10 (.C 2 (.cons 2 (.L 0 1 1 7 0 4 0 11 0 10) (.cons 4 (.L 0 1
  0 9 0 4 0 11 0 10) (.cons 5 (.L 0 1 1 9 0 4 0 11 0 10) (.cons 6 (.L 0 1 0 9 0 4 0 11 0 10) (.cons 7 (.L
  0 1 0 4 0 9 0 11 0 10) (.cons 9 (.L 0 1 0 4 0 11 0 9 0 10) .nil))))))) .nil))))))))) (.cons 5 (.C 1 (.cons
  1 (.L 0 1 1 10 0 6 0 11 0 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 10 0 11) (.cons 3 (.L 0 1 1 11
  0 8 0 10 0 11) (.cons 4 (.L 0 1 0 6 1 11 0 10 0 11) (.cons 7 (.L 0 1 0 6 1 11 0 10 0 11) (.cons 8 (.L 0
  1 0 6 1 11 0 10 0 11) (.cons 9 (.L 0 1 0 6 1 11 0 10 0 11) .nil))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1
  9 0 9 1 11 0 11) (.cons 3 (.L 0 3 3 6 0 6 0 8 0 11) (.cons 4 (.L 0 1 0 4 0 10 1 11 0 11) (.cons 7 (.L 0
  1 1 5 0 10 1 11 0 11) (.cons 8 (.L 0 1 0 8 0 10 1 11 0 11) (.cons 9 (.L 0 2 2 6 2 11 0 5 0 9) .nil)))))))
  (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 0 9 1 9 1 11) (.cons 3 (.L 0 1 1 6 0 10 1 11 0 11) (.cons 4 (.L 0 1
  0 6 0 10 1 11 0 11) (.cons 7 (.L 0 5 0 4 0 10 0 6 0 11) (.cons 8 (.L 0 1 1 6 0 10 1 11 0 11) (.cons 9 (.L
  0 2 2 11 0 10 0 5 0 9) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 9 0 10 1 9 0 11) (.cons 3 (.L 0 1 0
  5 1 6 0 10 0 11) (.cons 4 (.L 0 4 0 10 0 7 0 6 0 11) (.cons 7 (.L 0 5 0 4 0 10 0 6 0 11) (.cons 8 (.L 0
  1 0 5 1 6 0 10 0 11) (.cons 9 (.L 0 9 2 9 0 10 0 6 0 11) .nil))))))) (.cons 7 (.V 1 (.cons 2 (.L 0 2 0 10
  0 6 0 9 0 11) (.cons 3 (.L 0 3 3 6 0 6 0 8 0 11) (.cons 4 (.L 0 4 0 10 0 7 0 6 0 11) (.cons 7 (.L 0 4 1
  4 0 5 0 7 0 10) (.cons 8 (.L 0 3 3 6 0 5 0 10 0 8) (.cons 9 (.L 0 2 2 11 0 5 0 10 0 9) .nil))))))) (.cons
  9 (.V 1 (.cons 2 (.L 0 1 0 5 1 9 1 11 0 10) (.cons 3 (.L 0 3 3 8 0 6 0 8 0 11) (.cons 4 (.L 1 6 0 6 1 4
  1 5 1 10) (.cons 7 (.L 0 1 0 5 0 7 1 11 0 10) (.cons 8 (.L 0 3 0 1 0 5 0 8 0 10) (.cons 9 (.L 0 1 0 5 1
  11 0 9 0 10) .nil))))))) (.cons 10 (.L 1 6 5 6 1 11 1 5 1 10) .nil))))))))) (.cons 6 (.C 1 (.cons 1 (.L
  0 1 0 5 1 10 0 11 0 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 10 0 11) (.cons 3 (.L 0 1 1 11 0 8 0
  10 0 11) (.cons 4 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 7 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 8 (.L 0 1 1
  10 1 11 0 10 0 11) (.cons 9 (.L 0 1 1 10 1 11 0 10 0 11) .nil))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 9
  0 9 1 11 0 11) (.cons 3 (.L 0 3 0 5 0 10 0 8 0 11) (.cons 4 (.L 0 1 0 4 0 10 1 11 0 11) (.cons 7 (.L 0 4
  0 10 0 11 0 7 0 6) (.cons 8 (.L 0 8 5 8 0 5 0 10 0 11) (.cons 9 (.L 0 1 1 10 0 10 1 11 0 11) .nil)))))))
  (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 0 9 1 9 1 11) (.cons 3 (.L 0 1 0 5 0 10 1 11 0 11) (.cons 4 (.L 0 5
  0 4 0 10 0 11 0 6) (.cons 7 (.L 0 1 0 4 0 10 1 11 0 11) (.cons 8 (.L 0 1 0 5 0 10 1 11 0 11) (.cons 9 (.L
  0 2 2 11 0 11 0 6 0 9) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 1 0 9 0 10 1 9 0 11) (.cons 3 (.L 0 3 0
  10 0 5 0 8 0 11) (.cons 4 (.L 0 4 0 10 0 5 0 7 0 11) (.cons 7 (.L 0 4 1 4 0 10 0 7 0 6) (.cons 8 (.L 0 3
  0 5 0 10 0 6 0 8) (.cons 9 (.L 0 2 2 11 0 10 0 6 0 9) .nil))))))) (.cons 7 (.V 1 (.cons 2 (.L 0 2 2 11 0
  5 0 9 0 11) (.cons 3 (.L 0 3 0 10 0 5 0 8 0 11) (.cons 4 (.L 0 4 0 10 0 5 0 7 0 11) (.cons 7 (.L 0 4 1 4
  0 11 0 7 0 6) (.cons 8 (.L 0 5 0 11 0 10 0 6 0 8) (.cons 9 (.L 0 1 1 5 0 10 0 9 1 11) .nil))))))) (.cons
  9 (.V 1 (.cons 2 (.L 0 1 1 9 0 6 1 11 0 10) (.cons 3 (.L 0 1 1 8 0 6 1 11 0 10) (.cons 4 (.L 0 7 1 7 0 11
  0 6 0 10) (.cons 7 (.L 0 1 0 7 0 6 1 11 0 10) (.cons 8 (.L 0 1 0 6 1 11 0 8 0 10) (.cons 9 (.L 0 1 0 6 1
  11 0 9 0 10) .nil))))))) (.cons 10 (.L 1 5 5 6 5 10 1 11 1 10) .nil))))))))) (.cons 7 (.C 1 (.cons 1 (.L
  0 1 0 4 1 11 0 11 0 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 10 0 11) (.cons 3 (.L 0 1 1 11 0 8 0
  10 0 11) (.cons 5 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 6 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 8 (.L 0 1 1
  10 1 11 0 10 0 11) (.cons 9 (.L 0 1 0 4 1 10 0 10 0 11) .nil))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 9
  0 9 1 11 0 11) (.cons 3 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 5 (.L 0 1 0 6 0 10 1 11 0 11) (.cons 6 (.L 0
  7 0 5 0 4 0 10 0 11) (.cons 8 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 9 (.L 0 2 2 11 0 10 0 7 0 9) .nil)))))))
  (.cons 5 (.V 1 (.cons 2 (.L 0 1 0 10 0 9 1 9 1 11) (.cons 3 (.L 0 3 0 4 0 10 0 8 0 11) (.cons 5 (.C 2 (.cons
  2 (.L 0 1 1 10 0 9 1 9 1 11) (.cons 4 (.L 0 2 0 9 0 10 2 11 0 11) (.cons 7 (.L 0 1 0 5 0 4 1 10 1 11) (.cons
  9 (.L 0 1 0 4 1 6 0 9 1 11) .nil))))) (.cons 6 (.L 0 4 0 1 0 10 0 6 0 7) (.cons 8 (.L 0 3 3 11 0 11 0 8
  0 7) (.cons 9 (.L 0 2 2 11 0 10 0 7 0 9) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 2 11 0 4 0 9 0 11)
  (.cons 3 (.L 0 3 3 11 0 4 0 8 0 11) (.cons 5 (.L 0 4 0 6 0 5 0 10 0 7) (.cons 6 (.L 0 7 0 1 0 5 0 4 0 11)
  (.cons 8 (.L 0 3 3 11 0 10 0 8 0 7) (.cons 9 (.L 0 2 2 4 2 11 0 7 0 9) .nil))))))) (.cons 7 (.V 1 (.cons
  2 (.L 0 1 0 10 1 9 0 11 1 11) (.cons 3 (.L 0 3 0 10 0 4 0 8 0 11) (.cons 5 (.L 0 7 0 10 0 6 0 4 0 11) (.cons
  6 (.L 0 1 0 6 0 10 0 11 1 11) (.cons 8 (.L 0 1 1 3 0 10 0 11 1 11) (.cons 9 (.L 0 1 0 7 0 10 0 9 0 11) .nil)))))))
  (.cons 9 (.V 1 (.cons 2 (.L 0 1 1 9 0 11 1 11 0 10) (.cons 3 (.L 0 1 1 8 0 11 1 11 0 10) (.cons 5 (.L 0
  6 0 5 0 11 0 7 0 10) (.cons 6 (.L 0 1 0 6 0 11 1 11 0 10) (.cons 8 (.L 0 1 0 11 1 11 0 8 0 10) (.cons 9
  (.L 0 1 1 10 0 11 0 9 0 10) .nil))))))) (.cons 10 (.C 2 (.cons 2 (.L 0 1 1 9 0 11 0 7 0 10) (.cons 4 (.L
  0 1 0 9 0 11 0 7 0 10) (.cons 5 (.L 0 1 1 4 0 11 0 7 0 10) (.cons 6 (.L 0 1 0 9 0 11 0 7 0 10) (.cons 7
  (.L 0 1 0 9 0 11 0 7 0 10) (.cons 9 (.L 0 1 0 11 0 9 0 7 0 10) .nil))))))) .nil))))))))) (.cons 8 (.C 1
  (.cons 1 (.L 0 1 1 11 1 10 0 11 0 10) (.cons 2 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 4 (.V 1 (.cons 2 (.L
  0 1 1 9 0 9 1 11 0 11) (.cons 4 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 5 (.L 0 6 0 5 0 10 0 11 0 8) (.cons
  6 (.L 0 8 0 5 0 3 0 10 0 11) (.cons 7 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 9 (.L 0 2 0 10 0 11 0 9 0 8) .nil)))))))
  (.cons 5 (.V 1 (.cons 2 (.L 0 2 2 11 0 10 0 9 0 11) (.cons 4 (.L 0 3 0 4 0 10 0 11 0 8) (.cons 5 (.L 0 1
  1 10 0 10 1 11 0 11) (.cons 6 (.L 0 1 1 10 0 10 1 11 0 11) (.cons 7 (.L 0 1 0 3 0 10 1 11 0 11) (.cons 9
  (.L 0 2 0 10 0 11 0 9 0 8) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 3 0 10 0 9 0 11) (.cons 4 (.L 0
  3 0 4 0 11 0 10 0 8) (.cons 5 (.L 0 3 0 5 0 11 0 10 0 8) (.cons 6 (.L 0 1 0 6 0 8 0 10 0 11) (.cons 7 (.L
  0 3 0 11 0 10 0 7 0 8) (.cons 9 (.L 0 1 0 8 0 10 0 9 0 11) .nil))))))) (.cons 7 (.V 1 (.cons 2 (.L 0 1 0
  10 0 8 0 11 1 11) (.cons 4 (.L 0 1 0 10 0 8 0 11 1 11) (.cons 5 (.L 0 1 0 10 0 8 0 11 1 11) (.cons 6 (.L
  0 3 0 11 0 6 0 10 0 8) (.cons 7 (.L 0 1 0 10 0 8 0 11 1 11) (.cons 9 (.L 0 1 0 8 0 9 0 11 1 11) .nil)))))))
  (.cons 9 (.L 0 1 0 11 1 11 0 8 0 10) (.cons 10 (.L 0 1 1 3 0 11 0 8 0 10) .nil))))))))) .nil))))))

private lemma check_12_3 : checkCert 12 3 [(0, 3), (11, 8)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 3 && x != 8)) cert_12_3 = true := rfl

private def cert_12_4 : Cert :=
  .V 0 (.cons 4 (.C 1 (.cons 1 (.L 0 1 1 10 0 7 0 11 0 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 11 0
  10) (.cons 3 (.L 0 1 1 11 0 8 0 11 0 10) (.cons 5 (.L 0 1 1 10 1 11 0 11 0 10) (.cons 6 (.L 0 1 1 10 1 11
  0 11 0 10) (.cons 8 (.L 0 8 0 3 0 7 0 11 0 10) (.cons 9 (.L 0 1 1 10 1 11 0 11 0 10) .nil))))))) (.cons
  3 (.V 1 (.cons 2 (.L 0 2 2 11 0 7 0 11 0 9) (.cons 3 (.L 0 1 1 11 0 7 0 10 0 11) (.cons 5 (.L 0 1 1 11 0
  7 0 10 0 11) (.cons 6 (.L 0 1 1 11 0 7 0 10 0 11) (.cons 8 (.L 0 1 1 11 0 7 0 10 0 11) (.cons 9 (.L 0 1
  1 11 0 7 0 10 0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 2 2 11 0 7 0 11 0 9) (.cons 3 (.L 0 3 0 10
  0 8 0 7 0 11) (.cons 5 (.L 0 1 0 4 0 10 1 11 0 11) (.cons 6 (.L 0 4 4 10 0 5 0 10 0 7) (.cons 8 (.L 0 8
  0 3 0 10 0 7 0 11) (.cons 9 (.L 1 4 1 2 1 10 1 11 1 7) .nil))))))) (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 10
  0 7 0 11 0 9) (.cons 3 (.L 3 4 4 7 3 11 3 8 3 7) (.cons 5 (.L 0 4 4 6 0 10 0 6 0 7) (.cons 6 (.L 0 1 0 5
  0 4 1 11 0 11) (.cons 8 (.L 0 8 0 3 0 10 0 7 0 11) (.cons 9 (.V 2 (.cons 3 (.L 0 1 1 7 0 9 1 11 0 11) (.cons
  5 (.L 0 1 0 7 0 9 1 11 0 11) (.cons 6 (.L 0 1 0 7 0 9 1 11 0 11) (.cons 8 (.L 0 1 1 7 0 9 1 11 0 11) .nil)))))
  .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 2 0 10 0 7 0 11 0 9) (.cons 3 (.L 0 1 0 4 1 11 0 11 0 10) (.cons
  5 (.L 1 4 1 10 1 6 1 11 1 7) (.cons 6 (.L 1 4 1 10 1 5 1 11 1 7) (.cons 8 (.L 0 1 1 11 0 8 0 11 0 10) (.cons
  9 (.L 2 7 4 7 2 4 2 10 2 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1 0 4 1 9 1 11 0 10) (.cons 3 (.L
  0 3 0 10 0 8 0 7 0 11) (.cons 5 (.L 0 5 0 10 0 6 0 7 0 11) (.cons 6 (.C 2 (.cons 3 (.L 0 1 0 6 1 11 0 11
  0 10) (.cons 5 (.L 0 1 0 6 1 11 0 11 0 10) (.cons 6 (.L 0 1 0 6 1 11 0 11 0 10) (.cons 8 (.L 0 1 1 11 0
  9 0 11 0 10) .nil))))) (.cons 8 (.L 0 1 1 11 0 11 0 8 0 10) (.cons 9 (.L 0 1 1 11 0 11 0 9 0 10) .nil)))))))
  (.cons 10 (.C 2 (.cons 2 (.L 0 1 1 9 1 10 0 4 0 10) (.cons 3 (.L 0 2 2 11 0 10 0 9 0 11) (.cons 5 (.L 0
  2 2 10 2 11 0 10 0 11) (.cons 6 (.L 0 1 1 10 0 9 0 4 0 10) (.cons 8 (.L 0 2 2 11 0 9 0 11 0 10) (.cons 9
  (.L 0 1 1 10 0 4 0 9 0 10) .nil))))))) .nil))))))))) (.cons 5 (.C 1 (.cons 1 (.L 0 1 1 11 1 10 0 11 0 10)
  (.cons 2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 11 0 10) (.cons 3 (.L 0 1 0 6 0 8 0 11 0 10) (.cons 4 (.L 0 1
  0 7 0 6 0 11 0 10) (.cons 7 (.L 0 1 1 11 0 6 0 11 0 10) (.cons 8 (.L 0 1 1 11 0 6 0 11 0 10) (.cons 9 (.L
  0 1 0 9 0 6 0 11 0 10) .nil))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 1 1 10 1 11 0 10 0 11) (.cons 3 (.L 0 3
  0 6 0 8 0 10 0 11) (.cons 4 (.L 0 1 1 7 1 11 0 10 0 11) (.cons 7 (.L 0 6 0 10 0 11 0 5 0 7) (.cons 8 (.L
  0 5 0 3 0 6 0 10 0 11) (.cons 9 (.L 0 1 1 9 1 10 0 10 0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1
  0 10 0 9 1 11 0 11) (.cons 3 (.L 0 1 0 6 0 8 0 10 0 11) (.cons 4 (.L 0 1 0 4 0 10 1 11 0 11) (.cons 7 (.L
  0 1 1 5 1 4 1 11 0 11) (.cons 8 (.L 0 1 0 6 0 10 1 11 0 11) (.cons 9 (.L 0 1 0 6 0 9 0 10 0 11) .nil)))))))
  (.cons 6 (.V 1 (.cons 2 (.L 0 5 0 10 0 6 0 11 0 9) (.cons 3 (.L 0 3 0 10 0 6 0 8 0 11) (.cons 4 (.L 0 4
  4 7 0 10 0 6 0 11) (.cons 7 (.L 0 5 0 4 0 10 0 6 0 11) (.cons 8 (.L 0 5 0 3 0 10 0 6 0 11) (.cons 9 (.L
  0 5 0 2 0 10 0 6 0 11) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 2 0 10 0 6 0 11 0 9) (.cons 3 (.L 0 3 0
  10 0 6 0 8 0 11) (.cons 4 (.L 0 1 1 4 1 7 1 11 0 10) (.cons 7 (.L 0 4 4 7 1 4 0 5 0 10) (.cons 8 (.L 0 1
  0 5 1 11 0 8 0 10) (.cons 9 (.L 0 6 0 11 0 5 0 10 0 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1 0 5 1
  11 0 11 0 10) (.cons 3 (.L 0 3 0 10 0 6 0 8 0 11) (.cons 4 (.L 0 1 0 5 1 11 0 11 0 10) (.cons 7 (.L 0 1
  1 11 0 7 0 11 0 10) (.cons 8 (.L 0 1 1 11 0 11 0 8 0 10) (.cons 9 (.L 0 1 0 5 0 11 0 9 0 10) .nil)))))))
  (.cons 10 (.C 2 (.cons 2 (.L 0 1 1 9 1 10 0 5 0 10) (.cons 3 (.L 0 5 0 1 0 9 0 6 0 11) (.cons 5 (.L 0 5
  0 1 0 9 0 6 0 11) (.cons 6 (.L 0 5 0 1 0 9 0 6 0 11) (.cons 8 (.L 0 6 0 11 0 9 0 5 0 10) (.cons 9 (.L 0
  9 1 9 0 10 0 6 0 11) .nil))))))) .nil))))))))) (.cons 6 (.C 1 (.cons 1 (.L 0 1 1 10 0 5 0 11 0 10) (.cons
  2 (.V 1 (.cons 2 (.L 0 1 0 5 0 9 0 11 0 10) (.cons 3 (.L 0 1 1 11 0 8 0 11 0 10) (.cons 4 (.L 0 1 1 11 0
  7 0 11 0 10) (.cons 7 (.L 0 1 0 5 1 11 0 11 0 10) (.cons 8 (.L 0 5 0 10 0 11 0 6 0 8) (.cons 9 (.L 0 1 0
  5 1 11 0 11 0 10) .nil))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 0 5 0 10 0 11 0 9) (.cons 3 (.L 0 1 1 11 0
  8 0 10 0 11) (.cons 4 (.L 0 1 1 7 1 11 0 10 0 11) (.cons 7 (.L 0 5 0 10 0 11 0 7 0 6) (.cons 8 (.L 1 6 1
  3 1 5 1 10 1 11) (.cons 9 (.L 0 1 1 10 1 11 0 10 0 11) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 6 0 10
  0 5 0 11 0 9) (.cons 3 (.L 0 1 0 8 0 10 1 11 0 11) (.cons 4 (.L 0 1 0 4 1 6 1 11 0 11) (.cons 7 (.L 0 1
  1 4 0 10 1 11 0 11) (.cons 8 (.L 0 5 0 10 0 11 0 6 0 8) (.cons 9 (.L 0 1 0 9 0 10 1 11 0 11) .nil)))))))
  (.cons 6 (.V 1 (.cons 2 (.L 0 2 0 10 0 5 0 11 0 9) (.cons 3 (.L 0 3 0 10 0 5 0 8 0 11) (.cons 4 (.L 0 4
  4 7 0 10 0 5 0 11) (.cons 7 (.L 0 5 0 10 0 11 0 7 0 6) (.cons 8 (.L 0 5 0 10 0 11 0 6 0 8) (.cons 9 (.L
  0 5 0 10 0 11 0 6 0 9) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 2 0 10 0 5 0 11 0 9) (.cons 3 (.L 0 5 0
  3 0 11 0 6 0 10) (.cons 4 (.L 0 1 1 4 1 7 1 11 0 10) (.cons 7 (.L 0 5 0 11 0 7 0 6 0 10) (.cons 8 (.L 1
  5 1 11 1 10 1 6 1 8) (.cons 9 (.L 0 5 0 11 0 6 0 10 0 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1 0 9
  1 9 0 11 0 10) (.cons 3 (.L 0 1 1 11 0 6 0 11 0 10) (.cons 4 (.L 0 1 1 11 0 6 0 11 0 10) (.cons 7 (.L 0
  1 0 7 0 6 0 11 0 10) (.cons 8 (.L 0 1 0 6 0 11 0 8 0 10) (.cons 9 (.L 0 1 0 6 0 11 0 9 0 10) .nil)))))))
  (.cons 10 (.L 1 5 5 6 1 11 1 6 1 10) .nil))))))))) (.cons 7 (.C 1 (.cons 1 (.L 0 1 0 4 1 10 0 11 0 10) (.cons
  2 (.V 1 (.cons 2 (.L 0 1 1 11 0 9 0 11 0 10) (.cons 3 (.L 0 1 1 11 0 8 0 11 0 10) (.cons 5 (.L 0 1 1 10
  1 11 0 11 0 10) (.cons 6 (.L 0 1 1 10 1 11 0 11 0 10) (.cons 8 (.L 0 4 0 10 0 11 0 8 0 7) (.cons 9 (.L 0
  1 1 10 1 11 0 11 0 10) .nil))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 2 11 0 10 0 11 0 9) (.cons 3 (.L 0 1
  1 11 0 8 0 10 0 11) (.cons 5 (.L 0 4 0 10 0 5 0 11 0 7) (.cons 6 (.L 0 4 0 10 0 6 0 11 0 7) (.cons 8 (.L
  0 1 1 10 1 11 0 10 0 11) (.cons 9 (.L 0 4 0 10 0 11 0 7 0 9) .nil))))))) (.cons 5 (.V 1 (.cons 2 (.L 0 1
  0 10 0 9 1 11 0 11) (.cons 3 (.L 0 3 0 4 0 10 0 8 0 11) (.cons 5 (.L 0 1 0 5 0 4 1 11 0 11) (.cons 6 (.L
  0 1 0 4 0 10 1 11 0 11) (.cons 8 (.L 0 4 0 10 0 11 0 8 0 7) (.cons 9 (.L 1 4 1 10 1 11 1 7 1 9) .nil)))))))
  (.cons 6 (.V 1 (.cons 2 (.L 0 2 2 11 0 4 0 11 0 9) (.cons 3 (.L 0 4 0 3 0 10 0 11 0 7) (.cons 5 (.L 0 4
  0 5 0 10 0 11 0 7) (.cons 6 (.L 0 1 0 4 1 5 1 11 0 11) (.cons 8 (.L 0 4 0 10 0 11 0 8 0 7) (.cons 9 (.L
  0 4 0 10 0 11 0 7 0 9) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 0 1 1 11 0 7 0 11 0 10) (.cons 3 (.L 0 1
  1 11 0 7 0 11 0 10) (.cons 5 (.L 0 1 1 11 0 7 0 11 0 10) (.cons 6 (.L 0 1 1 11 0 7 0 11 0 10) (.cons 8 (.L
  0 1 1 11 0 7 0 11 0 10) (.cons 9 (.L 0 4 0 11 0 10 0 7 0 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1
  1 9 1 11 0 11 0 10) (.cons 3 (.L 0 4 0 3 0 11 0 7 0 10) (.cons 5 (.L 0 4 0 5 0 11 0 7 0 10) (.cons 6 (.L
  0 4 0 6 0 11 0 7 0 10) (.cons 8 (.L 0 1 1 11 0 11 0 8 0 10) (.cons 9 (.L 0 1 1 9 1 11 0 9 0 10) .nil)))))))
  (.cons 10 (.L 1 4 1 11 4 10 1 7 1 10) .nil))))))))) .nil))))

private lemma check_12_4 : checkCert 12 4 [(0, 4), (11, 7)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 4 && x != 7)) cert_12_4 = true := rfl

private def cert_12_5 : Cert :=
  .V 0 (.cons 5 (.C 1 (.cons 1 (.L 0 1 1 10 0 6 0 11 0 10) (.cons 2 (.V 1 (.cons 2 (.L 0 1 0 6 0 11 0 9 0
  10) (.cons 3 (.L 0 1 0 6 0 8 0 11 0 10) (.cons 4 (.L 0 1 0 7 0 6 0 11 0 10) (.cons 7 (.L 0 1 1 10 0 6 0
  11 0 10) (.cons 8 (.L 0 1 1 11 0 6 0 11 0 10) (.cons 9 (.L 0 1 1 11 0 6 0 11 0 10) .nil))))))) (.cons 3
  (.V 1 (.cons 2 (.L 0 2 0 6 0 11 0 10 0 9) (.cons 3 (.L 0 1 1 11 0 8 0 10 0 11) (.cons 4 (.L 0 1 1 5 1 11
  0 10 0 11) (.cons 7 (.L 0 4 0 10 0 5 0 7 0 11) (.cons 8 (.L 0 1 0 8 1 11 0 10 0 11) (.cons 9 (.L 0 2 0 10
  0 5 0 11 0 9) .nil))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 1 1 11 0 10 0 9 0 11) (.cons 3 (.L 1 5 1 10 1 11
  1 6 1 8) (.cons 4 (.L 0 1 0 5 1 11 0 10 0 11) (.cons 7 (.L 0 1 0 4 0 7 0 10 0 11) (.cons 8 (.L 0 1 0 5 1
  11 0 10 0 11) (.cons 9 (.V 2 (.cons 3 (.L 0 1 0 6 0 8 1 11 0 11) (.cons 4 (.L 0 1 0 5 1 9 1 11 0 11) (.cons
  7 (.L 0 1 1 6 1 9 1 11 0 11) (.cons 8 (.L 0 1 1 6 1 9 1 11 0 11) .nil))))) .nil))))))) (.cons 7 (.V 1 (.cons
  2 (.L 0 2 0 10 0 6 0 11 0 9) (.cons 3 (.L 1 6 1 3 1 11 1 10 1 5) (.cons 4 (.L 0 1 0 4 0 7 1 10 0 10) (.cons
  7 (.L 0 1 1 4 0 6 1 10 0 10) (.cons 8 (.L 0 3 0 5 0 10 0 11 0 8) (.cons 9 (.L 0 2 0 5 0 10 0 11 0 9) .nil)))))))
  (.cons 8 (.V 1 (.cons 2 (.L 1 6 1 2 1 11 1 5 1 10) (.cons 3 (.L 0 1 1 6 0 8 1 11 0 10) (.cons 4 (.L 1 6
  1 4 1 11 1 5 1 10) (.cons 7 (.L 0 4 0 5 0 7 0 11 0 10) (.cons 8 (.L 0 1 0 5 1 11 0 8 0 10) (.cons 9 (.L
  0 2 0 5 0 11 0 10 0 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1 1 9 1 10 1 11 0 10) (.cons 3 (.L 0 3
  0 10 0 6 0 8 0 11) (.cons 4 (.C 2 (.cons 3 (.L 0 1 0 9 1 11 0 5 0 10) (.cons 4 (.L 0 1 0 4 1 11 0 5 0 10)
  (.cons 7 (.L 0 1 0 4 1 11 0 5 0 10) (.cons 8 (.L 0 1 1 11 0 5 0 9 0 10) .nil))))) (.cons 7 (.L 1 6 1 11
  1 7 1 5 1 10) (.cons 8 (.L 0 3 0 5 0 11 0 8 0 10) (.cons 9 (.L 0 1 1 11 0 5 0 9 0 10) .nil))))))) (.cons
  10 (.L 0 1 1 11 0 5 0 11 0 10) .nil))))))))) (.cons 6 (.C 1 (.cons 1 (.L 0 1 1 11 1 10 0 11 0 10) (.cons
  2 (.V 1 (.cons 2 (.L 0 1 1 11 0 11 0 9 0 10) (.cons 3 (.L 0 1 1 11 0 8 0 11 0 10) (.cons 4 (.L 0 1 0 5 0
  7 0 11 0 10) (.cons 7 (.L 0 1 1 11 0 5 0 11 0 10) (.cons 8 (.L 0 3 0 10 0 6 0 11 0 8) (.cons 9 (.L 0 1 1
  11 0 5 0 11 0 10) .nil))))))) (.cons 3 (.V 1 (.cons 2 (.L 0 2 0 5 0 11 0 10 0 9) (.cons 3 (.L 0 1 1 11 0
  8 0 10 0 11) (.cons 4 (.L 0 4 0 5 0 7 0 11 0 10) (.cons 7 (.L 0 6 0 4 0 5 0 11 0 10) (.cons 8 (.L 0 1 0
  5 1 11 0 10 0 11) (.cons 9 (.L 0 2 0 10 0 6 0 11 0 9) .nil))))))) (.cons 4 (.V 1 (.cons 2 (.L 0 2 0 5 0
  10 0 11 0 9) (.cons 3 (.L 0 3 0 5 0 10 0 8 0 11) (.cons 4 (.L 0 4 0 5 0 7 0 10 0 11) (.cons 7 (.L 0 1 0
  7 1 11 0 10 0 11) (.cons 8 (.L 0 5 0 10 0 11 0 6 0 8) (.cons 9 (.L 0 2 0 10 0 6 0 11 0 9) .nil))))))) (.cons
  7 (.V 1 (.cons 2 (.L 0 5 0 2 0 11 0 10 0 6) (.cons 3 (.L 0 3 0 10 0 5 0 8 0 11) (.cons 4 (.L 0 1 0 4 0 7
  1 10 0 10) (.cons 7 (.L 0 1 1 4 1 5 1 10 0 10) (.cons 8 (.L 0 3 3 8 0 6 0 11 0 8) (.cons 9 (.L 0 5 0 11
  0 10 0 6 0 9) .nil))))))) (.cons 8 (.V 1 (.cons 2 (.L 1 5 1 2 1 11 1 10 1 6) (.cons 3 (.L 0 3 3 5 0 5 0
  8 0 11) (.cons 4 (.L 0 5 0 4 0 11 0 6 0 10) (.cons 7 (.L 0 4 0 7 0 6 0 11 0 10) (.cons 8 (.L 0 3 0 6 0 11
  0 8 0 10) (.cons 9 (.L 0 2 0 6 0 11 0 10 0 9) .nil))))))) (.cons 9 (.V 1 (.cons 2 (.L 0 1 1 10 1 11 0 6
  0 10) (.cons 3 (.L 0 3 0 10 0 5 0 8 0 11) (.cons 4 (.L 0 5 0 4 0 11 0 6 0 10) (.cons 7 (.L 0 1 1 11 0 7
  0 6 0 10) (.cons 8 (.L 0 1 1 11 0 6 0 8 0 10) (.cons 9 (.L 0 1 1 11 0 6 0 9 0 10) .nil))))))) (.cons 10
  (.L 0 1 1 11 0 6 0 11 0 10) .nil))))))))) .nil))

private lemma check_12_5 : checkCert 12 5 [(0, 5), (11, 6)]
    ((List.range 12).filter (fun x => x != 0 && x != 11))
    ((List.range 12).filter (fun x => x != 5 && x != 6)) cert_12_5 = true := rfl

private lemma solve_12 (σ : Equiv.Perm (Fin 12))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 12 σ := by
  apply wlog_d4 (by omega) ⟨6, rfl⟩ σ hsym
  intro τ hsym hlt hd1 hd2
  have hcases : (τ ⟨0, by omega⟩).val = 0 ∨ (τ ⟨0, by omega⟩).val = 1 ∨ (τ ⟨0, by omega⟩).val = 2 ∨ (τ ⟨0, by omega⟩).val = 3 ∨ (τ ⟨0, by omega⟩).val = 4 ∨ (τ ⟨0, by omega⟩).val = 5 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0
  · exact solve_v0 12 0 ⟨6, rfl⟩ (by omega) cert_12_0 check_12_0 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 12 1 ⟨6, rfl⟩ (by omega) cert_12_1 check_12_1 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 12 2 ⟨6, rfl⟩ (by omega) cert_12_2 check_12_2 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 12 3 ⟨6, rfl⟩ (by omega) cert_12_3 check_12_3 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 12 4 ⟨6, rfl⟩ (by omega) cert_12_4 check_12_4 τ hsym h0 ⟨by omega, by omega⟩
  · exact solve_v0 12 5 ⟨6, rfl⟩ (by omega) cert_12_5 check_12_5 τ hsym h0 ⟨by omega, by omega⟩


private theorem solve_even_small :
    ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 13 → ∀ σ : Equiv.Perm (Fin n),
      Fin.revPerm * σ * Fin.revPerm = σ → HasGoodSwap n σ := by
  intro n heven h6 h13 σ hsym
  obtain ⟨m, rfl⟩ := heven
  have hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · exact solve_6 σ hsym
  · exact solve_8 σ hsym
  · exact solve_10 σ hsym
  · exact solve_12 σ hsym

end OMA_a320574_Even_Small_Aux

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n heven h6 h13 σ hsym
  exact OMA_a320574_Even_Small_Aux.solve_even_small n heven h6 h13 σ hsym
