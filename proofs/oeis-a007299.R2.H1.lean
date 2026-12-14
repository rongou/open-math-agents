import OMAReductions.R_oeis_a007299_R2

-- Adapted from these merged open-math-agents main files, under Apache-2.0:
-- proofs/Hadamard.HadamardConjecture.variants.first_cases.lean, credit @koolkao;
-- proofs/Hadamard.HadamardConjecture.variants.167.lean;
-- reductions/Hadamard.HadamardConjecture.R2.lean, credit @RequirePants.
-- Main snapshot: 15a200a6aec853255730f276e1325bd6a72ac4db.
-- Numeric certificates: Hadamard Matrix Explorer v64, December 2026,
-- https://www.math74.com/Hadamard/Data/Hadamard-Data.zip
-- New orders: Claude, with Erisa Hasani, Abhinav Nellore and Rachel Ward,
-- https://hexagonmath.org/2611.00637v1, CC0 1.0.

-- Adapted from main proofs/Hadamard.HadamardConjecture.variants.first_cases.lean
-- Original credit: @koolkao. Licensed under Apache-2.0.

open Matrix Finset
namespace LTSHad
def IsHad {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

/-- There is an integer Hadamard matrix of order `n`. -/
def HexI (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHad H

lemma hexI_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (h : IsHad H) :
    HexI (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨Matrix.reindex e e H, fun i j => by simpa using h.1 (e.symm i) (e.symm j), ?_⟩
  rw [Fintype.card_fin]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  have := congrFun (congrFun h.2 (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
  rw [this]
  simp [Matrix.smul_apply, Matrix.one_apply]

lemma hexI_congr {m n : ℕ} (h : m = n) (hm : HexI m) : HexI n := h ▸ hm

section GS

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Periodic cross-correlation. -/
def corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

/-- Convolution. -/
def conv (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

lemma sumS1 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sumS2 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma sumS3 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

lemma sumS4 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

lemma corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

lemma conv_comm (f g : G → ℤ) (t : G) : conv g f t = conv f g t := by
  unfold conv
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight t)) _ _ (fun w => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; ring

/-- The Goethals–Seidel array, entrywise, for group-developed blocks. -/
def gsE (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
    ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
    ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
    ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]

def gs (a b c d : G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun p q => gsE a b c d p.1 q.1 p.2 q.2

/-- Hypotheses on four `±1` sequences: total periodic autocorrelation vanishes off zero. -/
structure GSQuad (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = 0

lemma corr_self_zero {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
  have : ∀ w, f w * f w = 1 := by
    intro w; rcases h w with h1 | h1 <;> simp [h1]
  simp only [corr, add_zero, this]
  simp

lemma corr_self_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
  rw [← corr_swap]

theorem gs_isHad {a b c d : G → ℤ} (h : GSQuad a b c d) : IsHad (gs a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨k, z⟩
    obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
    obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
    obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
    simp only [gs]
    fin_cases i <;> fin_cases k <;> simp [gsE] <;> omega
  · have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℤ) else 0 := by
      intro s
      split_ifs with hs
      · subst hs
        rw [corr_self_zero (fun x => (h.pm x).1), corr_self_zero (fun x => (h.pm x).2.1),
          corr_self_zero (fun x => (h.pm x).2.2.1), corr_self_zero (fun x => (h.pm x).2.2.2)]
        ring
      · exact h.paf s hs
    ext ⟨i, x⟩ ⟨j, y⟩
    have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← corr_self_neg]; congr 1; abel
    have ht := tot (-1 • y + x)
    have hiff : (-1 • y + x = 0) ↔ x = y := by
      constructor
      · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
      · rintro rfl; abel
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      gs, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;>
      simp only [gsE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sumS1, sumS2, sumS3, sumS4] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a, conv_comm c b, conv_comm d b,
        conv_comm d c]) <;> abel_nf
    all_goals first
      | (simp only [false_and, if_false, smul_zero, Fin.isValue]; done)
      | (simp only [key, true_and, Fin.isValue]
         by_cases hxy : x = y
         · simp only [hxy, if_true] at ht ⊢
           rw [if_pos (by abel)] at ht
           simp only [smul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
           linarith
         · simp only [hxy, if_false, smul_zero] at ht ⊢
           rw [if_neg (fun h0 => hxy (hiff.mp h0))] at ht
           linarith)

end GS
def sg (N i : ℕ) : ℤ := if N.testBit i then -1 else 1

lemma sg_pm (N i : ℕ) : sg N i = 1 ∨ sg N i = -1 := by
  unfold sg; split_ifs <;> simp

section Spence

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The inner Goethals–Seidel-type array used in the bordered construction. -/
def gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
    ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => -d (z + x), fun x z => c (z + x)],
    ![fun x z => -c (-z + -x), fun x z => d (z + x), fun x z => a (z + -x), fun x z => -b (z + x)],
    ![fun x z => -d (-z + -x), fun x z => -c (z + x), fun x z => b (z + x), fun x z => a (z + -x)]]

lemma gsV_prod (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
    ∑ k, ∑ z, gsV a b c d i k x z * gsV a b c d j k y z =
      if i = j then corr a a (-1 • y + x) + corr b b (-1 • y + x) + corr c c (-1 • y + x) +
        corr d d (-1 • y + x) else 0 := by
  have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
    rw [← corr_self_neg]; congr 1; abel
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [gsV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
      Finset.sum_neg_distrib, neg_neg, sumS1, sumS2, sumS3, sumS4] <;>
    (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
      corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a, conv_comm c b, conv_comm d b,
      conv_comm d c]) <;> abel_nf <;> (try simp only [key]) <;>
    (try simp only [Fin.isValue, if_true, if_false, ite_true, ite_false, ↓reduceIte]) <;> abel

lemma sum_comp_add (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

lemma sum_comp_neg_add (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
  Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun _ => rfl)

def TL : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
def TR : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
def BL : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

/-- The bordered array. -/
def spenceM (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ
  | .inl r, .inl l => TL r l
  | .inl r, .inr kz => TR r kz.1
  | .inr ix, .inl l => BL ix.1 l
  | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2

structure SpenceQuad (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = -4
  sa : ∑ x, a x = 0
  sb : ∑ x, b x = 0
  sc : ∑ x, c x = 0
  sd : ∑ x, d x = 2

theorem spence_isHad {a b c d : G → ℤ} (h : SpenceQuad a b c d) : IsHad (spenceM a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [spenceM, TL]
    · fin_cases r <;> fin_cases k <;> simp [spenceM, TR]
    · fin_cases i <;> fin_cases l <;> simp [spenceM, BL]
    · obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
      obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
      obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
      simp only [spenceM]
      fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega
  · have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * Fintype.card G := by
      simp [Fintype.card_sum, Fintype.card_prod]
    have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℤ) else -4 := by
      intro s
      split_ifs with hs
      · subst hs
        rw [corr_self_zero (fun x => (h.pm x).1), corr_self_zero (fun x => (h.pm x).2.1),
          corr_self_zero (fun x => (h.pm x).2.2.1), corr_self_zero (fun x => (h.pm x).2.2.2)]
        ring
      · exact h.paf s hs
    have hiff : ∀ x y : G, (-1 • y + x = 0) ↔ x = y := by
      intro x y
      constructor
      · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
      · rintro rfl; abel
    rw [hcard]
    ext (r | ⟨i, x⟩) (l | ⟨j, y⟩)
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, spenceM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, spenceM, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_comp_add, sum_comp_neg_add, h.sa, h.sb, h.sc,
          h.sd] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, spenceM, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_comp_add, sum_comp_neg_add, h.sa, h.sb, h.sc,
          h.sd, neg_mul, one_mul] <;> norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, spenceM,
        Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, Prod.mk.injEq]
      rw [Fintype.sum_prod_type, gsV_prod]
      rw [Fin.sum_univ_four]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, true_and]
        rw [tot]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos ((hiff x x).mpr rfl), if_pos rfl]
          fin_cases i <;> simp [BL]
        · rw [if_neg (fun h0 => hxy ((hiff x y).mp h0)), if_neg hxy]
          fin_cases i <;> simp [BL]
      · simp only [hij, if_false, false_and, smul_zero, add_zero]
        fin_cases i <;> fin_cases j <;> simp [BL] at hij ⊢

end Spence

end LTSHad

-- Adapted from main proofs/Hadamard.HadamardConjecture.variants.167.lean
-- Licensed under Apache-2.0. Additional packed cyclic certificate lemmas by this task.

namespace LTSHad
open scoped BigOperators
open Finset
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => 1024 * spread n (a / 2) + a % 2

def distBits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => distBits n (a / 2) (b / 2) + (if a % 2 = b % 2 then 0 else 1)

theorem dist_le (n a b : ℕ) : distBits n a b ≤ n := by
  induction n generalizing a b with
  | zero => simp [distBits]
  | succ n ih =>
    have := ih (a / 2) (b / 2)
    simp only [distBits]
    split <;> omega

theorem certificate (n a b : ℕ) (hn : n < 1023) :
    (spread n a ^^^ spread n b) % 1023 = distBits n a b := by
  induction n generalizing a b with
  | zero => simp [spread, distBits]
  | succ n ih =>
    let x := spread (n+1) a ^^^ spread (n+1) b
    let d := if a % 2 = b % 2 then 0 else 1
    have hq : x / 1024 = spread n (a/2) ^^^ spread n (b/2) := by
      change (_ ^^^ _) / 2^10 = _
      rw [Nat.xor_div_two_pow]
      change (1024 * _ + a % 2) / 1024 ^^^ (1024 * _ + b % 2) / 1024 = _
      rw [show (1024 * spread n (a/2) + a%2) / 1024 = spread n (a/2) by omega,
          show (1024 * spread n (b/2) + b%2) / 1024 = spread n (b/2) by omega]
    have hr : x % 1024 = d := by
      change (_ ^^^ _) % 2^10 = _
      rw [Nat.xor_mod_two_pow]
      change (1024 * _ + a % 2) % 1024 ^^^ (1024 * _ + b % 2) % 1024 = _
      rw [show (1024 * spread n (a/2) + a%2) % 1024 = a%2 by omega,
          show (1024 * spread n (b/2) + b%2) % 1024 = b%2 by omega]
      dsimp [d]
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> rw [ha,hb] <;> decide
    have hp := ih (a/2) (b/2) (by omega)
    have hle := dist_le n (a/2) (b/2)
    have hd : d ≤ 1 := by dsimp [d]; split <;> decide
    change x % 1023 = distBits n (a/2) (b/2) + d
    rw [← hq] at hp
    omega

def signAt (a : ℕ) (i : ℕ) : ℤ := if a.testBit i then -1 else 1

theorem dotBits (n a b : ℕ) :
    ∑ i : Fin n, signAt a i * signAt b i = (n : ℤ) - 2 * distBits n a b := by
  induction n generalizing a b with
  | zero => simp [distBits]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hstep (x i : ℕ) : signAt x (i+1) = signAt (x/2) i := by
      simp only [signAt, Nat.testBit_succ]
    simp only [Fin.val_succ, hstep, ih]
    simp only [distBits, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_succ]
    simp only [signAt, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> simp [ha,hb] <;> ring
def digitMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 1024*digitMask n + 1

theorem digitMask_formula (n : ℕ) : digitMask n = (1024^n - 1) / 1023 := by
  suffices h : 1023*digitMask n + 1 = 1024^n by omega
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih, digitMask]; ring

theorem binary_witness (n a : ℕ) (h : a &&& digitMask n = a) :
    ∃ b, spread n b = a := by
  induction n generalizing a with
  | zero =>
    simp only [digitMask, Nat.and_zero] at h
    exact ⟨0, h⟩
  | succ n ih =>
    have hq := congrArg (fun x : ℕ => x / 1024) h
    change (a &&& digitMask (n+1)) / 2^10 = a / 1024 at hq
    rw [Nat.and_div_two_pow] at hq
    have hm : digitMask (n+1) / 2^10 = digitMask n := by
      change (1024*digitMask n+1)/1024 = digitMask n
      omega
    rw [hm] at hq
    obtain ⟨b,hb⟩ := ih (a/1024) hq
    have hr := congrArg (fun x : ℕ => x % 1024) h
    change (a &&& digitMask (n+1)) % 2^10 = a % 1024 at hr
    rw [Nat.and_mod_two_pow] at hr
    have hrm : digitMask (n+1) % 2^10 = 1 := by
      change (1024*digitMask n+1)%1024 = 1
      omega
    rw [hrm, Nat.and_one_is_mod] at hr
    change (a%1024)%2 = a%1024 at hr
    refine ⟨2*b + a%1024, ?_⟩
    simp only [spread]
    rw [show (2*b+a%1024)/2=b by omega, hb]
    omega

def wideSign (a i : ℕ) : ℤ := if a.testBit (10 * i) then -1 else 1

def packStep (a k : ℕ) : ℕ :=
  (a ||| (a <<< (9 * k))) &&& (((2 ^ 5120 - 1) / (2 ^ (10 * k) - 1)) * (2 ^ k - 1))

def fastPack (a : ℕ) : ℕ :=
  let a := packStep a 256
  let a := packStep a 128
  let a := packStep a 64
  let a := packStep a 32
  let a := packStep a 16
  let a := packStep a 8
  let a := packStep a 4
  let a := packStep a 2
  packStep a 1

def packedMask (n : ℕ) : ℕ := (2 ^ (10 * n) - 1) / 1023

theorem packedMask_eq (n : ℕ) : packedMask n = digitMask n := by
  rw [digitMask_formula]
  simp only [packedMask, pow_mul]
  rfl

def packedValid (n a : ℕ) : Prop := a &&& packedMask n = a

theorem spread_testBit (n a i : ℕ) (hi : i < n) :
    (spread n a).testBit (10 * i) = a.testBit i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [spread, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
    | succ i =>
      have hi' : i < n := by omega
      rw [show 10 * (i + 1) = 10 * i + 10 by omega, Nat.testBit_add]
      change ((1024 * spread n (a / 2) + a % 2) / 1024).testBit (10 * i) = _
      rw [show (1024 * spread n (a / 2) + a % 2) / 1024 = spread n (a / 2) by omega,
        ih (a / 2) i hi', Nat.testBit_succ]

theorem spread_bound (n a : ℕ) : spread n a < 1024 ^ n := by
  induction n generalizing a with
  | zero => simp [spread]
  | succ n ih =>
    have h := ih (a / 2)
    have hmod : a % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [spread, pow_succ]
    omega

theorem packed_bound (n a : ℕ) (h : a &&& digitMask n = a) : a < 2 ^ (10 * n) := by
  obtain ⟨b, hb⟩ := binary_witness n a h
  rw [← hb, pow_mul]
  exact spread_bound n b

theorem wide_dot (n a b : ℕ) (hn : n < 1023)
    (ha : a &&& digitMask n = a) (hb : b &&& digitMask n = b) :
    (∑ i : Fin n, wideSign a i.val * wideSign b i.val) =
      (n : ℤ) - 2 * (((a ^^^ b) % 1023 : ℕ) : ℤ) := by
  obtain ⟨x, hx⟩ := binary_witness n a ha
  obtain ⟨y, hy⟩ := binary_witness n b hb
  have hd := dotBits n x y
  have hs (z : ℕ) (i : Fin n) : wideSign (spread n z) i.val = signAt z i.val := by
    simp only [wideSign, signAt, spread_testBit n z i.val i.isLt]
  rw [← hx, ← hy]
  simp only [hs]
  rw [hd, certificate n x y hn]

def packedRot (n a s : ℕ) : ℕ :=
  (a >>> (10 * s)) ||| ((a % 2 ^ (10 * s)) <<< (10 * (n - s)))

theorem packedRot_testBit (n a s i : ℕ) (ha : a < 2 ^ (10 * n))
    (hs : s < n) (hi : i < n) :
    (packedRot n a s).testBit (10 * i) = a.testBit (10 * ((i + s) % n)) := by
  simp only [packedRot, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases h : i + s < n
  · have he : ¬10 * i ≥ 10 * (n - s) := by omega
    simp only [he, decide_false, Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt h]
    congr 1
    omega
  · have hge : 10 * i ≥ 10 * (n - s) := by omega
    have hlt : 10 * i - 10 * (n - s) < 10 * s := by omega
    have ht : a.testBit (10 * s + 10 * i) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : (i + s) % n = i + s - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ht, hge, decide_true, Bool.true_and, hlt, Bool.false_or, hmod]
    congr 1
    omega

theorem wideSign_rot (n a s i : ℕ) (ha : a &&& digitMask n = a)
    (hs : s < n) (hi : i < n) :
    wideSign (packedRot n a s) i = wideSign a ((i + s) % n) := by
  unfold wideSign
  rw [packedRot_testBit n a s i (packed_bound n a ha) hs hi]

def packedDot (n a b : ℕ) : ℤ := (n : ℤ) - 2 * (((a ^^^ b) % 1023 : ℕ) : ℤ)

def cyclicCheck (n a b c d : ℕ) (target : ℤ) : Prop :=
  packedValid n a ∧ packedValid n b ∧ packedValid n c ∧ packedValid n d ∧
  ∀ s : Fin n, 0 < s.val →
    packedValid n (packedRot n a s.val) ∧ packedValid n (packedRot n b s.val) ∧
    packedValid n (packedRot n c s.val) ∧ packedValid n (packedRot n d s.val) ∧
    packedDot n a (packedRot n a s.val) + packedDot n b (packedRot n b s.val) +
      packedDot n c (packedRot n c s.val) + packedDot n d (packedRot n d s.val) = target

theorem wideSign_pm (a i : ℕ) : wideSign a i = 1 ∨ wideSign a i = -1 := by
  unfold wideSign
  split <;> simp

theorem wide_sum (n a : ℕ) (hn : n < 1023) (ha : packedValid n a) :
    (∑ i : Fin n, wideSign a i.val) = packedDot n a 0 := by
  have ha' : a &&& digitMask n = a := by simpa only [packedValid, packedMask_eq] using ha
  have h := wide_dot n a 0 hn ha' (by simp)
  simpa only [wideSign, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, mul_one,
    packedDot] using h

def packedRow (q a i : ℕ) : ℕ :=
  (a >>> (10 * (i * q))) % 2 ^ (10 * q)

theorem wideSign_row (q a i j : ℕ) (hj : j < q) :
    wideSign (packedRow q a i) j = wideSign a (i * q + j) := by
  unfold wideSign packedRow
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [show 10 * j < 10 * q by omega, decide_true, Bool.true_and]
  rw [show 10 * (i * q) + 10 * j = 10 * (i * q + j) by omega]

def gridCheck (p q a b c d : ℕ) : Prop :=
  (∀ i : Fin p,
    packedValid q (packedRow q a i.val) ∧ packedValid q (packedRow q b i.val) ∧
    packedValid q (packedRow q c i.val) ∧ packedValid q (packedRow q d i.val)) ∧
  (∀ s : Fin q, ∀ i : Fin p,
    packedValid q (packedRot q (packedRow q a i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q b i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q c i.val) s.val) ∧
    packedValid q (packedRot q (packedRow q d i.val) s.val)) ∧
  (∀ s : Fin p, ∀ t : Fin q, s.val ≠ 0 ∨ t.val ≠ 0 →
    (∑ i : Fin p,
      (packedDot q (packedRow q a i.val) (packedRot q (packedRow q a ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q b i.val) (packedRot q (packedRow q b ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q c i.val) (packedRot q (packedRow q c ((i.val + s.val) % p)) t.val) +
      packedDot q (packedRow q d i.val) (packedRot q (packedRow q d ((i.val + s.val) % p)) t.val))) = 0)

end LTSHad

namespace LTSHad
open Finset
open scoped BigOperators

theorem packed_correlation (n a : ℕ) (s : ZMod (n + 1)) (hn : n + 1 < 1023)
    (ha : packedValid (n + 1) a) (hr : packedValid (n + 1) (packedRot (n + 1) a s.val)) :
    corr (fun x : ZMod (n + 1) => wideSign a x.val) (fun x => wideSign a x.val) s =
      packedDot (n + 1) a (packedRot (n + 1) a s.val) := by
  have ha' : a &&& digitMask (n + 1) = a := by
    simpa only [packedValid, packedMask_eq] using ha
  have hr' : packedRot (n + 1) a s.val &&& digitMask (n + 1) = packedRot (n + 1) a s.val := by
    simpa only [packedValid, packedMask_eq] using hr
  unfold corr
  change (∑ x : Fin (n + 1), wideSign a x.val * wideSign a ((x.val + s.val) % (n + 1))) = _
  calc
    _ = ∑ x : Fin (n + 1), wideSign a x.val * wideSign (packedRot (n + 1) a s.val) x.val := by
      apply sum_congr rfl
      intro x _
      rw [wideSign_rot (n + 1) a s.val x.val ha' (ZMod.val_lt s) x.isLt]
    _ = _ := wide_dot (n + 1) a (packedRot (n + 1) a s.val) hn ha' hr'

theorem cyclicCheck_spec (n a b c d : ℕ) (target : ℤ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) a b c d target) (s : ZMod (n + 1)) (hs : s ≠ 0) :
    corr (fun x : ZMod (n + 1) => wideSign a x.val) (fun x => wideSign a x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign b x.val) (fun x => wideSign b x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign c x.val) (fun x => wideSign c x.val) s +
    corr (fun x : ZMod (n + 1) => wideSign d x.val) (fun x => wideSign d x.val) s = target := by
  rcases h with ⟨ha, hb, hc, hd, hh⟩
  have hp : 0 < s.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero s).mpr hs)
  rcases hh ⟨s.val, ZMod.val_lt s⟩ hp with ⟨hra, hrb, hrc, hrd, he⟩
  rw [packed_correlation n a s hn ha hra, packed_correlation n b s hn hb hrb,
    packed_correlation n c s hn hc hrc, packed_correlation n d s hn hd hrd]
  exact he

theorem gs_packed (n a b c d : ℕ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d) 0) :
    HexI (4 * (n + 1)) := by
  have hq : GSQuad (G := ZMod (n + 1)) (fun x => wideSign (fastPack a) x.val)
      (fun x => wideSign (fastPack b) x.val) (fun x => wideSign (fastPack c) x.val)
      (fun x => wideSign (fastPack d) x.val) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩, ?_⟩
    exact cyclicCheck_spec n _ _ _ _ 0 hn h
  have hh := hexI_of_isHad (gs_isHad hq)
  simpa [Fintype.card_prod, ZMod.card] using hh

theorem spence_packed (n a b c d : ℕ) (hn : n + 1 < 1023)
    (h : cyclicCheck (n + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d) (-4))
    (ha : packedDot (n + 1) (fastPack a) 0 = 0)
    (hb : packedDot (n + 1) (fastPack b) 0 = 0)
    (hc : packedDot (n + 1) (fastPack c) 0 = 0)
    (hd : packedDot (n + 1) (fastPack d) 0 = 2) : HexI (4 + 4 * (n + 1)) := by
  have hq : SpenceQuad (G := ZMod (n + 1)) (fun x => wideSign (fastPack a) x.val)
      (fun x => wideSign (fastPack b) x.val) (fun x => wideSign (fastPack c) x.val)
      (fun x => wideSign (fastPack d) x.val) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩,
      cyclicCheck_spec n _ _ _ _ (-4) hn h, ?_, ?_, ?_, ?_⟩
    · exact (wide_sum (n + 1) (fastPack a) hn h.1).trans ha
    · exact (wide_sum (n + 1) (fastPack b) hn h.2.1).trans hb
    · exact (wide_sum (n + 1) (fastPack c) hn h.2.2.1).trans hc
    · exact (wide_sum (n + 1) (fastPack d) hn h.2.2.2.1).trans hd
  have hh := hexI_of_isHad (spence_isHad hq)
  simpa [Fintype.card_sum, Fintype.card_prod, ZMod.card] using hh

theorem packed_grid_correlation (p q a : ℕ) (s : ZMod (p + 1) × ZMod (q + 1))
    (hq : q + 1 < 1023)
    (ha : ∀ i : Fin (p + 1), packedValid (q + 1) (packedRow (q + 1) a i.val))
    (hr : ∀ t : Fin (q + 1), ∀ i : Fin (p + 1),
      packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) a i.val) t.val)) :
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) =>
      wideSign a (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign a (x.1.val * (q + 1) + x.2.val)) s =
      ∑ i : Fin (p + 1), packedDot (q + 1) (packedRow (q + 1) a i.val)
        (packedRot (q + 1) (packedRow (q + 1) a ((i.val + s.1.val) % (p + 1))) s.2.val) := by
  unfold corr
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
    wideSign a (i.val * (q + 1) + j.val) *
      wideSign a (((i.val + s.1.val) % (p + 1)) * (q + 1) + (j.val + s.2.val) % (q + 1))) = _
  apply sum_congr rfl
  intro i _
  let ri : Fin (p + 1) := ⟨(i.val + s.1.val) % (p + 1), Nat.mod_lt _ (by omega)⟩
  have hia : packedRow (q + 1) a i.val &&& digitMask (q + 1) = packedRow (q + 1) a i.val := by
    simpa only [packedValid, packedMask_eq] using ha i
  have hra : packedRow (q + 1) a ri.val &&& digitMask (q + 1) = packedRow (q + 1) a ri.val := by
    simpa only [packedValid, packedMask_eq] using ha ri
  have hrot : packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val &&& digitMask (q + 1) =
      packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val := by
    simpa only [packedValid, packedMask_eq] using hr ⟨s.2.val, ZMod.val_lt s.2⟩ ri
  calc
    _ = ∑ j : Fin (q + 1), wideSign (packedRow (q + 1) a i.val) j.val *
        wideSign (packedRot (q + 1) (packedRow (q + 1) a ri.val) s.2.val) j.val := by
      apply sum_congr rfl
      intro j _
      rw [wideSign_rot (q + 1) _ s.2.val j.val hra (ZMod.val_lt s.2) j.isLt,
        wideSign_row (q + 1) a i.val j.val j.isLt,
        wideSign_row (q + 1) a ri.val ((j.val + s.2.val) % (q + 1)) (Nat.mod_lt _ (by omega))]
    _ = _ := wide_dot (q + 1) _ _ hq hia hrot

theorem gridCheck_spec (p q a b c d : ℕ) (hq : q + 1 < 1023)
    (h : gridCheck (p + 1) (q + 1) a b c d)
    (s : ZMod (p + 1) × ZMod (q + 1)) (hs : s ≠ 0) :
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign a (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign a (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign b (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign b (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign c (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign c (x.1.val * (q + 1) + x.2.val)) s +
    corr (fun x : ZMod (p + 1) × ZMod (q + 1) => wideSign d (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign d (x.1.val * (q + 1) + x.2.val)) s = 0 := by
  rcases h with ⟨hv, hr, hh⟩
  have hp : s.1.val ≠ 0 ∨ s.2.val ≠ 0 := by
    by_contra! he
    exact hs (Prod.ext ((ZMod.val_eq_zero s.1).mp he.1) ((ZMod.val_eq_zero s.2).mp he.2))
  have he := hh ⟨s.1.val, ZMod.val_lt s.1⟩ ⟨s.2.val, ZMod.val_lt s.2⟩ hp
  rw [packed_grid_correlation p q a s hq (fun i => (hv i).1) (fun t i => (hr t i).1),
    packed_grid_correlation p q b s hq (fun i => (hv i).2.1) (fun t i => (hr t i).2.1),
    packed_grid_correlation p q c s hq (fun i => (hv i).2.2.1) (fun t i => (hr t i).2.2.1),
    packed_grid_correlation p q d s hq (fun i => (hv i).2.2.2) (fun t i => (hr t i).2.2.2)]
  simpa only [sum_add_distrib] using he

theorem gs2_packed (p q a b c d : ℕ) (hq : q + 1 < 1023)
    (h : gridCheck (p + 1) (q + 1) (fastPack a) (fastPack b) (fastPack c) (fastPack d)) :
    HexI (4 * ((p + 1) * (q + 1))) := by
  have hquad : GSQuad (G := ZMod (p + 1) × ZMod (q + 1))
      (fun x => wideSign (fastPack a) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack b) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack c) (x.1.val * (q + 1) + x.2.val))
      (fun x => wideSign (fastPack d) (x.1.val * (q + 1) + x.2.val)) := by
    refine ⟨fun x => ⟨wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _, wideSign_pm _ _⟩, ?_⟩
    exact gridCheck_spec p q _ _ _ _ hq h
  have hh := hexI_of_isHad (gs_isHad hquad)
  simpa [Fintype.card_prod, ZMod.card] using hh

end LTSHad

namespace LTSHad
open Finset
open scoped BigOperators

theorem packed_group_correlation {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q a : ℕ) (index : A → ℕ) (s : A × ZMod (q + 1)) (hq : q + 1 < 1023)
    (ha : ∀ i : A, packedValid (q + 1) (packedRow (q + 1) a (index i)))
    (hr : ∀ t : Fin (q + 1), ∀ i : A,
      packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) a (index i)) t.val)) :
    corr (fun x : A × ZMod (q + 1) => wideSign a (index x.1 * (q + 1) + x.2.val))
      (fun x => wideSign a (index x.1 * (q + 1) + x.2.val)) s =
      ∑ i : A, packedDot (q + 1) (packedRow (q + 1) a (index i))
        (packedRot (q + 1) (packedRow (q + 1) a (index (i + s.1))) s.2.val) := by
  unfold corr
  rw [Fintype.sum_prod_type]
  change (∑ i : A, ∑ j : Fin (q + 1),
    wideSign a (index i * (q + 1) + j.val) *
      wideSign a (index (i + s.1) * (q + 1) + (j.val + s.2.val) % (q + 1))) = _
  apply sum_congr rfl
  intro i _
  have hia : packedRow (q + 1) a (index i) &&& digitMask (q + 1) =
      packedRow (q + 1) a (index i) := by
    simpa only [packedValid, packedMask_eq] using ha i
  have hra : packedRow (q + 1) a (index (i + s.1)) &&& digitMask (q + 1) =
      packedRow (q + 1) a (index (i + s.1)) := by
    simpa only [packedValid, packedMask_eq] using ha (i + s.1)
  have hrot : packedRot (q + 1) (packedRow (q + 1) a (index (i + s.1))) s.2.val &&&
      digitMask (q + 1) = packedRot (q + 1) (packedRow (q + 1) a (index (i + s.1))) s.2.val := by
    simpa only [packedValid, packedMask_eq] using hr ⟨s.2.val, ZMod.val_lt s.2⟩ (i + s.1)
  calc
    _ = ∑ j : Fin (q + 1), wideSign (packedRow (q + 1) a (index i)) j.val *
        wideSign (packedRot (q + 1) (packedRow (q + 1) a (index (i + s.1))) s.2.val) j.val := by
      apply sum_congr rfl
      intro j _
      rw [wideSign_rot (q + 1) _ s.2.val j.val hra (ZMod.val_lt s.2) j.isLt,
        wideSign_row (q + 1) a (index i) j.val j.isLt,
        wideSign_row (q + 1) a (index (i + s.1)) ((j.val + s.2.val) % (q + 1))
          (Nat.mod_lt _ (by omega))]
    _ = _ := wide_dot (q + 1) _ _ hq hia hrot

def groupCheck {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q a b c d : ℕ) (index : A → ℕ) (target : A × ZMod (q + 1) → ℤ) : Prop :=
  (∀ i : A,
    packedValid (q + 1) (packedRow (q + 1) a (index i)) ∧
    packedValid (q + 1) (packedRow (q + 1) b (index i)) ∧
    packedValid (q + 1) (packedRow (q + 1) c (index i)) ∧
    packedValid (q + 1) (packedRow (q + 1) d (index i))) ∧
  (∀ s : Fin (q + 1), ∀ i : A,
    packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) a (index i)) s.val) ∧
    packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) b (index i)) s.val) ∧
    packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) c (index i)) s.val) ∧
    packedValid (q + 1) (packedRot (q + 1) (packedRow (q + 1) d (index i)) s.val)) ∧
  (∀ s : A × ZMod (q + 1), s ≠ 0 →
    (∑ i : A,
      (packedDot (q + 1) (packedRow (q + 1) a (index i))
        (packedRot (q + 1) (packedRow (q + 1) a (index (i + s.1))) s.2.val) +
      packedDot (q + 1) (packedRow (q + 1) b (index i))
        (packedRot (q + 1) (packedRow (q + 1) b (index (i + s.1))) s.2.val) +
      packedDot (q + 1) (packedRow (q + 1) c (index i))
        (packedRot (q + 1) (packedRow (q + 1) c (index (i + s.1))) s.2.val) +
      packedDot (q + 1) (packedRow (q + 1) d (index i))
        (packedRot (q + 1) (packedRow (q + 1) d (index (i + s.1))) s.2.val))) = target s)

theorem groupCheck_spec {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q a b c d : ℕ) (index : A → ℕ) (target : A × ZMod (q + 1) → ℤ)
    (hq : q + 1 < 1023) (h : groupCheck q a b c d index target)
    (s : A × ZMod (q + 1)) (hs : s ≠ 0) :
    corr (fun x : A × ZMod (q + 1) => wideSign a (index x.1 * (q + 1) + x.2.val))
      (fun x => wideSign a (index x.1 * (q + 1) + x.2.val)) s +
    corr (fun x : A × ZMod (q + 1) => wideSign b (index x.1 * (q + 1) + x.2.val))
      (fun x => wideSign b (index x.1 * (q + 1) + x.2.val)) s +
    corr (fun x : A × ZMod (q + 1) => wideSign c (index x.1 * (q + 1) + x.2.val))
      (fun x => wideSign c (index x.1 * (q + 1) + x.2.val)) s +
    corr (fun x : A × ZMod (q + 1) => wideSign d (index x.1 * (q + 1) + x.2.val))
      (fun x => wideSign d (index x.1 * (q + 1) + x.2.val)) s = target s := by
  rcases h with ⟨hv, hr, hh⟩
  have he := hh s hs
  rw [packed_group_correlation q a index s hq (fun i => (hv i).1) (fun t i => (hr t i).1),
    packed_group_correlation q b index s hq (fun i => (hv i).2.1) (fun t i => (hr t i).2.1),
    packed_group_correlation q c index s hq (fun i => (hv i).2.2.1) (fun t i => (hr t i).2.2.1),
    packed_group_correlation q d index s hq (fun i => (hv i).2.2.2) (fun t i => (hr t i).2.2.2)]
  simpa only [sum_add_distrib] using he

theorem corr_addEquiv {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]
    (e : G ≃+ A) (f g : A → ℤ) (s : G) :
    corr (fun x => f (e x)) (fun x => g (e x)) s = corr f g (e s) := by
  unfold corr
  refine Fintype.sum_equiv e.toEquiv _ _ (fun x => ?_)
  simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, map_add]

end LTSHad

open Matrix Finset

namespace LTSHad

section Wide

variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

def compression (π : G →+ Q) (f : G → ℤ) (c : Q) : ℤ :=
  ∑ z, if π z = c then f z else 0

lemma compression_neg (π : G →+ Q) (f : G → ℤ) (c : Q) :
    compression π (fun z => -f z) c = -compression π f c := by
  unfold compression
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

lemma compression_add_right (π : G →+ Q) (f : G → ℤ) (u : G) (c : Q) :
    compression π (fun z => f (z + u)) c = compression π f (c + π u) := by
  unfold compression
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun z => if π z = c + π u then f z else 0)]
  simp only [Equiv.coe_addRight, map_add, add_left_inj]

lemma compression_neg_add (π : G →+ Q) (f : G → ℤ) (u : G) (c : Q) :
    compression π (fun z => f (-z + u)) c = compression π f (-c + π u) := by
  unfold compression
  rw [← Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addRight u))
    (fun z => if π z = -c + π u then f z else 0)]
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, map_add,
    map_neg, add_left_inj, neg_inj]

lemma sum_pullback_mul (π : G →+ Q) (l : Q → ℤ) (f : G → ℤ) :
    (∑ z, l (π z) * f z) = ∑ c, l c * compression π f c := by
  simp only [compression, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [mul_ite]

lemma sum_pullback (π : G →+ Q) (κ : ℤ)
    (hc : ∀ c, compression π (fun _ => 1) c = κ) (f : Q → ℤ) :
    (∑ z, f (π z)) = κ * ∑ c, f c := by
  have h := sum_pullback_mul π f (fun _ => 1)
  calc
    _ = ∑ c, f c * κ := by simpa only [mul_one, hc] using h
    _ = κ * ∑ c, f c := by rw [← Finset.sum_mul, mul_comm]

lemma compression_gsE (π : G →+ Q) (a b c d : G → ℤ)
    (i j : Fin 4) (x : G) (w : Q) :
    compression π (gsE a b c d i j x) w =
      gsE (compression π a) (compression π b) (compression π c)
        (compression π d) i j (π x) w := by
  fin_cases i <;> fin_cases j <;>
    simp [gsE, compression_neg, compression_add_right, compression_neg_add]

lemma gsE_prod (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
    (∑ k, ∑ z, gsE a b c d i k x z * gsE a b c d j k y z) =
      if i = j then corr a a (x - y) + corr b b (x - y) +
        corr c c (x - y) + corr d d (x - y) else 0 := by
  have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
    rw [← corr_self_neg]; congr 1; abel
  have : -1 • y + x = x - y := by abel
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [gsE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, sumS1, sumS2, sumS3, sumS4] <;>
    (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b,
      corr_swap d b, corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a,
      conv_comm c b, conv_comm d b, conv_comm d c]) <;> abel_nf <;>
    (try simp only [key, this]) <;>
    (try simp only [Fin.isValue, if_true, if_false, ite_true, ite_false, ↓reduceIte]) <;> abel

lemma gsE_signs (a b c d : G → ℤ)
    (hs : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (i j : Fin 4) (x y : G) :
    gsE a b c d i j x y = 1 ∨ gsE a b c d i j x y = -1 := by
  obtain ⟨ha, hb, hc, hd⟩ := hs (y + -x)
  obtain ⟨ha', hb', hc', hd'⟩ := hs (-y + -x)
  obtain ⟨ha'', hb'', hc'', hd''⟩ := hs (y + x)
  fin_cases i <;> fin_cases j <;> simp [gsE] <;> omega

def wideMatrix {t : ℕ} (π : G →+ Q) (a b c d : G → ℤ)
    (C : Matrix (Fin t) (Fin t) ℤ) (D : Matrix (Fin 4 × Q) (Fin t) ℤ)
    (E : Matrix (Fin t) (Fin 4 × Q) ℤ) :
    Matrix (Fin t ⊕ (Fin 4 × G)) (Fin t ⊕ (Fin 4 × G)) ℤ
  | .inl r, .inl s => C r s
  | .inl r, .inr z => E r (z.1, π z.2)
  | .inr x, .inl s => D (x.1, π x.2) s
  | .inr x, .inr z => gsE a b c d x.1 z.1 x.2 z.2

theorem wide_isHad {t : ℕ} (π : G →+ Q) (a b c d : G → ℤ)
    (C : Matrix (Fin t) (Fin t) ℤ) (D : Matrix (Fin 4 × Q) (Fin t) ℤ)
    (E : Matrix (Fin t) (Fin 4 × Q) ℤ) (κ : ℤ)
    (hs : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (hC : ∀ r s, C r s = 1 ∨ C r s = -1)
    (hD : ∀ r s, D r s = 1 ∨ D r s = -1)
    (hE : ∀ r s, E r s = 1 ∨ E r s = -1)
    (hc : ∀ w, compression π (fun _ => 1) w = κ)
    (hTop : ∀ r s,
      (∑ j, C r j * C s j) + κ * (∑ z, E r z * E s z) =
        if r = s then (t : ℤ) + 4 * Fintype.card G else 0)
    (hLeft : ∀ (i j : Fin 4) (x y : Q),
      (∑ r, D (i, x) r * D (j, y) r) =
        if i = j then (if x = y then (t : ℤ) else -4) else 0)
    (hCross : ∀ (r : Fin t) (j : Fin 4) (y : Q),
      (∑ s, C r s * D (j, y) s) +
        (∑ k, ∑ z, E r (k, z) * gsE (compression π a) (compression π b)
          (compression π c) (compression π d) j k y z) = 0)
    (hCorr : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s =
      if π s = 0 then -(t : ℤ) else 4) :
    IsHad (wideMatrix π a b c d C D E) := by
  have total (s : G) : corr a a s + corr b b s + corr c c s + corr d d s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else if π s = 0 then -(t : ℤ) else 4 := by
    by_cases hz : s = 0
    · subst s
      rw [if_pos rfl, corr_self_zero (fun x => (hs x).1),
        corr_self_zero (fun x => (hs x).2.1), corr_self_zero (fun x => (hs x).2.2.1),
        corr_self_zero (fun x => (hs x).2.2.2)]
      ring
    · rw [if_neg hz]
      exact hCorr s hz
  have topCross (r : Fin t) (j : Fin 4) (y : G) :
      (∑ s, C r s * D (j, π y) s) +
        (∑ k, ∑ z, E r (k, π z) * gsE a b c d j k y z) = 0 := by
    have shift (k : Fin 4) :
        (∑ z, E r (k, π z) * gsE a b c d j k y z) =
          ∑ w, E r (k, w) * gsE (compression π a) (compression π b)
            (compression π c) (compression π d) j k (π y) w := by
      rw [sum_pullback_mul π (fun w => E r (k, w)) (gsE a b c d j k y)]
      simp only [compression_gsE]
    simp_rw [shift]
    exact hCross r j (π y)
  refine ⟨?_, ?_⟩
  · rintro (r | ⟨i, x⟩) (s | ⟨j, y⟩)
    · exact hC r s
    · exact hE r (j, π y)
    · exact hD (i, π x) s
    · exact gsE_signs a b c d hs i j x y
  · have hcard : (Fintype.card (Fin t ⊕ (Fin 4 × G)) : ℤ) =
        (t : ℤ) + 4 * Fintype.card G := by simp
    ext (r | ⟨i, x⟩) (s | ⟨j, y⟩)
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        wideMatrix, Matrix.smul_apply, Matrix.one_apply, hcard, Sum.inl.injEq, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have lifted (k : Fin 4) :
          (∑ z, E r (k, π z) * E s (k, π z)) =
            κ * ∑ z, E r (k, z) * E s (k, z) :=
        sum_pullback π κ hc (fun z => E r (k, z) * E s (k, z))
      simp_rw [lifted]
      rw [← Finset.mul_sum]
      simpa only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] using hTop r s
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, wideMatrix, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero]
      exact topCross r j y
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, wideMatrix, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero]
      simpa only [mul_comm] using topCross s i x
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, wideMatrix, Matrix.smul_apply, Matrix.one_apply,
        Sum.inr.injEq, Prod.mk.injEq, hcard, smul_eq_mul]
      rw [hLeft, gsE_prod]
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, if_pos rfl, total]
        by_cases hxy : x = y
        · subst y
          simp
        · simp only [hxy, and_false, if_false, mul_zero, sub_eq_zero, map_sub]
          by_cases hp : π x = π y
          · simp [hp]
          · simp [hp]
      · simp [hij]

end Wide

end LTSHad

-- Adapted from main reductions/Hadamard.HadamardConjecture.R2.lean.
-- Original credit: RequirePants; Apache-2.0.

namespace OMAHadMiyamoto

open Matrix

def IsHadR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)

def HadOrder (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, IsHadR M

lemma one_le_mul_self_of_odd {n : ℤ} (h : Odd n) : 1 ≤ n * n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have := mul_self_pos.mpr hn
  linarith

/-- **The gap is a parity condition.** A Hadamard matrix of order `n` is the same thing as an
integer matrix with `M Mᵀ = n·I` all of whose entries are odd. -/
theorem hadOrder_iff_int_odd {n : ℕ} :
    HadOrder n ↔ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, Odd (M i j)) ∧
      M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  constructor
  · rintro ⟨M, h1, h2⟩
    have hc : ∀ i j, (if M i j = 1 then (1 : ℝ) else -1) = M i j := by
      intro i j
      rcases h1 i j with h | h
      · simp [h]
      · rw [h]; norm_num
    refine ⟨Matrix.of fun i j => if M i j = 1 then 1 else -1, fun i j => ?_, ?_⟩
    · show Odd (if M i j = 1 then (1 : ℤ) else -1)
      split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply] at this ⊢
      have key : ((∑ j, (if M i j = 1 then (1 : ℤ) else -1) * (if M k j = 1 then (1 : ℤ) else -1) :
          ℤ) : ℝ) = (((n : ℤ) * (if i = k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        push_cast
        simp only [hc]
        rw [this]
      exact_mod_cast key
  · rintro ⟨M, hodd, h2⟩
    have hrow : ∀ i, ∑ j, M i j * M i j = n := by
      intro i
      have := congrFun (congrFun h2 i) i
      simpa [Matrix.mul_apply] using this
    have hsq : ∀ i j, M i j * M i j = 1 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
        have := one_le_mul_self_of_odd (hodd i j); linarith
      have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hrow i]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
      linarith
    refine ⟨Matrix.of fun i j => (M i j : ℝ), fun i j => ?_, ?_⟩
    · rcases mul_self_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at this
      have h3 := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at h3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply]
      rw [h3]

lemma one_le_mul_self_of_ne_zero {m : ℤ} (h : m ≠ 0) : 1 ≤ m * m := by
  have h1 : 0 < m * m := mul_self_pos.mpr h
  omega

lemma four_le_mul_self_of_even {x : ℤ} (h2 : (2 : ℤ) ∣ x) (h0 : x ≠ 0) : 4 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h2
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

lemma sixteen_le_mul_self_of_four_dvd {x : ℤ} (h4 : (4 : ℤ) ∣ x) (h0 : x ≠ 0) : 16 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h4
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

/-- Classification of a column of `N`: even entries, pairwise congruent mod 4, squares summing to 16. -/
lemma four_types (w0 w1 w2 w3 : ℤ) (e0 : (2 : ℤ) ∣ w0) (e1 : (2 : ℤ) ∣ w1) (e2 : (2 : ℤ) ∣ w2)
    (e3 : (2 : ℤ) ∣ w3) (c1 : (4 : ℤ) ∣ w0 - w1) (c2 : (4 : ℤ) ∣ w0 - w2) (c3 : (4 : ℤ) ∣ w0 - w3)
    (hs : w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 = 16) :
    (((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) ∨
    ((w0 = 2 ∨ w0 = -2) ∧ (w1 = 2 ∨ w1 = -2) ∧ (w2 = 2 ∨ w2 = -2) ∧ (w3 = 2 ∨ w3 = -2)) := by
  obtain ⟨v0, rfl⟩ := e0
  obtain ⟨v1, rfl⟩ := e1
  obtain ⟨v2, rfl⟩ := e2
  obtain ⟨v3, rfl⟩ := e3
  have hs' : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = 4 := by nlinarith
  have b0l : -2 ≤ v0 := by nlinarith [mul_self_nonneg (v0 + 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b0u : v0 ≤ 2 := by nlinarith [mul_self_nonneg (v0 - 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1l : -2 ≤ v1 := by nlinarith [mul_self_nonneg (v1 + 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1u : v1 ≤ 2 := by nlinarith [mul_self_nonneg (v1 - 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b2l : -2 ≤ v2 := by nlinarith [mul_self_nonneg (v2 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b2u : v2 ≤ 2 := by nlinarith [mul_self_nonneg (v2 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b3l : -2 ≤ v3 := by nlinarith [mul_self_nonneg (v3 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  have b3u : v3 ≤ 2 := by nlinarith [mul_self_nonneg (v3 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  clear hs
  interval_cases v0 <;> interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> omega

/-- Two columns of the second type whose inner product is divisible by 4 have the same parity. -/
lemma parity_same (w0 w1 w2 w3 x0 x1 x2 x3 p : ℤ)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (g0 : x0 = 2 ∨ x0 = -2) (g1 : x1 = 2 ∨ x1 = -2) (g2 : x2 = 2 ∨ x2 = -2) (g3 : x3 = 2 ∨ x3 = -2)
    (h : 4 * p = w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) (hd : (4 : ℤ) ∣ p) :
    w0 * w1 * w2 * w3 = x0 * x1 * x2 * x3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;>
    rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;> omega

lemma cubeB (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (hπ : w0 * w1 * w2 * w3 = -16 * σ) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

lemma cubeA (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;>
    rcases h with ⟨h0 | h0, h1, h2, h3⟩ | ⟨h0, h1 | h1, h2, h3⟩ | ⟨h0, h1, h2 | h2, h3⟩ |
      ⟨h0, h1, h2, h3 | h3⟩ <;>
    subst h0 h1 h2 h3 <;> omega

lemma hallHs_gram (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ * (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases hσ with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Extension step: fewer than four pairwise orthogonal columns can always be extended. -/
lemma extend_orth (P : Matrix κ κ ℤ) (n : ℤ) (hκ : (Fintype.card κ : ℤ) = n)
    (hdiag : ∀ a, P a a = 4) (hrow : ∀ c, ∑ j, P c j * P c j = 4 * n)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c)
    (T : Finset κ) (hT : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → P c c' = 0) (hne : T.Nonempty)
    (hcard : T.card < 4) : ∃ j, j ∉ T ∧ ∀ c ∈ T, P c j = 0 := by
  by_contra hcon
  push_neg at hcon
  have hcardZ : (T.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
  have hposZ : (0 : ℤ) < T.card := by exact_mod_cast hne.card_pos
  have keyT : ∀ j ∈ T, 16 ≤ ∑ c ∈ T, P c j * P c j := by
    intro j hj
    calc (16 : ℤ) = P j j * P j j := by rw [hdiag]; norm_num
      _ ≤ ∑ c ∈ T, P c j * P c j :=
        Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hj
  have key : ∀ j, 4 * (T.card : ℤ) ≤ ∑ c ∈ T, P c j * P c j := by
    intro j
    by_cases hj : j ∈ T
    · linarith [keyT j hj]
    · obtain ⟨c0, hc0, hne0⟩ := hcon j hj
      by_cases h4 : (4 : ℤ) ∣ P c0 j
      · have : 16 ≤ P c0 j * P c0 j := sixteen_le_mul_self_of_four_dvd h4 hne0
        have h2 : P c0 j * P c0 j ≤ ∑ c ∈ T, P c j * P c j :=
          Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hc0
        linarith
      · have hall : ∀ c ∈ T, 4 ≤ P c j * P c j := by
          intro c hc
          apply four_le_mul_self_of_even (heven c j)
          intro h0
          by_cases hcc : c = c0
          · subst hcc; exact hne0 h0
          · have hcj : c ≠ j := fun h => hj (h ▸ hc)
            have hc0j : c0 ≠ j := fun h => hj (h ▸ hc0)
            have := htri c0 c j (Ne.symm hcc) hcj hc0j
            rw [hT c0 hc0 c hc (Ne.symm hcc), h0] at this
            simp at this
            exact h4 this
        calc 4 * (T.card : ℤ) = ∑ _c ∈ T, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ c ∈ T, P c j * P c j := Finset.sum_le_sum hall
  have total : ∑ j, ∑ c ∈ T, P c j * P c j = 4 * n * T.card := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have lower : ∑ j : κ, (4 * (T.card : ℤ) + if j ∈ T then 16 - 4 * (T.card : ℤ) else 0) ≤
      ∑ j, ∑ c ∈ T, P c j * P c j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · linarith [keyT j hj]
    · linarith [key j]
  rw [total, Finset.sum_add_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    at lower
  rw [hκ] at lower
  nlinarith

end Abstract

lemma hallHs_row (σ : ℤ) (w : Fin 4 → ℤ) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 3 * w 3 =
      σ * w 0 + w 1 + w 2 + w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 3 * w 3 =
      σ * w 0 - w 1 + w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 3 * w 3 =
      σ * w 0 + w 1 - w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 3 * w 3 =
      σ * w 0 - w 1 - w 2 + w 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

section Abstract2

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Abstract completion: a matrix with the properties of `n I - Mᵀ M` factors as `Rᵀ R` with `R` a
`4 × n` matrix of ±1. -/
theorem exists_cube_factor (P : Matrix κ κ ℤ) (n : ℤ) (hn : 0 < n) (hκ : (Fintype.card κ : ℤ) = n)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 4) (hsq : P * P = n • P)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c) :
    ∃ R : Matrix (Fin 4) κ ℤ, (∀ t j, R t j = 1 ∨ R t j = -1) ∧ Rᵀ * R = P := by
  have hrow : ∀ c, ∑ j, P c j * P c j = 4 * n := by
    intro c
    have h : ∑ j, P c j * P j c = n * 4 := by
      have := congrFun (congrFun hsq c) c
      simpa [Matrix.mul_apply, hdiag] using this
    calc ∑ j, P c j * P c j = ∑ j, P c j * P j c :=
          Finset.sum_congr rfl fun j _ => by rw [hsym j c]
      _ = 4 * n := by rw [h]; ring
  have hne : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso
      have : (Fintype.card κ : ℤ) = 0 := by simp
      linarith
    · exact h
  obtain ⟨x0⟩ := hne
  have ext1 := extend_orth P n hκ hdiag hrow heven htri
  -- second column
  obtain ⟨x1, -, o1⟩ := ext1 {x0}
    (by intro c hc d hd hcd; simp at hc hd; exact absurd (hc.trans hd.symm) hcd)
    (by simp) (by simp)
  have e01 : P x0 x1 = 0 := o1 x0 (by simp)
  -- third column
  obtain ⟨x2, -, o2⟩ := ext1 {x0, x1}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have e02 : P x0 x2 = 0 := o2 x0 (by simp)
  have e12 : P x1 x2 = 0 := o2 x1 (by simp)
  -- fourth column
  obtain ⟨x3, -, o3⟩ := ext1 {x0, x1, x2}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  have e03 : P x0 x3 = 0 := o3 x0 (by simp)
  have e13 : P x1 x3 = 0 := o3 x1 (by simp)
  have e23 : P x2 x3 = 0 := o3 x2 (by simp)
  set c : Fin 4 → κ := ![x0, x1, x2, x3] with hc
  have horth : ∀ a b, a ≠ b → P (c a) (c b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [hc, e01, e02, e12, e03, e13, e23, hsym x1 x0, hsym x2 x0, hsym x2 x1, hsym x3 x0,
          hsym x3 x1, hsym x3 x2]
  -- the matrix of the four chosen columns
  set N : Matrix κ (Fin 4) ℤ := Matrix.of fun j a => P j (c a) with hN
  have hPN : P * N = n • N := by
    ext j a
    have h := congrFun (congrFun hsq j) (c a)
    simpa [Matrix.mul_apply, hN] using h
  have hsymM : Pᵀ = P := by
    ext a b; exact hsym b a
  have hNP : Nᵀ * P = n • Nᵀ := by
    have := congrArg Matrix.transpose hPN
    rwa [Matrix.transpose_mul, hsymM, Matrix.transpose_smul] at this
  have hNN : Nᵀ * N = (4 * n) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a b
    have h := congrFun (congrFun hsq (c a)) (c b)
    rw [Matrix.mul_apply] at h
    have e : ∀ j, P j (c a) * P j (c b) = P (c a) j * P j (c b) := fun j => by rw [hsym j (c a)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hN, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [hdiag, if_pos rfl]; ring
    · rw [horth a b hab, if_neg hab]; ring
  set Q : Matrix κ κ ℤ := (4 : ℤ) • P - N * Nᵀ with hQ
  have e1 : P * (N * Nᵀ) = n • (N * Nᵀ) := by
    rw [← Matrix.mul_assoc, hPN, Matrix.smul_mul]
  have e2 : N * Nᵀ * P = n • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, hNP, Matrix.mul_smul]
  have e3 : N * Nᵀ * (N * Nᵀ) = (4 * n) • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hQQ : Q * Q = (4 * n) • Q := by
    rw [hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq, e1, e2, e3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQsym : ∀ j k, Q j k = Q k j := by
    intro j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [hsym j k]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hQnonneg : ∀ j, 0 ≤ Q j j := by
    intro j
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpos : 0 ≤ ∑ k, Q j k * Q k j :=
      Finset.sum_nonneg fun k _ => by rw [hQsym k j]; exact mul_self_nonneg _
    rw [h] at hpos
    by_contra hneg
    push_neg at hneg
    nlinarith
  have htrace : ∑ j, Q j j = 0 := by
    have t1 : ∑ j, (N * Nᵀ) j j = 16 * n := by
      have := Matrix.trace_mul_comm N Nᵀ
      simp only [Matrix.trace, Matrix.diag_apply] at this
      rw [this, hNN]
      simp [Matrix.smul_apply, Fin.sum_univ_four]
      ring
    have t0 : ∀ j, Q j j = 16 - (N * Nᵀ) j j := by
      intro j
      rw [hQ, Matrix.sub_apply, Matrix.smul_apply, hdiag]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_sub_distrib, t1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hκ]; ring
  have hQdiag0 : ∀ j, Q j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnonneg j).mp htrace j (Finset.mem_univ j)
  have hQ0 : ∀ j k, Q j k = 0 := by
    intro j k
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hQdiag0, mul_zero] at h
    have hnn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Q j k * Q k j := fun k _ => by
      rw [hQsym k j]; exact mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
    rw [hQsym k j] at this
    exact mul_self_eq_zero.mp this
  have h4P : ∀ j k, 4 * P j k = ∑ a, N j a * N k a := by
    intro j k
    have := hQ0 j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    linarith
  -- arithmetic of a column of N
  have hNapp : ∀ j a, N j a = P j (c a) := fun j a => rfl
  have hNev : ∀ j a, (2 : ℤ) ∣ N j a := fun j a => heven j (c a)
  have hNcong : ∀ j a b, (4 : ℤ) ∣ N j a - N j b := by
    intro j a b
    rw [hNapp, hNapp]
    by_cases hab : a = b
    · subst hab; simp
    · have hcab : c a ≠ c b := fun h => by
        have := horth a b hab
        rw [h, hdiag] at this
        norm_num at this
      by_cases hja : j = c a
      · subst hja; rw [hdiag, horth a b hab]; norm_num
      · by_cases hjb : j = c b
        · subst hjb; rw [hdiag, hsym (c b) (c a), horth a b hab]; norm_num
        · have h := htri (c a) (c b) j hcab (Ne.symm hjb) (Ne.symm hja)
          rw [horth a b hab, hsym (c b) j, hsym (c a) j] at h
          have h2 := heven j (c b)
          omega
  have hNsq : ∀ j, N j 0 * N j 0 + N j 1 * N j 1 + N j 2 * N j 2 + N j 3 * N j 3 = 16 := by
    intro j
    have := h4P j j
    rw [hdiag, Fin.sum_univ_four] at this
    linarith
  have htype := fun j => four_types (N j 0) (N j 1) (N j 2) (N j 3) (hNev j 0) (hNev j 1)
    (hNev j 2) (hNev j 3) (hNcong j 0 1) (hNcong j 0 2) (hNcong j 0 3) (hNsq j)
  -- all columns of the second type have the same parity
  have hpar : ∀ j k,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) →
      ((N k 0 = 2 ∨ N k 0 = -2) ∧ (N k 1 = 2 ∨ N k 1 = -2) ∧ (N k 2 = 2 ∨ N k 2 = -2) ∧
        (N k 3 = 2 ∨ N k 3 = -2)) →
      N j 0 * N j 1 * N j 2 * N j 3 = N k 0 * N k 1 * N k 2 * N k 3 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hc0 : ∀ i, (N i 0 = 2 ∨ N i 0 = -2) → i ≠ c 0 := by
        intro i hi h
        rw [h, hNapp, hdiag] at hi
        norm_num at hi
      have h := htri (c 0) j k (Ne.symm (hc0 j hj.1)) hjk (Ne.symm (hc0 k hk.1))
      rw [hsym (c 0) j, hsym (c 0) k, ← hNapp, ← hNapp] at h
      have hd : (4 : ℤ) ∣ P j k := by
        rcases hj.1 with e | e <;> rcases hk.1 with f | f <;> rw [e, f] at h <;> omega
      have h4 := h4P j k
      rw [Fin.sum_univ_four] at h4
      exact parity_same _ _ _ _ _ _ _ _ (P j k) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hk.1 hk.2.1
        hk.2.2.1 hk.2.2.2 h4 hd
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) → N j 0 * N j 1 * N j 2 * N j 3 = -16 * σ := by
    by_cases hex : ∃ j0, ((N j0 0 = 2 ∨ N j0 0 = -2) ∧ (N j0 1 = 2 ∨ N j0 1 = -2) ∧
        (N j0 2 = 2 ∨ N j0 2 = -2) ∧ (N j0 3 = 2 ∨ N j0 3 = -2))
    · obtain ⟨j0, hj0⟩ := hex
      have hprod : N j0 0 * N j0 1 * N j0 2 * N j0 3 = 16 ∨
          N j0 0 * N j0 1 * N j0 2 * N j0 3 = -16 := by
        obtain ⟨h0, h1, h2, h3⟩ := hj0
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
          rcases h3 with e3 | e3 <;> rw [e0, e1, e2, e3] <;> norm_num
      rcases hprod with hp | hp
      · exact ⟨-1, Or.inr rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
    · exact ⟨1, Or.inl rfl, fun j hj => absurd ⟨j, hj⟩ hex⟩
  have hcol : ∀ j,
      (σ * N j 0 + N j 1 + N j 2 + N j 3 = 4 ∨ σ * N j 0 + N j 1 + N j 2 + N j 3 = -4) ∧
      (σ * N j 0 - N j 1 + N j 2 - N j 3 = 4 ∨ σ * N j 0 - N j 1 + N j 2 - N j 3 = -4) ∧
      (σ * N j 0 + N j 1 - N j 2 - N j 3 = 4 ∨ σ * N j 0 + N j 1 - N j 2 - N j 3 = -4) ∧
      (σ * N j 0 - N j 1 - N j 2 + N j 3 = 4 ∨ σ * N j 0 - N j 1 - N j 2 + N j 3 = -4) := by
    intro j
    rcases htype j with hA | hB
    · exact cubeA σ _ _ _ _ hσ hA
    · exact cubeB σ _ _ _ _ hσ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (hσB j hB)
  -- the four new rows
  set R4 : Matrix (Fin 4) κ ℤ := (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) * Nᵀ with hR4
  have hR4app : ∀ t j, R4 t j = (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 0 * N j 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 1 * N j 1 +
      (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 2 * N j 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 3 * N j 3 := by
    intro t j
    rw [hR4, Matrix.mul_apply, Fin.sum_univ_four]
    rfl
  have hR4val : ∀ t j, R4 t j = 4 ∨ R4 t j = -4 := by
    intro t j
    obtain ⟨c0, c1, c2, c3⟩ := hcol j
    obtain ⟨r0, r1, r2, r3⟩ := hallHs_row σ (fun a => N j a)
    fin_cases t
    · change R4 0 j = 4 ∨ R4 0 j = -4
      rw [hR4app, r0]; exact c0
    · change R4 1 j = 4 ∨ R4 1 j = -4
      rw [hR4app, r1]; exact c1
    · change R4 2 j = 4 ∨ R4 2 j = -4
      rw [hR4app, r2]; exact c2
    · change R4 3 j = 4 ∨ R4 3 j = -4
      rw [hR4app, r3]; exact c3
  refine ⟨Matrix.of fun t j => R4 t j / 4, fun t j => ?_, ?_⟩
  · show R4 t j / 4 = 1 ∨ R4 t j / 4 = -1
    rcases hR4val t j with h | h <;> rw [h] <;> norm_num
  · have hR4R : ∀ t j, R4 t j = 4 * (R4 t j / 4) := by
      intro t j
      rcases hR4val t j with h | h <;> rw [h] <;> norm_num
    have hm : R4ᵀ * R4 = (4 : ℤ) • (N * Nᵀ) := by
      rw [hR4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ, hallHs_gram σ hσ, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    ext j k
    have h16 := congrFun (congrFun hm j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h16
    rw [← h4P j k] at h16
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have e2 : ∑ t, R4 t j * R4 t k = 16 * ∑ t, (R4 t j / 4) * (R4 t k / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [hR4R t j, hR4R t k]
      ring
    linarith

end Abstract2

/-- **Completion, four rows short (integer form).** -/
theorem hadOrder_of_int_partial_four {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι + 4 = n) (h4 : 4 ∣ n) :
    HadOrder n := by
  have hsq1 : ∀ i j, M i j * M i j = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  set P : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Mᵀ * M with hP
  have hPapp : ∀ a b, P a b = (if a = b then (n : ℤ) else 0) - ∑ r, M r a * M r b := by
    intro a b
    rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcZ : (Fintype.card ι : ℤ) + 4 = n := by exact_mod_cast hc
  have h4Z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  have hn : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ Fintype.card ι := Int.natCast_nonneg _
    linarith
  have hsym : ∀ a b, P a b = P b a := by
    intro a b
    rw [hPapp, hPapp]
    congr 1
    · by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hdiag : ∀ a, P a a = 4 := by
    intro a
    rw [hPapp, if_pos rfl]
    simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hMM : Mᵀ * M * (Mᵀ * M) = (n : ℤ) • (Mᵀ * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hsq : P * P = (n : ℤ) • P := by
    rw [hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [hMM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heven : ∀ a b, (2 : ℤ) ∣ P a b := by
    intro a b
    have hs : (2 : ℤ) ∣ ∑ r, (M r a * M r b + 1) := Finset.dvd_sum fun r _ => by
      rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rw [h, g] <;> norm_num
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [hPapp]
    have hn2 : (2 : ℤ) ∣ (n : ℤ) := Dvd.dvd.trans (by norm_num) h4Z
    split_ifs <;> omega
  have htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c := by
    intro a b c hab hbc hac
    have hs : (4 : ℤ) ∣ ∑ r, (M r a * M r b + M r b * M r c + M r a * M r c + 1) :=
      Finset.dvd_sum fun r _ => by
        rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rcases h1 r c with f | f <;>
          rw [h, g, f] <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    rw [hPapp, hPapp, hPapp, if_neg hab, if_neg hbc, if_neg hac]
    omega
  obtain ⟨R, hR1, hR2⟩ := exists_cube_factor P n hn (by simp) hsym hdiag hsq heven htri
  -- assemble the square matrix
  set F : Matrix (ι ⊕ Fin 4) (Fin n) ℤ :=
    Matrix.of fun s j => Sum.elim (fun i => M i j) (fun t => R t j) s with hF
  have hFF : ∀ a b, ∑ s, F s a * F s b = if a = b then (n : ℤ) else 0 := by
    intro a b
    rw [Fintype.sum_sum_type]
    have hR := congrFun (congrFun hR2 a) b
    rw [Matrix.mul_apply] at hR
    simp only [Matrix.transpose_apply] at hR
    simp only [hF, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hR, hPapp]
    ring
  have hFentry : ∀ s a, F s a = 1 ∨ F s a = -1 := by
    intro s a
    rcases s with i | t
    · exact h1 i a
    · exact hR1 t a
  let e : ι ⊕ Fin 4 ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; exact hc)
  rw [hadOrder_iff_int_odd]
  refine ⟨Matrix.of fun a k => F (e.symm k) a, fun a k => ?_, ?_⟩
  · show Odd (F (e.symm k) a)
    rcases hFentry (e.symm k) a with h | h <;> rw [h]
    · exact odd_one
    · exact ⟨-1, by ring⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun s => F s a * F s b), hFF]
    split_ifs <;> simp

/-- Completion, four rows short, for an arbitrary finite column type. -/
theorem hadOrder_of_int_partial_four' {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (M : Matrix ρ κ ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ρ ρ ℤ)) (hρ : Fintype.card ρ + 4 = n)
    (hκ : Fintype.card κ = n) (h4 : 4 ∣ n) : HadOrder n := by
  let e := Fintype.equivFinOfCardEq hκ
  refine hadOrder_of_int_partial_four (M.submatrix id e.symm) (fun i j => h1 _ _) ?_ hρ h4
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h2]

theorem hadOrder_of_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (hs : Fintype.card ι = 2 * s) (U V : Matrix ι ι ℤ) (C0 : Matrix ι (Fin 4) ℤ)
    (hA : ∀ i j, U i j + V i j = 1 ∨ U i j + V i j = -1)
    (hB : ∀ i j, U i j - V i j = 1 ∨ U i j - V i j = -1)
    (hC : ∀ i t, C0 i t = 1 ∨ C0 i t = -1)
    (hV : V * Vᵀ = ((s : ℤ) + 1) • (1 : Matrix ι ι ℤ))
    (hU : (2 : ℤ) • (U * Uᵀ) + C0 * C0ᵀ = (2 * (s : ℤ) + 2) • (1 : Matrix ι ι ℤ)) :
    HadOrder (4 * s + 4) := by
  have hVe : ∀ i k, ∑ j, V i j * V k j = ((s : ℤ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hV i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have hUe : ∀ i k, 2 * ∑ j, U i j * U k j + ∑ t, C0 i t * C0 k t =
      (2 * (s : ℤ) + 2) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hU i) k
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have same : ∀ i k, ∑ j, (U i j + V i j) * (U k j + V k j) + ∑ j, (U i j - V i j) * (U k j - V k j) =
      2 * ∑ j, U i j * U k j + 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have cross : ∀ i k, ∑ j, (U i j + V i j) * (U k j - V k j) + ∑ j, (U i j - V i j) * (U k j + V k j) =
      2 * ∑ j, U i j * U k j - 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set M : Matrix (ι ⊕ ι) (Fin 4 ⊕ (ι ⊕ ι)) ℤ := Matrix.of fun r c =>
    Sum.elim
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j + V i j) (fun j => U i j - V i j)) c)
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j - V i j) (fun j => U i j + V i j)) c) r with hM
  refine hadOrder_of_int_partial_four' M ?_ ?_ ?_ ?_ ⟨s + 1, by ring⟩
  · rintro (i | i) (t | j | j) <;> simp only [hM, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hC i t
    · exact hA i j
    · exact hB i j
    · exact hC i t
    · exact hB i j
    · exact hA i j
  · ext r r'
    rcases r with i | i <;> rcases r' with k | k <;>
      simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero]
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
    · have h1 := cross i k
      have h2 := hUe i k
      have h3 := hVe i k
      linarith
    · have h1 := cross k i
      have h2 := hUe i k
      have h3 := hVe i k
      have e1 : ∑ j, (U i j - V i j) * (U k j + V k j) = ∑ j, (U k j + V k j) * (U i j - V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ j, (U i j + V i j) * (U k j - V k j) = ∑ j, (U k j - V k j) * (U i j + V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : ∑ j, U k j * U i j = ∑ j, U i j * U k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e4 : ∑ j, V k j * V i j = ∑ j, V i j * V k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
  · rw [Fintype.card_sum, hs]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hs]; ring

theorem exists_isHadZ_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix H := by
  obtain ⟨M, hodd, h2⟩ := hadOrder_iff_int_odd.mp h
  refine ⟨M, ?_, h2⟩
  have hrow : ∀ i, ∑ j, M i j * M i j = n := fun i => by
    have := congrFun (congrFun h2 i) i
    simpa [Matrix.mul_apply] using this
  intro i j
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
    have := one_le_mul_self_of_odd (hodd i j); linarith
  have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hrow i]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_one_iff.mp (by linarith)

lemma int_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ) (n : ℤ)
    (hn : n ≠ 0) (h : K * Kᵀ = n • (1 : Matrix ι ι ℤ)) : Kᵀ * K = n • (1 : Matrix ι ι ℤ) := by
  set Kq : Matrix ι ι ℚ := K.map (Int.cast : ℤ → ℚ) with hKq
  have hq : Kq * Kqᵀ = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    exact h2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h1 : Kq * (((n : ℚ)⁻¹) • Kqᵀ) = 1 := by
    rw [Matrix.mul_smul, hq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have h2 : (((n : ℚ)⁻¹) • Kqᵀ) * Kq = 1 := mul_eq_one_comm.mp h1
  have h3 : Kqᵀ * Kq = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hnq, one_smul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
  have key : ((∑ k, K k i * K k j : ℤ) : ℚ) = ((n * (if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    exact this
  exact_mod_cast key

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section FieldChar

variable {chiZ : F → ℤ} (hchiZ : ∀ x : F, chiZ x = quadraticChar F x)

include hchiZ

lemma chiZ_cases {a : F} (ha : a ≠ 0) : chiZ a = 1 ∨ chiZ a = -1 := by
  rw [hchiZ]
  exact quadraticChar_dichotomy ha

lemma chiZ_mul_self {a : F} (ha : a ≠ 0) : chiZ a * chiZ a = 1 := by
  rcases chiZ_cases hchiZ ha with h | h <;> rw [h] <;> norm_num

lemma chiZ_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chiZ (a - y) * chiZ (b - y) = -1 := by
  simp_rw [hchiZ]
  have different : -a ≠ -b := by
    intro h
    apply hab
    simpa only [neg_neg] using congrArg (fun z : F => -z) h
  have h := OMA.R_oeis_a007299_R2.character_correlation hF (-a) (-b) different
  rw [← Equiv.sum_comp (Equiv.neg F)
    (fun y => quadraticChar F (y - -a) * quadraticChar F (y - -b))] at h
  simpa only [Equiv.neg_apply, neg_sub_neg] using h

lemma chiZ_corr_self (a : F) :
    ∑ y : F, chiZ (a - y) * chiZ (a - y) = (Fintype.card F : ℤ) - 1 := by
  simp_rw [hchiZ]
  calc
    _ = ∑ y : F, ((1 : ℤ) - if y = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y = a
      · simp [h]
      · rw [if_neg h, sub_zero, ← sq]
        exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Gram matrix of the core `𝒞 x y = χ(x - y)` on the nonzero elements. -/
lemma core_gram (hF : ringChar F ≠ 2) (x y : {x : F // x ≠ 0}) :
    ∑ z : {z : F // z ≠ 0}, chiZ (x.1 - z.1) * chiZ (y.1 - z.1) =
      if x = y then (Fintype.card F : ℤ) - 2 else -1 - chiZ x.1 * chiZ y.1 := by
  have key := Fintype.sum_eq_add_sum_subtype_ne (fun z : F => chiZ (x.1 - z) * chiZ (y.1 - z)) 0
  simp only [sub_zero] at key
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [chiZ_corr_self hchiZ, chiZ_mul_self hchiZ x.2] at key
    linarith
  · rw [if_neg hxy]
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [chiZ_corr hchiZ hF hne] at key
    linarith

end FieldChar

/-- **Miyamoto's theorem** (via the decoupled form): a finite field of odd order `q` and a Hadamard
matrix of order `q - 1` give a Hadamard matrix of order `4q`. -/
theorem hadOrder_miyamoto (hF : ringChar F ≠ 2) (hK : HadOrder (Fintype.card F - 1)) :
    HadOrder (4 * Fintype.card F) := by
  classical
  obtain ⟨chiZ, hchiZ⟩ : ∃ chiZ : F → ℤ, ∀ x : F, chiZ x = quadraticChar F x := ⟨_, fun _ => rfl⟩
  have hcard0 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    simp [Fintype.card_subtype_compl]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  set s := Fintype.card F - 1 with hs
  obtain ⟨K0, hK0e, hK0g⟩ := exists_isHadZ_of_hadOrder hK
  have hsq : (Fintype.card F : ℤ) = (s : ℤ) + 1 := by
    have : Fintype.card F = s + 1 := by omega
    exact_mod_cast this
  let e : {x : F // x ≠ 0} ≃ Fin s := Fintype.equivFinOfCardEq hcard0
  set K : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := K0.submatrix e e with hKdef
  have hKe : ∀ x y, K x y = 1 ∨ K x y = -1 := fun x y => hK0e _ _
  have hKK : K * Kᵀ = (s : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hKdef, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK0g]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  -- the two matrices and the border
  set Cc : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := Matrix.of fun x y => chiZ (x.1 - y.1)
    with hCc
  have hCc_diag : ∀ x, Cc x x = 0 := fun x => by simp [hCc, hchiZ]
  have hCc_off : ∀ x y, x ≠ y → (Cc x y = 1 ∨ Cc x y = -1) := fun x y hxy => by
    have : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    simpa [hCc] using chiZ_cases hchiZ this
  have hCcG : ∀ x y, ∑ z, Cc x z * Cc y z =
      if x = y then (s : ℤ) - 1 else -1 - chiZ x.1 * chiZ y.1 := by
    intro x y
    have := core_gram hchiZ hF x y
    simp only [hCc, Matrix.of_apply]
    rw [this, hsq]
    split_ifs <;> ring
  have hs0 : s ≠ 0 := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hsZ : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
  have hKtK : Kᵀ * K = (s : ℤ) • (1 : Matrix _ _ ℤ) := int_transpose_mul_self K s hsZ hKK
  set U : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks Cc 0 0 Cc with hU
  set V : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks 1 K (-Kᵀ) 1 with hV
  set C0 : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) (Fin 4) ℤ := Matrix.of fun r =>
    Sum.elim (fun x => ![1, 1, chiZ x.1, chiZ x.1]) (fun x => ![1, -1, chiZ x.1, -chiZ x.1]) r
    with hC0
  have hres := hadOrder_of_decoupled (ι := {x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) s
    (by rw [Fintype.card_sum, hcard0]; ring) U V C0 ?_ ?_ ?_ ?_ ?_
  · have e4 : 4 * s + 4 = 4 * Fintype.card F := by omega
    rwa [e4] at hres
  · -- U + V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · simpa [hU, hV] using hKe x y
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- U - V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · rcases hKe x y with h | h <;> simp [hU, hV, h]
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- C0 entries
    rintro (x | x) t <;> fin_cases t <;> rcases chiZ_cases hchiZ x.2 with h | h <;> simp [hC0, h]
  · -- V Vᵀ
    rw [hV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKK, hKtK, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_smul, one_smul, add_comm]
    · abel
    · abel
    · rw [add_smul, one_smul]
  · -- 2 U Uᵀ + C0 C0ᵀ
    ext r r'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four]
    rcases r with x | x <;> rcases r' with y | y <;>
      simp only [hU, hC0, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hCcG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring
    · ring
    · ring
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring

end Field

theorem integer_miyamoto (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (hK : ∃ K : Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix K) :
    ∃ H : Matrix (Fin (4 * Fintype.card F)) (Fin (4 * Fintype.card F)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix H := by
  apply exists_isHadZ_of_hadOrder
  apply hadOrder_miyamoto hF
  rw [hadOrder_iff_int_odd]
  obtain ⟨K, hK⟩ := hK
  refine ⟨K, ?_, hK.2⟩
  intro i j
  rcases hK.1 i j with h | h <;> rw [h]
  · exact odd_one
  · exact ⟨-1, by ring⟩

end OMAHadMiyamoto

namespace LTSHad

def candidates : List ℕ := [23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163, 167, 179, 183, 189, 191, 193, 209, 213, 219, 223, 233, 235, 239, 241, 245, 247, 249, 251, 253, 257, 259, 267, 269, 275, 277, 283, 287, 295, 299, 303, 305, 311, 317, 319, 325, 329, 335, 341, 343, 345, 347, 349, 353, 359, 361, 369, 373, 377, 389, 391, 397, 401, 403, 409, 413, 419, 423, 433, 435, 443, 445, 449, 451, 455, 457, 459, 461, 463, 473, 475, 479, 485, 487, 491, 493]

def smallCandidates : List ℕ := [23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem candidates_complete : ∀ index : Fin 501, Odd index.val →
    ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
    index.val ∈ candidates := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem smallCandidates_complete : ∀ index : Fin 167, Odd index.val →
    ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
    index.val ∈ smallCandidates := by
  decide +kernel

lemma witness_of_hexI {n : ℕ} (h : HexI n) :
    ∃ table : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix table := by
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix, Fintype.card_fin] using h

lemma hexI_of_witness {n : ℕ}
    (h : ∃ table : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a007299.IsHadamardMatrix table) : HexI n := by
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix, Fintype.card_fin] using h

lemma hex_double {n : ℕ} (h : HexI n) : HexI (2 * n) := by
  obtain ⟨table, good⟩ := witness_of_hexI h
  exact hexI_of_witness (OMA.R_oeis_a007299_R2.doubling good)

end LTSHad

namespace LTSHad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_23 : HexI (4 * 23) :=
  gs_packed 22
    3909084
    4817298
    1877304
    1146504
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_29 : HexI (4 * 29) :=
  gs_packed 28
    120974136
    389286714
    39587472
    228725100
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_39 : HexI (4 * 39) :=
  gs_packed 38
    499333381584
    344751321154
    473212019336
    468701397222
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_43 : HexI (4 * 43) :=
  gs_packed 42
    5117392458156
    5117392458156
    3755977809018
    1395688473793
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_47 : HexI (4 * 47) :=
  gs_packed 46
    65168284714926
    52206268122953
    65168286021713
    88531205687113
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_59 : HexI (4 * 59) :=
  gs_packed 58
    437091855667246112
    235746216561030177
    437091855960427487
    340714535449211937
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_65 : HexI (4 * 65) :=
  gs_packed 64
    32374889200631854576
    12701519162707093890
    784179586197400812
    6709323671786651200
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_67 : HexI (4 * 67) :=
  gs_packed 66
    61808106872519771730
    7860292854920327566
    114717466348671366736
    7339548030373285052
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_73 : HexI (4 * 73) :=
  gs_packed 72
    9042599403342592790176
    1715294641098217138176
    8094605636775596943008
    23389805723951640927
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_81 : HexI (4 * 81) :=
  gs2_packed 8 8
    630468148537486398168526
    1226581758506390952120905
    232077170398846333815429
    2068856789973291790370563
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_89 : HexI (4 * 89) :=
  gs_packed 88
    113974647585430478000108224
    421700132593588082370006335
    113974647201934702312279359
    197269887432597830407146815
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_93 : HexI (4 * 93) :=
  gs_packed 92
    2598311555733345003793503866
    3997333041610256279656339788
    9791329286632119855180460524
    5606887207705569911202946152
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_101 : HexI (4 * 101) :=
  spence_packed 99
    410811836209302887598968423125
    24395363851291877618874379350
    24395363851294129418688064596
    55674014173602952415937886624
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_103 : HexI (4 * 103) :=
  gs_packed 102
    7794179692703159759099620882872
    443043060329971472411804821444
    7882672018541227811069763415694
    9021438811519065711278011865630
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_107 : HexI (4 * 107) :=
  gs_packed 106
    119248894060070021979558352815746
    63299323569783054129665832089981
    119248894061210615305632627521917
    98959953258289715935848051472765
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_109 : HexI (4 * 109) :=
  gs_packed 108
    123459675551352000816092535023078
    133430319674679116411051224115224
    441819033027258125526959733944914
    230730465453557616443923388797274
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_113 : HexI (4 * 113) :=
  gs_packed 112
    3344197861305871323060357997126506
    7986437295470406459173996972920784
    4990453293018079577299979729491238
    9291803127227728181044594075947476
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_119 : HexI (4 * 119) :=
  gs_packed 118
    359802979893708438310212668804752794
    404230419027649635635704678547092151
    643261204488558214325666905744822693
    599442256243051743344440642480621193
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_127 : HexI (4 * 127) :=
  gs_packed 126
    30790515292689894969866990722818747158
    164553985446118980021128635465599674774
    170031998885396078193270883716963993398
    144750698989741433121040559526395792544
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_133 : HexI (4 * 133) :=
  gs_packed 132
    7942647804560016447713734847576855692612
    6380609705683622259289542672990016437768
    1403403954254707772143955877925547868370
    8097323306954330336317689630496586843542
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_149 : HexI (4 * 149) :=
  spence_packed 147
    353024592154045679079155997483901472280655105
    24758326043423676451150098424897699664054550
    24758326043423676451187877356760656825764116
    60230286346533571983165205272000523227290024
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_151 : HexI (4 * 151) :=
  gs_packed 150
    1144267159190969317896070117456432421177003314
    720663383830420833255545847144864618580641812
    2486594102399190239895960764092477504680166398
    1846614654125591630493096650747539574244785736
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_153 : HexI (4 * 153) :=
  gs_packed 152
    4099740666797090884077736836929091454289979290
    5011548844889436015451228469271824981868088395
    605884980572856658443354005787406617452730057
    1700890339459985114906209909947831493758352665
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_163 : HexI (4 * 163) :=
  gs_packed 162
    1664259177461776699951958694591402940219036787638
    6216067312173878904540994703258213788490468754946
    10385147151030179519217636758261853422182935052370
    3461422350741554151044530629799274536264528082016
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

end LTSHad

namespace LTSHad

lemma smallResidual (k : ℕ) (hk : k ∈ smallCandidates) : HexI (4 * k) := by
  simp only [smallCandidates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex4_23
  · exact hex4_29
  · exact hex4_39
  · exact hex4_43
  · exact hex4_47
  · exact hex4_59
  · exact hex4_65
  · exact hex4_67
  · exact hex4_73
  · exact hex4_81
  · exact hex4_89
  · exact hex4_93
  · exact hex4_101
  · exact hex4_103
  · exact hex4_107
  · exact hex4_109
  · exact hex4_113
  · exact hex4_119
  · exact hex4_127
  · exact hex4_133
  · exact hex4_149
  · exact hex4_151
  · exact hex4_153
  · exact hex4_163

theorem hex_all : ∀ k : ℕ, k ≤ 166 → HexI (4 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k earlier =>
    intro bounded
    by_cases zero : k = 0
    · subst k
      exact ⟨0, fun row => Fin.elim0 row, by ext row; exact Fin.elim0 row⟩
    rcases Nat.even_or_odd k with even | odd
    · obtain ⟨half, value⟩ := even
      have h := hex_double (earlier half (by omega) (by omega))
      rwa [show 2 * (4 * half) = 4 * k by omega] at h
    · have parity := Nat.odd_iff.mp odd
      by_cases largeField : IsPrimePow (4 * k - 1)
      · have h := hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders largeField (by omega)).1 (by omega))
        rwa [show 4 * k - 1 + 1 = 4 * k by omega] at h
      by_cases smallField : IsPrimePow (2 * k - 1)
      · have h := hexI_of_witness ((OMA.R_oeis_a007299_R2.paley_orders smallField (by omega)).2 (by omega))
        rwa [show 2 * (2 * k - 1 + 1) = 4 * k by omega] at h
      exact smallResidual k (smallCandidates_complete ⟨k, by omega⟩ odd largeField smallField)

end LTSHad

namespace LTSHad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_167 : HexI (4 * 167) :=
  spence_packed 165
    11336925904232070921862902968049870638747089979535
    83165944564197203181103288701180269741636008697007
    63184859428082182037101525148455679549839086839480
    66719102035167690100362103759850597204886104365736
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_179 : HexI (4 * 179) :=
  spence_packed 177
    70121343773285108333462487176318804700381710047779896
    261303511196221403921739415382428216931229323465116414
    55320124410354030206159373192509677715719934210879487
    215823660436680236816673783187086220903059972184936134
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_183 : HexI (4 * 183) :=
  gs_packed 182
    394961617342555734720455866558867507645421688738956054
    2937944096392833968245530346797492448453107232366597699
    9322020228461114814052090165093119737363988860790314563
    394961623266533698867018478791086018743786747236564201
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_189 : HexI (4 * 189) :=
  gs_packed 188
    100385690933579459862556187347604878824134917759910054956
    153799743759961397852800395804365421976901381959738905319
    630837972946980502268428830604778220672209117792372183783
    100385691228433691239801895816358797354774214643431470035
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_191 : HexI (4 * 191) :=
  gs_packed 190
    1203666881686036239012168173864534326272637116955684756095
    1204068618745118962553459981037476220550533042310869022071
    1592535961973934542986653847062891938746580424431679254453
    376521615286920314078152904388060206002623325146991728439
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_209 : HexI (4 * 209) :=
  gs_packed 208
    743226314733919666029213370384760857884819464917807629043160464
    79525963926683355048271220893894112196944816228558355379858031
    743226314733919666029213370384777219361192270527241086287293039
    743226314733919666029213370384797501770795922197665033538579055
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_213 : HexI (4 * 213) :=
  gs_packed 212
    4433584779163388673084444813996285352632865124869471172363362084
    12664640968931209273182412231598632612690685310047774119879871853
    7088103624214802292385542288627598662415180172898213796142484845
    678970995606855775423232222931952849398587960579894391275883885
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_219 : HexI (4 * 219) :=
  gs_packed 218
    514759610664483811666756409172700926825779922160479094250379431344
    250176012615971712737828636123328887754958943221872318241694709075
    327741490778324162312431044317279685921982214923244858736869137905
    498297162667892457129472088125309553422101599023766668363832686427
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_223 : HexI (4 * 223) :=
  gs_packed 222
    8916724570579155077110666842105660028244990848581463788822324844623
    2916052755589051863350045800424854561430280138836619292200845939331
    10884228320601591478296170572356299945540231425806385190902352515371
    11918811349558735677907861509690129159444173043784480018466851573893
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_235 : HexI (4 * 235) :=
  gs_packed 234
    15041462276695261625632159682729315808793681318105972765533992606325110
    33936281492069465959705502711207586239748172801358693913888922965302615
    45099465982955015927432896823432151859806523459241633718112941940665563
    375224056353653484318276358020054787148436038126344101659442226982107
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_239 : HexI (4 * 239) :=
  gs_packed 238
    54171743450594789269406903594291623552839866842742621136508274116057825
    133484317932808687283788962711547896135366210275641409195549961020185469
    501290048617950821762032989427439972029147215195786980276291984259311507
    138338553476711886794439553016594290438041530202556139835048884743982025
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_245 : HexI (4 * 245) :=
  gs_packed 244
    17852641787187913700528325102194120328693886798170712758101445978007277192
    15918270512334418541986079988090204792917805156983275666967832348041511659
    31757664910356920698038301099425499407656189223187624028539395375228224673
    33360546685350511807750107505378401241662608189683921287251370688216697027
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_247 : HexI (4 * 247) :=
  gs_packed 246
    189260689394025656998823106773075424183993413631935026211650296285007018504
    129506641316296854165769321501204973794587177378661083689653489783408047461
    148276629920508591586775115717475403550768078540346852487159558448972106475
    200934330886998961586675456949795787722228536356230550848421247146848306567
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_249 : HexI (4 * 249) :=
  gs_packed 248
    449979590138544086291113651154804175596543520849502122450232093329335425792
    630374644338191235962273160828477490459470484550472089024488123276626364745
    469001736558452223205587375310575496581317222662703280360661450309432379721
    385593093500409067211511753783639388463834946089108940658545630027608361289
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_251 : HexI (4 * 251) :=
  gs_packed 250
    52965280794425670650295047753720539011539139336143150074536049197340753652
    513636278905386120670303592511140215110739855352081860198522746139956938820
    291364460382070376106578412880107332958551128026588478568122920587815726678
    2844869184268789737870611245054648631008140836119737076387094450865481286060
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_253 : HexI (4 * 253) :=
  gs_packed 252
    1642474012277976093492550299016915063135760921065078176619070330889659633766
    10492062692618160658875240732332620397037898593332938994319710826745432675371
    9688356266685767146640131717816613282846305870631131991559953281876027601699
    891798023941908371415791623412546702208376018388027793470678022229697476463
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_257 : HexI (4 * 257) :=
  gs_packed 256
    167100338068144576075880666719835632936555779751004377774297332348720509401160
    64483840406487814771261303297540182769643907213355811841154461059673981667255
    167100338068144576075880666719835632936706561142632435272645437233682022090679
    167100338068144576075880666719835632937046843509553373736108811841113790302135
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_259 : HexI (4 * 259) :=
  gs_packed 258
    704551231693844975318114112196510948231515903317993892808776063909691210784212
    476667471697531626514466469709541901162459967421003722239839221948398757424885
    241829403534485276560928580409022714422992696060219374811974805629262545779853
    13950033818896835774018929310593871689042582047050608393729301196935226101677
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_267 : HexI (4 * 267) :=
  gs_packed 266
    91812289458268395555738782859004919389935003185960196775424225023197696925856768
    126224542791966342567817017173685730269487669752933625004429981508342070265767497
    175023341157511087790674652846424984006807601409217328919839826290882760801773129
    106748137247242517227256727737714684894177051923338102528695094086088764712019529
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_275 : HexI (4 * 275) :=
  gs2_packed 4 54
    46337294690346935260641706853832850178410087315845769452209523158043460960118659418
    14371108191707098205591477734402135093376400270025470404378505959991528288716564132
    17737431987316193142262433368160760595209542501691658567627489551602045399174532487
    17737431987316191457265766671245844822427808390831188827700000163469254265670782343
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_283 : HexI (4 * 283) :=
  gs_packed 282
    325523446211326156419489625010620100589580396355361460567266188259971628731016655604
    13815120609604876628946879303572167607975877978985670830943649047939899633270793806156
    7391408481129092583893681762379826598131008293605376428521594411791869610080864596570
    2332659098970366560840405082930486699930118334777732504501459667152185784169727396750
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_287 : HexI (4 * 287) :=
  gs_packed 286
    173144581870147148109289583268504861310667229336200411459948176649515450633263134577316
    59612346123530115154530409213738655461244874849741539636265005088259468348917590618467
    205620342813808938713023352009901206868680645776883557267393196555653932653188787937523
    90024843963667179310617850065597769271733778512320654007081362096196610529317611029301
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_295 : HexI (4 * 295) :=
  gs_packed 294
    30148165379171484126859370345408424104012846325528646833868029948230450838311868301516148
    42426664344660521993204293600063759438469945540530562269132593782237551795571401752287573
    57154062912386230441855149573928204443273247040502265910889221280752724830796245295802585
    15472917165565701923367947739406562910876876720040550661855033419302773473809901079079129
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_299 : HexI (4 * 299) :=
  gs_packed 298
    165583871550445564722866846333027585644806120219443549702025185956054735419908163590218306
    844690425094341029791456009082833885960519723833840430253783367798171249640073528152748053
    588084772492956169345138215583152778902684324698661852532875009499079425855959689718913287
    437664051938031829115437335264448656107631084739369350942381291295479563258751434226912081
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_303 : HexI (4 * 303) :=
  gs_packed 302
    6673281647200039271512601444135126847639334091000862104199869942877998968891087084277473000
    14801218749799729371270352633472800976725507996646329919611957429634866069194943738069683361
    9626548481844523560398119877798411379646632015784365512787987520003082789579344053549960353
    3309311997569924077405005728022737910257332966511264977841554881040750329127395514231852193
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_305 : HexI (4 * 305) :=
  gs_packed 304
    28253662512097746156310571465441135201135163766930715800410484867795657995867074080506918524
    30097544568203049919428938860612501071545164091519035176483934733814766394188282929485822495
    53459439263228662942078549520286365355713050026012402759704783678421823680956298668546296921
    51233356172375274507641230974490365135362006781130255810390863273312125635250924667330887739
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_311 : HexI (4 * 311) :=
  gs_packed 310
    2962545389073982306882253903886657930978505842644851938756742495994163040177247629499547655534
    3076493126144396427791963228533513964330183487554854496316333499610655919376843600349528528231
    4021006064919572570737604346468250024292656707774295692276414159304903275970850841597285537836
    6527898608208658567653924948333751863683205946315886724671031429215385486010816510497348668
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_319 : HexI (4 * 319) :=
  gs_packed 318
    990708628512624440949402521801378931869114588689540557430073386320765168407412459112627138689526
    881861839275892218340183652430925593206504333366858662022284010889234545913491950483892807991049
    693949540171813109478051254833157636388854505819046207682064860215170559572982217435852278425549
    635368396615103567726700586909620506634168974931136116806089650500475018317567822826320781566259
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_325 : HexI (4 * 325) :=
  gs_packed 324
    62292593233780201958972628310402906115907677966583382651031738670117978828522988039032137700015944
    49888580943566174482172331517892824432388440608581220886912238311713627679441466177583709195741685
    48242216316392316721323695440995289813027892219483031281054107235980063805225689238988011489537987
    61737038965097771567021651969349384071304973235412880889456511553788411129316856478546789268060543
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_329 : HexI (4 * 329) :=
  gs_packed 328
    954979145934886455793868234358905197481670685812821244076652424097106014232451820151806979172885730
    1070489319432166753551068052377743659915067114633845394498199847530435429771007229368305715923819293
    706921740051946816765143935093936495011785587934028829432813343167595269743853659711078286122976545
    556968257462848649591703321859099631542396227779245271506379585215843625031152716531474773517417055
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_335 : HexI (4 * 335) :=
  gs_packed 334
    8730773869520936698902866836291937398643762546862803987592972510371808458987902421848165581757852180
    37512487019938523126150749226069356035730873537778367850101405314828772369565388407636611251912531933
    35897228089448062743228229260200288114706055506079349999750990558147486358231337815985826191293620121
    8154572941120480744246933438930681181225968935575176767239525521795018092293055738440883022972153457
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_341 : HexI (4 * 341) :=
  gs_packed 340
    1950459285557950439223770739153181230967667758328510672451767567872677376131214425145653592440874176230
    2336834031824930714356304501351061594678624196136159109431976816564893549007826493929197741396020430415
    3001570210145354256016364469378809855480351573273109505719417996214787936702378154247442306481463985983
    1145192346070099769051344735140555667888546837876140620135388259374070031202724402727243048763897941911
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_343 : HexI (4 * 343) :=
  gs2_packed 6 48
    825600064695286560303789672780384634942891302150089840020460540493853350778903169391971431798015807120
    17092357872727088164588575233980318157597549624019111263597671066534413040336979611203559952357571932527
    16595642796985611563035597818957697386574106536885836507021045110444934878054508685855852262346453657505
    1322315140436793225857453260824381985491482896586896712054785568861785854843950202262990068554168293471
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_345 : HexI (4 * 345) :=
  gs_packed 344
    30183417422525510491639128086294609577564226137202556535523518410381602058986744270529086824583260991258
    61894838698167159403441762809252327432222182885449370686678349894949362216939319444797701391400880845942
    41976265061843411671003606335512179152148420729835258148918265400850940360796313478860686281484951742436
    61814158269671450304511776205905244128210341816333126600699851344169410019303637404640271517733993104246
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_361 : HexI (4 * 361) :=
  gs2_packed 18 18
    2149837287741960154412828017250671539164612995468767020707097592479959683180360887191558629875368860835658176
    1342034571830135867979927553982739033273284855108856201816061691478469976613283452702355585785342346812859975
    132458251420984036690145030444799259904713290279254024076257204218039762514538616770301984582118450589882019
    1086480184172550822526997378219343134297818795344092778831678371886180646786344746486132464916984684824119589
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_369 : HexI (4 * 369) :=
  gs_packed 368
    504854703718784791109138411997545570783430303924720168540221239460726465844566287887243293604281979884683711954
    497795288014443276344515207154384870566419794637404863776110702390475442700661991306541079825122919823687606231
    430671970023555479975049061952399968194252078925055785336253916269483305181186034750338954955965233360063991349
    418943062809162802691358072430444092427373961358454750478092000004497909384683713091181908025152411140596204593
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_377 : HexI (4 * 377) :=
  gs_packed 376
    238040910370694439451522760701296053446755136471016724029010762524556335896924359570336440973918225305640916324800
    195559991490124353003931717140611512807758296804577374776129300219152438625570840435219502059382818283275894702373
    157226768394822161290701353938825338031311376337102924983029088285696949481865031813862035128296781660492280862715
    276064019766524431469971568262864088124292044447926343856993889395015340430958434107679604866380265322378277865247
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_391 : HexI (4 * 391) :=
  gs_packed 390
    1618734987419897207511461557683775084367452258180107974631484473521684968459628879156789417735535170816724975490522984
    2665747289827064928485808442347071307104189999091533879073973640522514129004829062023796296578485909237749132376490517
    4578304633776155762787429469652883662469674485871219543868818346306378706504220320129546482553508005445127335189119917
    1202270381283430355857365031740086315744526937093896260584172872866418986133171625646157247816425392891713975111884497
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_401 : HexI (4 * 401) :=
  gs_packed 400
    4094238861104614153276835385393542398010474548037117286922345284428345002756110649975724111507606538491091790446823478020
    1070260895069203026035002958612481350648937037621329738738971821714905982287296197321474253890066602177720770705836207355
    4094238861104614153276835385393542398010474548037117286922344343515292625945536147129174061474540027587393405523335572731
    4094238861104614153276835385393542398010474548037117286922345950453336884935811689091266402637142549790387188316170874107
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_403 : HexI (4 * 403) :=
  gs_packed 402
    2554703748300982099541974867523212313989917086916302454458244717150742872758483255681985196875420187363969627949312080066
    13888649035883749029079714356111148108800477961243385928970555007706955655489559258356438739403542096358697140683944765041
    17374511847771381394706358466386037623959140035202966995915662237503298506585555924139286179636133861910352889868329511195
    8148736563713561285643291527221806830251680727704487400469730579338355553148535561907446930307071451937390913633010595753
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_413 : HexI (4 * 413) :=
  gs_packed 412
    19359625241751827834037556118463154376055782374425355172108174076211040985963729298335495434431428560412846455044481193550048
    16201412597901500615004038238699496723583965129794476171969682672679583822864274133347539514794259291101408052239085406576415
    12125094003106571704257903159861814228766065199693860950993112861376772321193865914502130687620653500904951606087841970635043
    15772632990174523230591843343428646454948468480732269738998653197481250463654238676117684291526609263855639231286992531390045
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_419 : HexI (4 * 419) :=
  spence_packed 417
    402568118043264669021017280003012838234847647672928740060297148000928522309513752651295056326938922946960739006036461710499432
    353074075292913452039327462212815009561214261567106539057030098094357083532292786680603253965648264394704013043396089499121770
    383483368318520249215147917634764965985706000156770103468580577634208757084586761391544362127235331204362691817996031146903017
    385466470379177297300495974238003966560566008486262475848094426046014881786951993067917639152701773235113073626170577387285819
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_423 : HexI (4 * 423) :=
  gs2_packed 2 140
    277452126366590164371917885001943343085634169847631603284835890063840141329431015428310221325964756740614114828662698407238622
    21384029858952275926084442928615898090011537747768196640481703655864456540080524208488497287733019055013911624625660674414601248
    20958404568842979751475191147525011870608555826903666814842736196319076818080700399281696194978113076589074568609535214916614783
    20958404568842979751475191147525011870608571169192666456882466298980164550056293441663644581560017599783230706565863773249354367
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_435 : HexI (4 * 435) :=
  gs_packed 434
    61101342840404259888068735838493161817464025492432220066798848651945795901929796265248614499905610780039314176816822631739464084798
    2275339455456179447103751241388796350157299343159238255363226392377193958068709905271514053836022238403124003549099596668628710994
    76767730000620251074360070868058917851450959088759493067156549503458228038183379562390226810612310246103339175323386768042068522067
    51417631216661679790169193781610490831808004367382837319538196508983454591838086703423503150830138107097297638533760659793237414081
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_443 : HexI (4 * 443) :=
  spence_packed 441
    7038478262405542336443998719675973374354753007390840972846633410468180080828667675715450557772629617016754726527434534134472944364738
    2021337539140926716005118559471254031228320886181108266790156336491325869412180935500129955207749639819213196153065257777230269695492
    1624083129374334805882923862997638871929485138298466452029505125884491649561971382427396510663642539044287155431659805490826495287921
    6965772851354916054409666206031884293984663983278856118099107008852572656737715928834269204219541351807363873447331522202360801368303
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_445 : HexI (4 * 445) :=
  gs_packed 444
    28321916063441130857802755704782051366157245825423755458765354123629591839554954189843192169824574749389945287681582809320502937863564
    58408086686672632205020827023994042480539981065033676208356861353628719206114280183187450511452584881867015818010558358396486739673517
    77868271033999551128361034782971733405012202889804938243785242873428571301567537301654771032831371031094299517666278401317217275998241
    20035947577527549866800026988540581810652376309195982683596350337933598932692335900975580919697155918023852536188851642776097119268897
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_451 : HexI (4 * 451) :=
  gs_packed 450
    3152516533171512382144780377613351193011673425375564299172530391042330595186941844085255583838813697946110135940672686144412133287895094
    3888223816722804007594217210018649344976382473512894598579022012098731371375482878604475430980762611775667282482880079224611801289316665
    4233888205942566657965060169718722110025682367770754471331859518046345879908318603692638325308379274707540277755063653399437936080076209
    3532226876090873326485839434476095529865116893219601253790302885018962529146296390298395237301354624420350387126857725196169110877783231
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_455 : HexI (4 * 455) :=
  gs_packed 454
    75257632093603435991044942095600679690830678654019910616422583139260051869557702970931227133739493630041745516571093914870971352686033774
    14600370000922712731453627245537303985176987727337955279648341739451983534128019204427813432686103706818527132467960168782057754463439091
    15828517879483400258203554147370978356675519193638838491512601641972599730137082129002368480987219226279753713440850367662217540766872319
    74393258478758354411581022221964987461499349424754943404019697749553010827750525006807583724505114671853120245007755273513606741380776291
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_459 : HexI (4 * 459) :=
  gs2_packed 8 50
    647000640443581234221918344062906261452706494602330845268649362658949397636485100623764535274907780000009373555290522876369279152489174158
    841565066913821677623096814491727024903551012085296542187842609733679071056412451509356029940293639785013411874012212936810055850887277424
    1315975863848153877300635647571758718062764999893969338890100994868466775728138973812443854051501795417942578670836154665757614606989048338
    1315975863848154538356604437820064102155226303641893284705592467005847983103356640422385708457371021880529544612376613355767833325891140114
    (by decide) (by unfold gridCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_463 : HexI (4 * 463) :=
  gs_packed 462
    4324769109310362935337024394480033632352880705284950715333242766883008060630760352272529329707972361443253685040338479487681974830866334486
    2656129274088297695527127556081085017045554014868102512408703698611483695872268393825769260165903214640103146674549343294371552823978035922
    2854373831990637150369281088186115965758801349714312565269616925048540010423581951132931728704764812757401150913847712227051668300594087506
    970881952099422192035024444297957736197084813011586618178111812866380575300576516875833789774945847023393566336629970846244587073355615394
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_473 : HexI (4 * 473) :=
  gs_packed 472
    20685959599029195612057978671667264652110939103458048501876412970629327162036184457025271612882997668466942473070923536835934498358455761936182
    19103357376664997143905908394575497000847340222573679681062717368184346054144430603572077233326998948599964571802262649046369099685225859867169
    13681436987933307846418336268446676092236301988982969155627469981834871893431656231493738142072584493323102690303623094027914840683414469775997
    15074619336826401834322734399317528097107044500764600953659549895701463938577910856828439573067343691632733545758963797850076359829993421238123
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_475 : HexI (4 * 475) :=
  gs_packed 474
    6666471135995837240522834140583869869533130716676981661949537910858186216369312640225515768074630307111472193246655572013624653150523702764768
    4733276746470575543492774006681514261993785285008010210593443166423668110331937354714001390141560531430199918585418257090435315120031477935107
    30143323421058168913965465650617353035530732670148017329643663335710218319567573671138291936632638272546192077007773902029190189464098637207531
    31266366651460366551402342391176297668655997118730607440829698085695834239248952309367212452236806635104725407271125159602624606941504988126985
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_485 : HexI (4 * 485) :=
  gs_packed 484
    96398954994409081754939884037139590034097792265775945015416429764791123052654312167461612405173943447489069812414178342026165582886427280236902864
    16386774520165923012952056353756030685420131370504892587106700365717391943019310199574712144809288973070437942608140967573969821039084497827108522
    60531609835357113218295955013914985464257430588244404160445373869643472515229790066178479591477884612771758772042820734410609001997230738646229999
    72615822334125922741490093294577241007894197164051711558642014252085258386094168345413811154178601516328605577275529549892826136204500306593969003
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_487 : HexI (4 * 487) :=
  gs_packed 486
    306183882198286835027708333084164467116752699874502611332899675046950322025677711132556092945110495707461281317566629889587667822669885915757003927
    29526709779813993281935813801201970918035239718733477054815320806809012246251238838290813084079929683222805600860170007262038461384513995392396760
    301145444584826181047109026090479023354273245152059697316242681025436463091333854051779271371404626579500646579881726913020362191164915524315945535
    101085262845573447494928163192024356458684345330287996470778575259088694332044757938546497195337710491904680187427916259080885520625374610937567844
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_491 : HexI (4 * 491) :=
  gs_packed 490
    320150509594987564410901061597322716525459137020285923212596112996997366428571754144514779450422670382730271487430453318370140667167979819279635176
    824847082829998777114835034886571334931074745096285636700252331524862313370511036073256984542707044730486036500687929991478433509217642861058250123
    2485387060698200504042080773838522351159053076287448911548739019610730630624016314036693301336471619854861442187183021624185096076493272475076774456
    3268737209143136388196228742359175855875487666219678939430369172237820411731595955989502987810337534958349146969285982271503393847132471406411596141
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hex4_493 : HexI (4 * 493) :=
  gs_packed 492
    18256849426786600669965392290325129312500330569406319053318087966289917644615027195968405536971250797718691702414804780967470245266424744572143028552
    24887508196398459693643406528840940978218029153772638653092956063800374411204158840511582545053243185558465623787226378851504112858724274617220142727
    24169560634633920519593076625961788020667711207518340865422561594892975201789325539149240610770210346272621489352298126123778183899972145516483160307
    18987576131449485074969147332617039201355878825989506355183850264089169512602791976450085043259703973620389295009189083147801651918126372483603035965
    (by decide) (by unfold cyclicCheck packedValid; decide +kernel)

end LTSHad

namespace LTSHad

lemma hex_miyamoto (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1)
    (hK : HexI (p - 1)) : HexI (4 * p) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h
    rw [h] at hodd
    norm_num at hodd
  have base : ∃ K : Matrix (Fin (Fintype.card (ZMod p) - 1))
      (Fin (Fintype.card (ZMod p) - 1)) ℤ,
      OMA.S_oeis_a007299.IsHadamardMatrix K := by
    rw [ZMod.card]
    simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix,
      Fintype.card_fin] using hK
  have result := OMAHadMiyamoto.integer_miyamoto (ZMod p) hchar base
  rw [ZMod.card] at result
  simpa only [HexI, IsHad, OMA.S_oeis_a007299.IsHadamardMatrix,
    Fintype.card_fin] using result

set_option maxRecDepth 10000 in
theorem hex4_193 : HexI (4 * 193) := by
  letI : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact hex_miyamoto 193 (by decide) (hex_all 48 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_233 : HexI (4 * 233) := by
  letI : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩
  exact hex_miyamoto 233 (by decide) (hex_all 58 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_241 : HexI (4 * 241) := by
  letI : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact hex_miyamoto 241 (by decide) (hex_all 60 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_269 : HexI (4 * 269) := by
  letI : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact hex_miyamoto 269 (by decide) (hex_all 67 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_277 : HexI (4 * 277) := by
  letI : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact hex_miyamoto 277 (by decide) (hex_all 69 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_317 : HexI (4 * 317) := by
  letI : Fact (Nat.Prime 317) := ⟨by decide +kernel⟩
  exact hex_miyamoto 317 (by decide) (hex_all 79 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_349 : HexI (4 * 349) := by
  letI : Fact (Nat.Prime 349) := ⟨by decide +kernel⟩
  exact hex_miyamoto 349 (by decide) (hex_all 87 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_353 : HexI (4 * 353) := by
  letI : Fact (Nat.Prime 353) := ⟨by decide +kernel⟩
  exact hex_miyamoto 353 (by decide) (hex_all 88 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_373 : HexI (4 * 373) := by
  letI : Fact (Nat.Prime 373) := ⟨by decide +kernel⟩
  exact hex_miyamoto 373 (by decide) (hex_all 93 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_389 : HexI (4 * 389) := by
  letI : Fact (Nat.Prime 389) := ⟨by decide +kernel⟩
  exact hex_miyamoto 389 (by decide) (hex_all 97 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_397 : HexI (4 * 397) := by
  letI : Fact (Nat.Prime 397) := ⟨by decide +kernel⟩
  exact hex_miyamoto 397 (by decide) (hex_all 99 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_409 : HexI (4 * 409) := by
  letI : Fact (Nat.Prime 409) := ⟨by decide +kernel⟩
  exact hex_miyamoto 409 (by decide) (hex_all 102 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_433 : HexI (4 * 433) := by
  letI : Fact (Nat.Prime 433) := ⟨by decide +kernel⟩
  exact hex_miyamoto 433 (by decide) (hex_all 108 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_449 : HexI (4 * 449) := by
  letI : Fact (Nat.Prime 449) := ⟨by decide +kernel⟩
  exact hex_miyamoto 449 (by decide) (hex_all 112 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_457 : HexI (4 * 457) := by
  letI : Fact (Nat.Prime 457) := ⟨by decide +kernel⟩
  exact hex_miyamoto 457 (by decide) (hex_all 114 (by decide))

set_option maxRecDepth 10000 in
theorem hex4_461 : HexI (4 * 461) := by
  letI : Fact (Nat.Prime 461) := ⟨by decide +kernel⟩
  exact hex_miyamoto 461 (by decide) (hex_all 115 (by decide))

end LTSHad

namespace LTSHad
open Finset

namespace Wide1388

abbrev G := ZMod 6 × ZMod 57
abbrev Q := ZMod 6
def project : G →+ Q := { toFun := fun x => x.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
def index (x : G) : ℕ := 57 * x.1.val + x.2.val
def qindex (x : Q) : ℕ := x.val

def seedBits : Fin 4 → ℕ := ![1719605118924591938688393105464234716520753690828282645800804813391663470038597577699807539502907436755, 2402569062824261904402535522956681693316232485145193602502149165681743787789993563070258498557700240988, 5561179938780076704019704299034279258914475101515295160334588638348332994739120873664549419991597548152, 5022423236401064596935513038563676989783962447710966146727681904766023716845324911050744616064533715087]
def seed (i : Fin 4) (x : G) : ℤ := sg (seedBits i) (index x)
def betaRows : Fin 4 → List ℤ := ![[1, 1, 1, 1, 1, 1], [3, 1, 1, 3, 1, 1], [5, 5, 3, 5, 3, 5], [3, 3, 5, 5, 5, 3]]
def beta (i : Fin 4) (x : Q) : ℤ := (betaRows i).getD (qindex x) 0
def dwords : Fin 20 → ℕ := ![2929110, 6659634, 13313814, 5859570, 11764954, 7047532, 3824410, 3749548, 14832358, 2016884, 11595046, 9902516, 13679196, 6712476, 10838904, 13161912, 5620622, 9264206, 5649770, 9349802]
def ewords : Fin 20 → ℕ := ![7496534, 9390706, 13835414, 10020274, 5059482, 9851820, 3464730, 5860908, 3773158, 12891764, 3030310, 6670772, 10839246, 13162830, 6968568, 11614584, 2065756, 11184796, 14911274, 5679338]
def cwords : Fin 20 → ℕ := ![16659, 1012435, 415630, 613309, 369590, 351350, 365721, 354153, 987424, 53984, 628551, 433019, 851363, 848220, 790480, 786671, 144885, 80330, 538170, 276997]
def C (r s : Fin 20) : ℤ := sg (cwords r) s.val
def D (r : Fin 4 × Q) (s : Fin 20) : ℤ := sg (dwords s) (6 * r.1.val + qindex r.2)
def E (r : Fin 20) (s : Fin 4 × Q) : ℤ := sg (ewords r) (6 * s.1.val + qindex s.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem count_check : ∀ x : Q, compression project (fun _ => 1) x = 57 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem beta_check : ∀ (i : Fin 4) (x : Q), compression project (seed i) x = beta i x := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem top_check : ∀ r s : Fin 20, (∑ j, C r j * C s j) + 57 * (∑ z, E r z * E s z) = if r = s then (1388 : ℤ) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem left_check : ∀ (i j : Fin 4) (x y : Q), (∑ r, D (i, x) r * D (j, y) r) = if i = j then (if x = y then (20 : ℤ) else -4) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem cross_check : ∀ (r : Fin 20) (j : Fin 4) (y : Q), (∑ s, C r s * D (j, y) s) + (∑ k, ∑ z, E r (k, z) * gsE (beta 0) (beta 1) (beta 2) (beta 3) j k y z) = 0 := by
  decide +kernel

abbrev RowGroup := ZMod 6

def rowIndex (x : RowGroup) : ℕ := x.val

def splitRows : G ≃+ RowGroup × ZMod 57 where
  toFun x := (x.1, x.2)
  invFun x := (x.1, x.2)
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by rfl

def rowTarget (x : RowGroup × ZMod 57) : ℤ :=
  if project (splitRows.symm x) = 0 then (-20 : ℤ) else 4

def rowSeed (i : Fin 4) (x : RowGroup × ZMod 57) : ℤ :=
  wideSign (fastPack (seedBits i)) (rowIndex x.1 * 57 + x.2.val)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem seedPacked : ∀ (i : Fin 4) (x : G),
    seed i x = wideSign (fastPack (seedBits i)) (index x) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem packed_check : groupCheck 56 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget := by
  unfold groupCheck packedValid
  decide +kernel

theorem corr_check : ∀ x : G, x ≠ 0 → corr (seed 0) (seed 0) x + corr (seed 1) (seed 1) x + corr (seed 2) (seed 2) x + corr (seed 3) (seed 3) x = if project x = 0 then (-20 : ℤ) else 4 := by
  intro x hx
  have hseed (i : Fin 4) : seed i = fun z : G => rowSeed i (splitRows z) := by
    funext z
    rw [seedPacked i z]
    dsimp only [rowSeed]
    congr 1
    dsimp [index, rowIndex, splitRows]
    omega
  simp only [hseed 0, hseed 1, hseed 2, hseed 3, corr_addEquiv]
  have hn : splitRows x ≠ 0 := by
    intro he
    apply hx
    exact splitRows.injective (by simpa using he)
  have hh := groupCheck_spec 56 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget
    (by decide) packed_check (splitRows x) hn
  change corr (rowSeed 0) (rowSeed 0) (splitRows x) +
      corr (rowSeed 1) (rowSeed 1) (splitRows x) +
      corr (rowSeed 2) (rowSeed 2) (splitRows x) +
      corr (rowSeed 3) (rowSeed 3) (splitRows x) = rowTarget (splitRows x) at hh
  simpa only [rowTarget, AddEquiv.symm_apply_apply] using hh

theorem valid : IsHad (wideMatrix project (seed 0) (seed 1) (seed 2) (seed 3) C D E) := by
  apply wide_isHad project (seed 0) (seed 1) (seed 2) (seed 3) C D E 57
  · intro x; exact ⟨sg_pm _ _, sg_pm _ _, sg_pm _ _, sg_pm _ _⟩
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · exact count_check
  · simpa using top_check
  · exact left_check
  · have hb (i : Fin 4) : compression project (seed i) = beta i := funext (beta_check i)
    rw [hb 0, hb 1, hb 2, hb 3]
    exact cross_check
  · exact corr_check

end Wide1388

theorem hex4_347 : HexI (4 * 347) := by
  have h := hexI_of_isHad Wide1388.valid
  simpa [Wide1388.G, Fintype.card_sum, Fintype.card_prod, ZMod.card] using h

namespace Wide1436

abbrev G := ZMod 2 × ZMod 2 × ZMod 8 × ZMod 11
abbrev Q := ZMod 2 × ZMod 2 × ZMod 2
def project : G →+ Q where
  toFun x := (x.1, x.2.1, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) x.2.2.1)
  map_zero' := by simp
  map_add' x y := by simp
def index (x : G) : ℕ := 176 * x.1.val + 88 * x.2.1.val + 11 * x.2.2.1.val + x.2.2.2.val
def qindex (x : Q) : ℕ := 4 * x.1.val + 2 * x.2.1.val + x.2.2.val

def seedBits : Fin 4 → ℕ := ![6616203171616351887240504744742277778705629317568407513436259535619265676992459862395211472081415753031678, 2554557315651875932939631872351130323221493298702771752207058271437666544445877381098430090869213746027067, 2554559504443347138990566254181015839425688529514489869634276354930341295181313139875886910116913906330171, 2554558535772935419986377420223561075501539206124908691132137511782279478130846040412157950672320427077631]
def seed (i : Fin 4) (x : G) : ℤ := sg (seedBits i) (index x)
def betaRows : Fin 4 → List ℤ := ![[-2, -2, -2, -2, -2, -2, -2, 0], [2, 2, 2, 2, 2, 2, 2, 4], [-4, -4, -4, -4, -4, -4, -4, -2], [0, 0, 0, 0, 0, 0, 0, 4]]
def beta (i : Fin 4) (x : Q) : ℤ := (betaRows i).getD (qindex x) 0
def dwords : Fin 28 → ℕ := ![498357620, 661271410, 3377359212, 3788817362, 1497012634, 398856078, 2746787244, 3526280758, 1922841180, 2891363358, 1823632038, 2598680802, 2390249176, 1959449832, 1450303822, 781044026, 3398637418, 2626397140, 3828161990, 2991806900, 2019895224, 962170470, 2980277338, 3319896636, 1271493782, 1192733936, 724030156, 2501735082]
def ewords : Fin 28 → ℕ := ![2510927925, 3788673905, 2346903627, 3633169753, 3000296502, 3332151886, 2896398126, 3515314858, 2979671500, 3387170198, 3035125443, 2797939609, 2392022256, 3401081765, 2469728099, 3312543324, 2270057773, 2588619606, 3090569757, 3828246898, 3898162219, 2367596179, 2738475418, 2840447716, 3562260871, 2624893416, 3530198712, 3794252997]
def cwords : Fin 28 → ℕ := ![93921393, 206324796, 24514603, 185647706, 144916838, 46499863, 103448781, 88333376, 160346628, 173738656, 204834561, 110519426, 16312584, 53301648, 259402068, 199599336, 263789582, 249786905, 265343397, 233589443, 132810546, 172504387, 109321064, 159518105, 203471026, 15734484, 88155022, 52456997]
def C (r s : Fin 28) : ℤ := sg (cwords r) s.val
def D (r : Fin 4 × Q) (s : Fin 28) : ℤ := sg (dwords s) (8 * r.1.val + qindex r.2)
def E (r : Fin 28) (s : Fin 4 × Q) : ℤ := sg (ewords r) (8 * s.1.val + qindex s.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem count_check : ∀ x : Q, compression project (fun _ => 1) x = 44 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem beta_check : ∀ (i : Fin 4) (x : Q), compression project (seed i) x = beta i x := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem top_check : ∀ r s : Fin 28, (∑ j, C r j * C s j) + 44 * (∑ z, E r z * E s z) = if r = s then (1436 : ℤ) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem left_check : ∀ (i j : Fin 4) (x y : Q), (∑ r, D (i, x) r * D (j, y) r) = if i = j then (if x = y then (28 : ℤ) else -4) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem cross_check : ∀ (r : Fin 28) (j : Fin 4) (y : Q), (∑ s, C r s * D (j, y) s) + (∑ k, ∑ z, E r (k, z) * gsE (beta 0) (beta 1) (beta 2) (beta 3) j k y z) = 0 := by
  decide +kernel

abbrev RowGroup := ZMod 2 × ZMod 2 × ZMod 8

def rowIndex (x : RowGroup) : ℕ := 16 * x.1.val + 8 * x.2.1.val + x.2.2.val

def splitRows : G ≃+ RowGroup × ZMod 11 where
  toFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  invFun x := (x.1.1, x.1.2.1, x.1.2.2, x.2)
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by rfl

def rowTarget (x : RowGroup × ZMod 11) : ℤ :=
  if project (splitRows.symm x) = 0 then (-28 : ℤ) else 4

def rowSeed (i : Fin 4) (x : RowGroup × ZMod 11) : ℤ :=
  wideSign (fastPack (seedBits i)) (rowIndex x.1 * 11 + x.2.val)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem seedPacked : ∀ (i : Fin 4) (x : G),
    seed i x = wideSign (fastPack (seedBits i)) (index x) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem packed_check : groupCheck 10 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget := by
  unfold groupCheck packedValid
  decide +kernel

theorem corr_check : ∀ x : G, x ≠ 0 → corr (seed 0) (seed 0) x + corr (seed 1) (seed 1) x + corr (seed 2) (seed 2) x + corr (seed 3) (seed 3) x = if project x = 0 then (-28 : ℤ) else 4 := by
  intro x hx
  have hseed (i : Fin 4) : seed i = fun z : G => rowSeed i (splitRows z) := by
    funext z
    rw [seedPacked i z]
    dsimp only [rowSeed]
    congr 1
    dsimp [index, rowIndex, splitRows]
    omega
  simp only [hseed 0, hseed 1, hseed 2, hseed 3, corr_addEquiv]
  have hn : splitRows x ≠ 0 := by
    intro he
    apply hx
    exact splitRows.injective (by simpa using he)
  have hh := groupCheck_spec 10 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget
    (by decide) packed_check (splitRows x) hn
  change corr (rowSeed 0) (rowSeed 0) (splitRows x) +
      corr (rowSeed 1) (rowSeed 1) (splitRows x) +
      corr (rowSeed 2) (rowSeed 2) (splitRows x) +
      corr (rowSeed 3) (rowSeed 3) (splitRows x) = rowTarget (splitRows x) at hh
  simpa only [rowTarget, AddEquiv.symm_apply_apply] using hh

theorem valid : IsHad (wideMatrix project (seed 0) (seed 1) (seed 2) (seed 3) C D E) := by
  apply wide_isHad project (seed 0) (seed 1) (seed 2) (seed 3) C D E 44
  · intro x; exact ⟨sg_pm _ _, sg_pm _ _, sg_pm _ _, sg_pm _ _⟩
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · exact count_check
  · simpa using top_check
  · exact left_check
  · have hb (i : Fin 4) : compression project (seed i) = beta i := funext (beta_check i)
    rw [hb 0, hb 1, hb 2, hb 3]
    exact cross_check
  · exact corr_check

end Wide1436

theorem hex4_359 : HexI (4 * 359) := by
  have h := hexI_of_isHad Wide1436.valid
  simpa [Wide1436.G, Fintype.card_sum, Fintype.card_prod, ZMod.card] using h

namespace Wide1916

abbrev G := ZMod 2 × ZMod 2 × ZMod 119
abbrev Q := ZMod 2 × ZMod 2
def project : G →+ Q := { toFun := fun x => (x.1, x.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
def index (x : G) : ℕ := 238 * x.1.val + 119 * x.2.1.val + x.2.2.val
def qindex (x : Q) : ℕ := 2 * x.1.val + x.2.val

def seedBits : Fin 4 → ℕ := ![157093560030662417818748470780351525157542080300431539798718573541858857432117515515979404721915775476576474625376010759174194464550958551491410, 45397400320500594955362219999881498979415334883793432283428997383074161379805315577673394655136267993086355222462081783920647459732902472621873, 10245095889670680045849724802859606735750589274062342240383316638547830920204184975236967984814817492061310813602624704802057914615239605235271, 48063073914560257410779981482115159389293136082764019022826450494026922430735498429866840485836995372139051899595569474703832832554563239011215]
def seed (i : Fin 4) (x : G) : ℤ := sg (seedBits i) (index x)
def betaRows : Fin 4 → List ℤ := ![[3, 1, 1, 1], [1, 1, 1, 3], [9, 11, 9, 9], [5, 5, 5, 5]]
def beta (i : Fin 4) (x : Q) : ℤ := (betaRows i).getD (qindex x) 0
def dwords : Fin 12 → ℕ := ![51802, 13658, 38570, 27050, 23660, 41836, 44188, 21404, 14902, 50486, 26310, 39366]
def ewords : Fin 12 → ℕ := ![37802, 25434, 15562, 52282, 26284, 38492, 51660, 14652, 43622, 21862, 23190, 42390]
def cwords : Fin 12 → ℕ := ![2444, 1327, 3165, 1021, 1204, 2279, 3753, 3578, 3940, 3991, 1473, 1742]
def C (r s : Fin 12) : ℤ := sg (cwords r) s.val
def D (r : Fin 4 × Q) (s : Fin 12) : ℤ := sg (dwords s) (4 * r.1.val + qindex r.2)
def E (r : Fin 12) (s : Fin 4 × Q) : ℤ := sg (ewords r) (4 * s.1.val + qindex s.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem count_check : ∀ x : Q, compression project (fun _ => 1) x = 119 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem beta_check : ∀ (i : Fin 4) (x : Q), compression project (seed i) x = beta i x := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem top_check : ∀ r s : Fin 12, (∑ j, C r j * C s j) + 119 * (∑ z, E r z * E s z) = if r = s then (1916 : ℤ) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem left_check : ∀ (i j : Fin 4) (x y : Q), (∑ r, D (i, x) r * D (j, y) r) = if i = j then (if x = y then (12 : ℤ) else -4) else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem cross_check : ∀ (r : Fin 12) (j : Fin 4) (y : Q), (∑ s, C r s * D (j, y) s) + (∑ k, ∑ z, E r (k, z) * gsE (beta 0) (beta 1) (beta 2) (beta 3) j k y z) = 0 := by
  decide +kernel

abbrev RowGroup := ZMod 2 × ZMod 2

def rowIndex (x : RowGroup) : ℕ := 2 * x.1.val + x.2.val

def splitRows : G ≃+ RowGroup × ZMod 119 where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, x.1.2, x.2)
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by rfl

def rowTarget (x : RowGroup × ZMod 119) : ℤ :=
  if project (splitRows.symm x) = 0 then (-12 : ℤ) else 4

def rowSeed (i : Fin 4) (x : RowGroup × ZMod 119) : ℤ :=
  wideSign (fastPack (seedBits i)) (rowIndex x.1 * 119 + x.2.val)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem seedPacked : ∀ (i : Fin 4) (x : G),
    seed i x = wideSign (fastPack (seedBits i)) (index x) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem packed_check : groupCheck 118 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget := by
  unfold groupCheck packedValid
  decide +kernel

theorem corr_check : ∀ x : G, x ≠ 0 → corr (seed 0) (seed 0) x + corr (seed 1) (seed 1) x + corr (seed 2) (seed 2) x + corr (seed 3) (seed 3) x = if project x = 0 then (-12 : ℤ) else 4 := by
  intro x hx
  have hseed (i : Fin 4) : seed i = fun z : G => rowSeed i (splitRows z) := by
    funext z
    rw [seedPacked i z]
    dsimp only [rowSeed]
    congr 1
    dsimp [index, rowIndex, splitRows]
    omega
  simp only [hseed 0, hseed 1, hseed 2, hseed 3, corr_addEquiv]
  have hn : splitRows x ≠ 0 := by
    intro he
    apply hx
    exact splitRows.injective (by simpa using he)
  have hh := groupCheck_spec 118 (fastPack (seedBits 0)) (fastPack (seedBits 1))
    (fastPack (seedBits 2)) (fastPack (seedBits 3)) rowIndex rowTarget
    (by decide) packed_check (splitRows x) hn
  change corr (rowSeed 0) (rowSeed 0) (splitRows x) +
      corr (rowSeed 1) (rowSeed 1) (splitRows x) +
      corr (rowSeed 2) (rowSeed 2) (splitRows x) +
      corr (rowSeed 3) (rowSeed 3) (splitRows x) = rowTarget (splitRows x) at hh
  simpa only [rowTarget, AddEquiv.symm_apply_apply] using hh

theorem valid : IsHad (wideMatrix project (seed 0) (seed 1) (seed 2) (seed 3) C D E) := by
  apply wide_isHad project (seed 0) (seed 1) (seed 2) (seed 3) C D E 119
  · intro x; exact ⟨sg_pm _ _, sg_pm _ _, sg_pm _ _, sg_pm _ _⟩
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · intro r s; exact sg_pm _ _
  · exact count_check
  · simpa using top_check
  · exact left_check
  · have hb (i : Fin 4) : compression project (seed i) = beta i := funext (beta_check i)
    rw [hb 0, hb 1, hb 2, hb 3]
    exact cross_check
  · exact corr_check

end Wide1916

theorem hex4_479 : HexI (4 * 479) := by
  have h := hexI_of_isHad Wide1916.valid
  simpa [Wide1916.G, Fintype.card_sum, Fintype.card_prod, ZMod.card] using h

end LTSHad

namespace LTSHad

lemma allResidual (k : ℕ) (hk : k ∈ candidates) : HexI (4 * k) := by
  simp only [candidates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex4_23
  · exact hex4_29
  · exact hex4_39
  · exact hex4_43
  · exact hex4_47
  · exact hex4_59
  · exact hex4_65
  · exact hex4_67
  · exact hex4_73
  · exact hex4_81
  · exact hex4_89
  · exact hex4_93
  · exact hex4_101
  · exact hex4_103
  · exact hex4_107
  · exact hex4_109
  · exact hex4_113
  · exact hex4_119
  · exact hex4_127
  · exact hex4_133
  · exact hex4_149
  · exact hex4_151
  · exact hex4_153
  · exact hex4_163
  · exact hex4_167
  · exact hex4_179
  · exact hex4_183
  · exact hex4_189
  · exact hex4_191
  · exact hex4_193
  · exact hex4_209
  · exact hex4_213
  · exact hex4_219
  · exact hex4_223
  · exact hex4_233
  · exact hex4_235
  · exact hex4_239
  · exact hex4_241
  · exact hex4_245
  · exact hex4_247
  · exact hex4_249
  · exact hex4_251
  · exact hex4_253
  · exact hex4_257
  · exact hex4_259
  · exact hex4_267
  · exact hex4_269
  · exact hex4_275
  · exact hex4_277
  · exact hex4_283
  · exact hex4_287
  · exact hex4_295
  · exact hex4_299
  · exact hex4_303
  · exact hex4_305
  · exact hex4_311
  · exact hex4_317
  · exact hex4_319
  · exact hex4_325
  · exact hex4_329
  · exact hex4_335
  · exact hex4_341
  · exact hex4_343
  · exact hex4_345
  · exact hex4_347
  · exact hex4_349
  · exact hex4_353
  · exact hex4_359
  · exact hex4_361
  · exact hex4_369
  · exact hex4_373
  · exact hex4_377
  · exact hex4_389
  · exact hex4_391
  · exact hex4_397
  · exact hex4_401
  · exact hex4_403
  · exact hex4_409
  · exact hex4_413
  · exact hex4_419
  · exact hex4_423
  · exact hex4_433
  · exact hex4_435
  · exact hex4_443
  · exact hex4_445
  · exact hex4_449
  · exact hex4_451
  · exact hex4_455
  · exact hex4_457
  · exact hex4_459
  · exact hex4_461
  · exact hex4_463
  · exact hex4_473
  · exact hex4_475
  · exact hex4_479
  · exact hex4_485
  · exact hex4_487
  · exact hex4_491
  · exact hex4_493

end LTSHad

theorem OMA.solution : OMA.R_oeis_a007299_R2.H1 := by
  intro index odd largeField smallField
  exact LTSHad.witness_of_hexI (LTSHad.allResidual index.val
    (LTSHad.candidates_complete index odd largeField smallField))
