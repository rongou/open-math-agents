import OMAStatements.S_mo_455918
import Mathlib
-- Credit: @pankajarm
open Finset

namespace OMA.P455918

open OMA.S_mo_455918

lemma sumFin_eq {R : Type} [AddCommMonoid R] : ∀ {m : ℕ} (f : Fin m → R), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | m + 1, f => by rw [sumFin, sumFin_eq, Fin.sum_univ_succ]; rfl

def mkP {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (p d : Fin 3 → R) (x : Fin n → R) : Prop :=
  ∃ t : R, ∀ i : Fin 3, x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = p i + t * d i

def mkA {R : Type} [CommRing R] (n : ℕ) (d : Fin 3 → R) (i : Fin n) (j : Fin (n - 2)) : R :=
  if h : i.val < 3 then (if j.val = 0 then d ⟨i.val, h⟩ else 0)
  else (if j.val + 2 = i.val then 1 else 0)

def mkp {R : Type} [CommRing R] (n : ℕ) (p : Fin 3 → R) (i : Fin n) : R :=
  if h : i.val < 3 then p ⟨i.val, h⟩ else 0

lemma rowsum {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (d : Fin 3 → R) (i : Fin n)
    (u : Fin (n - 2) → R) :
    sumFin (fun j => mkA n d i j * u j) =
      if h : i.val < 3 then d ⟨i.val, h⟩ * u ⟨0, by omega⟩ else u ⟨i.val - 2, by omega⟩ := by
  rw [sumFin_eq]
  unfold mkA
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      rw [if_neg (fun h' => hj (Fin.ext h')), zero_mul]
    · simp
  · rw [Finset.sum_eq_single ⟨i.val - 2, by omega⟩]
    · rw [if_pos (by simp; omega), one_mul]
    · intro j _ hj
      rw [if_neg (fun h' => hj (Fin.ext (by simp; omega))), zero_mul]
    · simp

lemma mkP_plane {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (p d : Fin 3 → R)
    (hd : ∀ s t : R, (∀ i, d i * s = d i * t) → s = t) :
    IsAffineCodim2Plane R n (mkP n hn p d) := by
  refine ⟨mkp n p, mkA n d, ?_, ?_⟩
  · intro u v huv
    funext j
    by_cases hj : j.val = 0
    · have : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
        apply hd
        intro i
        have := huv ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
        rw [rowsum n hn, rowsum n hn] at this
        simpa [dif_pos i.isLt] using this
      have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj']; exact this
    · have := huv ⟨j.val + 2, by omega⟩
      rw [rowsum n hn, rowsum n hn] at this
      simp only [dif_neg (show ¬ (j.val + 2 < 3) by omega)] at this
      have hj' : (⟨j.val + 2 - 2, by omega⟩ : Fin (n - 2)) = j := Fin.ext (by simp)
      rwa [hj'] at this
  · intro x
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun j => if j.val = 0 then t else x ⟨j.val + 2, by omega⟩, ?_⟩
      funext i
      unfold affineEval
      rw [rowsum n hn]
      unfold mkp
      by_cases h : i.val < 3
      · simp only [dif_pos h, Fin.val_mk, if_pos]
        have := ht ⟨i.val, h⟩
        simp only [Fin.eta] at this
        rw [this]; ring
      · simp only [dif_neg h, Fin.val_mk]
        rw [if_neg (by omega), zero_add]
        congr 1; ext; simp; omega
    · rintro ⟨u, rfl⟩
      refine ⟨u ⟨0, by omega⟩, fun i => ?_⟩
      unfold affineEval
      rw [rowsum n hn]
      unfold mkp
      simp [dif_pos i.isLt]
      ring

def ptOf {R : Type} [CommRing R] (n : ℕ) (p d : Fin 3 → R) (t : R) (i : Fin n) : R :=
  if h : i.val < 3 then p ⟨i.val, h⟩ + t * d ⟨i.val, h⟩ else 0

lemma ptOf_mem {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (p d : Fin 3 → R) (t : R) :
    mkP n hn p d (ptOf n p d t) := ⟨t, fun i => by simp [ptOf]⟩

lemma mkP_eq {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (p d p' d' : Fin 3 → R)
    (h : mkP n hn p d = mkP n hn p' d') :
    ∀ t, ∃ s, ∀ i, p i + t * d i = p' i + s * d' i := by
  intro t
  have hm := ptOf_mem n hn p d t
  rw [h] at hm
  obtain ⟨s, hs⟩ := hm
  exact ⟨s, fun i => by simpa [ptOf] using hs i⟩

lemma on_line {R : Type} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (p d : Fin 3 → R) (x : Fin n → R)
    (t : R) (ht : ∀ i : Fin 3, x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = p i + t * d i) :
    x ⟨0, by omega⟩ = p 0 + t * d 0 ∧ x ⟨1, by omega⟩ = p 1 + t * d 1 ∧
      x ⟨2, by omega⟩ = p 2 + t * d 2 :=
  ⟨ht 0, ht 1, ht 2⟩

lemma fermat_on {R : Type} [CommRing R] (n e : ℕ) (hn : 3 ≤ n) (p d : Fin 3 → R) (x : Fin n → R)
    (t : R) (ht : ∀ i : Fin 3, x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = p i + t * d i) :
    fermatPoly n e hn x = (p 0 + t * d 0) ^ e + (p 1 + t * d 1) ^ e + (p 2 + t * d 2) ^ e - 1 := by
  obtain ⟨h0, h1, h2⟩ := on_line n hn p d x t ht
  unfold fermatPoly
  rw [h0, h1, h2]

-- Part 1
theorem part1 (R : Type) [CommRing R] (n : Nat) (hn : 3 ≤ n) (c0 : R)
    (f g : (Fin n → R) → R)
    (hf : ∀ x, f x = (x ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ - c0) * g x) :
    ∃ P : R → (Fin n → R) → Prop,
      (∀ t, IsAffineCodim2Plane R n (P t)) ∧
      (∀ t, LiesOnHypersurface f (P t)) ∧
      (∀ t1 t2, P t1 = P t2 → t1 = t2) := by
  refine ⟨fun t => mkP n hn ![c0, t, 0] ![0, 0, 1], fun t => ?_, fun t => ?_, fun t1 t2 h => ?_⟩
  · apply mkP_plane
    intro s t h
    simpa using h 2
  · rintro x ⟨s, hs⟩
    obtain ⟨h0, -, -⟩ := on_line n hn _ _ x s hs
    rw [hf, h0]; simp
  · obtain ⟨s, hs⟩ := mkP_eq n hn _ _ _ _ h 0
    simpa using hs 1

-- Part 2
def pv {R : Type} [CommRing R] (τ : Fin 3) (a : R) (c : Fin 3) : R := if c = τ + 2 then a else 0

def dv {R : Type} [CommRing R] (τ : Fin 3) (b : R) (c : Fin 3) : R :=
  if c = τ then b else if c = τ + 1 then 1 else 0

theorem part2 (R : Type) [CommRing R] (h01 : (1 : R) ≠ 0) (n d : Nat) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (α β : Fin d → R)
    (hα : ∀ i j, α i = α j → i = j)
    (hβ : ∀ i j, β i = β j → i = j)
    (hα1 : ∀ i, (α i) ^ d = 1)
    (hβ1 : ∀ j, (β j) ^ d = -1) :
    ∃ P : Fin 3 × Fin d × Fin d → (Fin n → R) → Prop,
      (∀ idx, IsAffineCodim2Plane R n (P idx)) ∧
      (∀ idx, LiesOnHypersurface (fermatPoly n d hn) (P idx)) ∧
      (∀ idx1 idx2, P idx1 = P idx2 → idx1 = idx2) := by
  have hαne : ∀ i, α i ≠ 0 := by
    intro i h
    have := hα1 i
    rw [h, zero_pow (by omega)] at this
    exact h01 this.symm
  refine ⟨fun idx => mkP n hn (pv idx.1 (α idx.2.1)) (dv idx.1 (β idx.2.2)), fun idx => ?_,
    fun idx => ?_, fun idx1 idx2 h => ?_⟩
  · apply mkP_plane
    intro s t h
    have := h (idx.1 + 1)
    obtain ⟨τ, i, j⟩ := idx
    fin_cases τ <;> simpa [dv] using this
  · rintro x ⟨s, hs⟩
    rw [fermat_on n d hn _ _ x s hs]
    obtain ⟨τ, i, j⟩ := idx
    fin_cases τ <;> simp [pv, dv, mul_pow, hα1, hβ1] <;> ring
  · obtain ⟨τ1, i1, j1⟩ := idx1
    obtain ⟨τ2, i2, j2⟩ := idx2
    obtain ⟨s, hs⟩ := mkP_eq n hn _ _ _ _ h 0
    obtain ⟨s', hs'⟩ := mkP_eq n hn _ _ _ _ h 1
    fin_cases τ1 <;> fin_cases τ2 <;>
    · have a0 := hs 0
      have a1 := hs 1
      have a2 := hs 2
      have b0 := hs' 0
      have b1 := hs' 1
      have b2 := hs' 2
      simp [pv, dv] at a0 a1 a2 b0 b1 b2 ⊢
      first
        | exact absurd (Eq.symm ‹(0 : R) = α i2›) (hαne i2)
        | (refine ⟨hα _ _ ‹α i1 = α i2›, hβ _ _ ?_⟩
           subst_vars
           simpa using ‹β j1 = 1 * β j2›)

end OMA.P455918

namespace OMA.P455918

open OMA.S_mo_455918

theorem part3a (R : Type) [CommRing R] (n q : Nat) (hn : 3 ≤ n)
    (hfrob : ∀ u v : R, (u + v) ^ q = u ^ q + v ^ q)
    (a b c u v w : R)
    (h1 : a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1)
    (h2 : u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0)
    (h3 : a ^ q * u + b ^ q * v + c ^ q * w = 0)
    (h4 : a * u ^ q + b * v ^ q + c * w ^ q = 0)
    (hna : ∀ t : R, t * u = 0 → t * v = 0 → t * w = 0 → t = 0) :
    ∃ P : (Fin n → R) → Prop,
      IsAffineCodim2Plane R n P ∧
      LiesOnHypersurface (fermatPoly n (q + 1) hn) P ∧
      P (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) := by
  refine ⟨mkP n hn ![a, b, c] ![u, v, w], ?_, ?_, ?_⟩
  · apply mkP_plane
    intro s t h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    simp at e0 e1 e2
    have := hna (s - t) (by linear_combination e0) (by linear_combination e1)
      (by linear_combination e2)
    exact sub_eq_zero.1 this
  · rintro x ⟨t, ht⟩
    rw [fermat_on n (q + 1) hn _ _ x t ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [pow_succ, pow_succ, pow_succ, hfrob, hfrob, hfrob, mul_pow, mul_pow, mul_pow]
    linear_combination h1 + t * h3 + t ^ q * h4 + t ^ q * t * h2
  · refine ⟨0, fun i => ?_⟩
    fin_cases i <;> simp

theorem part3b2 : ∀ q : Nat, 3 ≤ q → 3 * (q + 1) ^ 2 < (q ^ 3 + 1) * (q + 1) := by
  intro q hq
  have h0 : 9 * q ≤ q ^ 3 :=
    calc 9 * q ≤ (q * q) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul hq hq)
      _ = q ^ 3 := by ring
  have h1 : 3 * (q + 1) < q ^ 3 + 1 := by omega
  calc 3 * (q + 1) ^ 2 = (3 * (q + 1)) * (q + 1) := by ring
    _ < (q ^ 3 + 1) * (q + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)

theorem part4a (R : Type) [CommRing R] :
    ∃ P : R → (Fin 3 → R) → Prop,
      (∀ t, IsAffineCodim2Plane R 3 (P t)) ∧
      (∀ t, LiesOnHypersurface (fun x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩ - x ⟨2, by decide⟩) (P t)) ∧
      (∀ t1 t2, P t1 = P t2 → t1 = t2) := by
  refine ⟨fun t => mkP 3 le_rfl ![t, 0, 0] ![0, 1, t], fun t => ?_, fun t => ?_, fun t1 t2 h => ?_⟩
  · apply mkP_plane
    intro s t h
    simpa using h 1
  · rintro x ⟨s, hs⟩
    obtain ⟨h0, h1, h2⟩ := on_line 3 le_rfl _ _ x s hs
    simp only
    rw [h0, h1, h2]; simp; ring
  · obtain ⟨s, hs⟩ := mkP_eq 3 le_rfl _ _ _ _ h 0
    simpa using hs 0

end OMA.P455918

namespace OMA.P455918

open OMA.S_mo_455918

def normd {R : Type} [CommRing R] (p d : Fin 3 → R) : Prop :=
  (d 0 = 1 ∧ p 0 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ p 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1 ∧ p 2 = 0)

lemma norm_inj {R : Type} [CommRing R] (h01 : (1 : R) ≠ 0) (p d p' d' : Fin 3 → R)
    (hN : normd p d) (hN' : normd p' d')
    (h : ∀ t, ∃ s, ∀ i, p i + t * d i = p' i + s * d' i) : p = p' ∧ d = d' := by
  obtain ⟨s, hs⟩ := h 0
  obtain ⟨s', hs'⟩ := h 1
  have hp : ∀ i, p i = p' i + s * d' i := fun i => by simpa using hs i
  have hd : ∀ i, d i = (s' - s) * d' i := fun i => by linear_combination hs' i - hs i
  have fin : s' - s = 1 → s = 0 → p = p' ∧ d = d' := fun hδ hs0 =>
    ⟨funext fun i => by rw [hp i, hs0, zero_mul, add_zero],
      funext fun i => by rw [hd i, hδ, one_mul]⟩
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  clear hd hp hs hs'
  unfold normd at hN hN'
  rcases hN with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ <;>
  rcases hN' with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4⟩ <;>
  simp only [a1, a2, b1, b2, mul_one, mul_zero, zero_add, add_zero] at hd0 hd1 hd2 hp0 hp1 hp2
  · exact fin (by linear_combination -hd0) (by linear_combination -hp0)
  · exact absurd hd0 h01
  · exact absurd hd0 h01
  · exact absurd (by linear_combination hd1 - d' 1 * hd0) h01
  · exact fin (by linear_combination -hd1) (by linear_combination -hp1 + a3 - b3)
  · exact absurd hd1 h01
  · exact absurd (by linear_combination hd2 - a3 - d' 2 * hd0) h01
  · exact absurd (by linear_combination hd2 - a3 - d' 2 * hd1) h01
  · exact fin (by linear_combination -hd2 + a3 - (s' - s) * b3)
      (by linear_combination -hp2 + a4 - b4 - s * b3)

theorem part4b (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (n : Nat) (hn : 5 ≤ n)
    (a : Fin n → k) (ha : ∀ i, a i ≠ 0) (c : k) (P : (Fin n → k) → Prop)
    (hP : IsAffineCodim2Plane k n P) : ¬ LiesOnHypersurface (diagQuadric a c) P := by
  obtain ⟨p, A, hinj, hiff⟩ := hP
  intro hL
  let M : Matrix (Fin n) (Fin (n - 2)) k := A
  have hmv : ∀ u i, sumFin (fun j => A i j * u j) = M.mulVec u i := by
    intro u i
    rw [sumFin_eq]; rfl
  have hev : ∀ u, ∑ i, a i * (p i + M.mulVec u i) ^ 2 - c = 0 := by
    intro u
    have := hL (affineEval p A u) ((hiff _).2 ⟨u, rfl⟩)
    unfold diagQuadric affineEval at this
    rw [sumFin_eq] at this
    simpa only [hmv] using this
  have hQ : ∀ u, ∑ i, a i * (M.mulVec u i) ^ 2 = 0 := by
    intro u
    have e1 := hev u
    have e2 := hev (-u)
    have e0 := hev 0
    simp only [Matrix.mulVec_neg, Matrix.mulVec_zero, Pi.neg_apply, Pi.zero_apply,
      add_zero] at e2 e0
    have key : 2 * ∑ i, a i * (M.mulVec u i) ^ 2 =
        (∑ i, a i * (p i + M.mulVec u i) ^ 2) + (∑ i, a i * (p i + -M.mulVec u i) ^ 2) -
          2 * ∑ i, a i * p i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have : 2 * ∑ i, a i * (M.mulVec u i) ^ 2 = 0 := by
      rw [key]; linear_combination e1 + e2 - 2 * e0
    exact (mul_eq_zero.1 this).resolve_left h2
  have hB : ∀ u v, ∑ i, a i * (M.mulVec u i * M.mulVec v i) = 0 := by
    intro u v
    have e1 := hQ (u + v)
    have e2 := hQ u
    have e3 := hQ v
    simp only [Matrix.mulVec_add, Pi.add_apply] at e1
    have key : 2 * ∑ i, a i * (M.mulVec u i * M.mulVec v i) =
        (∑ i, a i * (M.mulVec u i + M.mulVec v i) ^ 2) - (∑ i, a i * (M.mulVec u i) ^ 2) -
          ∑ i, a i * (M.mulVec v i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have : 2 * ∑ i, a i * (M.mulVec u i * M.mulVec v i) = 0 := by
      rw [key, e1, e2, e3]; ring
    exact (mul_eq_zero.1 this).resolve_left h2
  have hM : (M.transpose * Matrix.diagonal a) * M = 0 := by
    ext j l
    have := hB (Pi.single j 1) (Pi.single l 1)
    simp only [Matrix.mulVec_single_one] at this
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show _ = a i * (M i j * M i l)
    ring
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hM
  have hdet : IsUnit (Matrix.diagonal a).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha i)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet, Matrix.rank_transpose] at hr
  have hinj' : Function.Injective M.mulVecLin := by
    intro u v huv
    apply hinj
    intro i
    rw [hmv, hmv]
    exact congrFun huv i
  have hrank : M.rank = n - 2 := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinj', Module.finrank_fin_fun]
  rw [hrank, Fintype.card_fin] at hr
  omega

end OMA.P455918

namespace OMA.P455918

open OMA.S_mo_455918

def tbl : List (List ℕ) := [
  [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 0, 0],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 2, 0, 1, 0, 1, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 1, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 2],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 2],
  [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 2],
  [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 1],
  [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 2],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 2],
  [0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 2],
  [0, 0, 1, 1, 1, 1, 1, 0, 0, 2, 0, 1],
  [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 2, 0],
  [0, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 0],
  [0, 0, 1, 1, 1, 2, 1, 0, 0, 1, 2, 0],
  [0, 0, 1, 1, 1, 2, 1, 0, 0, 2, 1, 0],
  [0, 0, 1, 1, 1, 2, 1, 0, 1, 0, 0, 1],
  [0, 0, 1, 1, 1, 2, 1, 0, 2, 0, 0, 2],
  [0, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0],
  [0, 0, 1, 1, 2, 1, 1, 0, 0, 2, 2, 0],
  [0, 0, 1, 1, 2, 1, 1, 0, 1, 0, 0, 2],
  [0, 0, 1, 1, 2, 1, 1, 0, 2, 0, 0, 1],
  [0, 0, 1, 1, 2, 2, 1, 0, 0, 1, 0, 1],
  [0, 0, 1, 1, 2, 2, 1, 0, 0, 2, 0, 2],
  [0, 0, 1, 1, 2, 2, 1, 0, 1, 0, 1, 0],
  [0, 0, 1, 1, 2, 2, 1, 0, 2, 0, 2, 0],
  [0, 0, 1, 2, 1, 1, 1, 0, 0, 1, 1, 0],
  [0, 0, 1, 2, 1, 1, 1, 0, 0, 2, 2, 0],
  [0, 0, 1, 2, 1, 1, 1, 0, 1, 0, 0, 2],
  [0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 0, 1],
  [0, 0, 1, 2, 1, 2, 1, 0, 0, 1, 0, 2],
  [0, 0, 1, 2, 1, 2, 1, 0, 0, 2, 0, 1],
  [0, 0, 1, 2, 1, 2, 1, 0, 1, 0, 2, 0],
  [0, 0, 1, 2, 1, 2, 1, 0, 2, 0, 1, 0],
  [0, 0, 1, 2, 2, 1, 1, 0, 0, 1, 0, 1],
  [0, 0, 1, 2, 2, 1, 1, 0, 0, 2, 0, 2],
  [0, 0, 1, 2, 2, 1, 1, 0, 1, 0, 1, 0],
  [0, 0, 1, 2, 2, 1, 1, 0, 2, 0, 2, 0],
  [0, 0, 1, 2, 2, 2, 1, 0, 0, 1, 2, 0],
  [0, 0, 1, 2, 2, 2, 1, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 2, 2, 1, 0, 1, 0, 0, 1],
  [0, 0, 1, 2, 2, 2, 1, 0, 2, 0, 0, 2],
  [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 2],
  [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1],
  [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 2],
  [0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 2, 0],
  [0, 0, 2, 1, 1, 1, 1, 0, 0, 2, 1, 0],
  [0, 0, 2, 1, 1, 1, 1, 0, 1, 0, 0, 1],
  [0, 0, 2, 1, 1, 1, 1, 0, 2, 0, 0, 2],
  [0, 0, 2, 1, 1, 2, 1, 0, 0, 1, 0, 1],
  [0, 0, 2, 1, 1, 2, 1, 0, 0, 2, 0, 2],
  [0, 0, 2, 1, 1, 2, 1, 0, 1, 0, 1, 0],
  [0, 0, 2, 1, 1, 2, 1, 0, 2, 0, 2, 0],
  [0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 0, 2],
  [0, 0, 2, 1, 2, 1, 1, 0, 0, 2, 0, 1],
  [0, 0, 2, 1, 2, 1, 1, 0, 1, 0, 2, 0],
  [0, 0, 2, 1, 2, 1, 1, 0, 2, 0, 1, 0],
  [0, 0, 2, 1, 2, 2, 1, 0, 0, 1, 1, 0],
  [0, 0, 2, 1, 2, 2, 1, 0, 0, 2, 2, 0],
  [0, 0, 2, 1, 2, 2, 1, 0, 1, 0, 0, 2],
  [0, 0, 2, 1, 2, 2, 1, 0, 2, 0, 0, 1],
  [0, 0, 2, 2, 1, 1, 1, 0, 0, 1, 0, 1],
  [0, 0, 2, 2, 1, 1, 1, 0, 0, 2, 0, 2],
  [0, 0, 2, 2, 1, 1, 1, 0, 1, 0, 1, 0],
  [0, 0, 2, 2, 1, 1, 1, 0, 2, 0, 2, 0],
  [0, 0, 2, 2, 1, 2, 1, 0, 0, 1, 1, 0],
  [0, 0, 2, 2, 1, 2, 1, 0, 0, 2, 2, 0],
  [0, 0, 2, 2, 1, 2, 1, 0, 1, 0, 0, 2],
  [0, 0, 2, 2, 1, 2, 1, 0, 2, 0, 0, 1],
  [0, 0, 2, 2, 2, 1, 1, 0, 0, 1, 2, 0],
  [0, 0, 2, 2, 2, 1, 1, 0, 0, 2, 1, 0],
  [0, 0, 2, 2, 2, 1, 1, 0, 1, 0, 0, 1],
  [0, 0, 2, 2, 2, 1, 1, 0, 2, 0, 0, 2],
  [0, 0, 2, 2, 2, 2, 1, 0, 0, 1, 0, 2],
  [0, 0, 2, 2, 2, 2, 1, 0, 0, 2, 0, 1],
  [0, 0, 2, 2, 2, 2, 1, 0, 1, 0, 2, 0],
  [0, 0, 2, 2, 2, 2, 1, 0, 2, 0, 1, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2],
  [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
  [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2],
  [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1],
  [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2],
  [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
  [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2],
  [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1],
  [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2]]

def entN (k j : ℕ) : ℕ := (tbl.getD k []).getD j 0

def gp (k i : ℕ) : GaussianInt := ⟨(entN k (2 * i) : ℤ), (entN k (2 * i + 1) : ℤ)⟩

def gd (k i : ℕ) : GaussianInt := ⟨(entN k (6 + 2 * i) : ℤ), (entN k (7 + 2 * i) : ℤ)⟩

def ok3 (z : GaussianInt) : Prop := z.re % 3 = 0 ∧ z.im % 3 = 0

instance (z : GaussianInt) : Decidable (ok3 z) := by unfold ok3; infer_instance

def code (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => code k j * 3 + entN k j

lemma chk1 : ∀ k < 112, ok3 (gp k 0 ^ 4 + gp k 1 ^ 4 + gp k 2 ^ 4 - 1) := by decide

lemma chk2 : ∀ k < 112, ok3 (gp k 0 ^ 3 * gd k 0 + gp k 1 ^ 3 * gd k 1 + gp k 2 ^ 3 * gd k 2) := by
  decide

lemma chk3 : ∀ k < 112, ok3 (gp k 0 * gd k 0 ^ 3 + gp k 1 * gd k 1 ^ 3 + gp k 2 * gd k 2 ^ 3) := by
  decide

lemma chk4 : ∀ k < 112, ok3 (gd k 0 ^ 4 + gd k 1 ^ 4 + gd k 2 ^ 4) := by decide

lemma chkN : ∀ k < 112, (gd k 0 = 1 ∧ gp k 0 = 0) ∨ (gd k 0 = 0 ∧ gd k 1 = 1 ∧ gp k 1 = 0) ∨
    (gd k 0 = 0 ∧ gd k 1 = 0 ∧ gd k 2 = 1 ∧ gp k 2 = 0) := by decide

lemma chkB : ∀ k < 112, ∀ j < 12, entN k j ≤ 2 := by decide

lemma chkM : ∀ k < 111, code k 12 < code (k + 1) 12 := by decide

lemma code_congr (k1 k2 : ℕ) : ∀ m, (∀ j < m, entN k1 j = entN k2 j) → code k1 m = code k2 m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [code]
    rw [code_congr k1 k2 m (fun j hj => h j (by omega)), h m (by omega)]

lemma code_inj (k1 k2 : Fin 112) (h : code k1.val 12 = code k2.val 12) : k1 = k2 := by
  have hm : StrictMono (fun k : Fin 112 => code k.val 12) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact chkM i.val i.isLt
  exact hm.injective h

noncomputable def psi {R : Type} [CommRing R] (i : R) (hi : i ^ 2 = -1) : GaussianInt →+* R :=
  Zsqrtd.lift ⟨i, by rw [← sq, hi]; simp⟩

lemma psi_apply {R : Type} [CommRing R] (i : R) (hi : i ^ 2 = -1) (z : GaussianInt) :
    psi i hi z = (z.re : R) + (z.im : R) * i := by
  simp [psi, Zsqrtd.lift_apply_apply]

lemma ok3_psi {R : Type} [CommRing R] (h3 : (3 : R) = 0) (i : R) (hi : i ^ 2 = -1)
    (z : GaussianInt) (h : ok3 z) : psi i hi z = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [psi_apply]
  have e1 : z.re = 3 * (z.re / 3) := by omega
  have e2 : z.im = 3 * (z.im / 3) := by omega
  rw [e1, e2]
  push_cast
  rw [h3]; ring

lemma intcast_ne {R : Type} [CommRing R] (h3 : (3 : R) = 0) (h01 : (1 : R) ≠ 0) (N : ℤ)
    (hN : (N : R) = 0) : N % 3 = 0 := by
  have e : (N : R) = ((N % 3 : ℤ) : R) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv N 3]
    push_cast
    rw [h3]; ring
  rw [e] at hN
  have h0 := Int.emod_nonneg N (by norm_num : (3 : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos N (by norm_num : (0 : ℤ) < 3)
  rcases (show N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 by omega) with h | h | h
  · exact h
  · rw [h] at hN; simp at hN; exact absurd hN h01
  · rw [h] at hN
    push_cast at hN
    exact absurd (by linear_combination h3 - hN) h01

lemma zmod3_sq : ∀ a b : ZMod 3, a * a - (-1) * b * b = 0 → a = 0 ∧ b = 0 := by decide

lemma psi_zero {R : Type} [CommRing R] (h3 : (3 : R) = 0) (h01 : (1 : R) ≠ 0) (i : R)
    (hi : i ^ 2 = -1) (z : GaussianInt) (hz : psi i hi z = 0) : ok3 z := by
  have hn : ((z.norm : ℤ) : R) = 0 := by
    have : psi i hi ((z.norm : ℤ) : GaussianInt) = psi i hi z * psi i hi (star z) := by
      rw [Zsqrtd.norm_eq_mul_conj, map_mul]
    rw [map_intCast] at this
    rw [this, hz, zero_mul]
  have hm := intcast_ne h3 h01 _ hn
  have hz3 : ((z.norm : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (Int.dvd_of_emod_eq_zero hm)
  rw [Zsqrtd.norm_def] at hz3
  push_cast at hz3
  obtain ⟨ha, hb⟩ := zmod3_sq _ _ hz3
  exact ⟨Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ha),
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hb)⟩

end OMA.P455918

namespace OMA.P455918

open OMA.S_mo_455918

lemma ent_eq (k1 k2 j : ℕ) (hk1 : k1 < 112) (hk2 : k2 < 112) (hj : j < 12)
    (h : ((entN k1 j : ℤ) - (entN k2 j : ℤ)) % 3 = 0) : entN k1 j = entN k2 j := by
  have := chkB k1 hk1 j hj
  have := chkB k2 hk2 j hj
  omega

theorem part3b (R : Type) [CommRing R] (h3 : (3 : R) = 0) (h01 : (1 : R) ≠ 0) (i : R)
    (hi : i ^ 2 = -1) (n : Nat) (hn : 3 ≤ n) :
    ∃ P : Fin 112 → (Fin n → R) → Prop,
      (∀ k, IsAffineCodim2Plane R n (P k)) ∧
      (∀ k, LiesOnHypersurface (fermatPoly n 4 hn) (P k)) ∧
      (∀ k1 k2, P k1 = P k2 → k1 = k2) := by
  have hnorm : ∀ k : Fin 112, normd (fun c : Fin 3 => psi i hi (gp k.val c.val))
      (fun c : Fin 3 => psi i hi (gd k.val c.val)) := by
    intro k
    unfold normd
    rcases chkN k.val k.isLt with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩
    · left; simp [a1, a2]
    · right; left; simp [a1, a2, a3]
    · right; right; simp [a1, a2, a3, a4]
  refine ⟨fun k => mkP n hn (fun c => psi i hi (gp k.val c.val)) (fun c => psi i hi (gd k.val c.val)),
    fun k => ?_, fun k => ?_, fun k1 k2 h => ?_⟩
  · apply mkP_plane
    intro s t h
    rcases hnorm k with ⟨a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩
    · have e := h 0
      simp only [Fin.val_zero] at e a1
      rw [a1, one_mul, one_mul] at e
      exact e
    · have e := h 1
      simp only [Fin.val_one] at e a1
      rw [a1, one_mul, one_mul] at e
      exact e
    · have e := h 2
      simp only [Fin.val_two] at e a1
      rw [a1, one_mul, one_mul] at e
      exact e
  · rintro x ⟨t, ht⟩
    rw [fermat_on n 4 hn _ _ x t ht]
    have e1 := ok3_psi h3 i hi _ (chk1 k.val k.isLt)
    have e2 := ok3_psi h3 i hi _ (chk2 k.val k.isLt)
    have e3 := ok3_psi h3 i hi _ (chk3 k.val k.isLt)
    have e4 := ok3_psi h3 i hi _ (chk4 k.val k.isLt)
    simp only [map_add, map_sub, map_pow, map_one, map_mul] at e1 e2 e3 e4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    set P0 := psi i hi (gp k.val 0)
    set P1 := psi i hi (gp k.val 1)
    set P2 := psi i hi (gp k.val 2)
    set D0 := psi i hi (gd k.val 0)
    set D1 := psi i hi (gd k.val 1)
    set D2 := psi i hi (gd k.val 2)
    linear_combination e1 + t * e2 + t ^ 3 * e3 + t ^ 4 * e4 +
      ((P0 ^ 3 * t * D0 + 2 * P0 ^ 2 * t ^ 2 * D0 ^ 2 + P0 * t ^ 3 * D0 ^ 3) +
       (P1 ^ 3 * t * D1 + 2 * P1 ^ 2 * t ^ 2 * D1 ^ 2 + P1 * t ^ 3 * D1 ^ 3) +
       (P2 ^ 3 * t * D2 + 2 * P2 ^ 2 * t ^ 2 * D2 ^ 2 + P2 * t ^ 3 * D2 ^ 3)) * h3
  · obtain ⟨hp, hd⟩ := norm_inj h01 _ _ _ _ (hnorm k1) (hnorm k2) (mkP_eq n hn _ _ _ _ h)
    have HP : ∀ c : Fin 3, ok3 (gp k1.val c.val - gp k2.val c.val) := fun c =>
      psi_zero h3 h01 i hi _ (by rw [map_sub, sub_eq_zero]; exact congrFun hp c)
    have HD : ∀ c : Fin 3, ok3 (gd k1.val c.val - gd k2.val c.val) := fun c =>
      psi_zero h3 h01 i hi _ (by rw [map_sub, sub_eq_zero]; exact congrFun hd c)
    have P0 := HP 0
    have P1 := HP 1
    have P2 := HP 2
    have D0 := HD 0
    have D1 := HD 1
    have D2 := HD 2
    simp only [ok3, gp, gd, Zsqrtd.re_sub, Zsqrtd.im_sub, Fin.val_zero, Fin.val_one,
      Fin.val_two] at P0 P1 P2 D0 D1 D2
    apply code_inj
    apply code_congr
    intro j hj
    have E := fun h => ent_eq k1.val k2.val j k1.isLt k2.isLt hj h
    interval_cases j
    · exact E P0.1
    · exact E P0.2
    · exact E P1.1
    · exact E P1.2
    · exact E P2.1
    · exact E P2.2
    · exact E D0.1
    · exact E D0.2
    · exact E D1.1
    · exact E D1.2
    · exact E D2.1
    · exact E D2.2

end OMA.P455918

open OMA.P455918 in
theorem OMA.solution : type_of% @OMA.S_mo_455918.main :=
  ⟨part1, part2, part3a, ⟨part3b, part3b2⟩, ⟨part4a, part4b⟩⟩
