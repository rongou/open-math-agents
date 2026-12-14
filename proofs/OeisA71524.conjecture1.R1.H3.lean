import OMAReductions.R_OeisA71524_conjecture1_R1
import Mathlib


namespace A71524LeadingLU
open Matrix

variable {R : Type*} {m N : ℕ}

def leading (h : m ≤ N) (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin m) (Fin m) R :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

lemma leading_mul [Semiring R] (h : m ≤ N)
    (L U : Matrix (Fin N) (Fin N) R) (hL : L.IsLowerTriangular) :
    leading h (L*U) = leading h L * leading h U := by
  classical
  ext i j
  simp only [leading, Matrix.submatrix_apply, Matrix.mul_apply]
  let e : Fin m → Fin N := Fin.castLE h
  let f : Fin N → R := fun k => L (e i) k * U k (e j)
  change (∑ k : Fin N, f k) = ∑ k : Fin m, f (e k)
  symm
  calc
    _ = ∑ k ∈ Finset.univ.image e, f k := by
      rw [Finset.sum_image]
      intro a ha b hb he
      apply Fin.ext
      exact congrArg (fun z : Fin N => z.val) he
    _ = ∑ k : Fin N, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k hk hnot
      have hkm : m ≤ k.val := by
        by_contra hn
        apply hnot
        apply Finset.mem_image.mpr
        refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        rfl
      have hz : L (e i) k = 0 := hL (by
        change (e i).val < k.val
        change i.val < k.val
        omega)
      simp [f, hz]

lemma leading_lower [Zero R] (h : m ≤ N)
    (L : Matrix (Fin N) (Fin N) R) (hL : L.IsLowerTriangular) :
    (leading h L).IsLowerTriangular := by
  intro i j hij
  exact hL (by exact hij)

lemma leading_upper [Zero R] (h : m ≤ N)
    (U : Matrix (Fin N) (Fin N) R) (hU : U.IsUpperTriangular) :
    (leading h U).IsUpperTriangular := by
  intro i j hij
  exact hU (by exact hij)

lemma det_leading_LU_ne_zero [CommRing R] [IsDomain R] (h : m ≤ N)
    (A L U : Matrix (Fin N) (Fin N) R)
    (hA : A = L*U) (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLd : ∀ i, L i i ≠ 0) (hUd : ∀ i, U i i ≠ 0) :
    (leading h A).det ≠ 0 := by
  rw [hA, leading_mul h L U hL, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ (leading_lower h L hL),
    Matrix.det_of_isUpperTriangular (leading_upper h U hU)]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hLd (Fin.castLE h i))
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hUd (Fin.castLE h i))

end A71524LeadingLU


namespace A71524Prefix

def leading {R : Type*} {N m : ℕ} (hm : m ≤ N)
    (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin m) (Fin m) R :=
  A.submatrix (Fin.castLE hm) (Fin.castLE hm)

lemma perm_lt_of_fix_tail {N b m : ℕ} (σ : Equiv.Perm (Fin N))
    (hfix : ∀ i : Fin N, b ≤ i.val → σ i = i) (hbm : b ≤ m)
    (i : Fin N) (hi : i.val < m) : (σ i).val < m := by
  by_contra h
  have ht : b ≤ (σ i).val := by omega
  have he : σ i = i := σ.injective (hfix (σ i) ht)
  rw [he] at h
  omega

noncomputable def restrictPerm {N b m : ℕ} (σ : Equiv.Perm (Fin N))
    (hfix : ∀ i : Fin N, b ≤ i.val → σ i = i) (hbm : b ≤ m) (hm : m ≤ N) :
    Equiv.Perm (Fin m) := by
  let f : Fin m → Fin m := fun i =>
    ⟨(σ (Fin.castLE hm i)).val, perm_lt_of_fix_tail σ hfix hbm _ i.isLt⟩
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  apply Fin.ext
  have hσ : σ (Fin.castLE hm i) = σ (Fin.castLE hm j) :=
    Fin.ext (congrArg (fun x : Fin m => x.val) hij)
  exact congrArg (fun x : Fin N => x.val) (σ.injective hσ)

lemma leading_permute {R : Type*} {N b m : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (σ : Equiv.Perm (Fin N)) (hfix : ∀ i : Fin N, b ≤ i.val → σ i = i)
    (hbm : b ≤ m) (hm : m ≤ N) :
    leading hm (A.submatrix σ id) =
      (leading hm A).submatrix (restrictPerm σ hfix hbm hm) id := by
  ext i j
  rfl

theorem leading_det_ne_zero_of_permute {R : Type*} [CommRing R] {N b m : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (σ : Equiv.Perm (Fin N))
    (hfix : ∀ i : Fin N, b ≤ i.val → σ i = i) (hbm : b ≤ m) (hm : m ≤ N)
    (hne : (leading hm (A.submatrix σ id)).det ≠ 0) :
    (leading hm A).det ≠ 0 := by
  intro hz
  apply hne
  rw [leading_permute A σ hfix hbm hm, Matrix.det_permute, hz, mul_zero]

theorem int_det_ne_zero_of_zmod {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (hne : (A.map (fun x => (x : ZMod p))).det ≠ 0) : A.det ≠ 0 := by
  intro hz
  apply hne
  rw [← Int.cast_det, hz, Int.cast_zero]

end A71524Prefix



/-! Public parity helper copied from the registered R1 reduction. Credit: @Medrov, upstreamPR14054, commitf893ab34acb6699a5c611cd17bc1cb164d68bbbc.
The finite-range bridge below adds only the exact29..401 case bookkeeping. -/
namespace A71524Parity
open Matrix

theorem blocks (m : ℕ) :
    |OeisA71524.a (2*m)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 ∧
    |OeisA71524.a (2*m+1)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 := by
  let entry (i j : ℕ) : ℤ := if (i^2 + j^2).Prime then 1 else 0
  have entry_comm (i j : ℕ) : entry i j = entry j i := by simp [entry, add_comm]
  have entry_zero_of_even {i j : ℕ} (h : Even (i^2+j^2)) (hlt : 2 < i^2+j^2) :
      entry i j = 0 := by
    apply if_neg
    intro hp
    have := hp.even_iff.mp h
    omega
  have even_even (i j : ℕ) : entry (2*i+2) (2*j+2) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+4*i+2*j^2+4*j+4, by ring⟩
    · have h : 2 ≤ (2*i+2) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  have odd_odd (i j : ℕ) : entry (2*i+3) (2*j+1) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+6*i+2*j^2+2*j+5, by ring⟩
    · have h : 3 ≤ (2*i+3) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  let interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) := {
    toFun
      | .inl i => ⟨2*i.val, by omega⟩
      | .inr i => ⟨2*i.val+1, by omega⟩
    invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
    left_inv s := by cases s with
      | inl i => simp
      | inr i => simp; apply Fin.ext; dsimp; omega
    right_inv i := by
      by_cases h : i.val % 2 = 0
      · simp only [if_pos h]; apply Fin.ext; dsimp; omega
      · simp only [if_neg h]; apply Fin.ext; dsimp; omega }
  let cross (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    entry (2*i.val + (2*shift+1)) (2*j.val+2)
  let raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)
  let surround (m : ℕ) : Fin m ⊕ (Fin 1 ⊕ Fin m) ≃ Option (Fin m ⊕ Fin m) := {
    toFun
      | .inl i => some (.inl i)
      | .inr (.inl _) => none
      | .inr (.inr j) => some (.inr j)
    invFun
      | none => .inr (.inl 0)
      | some (.inl i) => .inl i
      | some (.inr j) => .inr (.inr j)
    left_inv := by
      rintro (i | (j | k))
      · rfl
      · rw [Subsingleton.elim j 0]
      · rfl
    right_inv := by rintro (_ | (i | j)) <;> rfl }
  let around {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2*m)) :=
    ((surround m).trans e.optionCongr).trans (finSuccEquiv (2*m)).symm
  constructor
  ·
    let e := interleave m
    let f := (Equiv.sumComm (Fin m) (Fin m)).trans e
    let b := cross m 0
    let d : Matrix (Fin m) (Fin m) ℤ := fun i j => entry (2*i.val+1) (2*j.val+1)
    have hm : (raw (2*m)).submatrix e f = fromBlocks b d 0 b.transpose := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => rfl
      | inr i => cases j with
        | inl j => exact even_even i.val j.val
        | inr j => exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₂₁, det_transpose,
      ← sq, abs_of_nonneg (sq_nonneg _)]
  ·
    let e := around ((Equiv.sumComm (Fin m) (Fin m)).trans (interleave m))
    let f := around (interleave m)
    let b := cross m 1
    let v : Matrix (Fin m) (Fin 1) ℤ := fun i _ => entry (2*i.val+2) 1
    let c : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℤ := fun i j =>
      match i with
      | .inl _ => entry 1 (2*j.val+2)
      | .inr _ => 0
    have hm : (raw (2*m+1)).submatrix e f =
        fromBlocks b 0 c (fromBlocks 1 0 v b.transpose) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rfl
      · exact odd_odd i.val 0
      · exact odd_odd i.val (j.val+1)
      · rfl
      · have : i = j := Subsingleton.elim _ _
        subst j
        change entry 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℤ) i i
        simp [entry, Nat.prime_two]
      · exact (entry_comm _ _).trans (odd_odd j.val 0)
      · exact even_even i.val j.val
      · rfl
      · exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose, ← sq,
      abs_of_nonneg (sq_nonneg _)]



theorem finite_range_of_cross_blocks
    (he : ∀ m : ℕ, 15 ≤ m → m ≤ 200 →
      Matrix.det (fun (i j : Fin m) =>
        if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0)
    (ho : ∀ m : ℕ, 14 ≤ m → m ≤ 200 →
      Matrix.det (fun (i j : Fin m) =>
        if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0) :
    ∀ n : ℕ, 29 ≤ n → n ≤ 401 → OeisA71524.a n ≠ 0 := by
  intro n hn hu hz
  let m := n/2
  by_cases h : n % 2 = 0
  · have en : n = 2*m := by dsimp [m]; omega
    have hb := (blocks m).1
    rw [← en, hz, abs_zero] at hb
    exact pow_ne_zero 2 (he m (by dsimp [m]; omega) (by dsimp [m]; omega)) hb.symm
  · have en : n = 2*m+1 := by dsimp [m]; omega
    have hb := (blocks m).2
    rw [← en, hz, abs_zero] at hb
    exact pow_ne_zero 2 (ho m (by dsimp [m]; omega) (by dsimp [m]; omega)) hb.symm


def evenBlock (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if ((2*i.val+1)^2+(2*j.val+2)^2).Prime then 1 else 0

def oddBlock (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if ((2*i.val+3)^2+(2*j.val+2)^2).Prime then 1 else 0

lemma evenBlock_prefix {m : ℕ} (hm : m ≤ 200) :
    evenBlock m = (evenBlock 200).submatrix (Fin.castLE hm) (Fin.castLE hm) := rfl

lemma oddBlock_prefix {m : ℕ} (hm : m ≤ 200) :
    oddBlock m = (oddBlock 200).submatrix (Fin.castLE hm) (Fin.castLE hm) := rfl

/-- All hypotheses remain explicit; this is the registered finite-range target. -/
theorem to_H3
    (he : ∀ m : ℕ, 15 ≤ m → m ≤ 200 → (evenBlock m).det ≠ 0)
    (ho : ∀ m : ℕ, 14 ≤ m → m ≤ 200 → (oddBlock m).det ≠ 0) :
    OMA.R_OeisA71524_conjecture1_R1.H3 := by
  exact finite_range_of_cross_blocks he ho

end A71524Parity


namespace A71524Assembly

/-- A checked modular factorization; every needed condition is an explicit proof field. -/
structure ModularLU (A : Matrix (Fin 200) (Fin 200) ℤ) (b : ℕ) where
  perm : Equiv.Perm (Fin 200)
  lower : Matrix (Fin 200) (Fin 200) (ZMod 173)
  upper : Matrix (Fin 200) (Fin 200) (ZMod 173)
  fixes_tail : ∀ i, b ≤ i.val → perm i = i
  product_eq : (A.map (fun x => (x : ZMod 173))).submatrix perm id = lower*upper
  is_lower : lower.IsLowerTriangular
  is_upper : upper.IsUpperTriangular
  lower_diag : ∀ i, lower i i ≠ 0
  upper_diag : ∀ i, upper i i ≠ 0

lemma ModularLU.leading_det_ne_zero {A : Matrix (Fin 200) (Fin 200) ℤ} {b m : ℕ}
    (cert : ModularLU A b) (hbm : b ≤ m) (hm : m ≤ 200) :
    (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 := by
  letI : Fact (Nat.Prime 173) := ⟨by norm_num⟩
  apply A71524Prefix.int_det_ne_zero_of_zmod (p := 173)
  change (A71524Prefix.leading hm (A.map (fun x => (x : ZMod 173)))).det ≠ 0
  apply A71524Prefix.leading_det_ne_zero_of_permute _ cert.perm cert.fixes_tail hbm hm
  exact A71524LeadingLU.det_leading_LU_ne_zero hm _ cert.lower cert.upper
    cert.product_eq cert.is_lower cert.is_upper cert.lower_diag cert.upper_diag

/-- Two fully checked factorizations settle precisely the registered finite interval. -/
theorem H3_of_two_certificates
    (evenCert : ModularLU (A71524Parity.evenBlock 200) 15)
    (oddCert : ModularLU (A71524Parity.oddBlock 200) 14) :
    OMA.R_OeisA71524_conjecture1_R1.H3 := by
  apply A71524Parity.to_H3
  · intro m hm hM
    rw [A71524Parity.evenBlock_prefix hM]
    exact evenCert.leading_det_ne_zero hm hM
  · intro m hm hM
    rw [A71524Parity.oddBlock_prefix hM]
    exact oddCert.leading_det_ne_zero hm hM

end A71524Assembly

namespace A71524Dot

def dot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x::xs, y::ys => x*y + dot xs ys

lemma dot_cast_eq_sum {R : Type*} [Semiring R] (N : ℕ) (xs ys : List ℕ)
    (hx : xs.length ≤ N) (hy : ys.length ≤ N) :
    (dot xs ys : R) = ∑ k : Fin N,
      ((xs[k.val]?.getD 0 : ℕ) : R) * ((ys[k.val]?.getD 0 : ℕ) : R) := by
  induction N generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp [dot]
    | cons x xs => simp at hx
  | succ N ih =>
    cases xs with
    | nil => simp [dot]
    | cons x xs =>
      cases ys with
      | nil => simp [dot]
      | cons y ys =>
        have hx' : xs.length ≤ N := by simpa using hx
        have hy' : ys.length ≤ N := by simpa using hy
        simpa [dot, Fin.sum_univ_succ] using
          congrArg (fun z : R => (x:R)*(y:R)+z) (ih xs ys hx' hy')

lemma sum_eq_of_dot_mod {N p a : ℕ} (xs ys : List ℕ)
    (hx : xs.length ≤ N) (hy : ys.length ≤ N) (h : dot xs ys % p = a) :
    (∑ k : Fin N,
      ((xs[k.val]?.getD 0 : ℕ) : ZMod p) * ((ys[k.val]?.getD 0 : ℕ) : ZMod p)) = a := by
  rw [← dot_cast_eq_sum N xs ys hx hy, ← ZMod.natCast_mod (dot xs ys) p, h]

def checkCols (p : ℕ) (row : List ℕ) (want : ℕ → ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, col::cols => (dot row col % p == want j) && checkCols p row want (j+1) cols

lemma checkCols_spec (p : ℕ) (row : List ℕ) (want : ℕ → ℕ)
    (start : ℕ) (cols : List (List ℕ))
    (h : checkCols p row want start cols = true) :
    ∀ j : ℕ, j < cols.length → dot row (cols[j]?.getD []) % p = want (start+j) := by
  induction cols generalizing start with
  | nil => simp
  | cons col cols ih =>
    have hh : dot row col % p = want start ∧ checkCols p row want (start+1) cols = true := by
      simpa only [checkCols, Bool.and_eq_true, beq_iff_eq] using h
    intro j hj
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have hj' : j < cols.length := by simpa using hj
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (start+1) hh.2 j hj'

lemma checkCols_sound {N p : ℕ} (row : List ℕ) (want : ℕ → ℕ)
    (cols : List (List ℕ)) (hlen : cols.length = N)
    (hrow : row.length ≤ N) (hcols : ∀ col ∈ cols, col.length ≤ N)
    (hcheck : checkCols p row want 0 cols = true) (j : Fin N) :
    (∑ k : Fin N,
      ((row[k.val]?.getD 0 : ℕ) : ZMod p) *
        (((cols[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : ZMod p)) = (want j.val : ZMod p) := by
  have hj : j.val < cols.length := by simpa [hlen] using j.isLt
  have hmem : cols[j.val]?.getD [] ∈ cols := by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  apply sum_eq_of_dot_mod row (cols[j.val]?.getD []) hrow (hcols _ hmem)
  simpa using checkCols_spec p row want 0 cols hcheck j.val hj

lemma checkCols_append (p : ℕ) (row : List ℕ) (want : ℕ → ℕ)
    (start : ℕ) (left right : List (List ℕ)) :
    checkCols p row want start (left++right) =
      (checkCols p row want start left &&
        checkCols p row want (start+left.length) right) := by
  induction left generalizing start with
  | nil => simp [checkCols]
  | cons col cols ih =>
    simp [checkCols, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Bool.and_assoc]

end A71524Dot




namespace A71524Assembly

def lower {N p : ℕ} (rows : Fin N → List ℕ) : Matrix (Fin N) (Fin N) (ZMod p) :=
  fun i k => (rows i)[k.val]?.getD 0

def upper {N p : ℕ} (cols : List (List ℕ)) : Matrix (Fin N) (Fin N) (ZMod p) :=
  fun k j => (cols[j.val]?.getD [])[k.val]?.getD 0

def wanted {N p : ℕ} (want : Fin N → ℕ → ℕ) : Matrix (Fin N) (Fin N) (ZMod p) :=
  fun i j => want i j.val

theorem matrix_eq_mul {N p : ℕ} (rows : Fin N → List ℕ) (cols : List (List ℕ))
    (want : Fin N → ℕ → ℕ) (hlen : cols.length = N)
    (hrows : ∀ i, (rows i).length ≤ N) (hcols : ∀ col ∈ cols, col.length ≤ N)
    (hcheck : ∀ i, A71524Dot.checkCols p (rows i) (want i) 0 cols = true) :
    wanted (p:=p) want = lower rows * upper cols := by
  ext i j
  exact (A71524Dot.checkCols_sound (rows i) (want i) cols hlen (hrows i)
    hcols (hcheck i) j).symm

theorem lower_triangular {N p : ℕ} (rows : Fin N → List ℕ)
    (hlen : ∀ i, (rows i).length ≤ i.val+1) :
    (lower (p:=p) rows).IsLowerTriangular := by
  intro i j hij
  change i.val < j.val at hij
  have hz : (rows i)[j.val]? = none := List.getElem?_eq_none (by have := hlen i; omega)
  simp [lower, hz]

theorem upper_triangular {N p : ℕ} (cols : List (List ℕ))
    (hlen : ∀ j : Fin N, (cols[j.val]?.getD []).length ≤ j.val+1) :
    (upper (N:=N) (p:=p) cols).IsUpperTriangular := by
  intro i j hij
  change j.val < i.val at hij
  have hz : (cols[j.val]?.getD [])[i.val]? = none :=
    List.getElem?_eq_none (by have := hlen j; omega)
  simp [upper, hz]

/-- The indexed triangular bounds suffice for every length side condition. -/
theorem matrix_eq_mul_of_triangular_lengths {N p : ℕ}
    (rows : Fin N → List ℕ) (cols : List (List ℕ)) (want : Fin N → ℕ → ℕ)
    (hlen : cols.length = N) (hrows : ∀ i, (rows i).length ≤ i.val+1)
    (hcols : ∀ j : Fin N, (cols[j.val]?.getD []).length ≤ j.val+1)
    (hcheck : ∀ i, A71524Dot.checkCols p (rows i) (want i) 0 cols = true) :
    wanted (p:=p) want = lower rows * upper cols := by
  ext i j
  symm
  apply A71524Dot.sum_eq_of_dot_mod
  · have := hrows i
    have := i.isLt
    omega
  · have := hcols j
    have := j.isLt
    omega
  · simpa using A71524Dot.checkCols_spec p (rows i) (want i) 0 cols (hcheck i)
      j.val (by simpa [hlen] using j.isLt)

end A71524Assembly

namespace A71524Data

def permNat (shift i : Nat) : Nat :=
  ((if shift = 0 then [0,1,4,2,5,3,7,9,6,8,10,11,12,14,13]
    else [0,1,3,6,4,5,8,9,2,7,10,11,12,13])[i]?).getD i

def sigmaEven : Equiv.Perm (Fin 200) :=
  ((((((Equiv.swap 2 4).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 3)).trans
    (Equiv.swap 6 7)).trans (Equiv.swap 6 9)).trans (Equiv.swap 6 8)).trans
    (Equiv.swap 13 14)

def sigmaOdd : Equiv.Perm (Fin 200) :=
  (((Equiv.swap 2 3).trans (Equiv.swap 2 6)).trans (Equiv.swap 2 8)).trans
    (Equiv.swap 7 9)

lemma swap_fix_tail {N b : ℕ} (a c i : Fin N) (ha : a.val < b) (hc : c.val < b)
    (hi : b ≤ i.val) : Equiv.swap a c i = i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have := congrArg Fin.val h
    omega
  · intro h
    have := congrArg Fin.val h
    omega

theorem sigmaEven_tail (i : Fin 200) (hi : 15 ≤ i.val) : sigmaEven i = i := by
  dsimp only [sigmaEven, Equiv.trans_apply]
  rw [swap_fix_tail 2 4 i (by decide) (by decide) hi,
    swap_fix_tail 2 5 i (by decide) (by decide) hi,
    swap_fix_tail 2 3 i (by decide) (by decide) hi,
    swap_fix_tail 6 7 i (by decide) (by decide) hi,
    swap_fix_tail 6 9 i (by decide) (by decide) hi,
    swap_fix_tail 6 8 i (by decide) (by decide) hi,
    swap_fix_tail 13 14 i (by decide) (by decide) hi]

theorem sigmaOdd_tail (i : Fin 200) (hi : 14 ≤ i.val) : sigmaOdd i = i := by
  dsimp only [sigmaOdd, Equiv.trans_apply]
  rw [swap_fix_tail 2 3 i (by decide) (by decide) hi,
    swap_fix_tail 2 6 i (by decide) (by decide) hi,
    swap_fix_tail 2 8 i (by decide) (by decide) hi,
    swap_fix_tail 7 9 i (by decide) (by decide) hi]

theorem sigmaEven_prefix : ∀ j : Fin 15,
    (sigmaEven (Fin.castLE (by decide) j)).val = permNat 0 j.val := by
  decide +kernel

theorem sigmaOdd_prefix : ∀ j : Fin 14,
    (sigmaOdd (Fin.castLE (by decide) j)).val = permNat 1 j.val := by
  decide +kernel

theorem sigmaEven_val (i : Fin 200) : (sigmaEven i).val = permNat 0 i.val := by
  by_cases hi : i.val < 15
  · exact sigmaEven_prefix ⟨i.val, hi⟩
  · rw [sigmaEven_tail i (by omega)]
    simp only [permNat, if_pos rfl]
    rw [List.getElem?_eq_none (by change 15 ≤ i.val; omega)]
    rfl

theorem sigmaOdd_val (i : Fin 200) : (sigmaOdd i).val = permNat 1 i.val := by
  by_cases hi : i.val < 14
  · exact sigmaOdd_prefix ⟨i.val, hi⟩
  · rw [sigmaOdd_tail i (by omega)]
    simp only [permNat, if_neg (by decide : ¬(1 : ℕ)=0)]
    rw [List.getElem?_eq_none (by change 14 ≤ i.val; omega)]
    rfl

end A71524Data


namespace A71524Prime

def noDivs (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, r+1 => (n % d != 0) && noDivs n (d+1) r

lemma noDivs_iff (n d r : ℕ) : noDivs n d r = true ↔
    ∀ m, d ≤ m → m < d+r → ¬m ∣ n := by
  induction r generalizing d with
  | zero =>
    simp only [noDivs, Nat.add_zero, true_iff]
    intro m hm hlt
    omega
  | succ r ih =>
    rw [noDivs, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨hd, hr⟩ m hm hmr
      by_cases hmd : m = d
      · subst m
        exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
      · exact hr m (by omega) (by omega)
    · intro h
      constructor
      · intro hd
        exact h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · intro m hm hmr
        exact h m (by omega) (by omega)

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDivs n 2 (Nat.sqrt n - 1)

lemma primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [primeB, Bool.and_eq_true, decide_eq_true_eq, noDivs_iff, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn,h⟩
    have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact ⟨hn, fun m hm hms => h m hm (by omega)⟩
  · rintro ⟨hn,h⟩
    have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact ⟨hn, fun m hm hms => h m hm (by omega)⟩

end A71524Prime


namespace A71524Data

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | r+1, a => a % 173 :: unpack r (a / 173)

def columns (codes : List Nat) : List (List Nat) :=
  codes.zipIdx.map (fun (c,j) => unpack (j+1) c)

@[simp] theorem unpack_length (r a : Nat) : (unpack r a).length = r := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih => simp [unpack, ih]

@[simp] theorem columns_length (codes : List Nat) : (columns codes).length = codes.length := by
  simp [columns]

theorem columns_get_length (codes : List Nat) (j : Nat) (hj : j < codes.length) :
    ((columns codes)[j]?.getD []).length = j+1 := by
  simp [columns, List.getElem?_zipIdx, List.getElem?_eq_getElem hj, unpack_length]

end A71524Data

namespace A71524Data

set_option maxRecDepth 10000 in
def lowerCodes0 : List Nat := [1,174,59685,5177718,900952514,154963892267,26961920586313,6943469810571679,802359333439983948,0x78659921a3aae3378,0x52113fd77ef73a310a0,0x637a0e7d4b7f50e4268e1,0x4973d3c2f3bd1972f8bb28f,0x257340ceac70a4f865d88d0b9,0x11044decb58b8813b24d2ca54ff,0x155cdd43f9c95b3b31e31b96ab65b,0xb474659bc2ee4e3220ea7d455a5200,0x9945270192406778db6270972627af0e,0x412fff7683f3ec90bce4bb2d78c90612b0,0x3a6d3a1c5ab36d2860e43d19a197fb619529,0x269d9930d6372c8f49e0a3a168f1f84850a3c8,0x20e342ddf67f969117dfe7c3ce98b07a88bbcf59,0x104a040711fb6ec2f88a1af70ce591227c1c085952,0xda9a4fc5d8941bd774bcf5b1b6d3d34221675452233,0x73b1c3affaafb1c4ac4a39929ad5c65b5d9a17365c778,0x713c98a972f866f97d38bbdabc286be0a0f549c14670b1c,0x2b51d1d40fc879e5f8c0021a14fe3d5c8e1a6f3ddb96aca6a,0x28c764a16b918b219b6701932e8f6ce0a7a4a59bc36f9f6b865,0x13efafa1cc88c868e54a5dd22ec805e66b3431c14a8d200ff72b1,0xfac71c0855995c23f6f237bc40a97a0dcc8b7a53927dadb2b08afb,0xb9266e58858796498bb5abb6c617a0e4949fd4d29a3e9041e94c7a8c,0x80949cc4a5ee7002b2945cc3179df8ef273550b4be30d8ff9207cdbe24,0x43fd3d814380186e0fdf568bfc6a9e645f6c6a671c81a7a6a49774bc8151,0x49539adfed9e1a93606913a56a7f08696d85d85b8de6d8bceb4e27287eabe0,0x1c20e9a7a6f8e82ca75acf240147cd0ba2f71611f1a98312ee9f2484dbb64d9d,0x2245c1d08ff8c2341159ccdac4cfcfbdf2f8409ee3ba1aefd9d4ce4d77d88686f7,0x16776cca2387561b7da3a59457ac8c7ff42b013cd87a0126f74f155815f437c5cb61,0xb9fbab4e49ffe491c95212345b9cf915ddd17b53a904e4e3572267a80b33b987f71ea,0x674ed08b117dbaf209a143c30abb0af070af64aaa1677ea8cb230af9954c093e5aca66a,0x7355700ec7db82c59fa79b09691c97a9f37d5332147787bf53fbf1fdbb26bf4af29f9f3de,0x43dd3d690ba8bb9b732922a11089ea3cdc63d6866f369e09c3f8e50c67761d785ab15840bd0,0x2a7ec69042b9082dfd9cc5006c4b0c32ee070ee25f6ee276d017b0ebe9152242ebbb80acc79a2,0x18c930bba5c3626414d597d2524b6f89de26904b941babdd5403ed8cf0b4d871ad9e44a47036ba1,0xd2b51788baa99e9a028142d2913fcbb5e814293234b1ec1720166d1549cf5400d34615d4352af8ce,0xa2e034ae0bd3d695ad33d450edf4cf5d7adfa8040da3e749cef40d6d3cfa25a31d9e3df7987a7e12a1,0xa24191d03bef6123337cf9a97075dd61b6edc87732b56a3f26bcae5dacdab98212b7d65e4028d0e19b84,0x5afb2630a9079dd7368472bd6a9f826de35ea268e0e3a5a0facc7fcda478117f3701f28859aa58bc80033b,0x513f8bad3bc97bdd1236f2f04d11cfd1d55e3a997fba4d581ffb385e29c8ea6b25cf41d1be53da8413367753,0x29a13d20aaa333c7659b5d20257243d3ed90a2fa66724efde6ad1853144e082b6306ea78d6d57ef5b065b6dca7,0x2194cedb408e61cff5bc473558cbc52ee7196b9f9044409feb0ae9a098d675ca672a75efd4681d9647fc5bf1bbe7,0x14d4e3eb4337d70380a1c01943c3936be57dac932ef7e398a7a2cab9ad960146744932677789f1702fca8277743de3,0xa8f7ebe5a6392059024f88d30976c2e8d65293fa0dc3f2cf057e282a6e8ffcbef66a12d2d31c31b572fe5b34412c768,0xa507e7cc7d440a62be66a24712713a0f87580f21b4354017382d629179c045e44184424db590ec6855336198b1fd33dc8,0x6a0a1fb7f46c3e916cb4eecf8ffcc3aab74e1769d1c8354db36d9b49a8abde5686d2a6cbe609117ff8b7c55d2d6b2ca70ee,0x4bf4a5da5efcfe78b5c37e6651f9765b1902e83633b319998c79045cdbc960ecf798232c97d6e62c9cdedcb7e0fd8cb62002d,0x278875e64792b4e5ad4df5bba5e14a4800ec541049e5c42f9d2421b69a4ee8ce482397b6c2ad70a82dc3de58b7e05ff42b4c490,0x1671f019aba8236ed083f48bb2491351dc3b185d681c1c4630aeee99444951e41255ea027e7c0d407f3fd5a2609e7e64d498f24d8,0x197233bb9a982b1ffaf56fff0f84af7e3200fc0815b1fa1a4a860ba72679f9c81470e4610ae59e01de89f81e66db39074c30f04a954,0x1253545f8781c7689cb67fb4c276eae91d3983b32923d3df7c3517b3aee544226d236bd7125b85e6dbc8d0b21087ee719035e64d69e36,0x9c327500c558cb578a87d5a85ee708184fb9ac93db2e579f9918076277956130ce47713e9dc4530565d0ff3c9468809430776a78f56850,0x4c9d648becc13676258eebd418af38d3fac77901810141a657f2952e2f76bf2855fbf0feb18eaf734de0c8d2fb3702ac2ca57c61d3992e0a,0x3ed4af7b31221f694b9b30cdf27421b4cc1c702eb594f57b23e372f36e6a5d879753a3336e395300e96d9f608c1d9ab9b1ff38e3335379ba90,0x323399071a397ed35043d34e62baf3a88626034de1a6806e91a581468705f6057adaf39bd5381c3c7850dd276d874e0325d3a338463330eee4cd,0x1d095def77458a9a1df9b0d94b96466205b67f475cdabe6b5a576a3183767becf444a73448e90683f16cb8b182d3bcbd5321adc6dece5b60c707ad,0xe16b7df0f5549b7bf3d5324e947087ec12ade0ef0cc119ad36cb7fe4afb690755b69adc6dcd67bf3285d8e7dcc2d6aa8dca4e2feec414db798c19b8,0xeeb9629fca874f022d97977747cd22263e6b5be4be4e581c1e7142dcdc4a89c74cb1c7175136b998d885ecf5eff7ac5b4587afcd13bc4b4e4c4bbf1d3,0x8f7d4b542f39725947750f81d034bff3f09c9f2cf9fb478508fa2f9a9c1800763a8affd7eb5ad9c5b95c7730af6883e2b5bf7842e90aa9f30e21eb709ce,0x713352b453c7e5d66e551a925d21625c2590b1e5c04bba74fecd3be784c0f6fd02c1710e781f599af261c3de9f5bbfdc0bdc5548fe7c71c61f3e9c296a1a8,0x422ec8c5c5a5e9ee3500a864421e99657608a359957f59a90788450305e53a020de3d83ac93500a276f85e175e8eee7689a96b5ca49f257ff5c726bc1fb9494,0x2deb4fc7b4b9380c7a06c3c35e996d4c42fc65e728be97f7325ea70749af3d0d63acbe331a71f2347b224e7a79138d43cb79db8e33a0bda488b1cb6a9dae75640,0x1b67a3c73c2ada2f72463dd33c686f195dd1531cff369a6ac47b06858c8037537eaf2cdb406e424a585ddd6e340913bd47dff4ecd942b0ab8d81016e6b7d74509fe,0x1175c570275bdb388af1a9a61cd2d2e895a9d53f6d0da31f40c5cec41a81fd0042c900003bf4c587c82b834fb0a6fc96329f78600dfe2ab6daee3f0bd9b6e5cf1eb77,0x1184cc0291914eb4ccc37a3dea63dff86ae284fa02fdd3ce806bd4dd0a53f6710a8faaab735ee31df2e455dfc72df8a22d7457f698bdd56bdb0c97dbb0992646cb153d4,0xa9032b0fe3cbb30dc7ba3ead97e8774e50ab17c59451c52b1fbd66dcebb1b240069bcdbf2d447c4b03810c43c8121760562f8574d795e58bd059d7ee176c0c719e0c0e6c,0x6aadafed8b18445ea7b823ac94cee141754a80b8175154d0f546be9a2b38bfe0bbe15514075e83e97c32acc03475c16a3c860187887303e1a4b11339e0e5aa0a9002d13c8e,0x34ce2e0f15cde1ed493fa4347fd12efc1920634e846cccb8aef1f2441a4dd933c0867db8dee68bab3a1f7d59a1413d24a4d36e75b8f57355dec88b3a7fc81ad19ced175b94f2,0x4089acb16b51d77964fcd6d100feda5258ba1602f661cdc1bc6695d7f6c07b53b42fe85751713fbfdcd69b46c3bed4a013afb3a0f466a215b047bb4243743afd7418ca088538f3,0x240a5a92ea38f302c17908c985cea40fc64abd85c0a117396c948e356129275dd42c0c09ec1168cecff04eeddf0fa922f4ede04c7071314296ce1ee8f2ec9ff92bace40095e701bf,0x182e9710f8944f7733cc12d7bad0f74cffde1efecd6c222bf5c96d3164ddcea6c4fbdc15e7648596e7c0f7832c34291542f076dbb9118d805957728461c1002f5187f5a97a61d46755,0x11e0ee49d1865babb086d688f4fc405dab70b385d724d2a42303cdd9772f0539dee05828694e27e7a4a096c25c4ce1537ccc96bebf295108d3fc309bdbe5e7b76955683ee917765b209f,0xb32de2b5bc1b63631212280277a1c1990a307fa0c6f304a35c58d5ac5f7b9b7c0e6f83b97405c2d3aa262326d3fce48d16d2fb6653375f44697fd91ad631ac6267a1946f04add16856675,0x5c43d9c08869e9f7bacf05c54f0ab79e5eaa7e67c42bfb0ffd16b35b03ae4714bc3d66d610a5c1f3a4be350add5bfa786645d31c52db98540c06aef7705c018a8b1d237055f0dd30759890f,0x61c247b362e73e130421ab8776b120eddb998b06bc146ce16e66b8c11287367a9b9233246df25e426d6cad0ddb463aee27265fa511d410c4b77a4fdc534fe17ecf039651b0fed932dc2eeff9a,0x3535fb76c717c04898033248e1776950299ea27f08c878df94e6244dff2fea40b9b9f7a00e9f2ddd50a46e03f3be56750707526d36aad738a4ccde8b30178fa5544b4381f5b177f1dbf07575f98,0x189f70e903e52815760a51e52c81a0ee5a4b662bb941b2f5fe8f2275815f181983a1f992c7a5d11c7ef33a577aeb5174a993b91e38135ac1c9500534e05eb852d11c6d2b619d1814488aad45890c2,0x18f196daffcdece3ed6957041bb3a641d7911df44148e9a0a42a0e7fde7bdcd6df84041faad43e4d282d6a2f5a6c0da3772636187ce99b5f1a64d77a0df077ebc0b7c1add68b6a5c553d6fae1f4407b,0xc7a9988b3e0e56ade69e7ae555a9f9db619112da8db0de4fc532fb30c204defda01c8ed836e71e9454116d21a29d4e72706ecf4df8f89b1fdd4564da8d445e1f7dae6f6f955f480caaddc770829476b9,0xc15012a93b62938986ce0fa8373f64013a52d2d7fcdec6156a61c1d81b2162e95290ecb9a2ce0eb5cf6cc69aeeb75eb1906a5b59c51dd82b01d2490b0e071c85ccf985cc2a2d9e5f20e7db84f7003d2f1e,0x551674d73c69c84f395fa68dbae49e3c7cfc9190ff364fa7e509c38366fb3fe7705bbbe376bc835a763730f4afac831f3d88193cb56bcb27758c46179b1c3b59fbfedc1cca31ca83d43057b70b837b8944a2,0x4b39ae8010d1b9dded1de8ff79f30d1a48af30c2e227ac27cc3a11d5416fb25d786904e2c279291bafa08a5265f57185893fe6a172a4d4f6796858e4e74425dddfcd8d3f81e395acaaba5cfc231cf61b174f11,0x26b41aa8532798494c0ceda53ce8ceebfb187a063ea828a9dc0787d140765f636781237ab2aef71181063543646c45f9b6c83c617d35407f9bcf4e3d9116ad3483d834c42943a39288bef8eede49cd39424c444b,0x2645bc01fd0ee8b2ee183fea1aecd2f14394d3ec6732dd8a6e8069eb171481af42ab197d534ce6f259d758b2272ec622c23b6250c67559c5c2c115c67095c4d85fe9efa335ca8bd743a8374f1875b524ed556e86e8,0x15a8bd4f67fb1ed47b13a70521e50930bfa324a05400f54fa3d4bd3fa0316f7ccfcf4b91b4e748fb426eee9b8f3ed2b13f50491602a3ac1e28dca0ce318f350df9b78d69b21bcea6ee09964e305b5b9c177fb31ed5f6,0xe4ac8fc8f781440b726617be5fe8dd49d473faa74dc174f2f956f6219e3193fa248eef3622116fa81efe6bdc960de880075db6d4ace7ab1997afcd105c215460d9830e9927ae5aee2271dfe3e393e2a9918ca73b30b51,0xad16178eb8111fe16d110700611b0af3ab428ced01211c0db3fb80725bbe9edfe363b77b7e5971847038482e7f4bece41c0df9c1fa73f13dcb1d05be8185592a87bc18534b1f9904237f3d0cfb1a657084ef8045ebcbe03,0x83995e08eca2086aaa1afe27006c3c558d98ea40fc402f229be3cb53fee98c4962bedd555e69ef091bfbda70de69e4e132738fec0f937308d554f4db9b79ee6977bd23ce9bdd01fba9988b570eabee733378b69e5c6104542,0x4484249cef77ba29b1bee053fc4dd1bd53747b37e74bbcba5175ddf4e53b2a883a061abfb707bcddef3e15b01bcfb99e31be85bada338b634e502050311f82912ae25decba0580bc7eea2419f02e62887698f5866639d5b03e4,0x3326dae4c9f24062dc02d7938519ec12968908f8bb57048145591a112a1a983cf8effd83916f49616e831cd03497dc4241adf6e7839015d2377ee6c393126daf7f3ce5460244623a4b06b261affa8fe5ebc9a4f2331854a399c63,0x2891ce0d010762a46b2ced44bb3eab21307c2b67334f545fbcb3d436595925894a79115bad89372a0baaf6ce26e631b1d65693f26552e4b2507222b37b5981ad7343a580ce34a76c24ad37930b9808ab628357135f51b688fd55b4e,0x10877cb66c3c2f87dbccf54e361cdf4b29b6c7ec7b4f80e863fc241cd4b943cb811556fe8f766eba81f946d37d853381d5988017725ad0bc840910c5ea8e5a1724f89676539b5b974ea19bf0f9971f54fd40a292cbc52966c17dbece6,0xf912d138fca1b0332c1b6f7e6b17e700d3a21f52e602cc2613eaec4bbabade783be7a664c29d365e6cf3fa23ec4b43c3ed30b9f2d523f7f3b94a18d34eb3929abed6c69cb918baf00d3d677b81483c1ed54e76762162a9e1ff42cf80ad,0xc3c45b0b16b0962cccf68461af5fe661f8050db48a01a7dad0a6d54751ef92127e34faa41c925aad51af9ae5bc9ba844161c60cf1919c9dd99ea06a528d4307f117ef908a9f4d6e861dcaab64c881befc34603437273f237398fbb8cf859,0x940244529680abb0e465405a412d21a009dfa1b0512b8e9f15e6caae497c8b6d688840a6a4bc8d666bd52ced572f5594863057bf36346b90bb79e1b958a9384c35331563a3ac222834e1b5e1ca96a0a337223463b22446a84eee217caf7d27,0x6442694dd7a0e3228154a19c0a68c1b25bd3a20a0a289b3bd432b42df801dd6eb8945ea4efad139b5daf36862e7c6dbfbb97a262a51819ad2c11ea7d1624367c087350dcdcb99541a6465be5d06bdd44e3be04c522a90a94788e218847ce0057,0x44b0ab7db1e9162d8d215577486d92cd34b889d3cd17c93407d371890ac8ff651017ce366b11b7630b95b6c8c6f55ee2e9bf6fbb45217f4de9b080ee8703785a51f939bc75ce84c9123a5e16973674b5b3e71917e5c06a1d1b7f35d533fb6d43df,0x2a4f1e93485ed28ec280fd76d3381e8929c10c2e93a27f78df0317ef657a1a17daa3b37bfb8260bbfe4871f97cb3e74edd64dabe0a723ff8c22bddb4c2962e0e7ba221b00be1429931c97ba27a6e5abf70aa023083b52399993ca731eb888cc4df11,0x167c48ece71021d6d9b24e31926a40b553858fbe644bf5597353f42d92c51293fb2cb4afef81739fc2c252d480d5b99d217397d0d5833ecada7cbaed4ed6796eedcb5c51a9fb76e66f696c0cbeb5b2e310d783e0da1c3fe3e87bb4b6e51b0dafa200f0,0x12e4fa323ed1c7ab63ebcf26cb5ff353ec46670c94c2cda359cba4ddcfc111a0c337b41c90950b140b1d2e4f2e2deea790bb11416cc717469fc79ec4bbd2360cfb4e1c93269819b693453a2c33a518588f5497eae5c9020b28e7ca707d4b12991d5158fb,0xa6e7dd6c5d9a406daa22eeaed029bed078ae6e41a1937e15452a4054511adb6013304d03f5e4f62ed810a156baeb8b5748634d44617c7a276b555e8cb5309893e19703e380a2483ca406ec15a09a356bf64e5edf1351d503f34ac04f419b491973bf1bcdf,0x88869e3d30bb427532951495eafa6997857f5ceebaad843f15e57062c6b332d4d9bd03688c2ffae7ccf5bd75457d256681cc8d4d1cf47115aa76a54bf17d3b52c8a42d58187a74f5684eb350e1c01057eb946cd14cafde431932ecbd3399010a4afaed3d326,0x55d8007b1b1b6ee06133b05f18026b057c1b024b055fb2d1ea9c1425dd9bc7498e9e3575b515a79697a6cbaee9acb374b1701c763d8f68f92a04f61b9f4f31d60596f954ef6444c4bc94bc3f97069db33a402ed8100882b861ae8f3e956270979a6fc6e7a83f2,0x3ed022b09c5ee87570bbb4eb5623e50029eb334f927042f3bd5aaf76118f7224ba5dec96662b2a7d6b89d55f1f199c3e6ed03e5a558c8d3a7fb91c7baf2dceccb1db5fbd501f30bc9b94090d1985340a31d421e7db0bee912de8ece3a1e35b738d106aa60443abc,0x24a743abf1edb38d2bb7e8ea3b37e61b8ccc54e6b56df0a56455c0d646b38812cd8f5043c338c87784d2dab988ba45ef7d9a6b6e20855697d9302abe14cea7cb0755439202b7acc0a11eacec204153db84368d45cd77d7ce0c2633ec495f1e5d7b18ef4087d7ca4e8,0x1e96e4d997e66afd5bdc950c2befca5d3b1a5af7c6d66f33083a6747c779f6f1ec27db37e939a4eaa632abe7d2a59e697c89c10e1ce0d982f96bd783ffe9297b6a77d74f67946b98266e77fdeffae65090d0afbbdaefa74d37e8272c65c9224737c61612cf53259614c,0x140e8f98033ad8c87ac4ad173ba167425fb154727ff3f4160780893fc407a7aa20dd2eca6c863f1d77ce34655e889de4527197a1bb0c676940781c1506e67599520eb01c9a18b3e776f118adc3ca0488730482c0add70d5d435ed0e9519c536214f1dd7ec2e4558cdbb29,0xd59ae6db4880475f21e646323578557d4b3d81aaa747c5c805050b448613cc41636f8d4ccf3f571efdbe8c1820af4a8902206277f138d8e79b105ea986d757ff75be7728712fed6201210f3bf42fe78c8ee53e9ace7d6ca0b8b700ae13fb01b01750fcacff4b23012731c0,0x80e67f51cf79f82704fd8c07d881a9a107646f44e93310953b58439920d56854c9c8eb1c1a1fa9e5e845e52140576c9c396ebf415d9fc007025025e8e878ea86dde1ccd2bd16f7b43c297512bfe43b7bf5de31ef6c55567f91347319058a1f8873d8508aed142f10f1dbfda3,0x6072c4163019ef69d9750e9f7cfb079a140d712d7779e2cbcac845cba0a6d60f637a8adbad0c3b6f4d2b5169c44886a546f4f93a9dcb0ed81182a9b754f7c572d8ce31ff3ba4ef74c213452fb056a113a053a934a5daa11d8b0a13f12c2437c472fba4b090a5d67c52da6db54f,0x29b4ae5a174bc3b523705bf0b52457cab95329d9652ab24d4b71cb81d7681bb068cc5c7af85236e9f14175b321ace01ff569f7a53ec6c3cad50246722db0cb9e0539619f39758c5de8496694f5a3221fcce9c236a3c78cab946f68b4c820ca8b31f744d7531caf85f07c0238e9fc,0x30019517846ff22158cf3bb15f80625e6d39cec6a85853f1375376cffb63c6f3e7bec5da5e339a0596118fff2e534b9ac811d27f724703e9ee40e747b3eb7ee767173e96e2922cf93dc7d2944f193b2c68b8629cf57a39555f6cb9cf5abb685cfc6d62816a3b2aaa2178d7c1662ff9,0x133fd0d46a92a80d1b9d5b6caf7eaa3d8de0ef2d76ca24de585ca9268e4376247e1954774c140d7a8838717ef31ac167333d39f2888aaa419f9a6ccc5eba46f200e73e9e4d1d53e04fdd44dccf9c0b15d04dd8e920b36dc8f8523153f536a4c3ad4c0910f8f0ac2d0ddf93cbbb35ac77,0xf84b74d7d93fee6bdb290d14bce363899db625d3e0b57ae315e7de4fe23c2be7e6efb528f385003e7c38bdc60adf5170c19dff2b2fd21d5d616157c64abf2b18914d6f6221dd47dff6ab3516371cc145b2747a9090df4038f8e2ad65bcac71af2e3e19d755c2ce8abcab212fbfb7fd10b,0xa97e0ee136416b2d8a9c982757a0c0308d588569054c39b867f07d1778e6751d7ca0d7d195aa50b912392fc63420b09b8e04a436ba2c0a1dbee1388773f920e03f054b78b63ceb5875dbf38a60c34a4c73aa9b31e86e8901036ae411ad524b7a8174ab0f9b6e71b4323aa3530de57c77066,0x670fa4d1184888f797e8be2f3ec4a6bef36bcaa482cccd89413a0d6899f211bde2261bc1c14be2cfeb93a04e4b079806a144c1df66ac9e55af50a4d989992a5b30e05bfbd663bc24c4c1ea3c9b5832ceda58d2dfcfa03bb990efe5da687eeb2d1d0e647c567f3d25df11e603a03ebe720433d,0x45e8c64a36cbe37fcc2aec6b18a7b5a13a67b635e8214bfcf146eccacf85075364eba103ae9b530eae0324500086186b4d6494aedb507789ca9eb7a61ec4eb0ec566083ee3482e286312f200cb8650e9963b282923504e0d92e73cf6f66ea322ee5355ae0299915ea5945a3971a17b75e12f1fb,0x43fb40baa52eacabcf6e3ebaae073fb4795422a9c2cb23245288d62b9682ed7e2da06c7299a94ffbb87a6b047ba15d5113bb6645dca2ee6e17635ab643438c5a7d9b7fdb25120218d2aa5a261ed173d3e41b50b3b9a096f3003773da6bb5a599933f6b5e72d4b2db4faccc10447a9f16e4eb10e33,0x33e16836413c5b1647a8b213f221a243f89b67eda1481c1461db9dd466f3154ce542943234d73b2ab36b8db50b8dad815088cf0e1ca921bed56964bd10994d059c8a1285ddea8e2c3ec0444412e871471006db4d46609f231f0c0cd5890b2aa916cb3fbb31844000d8c6d66bcaf84b895e150d0cef9,0x134819e080983ae5f934b38feb71b15ef74f1befc9a64782efacc3cbe38fe211ffe797ecc32955b8c978eee7352fda3b837691e06d542fc7eb4a2390f8e9d89474f2c6be65b625e7c7816d756d2a9e6c3f4777d357370e182980c9030c4d421f2beefaac2eef496a8dd9bc413d8504b474602006ca77f,0x16eaa835e913026ba0d5b29dadd3c065b7b9d537a96a2f3186944badf41071c6621bdb3d419d1b6c08368d0d94efd7c1c9baac3605d7ec6803d90dca990669fc52b93ce39953d7339c36a9f321096ce899841c233d865326743f18fb58cc04ebc51f038cfcf2de9f6f5449e1ef338326ff98836cacc6f37,0xd61e4b0ac117b7fafd4c83e0ad34a7be1fd0a61cbab62027cd65d897730f19417d05f028d17a3eb6c538b638b3d0b15e985f520a741c2c7bd0fcf485749f4b9cc8c77fd7868714544fada9505440381a583e944705f9d02fa43058f69b0687482eecfb3d03dd8675468cc64f857d6f08c6c0280ca303d63e,0x7c3ce24bad7c2a0135c8809a0da51339a4d7f47a0f27038336ad7dd2406d1cccb091c426908b3430a8363fa5fdb4d77448dc3ee3ebecf65aa36a8c7b310ebf16fad846114e1e5b66d3d77b1f6bcbe8a810ef632229dc6463956b677d64ef2e2966a69f3d8ae98c3623df384922887ae36662c1fb279f9c5fb5,0x5252e4db895a819ab0832398d9d45dec351b7e970ea415a43a642ce21aff282dda2963c4bc06849682981063b670b24965090d1cb78944e9a13684ae589da3b5a1ceee8bbb08d85b4939c253c2da7149ea2bd39dc668f814b5996533b67c0ab347051310ebf19ce07e3b315da63d85570f31850138587d10f457,0x458e6eb77ffc26f714b78bd48169514437e0a3ac3fc0facf31327b276384bfecaea9bbcfd7f02585e974695e9191bf743042985c4a2cb3dac9bc334ef7fc7a13ededb38a97eb4261350702e0a036f147ea8e86138b53d15502b9a8acdd478c38c5b2b51f49177f0cbfed50f25f9ca94d4cf538657e388af3f74a22,0x3341c71dff9907c2a8cf1f9de33676ffadb4fd0287d28b5313278358b9f72e7ee4da1676347816b26aa2ad2ddc6d9fb0c42ec83149a1fa4270aace2a9ee27e14e368f8b82a30e4fa910fefc94be0792bf5e2cd6e702d76ac47ae3a85b58c38054ea6dd7310cf811075937f9d747a44c594831eadef6b2c88136ca8c0,0x145c36a6689e224fdf5db5a507de051af45ca5996385efccc65e60272f2889425f2310acb5785eb27619419310c894efc8b61adf43dbd8ea5db1a31c767c759d47060b63198a2d8f5f784f39fec1ae0c3833b04ef6294a6a7c3b0e387c4b5674c86f856fabc60d1b17ec8a9517bcb1e6941ccd5f30bc2c2c5ab29a89d6,0x18f21ae4310fb2e20a36b07ac8a2cea6128ee09d69c48b04a95586ab0a7cf645c33cdd39a30455427d726b92d8963ba1e211ed5596dfd27903b9902bf3da697a8e68533f23b6f4ee22f0450189e40287ba940966f1da597c5fa4bead1402d89f29e0d7282808e2c34e7e806cd2932508c396444dae31bf9c6b60f286c127,0xd184aac7a25d82af5cabe05c28c7b0f0db56ffd4f29a2b68a6e3f31790871fd97ecd3020420a98e3cc2db65a00afa47886c11dcc1d4710c840c88f1684429448166baeec0302e186d087e5f2d97e8cc4df8c076270cc7768d27bc54288881ca72f5fc7812334da15147e66b91795a9005e742715106db3716a5ba4b090f77,0x8b0a3bce900083685e09796103b17d14c5283beec9fa4548348d2cd1bab3189c2da385d5ca42ffa7a124a51493aac6779f0cbb7df6df8676728d1f5f672c816574325ea0b333acbf99461c186430e4c93d613632c57496c79ba8634e044af9f6325fd4951cbe4941bad427628c6d98f5f905fd8d1f9d55675547f152451bfa0,0x704584ceb536d9f820b2b9f51223ab20a1f393bd52e8ec529297ef861928b96c045f638228ce9930165f8dcaf823087df46b5196c83dc092a7f3516b6f9768c43d8ad26ff383e031b7082991a690448ab1898cfec9b5bdfef3bbcca7913edadb67549a019f92eeabf072f5c3ccf334a43180f1619a398c0f8dab2588c7c6be4ba,0x4d3c27a8425e8875d527e6f43a1e05b4982a84a773b82f1333262db269525f2da1eb56bce4d7eec0dfe802d74aa6332d08ee2422aa80380a089a4ca6d5658c3364485748987b60763b64665bf7a0e6840461506a241b123be7ce153f18c3842804482d706e9e2063d44cb65d049f57b0bc88b6cdff1d09538f58bf3009a5ac5b822,0x2d5b20bee87d3d631ec2bcb830897bb3606fa5fcf7db7919905e6a1d5bb490088040365da6ff20892ec22d61693899aa4c2801a72282ed747188ea6a6ed0d3376db3ff05913c86386f054e0010eba98fdb9a936fa4edba63f7d92c27a5b65ec230867ae3a70893e9ac1e34e1afae55feac0c10bcea246f6d0a0246397c98037dc872f,0x14072b6e107803c68237c7db7b832a2ff30b7c008ac5ab47e7937f42d0962f0789e0f86892840e3260b83ff8df3b2dc9d80d8dca750a1ce7fb8031bef692cc691a93e0c487d4944c7716ab8067b9217f718e9c2b16dfa4c4ee062b1ad01f23585a3ee890acef7940420c3d814a4cac4391be532cad9a9a1857b92885dc29b26b931b4af,0x15c54656c374a1679177d900065f23facba022b18441e957172580cee44e4ff167ef3bd961f3848984c224a67647b3b0728642157a69321a69df0879574ee87d33b4dcbd52d36fb1c92234200f8e3e1ce73f0dca43c1a27eec3164a5b7fc62ee8885c3349307417974282714d0bafb4a9010a28ba9a328e2d696a9abe04570395859a603a,0xb1d2322fff266167c6fafe3f2d8d68aeb4894b14d6f8e28a4bdaf97153d83c1b548239aa32548fcdcce46dfd5bab2d59f08bc5aee9e094dcb8d08e8c3aa13264b13685b107c505878d5c2a71777acfdd0b9e4e5f8ab0e5a50d2a2185a14f0b6cb8c78ffa9dcb6525bd732da0abbe60b4938843ebe79efec4e133c974234b8c49a1d542c53c,0x9d89f322af1197b6f5ea0667f2ca5879331ee363d06b089cec771c445c5a85f957deb19ab78ed41cbd88847ac77903b524a1d3035260e9cfe01d665cd4d969408363a6e0eec0b126f5f07b50fb292a54f67173cfe14bd5c4f06c44da291c29f75910b9c56ecdf788b7e100ef97578c6cb13e85906afd507756b2b358def70af510d300d89905,0x7eb2d21e62e37a1fd8bf5774714e05642c2b4082e511e10504984978635d0d455a4a8b54f11f9cc3c73ab3d42382063bcbb0ef5bf870cb81e23dac739fbd8ba786c2d4ead29faf115358eeb637836de36edb300bb18fd6421abe47d1008d8822239b38078e06642b8bc2d9e2b3c1bfe069cef0db6fa1e083cccd9b0faeda536383682b94304a20,0x526a1f454b04af8444746c39ca6b432920d1d61cb0641d8c83f991314d0e43440b2cd59f96e3241c3e35779822ea1d23923a4e7dc2d21d002adaae16001c70f27b509c1abc243e6c0274ac9c644afb2a7eff74dee483c61817a478c829dc92572f6f5ac21011da14a157b6204cde1b4b2e9202233f4de49bb48f57d961ae322b684758a308c3159f,0x2d7f7e1ccdec252052088553a849c61c958f8eca6f1f554de0a3f1bd318991e8027a323f33b3354ea627a24c8d47c437615f6316e5a789c12c0eea5e835ae3cf71a750476539d32c6cecdf6666dec874781d2d9598f88ad7f676efa66881da111dcc43f0f879e72a72be833905d96cbf75a66a51fd04a49ed75b51d50f60e8cfdae36e1bf1e845c2c0,0x18a287f82af44fe70a73fd636773be7688443a8af33c054bcb470f0f1d9e06a9de1d70483db8d659fbf5a05c1e613ed19318995362bf2a094f4f979e9009b5d21ce78bdd5f661738129bcae46ee64e577315c10a24081479deb96f08ee558f7cb52620168c39f9d1f94ed3d7a0b134f7cfc6357fa1283feedd052f56a8e4ec442f49c448d73288207471,0x1077a6c2f700f5a9764ca6e7ab31419d1be5430764e87d0e0abad772ca9f75fea307d1038857541d02318789c9e689681627b256625828fd5000c918a347f603370ff257b1b90a9261c520fbd279ab9ebc1d08090c6164e6e7fb48505189ab9485cba7e9ba280beebb510e38a315cd7f1a25d17c98fa48b5bff0948764da3d2c5fce24db6ecc29d89cbd06,0xf3c18eb8090e1ca499b5d0e87b5f8b34ff9891ba8ff009b26aaceb819232c81b4a7eb369a972b9742e0696db87b30c37d1c4bbea54d452973cc269e258b617cf4befce97032f9dc7f7c6f449e5500bf3cc1f5f85cd68ed155bce3958cec83abe4f2fa503a26309cc34b6870bac1c3dc15bbe5aa99bb4ebf89f32f1b87bf48026a2cf9f7054a8e34e782d250,0x7f5ed9e9df49b67879106e8c44ad50cae552fd51926fc783d5db5d4fc7ab1e31a7759f5a0d6cedeac848f7e44127167021e39a8137a80146de0a7a94a449b09642a74fc4b3eb71afd6b0e99181e7f1ae07377ddab2f8648722deea4611569cdb5834c8d86d68bb31bd127fae574fb910967342950c1d8031590c48845151e9a990fbfa90a8849437aecef799b,0x5088ddbaaa3b2f76ce27763671c6857e1db783145a035385ea21dfc69e1f0f4438c0433775ab3ec2e3408cd1c545888c77d8ca1a4341a1cc29e3237fbcf868682c7b7503d129b2f74023d8c9ddd4ce2d914a694a53350fe2c339b84b3ba8209bc5e01e6f45b999a6eb1316b3bc188d6ac5ff42cba3e1077b1ed2c74b89ba4773d4cec3948aa1e0e37f326f548b9,0x348dd1c121d3043d90a52832b646096361163b262613d1422866097b96892ba745b73a98bfeea52614cf562c1ea56cac485e731e783d7721e0faacaf6452738634bf72269702c7c9f22bcf5904bd48ff7f73f560559cb879e8d7688b2a7b1e764398fc42509c06da93729937f18f82f042afae43eeb128352f7908908e3a048b3dd6a677fefba1a33f64961059d20,0x2834e9029f30adcc1193109c671828a49781cac600a107c888944c78b83e60b18e3d28f90290816bb7224cac898c2b4d0bf06ab20569e59f6d215eaca94f9151425e2291af797bb6663e2148fa823c78fb72536dcef4f41cd9ac2fceba4c8299cfb490440b70f32f4c9d4f8ad7c2994534576d7e83e0d47460d39acb035cddf167c5982dcbdfea3f9b08351cdf1bf9f,0x15b138b2392c4d0954b58bf20dc1f81ad98b27543af748bcd35a9d11ab72c5c071f2373ebb36343eef0344779ec170c1429521b77b739e594a3269751987f8e0ead6951466d85d5d7d7701bffa53ee9d2075a5c865a962d1d9ae7a64bc376c8c3e7d148fb15e6e1bca13a020faff54046dc7a0067be2ca83506d01cb60bb91b6bf23d46e0bda9a4a973206bd06aab5c0e,0x1a598e344ad649276dcd0c726d3d59ca4310eccc3c6aaf65474b43732d7fc723651273fb6c2dc41619afc520de603ef44e761984fff750c2af1851deb3e388d9098003e382e2030e91d2f063beec1e75bc5df823cf6d52e454bb13a194be54e1fab270f84cb4ac15e7dccc1c8176e52b70344524495cf4b5ff74fdd52e9c9c3ee21d8a3af98ab39f6a0418bb4f1a809d743,0xf6e2fa372e93158ce5295e0b1926af703127e7df1a9daf024f663f98a5d4dd02fc89295cc081889ab968cde496405729240b4e1f0f94815c2ad07adc0ef62b4a74439967502fe7b4b922d480b23d3c0a6300d4e219dd4edc4a486e888aae81b29167a3f9fb53a7522910a32621ab32192903d3e81af4cc1e9e1c6543d7fcddf4d35671cfb0fb2f02e810a120517cf148e78a,0x764a788b85afa0a5f9a05566a48b06dab22895af69a2f857eb770450fb45f10541fbdac64dac4479c7019c32fb31a75b70f191f8f5903087a026bee52e1ad6162100f3e43efb094b67c9f264aab1ca70f37407f4e91f9fde1588943ccd8cc1589ea56c48283e8b576c2c1fb97e6ce10fc140769180829131790f7399d1e28b3d62021c01b02c3361f787ff23267e951928331b,0x556e8dcaca85920281c6ea7cc77cb4164f3a24c1ad19489dfb592be56b1619a48997e695a74274eab061efc98e316ad712309b6a25305f3f474e6066654b50629bf58fa8fe94beabf5de74c2e8dfc5f4f650bcb34994fb7002ff2af4f3aafc8df9879f7bca44246534743cfbbe7f99e712d52f65da9d5162d2a77bdc728e002fe40d4ad4edcdeb07b90729bdf8e55c76081ccd39,0x46489b7798a8f64b2b38ea2feacbfcde216ff79dd6798581f95929e8509486c51241df7f2604e7f7a582c66557af9fedf9947f90caa73d80054568c1ba2324af0f2bc568052c37fc839d5188fdd87595fda3a612f7ef32dc330d1a7616901830687d643c40846d0bd32311bebf8e728935af3b8f3144edc086dcbeb34b4f414c2efe7763488640da189d902304887cce0f105fe47b,0x2cd3d24194d06e73810eb7ae841390056628ba45040b7faecdb7a32f05913a9de0407e48b56f4a2ea28cf0ed18c0d273c126f8e93e406a14dfa161d7fb83691cdc8cf271777b2d17a1029271452f45392f58d5c23b4bc22983bcc1432cb02e6814702404caaf4208c7eacd19dfe84fffd169eb5449a54da6c3a7b1a5160bd815b749d492174b607d86b878c6b32a9072aa5eedb0696e,0x21357c5ed7551f6ee9df1d47203ace9c9447d178b98651a08fb7cea96ace8ccca77cf967a9cd5b4ff552e3811b699a37abe98cc92b237dfc62befa7ffdedabdba584c56954e96c96d41f7ea0c26cae14a84cb7fcb04114d1cbcfd32229c9357b28bd9ae4b0046af36ada89a811e34c98a647c11a6b3402ec8d3fc9f3c4cdc8d3767049a8ec9e88b7530a5091b20b4879b0cc8829135f82,0x1543a3359d0240d4ccec834770ca27a25eafdcaaa937e0e6adcaf4ff33f419e0ca626a2cdd6a11ad962844b8f34a27d32434a3af05e4847ae492529726a1ee39cd0fcee5bbd958c997cc9485d14cc7b6913ec60ab7e0c1b54742abac5d907275b6b55c8caadd87a8ea93d55a6f558e18e1ca168994beded7f2889d137c9b204dd6215648535fdd7e11582dcaddd5ade2268ca55747c5aba9,0xed6ab79a00896277d1c11b1fdf53e1ee9038c821d2a4299fa477b0e98889a1f3bac2cd928ff443727c09c674d5d06a36df7015066b630fd5dfb9ba5385bf6ec4035006027953bc20f1c703a1f1abcc739ec9309d300dbefcf0328ef1f1e2eb7777c2de5ea05db2f9808f1941d948a3ac9b8a5e97006df9b9b8c6594644e71653d1875c7811ec63b94f48df226abee0805325909f939020381,0x80d3fe82fd7236552526c461567adc7a8097bacfc7f6ea1c70cb5a6fe43029a300f4c3f26aeec489c05866d0d4302a59840c8d465cc1ba81ee96d3e5358e5bb5aa255cdb391f37de72441a68b22ffe46f065ab68cdc1b9124d209d46b88f13935a341afd8c9df9fbb3c0434795b9e02eb87bed18cdd4d8febf85b7340bcaeff538dedeef4f592fea4d854b4e317150d73ae043ac6f2d0675f07,0x715a1f9d593e547a2bd7395e2aac1d66fbb28fca9188b640a66c3862a1843f21dc88f105653e4d6a7d824d6edf4544da02f0beb02eda682d211b34fee7d206716487746352650101771b5b280695635445df08db7a8def5c1fa4fd268bd9e846dea4147bcc6c56285e2fbbea80c39ddbacdf80428f2e06efdb5452681664afa6239d9cbb3c1e423ae6f04fbf03affa5d615ed44f50e7fd9e945f3,0x5d4e05856e76c0b396f52df00874e567f75a50eaae2811337c97aa99e2acaa1176dac87d7cc5155cf2bd9ee96989e89330121824df5d70dc798f78b9b0723988f9ce896cfd4cc4a4c3ea2e3e878756f5548a1a38c012d210c37759f1c69ea36c7b7c7834852121ddf3e3b382712fed31a7ddfe53be05b8a646e3a4781fb4b6ac8765122f7fc390351502ac401a5ef42ed3975c92ee22e0b640e995f,0x2080b18220b3cea49bc3434e049ae867bbaaaa783bbd4915738f59f628c82945b368dc75a10d431ab5ff51b3660c8899fca1aa9cb8552591ca1e37d23a805f21992f6f86385ab767f93665ee04654eba966b3c634fd855f753210a2aa0018d91f19c75c74e08424ef7894f4aa662f3c62bc80617b9c39ab01153e85f5e735824dce953c9d22e426af3b77f9a8ee4bf8c6e15858a56ab74ede4b034bfd,0x28fabaac2f165748115ce33fcd0c3ab4effb6732b5db5002ac89fed27a5cbc5043e2aed206c01383891891abf8db7fec3cbfafea242fcb1b685748ecb147d1307e141e8fdcad8af67519998601d5de30937e23a72c30a214054ec1a59413547877de041ae54fd26f1025abe8129ecb86ed73d355c236a196a13af20163153cd875cfd294cd78b6008bfbb8d088a23bf682145d9cee81ce49d3636b65481,0x1a9d7f4e72816f6c7d73b064b1c35a2bfdaf3a0313eedbb7afeee2cf6c5daea6c295eae32f4067b5836085e4271c8780fd52f6cfb98d7a350bbb37730a273bca4e266a5ab50805397739928ddde70744a3b702335fac6dd4c385254b29ed0396032877c7901d132f2a75109e12e30e0711ee0ea6c58f2a8f5af253d58cf0ff819fc5c1fda144a2509fd6c75a5e13b7ea8ccc343cd8e19258e7483efae24d8,0xf3ddd721cbfdb5e2b90d4311ed6b18082aab9c5324672bea819da6cee8e99e618389a7c37865a837d9d6da688ed87e8fc97cd4212c942b043d7000caa39d63295c9cf98ef0a0d77194674edce5de79c44a8bd55254f1d3f2f5ddb7202fd9c7af9df1d900b935db7a058b682701fc046a42786b2b6cdd65851e8f659efc56c9f2571cdfea70dbfcec324b8d515bb85684c9aeac9cc3e99af279ef14bc4479b8,0x81f6f35f69456467de5ca46250b7d9a7d3099c0035c391fd90913dc0e156fe3ccefb7b12864ae67cc4f29b34663d69686e0b170e46aa0ecb48dda8fb4dccdb07248a76f39573aac92377e0974e960459bd2b8fbc932ae058d6b254b53cc7dfbdc3e330c240c335e3a0571d983234880fb500f2bf24d43416a7b6dac50470fa4cb74c8e9679d2eec24279732d57c51341841323b7c7a3806796318e5ee5a72359,0x604ebc84f80cda310df4ddfb84b5533dd4f45dd8adcf9ec689a62d37f79b05930e024f2514ca56c3868361a27b9d100a16f55cfbf68550df0b298c51051fd4af582c6ecc546d36edee492c68da609d364b900d842d592b7190ba580c329248f5c9abd0dd76414d4343f72d5c646404e65602d937255c58995721ee566cd421a4cc9d3ca2efe1efc2461b77bd14738a77bde5f151e1af91c5409c93d26c6ecbc8f8,0x4bcde77014ef6e899bed316044ba64fae7f20a57d19f85784025649879f037a1199f249666b87a4b4860b909294b437f4314b98f785f8190965c323fa6e5306d3cbd370fd66518669a68d1eb19d2efc738c4212694dd41b0cc82376cda5a6f349b1200eaa51401ce62aac63a23fc91d60159d65bf2bbd83febbb224fa3b72b3b8e76eb7f739fd1ccd40ac95749bc2839c11f352da12757d9f4c051414cfce2f3571c,0x3bfa32f369bdf10e572b995e5cf91d2c161799401068f3c35e3e7dd8ba6f66ffd38ad54f86810dae96ba316a763bb43f5a6c98529a540420f5ca175dccdf6178249ab205440655deea21d17fffb6c918f0739c86ac0d05db813e2204c49934285493b12b03b20e1e4fad99932804b6822edc766d10fb7d66613f6c52042696f6923500a9fcab794d645a37e18ddb16126455282b385af83fc2a36b5c5b9c2367e86f36,0x24f6b8a07d84bed6668bd3fe2317d9e84c9039d46e68c8ac4208c0f814ab1fc4c7d94d45a8a65e187c17a312cbae8b7fc4e3ab6665584b614c0bcef3ecb34f161f72937ccd90fe3e26e4385222b74bc05e8723bbe67cfa17d10c06acb30d401c3857cf32ec71298f8a341d8dbf6059dd22c0b3a086f054f56fd970a1ce0c47e2309b3fe53df60a93ddf6adbb2455603f34b0305cb8c1930e78819115b6160173b7fed869,0x131cbd9c3d74116d1b953806fd90213e75ecc0e00a39f763bd1b86a97f8d03cad8415ddb8cc55c460c62978a3b209910dfda8f49a9f3daf616c30f26bb369a55f55b5370169170bc4526d4dcb9f9a8606145da401f06adbc43535353be4322281ef236843bb44ab673bea7f03114a9c1f8dbfcc7d06300a4a624c83688564249eedc61faef4ba50645c3223b1b70d5004dadb63d203038d6f19e05a4582ae420a96ac58071,0x12b9852e623b0e8195be68b3360b9a1b3401e6565c63d7a55d0d6e0c4a30a5838087a8294fb413e6f2929361b0e5701d17194c1b27cdd8b6f6c88e40479c24013851d702fcbe2c1fc2decee81ce5d3db0ff9fb680864849acffa0b64721b027aa6378f84fdc74bf8341d62f4b94ce64fb4c394a011227dd6d87b6dbe62dcc72891275154298451be67cc7e557ad70633c1517deb649202eb5d1b0856a615c487bf96c60b611a,0xa38b6fd959c6d01a6967a99da49778c1c5e86b0c029990c249d6d2c36e2578567ca272dc6ecbea96eb67d91243bdebb8ad16078cef2b87e8739fd27f30c8feb44ffe541253571c73d6fbe4a691ae59681ba9bde6fae7487f6cc45a9eff4f00e9ad214ce748e299b93d04f6319cae284151a18e4cca3524c0badbace2afb55cf8280a97bed8834dc593d1f60e72301505e66ae050eeec565b1cfb2481b75e01ca09dbb4121d4e3,0x582a96e92cab368bf5c12c6e6d2f43f6c5294158b4ec90007f865561e2190a2cb5006b31f5bb659ce7fb6ae4ad60edf5d38dba74f0644c0dc3c740d47ca116ac0008b0d41e1f5bde4b879bbb8a53b59bebdf374a2bce960132e7db1921211578a3ade177f30fb7b4646e1c2c6e7a6cf975134171a6d977c76bc3860281d8ac09d0037bde47ecb80540d65026933697f5f3d655d7a46f80143200755f2f1fc8030397671dfc1ba6f,0x42fe0fe7af59165eb40eb17ad91ed37128414ea8246238cb2bb07bfda542e95919bcc011d4d8253e1baa3dea5e61635e089ec9409a72864d36e1809fdf9a7bdad64b15be76fb316358acaccac6299ea3d664aa3e9933c7d20305bbfc13c68f2f915486c42e86ab36baabc50bc263c42235bf05dad5233f47425cfadaf31293bcb1630639643217a7ba58da8a7c0c708507c29f2e74efa3caa903e2d9009de477e48e9b94eeb532d87,0x28db4260ef06f96de94684dc6aae9b0a36261d2c87fab97413882beb95e7c635dc42c6e453082a403a1c3ca0c9ca3428dd3c59e054b6b4744afee0989f53b1cbd3da7398fa129959cb2ad602dac7dd83c69e9bc8001a241535707c4c1458e607e53fbffdda5245d9bdb23f7dd7777e258ef607509f33d1a327ed01619510c1ca20105b9f9c628e76a1dcb6b4a6ccd2184b9b32d75b0cf315edcb45ef45ac1271f3ceb69c457b984eb8d,0x1c2555d8c6b099704287284cfa1adb9326f35b24a771bcab7cb652ac16b05533e7ff80f39a9c6e80158d18e528149cdb1936b88442f8243bf6f5af7edc207433413b324d30c76e7dfc14a3e47f3dd5123bc120d255aa0a0945af6666da89580ad13ff926e65b82ba02f86b7566089f82d70ade719bc759a36046e742f5ddf447c8518d48cbe7a319774612661f74dde456ad9695422e7c91c091698277a974c5199cb9e70779cae93c1a9,0x1edc39a251fe04da7711e48b740324178d674e64f7a2bf7306531691d0d01da6cdb90b6f7cf5bfa1aee75fe674df472e10d3d421f6969a5924fe308fcd63bc79bfb0275a575c6d43381749e6c4b2014615b42e688476687558e7f823b92ac0e3c88e9b05abf20a1a1f147123f765f82f017e60fd8b1f5bb2478d839bf66a4f3becead58324894d52d84a9c4aac9c3f4044b2298ab72e9cbced004ede7d08e5db87cd1f22cec3d582899c291,0xbd7281117effde56125183e9bb6b542076f4b18e7802311b903b492a471aab94a0933cae1de6f41dd3a20f7477de624822b448f3dcee5c6ca0c02b84fdfe42c37b9b7eb0f34cbd6876f90a9083113a355adb8672908158d0fa47f33d3cea873e9e8aced5bc5137110d86aa6874b66c0e4a38f46909dd83c01d9263941d7fcf479a64cacd2d063e557fb2d7d9b519c4eb327ddbb18c4ab7c7e61ca97523d0a7918bc0862268445abdc1e4ed55,0xb9b4a67ac3fab88b255671d912a6535a7f91459f5a11a15a5ebb244a54ab2b7e3366fffa624403f73d0e5a9ccf8f4fc2c1693de3e166ec9210c65b5c8f0de176603d2b91f5f394bd115bec9d5a2301c94a1981215cb8f5687b87c9e8f18e2f6a8421270783570c89aa86c77dc70289b590ff91064f0f3d2b5982952b2922dd3b9ec6bfe160429f8e875086b0c67156c734afe2cc46ea91f03845cffac39a970890ba81346bbd03cd0c80d62826,0x9a36e3ced0d33fcd900a7d5dbb9c5d2951c5f30ff3c47dd0c3780c2b92c10826fca9770e54a5fb284de9fe578f329a9e145abda575a528babcd5d108d69032869897634549da01ccd4ad9e969d982d6792b38c74db85d000d5652d5c2720d802f691476df83715c27719ecdc626f807b2bcc9db704320381a31f82f1243f2c10dc71a654ce2703f9dbdfc7b4a256c62e4080b22a3f2b1cbd2acc7b413bc5c7787f89afc10f6d7ceb506cf747dbcd,0x51b5a2aae5c9af6e7e0a0175176c4c9a364500461be5eaf761e61bdcc524695c5b45138b97e792b99212f611cff8a8aabd347550f4729813df1221244a335e63ae13a6b7bffffb434aa7d07743df0d1ce91e4bdd69c1b9176d26b4543d5c3dbe5af2475ddfad3e71aafd1c20d2b82b33c639a6f307ed1d8eb96cff8982f1e5a217a205b42a92cbc9684a2bedee5b03e8d6dcbc8385fe1a664a251f78b517603ee30c04bd9e762bdab31d585fe20c34,0x3a14710b09c2f40ffbc448dfa7837221e6c6e25e79c90064c4dc7c2aa3b4aa5221a7668d020639a9e894dffebd70b8cf6c624f0f715f04be2e10416ebaf6c9d1cbac43b5867f3338d4db2fd1394e03907c3f0a3d645bf69dab7196718ab51f05638f606ca1618665d893c1ab62593c284985a5c1abbc8fc4368c43df2eb9a19a16e40297f04256d82307a8944fac4bb0517149712fcf5b65c86f62481cce64e7894c3657d0d6781cc706f16cffbf00b1,0x1ea45c75b599dfeea93656e8bb3074095610c1e7f369776d6e2285b29e27c5e6400aa62801a4f3df55c53f170a4314b8ebca63fbac20c83489a9a67f0ad67e43b8b1802f8e71343b93ed2d8f2d95d78af7cf36503fc604937e09480da94ae431ef590dfb9a14d7e5860e7bd95628e0d2c7bdc2cae3d024a3d47abe5d7b1e4bf48b5ca51cd576e89eb3085950fef4c5a5f1b2f80453368b5062c72e76e6594b4084b3ca3a7bc72d976ed560cc0f385a2b0a,0x1917b3c48be0ad23c9b5c7303e8f11bb889cf466adbc7202bb1493e3a9f7e3fb7bafca6b2fb370dadcf3e4867ca2b51862d5051d7a1a083fc6a5228936c2694edeb7271d138781adf8cc828a0ed6da239f4daf9d2376840814f31d8fc9a2cfd40b076304dd6fdbece27d8c97fb9fe9a975866d26c82ec13b44b253f5c5839b45d3d52d73c32e42d094f832387b0f9ea173bf5e19e918a7d7c56c70dcbf88710926732f7126cb2d14a86a0b308dd9f5f14a49,0xd028ada3692a0b433b78ae0261b9f62fb7dabe4a6a3d8d9f79ecd14333ef28acb2ce5f55ce199ae89aa42f3ddfc4b58143e206c43821251c9414530f8962ca2a2d3d5160cc3a04317fc62cdb1c36d23c767d135495bddbe60481fddbbca08633beaf4e4d500c4b27ed966345f85cc0df654d419f5a0840960b558e884d67ab558ca0c0fbf183e3a033782ad53ec44fd733547ff5c1f71da670eb3a28c762083c6286b25bf92189cf514646afd24d440343094,0x924508c3e45e7994fd24996bf1ca7a291ef24da36d2241746f9a3d7bcecf8435c306b96632c639b2b271e00455ac14856131e93a63e05e78d9d8c6cbc86512662cb60277a294ae6b6fa94a13664c23768ff14f4a8c0ddb83b44c1354dca66cd1e2c0ccef04527fca79494c85fa521b2273ea03d4dbced06797e73e40b693622f966e5de78c2146d6f1adea6d24e8313f808341cee90a711d0aea7588fe63001effeb016b0481da552ae6171eef106b801c87d14,0x91d5ce776e68e80c826a4088fb3598fa3f16c10569e19c256170ee684f2e6dcdd42f60cd6ec43f81dff7e906eeb653c428b5e22b2b0baa7e016640003a98d284b2f9aa4d1fc9df198b4bde743ac456b4990579b86b78f8e39b5a8a49c65739502b8cc4b84278446f2d89735fe0bb5b47930af0a11a1829a0f4e36231358a352bb538c65614d6989edcf5ba43478a7c7ee9819553c51018b90c4aeff5865fa1033d833b6b69dac305c31d178ab41a91629b1f7fc8e,0x4dcba24dddf213d66666ea167cea8f273e894108491b66114e3d48a6dca79962d3c2dd72a1adb4e70edf7b0d93d46c50846cdfe950a181d32f2528b16ee332e041a4fc1055585e8f51be0d8685b20af0f19482173afa6ca9ea1cfdc1f7ce110dbff255745c145697ea00f9e4d76748ec73edd8a9c70795b46d0218d7feaf338f8bd0a4b51462d60dc839cfd250372da379311f18db6fa462b36c252a38ff979b9e69c020e6a8b67c671d1499821b4f4ce3abcf7011d,0x30e385c2b8cd73423157870c4d9f594ad671dcc529176c3227c8ba03154b6f98d81ba9f2f1aa73649c8f915d03cb9b3a0bd9672d8d64d2ccb12a1f685463506c78fd55674c066e084484d1b20027c42abcaa826340492ffd1df91641c9ba67aa39467815f9122b7f7469ac094a3018e160b0b0041f684c18d3b6f17cbf09b8fcf6ba4fd7cc9722f690cd009582729e5e0639505ff3b8aaa17b3f6fe781674fb0d0f3a047d13a3ef9376eeab749f26451a820b996629b2,0x266d7353aa63730943c90ed05a884c0048ebb6853fe76ccff4af149192c1d7e201c6557c10a34b2fe4702eb101e9f8ed3cb229640968e7dd41104a52d48b56e9bb9cb14ae4e87a85f4a086f84b30b966962bbb34b1f2cd707e747657d658209f04d37cad96d2f5dc09b0298e7024e1365b0d35360708e3a9db87b38e155aecd69f3528a53a57ab7c56bfdad99d50c8f012ed43b4748d98984f55fe71d09f8079968a34984cd4729d716bf96c7928877590d0843ad0cc35b,0x201b7e0552150b2a7be7c2047420de2a5539dd31c36727475ccac9414092e429751676df502fca1b35098d1fb458f1020700c464c5aa8a149f41a6ec2c3ab3b14ef88d1838925ffa0e9928a5da43e19c37a0eb7b82a1e4b05729cfe4f6aa490e86561d93a2b63214a8882e6b95397bfe485ba5f764b405d5c3a3b4c3fd4df97b6f83c872d6bb0b4edb50e2d532ef320c9a23e7bd2787ae86e8b545aa0e8a26ffde63d10c75b3f3e651c59e19418dcb5b2dc1d64493039fd5e,0x12e9a965526b9eff36bc057a48097ab2a41ca14facec34a511249046f29d8ff32a7afc45316b9335010c48b0bb2db43b51a0f177285f0bbfffc8929fb77f11864c9395ead0e059c104af5ee7d8fd11f0476b2d7f01572a1bff524502b91479f0ed9aacfd847708cabfeb01447987f1932353677ad13cf49ccb4add848636d3e0d841be415c7431802adf764c92dd1dde807a316bfb44a549a704414ce6d95edb6162d96b379915fc8dcac56bdbf5a83fe6d5b97a9e36b6f4e58]
set_option maxRecDepth 10000 in
def upperCodes0 : List Nat := [1,29757,5177545,5207819,1786342295,154963892093,53619293006300,13806662034202644,0x77b57c85f7e3d6122,0x50e4f300c04a39db7f6,0x29a2e3a9f152788cf97ee,0xedfcd793b1c1249725627c,0x94e47b84b615450b54fad0a,0x105f96a4ca6f9e99b89a6a752e9,0xb668015532c728a256049128b417,0x39b2a269d3a1a01d9434cfb54d1773,0x46540084a78a55836dcb7b39a1c4bb8f,0xa9a7e87682ff49e08b7f41249fad45e00,0x5a0752bad904725ea97153e518429ca5bca,0xa25bb00764449d79803ea7a788944ce5fb059,0x1149c35638650ee0245cc832b8af0ebf0dacc5b5,0x5a8e6be4175fbe0cbb652e21beb3413e1424cc546,0x7dee7f3c6384682fd502980049f644746c05addb338,0xe9202ed36723992b77ae29f9344b95198ebe8576e7ef,0x2d38c0f48d805b1ff393c3638be554b05ccad7b8981d9e1,0x883152dd089ca1b97b8e82be7234984de0da9c16d198f22c,0x80aa744391b3aee5dd749f8d2f6ac1c2578e794330bafad5f6,0x380da6d6317a93345856954730da4f0a4ae8dbd6ed30ad47dbfe,0x5067647acb833f8014bbee7b4b99b0de4c14eb6dff64702ba30936,0x36e6cb4a7450125aeee2b9ae8cb31a6b83966afce25b36085fbf872,0x88cd65c3abb5ff733ed2f95516875dd73a093daad4ca9ab9d7e22338d,0x1a58460955a93e3dbe573735090fa537cb8bd4064ef696af26d566196c94,0xd134517aab739b53d8827e9eb5c031d92fc4c3b73f5467f1de85ef1f200a0,0xc0e8b6904974e1074aa4d432e6d37c0672343de27523ef5df0723b65bc17344,0x57919ad3b642e87448a5283cf25ed69af507f3424b5bd43983b10658d5786ecf1,0x1c0a4dc31991c04c7efc937c09c912c7270a9415804389358da181c62cb647b11a3,0x6084065e02bfb5d7fd877729b43498890818b0017b9106e10c0ac221a34226b45d571,0xdd08cbfdf505ffc8e3df9ca05bb66047efc8694253ae01871ec7d9457e4fd42b032ce3,0x2c69341255a7bafc71ce584a9070288747899a996aa309afa3fe36d93329ed63131f1925e,0x20df89e1771ba7684ae1af03a537874f6430dec439bf51e22167aef1d4861fdc102aa3c0660,0x9f22869ce65ef22a9a6a883a1fb4492923d80c526dcfba574f24d9dccdd813c9d50e7c2e29be,0x7e8e44b24cc0c1d4b3cb256ebf99f2d63d5074457db3b1d194444d807eb1456f1a6dbec5ee1e64,0x6e7d32dc3773015fe238cfb6b662348d56a632e34d81a7c0f2c63e657584d5a2b8e0ec1d8e9e7097,0x6b4607a7eae883b72f1d41d62d90daf4b58d4dccdeb27c7dcac108de14bad7015232c79bea15ef22c0,0x1122ac06f8ba954000eb2efe13c5cca9ab70c0e37f4c31526e09a3e33b827e47dd0c498ad8d6a8681382,0x2a9ee3142b86eba2f8fcf38ccef49db5b151f67ef767b7ecf5bc567fbe908576383758bca80987c32013be,0x24b30a5bc0ee580f38e67d81da935160c89cb9855e136e0924b860aa98ab0648bd127cbb12f4cbe96b911f0d,0xf939e76e200e1a5b352b8428bf7118227f714dbd88a7f4925fac213bc44d976d331734f611113de5dbf7446dc,0x8ac6b5317e75aaaba30d136e6a289cceaebfb98beb238c894e50a58419e440147256401b09649d4bfc731f5557b,0xfe7debcef4abc3ca4484c264f669105c76b65c0aff1a8836dbf8fb4d58e2295be3e0b74c2b372e71252b8a7889ff,0x8387fd4e8a6484c8204841e4bb039ce361b516f1b1e485d4d279be340700319b7697551cf84b540462fcc14ca1d8c06,0x74f3f3b9c8dfe8357c61dbb49e14874a1436bcc6417128a2cb941af7d68867cd6bb169fe75120687b499c7ca3efcd6c5,0x2bb2bfa2e3ceb723c1f716856ab581fe3299eebf3900ac9a3afe1fcf869b79fbdbe4ccf41adf81324f1e2de77180e2a6597,0x23ba6423483d78ccb5a5a1f7b2dab3f0593ac1311ad6ecab128144882af7d9f244d3205884246b2f3904ee90443d320ea99b1,0xd7a007699e4b4c1367bc63f71f78fda9410a79718afb378ce10955a1359ad073c66658c613abf966f732e770e10bf0c7c9e9e9,0xe7e49159d25f1fd015c6ec7accf6da2649541e47a182418d237b0e80a497276ddbcfc7afc193dcf6c74dc578ec510d039a563f67,0x455e8e1e28a969c1dbfb78b88e356208081f8dc77db59d162e6308f2613754433750606f333327acae2a6a042d0542ddb0c8faf16b,0x18ec9871cfb1cd2962db6dcf0f4fc5f12d45894856a5ba2955d48c14d03d4ec8716665ea911d08e3846c001867e1ac19c170db7d3c55,0x221e829dcab32a4c2f9c55e5d3890915e6439629ee35fec0f06174c8b2e5526a0655229ab1125e286f7471fd57748972df4bec0b23ad1c,0x722284b1c0ea21ee8c4d2c7db966d79a45d7d199e8c246aef8119baeee4f3ec68e9702aab9d290df3dc3a8b786c971e1bbc6c2094775f8e,0xb6733ee07f84677015b60ddf73bc9df4aa5e1b5af8b9bcbdac373ca79b6aadd92ef48b2547baee23f294bd4edaf391d75795e41f362bad357,0x17f935274d716f8b404b930636b1e2c94e9fa6f3e7127d339a74f5e553b93805e7c6ca4736a2ba0e39fc46712fd95a90f576fbbfe13139a5a4e7,0x12f82bcfd483064ddf5b16aaee4274e915ed530b27af8ba0a211942826816b7ed11ea589698369e7ca247511214bd9632e017f91728abf73187331,0xd268feefacf44bfd06683853ec69ede09a04eb2cfba15dd4495f253536cf53b2a28d8f216e6ab6cfe57755cea51b085c97a55f23b3feb3571eeb92d,0x8ef6379d432156b2a39d4ec4d68d80a5a424a981fe73a75f6756ff6f535330590f70c239a1e386d8f0a3d13c0e0767e78047eefc7689fd6e5d7d400ab,0x448d958e3e160fbd3a57e89ef0e487569888ab71a155c2739f1ab43fca5f38bfd03e67acef5a848df9193f7beffb1ccfb9e94e70c2a22998e733f3c6d43,0x122d657cf7e991d92ca83b6e2a935809485a095a9d7f0fd17fe229af8f612360c1edb030fc092c6ab75ea080d65cd3913616332c47a6e7f0209d66eab374f,0x4f0b93ab93a7e7d492d95c02a05eaf7e01cd56af693047ce5aff3a107486b0916203cabbc9270d09f846378ba9f5b08841d7b30bff096d438938804910edfd,0x1e314b5d3c1b9b1599caedbb6b99d67cfd7f1aaa92e8f1824b0f1edad92ff98e192fce1f0ba7d41861b04cd161363890f0329aca95172eca5191e32e909d3c42f,0x131a05aef94cf8e5d895601606639338c3b9af97164e8bdeeae045a07451f872012d8a8b1a8dd59e21f7b4437623786bed324a682b1c2b3cdb07e7d801c9df7fce4,0x5e5df11e34c06b7329bcccf1e40aca69724840590083714f7e48b4cb16e26b611526540c411749865a1d5945d5184b75e658f645af7a810ca5c67f544493a6e0e0c4,0x21dfebb597009b66061e6631683af5499e9b021a3c69bdcd4d39e14b6d347f6249cbb129e90125dab0daafdaac0125cc0f2f135c29b5899114482422f04ced0ac27472,0x60c6781820fce1f478212ff8f4fa4a662c4a61cbaf592c2c2bca12e1adaa972bcd65c589f182dde783db199f4384dc4b8eb5763dbed336665162488f97513ccd64adeebe,0x33b527e217f9086d0853afd1767e49c4467a826aa86e843401feab2f597d09951cc3e3144438f9fcb1fdf43a11aa073c8be6defc224cd4ccba2f6925b27a90de6fdbc70573,0x1161003fd5ea99bd657688eb8a72c924a0d6eafa48b87b7df4edd61495df6c3205042e17fec3b51cc7debe102d82da9fed95cacff1abc5405d0051952488606b009eed4f87d8,0xe88952b991252dbbca5f88d0668d22bc5927606ffb1eb876388bc677f05b324a8a800ef3d95220542f0e7a3ffd2410a4e5aac439001cc82a526d77caeac83120d7ca557830661,0x103a2f289ebc8a8dafec139ea899aa420e79389f0a9d2cbc163ae30ec544ae269b939b65f39d16e484c4597f12d062cafc4362090b05580a153b7d596daf58c4efdf6f16ae2bc39f,0x9951a0def98274d7e28a0a1a4fbc5730308e8dab9dc92072f4a226b047fe04fafdfd918f6433a1194095ab2803f0bb6b1761bb2b146e11be598de28f8138244fc341e0ce247ff60c2,0x469008ebad3e415e7a412f48ce44f446839d65589b1c124df6e24070381c8a4c76e7be861343c352e1a00b3e0e92790e8565d808e3dacb55ac73f673b6b28ea1fd62e12d4372e1b91f2,0x5d31d711107b63c54e4cb033b9500eb20833ef0616be0244ebae702145a0102b4a65074b2c88bf196b2d5ff9459bef08f91400ec1567e643912401f2f40d387b14cfc2fc9a0021c9d082e,0x2b70f2ced729a572c96ed61b0dd92bc820f709012ca54b7c4fe2e8617fa0f31e85fc127203cea2ecf1e2796fb692e2b7af54cd829c6460e25c410a1fe90f6d42447fe40cf68c2cd59d4324a,0x211fd4851636ed4aede5a5dc6340b7bcdd71af22a4fd4752ea1f6eef04ca5b9538c8330745c11331a76a86055fdd08e2a7e840475c776c4ca04c40e4c0cc568b474e9ddef610944921309330b,0x8b609f6454a33ade10bb0b76ab0dfa08759073752ce52b0b4e35bfd6558dcd7943b05f633e5b661ad846da010567e95ae3fd766cba080e371df4f34f7a21e40820dc04fcc7e5866aa5dcd71dd2,0x48d61aca920ffc4834f3fb13032c2124714686d9991c83ecf87e72b22d28244f65a1b44903fc12e48ea82719c2d8b33c5170356942785c5beb11c37324f665523278668c6a212aa360139516edac,0x9e9767c9051eb389dacbd96fd9fcdbca6e8c830eb9abb530b32d149b558b6a6146beededff994ead6e90586f7e0e4db0c0f68270e2efbe1a133241343c5bf23b807c6c66e6e72cf801ca9993592e8,0x604326bc0476a8e3128b8df5b6679609b0f242b9a4d7fcc030bc44e5a145a39f7c181aa3aa5150140aaf6b85b4ab3b0f85102e642392b464a88291319f90aae47d1a72ce0543f20f48ebec9c29c8e92,0x1a5456795c68c37f1d3ce15c6238452a599e4fc3489543957d28c26da64b1cd9b07f5cebd306f68fc70e5734c71e77728a3e5b7b885df3f9d0a540d7a045c71a3fd673c4153d9ddccbc768ad159cee7501,0x4954ada6b8c403ee29d224e5c14a8667f4240c35a10694852689889c88ef4c77d43c536ac019b1b74b167ed0d588e7f00ffb18d5ab65917f82381807a04460143600e3293943a78964e307d0a600f66af604,0xf5c871e709bd78cecba44e327f29aa1982e38acb55bb27d3156071113b3f392dff5315ba1da9feb5f9d754cf4139829e16fa7e6083293d5340fdb4a1b03090f6cf30183c859f298f571fa6f6a093fdb05c162,0x99a299510478fd58967baa001bc1c69a5cd2f7fa0e96c96665691f6e03f8557518ce4b82e00f37f7351df196592a31feea628053dbb641e995850769c575fe1350320df4220829a107699721d16de167167c0fd,0xe8cc5ed70869b1acee15f1d8013ae08c0b01d3f7262419648a44bda9a1a0301107633c38530736606c7f08f050b5257612d2f307ff38cc8235fbc8ca82d131c94202cbe52deef95f4a2a7788a5e091fcc45aec6c9,0xe6a14fb006a72ce2479b7e23c65763c49665060d0dc3cac88a8c9d212412e3639fc88041ea12440726b6003405ff7653ab456c1633da984c5d0b87b3a8a6740675f0cbb8820d83bfee02137570ddca3e7e28e155cbc,0x9e7a5d34c21c35a878873e14eb50fa51e9164ad7610b349be22e1eeb13733049dcb1e0d52d351947d88fc7013300b8f1bebb7c968c682f51e2a61845d90e57f16aef3738f4de6f042f2d44a132b186acab1d473b7713,0x42703523c0a221fd3a709c93b8fbddcc13ef59e8f951c4dad8d15342dae6a05908cc0fe82907d493a57839c8cb767e4414e4cc00797f13e1cfea3eeaaab58e164d8db337746ff22e850926b14dbe24a12f56d0e26b79671,0x2ea3cf8f921b7a7b4c2172cab452caea999e3ef42bd474f7604f3a5261f3f63806206a81cabf6f7a19f8dfaa94494d4b8efe0ba5547c506ecb4381e03d18781a4c23c0b562d19bdc9368874294181a462b9e392d3c584ebf7,0x256ed041ad032d4673eb5794ff1f408c7911ce13587411ce15d2034cefbd31149eaf0ec3abe97e8fa6bc7b33b35b516b358cc3c76e8a5f2de7a5cfb04d7d913e3a86cdb31d9e8b5338c8eb7f3c51c5bb7c5c6249938833346a9,0xe29858fbfd8bc07422c8d8d50b30aa5868931bb7716381bb32278470d925ee5d7e0aa9212dfa0ebbe3dacf46a1a6d899ba7648146204de02ea79b0efbf5a407df8e2d8734231590d247503bc2c8d92722c67b93ea142d39491c6,0x17f23bb23a34942b89d982b2d0529c94de9fb4b25e57a7877c893c47aca450366edb8b0034107df7aca5b8ab485ab0511f55addcf65932d583fbe4181d4feebf11ca398963fa52e8082c36eac122e09fcf50a7a00212e203c096f09,0x961311e88d457e71d73b479c8ea433e869b81027c1d4b16707fa03c92ee2a3cf97e000b970d056aa1eb90663c78f63ec1229df37611c9b620f36cf8e8c772d9efa363cc8af4f23536459d93c9cbe333f1424979c2a1b3a3b85444580,0xa5d952071725f7967797b80f138694e498797758f9cea2553b565927a7d518ebf1d613cc24225b7de78b76fb2eeceb989408f87946f3d22d03b08a2eced2a948040dfde5c39a8009c862f4fb0bc24ea3792d34e294964e4a8b9ac28bb7,0x4ca6d06551837a67de394c9e8530f2ad3e10d5d970a895ed4a91a13ddb7ca1b05b2835f7c63b363e98a4cb7560c4541ed28d77a912e1b13a1a2b27bc18472ffe5c8980809b3b9ce827a2b6fca1e575c0ae4ead40a23eddce203255ec45b9,0x363734c7b5f9dec53fff455675d1d0732fc7bac5f9458005fc179d550ed9088469dbf54e004a0e31408e73345537a5589640f5cc044e0f50a39c8f98d21bc194e34d67746b7b0a03b1d60f829acc5e4d8fb17a9ee50ec6e82c2510662b1677,0x1debf0e5f9897664b36a42913010e39736fac2304cd21e774d0609c3966ea9b2a5c2e1685cc54d33081d75239756458f5eb540935e8e12aa8d13811fb1e98ab0d8d7ddb80ddbe52bda5187e129e0b32bf76da3c31a6c8af4ad800893e8e281cc,0x20b29c4081f08a6bfcbb9b3227a5d851ef54596c87a81c1049dbc9dd5a570e58ff54dcca9ff0c252516e94580133a81e3b429f5925b6714e4da97b5845e5a47466036de84ce89dab29778a3b6376a6bc5de0bfffcc16ce81cc2bcc971a54c75eb9,0x95bed89ebb72e95813f7b7f5f4d0a4d6fb6943f972be636614a1d2a4dc61030a575f6c66c006458171fa0fcd49a6afe553d8baa98625e9db40ccc71829efb2d9b9383e5c5476253a1321a9d87953ce25faa4bdfe4cae0d6671320008e0007a10b3e,0xafa90c4fc176f2236d82af4844cbfe24052d11353480e9b2d95c71989f711ebbc1dd17282232116d5f49e8fdda67b07d3e7c4798828c6ae9e7480cb3e6a11ce64edf62cf3e79b75c67b61124345aeb810c42bf2975f2b0f06ee716e8a1022601c97a0,0x88027dad81bad8a7a635f393dbb9cd173d7f5e7371398b15d606b9191daafe6b0fe1eef45a73f175d5eac6b92f80f9deafd7c3657e15a84a5df82f02936a11a188c8247576825df7b7bc8096c0332b7a0468780333a93091cd102ad014fca156cd8f6ae,0xc2d1ed5ecdff45540e6e9f5fcfe5bed69168bcafc153b8a96b888515fb17a018c1d78d31e635f99742ee653b97e85660ce9a0f5036a3e4cab862a2b42daca0c4c950dfe7a946a547b489dd2915686e96555cec28be61790396bdf2491f8647b3f19888fe,0x60c10206aa5c87936ec995c30c27cb3667dc90737d4ab2a569b48126988413379ce1bfe5e140ea70e174f887d2a64aea26abe17fcaaea4f873a64b51fd16978ece0447d6505724faef0d804a4f198491d09197b4ee29762b6458f76aaa83a092c9367a57a9,0x29a20d3ead05f6bd00229fcd1a71cb41b58519f74391aa645621a80876936d23dee3e991dbe5a455240d90bbb57dcd6d480bda0c426b50b25bd04dfdbd598c90aa9520e5b6e210529761f23096c8a1be96f4b830c77cd37453863dec63aaf0d53b182ea65b80a,0x19a1de2028522061a375aa74e9bee4b0527f448bf5a4d3f5ae37d85e482e23e64583004164f2203d615b9118c5e30a184d95756c49bad60f03ff495cb7d7c41a5bdb9e7c5d866d5805aed32553ce0cdc8ed1afd2d58c098ac68159d1517cb2db548351d173a6249,0x1353192ed71d950bf510f6286378c746f3c14a8d211316a326c09871b9866327ea75b39f8c56c693710137b7206f43775714ba79fd069e2f5d9fa6b9e77e720b1d4b8fdc771eab7d2ff0997fddebfe7f2d396fda3ac4e5b211ca08dcb9afb355a0bcf13f0696ea551,0x102ca5cca2e65241756c4476ca7871f4d5b982b025c04b1784fe19ad1e2581e5a7e41a1853fc85ac17ee51fb8e58a91df69d146ecb52dc4b70ce20e0c8c1aea1f85936e047fd21e98b6feab7620fc408d6c48f4350ed3977fb278a5078cf6d725f3e9abdf72d04d1075,0x6519924a49d68f61166e4de2c7d184ae596582738275fc9950f4fda419d81d60dafc13f81f90a189b79b2aad17f1aeb073c553ed95f12174109133f7dc24359501cdb255c69aca1b6928f1b57f8a8f7826f83aa0a18c0172d5d5f32348af40b8e3e8c20cdd26ce22709,0x4d56b79a2bc2c4c58f39ed54697bdd7681fb78526480b5308e8cd9622c9af427d648a858d555cff14e899814a1240cae69b2e677a06ccb1ab0af30ed2655b58bb8f1c278a1c5c2f3234ba8f31dc5b9d7b6285233b7e15165977af2b95cd5168bd17b4bd75e63962ffb1320,0x206fbf5c71b59fe4dfacee95517dfbe675fa94449b8d7c23e3f1e644e6550c0b489658be6f66dbf6893b7789ed2d833c2083b106a9323afdb7c82f2d06fbc4468443501510272ba4a25fb3a5412a8ef49782a6fa058cef21d5ad548b3282f6429a445f9c224813d3ab984df1,0x35a9dd914ffc4daec00be646a1ad2ba9959898f5794d89f68eef68369fea16d4314b2eb69278d9cc0f2024f892aebbff1d0f6771bb38efe4100ec97e0cf251bd7a2364819983d17dace9cac2b983d49a63131fb2a787516bc34647c45aca7a56a9bf3301d2345ad90d99a53e71,0x1da177ccde487cfb12e7d03a002e2e4f2705802183ea039e732d8ad34e7ee4f04312e6463c203f0d97e7c4712ad953130af6d1ab5503bed39fd4aee066d2e3a1f2ae09723db67efd0ae263b710a5fd052b1315fe2ba5f29960f529ce5be81041867683ae7acf1eae9d5024455933,0x221d3c0ee3e5f685ef22701f9fb3001c3618fe683f91ca5c50cc992efde1ef8e3378fd37a48eb11c570a16703ec73d03aec9774a9ac1799f1baf004dce687e024f9956af50caf54167045425a766a48551abb0a19dc06e0c03e83e4ba6eaae71a514372ddf4e472bfc5e0216eee29,0x15621317ada5b4cedd9eadeaa45a119e1317e10536b017aedf000c0ae6ca3c6c68e4942c6716e8e1a7a17b74e38e915426a3a46b0b1705d1bb01c36be1bc77d192e1b58e4b585004b9d740f0b9816261d699026292aba1c9c195772ddffb87314c4d5e25e6adb419fc9f286f65551c2,0x7ffd2cf8c296f9525c1015e85db351586f36bb580fe8025554d6930ceac45ada1efd664e0213561c77a10dfa252e2e5e230062462268a4afb4f3f39845e61dc4f7a8d9a67ffdf787fc557e42d56f37f54e4d9b758296af8095f4cc90b3bcc0c698735a9aed9bd9b068d524bd1b2e37376,0x59b75f1e5e6534d0f9fa5b9aa2cc17fb574fb7936638a0b7ab2170a2d131fde183b9f28adff7607046050ed120fd820daa329b3ce55428e1f5a5162f01fa2cc450ba2981e32682c60a177dfb671664f70935c86bb94561b9a9d8742ef05feb0c820c3137d14330909c7ff8ab6f2490c31a,0x196c651138b3315aef3662c7699906bf7ba607c50dd19d7c5b3e457d46db21238fe9968a6e8f979da63c6d2290082c3f0d77545f9e45939c2196cb1d68491d37c09061737545bbfb2330f37dc998346f39c775c0c799832edcb6506c88162885018349243e5c1e346c128b2fb224aa7168921,0x1930c25692b7db902f2ce0b0ed0285374c81c3d640f342fc16b24683dbfae5d78bee8e277831ab49c526b70519ba99d1282d00f72231562c1fb20289ffa30a174de64946287537dae0f349e1e71b1bec881a7db8cff8ea3e16dfebd416cc7f65cd4d186e428a11412a06c2810a0b671de107352,0x38c85513c699ad1b4ebbffe0dbeae8d0f21f2a20ded61a9646215b778b21ad149677a645e93ee3b62c1fef8087e87d73907e874c8b954ce604c143f6641fb0007d19dae56217299a9cb125feb6dab7c2aa4b843e6a87db5e67641f42a2ae97b077b14596c6c70e1135e5cb304b5b69f660ba0a6e,0x18ebe5ba53a390d3ee6f40cb46b6d5be1c46e694d8f829a2af2a88c923a23763ad9952eb5e3264c755ba2a1d6fcfcd27746f700c5aab1143d9224e65f1f788e1ab7fecf897903efe2aaf8f64342fa00d2facc4de8b26abc9e4745a8041dd34bd1c4e918e0a082c38312097da2ef97f933be784875f,0x33c5b4ebc3c6fee0669de8e52813a31b8847252869adaf3603da76827ad50b3d35626242ae63b57e1352e7303e08198ddf0f39c971d42227c5f57adf21a7d6928a08e5539fbf6af07ef6e20c6944baf201ef375dc847d459baeaa66d026708eba06e030462b532e4312bdc9fccf0c0f4fd957e23ebb8,0x7b48b8ab4cf73198f5c048522b011e1110ea9ffa06c5ce60fc65b06b2193ddad278f6a6dca9af134dfe421928ecdab956cd293dc5062732ac72d19d51278cda3ed5340a0045c5f275782a09c23a1bd6ac8313e805191a890043a41b26f1923741ae23d94b81f9534200cd33dbcdfb3e87b119d837e7415,0xb9465383a0d3ceb8e2d1b2edd1b681e022bf68e500ae1926693d7f5a7ca04e3397c3edf803edca6a0817fb4949d3e01692d95fc6f7c338871a513e9c1f5e9c20448d14b400dbd12bf8412b0cd1f26200e5a69a3f5ce04f8b6cd4432dae5d7cb18b2965eea1d5f2c0ea646b19b4e2e7f3d787176c3e2659a,0x4dc2330d219a1ff403c0e64415adb6b669e01fa5945f10be5455a30fb3ab2c54f7c3ddd1dfa7e6328e0aa80787474715d653485552d4a803e0045139830a677d7ac844b869df7a3fb32ee2896a2e97e257f5206d4da3f6f422e6bc0981d138e18fadc116a3728e84e832488c7f4bc5d8c07e58cc0c28de5c8b,0x1bf574ac11b30d8001c5dd698b1ff1fbf8f4870526f40fdeb8831ae39dff38372f52d874f00797f7822dddcdc3086266e819566b116704668db28388eb9908271aa95d9d8c6c594632041d2b354ddd3af3f008e8d311748b378dd0672682c7d025f5b765148b5d5aaf720d7361210e74f0946b1f586e90963147,0x2458bac0ea039a86f14be4846eba61ae25bf7f10251bf8546de805ad1108b9b77e0d3546326faabd61aa21ea989a1cc6ba28befe31beed4bd6e0e18e7c36fffbf447f400a855c50223817d710e4c4c7c0f3f43cad4956f0f789851368b316d029d780c662730394d4e2b3b5e64d7b5f6be58ec4438ff2d13b3631e,0x47ea2ff4931495affc254fea12bbbb78104464c6cba397d41d4e6bc55b5dbbdceac260b5526e5684feaca6614d00e40f990129ef24d4be9e20d5bf5e4b8cfb827ce0229642e01d96db0791be181df36263a2e9bc1e0ccfb1722663119b8e4f61a6694f2209efb6febce336d0ef97914668f73e62df247c2d131d258,0x7119cee9dd33b972316b139b81c32fe2eb297539437956892e4dc46b0bf4d77b90c4903fa808620c1c98124d30788b022e5c8d25ea5888014369aea36eaddfdd2ebf22371bc6f0118ea547c76eac467b91954f79e8dc0eee1f4ecd39467c0ad4a5c8ed7cda8d6c3f03065db08bf87a3602cf9a30baa884b8c70a75635,0xb6d9489f01eefafffe4fa41a9087128c24c2cf3d86bb0fbf7f16a87d7c50ca323c40ddd288ea090b9caa5f8192e4b2de8a4b62c7cd2a3eea372f465cf57f9949b4d00d7bf6cabf32fd7d6223f8c8744311bfedbb2606ac8f8010c12b126bafe92900fdb7f51c21e79c513683b8fbe5e44b227d67ff3426b2cc081f2726f,0x70be488a35d00642e9421b40bf92d101b504c79901e9f02497692f14b2788389b2f5141c6dccf01d09bac335ef63ac45ca00c169d75b06dfcbbc76d533b9754bb29e52e0fbb1452726ca3c6f4254d0adc6c1910d3d52c00c1f70a8a4b57d28a81358467ceae1267bf454a7c96318bdfb5ce8fb0f9762e9c74976874eda259,0x3080fae1166ac93b4950c43e4f651351157f39ee6ec85b590833fb00c8f030f12f6ac4e3230b787a1271048e8a46ac4c24a4b8e863f00183c66fadc5b4940c0e29aa6c62061ad6fa73f05724cc5aa89d8a3fe1865da65d0e2b417d97ace634fdfe2a4f40f56cfce069d67acee2251b36530ac2c72addeedb789a38d8f9b48a5,0x1717500d7ad37f22b710a732b80d9763e7959d5fcaa87298a120cef0583f057f77cfca4cd26266199b456b030021a31ed7ca58bc6970dfdbea70f71b9aa57f17ff6c7e06c708939baec9614d9460085cb6339e04a8ceaef02e028eefc5a0afc971b735e33863ee7d75c9e14da34a7547a8d7f62d95fa1888408bd88c5e5d602ab,0x2546805ba3b716db10e6e59b13f25c1052eedff7ff3b570113132df9e5ef88342d2b7c0fafc5723739d4357dd1a471cabbd3c36d9a7affcb390ade9c3cce6ca7e9c19eb35a32a7231ae3f0095aa7ee894b782c676214a7577c0c2c9db99ee6df0b7f0f984153300f347b1f8061c49292bb04a69234190edb07ae83b0bc2bb9c5bc,0xb97a5be18ea79489c6275bd109b9a2f7a853c94cfecb846a1518379e03c9623c41da83c24102ce657ccbda72e6c3e802b50d7386dbec417fd92740615ce4d8d4b28bff08d1a594e974f34ca16e8c59ee4fe216d9f6b6889ab895e10bfa20398519e1dad8a13131449777d2c002b4e04733c7f9c6ef7099090b8bbdb2304f31468f1,0xd22b78f87ca853341501cd50fdc2470fc18794e8c3d2284cf1d621de3f49430ee9268e76e644f359fde3d6da40dd10886d06a58bdc1d36bdd7c949dee5512f2b7dc3e6d29cdb10f1770c9821fa1063c385d579dcb71f30773218d71aa2e22cf028853d3e3c6e6fd8b2b44d6aaf8aeb632bdb1aeb9b8663e0c85743560a5f7a4c3a267e,0x54fda0e6c153ebe60d255489bcb894fcdeb4f44140768bbdfe22aa5364a2b8ac2d6f6b1eb8f1b0723624c2362d1c8a2ff83a27eec1a03336dd9e986108f5d9eb490b04a57a180eafe624b8d3a8b05d311dc1a62459577434abd382382648882b8973e38b504b6ab5722c34f4b688fb90ec0ba591e06db052aa51e13a7857dc7f76ba09ba,0x6407e0182f1cffbcbfe24b04ea619ed9517bc12763e8e6d5bddda1b6b0103f1d7ace261109249034c50144ee30842944af6cb0ace771095f2ed0919945cbb686108e4673282e6b45e8f03d340d361f28376021a10e6afe61b2967879de83a34cc35989ab7e5d1a8c2298dcdc3a7f9e0011f1634bc49f98aa1c9fc12a4b332518a4c4dd47ef,0x4ded1465a71906457e66c4602d04619d3128b2ec111401006a872d190d1544f31e3a66bd53639b14f8448e5e8ef93ebb29ec72b97a6c355df65cf378e62b456fc2858a7b2f252d4fd8bbbc9d8e147fc50782d0ce024710e268c1274c955673e99905ca7eb0fb75ab12e281a46c2e7f3b08fe796e2a823b9183e7e9ca3f6164f8720169b1a317,0x365d3092960d7bfa7ee1cf40979807657458407fb10cad5b9d8ec3cbd9461716e815fdd91e18df4cf51ddff97b4fe4a4da88f4eb488533371a263a74f60ea3c8599e8535840cfdd42702bba1fe1bd5e22278ece42eb2289849a6271dc817b21dbcf8b025678b825b088a516deba783ffa7ca108eed0e8d9b6f10e03496056acf4212ade9409e7,0x1080ae93ae5f589d5f4a138ef33ba5713f082cf9c6d8787a4c9e7dc7035ca9d77a5cd43f661929700c2150ebf8748165d682a9780c0ed79dbe69f467a58344c7ec0a84fd82bc4ddd49438c0710db5c68243417d71d2fbc648f5100d649310db5a5ea40ae534375302267fbfe22dc9a84d53ce87d39eeb231330ed8d3c3c358b4e7a2ccdbb170a81e,0xa984d76a8a1e6c8212508de6425e09283c582b5ec7536edfdb6e547440c5e2cef87b0cfaca97fd477b3a3b8f7af57e9145ef594e1c3a640c0c9a83d33b02358afb5be0e263530e1f8e950ad5550af5f4c74864ca92ccf53ef14b07cf034c591c42b4026c2429acd6b7fb9fded9f3ac9424f71e5bb7a48856da5039985c95d8e161aee2944fc904f9d,0x12afeaa09d68c35d8a86a2ad6dd57fb1b5d62b500cd7a556fe112a35159372fae1044b643b6a2c1282f290cbec3df0becd4487fc44707513eed5b32e64090f75ee6f9cdcc7f08d9c045a3ede853fb0c3d3edc41c4dd32e76bda61b966d9a357831b1164cf6c014a5b750ea9c6ebdbc0c5d547beb0f28dba50b8bde45b4e0df3aa935b8301009a5115398,0x5538ac9fd6c68c0d23ccd6ab658e8d29c2346778c3ff754cb096c6ac4b2ccb769245a1c6f5d2ef70a38c73fabbd68102d3500230b0064d94ba806defb4a7e2525a4161fb5f42e8dd11cae4b456d56cfc8bb84d6ca42fb5d4e5642df99da414ce6b6faf00d99a6e19e3240eb8b9de5fdde97b821e062dc95a17cbcfbb5921818d0e0b08cdc3bd29a4f36c1,0x5462b2e0fbd2d6645aca3fb2c45c38321db6c5161e01ee9d6ae0ba179110d49a96c8fe1ae10b3f992cf62c1b779fa3809b391286f296b68f5ef85e36b1cfe516e652b8e022dd2e6156caaebc899331fc91b54ebae4358e36927c08ba9117b634081ceb6ecbfd3f7f42ee0903969eb5a82ef1931d343360e81fd71af9f79482b427578763700676de73a6421,0x5f13a3531ab5696457ef15b3ee9a82ef354486397d0713a9a0b18eed14746f9c04c6a1a3c5ffdf04436a1c67db4920098e6210fde3e937805a5165d9a69d72714edf10356fbec297301d0d7e24d745b90f42c225a2f84205ed0b52d6b2fcfb13937d845a36bbf8e87c0090a58fd3f0c966b42551002b5cc4b0ef3a49516c163b13f9a147d62b86e7c490e63c8,0x30bd135d98d88d16e4d171a5fd8b9d2ab7d31c9e3db5be60eb00ae246de1f4587d455dd93a5cd16250e6d7bfe2a747250266a3b0250b437a3d8d415556b735edee884e9c5cde7897f8e4d75cba1a56614c0ea032eb5a07b3de4a40077a6d5e24110861997ecb7d962ef508e84a1d15e2597ac807b76d5f51198506434f01b7fd19ef00ae08ea3298bd9e8f5753d,0x2b5af719d54a4b196f43ffd1aa30b0e4c353ec9e74dec78a5fa9be6c07619ffc02145c501bbb5bf46d5301126120655e9994627961f6b020221b766bdf05d4818905da75c67c962e4c27a87725a2ef56818e927bad1e904fb30723e2fd4ae0344e5afa4652adf8743d288d4845e1e5b2d700a3f5d1898c406280b47530516c0c959bbf677760d4df1032b82849f6d,0x19e96d35661ade0fd0f240bdf9dadc4922e4071414dfde2c1b251a89321d6d182364deca59c6d65cd950664c82bda72b0a4283a395aa41569d893551e45daf17dd7026362c6345c1c89829ec160e59489c4ebb2f8e76dbd33db9dd82d3c3274938ab06b5e13637a0f9a340b60fa5386a33fd5c1ec30c737d1738879b006164c4d84a5ac76da36aec627f4d19989aa90,0xca76f56f49fbc23bc58b2376e793d1b4e1664e609047d325f7860a159add3fc2b88d6d3f748427a7803479b0e847307ed485e01a556ac5805008f1dd4fa4b850fe27dc58c59cf443616efce94c84bca3e52e7a83eee565d0699c89707dafa5fcdde854bdc6493dcd137bc2939041790c54ef6f26d8eb49bce7f6cc45d21b752b562e60b7926a9cdfe12d5d154eeeef10,0x2f1f112e91aff581728c555faf3487c780faec2631cb68479151d60ec563f0eb0e458026fdef183db9843551d2d88bde505713eba81cb014746e0dd019692c09d68ffed192554d398acc69239c5b76e3a2ece7343c91a8a90a4e48e0b9e13cd85851f1ada7dacce461203574ae28f826fc035c142a412867f4a5796329da3def9b50da319bc57e75c1b80116980455cf78,0x7412f9c99af93cedfed0309401b4fde3609cca559cc9cb2423187796c7aae5971674937c49206495ebb7cc30211c76bc1deb70570db28352b54333f91aed077b2f55784a1ca2e75dc8fa1950cddd102aca5ebb0225610781578d1244758a7f4a3ef96259ca9ef2d4a2c0aae6270f9448fc6a5012c40a0f1e44398d97a1c6605f0aa61d6fa3ce4e08943203d0e709b06525ff,0x46b4850991afd18b784d409bebb4bd2ca7b8e5e2ee53d1ed56b53e4dd5574fcfc22d90939512539ff6f7528cba4564e243c11df8d041921e51d94f98451406c550a2f50877f26fc98b61529f91f9fc0e04292d410fefcb3aaad9ae5c555d05a58c1e3e34ee3aca6b4a3057edeb56a1efee3b36404dcb15fb0956cc091ee2ffc63b1c262a501c7528c6952690f01b66f84762c1,0x1b72f102916eea203fca5e8a6a5fe3c8cc5940d0de55c5064abf904b38f57b4c94aaf14ded21bba0b9cb669f82c4a05b7b6d8327e7974bea06505a50ed742b9365f356dc54fc98e0fa117628fa18c02542a30d2e1d6f80d31a0af91be70c61eda411b09f3670590a63ab2fe05263a935def90aa9d0f3d4f6de44b3bfe9d4a2869227b52c2feee9d19096e096d67893546bb5de9,0xa2e79fc5ba1ef8f743db2b82b409cdb92343a8215c9ee1734963dfa4f28d4b5b66d136236fb192f982e8c354688297c2acfad985f0f0fc1c8ffc56087f6ab25003ae41784b97f0ecc7e6dcb0910dc02832ee9abda674e268110d72a81120e193866498e16405e336efb91d74ef70f01616a1720bc9735e86b889991f68b5b546a4422c371b1f8d526a9d9e1e9f18266ec12f6a6a7,0x1cb054fa93c43961f7c5e82840af63d8fe9514d7bad1db496686a18f3ac91c1363be56e2a75eb623f165022a45d0f8b672a71a1afa3c4cbb25091b6d572de816323b170fa0a9395a25308c4e8c9485c1bcab8be7615ba668ecc2f6555de3ab970d382724d9da91bb0a8d2fa9663d3c487b7f47bc660d50925750d168a56e1d13b687f3f7faeb6b12514dcc6242456b839104769742fb,0x13a9ab739bfb02695b92f04014bc395b1f568d89f9a08610e8140e0f6486c3d09460d3918e390365619d2918e9bf5b19925372f73ba50aaef4998eee60dd9bb1ad96a5642bbfebb1c67a9f3a693db14707352f771e066241d78f0dbf28c1e98b989942c9dad5b82c32eb468c74621600655ad8298459fd5ff0c246777776f8c7efc9a33e6a76e80c5e52db488b28f1f4d21f0dc63e504b,0x27755afe6e2e29df3fb99a5f785d9093e36743921c9cdfd0bc33f886e838b725fe7dbbb76dc533898157a8901976a6a9c6b9850d48cbe0b03284af3ec6edfb027829b745aadb249b08a37c46715f0b4ee59cfc3482e4a08aba97d0c0f0b4995453cf7f98d0471c21847432c84292756fbb8e4ae9944db5b1bcc1579516b84253404d1acae12b748a4f64273498488160ed150189d1677f5,0x553821bc134c5c131163e8cc3fec2466e3cac35289c82e5df74232c65940511ca69f31937f77c2f948801a4fd1401e4d6b9d11959272c4b5e92c37c14979bf8075604327b4b51437df0eae68b540324f457fb9965e392f86441eaade99768b445fe3fc1c6c37c1d49ef00e16035e612c7c5f819388d83d88b4a345e7f44f5299a2986ed28b1bc42c146708d6ab036200fd3ce4f48eb4855f,0x5c1f444bd0f3a3d6dbf2b96dcbeec2a8e74d1a16f8b793aa842dcc45733edb788097334219f6b32bd204874c5d0ca00268ff40c7c6b23a0417e04988ab7d7cc2f779fea03a73f0820c9679402bb2a29e1ca46cee0a775ca4b71598d4add16d7cc5e1c2e85fb50893cdb2c52d8a46e157535550acf7866054ff3a763d8b1335c1a380dede7863a7e1587c5f2074f3cba7ed9dc8b693cb976f54,0x240a6d29d53be72a0febba489f3cd1b8a358a18883f803694feea1e84056cfa8f5f7a28deb504474168ea0cc8dcff65ea98f01fd7ae728f368fe9f1e0a75f8e2b5c8c437cd9459e412d8cc23fb959961dab72b166cfa797fa2b57ee29fa1b5a20d93061fbc3341216c83b08ed7956582253b561827a77eac525f13534d6295558bb4ec3bcf9046702610f21ca61a6cef7a977779ed58009125aff,0xc2988c37296f0fbb87baabc75f21908eaf18855426ed52b9a7cd35f2e118c501b3f39a0c5fb8b2be9160b123fc1545467f14c850236e97ef537acab4fb56ddec42ff70243194a59c4ae565db8570fdb210b8c94fe109f296a4423e543e75b57f38eccf6c558890a2cc62d7632084939ccced51f8d76c658b3438284a381cf084ac16dcae1bc9e36f30b7e108d2199e3778869eee5b97b3c81bf3a,0x1774a441046a83a8bb2cffc7a846c09b7f85081a5436d22c84f8a12e360fa745ca190d88552ddb471304ab03a54284c6cc0c84fbac8bd40225e58abf54adfb3fa03b781cc02df485a1f4979f29d5de283d457a65bca33e03ff29e7a37de2eccde724d0ff3b013b6e9febb24821e33f3e880b717995086e683bcc71e565ca740d2d227655ee48cff123f3b30066ca0c7dca0372aecfd99e734fbfb9a1a,0x49ef1bc431754809b4bc4e7ea50317288bf82584d92662517c1c70c465189df9e6fcf70c178f82fd380ffb162dfede497a36bae7d606adac4552ebcb788b72ec31d6b803ba69982b1921a644d3df107448e984a8ce03c53dc9bfa2494e7bcfaf182676e57e8ef0b55b0f704fdef1de75d6c0338bed0cd0f157eb0ec3aebe1f8a50cceea5992d9ad96cad2ed2edc49414d791b33394a0e87de0bd1a2bc2,0x82bc79254e52ea398a2153acbdb6202b05f04424535fcfd2f11ecba2edab02fd51195a4f7102f13cd163e1c07dd2a0b6e5401034edd3c01e99340c0d8c9b0f10fe4957f75a68f7adecbcd54ceaca03ea04cbe104def3bcfb5cbc60fa86ab2d18f247ba47490e9e9fce1df07fce2722fcb76f3d717b036897d3f3e28dc8700c7c58ea7ef463902147ce2abfb6863bb789e437d0c6b38ea7bc3c8807f68e4e,0x4b65f3adf6b015736b612204b271a6141ac1d21324f002f038107d52ceeef4366a8539935bd0d605985e22ff17605cd6b6c657888225557688b51de7730ba48cc53d162aca94cec52fc8cfab4256452a609e5f9b4e3c250c6d4eb91fcff220f8557ea8c648f1d767e49258face0d9366af713dd2ff4601037988768602dfa18d04cc86eb9b0a8359f8ef6a08ce3fcaedcb10ace628f46a6aa053d9273c9f6e,0x1ed97565a89a0c0666d0797863bc07cb3ceb66f707251c3e4c62160c1d20ffd1f18f64ec983f349a46303c5e95131b25fb4ed59a4a145f94f5ddfc835ea5f9d68e95311dd662669db8f251bfef786a2be463408daa2cb496b8ba58d77c7c00d0bd1e7d164b1ac9fe753da17de37d3b0f752756d0dee03097361bc0e6c27c00c3ad58ff2f938b4cedd054abdfdc182d1d7aead8d2c9f2b8ef9c6b2213b6fa31b8,0x2dae3eab1354cd081589bb10370d584f344a256824013f81b7a3b246d2d4ffeff882c2b39a38f0cc9e3702048cc9925d443caede72de7cdb39c44b983f6bd551e659a346c0b3b318b881ef58c9b19576c157f345f033b6631f0c26d20260d1ab5fc53fb5339aee16e2a721db7d013686c49b8dec0160bf6a5f2f666408b65f14122952dd0f5c844afa10a14de15dd71b3e8b227a2400dc9319ab0abcfd0c1a4cb2,0x2a97250bc0b02e5a734c2830e8d584ffb4d4de2bf3b9ccdb84f8beb7d40675f83548acd0540bbaaed7b9949988fb6bbb9ab8c4c752162f1564efd7806fb17e22f8390d2aab7a59cec1b4b45230abcac78398f72a2b44f8b0a4dc527e1685716b12e5be12d0d92090a4668d8dcd352d1ba100a703edfda090d6dbbb9cccd283597213239cbed0a8c15e6b5358468579fc410764f53d568ef5741e805a96709517ef37,0xab8af9aa01a87d67cbee1003aba496ce633dd63816c5d792acc9cdf72c0880a9ede00259af81d19ddd0b37c50d9eadbac9279124ddc021f94e1764e7fbafa1ac4a10ea604eef599a4d09ca29d2c5de647ee6499ede52a9f9e8b6f26ee42cbf219144c7812d2684756231947eeb629a8934dcf15a1ded8b6385f0987a61d6c719e259f30083b0ad2b1f1b0c39b8d77f44a1bfdc183b9ace5effd7b4817fb6c2b7df0c6,0x1605b02237aba0f815cc690b906df9b382c9ce75f268fa3773c73b47bb456ed68b01d8d338fc3f1b6864d02bd706d81454530cfd73264d86a4a4c489e1f680372b3d0f7f9e88a6a991abb00723df0079caa60362037834a19942a77f3db7c81b5c8f898ee771b4daa8e6781603a36c14bd211c9201af50143c3a8d6cc9eba79796d5d44f11010f540710798337265f406a00717544c46fefeefbe72aecb198017181f4fe,0x8deed853928a162e1235ea4ae16239766507ca0ebc1a07fb5c64823a8c73a19aed4ff8cdbd4ea9a1a6d73532418ec346f1dfa1edf47955f57df62fec3a7c2d305900d7e3bceee40b862e9a63cb87590cf57732e79fa0878c6c6655e7e05b37c1ee322492bc86792eb9aa14f8e8132f3b0427e8fbe2f15fadda276e8c9dc6585978d667f0ffaebefad9b46eeb7c636ce57723742aab973040eb40d20178cf5cbda231d1458,0x90cf7eae5a2bfdf015894a47271a3963eeef35d589c1db258bc899b92458dedcf9e5977e04c274b06f1ec425322f8d37fa1441f1fd004a175fd1cad9bee6ca14f966018f1639f07bd25b042e8fde62b10206c16c1831d1820b5a5da1d73390a5fee34189878b702ade5f0fc28ce379a88d1635ae2ecdc43a65bc50a6a05a484bbb36db9ea65d567ac71836450736723cb1b80fce38084058950a51aadb9b4aa8f394dd09cfe,0x67a7b3cd9bcb7dc5b189e80b50803e13725c16902b7afe2182f17c619bebc3b3eaf830c9885f4747f4111db02e7397f9c2d23a4790ced2595793870c198442a08fe66a0b89469faf2db1ac289ba5b6ad228c5c46d9548dc5a63dedfdd24573996dbf247a1082d4216985efaa9f9b385689bb309d880f3350da235c81fe2e5e8d47c3ded5b912fb2426a0e3870ed48afbc2811945640cbc1513f6d40c35841060a1a7626332b6a,0x6876906846cc41c6a974212dba264a8bc045c5522fc8feb3dc34640322e76da8531608e491a8f22c9e0cf53175a733c616e14c0c7a08bc6617fac4f5e3243e7d2905d9a2d093e27c5ba59a48cc0af31cf4d84580804156ce08c798c88f99ff9dbcd28933b53afb82d5c6a351392de24a63c37b22be6dc4c01534f0227b5cdf500845cbf78f54825fe9e7abf6025ad0e266ecbb6c5ec72c3984714e421853bc0664bee741b12b73,0x27834019ed375bba6e63076d983c590c76d20ad9c76432ef17fa64bae4719277b8113b16dc0e9145ea4dc2e51f2a23da75fff8b53a089611c9e1e88e9791fe88f8ffff1894c89775f7f6c3458aea533a3aaca52d040a110601c8a082c24232b1f36604a65381fe5d66a5e5ab1bf9b06b2e4886ee19cd8a90bad52765f9a269099fe5c74d75077a188d9b0e81e41ca3f0e29e26086015910f2593b1409f143c0868435960421dd4854,0x187aea1337b094bf94f37eed8784fb8379c86b1290add509b553af792a28252242600a92c434483dff803a122d0aedb2b405bcae924b8d8c6f02f3346e610235f51c3c8db63e0c6693871d509311f93d069c377eadc6838e2a46a1499c7ecf276641b093cbab35db4d004de624c8563e297f936b2b0958a402989d83704f50d977e2ae1e3b52550dd42fb53b97fdec5470c4b1c20bf5b995dd4c6c50d0ac938dbe0330c35ddefdff6d2,0x7cc02127ecf5ff9ccd68a50a1030295a9e14f4ea2dce65b1dd48c47ed64a93be5bf6f98b593cb138c64bd88264ee2cd23f6f3542236a79b34f9f594d0fbbeb310947eec6a45e2cf1c22c3e26df11daa902e90cd40fbb3e45fb3aab5d2f8646d17961ca77a55a12956c2bcbb7d28b623f6f74ea1340510a5282b9755ca86533d04bee7bb0ca88d8d65c7c0add35f259fd6e49dc9a47ac6fe2fa0cc6ddd4243b6a8fb975158ff9c0d70e52,0x1382816620d0ce63bb96f89f737d7d7cf213f29eeb7dde50cc19940780fc5c6ad681ef7727c5a8fea4facb4843f3c28f9a0c54525a278b274123bdcdc4cea8563283af20f718488fba1659975a74d3a790c974caa23ebda60cf3684fb57553568da23698577edd96c3ecbb2f63aea3e711b5d8e31da9aa8b3aded299e19eaf4cdd408e95e698ac02dae0e008abef4739265e0d93462d8b7a1ae6f9da0946624686bf597ea1e4a2c14587e6,0x5db19b186c02235c3c34f0970aa3a0367a4eeec27cacf1a2f521d8d50223d89e71cda4cb3544c4babe1dd04c853c084731158c7d2fdd7ac5d7860d93089626bb5bb0dbb3be1ecb95716892ad1a0166c91e2c7f391ce1a9c371df8c5d27c0037c704b50167a2bbb7c3d079943a14b6d2efa508f4770c055e1692c1d9cf284a252f184a2fff81c3fe321be0af4095a717aea5149f6c5b189efb27fca06febfe522958843f785e95263f887733d,0x56d2d08bdb69214886cec597fa5ed7d362bda3c3d670cbdb51192f8f11d464823ec72a831331258684770cd00216a397bc138bfc08aadb5a69ce7acebb26823baebd2d4eb3d3b6853269381ab5d465d9868e957f74a42c07eafdc112533c5b87add84d8954e79d97239a28542ad5767e5f92153720aac72e089cc59bce820ad9c36dcbd7e500eedff0e64165049e9410f8f7e6185e0905746527094a6e89188cd17f93deae6452f0996d407967,0x1b5a71251670653e5416d063d2af6082a6288a81833d7a6232e43f70d4a89433d320cbaaa75e948a5666f2c144792f6cd1a71f64f7aaaea0b589e4533fc080b447113efed4d7acad915d245c1cb878d1d62e57e90738797731c7d0dcb11e176e91b0e7f43512d8ff3e8456d8c0352c9136870f8b68385728ca38336225bc8f80be5126f42db273c5d2428c8f1298eb7a0c5fb85745baa6f66403858663710cc7e52d76fabe1c10b276d37fd348ee,0x2dbdae5d086c41caee2803df8ee1b2d82252737c2ee343c5eee905f3dbf5e1edc0e376c9547a4676723822d97af461c1a7a4d42aa3e1952d931b44918c50e00c94ad91cc0f015118ecec56e38096967e8827b639d34fdfe66f1b452dac7d68a8dd4a47ccc2ebea2e4c289186b815cf42f331b7f97427b30a3ff8b7f8de78d82b837804b7d50fb860893783b8db0e2856989641322dbeb77d260ed33d0dbe889e9a56cc9be45b6510a596699d1b8902,0x1ba6e6648c9eee426f984d5439bc2215a3b044e268a5bd6d408e3e0dbef47614a2a66bb27dd2f32b27c657f9271af1bbc8783b8c6055661d1bed3a4b56bfa55e714d60aaba91476adb5ce11178c249c54ee6b45119be801933b47617932669b851e794e1fde67fb9ebb9fb11798b1b1ed01b108c41b498d204c7ee15c94cc2416ae9ff7bc4f44095b53f3ab6fde2a58fd8f1c8984788500c06b2de08abb2c40300e7105555bac51baf603fceb3597ea,0x48c9b82531780bf34968fa84809e447f5c2899da9ae7ddcb4ed71aad9a4a867c64b2dd4a0fc9264abe2a799127de7f7640318e7461c6729b8fd4f7001b67e1d76feb3da06d00912af29980101a819619c82ab09f8c7ff23178e0b9e99f5c960366f7bab80ca087178eea67ae99325970783511deee4829c89120490aa498c30fdef87da9211429a2366b88798489893713dd4ea468b4219f11f950bc9e862251dc32ed94369ab254829a98d97d9497546,0x80977b29e8526e80373195ec4e97454a7491b21eca9ae11c862b1b7262745e8b84ba5afc53a5364cb679fcd320f0dac8c20f7125b2dffba15e047cf7b5a8d539157dd01f1d0e9e7621aa520ef9e157c89fa1c1745756749d7d266c959ed95c52b27e49142150e9f1d310059f19e7b7d1c041106b08d38343e16f7e7de8959bbc5d9396b95461d32421730434edd4fc361df75a3bf0be01a629b2c366a618f0fdb83064142f9c81bd4fb240d38c65341ad65,0x5a3a38f06185be0a54c5952d4a0ce4882195e275f0724142b020984deb019420b5f49a843239648a4b29ec06076e0011befa4a36ec9adcf1278a6740f256a4d7dcbf222d93fd0ed4007f746bf5f579dff398895f37f4911dc8f7eba4a10c63fbff7fe61ec5115c434cd5caca28c36a246216f28f873b286c8ad0aa60b73438843a2aed6721ec8972faa0579c499b4d3efbb1fc6881235f4a24dbf61e5a599d032cd508c885856771ddea25f612b6f51e33bfc,0x4366baa4b6b71bd3457083c78f4c651d176690f09f935d17f6c6b2da4c4e063e793768e821e75bd266f918bc7f1b433bdf44b1dd046f5a0e03bf94da2e32a092b3cabfd75e4f37917a1bcabe13b7562d97c8ae80247648c910b2d802e18ece6b8bc49e5035f2bc42c8cb7e5c80be857e2e6f7d944243f8594f6ab9a9d0982cc70e53fdab3782c8fe0b0bd83d994d2507c36d2abb407b394c1eb493206af3fefd3214eaadb9b638f895176dd923c4cd2f7970324,0x161a2c9b3bd2069ded37729ec9a2a931fd2dcf5b7a9a296bb060e6893a83509517e9d49402f47950eb02d762fd826808711540d83a40b3851281779e3d2c8a7bb9cb048e69e89af909f717b66deda39fd8622231c89987798072abdf25b645fca14acc101508ba4755d9946578de2f0ea840c681b1fb76ed6daa9290f873603b64b2f631678be5a24687963487a2dbf6918e3a4839484d66d2220f64d9880a9a5345a3e83e72414c33fbbdb439a79c8e2bff7939e,0x28c77966468b7e4c0f08263527f66d5e99a21cae560dcb968791921f4e4d096da19a401378973d2c7f8314da5bdf71a60d062c70047cbf018f5aeac3a1b338952fb298c92da9585a8b04b075a466295a7191e908d153634d41e99481b8ae40a745ccc81d01d86728d8d11a69a433a98e98e398ee5d09a0d2afead9699e7d634e7935fadc924775c5e2aa32b3724c79717493f52004a25b8f2a3b143c9975de10e7a64d36b1c41ae338a0f695d670d706e9be4f5b17e,0x1a356b01047fe7ca116415e3388f4b78cf52ccb05b79cfddece6c35453ee083736ab5b7961fa752de1af0821cb5fa647f6ceaf2f42f6ac83ca43800c5a408d70f884324301b86bb2aae21c8f527f7a812d11b104e1a8bdc8b68a94f4d32d589b2224815a1a767f06b7707e6caac4d1b88de4893278a160cd35c551b9c598975ad7945dc2528e74256aaf5f8a94f15928af9f87e3e7181a795919580e7a669b3013cb85667b59fc2b4986f28571e04414f8b7c3911b586,0x9a714637569bf6279e5ca2ddbcdf867ebf73006c551d29f27fcbc62ce63946f219ca8914ec61fb7d9e08872db3a75923a7764a5ff6a39b9173262b1a09fece30a17713e87e18325ac2d7ba7f808cde965557003a4b137150671ee307ddea2f8f14efbcb711908612f565e2bde082f32cac0bd72b95601af8ea8817df551b145f49eeb59249284e02e6e80e688e14502de8af935e8b9a3ef565f0c6d21303f31e70487ed7da5ba7660dc3b8db67e7c257d58fceffda638,0x56547ad0e6db24ee993f6a67675fe65d207f1b721ffab6957047ede7c004f54a9a1c116d175448ca006703191ac4698d84bb3e8a50461ca6d7f7affc9c9ff712cf8519be7e0e02fb6430a1da173817271d8ae6cd58e92a0050f566ee426090a653967326b557be19d6408dd06012e40b92da043eee21cd57f4e639ca070f720e7285e3645c29c858c0cd643d40a748c2d55bb3a375a38af88112d29b8257edbf732008c113e9019eae4313de036421d64814bdedb5e0e3bf,0x63696cb69bf5a35a041cfc8bd6fb125ed85928c24359843c57fc1b37d8278a85ffe16573add2b9f7d804a10d9cb97e90b123c2c33df46902c998b356e1219b1ac2ab53468f692c325bae3457c6ff46cb79575ef4a9ca96ffe57f5866b0194df207db5766acbd62b7088824da2bb1c460376646c954bbe4d1a7a212cd76e1d5678a98ca28c5e2a9b6753161db3fbc8ce7be44d3e9fa1f6309a1015f34f93780736f54abcb01e031fa60723969e83a6123795d2c6b5e951f31fd,0x6a874653f6ffe192ba3499bd3f31ef6b353ba11c29e10fb639ff7bfba073339dec246ed5d8e54b6119f208599028eca28bcbec1fdf2dbdee9db8ce8aed94dea3b616244c6c2bbeb4b7f15df506d72958d75b1095c27c03af81c9efc27d4a15772ce1f8f00f8f4812cacc8714590aaaf4ec0c62015f9e5cc6a872e72ca7df52042a1b024d6c6270263d71ed65dde0aa03c7115009569bba2ec43499951b0ecc2085bc1861684e282b60b934ac6b665a09983f7a50cc258d74f416]
set_option maxRecDepth 10000 in
def lowerCodes1 : List Nat := [1,174,30102,5207820,895745214,154963892094,26811445715000,4664723079813588,802359333439983775,0x7917c1f863205abec,0x515e0cc8db3d72e97cd,0x5282080aeb70fbe7ce281,0x314b0b960dc2eb129c310e3,0x31edb17a24be1760435e2f07a,0x15f44e9837d4123b615ef3980ef,0xba0c77e195ecebfb16a8c7312972,0xf2f0c6e585c06ce85fc7be1bd415cd,0xa1885c77dd762260a77752422fdcff21,0x3d34727b08fd6caf481b73b5af9f28f4f7,0x33ad8473490c8690e773da625d96d37d1fd6,0x27452f3be2618a0cfb2ef5738a0fd115fd72d0,0x13774bed319b078cf07c54f4c4e1cec9fb83c79b,0xecba207c6b3951621cd6b3d83ada23621aa2a87dc,0x9d26a3e973d2184e7cabf409a192627935482993163,0x6a1338601e3e3388e7dfe0c7d6ca7fe8e62ff17b1d90d,0x5bf2c762f2a10d7dd5381e8cbf00f9d5ee16922e211fbcd,0x405e022746999e6695b3a9912afd47ed08e4449dbf5dd8418,0x287c875fae197eb7abf7800713d975c2de3ea1694c9317ebf05,0x2250d9d1fb178a3461d9258c110d3644b116a6f46a7214d52c041,0x10a111f74cdbebc9330165c0c68a1d66832c65fe0fc2e46ae5404d8,0xd59424ee4db63261ee020ede2617e44252c1f54a073302ef29edb6cc,0x71033ed3462bdc3452a39aa8b96000994d50832c17b3ff9de12b0a2a50,0x4e899fba588a3e6fe22d3638d2caf5d76916d34e8b2737e67e8bcf050045,0x42360ca16df0a1c75fc8a472b490d942346bf410f08d555625d391bfed3e45,0x2431334b00b7584be0c873a22bcafe4fda079c0a2da59bd8c773417081cd3ae7,0x1291d6906b216468d5e330c8ab29d0bc6e4c9849a254d42ba7d01571aa4425a59c,0x11f7f8bcc35cfdc9fdc3ac2637a718b8668272715fa3f2cd3010e1542bcd744b8eb1,0x1035d1587eb07e9e79678ecb072b6978a81d36a1d32572fc8818e56d53cf525b49a26c,0x5caf29c8bc7dc9d4b4fd112b5b6b7436bf67e9c4db37434c071564b596b47b26f145bda,0x58b9a6177d19efffe426be3fa57e449d5d48f447c54a07cd16f49f08153b1778a704be67d,0x351946ee5d9e67904a764941034c9705c6d21b498ce3006e34a6958bb68ecd2f26b2c20b12a,0x200868d8d588c5c798de394d3808350c47950748668df24cdc20ab57453f1ce853286db835d60,0x240fb916a96e931b848ca7771730834610a9b8a2e5e81e7b1e2505de815aa6e9c083509a6e87f43,0x140300b3626797be3a055b4836589d3486c818eb08e9259e5d5405a8f97cb5943012e124fb3fea20f,0xb1f9ee81af5227f95b1ab4af314b2a0b6044b39f5056f8bb455c72595c46b8acb1286db5210ebc9451,0xa002f7d1fe2a307713bf03c19f278a0220553e05f8335db2557858363cb51707e948755a590565e0b822,0x48e1ea438452720b2d1b41997c6a4fb71efa82ae9c1b3169e2a454058d707cc5adf188f117791e3e82ec8e,0x35dfddc4a4078656c3e013089a8b3aea9b27447c71d9007e98cb87590f6216c8a2f3e7369f9b7aa767f91bda,0x1d2ede4771061bfb1ee2ba75d7b0cfa2a6ed9ba970851c959656e0ee09f5c43b323363cae4a1590cbd8053dbd9,0x19f713f3d12894d597d5b896c99dfb9378cbc9961f5e3bb2a3a813fa6c4aa6bab76e0c885e77fe4528a952ea544d,0x179698f2868767dafde043a4f10bf12725cb3ea1d740d905ba8a1667309bab421a120dba84c72f784a7cb6b8e72938,0x10e41122ec6c232f14fa29b6f225924de004085bdffdbcecfb6af877886496fc2f0ec571f8b332ded478b53d69c31c2f,0x844a9a1002a67ca8dcc457edfa2873be17eeb85e7213e387629b70a325df512023d96339d29919b2d995f6df79a10afd8,0x45119908bffd98f55500d67392595ef40a1752ba07ebe24bca34b250159e85d563f234a2d0f793db6e70cb3ae80f8eadf54,0x4995a06f5fddc2978692d2c39b1a000532dcd878c33307fcebd23a347534f7e903ba7a3450fb43c5173d5b82597248b1c1948,0x28551ba29db4342e8fc72d409f9c4eb646ef28619764263c3b597202d2b00691917faa89d1139644ba5e0dd16339d55c8b54c76,0x20c863f8765df91950727131e22fec5fd068e07c47781d114ba5b77aea3b87f229286dd0e6cc149282cfd1bc5339a4ae98839d6ea,0xe41c56364cbf14e9026904b904fce1ac17266439dc58b57817ff69dba599f263a831e7c0d1963e26263107fffdfb63052502175f9d,0x1238fb905d7e5643784712b8344db14dbdc939d5ec84cc271e6c173a0764e069350fe0b980c74354c91ffa1cc1638ace1dcddb5beab86,0xba3fbffe4f43075392636ac86aed895b3f8d762be640d3c6aaf80ee5a51c1fd15e542c186b4678e9761129841202ad2507a2f7fbb437c9,0x5b4bbf4917404c9c14ae12b256646c939b2abce164f3a70dad9ff1481630e6574f888e4aa95253b913dc0aaa2affc45a52d553e00c121122,0x47b17f41ec5a5a9cde4ce29c45ead56e0bd3555f6c9492cf6f958a789ad57846d69c4a5ad39fb6654d4af3369dbedf2cf1904b03a04dc38d88,0x27f20def23a17297b77c19e56088280a0ecbdd4c8178683afc50cddfbdaabb321df2b7cd27c8d1b88dd1803c40e2e5a984b7aee5d9f55509960e,0x1fc5fb98b7be09c786b3790400b6318146fab6dcac5d18f60950e609372daac8fe8726fe8c4db0b91b87aebff4660c0854a4967b98dc77483f4fdc,0x1bcf8816646c9b25aad433e43a54265cf4fbbf988066ebfd457c9b4222319ad3b78a6668e3eccb8bb85783352a237ba228320182b55938c9edf7f51d,0xbeac3e7936876983a98d3d51df7f75d6a381b76a7e2c650c2a5ac0a09b4e8c0e686508b3207bac2947d06853be6ba12a8be0c2640893b7baf15f52b34,0xa49b993b3cf23a6f1e46a42fad0c62fcf380967f4552bd2c946f11204a69541267a75f7e026968ede5f1e348bbfe29fc7c4a4ec4521a7429cdfaa870ae6,0x53db9fea64920caafb25395d4c30cef776b04299fefe92b03eb37fbb03c4de23b748bc8c4bf15bdaf9c1d4e322582befae5013810fa73c9e38458320f80e3,0x512f42dac6040f2d65bb6079622d02c347dba63e361ff64ce51640d20346ad784f63610218c6612149d39db3b030c5ee3c3c444a0efd5251ab4579fd3b4b79a,0x3efbeb35b0994af73a20420dbc4eb5417f5934e024d795b9d9aba00c7660608b06cc0921384ec2bdcd48f4c9fa51468a42c95584b0bf0c0cacb6f59dd90a3ddda,0x2a7bb2dc688e06316e39d39b33b9cc71a86ccc99d24581b3ebbcdf122b5826f5aaa92024bbf1fd14c269fef7cf7680974e86f16abac4374d6e01b8ad7153f110a7e,0x176ace6060629b141a7d9b0cf6c8d381aa841dbaf93a8117ae02335843c99749e295dd891ea5a7b74691caf04a02bdcdce8cc8ec3f35d1bfd42b1533046ad2e2c3e09,0xec6c19d254acc125870923a62a79024298c1169b4f6ce06371effec0df238360dd37a3f889cade2aa5040f6bab876cf46c50d9f97754ac30a8446b16c8a66c514e31fb,0xcbf16400e5f05ef2b3ecd4338aa6f0dda14bf5262799c713aa7b4dd361a2c4cbe2c86990cd19b3144fee1a720584d97b119323e68f087b6bd3244fa2b84711a4092f8759,0x6df9bc11f2b018ca66b54b8bd0063912d8f93b539dcc6815021010defb4b4fd831a67b674b427f1183cc571c81eb50fdbaa06978f2dc00755b10fa049a135dffaf77f9559e,0x39a3decabfc6b8c73f2814e7e71145777529f497e3a43458fd08d3cbf64c9f6b20b19b45e5f8cf20cb155fe615a02cf66bed1b40f9c5f8db69035de06110663c43e9a5a8f371,0x25c5aa862709bd0d096a40011cfc3f2f7f3c457709366da4c599f421ba26b8b5b45703d2440191541ee8cb9cfaa6f676a6165ce4641511217d05f682b9edc3dc1aa697db114ee3,0x2c158d793849135c735ea91b60a2faab6815d5324502ff781fdb93109fb78b4c8952b0c06422dd006a0bc302b543d56d609ebea7ee9f4892b9c87a0e97c7acb9ae333e8685f21fad,0x15469a46d1f22e2cfe1203deec89f7f87eb7de0f4ff60aef7c9889a0268a9ec48895a35624021be7bf86ccb62041509307876adab68f77b5966ad814b77e70ac561a607899e5cb9915,0x114ab1722e97e9c9c4f5b8af4828b41d2c5611de02f9a7562c060f9fe314dc383f3c8425d8a4393f853ab6c9a315bf1537e048bbc0b4a2df08c1841d0336c826cce03ad91d0f41e0e755,0xbbd6fa13fb54c314e40238effde30506dbf9bbbf2dd966831160616144bdc327d94cd514bc82796ffbba61b8044efb3187a7660b213d984cf2adacf3978ef4db79776cb45b400e2a455dd,0x5c4567815dac16e420aa13b616c51dce91d30df2974e91e983bc955d611745413abe0d0a0858260474808c00c589e341b08ebac08740d19ee9a5c09c44a92fbd2d6387a90e0eadcfd3746ba,0x578cc2a201cfbddba3364175b7a78d02e898b44391a15ef5f82d86398369d702a91cc6d4304fae432c193e19bbd0354be06203d8c03d8bacd561d784a08349aca9ca59b2d32a74a020cbec826,0x3e3379afb51a832cdceec701318fa59d796704d283855d7bba1a72bd06012a8a0f4d9d63feca5ef11136821cb9cd9a439b643a1dc864ea6ee5ce326f0eba855ef07923f6e1b2da8e067406acff7,0x19b26b1873423d1b579a6eb497fc306a174c69e5987328816df689b6446a45defaee1a791860abf22bd281156b69ed2edc4db9ce29eb4ef10eabff890ba8badc5f08990ef90ff77085a6b0a272bfe,0x1175fa686dfcd8989f895033fdc14989f3a521a66fa5bb5f75837ad3794ea64ba7d55d779dc4094db766d689d054c6b8d27843da747d5eb5b8fe691209341d83edd2ff9de0d2be4dd218f39d7fb5d16,0x12e70720411ba1525f4a7a70e4b2fc303e9c98ffd352383e6ac25cb7851ba12662965d8285c7713e61d9287c5a98c8d74d3ef6a506e492b14be937cb63638da9e8d019bfcf5ce43130ea5852740e26e51,0xc02dddb30ec06d266f3fe4bd9fb9a9df70d07728fc0749562c015f3fb09ae4a2311aa996db9dc23b29df0a9f4873d5ace3bab127160826c3c427330fdf955bdd5830ebfb86fac60ee954ac0bb8873c8807,0x570d15992fff3489ce3f895033d751aaf3895bb2c5f46f9b3d8f316c9244c01d972f70ddc1c80a5930ded2543961a623ab59df83f4e04ea32caa4b79b584fd97cd4665774f5d61630401b979345d45ad9a43,0x493bf7ba666596c25481844554459df973f48ad789f1f583ff397a63fec425a7ef79fb91789f1543b9c557970ead9bc229deb02da75887eaf88a5ade9febe4060bc4647355bc4c0830503aa983c4393df5fb2e,0x39e262f4d9acca35f9ed03e4eeafa9f1f1013f24bb9d3e63e56aba95f8926dc6cb1fddf7a625db84f886f19bd27cdbd071aedf2e5e5ec32b220214197242016dd2e794994538e56d22e84f01822377179a282749,0x2c49d6c3e0ce8c9316ca087c8415fd05307cc3499638beb11e14a8a441daee962e284c9c7b28ec3be26c9b30c9ed9cc5dee4d2758de1fa26f9b86aade2180b3fc361950b1ed5c40604504bb254b5dc8c857fc60ba5,0x1303b7f5fc1279335636c10bf36f96a472d962c3d817fb050300f87673c41b65c8d17b217b6cfa81131337df11ed612f068a897147f036f3f29715fac68390ce8a361987ec95a250e720005549b4b68216aa45a1f295,0xe3d4cdf83816b2145b84f790dc5416ea6a43247538cbf695cce765af50cf4d9c7c8f3123828ae0420d9399b1b0f14c60c11c1446d915a7ff1f8c86244d6061497932e223e1965e4d8ec392ca7a9c2ff619717ed85af86,0x9a6f76e906b097eedf1ea0262736321c8b26e8fc49603d486ac57d7ee98d16834511ada72cd54908af08737f6f19af80b1109f8524277d14f8107a3399954bef5485ceb563f98b37ef916fe2c939afc2a7f79064b01ccf7,0x651a669b6e69bf74eef602f5b824f2187544a94531694d1cc1ba4b97cf101826551cbe96c68b553979d7fe6bd1534c08ad72d4b1e782db388b5b3f61368204f493f6dab567897441fffaa3347267d029d2bb3cab67d1e937b,0x501e53529ab09b56fcfc96ffae735529cff283a9721e1b14da5424a2a324e01b1499ea4e6904182a2fd07664c11819457abb4f03de87b598d13ad47677cb2977d441e383082b3cac3a56f94fd3a305c244042b1103e1e0e95ce,0x3a44e0dccd2ed60bc8647c8c2327fe66b27757b0017e1bdeda536d6f114f66cf16294dbe51add8a7d0b92f9051c860deb30b521fe6cab4beaa760c3619735fbe6dd0230b2d550c6278224a4088bb9b95fa8c4fa3fafad39733202,0x19c8c5f5b3dde9081b9c57783df9ec6bedf9e1c8cc9d014d3dc16b387ba59d13b411e64231a12e14e6389e7f172c24b80de993029cb04ce918fc91adb2ad05969db2d8c7f60ee269ad0182fed5b084e75961be5e531872ecfe27c25,0x1832769321b900f6cd080177047b851242b21579dfa6af77403c09cab659c8b603d7fd2e376fee0ac76ea10d0740539cce621e7f3c3500a403f087983a4330d543afb1f029e300dd27eb0d4d944a21fd48172a95f00f5b7083008eb28,0xf9e99601826f76367305c9d7b179983a7385046ee6c26e9e3888347996a73fe5dd4d0d296fbf803c549561112e6243bde674b86a3467f0b6acb1d2564c8fd7a06f8f33d05e1135f0925706330be27736abe393625bdc7d3dfa0d4b20d3,0xc16f79d8cb647f4c37459df3134ab7831881d751502cdf6d0e476bb2bbdb86a33be772c47eb3d13c3edcc5ac23ca2ee70f280b30e7a1528003f208cd6f6a632c654fbd3617fad19f6af639da15b9c19655dd1c2ce621f803d8bc5f760a0f,0x9ae07ce33161846538306304ec38afc0296fd7d74a314da7f77d33babf3feea24960f42559ed6641a51d930eab85d7c5ad94194a858599b2c614ee359949a50e0f0375f07a4017e6f22de9999262cc1bc40a98c1f497af2fda61284e210fa9,0x5cc4d2323e6aae5f9b3faabf96c1510a0c6947ca31f2f0a34e7b0f10529a8e60604ccccc2a3da6a706bf4271bfc2cb4d4fc70c416bd440b7a6e953b5aaef5339b846c62c4208e99ab9c17ce44e3658d6b5cc8e0db37edb0be460737e169ea36e,0x2e349fc32b005c97147fdb3be8f8eff0cceba1b6202f37b8dc5353403d5fa7ef8e2ead68f7800b751b3e1165d695e880299cafb5d8c113bc786330edb2d5ae8391e427190be00290e779e089e6b362b7c460f780f2332777329fd6061eb6fd0254,0x2063db9e58148c2f038cde435a84f539a6f8032b614b56efad6d211925e1e2afede1555710cdb9776ba237bae921a3176e60842c41dcf1d819cb306396069bd0af6ee6178a4459acbdeed2a0367037a48e0934b37ef827cdcf9959362e0e5bc612de,0x1da6d2f9efa44c2231d09d04b3454a37ac80e50cca9038d216ab394846abdfaf42f5f2c94f28b4970757b5d96bc42b20a207a6bfbe3a1f8e1b3bbd8d8dac595a4cf447d717f3a7923fa369833f09ec774a000471cdbf2e04709e12de08db4a67c13093,0x156766dcd3d810749ef861d9e6729e528b94398e1e1a5c037c59a04af765a6bd41b3f37ce39bc428300dbbd85a8388e368727cc0344b77a67e4a7f09bd29ebeb58d2115aef861402982916d17a8e07e6afaf2b41d4460df3b88d110158cf8a63335fcc78,0xd99ccf64b90dba57d6849f0a6887ad4530c342a694daada5f3511bbfd9329c5829957d8dbfbd7550e5943746c64d755fcad0a4932020a67414c0133c13084a909ce4462cca085a40b6183e2e274b3196823a0dcb7d526fd7c418634b4e281d70887523c5b,0x669cdafc65f7c0c6c342fb4d63f8c0f5087a19c063ea05f9d4594a477576794d476f06041a68d5d2205e99799facd3ccebdad3c308a7f63da9df83e2b6cc933faf5770ab0241ad470909d366b76a478b43cb0af402bc276d0a22f94d72a493babd6d135e108,0x67a13ba533a4f5dc66eaf9f61380b0c3e881a66a7e4b22e6a1a52068bc03a77059f4ab46f647c0f7dd8e66b06e08d720be056fc16c26e5062194c07baa7848a3994b081355c66403c4f1059f0e841c2705ada44b79c2f49e94bdb62c1ce238896e143d0de214b,0x3093d2746c036d80487553a70fdb241db436410451c9175a611b526f9b8b4c4591623f84f8ada2edf4ea3d5d42873554ccceea207389186e1c09368a234d7005c774ccdecb33ab5558af21bdb3c1545bfec7949bf9de269e35e90de9eb389a1aee0c9c9c1f52048,0x1b427e22a79c4efc83065c9f8d2480ccb89c4daa2395646bda803128ba8c35c5d7e1405b25844e8bba7b5ae56eea161e1ba587607f749ab1bc726e772d32c9db5bd5dce8acad282d9cb6ea3b7f4255c843183b5f06a867270d1f394101790491ee93e72e2f8fb19f4,0x1a1fc03a57f1a5bf4ce8462b2e265b714fab7f01ad8edc645472eed66f4b5884b2a016c4ebac34965308a35721669a31010e681d6539f27c4b1b70a8409235d1791911d96a783c3ac9042a1c9798e63570a61964b0306c5300a31b57e288500fbd9f0d6e4849f1d3a93,0x17116bf05a828a52a0770592e786cc71fb996ef44c0e9a688be8f2249369b01804f8e890843c3be3abbf3de4ac4b196349a844bef0b3b30037b7dde14765e233bdc619f6bd5dcb57540154bad66d7694b86927210b306e4b047c293a303759ae430a47b91b152c03e8d28,0xd40955ece8cb3b559c96b1d5f2f94415f83d09becb309b74d83bef37ab99454bdaee131a4eb7909212340cb606d3af983c362ba61444afb25c07f948fca746bac89f3b23d5c992d73fca4dc0f9399f06e8976fa304a46a82bbfb98c4e5ba5976e00b812ed28fb3bcfef5a2,0x63ae3025b5ae763fe137da3220225ce6c60421fc9ed1b279f244e3a613433df8869628e078889d37328393f89005420ed89070f380785ffa273f647044bc982926e54e56976c9bec829169c6949139d4b80ceefa2de3ad66361be4456d6cf5877800be426063a6206983e620,0x60a5df678e7d7dd8356f6156610ee658353a1e2581786414660b30146895e3ba6c3eeb473db3418c571b04b212f921328bb5b3bb0000cb189267444739a73641e5456007cfdfd19cba3f32f7c6600d6f9f00b03bab5575c9545075906768706532d2036ca42f881c34b2cd62f9,0x44cf009df4ab189b10cabbbdc12356662141f2609e607d6788ab81606b276149382abaa1fb44ead8bc0acedc69ea7306f8e379f9e0a4de83991ec210955c7818c78bb9ee15092af79be0c766ea7c8dca02940f6d5f01cf42d9e076a7a1e5582ccb101de9950248f3eb42ea951831,0x26ac1745851121c6608d0e24a2e0f47ca19022a24e6a4273fc1429cd561177665aaf769e307821df624c7e7a09533babeb6ecfdf514597f72da7c944945e9ad5fe2d832c42ad8740662be6a124f2ce077f9aaaaa17df3b9ec864749160088580789053b4d07f77d2294902795c11b4,0x1276f534c10e2bd53ea29b2e03b537fba12b217c0c51808f625e32900ccad639915e73ca97405efd356257d5c6fd4e70abafe2b32835be4f07a54a1151644b008e32bbac2c0f78e68dca8fa857f12d49a3c4be8a130b4127b8cdc09071c7a35d17aac0c8f3c7a42d414b3951177ea2ae,0x131446d01abee396a8acc738eff17109c15b2d7ab29caf25480d4fbeb5ba1caa9cd87020101855f488714eef8d859a7c1bd4f3cd7a9672572ee3937bdc9518e45e3ebc1cd43c5a22c6927982d12eafdca83e51ac3df52fd7cbc7885429253c1131d8e2797259abf9fe9c07d3b6120af57b,0xefdd1dcf3ce2bb9cd570a6760ea7cf46edfe5e6999b7a3f1676952e91d9c43a9851054c0b509431589263c67edfcf62b3ede7bc371b97655a76723df6e9dc9c9904de46f3266e598c24e02709668cac9d407e918db6495fdd95257b40ceca0a5a05fd4ade62965b538022c5f888f3c7bf02,0x949c4f58bb2b6d72172995f29ae47f07fe4bd1d28f1a4f07b0ed467fbd92ef33806eeef7059aa3a9f0bb6823f592d1fe2bb5d78350be450932e36257c1f88a20ad66c4ed4c1de0ef283f0954476b55e6a31f9718715590dc2c6fe91a9d15a86cfa4b842543e633892c7f917b79bfc7098b3a7,0x75f0b28bfd02541dce323bc5cf8d17601841e6bcff5f6b3fbb0831f062d477d1d2794e7848d95f97c0b93421cc95a969765f549e156c363cb43bc4fd7982f651505c01ed0a1907ab2bc6fa49366f8111516fe439eab6a160a3a63940c4937e8ecd10957c37799a0c0b847dd762cb24ee11d22d0,0x3a6b4e69c22f2efa3c3ba9656a122e89f633a99ad259ccb6ffc8026575193c3fcd377037448dcca0829f73b0eed96049e5e9564a3b5344e87dadafc569060a916d5adf2832707069358610ee9b73f22b6e2d18a8d6b181c1f80fcc868604cdb20a1798c3bc5f2027ebf26d79e01f68ffceb94d21c,0x355cfcacd56358d714d0bbd14607f82518417f7fe15b54e9935782107c80667e4870a5b26d970f74e105730c7c47a354c275201434987610dba2795c6c5eea8f9cc216247046cd10a7a6ed20f539e8f855e663e358821b201a608f0d0a19da6d5415ebbd32aeede32a334ade0f2f6d35647c3048980,0x215b508541e204878ae54f738bb5e1c4f6c6a19672d75da7d629f1a6c9847cb2095b63340b77f9dcdeec97f562025c65ef0dd167d5aae20057fb217b2f46d0b5f4cc2fb0a06e11192195c53c2d9be622e29848729ab634371b954a3e86667a30be23ddbd0218d1ec855084c73f24da345011015d64bc3,0x11ec3b17865465c2fd37af5d7b0dab152fa62b47f0b5b393c4203d6c3daeff5b7ae922c5da15a9640ae90048a8df1a45baff7bae3a9cb37b6b7976fed9ea5b3841842296c346d57608a7c12867fc59e5f5bd638afc2644a8ba2419e1efe518fd0145f9c583b19bf9d4ccb61aa492b0bdf14675d5fdfa014,0xb8cc0c02301da982ec24dff59ce68222754047c383a4f3dd0cf2587efee41488b081fd5d52ae07fc3f97676d05c22a848a8a00916c24a3603fd3d0bb211cbe0789672ecca6aba055d77edac2bd638e004087740f2d19aeca9758af583a6c7196e81f14a594718eb3a2cb870b2b3461f320ee326af789cbae,0xa74e1b25c356626ed68fb2dea4af727ed3a37bd73694c6f365983ed9454acb90fd142c4a8d27214b538df9e8b66db26bafc51eb5a25cec0709625816c1b547913a19a5b7377d50db3b9e578b0534e7add98300b238f17ab4534e9b55894d1f98f2e30595136f4d84c763acfcbddea2a571638fe159ea8bc250,0x5c38332ce03739da53ab799ea15f4b32227102800d67044acb8710261a82bb90960d9ee8b9ebdd65cbe2302235f56f348aa28736b506fab90c37a0091f444ec48648a9d3756b50b6e21523d31201a5f4848a5292708f6e4b1b71c817cf7562a3d208def6472f91ab49952552a48f008b325104374c0b0d58b440,0x5263b1890fef35603d9dd0cdc128a908cb713b3102f8e2f9bb3cff71df576c81dfb003fa6ce1a7de265fc32218327cbfe42d95aeb135b473cb6584a95366fe152c63540939102104b762c7fbf33a127f07666ecfe54cb8d9cffd1e76f2e7acbfe24186e075bb79b82ae67c838ae325ccdffb9350def41145731bd1,0x3086f7fbe230535c219c333f27cabea13b7f343026fd3c4914b38fe7f1c45dbbe2a3859cd75f956c8b41b42f5168c7baf092f0990674c6887e7df51ff56458d280e94d77e67e767cab707a02f5fcda2269dc71e8813ca5dfc6ab19ac62870220c2ac678e6d0a7cf2b3c2e237a33a34d4fc3dea4c76c2aa621f12139d,0x14c4d4896561e2801b4370332c379420fb028b521aa1e0bc64d103303d426c11b9167fba638c1692e19446c1ad2841c0e868f83be55afe13fef91c483ad2512fecfce8e54c6be0d8feaf6adadbf1a2745a586603c07c3997ddc27460f53eeb0b039bd90ead93fffd9e897f963b9ea4d4eaf6e239299cba2dff69d87a24,0x124759226d2c310d70980b9b3e36b9e6dae5ec24c3657b5f0d918a1a5a4420a36d0db244ed680440bfc0fc8ccd3035f43f087b93187887da728e3e40d3d20dd05942a57a93b34fd8dfac6e8c5680cae0aab35e065f12a7d01366206bacea915ee5230e7ea356ef4ad6f1eb1ba0379cf11f9d7e2b672893b26cc456b60fad,0xde6d3a2e456e052bce11443d20d0f3631d6a0c4bc573dfc508bffa3b3185d318b0bb4e4b10c25eeca3bb510a7596e47ae07bdc30fcb7da52fda198d0c1c58cd0ba24c4666e90c627fc6a2cff676c4dcebb88c6b8dbb1942238de73ff4e2424196c7185e793d12edc2ca4a0d5a3205d2b1b6a4b5bf6ca68f6baa52a24e622d,0xb50f0cbad5d23d400fdaf7755125d45bfde044167035b5ccf46722a45d42d3129fa054921da945435f490dcf92ff26e5e01e0f2f3d14fc415af3ac55b5bbb972ee563e05861ab70e0c9fec27558d60501afba7db2f3c853bab957ecbdd65f27464d1c697614ffc3f715cc5113285ea97697c645317b6c69d0bcda1955e6b5fe,0x5345299c2cd8aa63522b6c9844c0646ba92acbbde307e499bc42312156df1d48fa3d57462a9b66f475698eb52bc1d67be0d417c43b1e10a939c92ac5803ede1311d32a51278dc9517248e86492c8ceac6c883c112393602b8f38f0cfcb7ffd9b976cb7bfcd60cf18fa1ba19e191db9ab2db713c13395697a20965e64dc292b889,0x45d0bad2e5ab49b39d9a001c05aa976d3a32bc33513a1578b606e86d331a6cf845257fb3b44baa24b12007bf1620fc3fe6752667c49e15ceb9c8d09321cce1bf2634124f0541d88e549b09560983fa14421aa0ddfc5d551e0f52d140992028c498e852563683423a1aeb8d128e4c4499a54e46489b55f5dd5f8d4bc58b365625cf7,0x37a5526e75ed8ea08b274aa4301ad3a18caa7ae8789037a9c096776028d387379cc58832aeb31d3a0e3d3684131d8d5c8e9019ae248ea79455b3c04b23cf91983e43df3b275c0776c7c259249a49de091b0e80d2ede04742c2ca16db24484ccb5bfa0231a8f921e3f3a432a453136ae998fd06ee78d615bbb38e298eb9919321c65c2,0x228f234e0847ee8a4c599907eadf260b0277753ea600b4786ac63efc8b90c30c0dcaa3c9332e99cc64d55287817861eb83a735434568b40439dc3398d6fff42044e95d70f6b681f80747cd68a58757afbbd1ab51961baea3ecbd86a463b501de8bbc02cb1ab7f59e721705085185053beb6dc6cf48a629ce459c3ec223888cc5a30e51d,0x113d3735981eb642e7fe7fcd46d902d003a85715c1b8964ad4f146b25ba26da4a4721aed955514dff136864ebfb8ac81af517589d7598e6f4a87d8f278e6e7e71f343149553663619823591e9bafb872e56569b847c040bfe136a46f417198dda6cd65554a75705b86ea3b109eb9a017b2a6eb7ed189926f1975f8307cc2e60c72fd3884d,0x922e7ad8cb2ea60c22be61d8470bfcc7dde76b17d5aa43a344e4770241389a9375c7cb2c7d6ab403d6a5641712c8acde01b02374b8d920a5ba6082461faf32ee72a15dc6f450ac8e289894a266ae9295e233db53bce4d0bbc1162f5d225927bd457599b91ca17809859f909579854728ef78ac915f2abb95a67fe1bec9fad49fc0cf8a4fe0,0x924bf65482eb8a29a660b8c3878ff059be0ddb4d8b377b7dc756a9369e95f0c6501fd25283db8b06ed525ee880c7c620cbe2490b85beca5a2fa05055d696480e9093d1d832d6c5b8822fcd6d01bf8a03b916c97718ea28ea66ca83c53ba11cfe566bee4df72b95d9f9e70deae388f0474adacb9c6fff1a634b4e0dd058a3b75c291f5141cc1a,0x531768cd8609a0136b4530fc9d05d153f5cb39879debe69b09c5e69e73ff820ca97ee2af2fb2f524b35fdafe3fcc4246160cf070da7606f5928ffdd87344e95b04cb3ce4df657db3f65fdce6e934c28349be4d352e5f6695b76e01eaf98f895b326b35bec3a5fbc63440e24a53ade5fe85380667566949bf8c219934ef0cc201814e48a9329282,0x50afe438df3abc1f565cd7341b672141d386ec6b9bd9a567a09dd54c8cb0bd3ac83f51750c6b1f08ae046613d40635dbc4986da0be51df5f7cce115cbcd0a7d1bb47726678454f8995597724f6b706e36ab14eb11f4cbe8f9f17a60c2b6cd216f3f5b8e2619f2acd9db11aca7fafbabcb483c15eb639c87445c0ed415ec1e1ee6b8a57d85cd0ad75,0x35c007e41d28b181ab7458acb8df4cc23e55a65bbe1f6e5a4b268e26adb30abad2c8c356845215fc658dc23858b7315ca0de9a0220084324adfd58ee28fadfd58e7ce157e84541407006956d91d0e53d332ce03c9db7a703639fbb72b5bd73108ffcfbc52d856e0cbffd3d90013191800575d2c677f2c6f985efab360ef14134eb399248db20cac226,0x23100934b650f00404093c73fbef8c8bceccde8c1ac636fdff4e650a8c789533db599d27a4f80021fba3681897ef2820ddf7c75646e29a00e245e67ab8457cdd9f6305d6b65899e6211bf2ef24796cfbd3e96b67f34d3b145348c034cd692f187ee82e25d520b6d94ca5305d4d5803cb4543b0d5d48d5297705c5b461db632743041f98517067fb05ca1,0x188940f99c58685a0ae7806f47e554ab6dcbf7e1b0517e8d6cb27091c001d34769f63975a70ef3f2b5e6ffa30060f7f625bc54075d5bbbfa8842753fbf467196946c0c41b282ecc56e90b1561c040e02acc7ca9313bef79a708bfc9762b7f0d6409dc82a1c467677e7bc4bfaaac3f17818e8bfabaa79cafc062e3c183895f05c494ef1c795ae2dcec2edeb,0x98f7568585729e7ef0a59fa30f6c4486697cec2949d4700043c26366d04712ecc8ba9128f084ba1363af83181605baeef8de7cb075bac1209be59e07a87ee92f06f8ca2e5392275e04dc4587f6e359fc85f1f85190d66fe1fd250c0983659ed4b0c9bbf30af63c2395de164311f4b20b95725519cbfab331ba31cb89b5778297e55689d64010078648cbda7,0xbec457c819b853b2149f250c1b814ad995c1433e6aaf87cef885fa699b04b9b3ae311b1bb83921ad6a391bc45e4587677693d72031bf9bb5dad3f5100ac10fe4e8c7f342bc6ea8d3949f5b03c4f64f904634f91ead1cc22eaf8b519655d5532c22fd1ccb833b10697ab4aace7b96ae47e63b1b68319400e04eeaa89623663434d49574e4a419a53ca1cc8f8d1,0x49e76d74553248ace71ceb477973dd831c5c2f845d8f5b6040549149e18aea80ba62ee49c27363e13f4edebac5147f12458eff27301f1a0982af654241e25ddcba4a9d4b7d92c574868db53b55b9810583c594250905b800d550e4c4d3eea1b8de7037280aebfa94219b2683ee3028f803b098354720ad1d4ec92bebda39097acfcd80aa924c0fd01ec7b6ec516,0x3608dd24e27c1a4e0453370970ff5b2723f69cafbdc4b2c7ce43b2898f856928845fb95933169fc217dab46870759d42a5f41739240236e07dbe7a210fe9bfc2e6c2375cc6a046f7ea81a63d82b6305bc42b0f1111fde0ecdf4c81cde40512ba087908611a5af39061ce3ca7fb085d9955e6248fb8f4071681d104b0b41af796a85c53c916d53ed65ce31030764f6,0x2e96f780d0a91cf45db94cf9990bdaebccf94ee07dd3127d6170426905bfb75d0084e7864cb317dd33030a2d68132cda123cd1f25d94bdae3df097533a92390c2b07380442353aa277730770036f910937d2d0836e6286d3c7b40f81a74c468b532e37ccb1bdcee0ce3bb4d80ff7716306861b0dba62736bf74970b38eb1710aba190bbb0d411c91ceb4b73d354b873,0x14cb524ad1acdffa25ca829507c05fdd06aeb02a9fc1796621f3f4bf3f6029c46e52d1400114f96da025ab096450d73cc8af82eef9429cb9aa4ec450f9bc0f21ae143c75fde35f007c9467f094abb10add9bbacf510ca24c6c61e6b83f349aa11d8f10231d8c393fe2f1208073c57538165fe741dbf7513f9e4f6b14ef516f7527547d050f07ec087a7182762a6f19816,0x157c7b281eb2015cf32f0dac0049779d19f9e0e37ecd21c82bf2334af15211e91619bf1796d32a0beccecbf806d2a1969b2fb5c13a0c92202777104448e22ae09eba3389e493f6170ddef6dd2cc24e9295e9c8d2e4ccf36a59f249fb371dc058a696494a401da22f4263530959598c4321bdd88c3c1c79cb9a84ac24f4e7942b0f4b10b3ab647171f311d30d38361b968ae,0xda241e4a2f725c3592c892089a2e8f18be91eac46d4e7c17330b5728bcc1565457d58464dd15d6d46ee0ecc3be3204ea9d8021d472c6a512da211a7d9bd8d92289b92f4164bc1d875112ed3c3e25c3eac5943d0702be3c4faac99878da6253ccfe686c7a687ff97e6b3bfa03c99acd7e82d1016b0513ef57a5683bd3981ead828f9886079d72e192dc1c17801a6c6da5d535,0xa542039d5c3cba7a59d951f31cbaa9f9666ac0550f38a9a3c3d3dafc63a6478a8ca8fc2dd8733f69cbffd39008d72bbd3749b220880959a10076489cbc679b0779a2152d2867754cf97717a82117576f96da799b313e95d015a7ce289472399d536097d490f4d5a93f071e5c67749580e4eef7f0466ff728ed6c56feb693cd24da19b617e783fc22cb96e6492edfbb31f82afb,0x5fddb4796bf1623d872b7d4bd90575adae5657e6072e688861d5d77f0c7a8b9286e031308ae151e54e2ce755d67acbacdd833a8e1220195981a64e612e26ad3ec26b08d30976e8e4af99052ca8949b1ff545ca010dcd9fe830594dc15d6a01b08704942888c00857d0188eb75de0e0205b72934a1c2e45ed86159200b7739f866f4661cf87840fe65a91ddc45eac7fcd6c8f6326,0x3b2eaa424e2e91e549c82bad263778ab1a9edf21c6291350f0f017f84858286c18ba8bffb8f673e2fe4a056bca94d364da86e4ea95e550b3f6ddc89bcb47e9dd06a8e8dbbb6765c43518aec81bb8a3bfc45367c1c9a6dfc42d249b1ecaca226facc553f2f5d300eef0f0a272918718b5d81f45f5b4ea0beeb9958f0853eb47f6444a86cea020cae320fdb0c55e7f9a6864779efa33,0x2c3ee8933ade9d46ec4c66f90da297b8c6169a8bd25c4adfbab50f7b9a7208696abfe1da6fcb28053c77817d7df2aed6b12cfeb2e28e0bed9009c561296c4bf93df3af6b05c0ce7dfb76ee0080e708078a042304c0b65c58227364658a9c7c256b316e41e60c10effb64db9867d9a40baaf17b1a95c686ed444febeea403b8999aa107b8ab84b8536efbaed75e0e68b901f6273bb673,0x289e7fed3558a01e8f26b3d30be382507d55c30715073c36875671dc0fa4c1ddd06c126031a1f08bd71ee0b70c49b5b7214c838b07d294478dc3616c4c5dcf2a4ed1d1bad44b5001c7a1b829bacba821bc9b3a31da2b02ef59e7811ebb4e51c3e427da69440fbd59c7bac80110c38b7b2fa94d0b91c5718550283123c4b513db7ce70d88ec23251055d9c586bacdf744dd860f9b7bf078,0x1a4a0bc3f04ebb4dc78afc607bb711c73d2c8d3e992d67a3394f46a4f2e9256ca48792d5583d3a7b6ec2151803e5e0a3cc861f2f4e291bb5e6cfdcb5e28aaa9cc56562b06b5a5981d1f32404ee73605ebafcffd2f0fe6dafb977a90e839fedb420cd48ddeb822f1a0881f9674c62b31dbbc31517db59bb15b02230fcb4764ef10398fdbfac9ba60362dc85ba357306a232056aeea62d4bc0,0x13048cc2fae08c56787c284bfe860f6038967f7045531ef90db9b16d24e69b99c80d89d8e1710f60e1e083cca96d802baf9052f1cfe997114401dd06c0fab55602b665fb4a85d76ec4a728b68bcc1a4158cb5826cd304d89a00ec7a4ba24bdf4e273cb00af2207658bfb901aa30681ed47c824af9f9816adc982771abe1fd38a26fd4d2c3f5533a56ccaab62533e04224f36d5a2bb0cf904de,0xa5d014529cba2681542497001ce39af67c4c8f1ce5232a38ffe0374e959dfe1d31396f115c135bd0b59a4fd88ba6552a735fab4885419e0b19356a0f857c9dd23b6e1810e16936385313b5fb3230c35e395d787b4ddb8d2e76c9f2df6cd4b97a87211c47e07404beaa4a6dd0125486ddbb2bedced431609d19399978189b481ffe88786ca4686bc36723612a4429982ed50077687488f49c129,0x7c6f90b77ac504b9d58f412837802e06d584814509c6833ec7673553cfeebb355c5113a0d0ec48054844b4ea478c3f2e3fec939db0fc8c2c8f730b47e737c819c3acc76740ef642865c357a61d743192af913620b5912f260329f13494301cf06701f633ca2e989b55db775b7de4b23fa08cd1bef8eb7ae8bc02c2628d5a55a43a7524c0a12940a86f324149b7e5e1527e47e68df8df39dd581e8,0x38b59ca8370a65baa9bc2c83092207d0b45e32a6b30674a823a2971f498112e3070978bc188ff29952b6ef638b703583e1f21274f789531e65fe4393cc288660b8fbf088a41dd310e4ed93de829824e4ed0f94ae514f4226cabc0f5c4ebd96e28e9dbc22a0580aa0881b3d681b599e8f0cd5a2549b370e8d071875d9451636e1da834a7473153dcbd024277a10489f5fe3b5a655e0204c82e79637d,0x3299fc58ae442674a1500aafe34a495d1dd92ac4da31dc6f81dc09964acea753ad3737ff78a0b7a65be583c8d8c42e9fadc675182a3d98aad6442f2dabbad71d382d66aa15c4e4b53f4db8c61c91fbbed6e4fcc05f8d81349f03b6924bbfc3c3aef5fe5f79bd87f0c2ea38c59a0ae695e2b4bda52c507039707cb74c245cc4a078ff3da68098e87066059017b1703f19f898f0dd4d0d0c3f237d01afc,0x1c830deb7510b347a4869c9e74d989f0ad478ae52e1744d0a0e99a9ff7c0d473eb181d44c1d748c3295dac6a31e6d4574292269c7157f62a96c833ed32521c9b20558d66b95d57c95f8752e154cd7ae640aa66346045285e4e83f93957bbd3ec1c926ad0036503d4d9a6db0aae9baac03412d625844e0ca680092210826d6f14ea7b945ab21620a88171715830ea60d689880cf025ac9c4fb94e4e9aba6,0x119a55479ee7205d7801fa3319ee2ac64500ee0e3f0afd17abed97dbf457f78013d8e9f0e6427f2fe60af127691e17e601a891250f31d3d2f273fc05040dd9fb93bd54e40365bfefe3b5b472bf9527b420495e342d50eb23b0685f3465fe99a2a4d6bdc065a1f9acd87203e96e8ae300a9e027edf7ae58d56b6c4f154466f4788a88fe72e7bffb878bdd20d0aab484a9e7a88961275d3e94d78259bcfec3a,0x1048a4d407612e928220120572cc60990217f2678bf16138a48a092407bbe0385f224631dec0ad7b939efca68bfc3f58fba495881aac50a211365742f0bbb8731507654eddc36540caa93017d78f2ca20c94e2db2d1d3511d64aa412101784d5761c2a8739084797d966acc7040afc7e4e7cf39ab3c9b3f48dfcb9566b6affb4f4efd5382e9016c87c7b35ad5a5cd01e1046e125e1621864555237635189e2b,0x7af6405ca48f6a8f48be7f9f6b00477bbea98c27cc8daee0635377692aa7b9732a8b5af78b789776e5622947664efc81c91ddc0f2e7dcbaafeb680b73ab1fc4a9b64448acded49a4e4e9af3060dceb9c1aeb7bbfa438e5932312c39341b433596696e1cc2204d6c7b3ded42606c378ab0d121e9237cb13f037df23533d19d210e9f0880bc1d14831801ff97810d87f94886359ebd8a68850dc59cbc0fe7ae2d2,0x4b20a2471ca16d769772de42379aea65b8de675f67d7085274c75895c3b4dbbbff7d3ab2756cee49dd63f986bd07dfea79fe2739462621f0b97fbe957f8f70a9e36f4009eddfbb9f7a61be5e6efcc8df91f1a18fd77fe884e5c704c6dd6ac6651d1db177f75fee7993392d0084841783a8df7a8b3d47090d6b6685b76514dbf8b1c5eccfca4e202dd6c26b8385e66d2b670675ca73ce1070f23b50e64cbbe07c6a,0x5a1ce18e80391a92014c478f575f40581585b28b6b364fd5249fb7e4eb23c780f7cb5ccae034666a3369c8caa8b99bbe328a8474c9023f2c1c921f890954e691a1c4dbd46057d4e23e2bae994d56bf0f18f03e295a517455e2bd71ed217b3eb725ac56cc4ee58358410363973868de488a5f9cab779b0ee6c848738fa0a529742ba2f2d04d0342a39338126bcbaceb897384b1f4b73d98ffd9a4212ef3aedad46563,0x36695f0baf962179280ec740f6e64b94e8672d501f78613c433bb90938dc9ac753e4e411011fd96f6b54eebf8572307a53010987e8ddcf187f581e481e7ad732e5fe38a7066792831f52203542733358ba394bde3beac68501eba090a3045b8c14ebf7a8c2c739577e01d75fc15469db7c765232925ec570527932c5923eff94679de48845406183973c46649298ad43aa41d386402c74dd8de40da8f8b5e94db17379,0x28d0fdf6c660fcea07a50e075174ff43a33894272046b569e445f341a198fd08c6d2f180d1dec1506dccc356bfc2e2bd8ecc26024baa4ac3e9d345165e86ec22f417710ad7d489f5a365fceca282c68eea343f370025d7fe93ad610ef7de050301cec5b9ea6d7d758008abd5bd63ba9c5a0baf17ac3c69786efa47de2fff6a61d59696ddede2c55b0da007fb3282770c0bf130f10b65df0c5a8c55ca8c4e5010c91ac144,0x1022301d364a5e6345a5afb764d7a77598ef87bca0ebbdd4546285367556bab1ec2c28d20e3f7631d4c4c6f6f253e3998d0a9f4523abf78fa30925f86b3bd25b8fdb65f92ceee66d015e7f88046e9e6421511625fd53e94f24dca359bf43706b0b471353a44ac1558334915f398b3e1485b53d6ad4fc9139943b39955a8347dc81cc5fad55e70ae157cada040d442019ebce43475fd06a50dbb9df186e8c2407ec032381dc,0xa87021f61e253027d407b318d2cdda023976b864d6c885ee8bf644286189866c8a6c3f336e3637611b8c9dd30fea902d1ecfb0f798d24364b324ec0111d4b777c7ffb25555b01116335c55d11e304b757beff1580710d45135b61bfc0ce7ea32e61a46c373595df82cd0da426c6e64db5a3bc456f813685631cc5442b5979f7910934f2e876792a207ce75ac3d378948e6d3df02873a502270d4e567fe2cb68a964539ad6dc,0x73374cdbc5ed86d189286b1d3a9b2b6f45f98581ff10eb0edb2f9bcafdcc26d37d2a203f66906ff5b97c8d886bdd2cb8f9262411880d8b6fa65dd4b9667167ec211b76445ee9012adb89fd4a1d66786a73807b95c12100ba4570c9e94915774738bb5005a265c2213fdca3d53704a66ba435593a931f13f34b47ecc41419b33ab268028a923c7f8a5ee24a3252cc950612d61a1a26bc64ed810076d7f1bdbac476525c0fe73c5,0x73ee46d818233e204cbbc51ff9f95eb0b9d688a4d3b8f6b2911a45b8152e33eb63487ef9f2592afc857e23924f6605f0e73cdb8505f576f690cb822efe3a78e4a5fe90069113b5cf4a4d8a8e2d4c0fbdedde80d7eb19e606199a68995ae121b1550463b7d9d727dc3bbcff1fcd86487b15b7c81e279b54d653f6a623f0310d51123f97b28991755f1741210ca06c805e23852c2f86d632a04439afaf5e23c153fb644f13bc89ae3,0x45b149c551745bbcd06e675f4593561c65f71eb585f6de7df9094ff92f90793cf2f78b9053873de3644dc41ef95b41dc098c946557b7818ef49ffb2150d2191aa791c951e2c1d7cc42a3785b54aeed8814e4ae2e023ee1748162699b6bb75c45c25f2e294a963c5bd2be48e6648b80df724e1934d48f54c60b29004d8f4460622326a81f49e94c7543d9f8beb091c2aae044c6d1ca47737f2e5f51e127cb36b94a61f021ca645197b,0x3f7e4e32710b7a19e2f28ad921b114c0bdb092637bebf8b54c310e562e1a58ee8abd77cd6f326087d8c4d4fad3390320d8eadd26751a5d7d2851510c4857cef9de12b6f473e09cdcfb94dd5d29b4d138d6db40427d646f322683eb12fcc985fedc4e6f73ea373126dda90ba48c02b3b884ead6817fd785bd6d89582efc18f378c46f51008f3061f0a6a0d17eb33a8e12c3ddecbdd5d92aaa4fbc5b581f3bc7bc3145518c4c28cc4da9f,0x27dff4852ee16ffa4e9f954b39b61b5c0cca516a3e01bda6a5ba15f7198e36b74315459690cc6ed840884dda7eed88b54a4c4363e7c077692a4125df6609f5768bedad791e07da256c360b1c30db74d86d120f68412aec134a94f9f1f2e26446d91c26f0a864bf7ed21662b2f3ec28fbc831f0e463dc0ce1d9ff299a7c3ec20284eaee1c2c0b205884bac851c5d68a3f51062fd07a034568df3187bbfda93b25a3cdbadc954a3666e2ea5,0xfef5581c1a31ce514c602a1de4a24a0fabbda26dd3f5f0c21989ca648592f42c5a78c3f7d3774471b801f4384be0680705090938f56c79f4d1a4abbde788445445eb716844f6ec2db5bb9dc6734e18f515c193698e064152e5e3cccd8e4f87c1236d4b644deff5cfaf6035c2fe5e2ec929f5a28223f2c0f8f6aac818140042282c1b98e3f4ec8cf79a3151fb738e579d84d29fe3d348a93e1e7f3a2f57df6993cbded45e1e5d97cac05f27,0xe0f65320046802a4a361886a6b2b20b40b5eeb0912dcc4a182989543dbf9c93155310faffbaea67a3d610725cb1bc0f85baa206eecd3a8209dc6a6f9bdc109342db20a2d8b0dce48fb5fcf4c369cf02268d06fa641d54bf2c88e22ad8fa9e9f93d994e7a2fadc19c1ea46bdedca9fbc1e9531d294fec510e13642c8234a310eeed805c28ce004c9346aa62adb4427171b35b9d3ca1698405545441bf1779c8e4723efcd0e02f989ef58770c4,0xacc73b74b209a14bf238a8774b98aad7c5f4ac1c3dfd56b780ec90d998f3b53eeb97b957826a979caf9bb6b359b1df83b14a4ded03970afa0071fbe2781e3bea013c2ddf17e0cc2472873224f0ba2e7262d8a148b7413a692a145b3bd5e225250263b52851e8fd5ca86127d9c1cb0e1e37381de5b574282f9f4a2561649eddf2a5b50a4e4500782fc73f93dac3b2b8cc549d5947217e30247c2ae001ef997f16c290670690fdf01b384b1f37a3,0x7b21b3b46661a5d0912097ba44f4c920451cd7b09997b0296b6070dd1b99b8afa6dabbb7295b1654bbb050274aede74423e5ae849a074f734da025dee459d5c53c1176008b03eced5a08034eff7c50d25e0f01f7bd9124da85a9517227231bd144fc71397371d8bddc29d78c59c7a445895d9b45723eb87dbee49d8d6b242dfaa4d7e4fd83735b7fe6912fb12ababf8bfa944706c4e66a416cc99741581087e706c5fcfedefcce416afb454df8d9,0x359821960d224975f6735ef7f99fd1ef57ae9eea70550ff15cac51e4bd084baedf048e633798aa9a229081d4a428d726344828e5890e9bd742129335a353a6e1bfdd667ffae55f161130b55c4a6b32e8a64deb17eb2561409a7de0563192723c0d059c456ddd86c96959f0e1fc3c7a44e31f11fde2397a9aec0eebaf6c8082019d09a7126219b67fc54ecdbc7ddec213fd4ba7e71f64df820c937dc3b0e36fa237e1727046ef81b20df63ab430a5d8,0x4454f8eee57a3312845791f3cdd978d91d0dd0f9c61f0775fadf08191985c8bcb8c38739e03a8115e5232431b825d9ced661c54eb7403dad98de4679b733a33cdae6b4a4edfede3174025a8ee9b123168c3f9d82a0ade4eb8065a1646d371b2c3b533dad921db1d276ac9227f7313e98bfefdd09f10ec030bdf45f65334f29eb17a24b0ca62a4a9082e18d4866c353391b0d188ef8568742ead80eac73cd41162389a07292f4e6c3bc620f5375f20689,0x2d0c3172b5ba41725c56f03db74f8edbb3e993f9f532889f340c4eccb04f998ad865b68a5d6970470067e58446c1804e6611468673c71b287b7c3c373c1b8804853cc63b3cc07babbf8f19b05ec36137eaf4a3cc55eb956d9e6b52f9c380d8c258b0c3b7b88b1bf95edf4c04da97078e8e8ce33c66cf5d588dead1a9a5af6d1a70b671b6c025d4a47f14093124ecd94dca1eca92bef9c2f5eaca65bab6e17bcf81789c726a6f914e07d1493e037911c3a9,0x1509c147d7cc4f1307d93fe66f45b8388e7effd9f64a8653318595f056b4c18e110ef532e2935a2b9d9b4df65583a067f7c32800b39a74772fa4674ade82a53a8abb867d771e457bf96a8a74ae5798097c4ae08ab1f99ebd70c94e57ecbe9d507ea470836d5c3be84e3684cdaf672c7fba585d234554e8b253187f64c594a4578799661c81e48de7c9ef5944b0ad33a91e965f299bd70b7563a0ccdabd9725871cde8bf972aa5a09214f1d0a817d085e3ed9,0x1151ea640c61a56a7f67e0e2daa0f216b6ffabbac23c31a34bf669adbd22feb0db7230f0938e367aaaa87b6947c9c43419b72f0c90f7709449f2d64d2e600271a594a55983e9b18ff71ee58cdfa85ba3bf775c0a864bc377df1e7248f5373ba696c796d567984b4c360f46f36ed2263a8f71b14639b5a38a9afb2a1351e692e34ea0dbb9cdb463c42bba0fcc4d81bb2f91b2e279fdc0273d00081f523d0a70614a4bcaabc81dd1f9b27e5c73d736d02ea7f682,0xbd00bf432816ccaf44551f334845a00c399bc8e429d4736927ea9e01432e37ba6df6c9d9a1d9591428edc4133e3e6bf5e8b82529d655d31173ac72edb9634580b1ec10145f912becbcf59841fbf4c8debe04115d05b6b147c51d85b0d2fa71383a77af874f84268b998abde57b65f6e75226a862673ef1ca203014a612a9f2677d6d4e46078cc7c49196706ff2b486c8231e2b8125e9056bb966b2507c1fee940bc6d17d312d58603387be41bdfdf74dfb0b45d,0x72803f208661e8d7e12c960d8cd03faf010a23b917759c48a4c9401165cf74b30d2fc1c74dcbbeba44c83b50f20dd609e6a979e23598a214859441bfdac8a739c560d17eb51ecfc52a0c647ca48ccfc424c9715276471bb45c4cd28fa648e64a4df2352d3b4019c34979f8b516b8f3923521f8fd5f8ce94e2aeb78b47905e33ca150a0960e037f7a83d8e1b03ee676c57ddf51a9758cb4d3893452364acc162b1e16244cdc4677848c5252c0a0df5e77003c50a18,0x5452cb0a63e2fd931372e358df4e4f10b3b26c99eb6a87e0af2386a7c657767d670fcdab94666bfaf2096883c2aac821a5ddcee18dff8f581b87da17bc497dde458df7f6d93383c1650cd2c0700dc8992df39ff79d972a4c468d3437aebac3351a5aa2b9dd3fa8e80ee4fd15b44c0c6c760e0387dbd43eba36061cdea5ef6738b44517e933192a9ae4e0abd493f466969352f7a73a5512379d31b8b55d4081609f499eafb8141bcd3071ac21577e3cafbc0b5d93388,0x4190392387a7dfc15b2d91c95df9fde6c701b4a9778151e73eb90979f8c0ba18c06635be3f1934b69e57e840a33811e3e4cde11c2107fa3bbb9bdad6f7c45cf9be149a93db31fb0c8f1727923f6dfe460df4debddfb41257a35b586339e45708734473c862852d889ef892500820c0a89dff4b7ed319fe33f0c70d317d7aec24f268798024f9fdb32f1a0635c6a79894aed24d07dfaf268f66a692df1e3702f0be9d6c1c9d3b569b7dbf4833b2ec48d4274f5ed0b432c,0x1eb631886aaba9e85efc73f3bd11805a530617348379c1d0a9262169cd2c75cdd3eed1dd9aed9510081a3236ef67dc9f08ef910055ca7f960238dd7bedc82f4427a769d04c06434800fd8865d55d48a14db012e28968d9d5457c9d50384f862bfc6dd462ed641135492e297e7565f65d5d3c0373dd37ec22308bfa6c285bc198db6ca60972d4123ad2c0a5738658d51fc0126524271773edc10a4ce827c6f99c71613ee0b2fa1281abdcde24b5e7a8ba5c02e29f4fece88,0x19eb9c90ce3d29066eb7a39d76a54ce6ea0d0f3a9c00d4c74165f40781a87af2d43c41db4c157e30982a668b04f3e607b3c257a55c9e02a53602c93a32187b34a3a32652eb0a2511704becb40a516d6ee224471ead62083c6572864345486043917c646f66ca229e54affb1377952a9f8f812aa1a65b434925fdd7e34ce936689e752a7dfc25cbece6624804f9e04094ed2af31bd808128a06f0819cff9f5728e1aa4404487dbbc1f91ba43bccbc84eb2efcbb168a39ac331,0x10d8895813bc79a940832152a8de9a323727745ff3c0f67989580cf4ebb258bef82d955bd7cf58b13ba259e34297679750e7c428ce65170d397d4d1990dbbf3a33211aa94c658b528396a2a7338f889f328eba8bf6b6cd85f26768847c55f570a4071ec9993a4e294746aa907f3a5d2adcea6853cd684a714845ad23a32ace7cc7161430f4628c215f5be9f0e1d7a2a3ec3d3c1d1ff82281efd758f77afa9d43923fa0467d012a2093315ef4abfb8c2c57b45e6a71306cd8bfe]
set_option maxRecDepth 10000 in
def upperCodes1 : List Nat := [1,173,5147961,890567325,1781224263,154963892093,4611106468894278,779276996815877601,1595496299879239759,0x50e448012a586030d95,0xa3aa1a1a756682c13ab,0x1a343a97831e4a2caa3c0ed,0x10e8d3938bc26dd11dd628c97,0x106106d2cafc19a75fe9c8f5c43,0x7afc486e4ce27806ad736058db05,0x11f3504ff6624faa19875646647f68,0x2f4beee4dd89b02c9187ebca02fbbb26,0xc499a1c05dc303e5959e7af6c0a164e23,0x4ed8c6f56167af4bf8f94711a1367101f37,0x11b6025a9298636b1c85b024032f72b52c4a3d,0x4d2a50a34a531ef6c8dc9f18cd0933bb19fea44,0x97d3fef29e4c452364736158cfdf40933fa8266ba,0x4e8e563700a5452886940a3c5585214f8e202aeac87,0x105e399fabf5fae85b9b11ae742139344eba0213d9d73,0x1020d61836b6ad82e3c2a243bda42d0117e492ebd3c40dc,0x12397c57b4dfe6f599686139324a284a11e4ddadc8f608be0,0xfd5be9b3e3d894ecf8eb336ffa3ba8400debfca633d16a2bea,0x4c982ee036260ce095594cf4be05e64ba9a805459fdd0102eaa3,0x116266c0165d3294f273ccaa6c674bfee7394990595056e3b51b3d,0x1606e65b5ebfd067f0af37122e4330a637d75eaf30c49376e2a55f53,0x1455321c85f01d5eed53f84133684a0c7b006cd7687ef4f6bc2a4098dd,0x9e98898b8b7b80775e3592158d5b12aede8abd46a12304e43f1228b3016,0xe0855c622de5d4272e59d737840390eadd95e8c5ba0a93bf553862ba604dd,0x18007354a38d0f04f01fb31a1487415ede53ac57a823c842db2cfbe528c85586,0xf56e2316bb87fdacdba8785d3cc40d04cdc6407cf95de395e70103e754d1f6075,0x13f0a80ab8aa108dd0cd240cfe4567fb304ac3871d9ee2bbafdb4d0c51dfa0b110,0x18f75b6fe6a4a0579fb36a1b84e0c5a815cdd2e5226bd2e1f12d7ccd36d6483872fe8,0x33c6a9238f5b4e822fcae5880133e3da20ea4a0b38aa1db33c7d4d5c1cd005ab1ceaaf1,0x16b226b60019facedad681aae30b3bfaec93d2e1b7191c16ed59ff86f704b96956dae3741,0x6b02cfd3403384c884ca881089cb774fbbfad2b197c572e1cf16a1c44e6913ca1bcd080033,0x65b97c7faddce62fc9a52d6d280183d550f0108dda29eb046230539bb4c1b47d65f2cc0c0c79,0x978a90b1c4447bcaf3efd7de2b61cb7e0678f0991df3ad1e0304f4b30f3648471353c9865bc255,0x2fbb66c490c891a327d1c58aed30f977c869979ad90c281bf22ab62ae283aefa1142479b2d0c5367,0x24ad9b49d7810e0d4cdaab5f659bd5634d63c21d216ce1a2ca3523dda8d5d5cd709e33af962b589e1a,0x4b67b71a317f1a72dcd3c2c1d0d4c8a29b31aa3d9be44738d6fb1c1da715fb9b6be6138e5e01b0da10b0,0x1afcee3dd267ab7c68f0f2eabc4cd79189b1a960e9e8685c4a353a3e6e164b594788ec98d60f1a9dc1dcd7,0x1a995788bcecab50c3f9b20d5de19b44b7a42b9cc2936b9f96c332a1c824ef7891e57319a67a7209499fa0d7,0xe41586741bd5748b7f506a2fa219cbb974d20981a2709637a1064bcbd251c7d6eb22859718396f97f886b6b65,0xbb40bdf95ba5163fe1b095d19924b8f130289aa474a8055a90032fa8e818c9fdcdd60aeaaa7c454b00ff8d683f6,0xd1b8a3f62270d4dbd10cba66f786ea00b8fee70bcb80c8ef41c91e9d287de94337d893f336d1303de0656c49ec373,0x288c1d34a4718f25a2c7e98d52717f136bd31267cb7828261003f0ccc72519e528f9e7ce59e5616a16d75e748cceef,0x411da72ef9eb0d67779cd76f147dc5c0bb3b0edfcbf3fad592d631aeb43ffbe6bf5f8cc0fd7be40ca02e1443d97da978e,0x1076279528719aa4f13ec23a91f68d5a901ee93c609477a28616363ddc5b301eaf29d1010167256a605ff7d9986a6aab07e,0x1a9e25e572d676edf3c2629c3805f8ee243ab945a781f566a1b633d0a74b1019bc28f2e1be9aa46532e456ae8027464c3eb04,0x16556b34158dd671ce6526ce84407fc1500b523ee28027a23206b4942efbf12bbf92b2204c87b4321872f2a0ca530f0d326a3b7,0x11395fcbb07f8893260dbd2a9695e479434031ae31f50d4cc0d6942d81618d35e7af1411bd1b4ca87c7aa4e3ad3a538e995d8a26b,0xaecf414c20a5c5744c230f2b786eafd6d8bdd1eb8de2b400b7d96886c51eb3cd1147da83473221f9e03c9f10c55fc48c9328e74ea9,0x175df80ce4a60a324c5945c03c85223a31e05c93fa931bb781e6dd7e06ea6c2f68f1a4e8641e452e41168e0958cd36e448b8800b73f2,0x4efa5b98807470f85070c25cf6258680a17af317d8e9475e6a9d7b3a3bb11a6fa53ac9de39bc97abf71cf30c5868a3196336154e5c8c83,0x3c365b3f45d09d035607bb5a85dd9c0b2dc17cedceeacb3a1b8a8c5dea6bcf6774c75d66339156d8e91af56023e6644e74250bec035d0d67,0xb3b70a31811b247d6ee6c613dce54136feec023965c532aae849fba186bd8783c67d4b6f04664edd8fd50e89df829ea14464fc0477a38c5bc,0x1702abcc1d02251e95624c3bd52a7f10527497f4792592239230d8c913f4f40f82876961f269f583aa1eebe92f9d1d71620b51773238a471c3e1,0xae16484be3cdb40198ad3e95214ad3b951a5ac51fda8378b09283faa92f189143f29bd8be809c6d8124976d78c6f8a8919ab2fa855e3857fd3df5,0x36ceea790db41a6e53ffa1f0d68088117b0449bd7514014df6d22ab3020db14925dea5c56321db59989c64399d47a6d1779f238a1ce013cac44f693,0x4533a462a3fb5db298f64a06f60c1b44453ff66109243a17326d6344cfd9d8a6a644ae0c2758456db45121f9346db53630649932f8521a1589f873019,0x3fd58433ed19fa6bef1aaa0763795ffb1b6452eda46c1a54b9d177e720bdfecbe35951cfe0da9369151f662d013705b03f8567a379b801f1b5d7d76dc92,0x1518380c48765c85cb4a0a0f64e8b94568ad2dd363343df0504ba2e3766a3ac5e181344bb6cbddc6db6fd891a42f5a46b098ea651d5f1601685a724f45bdf,0x1e28cc9be5f59422eeec8f18d775dbdb71da024579a5ce991d76fd3a4326c636e848a75a576c24d0a662ae44cdfebdb6833c2dfd9f706304b45949ce2db02e8,0xfd03215daac004cd15d3f6cc3344dcaea6274ea4d96144088de0df018799fd206508a17668776f6f36bc9f178f9bbbfe1353f81c98bd7fb2a4019f635652f28f,0x4cc2ab4663e0639fef20ea0752fe8031321f88db8c4f4a468822a1fc2687bfaed2b71e890544277296c33e50ef7b19b97078b066f6d43fd770bb30f215ba8008eb,0xb558046f85c7f89987ff5176faf8e1960d3fa0bf4270b4962a23febae0e6b15bdb0c67c8956d181dffbba73614119898866f9017f8a4a130af4bd81b736c27112484,0x4174903ca34c5666e50d68b33d347bc7374ed573340fdcf5290f70e8b43b2eca4c17bff041898b5ab8ea8e33f8d206e603b5a5097a63978ccfbc065eb5507bb8800ec8,0x4129387949302346216847d7338652e3a5c00713ff8da0e2eff2f150a40e063fe57ee0adb3219d86f14a33698bd380fca01ad4064be307791ec7756c3b5e0e0c3cb3cf15,0x11c3459cea0944b97ad59229474f81885300956f1ba4f0a3ce8218e4a573889d325c307a2a6f5a075b40fab6161b395f88d7bc44485027e02b0cf665fbb780a409c5eadce2,0x139ed828e29e19ee5254e5103134a5f687624e8b34f5a7c5b2cc8e2bd92853fab407d49f3804b98fa573f60f6bd128355b75d2cbb708e8362daa81e4813db814ec8f66f56cb7,0xa0b89b9a997d24c21d12f2fd7dc65955528651540d4f4dde12e1cc86ee0c20676566991da856924c212e9b0293959ab14844010dae5e3c42bf5ebc8d9c128179af015a4504252,0x9fd2a1409e8d41e6710ccfdd905f47b3f7e717ed511432fc78d56ae2090e52ca424239303928933d3c59a547b087a328aaaeaeeefbb8ae3d2927fc6c12b3b61ed4c6bfcfc4b260a,0x4a469d93c33e11320f5d66daf4007c4f7948917a9b74dd18df242fc1fe9fd4eeb01ecf1673256ccd8d5f0d0872a41e3d52f213d02fce19b9a08d799015198ec7791b02e20d20d5075,0x29fa2d4a10d9c02a64a128756a42b34044dd50e15071119829d873f0c489dd42c3a619eb90b4faa984d3553b77b8f5ecde9268c10df3a869c396f20a4169663815f7ae13fc9246daa4,0x68a05d8eafe0a58239c25576f66b0e038f8d516bdb101d553334c894499e4f726e0a6c968b5843dba082679cbb9c86c90f113b583d57a4d06ad258147c177acadebcd86cbd3e9860ced42,0x348424a9df30e86e6ada0268e862ebfc2aa74453eac715e2bddda8fdea7be377aacc5a4fcf0a3ff5e19624901cdf600c1b68924221f256e739339473f672041c5159af8e7bbb672e14708c3,0x2b618437c9799c6de8540703c02a789db096bd43e5745da659dd1594c5f99a0a359f3048c1ff169bd868ed2eb53ca2ae969d05edbbaade38acbe5f393202326de6a96d34149ad4a68011ccf7,0xc91f9e5eb85d4be87e02a582e58b4faaf200c0244ec224e4927aa15974dcac227f91000e637f82f472559466173e80a09035e50ef0330aa516eab98d32d447dba5adfbb85e62fe226829e30109,0x1622f0e9a5bd9b1250ea641d3b1a49abf3116f796eb86f3d8d79cd0a7a4a74bc7214edc1b19df4c12a3192fba880d57f1dda08603e0f479213d5f7e30bce4d29b8952d5d6c75350af6bc5bc34427,0xea393522b7e1843dc4d0cdaceb42628d6969a7a648c1afb14f51fff9637e3837c0314278a07e4492a78f077830bf70477deed262a1021a9b94f7c971219b36da557528dc0803283999335bdde686a3,0x40180f4cb81b85014dbccf9d63af8cba582f6e0820d4cfa3a81e10b721485fbf689faa606f38ffe8deaca38943af3752087fe0f58ac0c4058ecb67a09c0b541701f4520694b54b4b7214b84fe5768354,0x86bb98d7c1c219571fe9812774fa2b3d60ddcab63484e784911b07e3c1b07fc505345914df4c2f39ca0c3705bd9a096cf3cbc8cb800fb5b1e24933c78de97176a8e2b12b4714d5b00de11945bff136b53,0x9af9dd7d9561fc67ec6b1265cc77ea197a39f1e9dff387d0c6d4154197941a9735b7be7ae9f7bada68326b2cea8999f3153dbed5f4c7fb01c88d6f5237862232167339052d297ae3831110d3142ee2a8995,0xb1e8484f086a549d135af88dd338bf0413aebe0d75c5c1488f4e8cd08292ae6a8d5f3fa506f737edadbb803be7cf9493f35e6746d061d3e084daf684bb1ef4e5b09d8f12d37288db6219f101c208397320a75,0x14f9c76df65142131b05d0391ddfee1a0f369d84fa6b7d6dd73cfb586044243465ad28d1bf51619045c2eb1558125a5f3609cb043c8f8259b2532f0202985240f476a2cf69f96316f10d11d796a6f2aea3ad95e6,0x6d1cae458f867e953810aadfdc74bbee682b1ab8aecefb53e886973c79385ed0aee5b0ba3e0c174565a0a8d303a75c15a1701b09c5bd46f539e11a650e84fa45782eac5c7a92fd1da8d71bbb8168ac021d6a16563,0x52dcb36cf19a48c37ff7e768161269f55a8fe2bd93dd91b0e791276084b251eebcb048887b6e1407abfb66c4a81eb990c7c9552d8a6019dc23d1a9be3f46cb85ea6f2d8eb934b8202f086a719e8d67072d90a924825,0x387fc88fce841f085baa3494ef7551a9a2ff97729ccb58b2f537cfcace51f90a7526ee2ef09edd7f47d5f18e938a8775a67623e81f1988ce010a3ff139d59682cd5ffd958da1e6743881e5f36ff7150c583fc7ba431b5,0x2bcb194e4d2da27768fb490e9465819723ea2235b98108fef4f0292c9766481e3e07563501fba690bac19e1cff6e66055ee3c721e1a0cd5fb8b5ee0d48e9b28d6c27143bbc649b13c935689819fd505bdbb2bd5e273b19,0x1903eb16a5f9acf2401796bf29c861fde960e03d000a0e38b173b995e8cfa51f9aa8be40050fa0269749d5430d158fbcb4e2b47d07d9c76110fd44453fc870592aa1c97d69997808939d950e0dcf4699446b931b6e739ec4d,0x257d9d9d5ccbb55a2a89182552a1b58dcc3c8c100730f90b1c9e734773566a761cce48993988528ea2b55346f5fbf5496f98df40b3586a1eba382e46f8e94286bd6051eae87d6f560c908bfb5d33acea2e864d8707d4d2dd4e3,0x3ead3b177521c2b30c60e63f58ede8d463763ad753808ea68cb1e63841eb4ab412933119b6c6f21d25951aca88ff10c8cf8329f93532d4631ce43f099ec074b0290e566c51cbce132446a599b7e98b1b3dca04e3b0938badc010,0x15f1947d7fac8652ed0ae8fdfb9d6b1c573011518ab0cede700235b555c9850e775272b85e9b521e6054e99f68aff69545c0a8466e6f4d814d67bb220d5cf5ee7d31c236a0d039f589859276a6009f3218e40830c4de6977bb1638e,0xde17bff3f4ca0ed21e4f192286f66cb65ad475d559b680bfbc394dadb0ab9ddb44b4eadf85049ef9921bbeec90c089c612746c9596edc602780fd2331dd16e59fab2743b36b0f50a91aae945290120732c797580886ef1a08c3a130e,0x86d31f6968d86848c7d0d13f9f02d18ce2eea36daf7d9d7c4fb7455fe9495de53d07186105ba06e9f69cd16e66bca4d14030b66737c09ebe0e2e0edd410761a6a14ad720f4c105e0c652e923810b24c3964e4fddf1d3b6ecac99feeb0d,0x35b742175cb5e3bf6cbdab6703ecad7b95b3ba0c3255d7c5323bb38a2f1c9d276a0330b1384f287a4da92f082e0eb8fd5cada984f8c8a0264823fb14b075baaeb72967db0f0bf7eb8dd4e2369fa9d6b6dfd9ebdb0fd27a710a7790b73f5,0x419e9ae6b1a2bf59cbc5564257b9c0deb08fc9c77ebbfdb83fc133ef63ee12143bfcbc9e056239d9bc57a41b23b29d2b7953112830c97cc8057beadd29e6cb5f6582e79fa638c0a3108fa6c41f3c1656338aa0009eb272e4acbff8f34c00df,0x11194fb979618a89966490fb8f984201ef02e6aa786d29759a79939e5cf5eb01e7b57dac036a915678f738c42830aeaac20d02340e16fd5359092f267e77d18666fe336901eeaeb18b8939d4c0e6aa34b228456c4f77abd4c9b12d193cd9b84c,0x1c2b266555ed02d83347b26af32d392e4b57a0aa1b517e22465565e5c2c28c98c7f32803dd54d3397a0f0ee0ac276d74fb2cf4998dbf044e8fa0424a1865eb7c1b722d4c6b475807dcc572c49cbde4c7b7dee68ab2adeb9aaabc21130522f158a6,0x173a2027afd24f48f1a1524d6be9eb4b7abc288e47c4272732449b79c034fa3007a3cd452089f90b5d5e5af067f9f69ca001a85711c497877ab091c48fbe120f962fd98ec246489d2408f955fb55ad8ae6c771d7343db07102583bd056d84a27fa52,0xf796a7dabf9f2443871c6e945c4114c578f14e862e63b1a1eade2867843011085285825e67b5d9cbc94ea729acf2e16dff2569f77d03c902af24174c4b0302d76fe7dd1f3f5ddbbfdb38d1edc91834f6f9812211420135a27a356d7f954418d279d75,0x69e4e28ef8b7d6414f52cf9cdfabcebafd0a625a5a2877a28783b2c504b8188bcfcadf41b289d25cc0ec5b384ce4e60039b6d676ac0ae300cf7a80fb8f940fa931c8a543f6eea3834f0b13aa75422fc0f7a5d6c2598a78879c2f3a269675d6093336183,0x74e0df5c37357c4eeb39955a4bed2c854c328a5db016cdbadfeb173283422fd42766caac48e2ac0286a009cc9f130ba2dfbcb106a528880ad22e1037f93b49c1a5bfe3d8740675db64801440b2554a1f56ee983d3a46a2242a7228c0bc294d8f4ee72838,0x27bace973e0619801e83c5eabf87caee92fcf277ee9bb999f6718432cb5ff1a6e6a8e1f62caba8767042fe196e797a403c8a84f8c74bf42a86950d58a7e1f9b1a2b458fd106c5be2e8cd35c89bcf9fb6dd8c964469be01c5c486e5486b898ffeb5204cda31d,0x2962ba31af46bdedf9b0099c686fc32efa439c53f1b17aa717caee1ba9e900f2fea25e5e2fad9480cfc65775acff78ce8a56f13009768e575c2757dd5e78d8ef966a2a367a174384be75d6eea163bc2e142b864cb34496481db897fafa9d98b8cc55aef3a39dd,0x19e0781c1fb1d609570e038b4fed47f79a718c8014adfcb60739ddd032188bc1a2b1500a5036377ee234265c4bdc4db706e414c91000addf6470533293e44e4eeb2c22022b0500bd237fa00d4f64634f1738a5b97e2b617697d73b641e0b1175585bab3635fb13d,0xdcd4ddbe0846f3d310bc6b61ab63afaabc952a0bebff682894a0d0e5b0779d4eff4625a571f1a7c0ee49af50fb12454205798db0e7e1c4b0a6a83f79f052275af738c0a68f9c72ca77b0450a4a6a5c50c8de5795e401f5f932dd90e1484c492627a42166175db715,0xa8b3cbf9448e7c6118156d5c8ebbc4b6342bd8ab6f229dfa2a3e319c7c26242ccfa08de078e318b35e834db007558a0610a905285dbac01baac6e5f2134d229c0466d1968b7e249d66cf1521ecac859796d72297d3d9c73eda9f0407d3d3cf2c23492dcdab24292689,0x2a5a081c97229e53f24642437c998a9285492e3e36216dbd09dcf6df4194dacfbd82e4137c7b12124db79b1fee68609812de4c1845f428e6831d832ff07885bfc00dc0a67e78c0da309a83cf3af591d0c9cadbaa21eebbd03531285042481e6a4c909f55d3f6b4f8eef,0x2122b3ba1522a1b2d0ec0fb61f8856932f2a49e949db7eccc6fc168f42e0b2c606cdc53940876b28d69158d6ecf6cefa97eb3a46fe7fe3de7fa5d2415700ca9d73c740fbee996dcc5b671918c84faa9ebee95e530bd5b7013cae21314c8849fd9a7c316bcc32ed2acaf1c8,0x3e7cdda0633b8915018f8311e33d8d59aea70c6ddf3753c72292885d2aae4c4ec43f2f95149650b846a9e178cadc0d9a6eb3966b5bda27b718deafc93b4e7b5d398fe19895f8f21698847efb5e7e6e2a56045655fc5041c0ca81f3e84bac5bcca112b41d61975bf34e37e884,0x1adfc373b5cd7432587c9002cde0f3b14ee68000b50ff5ca780502f8dd5a2f32cc071cb637416499914625f8bfe6208df9fb5ce84b0ddb5caa69c561dae29757c7fc13e4a3b8319b290eee5b838f3f566a6fdb3fc211d17718f91cd6b5bffb0fbfe4375dafcff13a4c3e8ea616,0x13625208a885460a1f25be40eb0d9ff3e561c82b609ce8e9e050b5ab8ae1abfc08589dec28a22bdaa778516a5acdae822d055f8abab8cea59e31730bb38e3654c1934f0fd62f9c2976b675a6ada7dac72ca287fe9a55722301eaf252a176a1b5ae0e5429066d285bf10853017adb,0x11e0b18d642450988dacfd24afc76ee2d74d33d875e261d4514c3d8f8cd014134496bf740ec2f05bb5b22a8de2201a5fca0e12bfca18be6c388e26555b01b0d2db3486c8290cd41d2fb939de6b5adcd19cb8d4ecc8470e10e8a2f0279d03baf985c3236002d8f88265afa7a68916b4,0x65ddde940fd3cd28cc064a3e2daf7d7d381eb58ed4b67760ea8785f6037dca62644767e1a00f4b0f2b57a576cfece9f0fb6397665e304ab5e24f3b685b600ee661fb28b29b74b22f072c54f18262dc7204fd756f0080073893ae41f7babe0163549a8080c840f1ba8943ff02e6c30b0,0x40b0a6a776d5b53d3f536869b29cd5551018dc4598bf5ed5bb540ab2e5075b179aba425e001c0b1487fc49fcb9cb883300ea69f3f89673bd2a6625cb2578faaa5d1153ceff1a9faa6f98704ada0e213c63741173d103657aa421b6d11ffed2c05fa2d806cc58443d3380011aeaadaaeec,0x264c3defcd98d44c06d971a4450f8d02e76237e5ac2be0e588f1fc435b43bfbc1688c6764b41bba41b6585205b98c349fa9246352ff46d873028a454c92a552b7fe75284b084ce857b26c6629bf3efb874db9f0dc513579caa38f026f233509b62be8c002078d09f22c723a97b50a60d7a,0xcc885eb9ecb1df48893f870e9d7c44512c40fcb0a2f26d5a32a4c30b3bea56d1a68d13972194b1681461b5db8c6632fe015758df5c5546694f7a97d2124322e848ff12ba5f2321cf98a935c94e984262d626c03ed20ff5e4e99c981fe515a83d280d3988a1c475b380b8d52c8afc966fa58e,0x1ac6651e96c40a7c3010effe5e275245273e4d8612a77eae2281474f0ca040538ec1137393d21e335ce080c05c53778d35592520f71968d8138b7a4bd157361f19269fda4b6efde3e6bec716e12e2d671f1de5dc2071958c3cf0b37ccbfb8c0dec4762b22fd28d18b31634e44f3f89c3b62131a,0x1751a08e46c32cbed735f1b3beb2fe702a806b3faca949572a9eeece9aa481a90bec553cd9ec98cc9cfbf44f61432454338bff8f3d5421e04a2045d8a6468d8a9040add6c816e05540164a49247a18e38cdb88c37be09caf82d1cef1c0524f16134ef6bf05095eb4f1716942d434bc25059435e10,0x302bad1441169287e067033d00ae09fdff380078a863aff046234d3cd22a2323dade4f02303861112473dfdcf534499ba98673e54627e7ab46d1e62e601ad47275eb570f28d14977fc594da2cf57f7a727ea16b2afdc314ba3be1cb426d343e6b849ce0d97fc005ff3924489c1595f88f5b4930a20,0xb20a32b6963d30312d3dc377c2614b62e10fe23ec5c5fd82bed56b677767334ded8e9af19518d0038e9474c91fda6491ebd7251240f052f50ac63f1ab44c3b09119e8e59e21257af05a85fb6725972421c1785d397cb820d47e09b56a71e7bb936ff45f713700a7c7731d1fae52c92337031fd8826c0,0x136323fac7da795a32716c79fbfa1707c9235e27b0a1175ce11c5618036532fa9b9bcc43dd93d7af151b69ebdda443a44cfa1baad4b95dacf9b2b4f1ea10b90601b5b3ec3010b18fab55e900aaa9288addf02210a93297e59e13b165f94dadbdf268b81e448fd63e49dc3b4076af292e7c5b527dd72a0e,0xe8b33b0a0feaa0bc1d865fb4f25e3ed1a0ec31accf7f667316a62ef308169a0f383c311f2f13eadcb5285cbe96346bb0c305e5bee8b95d51b64ae7653a1ece055533edab066be4a2ef8d808993800f13c0ab5ed11800c792e457191d6a65680ca5b0cd4b2e7a1dfcb52012406ab716111b40e1a4c63b44d,0xd663883bbb3aa9f0f7ffcd317cb897f45286c9289ac311a2fbb0b40daa3d9457406371a250490d24dfd61a0b38e09f09d9a16ba3ae1d834d4945ced01968202636372909880e46cf64b84f76ed4944eefffa88f4554581ccae248487c7c025b695b33baa67f799f74daea0759b5697dbc1d2dcb409bc2de72,0x2f993a741e0bab649748cca5be175275065e9e56be1a2348a07eed1db61fd067a12d697d871866360abb713ff44b9d0de7b5bf750b5bee45eade68d693a4f4c93daa848ddddd3ae01b37f6e1b1594475d531b0794544d266e3f24671804d9025d10cc7602cf5e1183b193d52248fc0d00c3c023ab84938420dbb,0x7c03055d874ce895979c52c7106d7a481d83c78282a1cef6f2b795e673bf954628d62c55152db001a3e117ec1ccbf86e672f18b498ff28d1106102b9d68257c61d7f5b7d75521860ae5fb005d39568372e99bdf8ef11c4f6bf26ca94b29945984d269a9d303748f21dac29f5c68e0d335616150b91f78ef21658a,0x1606d98a339513ea444133eaf41b5cddc9d58de1b46c9378125b1414abafda3b9bfb5b00682e40b63d7e9badc14fd1682cfdd2fbe372de5bb6a2c0ac15784e5aa6ca048eed696ed5d99a596d80cddcd6c40ae552f5f1612ed57c8256304f46ba89f1eb18471e69890feebb8d3b936e4127cb626359e901a410029420,0xfa8443b0a88465c314504351173380515a9fed932558fb2b2a2ba21d155b9c4720af405846916593c84239b3584382117716925e8acc2d00d8d3be8fa8de7717bed8fe900b67628f4924f6711bca79c6ce0d3357616e142de9698475261a6d3635872e4bda7de937fe2685febdc9b0651b391df008d0f47edeab4c6ad,0xaf292517f79c7b5500ddcd82394a9b2c6fb44d3ae8750776fa4dbb3245dc234b52ad746be5e47a47deb57166b66fede82ffb827c1ecda40c7b49b5aa7ce795b1cc2e5386ba0738a300bfbacb797f86a13e7fe6cb6a052417ab5bbc63a0af5f5123d2e924ee8fc8f4fb71e7aeda3c613333ef4f3d9b8fa9c8dc25e46195b,0x1f88daa337809296302cde1695f00439853399a6c1d504a43f9a4c0b6fce07f0de813eeceaf4018ce3659233fe4bc85f382124c1c5dcb42fcaf26457292a07051939206463e0fcfcd52d758c6b89ffac1f819aac58b8212607026a7d27ad7e45bdc6f00a0ddce28fe1d0b96749a3c10d905b797affd18211ad73e07a83655,0x12813454196c03626694a383a6f42f289c0be0f8f053cd5ce9cc936fc43b9f7e62e63647dc10889cc2cf7785f2c796cbc10eca3cc4db3ec83ce261f388ebb53b1fc363eee2d2d595a17b4fd03f80b676fcea8140e22c5acfbabb1c222795fafedecaf3fa13cb89aa80049ef3d41c266bf51bc3c669bc4a49cc2d2da2cebb890,0x32be55358f184d491c11897728f93f80e7f868b07abf55681ad9d63486698f0730e9a58d63e6a16b65584180e8f8f555fced8a0b9e8063fba2c9674a6ef9fe590630a30a26cd71013ef712bda7689c09d78d3d3dfcc4efa9e84fee974d87b6d9c3bdcbdca0570c7fbc3929be1bfd6a654c2b21f05d930f0e605a473eed600d5ef,0x120c6fee9a12c53378486e2244dd0684878cf233d47f6e0096a2ad15aca4831f88f52857777aabccbd870003725c681a21d4aec8a24308bd775170c6d0f5194791321ec2059ab1e11793804edc493ac7b4adf1233a53fdd0f232e54e273697acba3adc1c388abd88674c2b7af0c223326acade3bcfc4c7e7d9f35e41764e8584a0f,0x158f187c303ec09d60b28882bbba7209634d705291382c526c69706cd46c9f317d45dcc5f2df8093fa23dcc8cbf16f68d377c38e96ec0d092a3657c8e4e4b3f0df8b24efd717bf2cddafefde398b0e4c2ff5435dbb31f7b77aae9df040ef22c3098cb1b21f27dfd7ec41ed35752048d8bdbe08647234465fd20f15912fc4b6e5e44e5,0x7cb44d1fac2321d9751b80e0b860b78a55860770963118088b21cdccd0e66f541e1d57990a90bf714a67a82a8344b5e118e1a8085099201d29abfbec46179c19fc74b76fa7521a323c631ccf69653839b0c54048c25bcb83cd9a8c63d180f75af475f3765f7a378f8ebb77d9a29627d97408bed2d305b29b3ff66546492b479f644401,0x838a2462d387896c693635d429b76f90a14a9d9bc143db87bf7f554f2dfa5e8405788753cddd768a5640ed73f94fce3be2dec315021a26aef658ce312201f05fca419e052c3f32a340c5ced3d817407ba856665e784884778c4646eb7f25d4264e4d5545444a385ec918fa75e9b125f8296b502e6ce4cc398175daefc8547d575d65c12d,0x1080a9e30f8b2656b819c660850672df4e1770a3dd3fb7d650506c34fc93d95cbbc988c83dec3e8be234e71af4df53655d4e137aa335f650b120582d54d96a86b3c575ee896db30243141f2ac080178734eef8901e351b149fad792a8eee8cf607e6293ac8d05eeb12c66c5b5b8f7aaa386f86bf22aca37d1efa85bd82851572d3cd7cfe5,0x4b033ed35f59950425e2de5159529e5747e502e3b6d83d99e0560dc5e25db1b10397f8dff827553c53dd8f7cdacca7885017df76b463bb12d0dc0beeda105951e6af5898c3c62a737b396bf9db4ab58dde2dfa63350b70c058d84f53267fde88f568fb0567f9ab8250e4b69432ef8eabd3f600badd65a679b7db0527063e9b202faf309f080e,0x378a9a238baff6a60b903386998073a1caf3106f1d12961efe0de55cb1bd3f9a29d8506b6bba4d3ea8fc547f7a76e77c9ab8bde72479da19b11374ef92c58a0f0cb2388380ad466ff39ebffcebd9a5464fad2ef2d7bea91a54e028a4391d00cbd1c90e1b842f4c547a73e5786987c9a3cbb6c6c1028edf47fe887e6202583c93b637780d1166e0,0x1ec103f7b75b42f2c84499d835cdc752408b8dbe385eb9eeda5d8de72a203cb89308e10201fcf0f0bbaa1f9341acead01c4d25b234e1258621ecb5560b69f9bb03596f8a971f282fda8347396a928c40512d1aeff04828ed224b1fef6762798bc542f300795d2bbcfdf729854545916449c292c1df7634327ce7a5a60392bc640cbf226808a5f8bd,0x9589d632f7d5d35155f63dd34ce46f01eb14330f516cf27d58bfd0ec6c31ee58fa1e6e1185361aaad7dc3b976ab4bd9cddf17dfa3eabe6e20635a072ad214d78d8354def433acffeb1ccaefbb99429f1b9d7b2581cb280292f561005868f541c2c9652b7d10b1ed60f38207389fa794f1c6caaf1cd0ec1f8a36fdaeb9130e28c594aecef6f470e469,0x1dba498d9a909b329a2248b5ddddbd685f79b617617227f817a796ec6528ff1d4aa59f8ab4dae47d4b7fbfed044584baa588a65275264f37196cdafc0c6dd6ca0f76844e95b27f72ac6510f7d0d7cfc7e5d68feb32e9a3ff16b70d932ee5784893aba18a74999c6c100b7aae30d01c9338f76350e92ce2d55fe64191a6bff75d84b1e534ea7a8a86ac,0xb63a69254a261df159968cc41a899d434580d19b80f3f682ce6b1522f05e1d7efa9175764fa33dc72cb9941e2bb51afd409e2743bb6fb991abdcbbb01e217a08e8d5e93f969ead7a8160828d542b32fc6f08984de32d6c8a3d4b363877e677589c2a3871f5da168bf36ec2dae631f4d8736a359f873a2ddce97270d6726fdc200d6e371ca208bcf3cb549,0x12796ac7b82a868ae883ff34094d8f7615404c59b7c4b187f5deee2a07846a2e266634d21d692896f41a084f591bd655eb6c0009565f36378593b372120121759bc14c553c684aa0b676e655a9bf184e66e5de8f1a133bd2c563f7337567b6735e0259edadad1bfd56ef2ec2bc8ec1226b873e0a3e1dd37ddcbe0f544d522450dfeb7a111d47aeaa0c32557,0x1e3c6b94f22b5935486d913549e1821aec94e83776f613ec7e744a3963a80f8aabd70e14cb439b7063fbd56e88c13c22043a099d4d1c59b49d91ed929082e2eb27429129dd62c33e3da25990362d34efff6626b3ec517de31c97b1186063816b2a2de164ce7387bfd661b617ec94df8e635338bf7a997b384bc5d5e303d3c0c634d2669072b91b9fae603d95b,0x406bf18ffc1fbf183aa7d9a316389e588f290a6c5a9a9f918c5397918cae9616bea96c6117704539ddfe1e4de574558e9e2ae2aea1ead02ab18faf208ea355996910c2723cdc201ab589164b804fee706be9a44531a0174c816c8a30bfaf95fbff11fcebed37ce0bb701a081ed9265c2c09b84594394b7850c166c9593e443e9e1bdbcc9aca48993f9196b6b6cf,0x187d29aea2871ea1c9e4f019e81b83e6f4cab0bb137062e049125b0927990b4021c1486e5a3bb1f9af26a827b6b977649cd835dc6f81cee1ec00e0016a9f1847e750609df2f05c32e667e9701a4dfdb32e20911c5e48ef8b38dbaf95d5eac8902337328a1437b2a20b804ce6bca65d69e52ee6cfff05b482773ca8684a642bcefea090f4874c05bc40f0107e324b8,0x162999568c8f80462a023be1605a988bfa53ed68f2b44940379eb06b1dbee4ea12544e448317d7b361207e4b5010e9b75a93975137b835d86fdc1622e482b3069b526e7839a59749c111c79648d4a2511c8b65a29b5135acfa8a0761c6ace2a8b3e645c99ee97c0718e577cd29244a0c19b97b63e5df1ebc16b6617f6ca1b8dd398a1e80f28dda562fbc5e1adb18104,0xfba5c27bb6e7769ed25d47e70abbec8eca1842198aa6cf306766e1b0d31720f4e151226b5cc47febdf5708be00ce0a31331a055767e8f0a83654de72a7c790caf7b7c579c1eda02044f47a5e7d88bdb90cdbc496f6a44650e9a8e523b9e91492dbfbecc8d202e9ffb342637fb12a25dc3e2a9e87dffd48a9e7da2e2d96f68fb2c6b7bc1bcf0749a1ebdd721306290140,0x8cb6dc25c419550d43a6cd5245d02f5cf437f7dbb541ae4cd15b0bffdbb717309447b7a32d8358790ea464aaa01b430ef988a2717fa523fd13e2e88264b4db4e56844e4870391705c34d14159704999c41156b10b346c0ff6f2918e4544d1e3c7c135541a71c2540c55c0f239188cb66231023a26aeb1a8c1a8e8c65048d3993fd95b21de7caaa5ec753ff4d1b435b7425,0xb1a262760ac306de5c79a41ca849c2b9aa79a54cd6af02817dffde98e7e04a058e99cee21e651022cd2991037e9ac9a4868bdafa20dba18e640113fc31d31d9ebf0cd486805a5210fd383bc8357f92721acf4b9196595abf42706ecdc574b6c0ef27a6e3a67996745b9c460524177eabd661ba4f1f08cc272cd25fe3608d06e591c3c44960d521c4bee80da8d2897f9813b,0x20fc183b9739791f3643485a72e8faf8f551c3f0079ea0e1514116c181a580e236038908db8d0e6af432fbac611df68d046f516cacdb6d6046e348b0b472e8d3f9fb9e3ebfb576f3d558b2097aa2856a05b17778f8e46559689b2cef6a293a3afa92d0a89fdf7939b58f73f88405646530fcf2c6fd1ecc60fb02a3b2f44931159160d74918af04ea546de85078e754e1b30ecb,0x20ed824190945d06c175e6a03c64ca9d2c963e03f0b9519ba75dda0e47340626fb8e5de12d78ab5d41ca8fe5360194f191c0269fda6e4b18ced84db5f4180424b9d3f15f66b610831d232ca08f97ea123bf17030c19f776d9faaba0292d1d35b348657fab6b51c3b8167c9ade84a2ada9944e84094069c9aa56c5da0c44b766b40ba3b5e25d7bbfa7e9ee87626348b61ed331780,0x1701e255e84f8c8f2c00d6d807ce40c1485b22cb8a37c9589a18bf850459b19fc2482dfaca59a6e4515310b80154a04ede278a2a1092b27333470622abf26ff43d78ab67215335448b3d061a3178293003d5ac4174271dd49759cc678aa3de61da65df50d28497dd82e25bd9ec18c741057639a5b3fe7c897aa7d5862aecf5728e5e52477be87ebd321037ad5454067c8972cc7b11,0xfea6e538ee593e8fa9c1228709355ad71ab1789ceb6d072bf6a5b46effd28e6bfae1ccc43bd40bb198770965fa3ea5f935e275da4530d76c1cf18f95646398df3a341107983040e750f9d80a7cda9accce008191a478d68542080f35393bcb3ba49c122c2689162523e927ce44be02446655cadec198f0c8f93f4f0a55d5b2ec64624e7231ad776ecca5d9078e95de4713b33342f89,0x14bf68bac467a77683166091570170e09814cde914f2c5953b0005ecd98fe456b6bcd909a0b511a25209c18d1b332cb420a0ae86484b10ad44e30e53bb9c95ae5ccffb75f8fa64d9c2198c9eedbc109cb89efbf3b918afcd3ff0bf76f0aa0e1ba2513c2f23e1fd838cd481e9383321d9b9e65380eaac4f6daf9d5c5d39ecbd7fb777df9a1efa6cb6e542ef5ba2671ac6eb84e25ab9f6a4,0x88e86141f406c932e659d9388048d9fb0c997f16af144ed2c5be81d495b1b10a83b3be102d670104fea470794f8fcf33dfd7a809f5a77e5d0cf58ea3e2de238798a39b4cd29cead65e5d4e6f8f8febae0a4e253c7236b2948a69af51773a69c7572294f7031ba21bbda268925e371958ce25b15418bfa8dffab13d98070b268c2284626478f12b9a2d4caa48ca55a8a883eb29024d93e10,0x4d5b49ee628b9af87c6a8a3db6db1f0c70f47080ab9cf437208e2e642032873d5870c813fbc6b774fce470d22c813ce3727395555f22cf801501fee0c32ba02e04c3f9c07257a866e26726e6208dfe5dec3e0ee6e3b306db64afca27445dc249df0c9e206ea2e0620f6da1129bdeb9f7b936888a4116bb34b4c83b2c3a5ad30b5869cac049468a239e838a8fce99932a7fd216519fda08e9c,0x2f346296c7355dabb9c55804c1e1e1128897ec4bc0cac92ab10f78f827b576c41d363d2ad27f8e689f21f8fcfcc05f2b9fec7dfe09bfca61c20b30e667ca124fb91a0a3856a1a58123d185c3f3c610333d4869d6fcbf2c1c83288417381b3c30c9b9ad4d91aafdb3985cf63007fd765e575927af658c0a5a9edc963e6a1c4b3cc77d2e8cdf428439546d44d2ea4e428e3939ad657cc176269d6,0x24716fec7b97296a1a5a7d587cf0d795fecbf97e40692d2f852f1b9a849dab4d6d94e0fbe6036e599de419da1596b44a7ed50afc9335429f8e533543a61f68a14b4dfe4e370b9cf80974a73cd023ed9b4bd2bdaeab9c65b73abd712b1ca3dc8db7fd04df21b33c45229b692f7233849359acd7e2f41824906ce97e1401053234f1b789cff0250502aee10c66e9d89bce26e2afed04f387317f6a0,0x1259e963e9b7bffc617ced0e8e6f9ff97bca11d0ff6465415904835841d851ca5bdab5fa0200a96ae080b5c33a2a4be1006e435b8145998985a3a16ce3326a988e0b5d80b1dafc377c971052046d92c8dc03126d85a817416211dd3964bc2ed7cae9c01e32484b1e3d6a932d9ef73396512bf9f60607baee1dfa5ed87a26ccac50155f8a4f0160aaf4973367895584ebd3b512ad95ef2a306077cd9,0x139a15adc5468036c64e69a406be58b4c45a3971eda7b81a0ffefd32b4a97aa717e8967b6559468be60274ab48a3bf35bedc158abc4a4651be3629e0a3dfc09d9f4ea041dc6acd1845814b5d0d0a03ed05dcdb2a6b966eaaa9ccc446674a36ac336b0810015b13d01bded46515c3b521eedbf7c87bb8806ac04f7c2cac9f199d62853cfd202026dd10f6dcb9126c1a859ad777b548ae5996a8f97857b,0xa4ad2c1148df8f2651f4e7e79960ad5a3abe60be67e5aac631782892242c752f1579c6e56ef6eb2726e0f0868d5f7d09f6cd3fafd39b0be7dfb117eec513e66b3e31be8ac330238d59487eea37ac8d19c8800ecf07e2460e6b9e03e964f9d2a7f912f6ebc5f60a5fa4bf7f882c4894a67075c981dca5bf12ec7044153bd67c3821d09e5a74d034d570f42710db46050af7f2fccee680fac1344fbe2c6,0x36acfee0e3c90789bd38f7cb1d64c037dde2d650fe567f7e5554d87f2cbea12d881e316db5a3e7342a192722d7af508fb68dce01c763113dbe411a9d560c1d0dc43909b701d223845a610acb16b9339bdb4d25ad8ad0a94a458c1a5f957cc11da7d595859e0faef8bc76c42659629404156d7d6ed394824f4dd329cc21c6922868d49c5bd89415bdc902f12b130e32d65ea58246e4a57ec3e542dc21e4a2,0x199a967163a63afef60adc72af562ac403520aca2598f77734d17db0fd7fa250479333f68c6a915548f1b99716dc6e2d22a6596976d8a023fec1f429505a7ed6bbb7538b25426c99b678e7ae43474c521058e46a3c6fe07123e1c3b3fff1ff2edc606d103b4722369b3cfb609e5f76a583318b1da6d9b23a0e8b6211403d0e02277c14b1ef81ac91c51fb6bcc8f5d7f1ff73ddb28141bf111873df7acee036,0x230936f1a7d7ba863c93b7c22459322398cfad3a3a9697c201d9411344c8314cf6a35aeabcb18e4b7cb996a1b134473d8341422c2ef3a976fb7f717a20db01926011535bddd56a0bcda97f33b60401a1c67119bc6bfc7f7e785b152846f0281a5f3666ab8cbab74494187ceb74090f3362a30eb3a4b0887f247007ae0a37869330b19e221c9cda8f106b352d0b13980e7fb138cb1e131dce6fb3dffae6872b4a,0x47a6f9fa0e57f4489cb12594467ab10395743f73c53510fbcbefaec739545faf86a15ba692e73288a31b1970975852efdda494baa8a9a91c96dd33467db9e138656bc82fdbcaab741f6c74944959559d88254d7770f2190df9dfbd027c02ca8ed0c1741925279f4a67f5aa1a9694d680ad41dd400d3cdd032faf14c3a0ca83f88c45893d5e1de830923fecd874171364d6ba6a31d9f7e4ee17953d6ade86d4ba4a,0x273201be3db8ac957d667e36dd257faf51b587f98cf5a8591178ce7146a02063813d8d33b369c83fb6999244f166259f5c8839c6f863ade3bfb7bb5fe151a431a2015a6d721a598887e3a9b880880a25fbde9c5a2d18343177ffdc85e3e6850709054c12b21c30faeaf67785830751aa7ac7ed6a6e1590c291f8553e8e12191b9e955a7a3fc99f3e1845c67fe8f751ccfdccccbd70b3229a5c17146634796e29e47f,0x18568becf805f314d0fce0eda9dd4b7dbbb98a696458c80200d23ff16f22aac56c3c52ee4655cbbea9809780b41173645faefd6f396fa67a1b0977ec3987c7e7656912d714f34f65624a4fbdc4ca97d92c05a716f081e403cc84addda3a45d6df3be69a5bcf88f20c0eb86a7b198a471b5fa6fd64a7d43dcb99ba5f3ac798faef20bbc6796d5b38472edb2772ac4336928d3afd30108014b0b3601728733e4b1a05308,0x162540a368e09f8c07ddbea396f292dbad26840f10ce2592a1c3810513056e3fb6ab119ff66ed3e1b6f42afd0d0764f0fc678a9bd1a8faee5222e3aaa3ab98168bcee3e4dd286632b2aa69c8827be017432823e788f88b91e384cf53b3d052c91c11abad6cc7150c030e6e503685ad95cf5aeab9d0d122be1d97059b4790cdf12ddf64270b26172cc912b6b89e72edcffaebe3ca239ad4a50aeecd1cc340384fad17758c,0x7c6f376ba0989efd2a2534d7d122c736ab66667918624d6d4903e29d6259842cb1cb131462cdd6f3160e753be28322c9371384a9e2c997f373c8640658e756782a16fa7e4f1a160270d98531dd888efd4bbc768bb09dfa671f5eb010394870e0e83695163e9ee472135ab629833f2951f1e18c72538dab306c395dcb2d1ee2017a2d19f12b7397103acc0c6c882962de2b38bf0abc76b961f12209f888516eabc656f7a2f,0x1030403cf3670c38e11364b2793994590438093450677c447b0ce4842b4699f187c91a978ac651cd2659b97760e20af48a96b21801566354836b6b237411995aa4a37939c0ffc6dbf815e9c72b97e22232623f55b7905c2f9be0118073d520e3351bee3a0f9705ef546097b05e25b23e150dd037f46eb0ef788b18305e129cb38fa2286b4100c23a88c63b6a063bde060c7aa44577ff318952d0872393f6b3b1451402b6ba7,0x42261ea8db7aec0f42bf320502d443e46de1ebb92ba99e61eb570ec0051c3a6747c14ec1a7fef7c4a99dc774efcf23628f8390708d410f6db20b5b2d1fb046ae41408de9a636eb867360c2bbd9889c16d4016306c288971ed77b2696032bca3064289286af23f2c5685156a78cc757addba3cca395c7c911b404023225df9f40ea756b5def7a0b188c25b530cc319c71d2dc1589475096d2a3bd12d08409388fad62a13dbf64c,0x4b379e97804d1ae0b54e103bdc786e90bc0ff80c9d4ce78b1f3dcb51a362e1f572b1da5de9067779464ac0ff7e674371e6ab90c3f1ec23b62cb876639e65953923078d36e30a41ff94f837002e6d73609ce65f1c301253dcd8619af6f0b06bc906dcddbb3220914146fc8e734b73abd3e875cce72e4b65a6625f87124743498ebe6704267cea2226ade7f717cea831a85509f03bf6f9abac73cf1ad0a15837c8585eaa33ab9546e,0x286a5e73edf3b130ff4a009de277e283ce7f44b3370167b53f14524528e0be82ac12f6ab94e8e12be1211f223a45d777e035d15e92e2a7159d4596ee8c67829057c4e4d41f4beabc6ac4ad6407773e18be6bcc1abfb2d5c1471861065891c641c4743c996d31469701201ffdbfddca54bbf2bebcb34ffebf8696996d9e7518e27b295fcbae93bcd83189f6b02df3082d17e4e66ed3b4786d61038fc0bc88e91518ab0bcc59de27ead,0x8b7322f4f096aa72ea187e83e490ebcaebe1fd462e0911f40acf5f7f11e0f9e018241eabc7f3f00c15785f2ae9513062aa6ed74b7fde2b461065b8fd5c58d54059ae267c3a5a077e30a65d2bdea28c8ecb78873ef246b866e860ba31e091b6cae059367baa5d4f6e53fba9ab4fe795a173391edf94f982b0670d40dd3458ed7da14d5af155effd250280c6d1ef68855a963250b14f3b65932717711309ba2235204a90868e79d9280d,0x2d81b31ba257d5aa9d8ae0dd47afc5944491cd78a5a053fbea207b1cedb16cf48ec14b52ac28262e965f8015454cfc2c3fe76082425746f77e41b70472536a0300cd3530663e51914cd26a9d60f89a99de64c8e8b59fd495b8a5cba5d26993a10d758259fc0809503176b126310247616b0761c8a555c05b8d10101f9c2b3659208fdb2ae34fcf665e79d3c92f9e3502cf389a164325e05d4e4af47a32c9b40a1f8773d7ef50f440eead,0x3a35cba62beeb402edfbf63854dacdf63e56fa5ee259598cf640243e75b3cef9ec1bcfd6f12b21a5016203d9b4c313d1fb8bb3cfb85f223070ecd3f09ef193d1e2164d8f7466a47092b8bb9632bdbf6ff6967b127713cb28b10196162f7cfa8def1882320de63be6f42f45f92a0ef708b7c0c735b441c9200b1a052bc2cedb2180afce15b60f13fe7d75c5dbdcb3687642b150f9b8053ca07edce4e9ba48eae82eeb5c0617a8e17060842b,0x966bd06183a4615d68cd2302dfe0f8c7324af6af0c836f938fafedf6d082e16d340c6844a3cae87892fd6ac3238b0f8b93d5a4cd2cf225d2109e047a893897a652fbc771eb9278bf9a203aa27f2c133feb71366532fcd5e285c3f413792f93833006f9a97ef9d98b998bf8adff25f635728f239eb77d82cb586d80278309a99f638bf82521be6c07ffbc4861d265dfeb657bca1b02593261d04f66f392dbf0066810a52370ef5192742e5d84,0x4715f899aaf7030886b4aa00fe3e6d4f0adf8556be8e2cf00f7b9f90e0c36bf23336cbbc5020a7001a453f65440d02426338a7c963115b905a23e3dee4d7d50117b321eab2c883982f7bef89a4d216835655e96aa6c8c4912711cfe83981fecc9a610d0903921c8ddb4246b16fb99bb834067029790beec1879c3431a978a1aa4798386ff0b81b7d17607989a31c43adf80248062a825ae0c74739c6fa9a4be435437f76affa1b7e9388e2a65b,0x3042d1eb1094dd496ccf64df06e2f4f84b6986f3cae19c316d9beab518d62470ab2f85c617560576d824c7229ca404d64c4db8741208797330961e50b1962f052101ee39f626da8470d1f20ed821d87f217c55eed40041051558537a0f421bab862355cda07ad3dbac7f14550bf4ea5480d11879fdf7dcbc588d4c392b54f10b2df0eb4c1df88e6b399fe8564fd398041ae939f4bda969d81607e6832b79e0eff357008b126ad6cb14eaa7e1d0a5,0x1aed568f4b77e52c8e353dbf8e4c4729b0208d8eeabdadd3bfa1a9a8e37faf2d45a975040c08954c1ea49bc9909db657661213cfaf603233eaf86d123e3cc8de4336d333c9a9c5d55c0fd749c3de12689b81a86380eae28d1db0555eab0b9b87e3cb33ca0b8a2c556858fe88ec0ad3e6cfceb567dfddc00dd6512a27795de4e772695027430e26b310b3a9f543222f17eb945a56e6130616e9fb511d0a3a0161105391a30b2806b44f746db82ff1a3,0x21961a8728cfd9e489cec84577a2199fd10c24c1609630d7083dd890ec932a69874574da22dc5b3a3243b1ebd0b30a23239991ee8b1358efeab386c8d48d9dd17096e27c57f6284ab55ab051d54b5cb0737def318693b94d12bd0f9f7ae745a5149008797dc3ce26b56db5c508e25300a1297587c21ae98bfc7830f56029a8e52be2b7da2d47356b127731ceaeafaf9e85e5c2984e7530812f59fed8c78a4a365f8d9b094d54cc859ec6a8cc5e887849,0x26c12855f3909fa0a3188ed2116e9ddb2025a00d7e576e04135e02617f6ceb79dc63fb50881d11295d6c1e90840f53b3befdd902b20e67c3891800924dd58f4e00f737bce9fb2999142dc8ec2e49caf95ad6d5bdb9e6c6b858f715cd3595098dd6420a25e0bf0c52cfdef002dc3b050b2364d459654d53c846e551dc88403fdfac51a6f54993bc1329be169919437dd88af5cd796c8a801cb7a20932bdc767a2efc913f84e354af2bdd498455ba21f539,0xad475b1782db83d9d3abcd6a21b9c2be5d2f96aca24ef89ab6407c3f1bb3830f3145bded55900f8643e4c9f5b764b5750610aa0395bf41399248f65b8a2d394e5fe7a931c315a9a8b404ff7917562371c27832dd985a82cd3b72cd7492bf7fe326aa6c01a94dc33375819fb52bd984267f8dad2ed023678f735dc8d5e413bae8cb53fc7fead8a0652474b97cd8d88a1621a1e66ce567def6b83bb60f248831c178d04f64cd17d65e15050b57a2c8cd01d49,0x27ce54b5dfbdecf62304a1d3adf97fdaaa90cb92ba87bb437b43ecaf469e5096c2e6bbddc51f53af461c19cb73fe089e640d162fdcbb6e91cd6f6c207b501e23ee2b0d07dafd6594366641bc8a803071434cf80d5dc48cf0aa199dffabdae556a4d328bd3dd100911a4b5456c28ec961f582479bfdc1097930a937d9ea4fcfc36d43756f10bdfa736f94d81f9a588c5b2e24658db1af7c76888f7164afc9adc1c7595a0ffe057a87d385b0a38717067fcad44,0x1f2629380bb4a25ceb9d2f4804bb14d90ead38dcfa0a3f5041b2bb842c129e6e988cd08eca184e5a7c4a88758a66682e8e6928f50005f39d5ffecfb725c0876ff60679f64feaf2ef2226e7c13b2f475f956dc78fd6e181d29d0885eba58c381b39d1bd552ba1f144c03dde06a4168e6fd2383db4506e4c70f8ba5d641be920beffd5d1aecb42f4a957ebab94790569f89a71770de7868d256e499bec1405f7312a4210edb5ff091dfb00784340a90de9a8f404,0x4587caf15e4f6b150f814835177f79f0fd246eb22f3f0848517d99630c9d9b82c0451a399056dc47b1368afda0c05962bb002d78d2979d2cd73533d606c993d1b9427cdfb84f1b4446f950d70969f4aed7af87c21681aadec1b18f98affaf6ba9f6d093f84e6226b3702a81f4481e712705b6b070079aea061e25f95154e44570eed0637bb9615933fcda5ba144b67a7165aa77c5d154e4837e162e11f619883ec082ec48943eb7e87370e6ebb4f8306149ae29ec,0x28d08b5654b9f495e66112aba4e0479a2ffcc364ec293ec341530646d0809f34dd85bf7f0864b07a56426b9f46cbba73a757bcca6ab759ed555e054566a1349e84358fce0c20412944c423230a0dda3627df9fe5af0ca1b4433ceb4b441b0ba3487b434850b10cb30ea5dfc5895db4f45ee4a7bbcc3eef0177323c74802435f04bb98fd343bb289cfe0cd102ca6a863cf9f634f1ecb84cbe411b29e3e0152689ca3daba3f008b9992f96ea9302866a3233b6715f988,0x1bd55aac854c53ec67af3b36b523c435278352751fc3430b2e4e8ab1e3937b7707fa7a185b68ec9b318ddea5ca2e864262a9d35765cdc9b5ae350a296ed6106ce093c6ddf3e0054ac084a81111e083b7f4fc24ce841be650a48e7c25f25dbc1a76deae570c83271558a2ddd4897ec3abb3b6418a1f81daa08f1defb96b99e5997171c29d91ab0eff77d3a07fd348b9101b83bc98f008a0060c4a7c69766f417392e7ebed80387428d3a6dbfa78c0561b5c539178f6dae,0x148a64f0c8688b4c96c6e2cf0be66f431352f37c6a54fe6e704b958ccb6597fadda8904e46d0a24843b7ad5b3c380868025c9cfc3083b98ed62124331095ecea6dbd16adc17809be6e6ec845e84658b036db181cf6dc52ee5642ca598ae3ae547f774dbf880744da183ca4c31625dd294fcb13e8477833697f9906e481504c3415dccf4f47c9afeb8e8a036bc503f954010c9caf8fec6067a21aa93d596bb61d38b1f76172bb0b86394455c4e91c95d14b76ea23fbbb86,0x34c5e1b6b431e743e46cbcc660b5cac595cdb88ccb769dd6e0b5f155362bdcbc1d014b8feafe0ec7adab6094ca97dfc2723a07c1d820d5c7fa62941eb1bb670fb9d9baddd79e569ae265a9de97ca1c93b11a4723faa62e921d61c12c9caf3d847cddc5c12317aec3e10e98df8a589364da46ef74fde6f29e96f961ca50b2d54a82fc215bffb42ebd7ec1bf2b335144e5a8e6f71191a11a8002c8653e89e40ce57ed09e5df2e38f5e9e33f01f04c41f6f77bddd46ef4dd59b,0xf110b56e68dcf7a1bf2e1ed7f9f77f1ab2a18e70e113ef88d5b23b6f8aed5572e1732ab3dfd56cadcc98026383ebc86e5b28eadb4868c92d241f2082bb612bf98ec99da59b461d5ee46cee98d3a27bc2331949c78e0225eebc008f7bb7f98cdf2b2032cdabf13f68347b86b29b73bec456a74f8b5f6d43da8f3614f63a3980f0e2d68242979dfdb8f0666b3d7171c332864c33d2ffc6c71d0b6109f6b2cf37c6da4f3d446bdd64570e7d0d0cad5cd8d8a375d5c70c58e3286,0x1b4c3bde134e638f4913f78fb371e28652e03a27b7c682a7a3ec4f31d972872416097768439a4b7538964109a7c0cd137897137d848a829a0ce16a5c3282e88d11087e6893b233bdad0c8bb789938a7350bef1b264fc00a816f01c2aa082e8b83ee8aa83f600de9f3585430e08dc7ec99aa1a9e93709090d504e2d8c07e74d4a6ca3ee89c2ebce88319d2cb3aa7d58da5d6d8f85454691571d1e5729390e911dba753bea7cb971713cb54fb8c6028d0cb6fe3a917364b30b0a15]

end A71524Data

namespace A71524Data

def lowerCodes (shift : ℕ) : List ℕ := if shift = 0 then lowerCodes0 else lowerCodes1
def upperCodes (shift : ℕ) : List ℕ := if shift = 0 then upperCodes0 else upperCodes1

def row (shift i : ℕ) : List ℕ := unpack (i+1) ((lowerCodes shift)[i]?.getD 0)
def cols (shift : ℕ) : List (List ℕ) := columns (upperCodes shift)
def offset (shift : ℕ) : ℕ := if shift = 0 then 1 else 3

def want (shift i j : ℕ) : ℕ :=
  if A71524Prime.primeB ((2*permNat shift i+offset shift)^2+(2*j+2)^2) = true then 1 else 0

def rowValid (shift i : ℕ) : Bool := A71524Dot.checkCols 173 (row shift i) (want shift i) 0 (cols shift)

def lowerMat (shift : ℕ) : Matrix (Fin 200) (Fin 200) (ZMod 173) :=
  A71524Assembly.lower (fun i => row shift i.val)
def upperMat (shift : ℕ) : Matrix (Fin 200) (Fin 200) (ZMod 173) :=
  A71524Assembly.upper (cols shift)

lemma upperCodes_length (shift : ℕ) : (upperCodes shift).length = 200 := by
  unfold upperCodes
  split <;> rfl

lemma cols_length (shift : ℕ) : (cols shift).length = 200 := by
  rw [cols, columns_length, upperCodes_length]

lemma row_length (shift i : ℕ) : (row shift i).length = i+1 := by
  exact unpack_length _ _

lemma cols_index_length (shift : ℕ) (j : Fin 200) :
    ((cols shift)[j.val]?.getD []).length = j.val+1 := by
  apply columns_get_length
  rw [upperCodes_length]
  exact j.isLt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def diagonal0 : ∀ i : Fin 200, lowerMat 0 i i ≠ 0 ∧ upperMat 0 i i ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def diagonal1 : ∀ i : Fin 200, lowerMat 1 i i ≠ 0 ∧ upperMat 1 i i ≠ 0 := by
  decide +kernel

lemma want_cast (shift i j : ℕ) :
    (want shift i j : ZMod 173) =
      if ((2*permNat shift i+offset shift)^2+(2*j+2)^2).Prime then 1 else 0 := by
  simp only [want, A71524Prime.primeB_iff]
  split_ifs <;> rfl

lemma wanted_even :
    A71524Assembly.wanted (p:=173) (fun i : Fin 200 => want 0 i.val) =
      ((A71524Parity.evenBlock 200).map (fun x => (x : ZMod 173))).submatrix sigmaEven id := by
  ext i j
  change (want 0 i.val j.val : ZMod 173) = _
  rw [want_cast]
  simp only [Matrix.submatrix_apply, Matrix.map_apply, A71524Parity.evenBlock,
    sigmaEven_val, id_eq, offset, if_pos rfl]
  split_ifs <;> rfl

lemma wanted_odd :
    A71524Assembly.wanted (p:=173) (fun i : Fin 200 => want 1 i.val) =
      ((A71524Parity.oddBlock 200).map (fun x => (x : ZMod 173))).submatrix sigmaOdd id := by
  ext i j
  change (want 1 i.val j.val : ZMod 173) = _
  rw [want_cast]
  simp only [Matrix.submatrix_apply, Matrix.map_apply, A71524Parity.oddBlock,
    sigmaOdd_val, id_eq, offset, if_neg (by decide : ¬(1 : ℕ)=0)]
  split_ifs <;> rfl

def evenCertificate (hcheck : ∀ i : Fin 200, rowValid 0 i.val = true) :
    A71524Assembly.ModularLU (A71524Parity.evenBlock 200) 15 where
  perm := sigmaEven
  lower := lowerMat 0
  upper := upperMat 0
  fixes_tail := sigmaEven_tail
  product_eq := by
    rw [← wanted_even]
    exact A71524Assembly.matrix_eq_mul_of_triangular_lengths
      (fun i : Fin 200 => row 0 i.val) (cols 0) (fun i : Fin 200 => want 0 i.val)
      (cols_length 0) (fun i => (row_length 0 i.val).le)
      (fun j => (cols_index_length 0 j).le) hcheck
  is_lower := A71524Assembly.lower_triangular _ (fun i => (row_length 0 i.val).le)
  is_upper := A71524Assembly.upper_triangular _ (fun j => (cols_index_length 0 j).le)
  lower_diag := fun i => (diagonal0 i).1
  upper_diag := fun i => (diagonal0 i).2

def oddCertificate (hcheck : ∀ i : Fin 200, rowValid 1 i.val = true) :
    A71524Assembly.ModularLU (A71524Parity.oddBlock 200) 14 where
  perm := sigmaOdd
  lower := lowerMat 1
  upper := upperMat 1
  fixes_tail := sigmaOdd_tail
  product_eq := by
    rw [← wanted_odd]
    exact A71524Assembly.matrix_eq_mul_of_triangular_lengths
      (fun i : Fin 200 => row 1 i.val) (cols 1) (fun i : Fin 200 => want 1 i.val)
      (cols_length 1) (fun i => (row_length 1 i.val).le)
      (fun j => (cols_index_length 1 j).le) hcheck
  is_lower := A71524Assembly.lower_triangular _ (fun i => (row_length 1 i.val).le)
  is_upper := A71524Assembly.upper_triangular _ (fun j => (cols_index_length 1 j).le)
  lower_diag := fun i => (diagonal1 i).1
  upper_diag := fun i => (diagonal1 i).2

theorem conditional_solution
    (he : ∀ i : Fin 200, rowValid 0 i.val = true)
    (ho : ∀ i : Fin 200, rowValid 1 i.val = true) :
    OMA.R_OeisA71524_conjecture1_R1.H3 :=
  A71524Assembly.H3_of_two_certificates (evenCertificate he) (oddCertificate ho)

end A71524Data

/- Each block checks the eight rows at one quotient of the row index.
The proof-valued definitions keep this evaluation sequential. -/
namespace A71524Data

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_0 : ∀ i : Fin 8, rowValid 0 (0 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_1 : ∀ i : Fin 8, rowValid 0 (8 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_2 : ∀ i : Fin 8, rowValid 0 (16 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_3 : ∀ i : Fin 8, rowValid 0 (24 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_4 : ∀ i : Fin 8, rowValid 0 (32 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_5 : ∀ i : Fin 8, rowValid 0 (40 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_6 : ∀ i : Fin 8, rowValid 0 (48 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_7 : ∀ i : Fin 8, rowValid 0 (56 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_8 : ∀ i : Fin 8, rowValid 0 (64 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_9 : ∀ i : Fin 8, rowValid 0 (72 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_10 : ∀ i : Fin 8, rowValid 0 (80 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_11 : ∀ i : Fin 8, rowValid 0 (88 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_12 : ∀ i : Fin 8, rowValid 0 (96 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_13 : ∀ i : Fin 8, rowValid 0 (104 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_14 : ∀ i : Fin 8, rowValid 0 (112 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_15 : ∀ i : Fin 8, rowValid 0 (120 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_16 : ∀ i : Fin 8, rowValid 0 (128 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_17 : ∀ i : Fin 8, rowValid 0 (136 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_18 : ∀ i : Fin 8, rowValid 0 (144 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_19 : ∀ i : Fin 8, rowValid 0 (152 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_20 : ∀ i : Fin 8, rowValid 0 (160 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_21 : ∀ i : Fin 8, rowValid 0 (168 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_22 : ∀ i : Fin 8, rowValid 0 (176 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_23 : ∀ i : Fin 8, rowValid 0 (184 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock0_24 : ∀ i : Fin 8, rowValid 0 (192 + i.val) = true := by
  decide +kernel

theorem checked_even (i : Fin 200) : rowValid 0 i.val = true := by
  have verified (b : Fin 25) (r : Fin 8) : rowValid 0 (8 * b.val + r.val) = true := by
    fin_cases b
    · exact checkRowBlock0_0 r
    · exact checkRowBlock0_1 r
    · exact checkRowBlock0_2 r
    · exact checkRowBlock0_3 r
    · exact checkRowBlock0_4 r
    · exact checkRowBlock0_5 r
    · exact checkRowBlock0_6 r
    · exact checkRowBlock0_7 r
    · exact checkRowBlock0_8 r
    · exact checkRowBlock0_9 r
    · exact checkRowBlock0_10 r
    · exact checkRowBlock0_11 r
    · exact checkRowBlock0_12 r
    · exact checkRowBlock0_13 r
    · exact checkRowBlock0_14 r
    · exact checkRowBlock0_15 r
    · exact checkRowBlock0_16 r
    · exact checkRowBlock0_17 r
    · exact checkRowBlock0_18 r
    · exact checkRowBlock0_19 r
    · exact checkRowBlock0_20 r
    · exact checkRowBlock0_21 r
    · exact checkRowBlock0_22 r
    · exact checkRowBlock0_23 r
    · exact checkRowBlock0_24 r
  have h := i.isLt
  have hindex : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  simpa only [hindex] using verified ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_0 : ∀ i : Fin 8, rowValid 1 (0 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_1 : ∀ i : Fin 8, rowValid 1 (8 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_2 : ∀ i : Fin 8, rowValid 1 (16 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_3 : ∀ i : Fin 8, rowValid 1 (24 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_4 : ∀ i : Fin 8, rowValid 1 (32 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_5 : ∀ i : Fin 8, rowValid 1 (40 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_6 : ∀ i : Fin 8, rowValid 1 (48 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_7 : ∀ i : Fin 8, rowValid 1 (56 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_8 : ∀ i : Fin 8, rowValid 1 (64 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_9 : ∀ i : Fin 8, rowValid 1 (72 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_10 : ∀ i : Fin 8, rowValid 1 (80 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_11 : ∀ i : Fin 8, rowValid 1 (88 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_12 : ∀ i : Fin 8, rowValid 1 (96 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_13 : ∀ i : Fin 8, rowValid 1 (104 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_14 : ∀ i : Fin 8, rowValid 1 (112 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_15 : ∀ i : Fin 8, rowValid 1 (120 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_16 : ∀ i : Fin 8, rowValid 1 (128 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_17 : ∀ i : Fin 8, rowValid 1 (136 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_18 : ∀ i : Fin 8, rowValid 1 (144 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_19 : ∀ i : Fin 8, rowValid 1 (152 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_20 : ∀ i : Fin 8, rowValid 1 (160 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_21 : ∀ i : Fin 8, rowValid 1 (168 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_22 : ∀ i : Fin 8, rowValid 1 (176 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_23 : ∀ i : Fin 8, rowValid 1 (184 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checkRowBlock1_24 : ∀ i : Fin 8, rowValid 1 (192 + i.val) = true := by
  decide +kernel

theorem checked_odd (i : Fin 200) : rowValid 1 i.val = true := by
  have verified (b : Fin 25) (r : Fin 8) : rowValid 1 (8 * b.val + r.val) = true := by
    fin_cases b
    · exact checkRowBlock1_0 r
    · exact checkRowBlock1_1 r
    · exact checkRowBlock1_2 r
    · exact checkRowBlock1_3 r
    · exact checkRowBlock1_4 r
    · exact checkRowBlock1_5 r
    · exact checkRowBlock1_6 r
    · exact checkRowBlock1_7 r
    · exact checkRowBlock1_8 r
    · exact checkRowBlock1_9 r
    · exact checkRowBlock1_10 r
    · exact checkRowBlock1_11 r
    · exact checkRowBlock1_12 r
    · exact checkRowBlock1_13 r
    · exact checkRowBlock1_14 r
    · exact checkRowBlock1_15 r
    · exact checkRowBlock1_16 r
    · exact checkRowBlock1_17 r
    · exact checkRowBlock1_18 r
    · exact checkRowBlock1_19 r
    · exact checkRowBlock1_20 r
    · exact checkRowBlock1_21 r
    · exact checkRowBlock1_22 r
    · exact checkRowBlock1_23 r
    · exact checkRowBlock1_24 r
  have h := i.isLt
  have hindex : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  simpa only [hindex] using verified ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩

end A71524Data

theorem OMA.solution : OMA.R_OeisA71524_conjecture1_R1.H3 :=
  A71524Data.conditional_solution A71524Data.checked_even A71524Data.checked_odd
