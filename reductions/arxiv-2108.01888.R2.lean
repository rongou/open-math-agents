import OMAStatements.S_arxiv_2108_01888

/-!
# Controllability and rational-orthogonal spectral rigidity reduction for Haemers' conjecture

This reduction proves the algebraic core of the Wang–Xu program for Haemers' conjecture:
1. Over any commutative ring, the rank-one determinant update
   `det (M + J) = det M + ∑ i, ∑ j, M.adjugate i j` holds via Cramer's rule.
2. For any rational matrix `A`, the adjugate of `X • 1 - A` is explicitly expressed in
   terms of the powers of `A` and the coefficients of `A.charpoly` via Cayley–Hamilton.
3. Consequently, generalized cospectrality (`specPoly H = specPoly G` and
   `specPoly Hᶜ = specPoly Gᶜ`) forces all total walk counts `1ᵀ A^k 1` to coincide,
   hence `W(H)ᵀ W(H) = W(G)ᵀ W(G)` where `W(G)` is the walk matrix `[1, A 1, …, A^(n-1) 1]`.
4. Whenever `G` is controllable (`det W(G) ≠ 0`), any generalized cospectral mate `H`
   produces a rational orthogonal matrix `Q = W(G) W(H)⁻¹` fixing `1` and intertwining
   `A_G` with `A_H` (`Qᵀ A_G Q = A_H`).
5. Any integral orthogonal matrix fixing `1` is a permutation matrix, yielding a graph
   isomorphism `G ≃g H`.

Combining these proved theorems with a density union bound reduces Haemers' conjecture to
three natural density statements:
- `H1`: almost all graphs are controllable (`det W(G) ≠ 0`), a theorem of O'Rourke and Touri;
- `H2`: almost all graphs admit no non-integral rational orthogonal matrix `Q` fixing `1`
  that conjugates `A_G` to the adjacency matrix of another graph;
- `H3`: almost all graphs have every cospectral mate generalized-cospectral.
-/

namespace OMA.R_arxiv_2108_01888_R2

open OMA.S_arxiv_2108_01888 Polynomial Matrix
open scoped BigOperators

/-- The all-ones `n × n` matrix over a ring `R`. -/
private def allOnesMat (n : ℕ) (R : Type) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => (1 : R)

/-- The all-ones vector of length `n`. -/
private def onesVec (n : ℕ) (R : Type) [One R] : Fin n → R :=
  fun _ => (1 : R)

/-- The walk matrix `W(G)` over `ℚ`, whose `j`-th column is `A_G^j · 1`. -/
private noncomputable def walkMat {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℚ :=
  open Classical in
  Matrix.of fun i j => ((G.adjMatrix ℚ ^ (j : ℕ)).mulVec (onesVec n ℚ)) i

/-- Total number of walks of length `k` in `G` (over `ℚ`). -/
private noncomputable def totalWalks {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℚ :=
  open Classical in
  ∑ i : Fin n, ∑ j : Fin n, (G.adjMatrix ℚ ^ k) i j

/-- Rational-orthogonal rigidity of `G`: every rational orthogonal matrix fixing `1`
that conjugates `A_G` to the adjacency matrix of another graph has integer entries. -/
private def IsRatOrthRigid {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  open Classical in
  ∀ Q : Matrix (Fin n) (Fin n) ℚ,
    Qᵀ * Q = 1 → Q.mulVec (onesVec n ℚ) = onesVec n ℚ →
    (∃ H : SimpleGraph (Fin n), Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ) →
    ∀ i j, ∃ z : ℤ, Q i j = (z : ℚ)

/-- Rank-one determinant update `det (M + J) = det M + ∑ i, ∑ j, adj(M) i j` over any
commutative ring. -/
private theorem det_add_allOnes {n : ℕ} {R : Type} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    (M + allOnesMat n R).det = M.det + ∑ i : Fin n, ∑ j : Fin n, M.adjugate i j := by
  let part (k : ℕ) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if j.val < k then M i j + 1 else M i j
  have hpart0 : part 0 = M := by
    ext i j
    simp [part]
  have hpartn : part n = M + allOnesMat n R := by
    ext i j
    simp [part, allOnesMat, j.isLt]
  have hdet_col : ∀ (k : Fin n),
      ((part k.val).updateCol k (onesVec n R)).det = (M.updateCol k (onesVec n R)).det := by
    intro k
    let step (m : ℕ) : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun i j =>
        if j = k then 1 else if j.val < m then M i j + 1 else M i j
    have hstep0 : step 0 = M.updateCol k (onesVec n R) := by
      ext i j
      by_cases hjk : j = k
      · subst hjk; simp [step, onesVec]
      · simp [step, hjk]
    have hstepk : step k.val = (part k.val).updateCol k (onesVec n R) := by
      ext i j
      by_cases hjk : j = k
      · subst hjk; simp [step, onesVec]
      · simp [step, part, hjk]
    rw [← hstepk, ← hstep0]
    suffices ∀ m : ℕ, m ≤ k.val → (step m).det = (step 0).det from this k.val le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hmk : m < k.val := Nat.lt_of_succ_le hm
      have hmn : m < n := Nat.lt_trans hmk k.isLt
      let j₀ : Fin n := ⟨m, hmn⟩
      have hj₀k : j₀ ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [j₀] at hv
        omega
      have hupd : step (m + 1) = (step m).updateCol j₀ (fun i => M i j₀ + 1) := by
        ext i j
        by_cases hjj : j = j₀
        · subst hjj
          simp [step, hj₀k, j₀]
        · have hjne : j.val ≠ m := fun h => hjj (Fin.ext h)
          have hlt : (j.val < m + 1) ↔ (j.val < m) := by omega
          by_cases hjk : j = k
          · subst hjk; simp [step, Matrix.updateCol_ne hjj]
          · simp [step, Matrix.updateCol_ne hjj, hjk, hlt]
      have hupd0 : step m = (step m).updateCol j₀ (fun i => M i j₀) := by
        ext i j
        by_cases hjj : j = j₀
        · subst hjj; simp [step, hj₀k, j₀]
        · simp [Matrix.updateCol_ne hjj]
      have hzero : ((step m).updateCol j₀ (onesVec n R)).det = 0 := by
        apply Matrix.det_zero_of_column_eq hj₀k
        intro i
        simp [Matrix.updateCol_self, Matrix.updateCol_ne hj₀k.symm, step, onesVec]
      rw [hupd]
      change ((step m).updateCol j₀ ((fun i => M i j₀) + onesVec n R)).det = (step 0).det
      rw [Matrix.det_updateCol_add, hzero, add_zero, ← hupd0]
      exact ih (Nat.le_of_lt hmk)
  have hind : ∀ m : ℕ, m ≤ n →
      (part m).det = M.det + ∑ k : Fin n, if k.val < m then (M.updateCol k (onesVec n R)).det else 0 := by
    intro m hm
    induction m with
    | zero => simp [hpart0]
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      let k₀ : Fin n := ⟨m, hmn⟩
      have hupd : part (m + 1) = (part m).updateCol k₀ ((fun i => M i k₀) + onesVec n R) := by
        ext i j
        by_cases hjk : j = k₀
        · subst hjk; simp [part, onesVec, k₀]
        · have hjne : j.val ≠ m := fun h => hjk (Fin.ext h)
          have hlt : (j.val < m + 1) ↔ (j.val < m) := by omega
          simp [part, Matrix.updateCol_ne hjk, hlt]
      have hupd0 : part m = (part m).updateCol k₀ (fun i => M i k₀) := by
        ext i j
        by_cases hjk : j = k₀
        · subst hjk; simp [part, k₀]
        · simp [Matrix.updateCol_ne hjk]
      rw [hupd, Matrix.det_updateCol_add, ← hupd0, hdet_col k₀, ih (Nat.le_of_lt hmn)]
      have hsum : (∑ k : Fin n, if k.val < m + 1 then (M.updateCol k (onesVec n R)).det else 0) =
          (∑ k : Fin n, if k.val < m then (M.updateCol k (onesVec n R)).det else 0) +
            (M.updateCol k₀ (onesVec n R)).det := by
        have hpt : ∀ k : Fin n,
            (if k.val < m + 1 then (M.updateCol k (onesVec n R)).det else 0) =
            (if k.val < m then (M.updateCol k (onesVec n R)).det else 0) +
            (if k = k₀ then (M.updateCol k (onesVec n R)).det else 0) := by
          intro k
          by_cases hlt : k.val < m
          · have hne : k ≠ k₀ := fun h => by subst h; exact lt_irrefl _ hlt
            have hlt' : k.val < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt', hne]
          · by_cases heq : k = k₀
            · subst heq; simp [k₀]
            · have hne : k.val ≠ m := fun h => heq (Fin.ext h)
              have hnot : ¬ k.val < m + 1 := by omega
              simp [hlt, hnot, heq]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp
      rw [hsum, add_assoc]
  have hfull := hind n le_rfl
  rw [hpartn] at hfull
  rw [hfull]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_pos k.isLt, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, onesVec]

/-- Explicit polynomial formula for the adjugate of `charmatrix A` over `ℚ[X]`. -/
private theorem adjugate_charmatrix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.charmatrix.adjugate =
      ∑ m : Fin n, ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) •
        (∑ j ∈ Finset.Icc (m.val + 1) n,
          Polynomial.C (A.charpoly.coeff j) • (A ^ (j - m.val - 1)).map Polynomial.C) := by
  let R : Matrix (Fin n) (Fin n) ℚ[X] :=
    ∑ m : Fin n, ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) •
      (∑ j ∈ Finset.Icc (m.val + 1) n,
        Polynomial.C (A.charpoly.coeff j) • (A ^ (j - m.val - 1)).map Polynomial.C)
  have hchar : A.charmatrix = (Polynomial.X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - A.map Polynomial.C := by
    ext i j
    rw [Matrix.charmatrix_apply]
    by_cases h : i = j <;> simp [h]
  have hmul : A.charmatrix * R = A.charpoly • (1 : Matrix (Fin n) (Fin n) ℚ[X]) := by
    have hcoeff : ∀ j : ℕ, j ≤ n →
        ((Polynomial.X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - A.map Polynomial.C) *
          (∑ m : Fin n, if m.val < j then
            ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0) =
        ((Polynomial.X : ℚ[X]) ^ j) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - (A ^ j).map Polynomial.C := by
      intro j hjn
      induction j with
      | zero => simp
      | succ j ih =>
        have hjle : j ≤ n := Nat.le_of_succ_le hjn
        have hjn' : j < n := Nat.lt_of_succ_le hjn
        let j₀ : Fin n := ⟨j, hjn'⟩
        have hsplit : (∑ m : Fin n, if m.val < j + 1 then
              ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j + 1 - m.val - 1)).map Polynomial.C else 0) =
            ((Polynomial.X : ℚ[X]) ^ j) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) +
            (A.map Polynomial.C) *
              (∑ m : Fin n, if m.val < j then
                ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0) := by
          rw [Matrix.mul_sum]
          have hpt : ∀ m : Fin n,
              (if m.val < j + 1 then
                ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j + 1 - m.val - 1)).map Polynomial.C else 0) =
              (if m = j₀ then ((Polynomial.X : ℚ[X]) ^ j) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) else 0) +
              (A.map Polynomial.C) *
                (if m.val < j then
                  ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0) := by
            intro m
            by_cases hlt : m.val < j
            · have hne : m ≠ j₀ := fun h => by subst h; exact lt_irrefl _ hlt
              have hlt' : m.val < j + 1 := Nat.lt_succ_of_lt hlt
              have hexp : j + 1 - m.val - 1 = (j - m.val - 1) + 1 := by omega
              rw [if_pos hlt', if_neg hne, if_pos hlt, zero_add, hexp, pow_succ',
                Matrix.map_mul, Matrix.mul_smul]
            · by_cases heq : m = j₀
              · subst heq
                simp [j₀, Matrix.map_one]
              · have hne : m.val ≠ j := fun h => heq (Fin.ext h)
                have hnot : ¬ m.val < j + 1 := by omega
                simp [hlt, heq, hnot]
          simp_rw [hpt, Finset.sum_add_distrib]
          simp
        rw [hsplit, Matrix.mul_add]
        have hcomm : ((Polynomial.X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - A.map Polynomial.C) *
            (A.map Polynomial.C) =
            (A.map Polynomial.C) *
            ((Polynomial.X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - A.map Polynomial.C) := by
          simp [Matrix.sub_mul, Matrix.mul_sub]
        rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ih hjle]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, ← Matrix.map_mul, ← pow_succ',
          smul_smul, ← pow_succ']
        abel
    have hR : R = ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (A.charpoly.coeff j) •
          (∑ m : Fin n, if m.val < j then
            ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0) := by
      simp only [R, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsub : ∀ j ∈ Finset.range (n + 1),
          Polynomial.C (A.charpoly.coeff j) •
            (if m.val < j then ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0) =
          if j ∈ Finset.Icc (m.val + 1) n then
            ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (Polynomial.C (A.charpoly.coeff j) • (A ^ (j - m.val - 1)).map Polynomial.C)
          else 0 := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hmj : m.val < j
        · have hmem : j ∈ Finset.Icc (m.val + 1) n := Finset.mem_Icc.mpr ⟨hmj, hjn⟩
          rw [if_pos hmj, if_pos hmem, smul_comm]
        · have hmem : j ∉ Finset.Icc (m.val + 1) n := fun h => hmj (Finset.mem_Icc.mp h).1
          rw [if_neg hmj, if_neg hmem, smul_zero]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hchar, hR, Matrix.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((Polynomial.X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - A.map Polynomial.C) *
          (Polynomial.C (A.charpoly.coeff j) •
            (∑ m : Fin n, if m.val < j then
              ((Polynomial.X : ℚ[X]) ^ (m : ℕ)) • (A ^ (j - m.val - 1)).map Polynomial.C else 0)) =
        (Polynomial.C (A.charpoly.coeff j) * (Polynomial.X : ℚ[X]) ^ j) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) -
          (A.charpoly.coeff j • A ^ j).map Polynomial.C := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.mul_smul, hcoeff j hjn, smul_sub, smul_smul]
      congr 1
      ext a b
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hpoly : ∑ j ∈ Finset.range (n + 1), Polynomial.C (A.charpoly.coeff j) * (Polynomial.X : ℚ[X]) ^ j =
        A.charpoly := by
      have hdeg : A.charpoly.natDegree < n + 1 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact Nat.lt_succ_self n
      conv_rhs => rw [Polynomial.as_sum_range' A.charpoly (n + 1) hdeg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hch : ∑ j ∈ Finset.range (n + 1), (A.charpoly.coeff j • A ^ j).map Polynomial.C = 0 := by
      have hmap : ∑ j ∈ Finset.range (n + 1), (A.charpoly.coeff j • A ^ j).map Polynomial.C =
          (∑ j ∈ Finset.range (n + 1), A.charpoly.coeff j • A ^ j).map Polynomial.C := by
        ext a b; simp [Matrix.sum_apply]
      rw [hmap]
      have hzero : ∑ j ∈ Finset.range (n + 1), A.charpoly.coeff j • A ^ j = 0 := by
        have hdeg : A.charpoly.natDegree < n + 1 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Nat.lt_succ_self n
        have haeval := Matrix.aeval_self_charpoly A
        rw [Polynomial.aeval_eq_sum_range' hdeg] at haeval
        simpa [Algebra.smul_def] using haeval
      rw [hzero]
      apply Matrix.ext
      intro a b
      simp
    rw [hpoly, hch, sub_zero]
  have hdet_ne : A.charmatrix.det ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hleft : A.charmatrix.adjugate * (A.charmatrix * R) =
      A.charmatrix.adjugate * (A.charpoly • (1 : Matrix (Fin n) (Fin n) ℚ[X])) :=
    congrArg (A.charmatrix.adjugate * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul] at hleft
  change A.charmatrix.det • R = A.charmatrix.det • A.charmatrix.adjugate at hleft
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hleft i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact (mul_left_cancel₀ hdet_ne hij).symm

/-- Complement adjacency matrix identity `A(Gᶜ) = J - I - A(G)`. -/
private theorem adjMatrix_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    open Classical in
    Gᶜ.adjMatrix ℚ = allOnesMat n ℚ - 1 - G.adjMatrix ℚ := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.adjMatrix_apply, allOnesMat]
  · by_cases hadj : G.Adj i j <;>
      simp [SimpleGraph.adjMatrix_apply, allOnesMat, hij, hadj]

/-- Casting the integer adjacency matrix of a graph to `ℚ`. -/
private theorem adjMatrix_rat_eq_map_int {n : ℕ} (G : SimpleGraph (Fin n)) :
    open Classical in
    G.adjMatrix ℚ = (G.adjMatrix ℤ).map (Int.castRingHom ℚ) := by
  classical
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- Leading coefficient of the characteristic polynomial of an `n × n` matrix is `1`. -/
private theorem charpoly_coeff_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.charpoly.coeff n = 1 := by
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : A.charpoly.coeff A.charpoly.natDegree = 1 := (Matrix.charpoly_monic A).leadingCoeff
  rwa [hdeg] at hmon

/-- The characteristic polynomial of the complement evaluated at `-X - 1` recovers
`(-1)^n * det (charmatrix A + J)`. -/
private theorem charpoly_compl_comp {n : ℕ} (G : SimpleGraph (Fin n)) :
    open Classical in
    (Gᶜ.adjMatrix ℚ).charpoly.comp (-Polynomial.X - 1) =
      (-1 : ℚ[X]) ^ n * ((G.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det := by
  classical
  let f : ℚ[X] →+* ℚ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
  have hf_comp : ∀ p : ℚ[X], f p = p.comp (-Polynomial.X - 1) := by
    intro p; simp [f, Polynomial.comp_eq_aeval, Polynomial.aeval_def]
  rw [← hf_comp, Matrix.charpoly, RingHom.map_det f (Gᶜ.adjMatrix ℚ).charmatrix]
  have hmat : f.mapMatrix (Gᶜ.adjMatrix ℚ).charmatrix =
      (-1 : ℚ[X]) • ((G.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.smul_apply, Matrix.add_apply, allOnesMat, Matrix.of_apply, smul_eq_mul,
      adjMatrix_compl]
    have hfX : f Polynomial.X = -Polynomial.X - 1 := by simp [f]
    by_cases hij : i = j
    · subst hij
      simp [hfX]
      ring
    · simp [hij]
      ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- Generalized cospectrality forces all total walk counts `1ᵀ A^k 1` to agree. -/
private theorem totalWalks_eq_of_genCospec {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hspec : specPoly H = specPoly G) (hcompl : specPoly Hᶜ = specPoly Gᶜ) :
    ∀ k : ℕ, totalWalks H k = totalWalks G k := by
  classical
  have hcp_of_spec : ∀ K₁ K₂ : SimpleGraph (Fin n),
      specPoly K₁ = specPoly K₂ → (K₁.adjMatrix ℚ).charpoly = (K₂.adjMatrix ℚ).charpoly := by
    intro K₁ K₂ h
    rw [adjMatrix_rat_eq_map_int K₁, adjMatrix_rat_eq_map_int K₂,
      Matrix.charpoly_map, Matrix.charpoly_map]
    exact congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  have hcp_eq : (H.adjMatrix ℚ).charpoly = (G.adjMatrix ℚ).charpoly := hcp_of_spec H G hspec
  have hcp_compl : (Hᶜ.adjMatrix ℚ).charpoly = (Gᶜ.adjMatrix ℚ).charpoly := by
    convert hcp_of_spec Hᶜ Gᶜ hcompl
  have hdet_add : ((H.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det =
      ((G.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det := by
    have h1 := charpoly_compl_comp H
    have h2 := charpoly_compl_comp G
    rw [hcp_compl] at h1
    have hmul : (-1 : ℚ[X]) ^ n * ((H.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det =
        (-1 : ℚ[X]) ^ n * ((G.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det :=
      h1.symm.trans h2
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) hmul
  have hadj_sum :
      (∑ i : Fin n, ∑ j : Fin n, (H.adjMatrix ℚ).charmatrix.adjugate i j) =
      (∑ i : Fin n, ∑ j : Fin n, (G.adjMatrix ℚ).charmatrix.adjugate i j) := by
    have hH := det_add_allOnes (H.adjMatrix ℚ).charmatrix
    have hG := det_add_allOnes (G.adjMatrix ℚ).charmatrix
    change ((H.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det =
      (H.adjMatrix ℚ).charpoly + _ at hH
    change ((G.adjMatrix ℚ).charmatrix + allOnesMat n ℚ[X]).det =
      (G.adjMatrix ℚ).charpoly + _ at hG
    rw [hdet_add, hcp_eq, hG] at hH
    exact add_left_cancel hH.symm
  have hcoeff_sum : ∀ (K : SimpleGraph (Fin n)) (m : Fin n),
      (∑ i : Fin n, ∑ j : Fin n, (K.adjMatrix ℚ).charmatrix.adjugate i j).coeff m.val =
        ∑ r ∈ Finset.Icc (m.val + 1) n,
          (K.adjMatrix ℚ).charpoly.coeff r * totalWalks K (r - m.val - 1) := by
    intro K m
    rw [adjugate_charmatrix_eq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simp only [Polynomial.finsetSum_coeff]
    have hinner : ∀ a b : Fin n,
        (∑ k : Fin n, ((Polynomial.X : ℚ[X]) ^ (k : ℕ) *
          ∑ r ∈ Finset.Icc (k.val + 1) n,
            Polynomial.C ((K.adjMatrix ℚ).charpoly.coeff r) *
              Polynomial.C ((K.adjMatrix ℚ ^ (r - k.val - 1)) a b)).coeff m.val) =
        ∑ r ∈ Finset.Icc (m.val + 1) n,
          (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b := by
      intro a b
      have hterm : ∀ k : Fin n,
          ((Polynomial.X : ℚ[X]) ^ (k : ℕ) *
            ∑ r ∈ Finset.Icc (k.val + 1) n,
              Polynomial.C ((K.adjMatrix ℚ).charpoly.coeff r) *
                Polynomial.C ((K.adjMatrix ℚ ^ (r - k.val - 1)) a b)).coeff m.val =
          if k = m then
            ∑ r ∈ Finset.Icc (m.val + 1) n,
              (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b
          else 0 := by
        intro k
        have hC : (∑ r ∈ Finset.Icc (k.val + 1) n,
            Polynomial.C ((K.adjMatrix ℚ).charpoly.coeff r) *
              Polynomial.C ((K.adjMatrix ℚ ^ (r - k.val - 1)) a b)) =
          Polynomial.C (∑ r ∈ Finset.Icc (k.val + 1) n,
            (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - k.val - 1)) a b) := by
          simp [map_sum, map_mul]
        rw [hC, mul_comm, Polynomial.coeff_C_mul_X_pow]
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : m.val ≠ k.val := fun h => hkm (Fin.ext h.symm)
          simp [hkm, hne]
      simp_rw [hterm]
      simp
    have hsum_inner :
        ∑ a : Fin n, ∑ b : Fin n,
          (∑ k : Fin n, ((Polynomial.X : ℚ[X]) ^ (k : ℕ) *
            ∑ r ∈ Finset.Icc (k.val + 1) n,
              Polynomial.C ((K.adjMatrix ℚ).charpoly.coeff r) *
                Polynomial.C ((K.adjMatrix ℚ ^ (r - k.val - 1)) a b)).coeff m.val) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ r ∈ Finset.Icc (m.val + 1) n,
          (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
    rw [hsum_inner]
    have hcomm2 : ∀ a : Fin n,
        ∑ r ∈ Finset.Icc (m.val + 1) n, ∑ b : Fin n,
          (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b =
        ∑ b : Fin n, ∑ r ∈ Finset.Icc (m.val + 1) n,
          (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b :=
      fun _ => Finset.sum_comm
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ r ∈ Finset.Icc (m.val + 1) n,
            (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b
        = ∑ a : Fin n, ∑ r ∈ Finset.Icc (m.val + 1) n, ∑ b : Fin n,
            (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b := by
          refine Finset.sum_congr rfl fun a _ => (hcomm2 a).symm
      _ = ∑ r ∈ Finset.Icc (m.val + 1) n, ∑ a : Fin n, ∑ b : Fin n,
            (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          change ∑ a : Fin n, ∑ b : Fin n,
              (K.adjMatrix ℚ).charpoly.coeff r * (K.adjMatrix ℚ ^ (r - m.val - 1)) a b =
            (K.adjMatrix ℚ).charpoly.coeff r *
              ∑ a : Fin n, ∑ b : Fin n, (K.adjMatrix ℚ ^ (r - m.val - 1)) a b
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hlt_n : ∀ k : ℕ, k < n → totalWalks H k = totalWalks G k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      let m : Fin n := ⟨n - 1 - k, by omega⟩
      have heq := congrArg (fun p : ℚ[X] => p.coeff m.val) hadj_sum
      rw [hcoeff_sum H m, hcoeff_sum G m, hcp_eq] at heq
      have htop : n ∈ Finset.Icc (m.val + 1) n := Finset.mem_Icc.mpr ⟨by simp [m]; omega, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ htop, ← Finset.add_sum_erase _ _ htop] at heq
      have hlead : (G.adjMatrix ℚ).charpoly.coeff n = 1 := charpoly_coeff_dim (G.adjMatrix ℚ)
      have hrest : ∀ r ∈ (Finset.Icc (m.val + 1) n).erase n,
          (G.adjMatrix ℚ).charpoly.coeff r * totalWalks H (r - m.val - 1) =
          (G.adjMatrix ℚ).charpoly.coeff r * totalWalks G (r - m.val - 1) := by
        intro r hr
        have hrmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)
        have hrne := Finset.ne_of_mem_erase hr
        have hlt : r - m.val - 1 < k := by simp [m] at hrmem ⊢; omega
        rw [ih (r - m.val - 1) hlt (Nat.lt_trans hlt hkn)]
      have hsum_eq := Finset.sum_congr rfl hrest
      rw [hsum_eq, hlead, one_mul, one_mul] at heq
      have hidx : n - m.val - 1 = k := by simp [m]; omega
      rw [hidx] at heq
      exact add_right_cancel heq
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hkn : k < n
    · exact hlt_n k hkn
    · have hrec : ∀ K : SimpleGraph (Fin n),
          totalWalks K k = - ∑ j ∈ Finset.range n,
            (K.adjMatrix ℚ).charpoly.coeff j * totalWalks K (k - n + j) := by
        intro K
        have hch := Matrix.aeval_self_charpoly (K.adjMatrix ℚ)
        have hdeg : (K.adjMatrix ℚ).charpoly.natDegree = n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at hch
        have hlead : (K.adjMatrix ℚ).charpoly.coeff n = 1 := charpoly_coeff_dim (K.adjMatrix ℚ)
        rw [hlead] at hch
        have hAn : K.adjMatrix ℚ ^ n =
            - ∑ j ∈ Finset.range n, (K.adjMatrix ℚ).charpoly.coeff j • (K.adjMatrix ℚ ^ j) := by
          have : (∑ j ∈ Finset.range n, (K.adjMatrix ℚ).charpoly.coeff j • K.adjMatrix ℚ ^ j) +
              K.adjMatrix ℚ ^ n = 0 := by
            simpa [Algebra.smul_def] using hch
          exact eq_neg_of_add_eq_zero_right this
        have hAk : K.adjMatrix ℚ ^ k =
            - ∑ j ∈ Finset.range n,
              (K.adjMatrix ℚ).charpoly.coeff j • (K.adjMatrix ℚ ^ (k - n + j)) := by
          have hk : k = (k - n) + n := by omega
          conv_lhs => rw [hk, pow_add, hAn, Matrix.mul_neg, Matrix.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_smul, ← pow_add]
        simp only [totalWalks, hAk, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_neg_distrib]
        congr 1
        calc ∑ i : Fin n, ∑ l : Fin n, ∑ j ∈ Finset.range n,
                (K.adjMatrix ℚ).charpoly.coeff j * (K.adjMatrix ℚ ^ (k - n + j)) i l
            = ∑ i : Fin n, ∑ j ∈ Finset.range n, ∑ l : Fin n,
                (K.adjMatrix ℚ).charpoly.coeff j * (K.adjMatrix ℚ ^ (k - n + j)) i l := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j ∈ Finset.range n, ∑ i : Fin n, ∑ l : Fin n,
                (K.adjMatrix ℚ).charpoly.coeff j * (K.adjMatrix ℚ ^ (k - n + j)) i l :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.mul_sum]
      rw [hrec H, hrec G, hcp_eq]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [ih (k - n + j) (by omega)]

/-- The Gram matrix `W(G)ᵀ W(G)` has `(i, j)`-entry `totalWalks G (i + j)`. -/
private theorem walkMat_transpose_mul_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    ((walkMat G)ᵀ * walkMat G) i j = totalWalks G (i.val + j.val) := by
  classical
  have hsym : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := G.isSymm_adjMatrix
  have hsym_pow : ∀ m : ℕ, (G.adjMatrix ℚ ^ m)ᵀ = G.adjMatrix ℚ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      conv_lhs => rw [pow_succ, Matrix.transpose_mul, hsym, ih, ← pow_succ']
  change ∑ k : Fin n,
      ((G.adjMatrix ℚ ^ (i : ℕ)).mulVec (onesVec n ℚ)) k *
      ((G.adjMatrix ℚ ^ (j : ℕ)).mulVec (onesVec n ℚ)) k = _
  simp only [Matrix.mulVec, dotProduct, onesVec, mul_one]
  calc ∑ k : Fin n, (∑ a : Fin n, (G.adjMatrix ℚ ^ i.val) k a) *
          (∑ b : Fin n, (G.adjMatrix ℚ ^ j.val) k b)
      = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
          (G.adjMatrix ℚ ^ i.val) a k * (G.adjMatrix ℚ ^ j.val) k b := by
        have h1 : ∀ k : Fin n,
            (∑ a : Fin n, (G.adjMatrix ℚ ^ i.val) k a) *
              (∑ b : Fin n, (G.adjMatrix ℚ ^ j.val) k b) =
            ∑ a : Fin n, ∑ b : Fin n,
              (G.adjMatrix ℚ ^ i.val) a k * (G.adjMatrix ℚ ^ j.val) k b := by
          intro k
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have heq : (G.adjMatrix ℚ ^ i.val) k a = (G.adjMatrix ℚ ^ i.val) a k := by
            have := congrFun (congrFun (hsym_pow i.val) a) k
            simpa [Matrix.transpose_apply] using this
          rw [heq]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin n, (G.adjMatrix ℚ ^ (i.val + j.val)) a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [pow_add, Matrix.mul_apply]

/-- Companion matrix of a polynomial `p` of degree `n`. -/
private noncomputable def companionMat (n : ℕ) (p : ℚ[X]) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if j.val + 1 = n then -p.coeff i.val
    else if i.val = j.val + 1 then 1 else 0

/-- Cayley–Hamilton intertwiner `A_G * W(G) = W(G) * C_{charpoly(A_G)}`. -/
private theorem adj_mul_walkMat_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    open Classical in
    G.adjMatrix ℚ * walkMat G = walkMat G * companionMat n (G.adjMatrix ℚ).charpoly := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ k : Fin n, G.adjMatrix ℚ i k * walkMat G k j =
      ((G.adjMatrix ℚ ^ (j.val + 1)).mulVec (onesVec n ℚ)) i := by
    have hvec : (G.adjMatrix ℚ).mulVec ((G.adjMatrix ℚ ^ j.val).mulVec (onesVec n ℚ)) =
        (G.adjMatrix ℚ ^ (j.val + 1)).mulVec (onesVec n ℚ) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    have hi := congrFun hvec i
    simpa [Matrix.mulVec, dotProduct, walkMat] using hi
  rw [hlhs]
  by_cases hlast : j.val + 1 = n
  · simp only [companionMat, Matrix.of_apply, if_pos hlast]
    have hch := Matrix.aeval_self_charpoly (G.adjMatrix ℚ)
    have hdeg : (G.adjMatrix ℚ).charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at hch
    have hlead : (G.adjMatrix ℚ).charpoly.coeff n = 1 := charpoly_coeff_dim (G.adjMatrix ℚ)
    rw [hlead] at hch
    have hAn : G.adjMatrix ℚ ^ n =
        - ∑ k : Fin n, (G.adjMatrix ℚ).charpoly.coeff k.val • (G.adjMatrix ℚ ^ k.val) := by
      have h0 : (∑ k : Fin n, (G.adjMatrix ℚ).charpoly.coeff k.val • G.adjMatrix ℚ ^ k.val) +
          G.adjMatrix ℚ ^ n = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (G.adjMatrix ℚ).charpoly.coeff k • G.adjMatrix ℚ ^ k)]
        simpa [Algebra.smul_def] using hch
      exact eq_neg_of_add_eq_zero_right h0
    rw [hlast, hAn, Matrix.neg_mulVec, Pi.neg_apply]
    simp only [walkMat, Matrix.of_apply, Matrix.mulVec, dotProduct, onesVec, mul_one,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  · have hjlt : j.val + 1 < n := by omega
    let j' : Fin n := ⟨j.val + 1, hjlt⟩
    have hcol : ∀ k : Fin n,
        walkMat G i k * companionMat n (G.adjMatrix ℚ).charpoly k j =
        if k = j' then walkMat G i j' else 0 := by
      intro k
      by_cases hkj : k = j'
      · subst hkj; simp [companionMat, hlast, j']
      · have hne : k.val ≠ j.val + 1 := fun h => hkj (Fin.ext h)
        simp [companionMat, hlast, hne, hkj]
    simp_rw [hcol]
    simp [walkMat, j']

/-- Wang–Xu (2006) controllability rigidity: if `G` is controllable (`det W(G) ≠ 0`) and
`H` is generalized cospectral with `G`, then `Q = W(G) W(H)⁻¹` is a rational orthogonal
matrix fixing `1` with `Qᵀ A_G Q = A_H`. -/
private theorem wang_xu_intertwiner {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hctrl : (walkMat G).det ≠ 0)
    (hspec : specPoly H = specPoly G) (hcompl : specPoly Hᶜ = specPoly Gᶜ) :
    open Classical in
    ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      Qᵀ * Q = 1 ∧ Q.mulVec (onesVec n ℚ) = onesVec n ℚ ∧
      Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ := by
  classical
  have hgram : (walkMat H)ᵀ * walkMat H = (walkMat G)ᵀ * walkMat G := by
    ext i j
    rw [walkMat_transpose_mul_apply H, walkMat_transpose_mul_apply G,
      totalWalks_eq_of_genCospec hspec hcompl]
  have hdetH_ne : (walkMat H).det ≠ 0 := by
    intro h0
    have hdet2 : ((walkMat H)ᵀ * walkMat H).det = ((walkMat G)ᵀ * walkMat G).det :=
      congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, h0] at hdet2
    simp only [mul_zero] at hdet2
    exact hctrl (mul_self_eq_zero.mp hdet2.symm)
  have hunitH : IsUnit (walkMat H).det := isUnit_iff_ne_zero.mpr hdetH_ne
  let Q : Matrix (Fin n) (Fin n) ℚ := walkMat G * (walkMat H)⁻¹
  have hQW : Q * walkMat H = walkMat G := by
    simp [Q, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitH]
  have horth : Qᵀ * Q = 1 := by
    have h1 : Qᵀ * Q = ((walkMat H)⁻¹)ᵀ * ((walkMat G)ᵀ * walkMat G) * (walkMat H)⁻¹ := by
      simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, ← hgram]
    calc ((walkMat H)⁻¹)ᵀ * ((walkMat H)ᵀ * walkMat H) * (walkMat H)⁻¹
        = (((walkMat H)⁻¹)ᵀ * (walkMat H)ᵀ) * (walkMat H * (walkMat H)⁻¹) := by
          simp [Matrix.mul_assoc]
      _ = (walkMat H * (walkMat H)⁻¹)ᵀ * (walkMat H * (walkMat H)⁻¹) := by
          rw [← Matrix.transpose_mul]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hunitH, Matrix.transpose_one, Matrix.one_mul]
  have hones : Q.mulVec (onesVec n ℚ) = onesVec n ℚ := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · ext i; exact Fin.elim0 i
    · let e0 : Fin n := ⟨0, hnpos⟩
      have hWcol : ∀ K : SimpleGraph (Fin n),
          (walkMat K).mulVec (fun k => if k = e0 then 1 else 0) = onesVec n ℚ := by
        intro K; ext i
        simp [Matrix.mulVec, dotProduct, walkMat, e0, onesVec, Matrix.one_apply]
      calc Q.mulVec (onesVec n ℚ)
          = Q.mulVec ((walkMat H).mulVec (fun k => if k = e0 then 1 else 0)) := by
            rw [hWcol H]
        _ = (Q * walkMat H).mulVec (fun k => if k = e0 then 1 else 0) := by
            rw [Matrix.mulVec_mulVec]
        _ = (walkMat G).mulVec (fun k => if k = e0 then 1 else 0) := by
            rw [hQW]
        _ = onesVec n ℚ := hWcol G
  have hcp_eq : (H.adjMatrix ℚ).charpoly = (G.adjMatrix ℚ).charpoly := by
    rw [adjMatrix_rat_eq_map_int H, adjMatrix_rat_eq_map_int G,
      Matrix.charpoly_map, Matrix.charpoly_map]
    exact congrArg (Polynomial.map (Int.castRingHom ℚ)) hspec
  have hinter : G.adjMatrix ℚ * Q = Q * H.adjMatrix ℚ := by
    have hG := adj_mul_walkMat_eq G
    have hH := adj_mul_walkMat_eq H
    rw [hcp_eq] at hH
    have hC : companionMat n (G.adjMatrix ℚ).charpoly * (walkMat H)⁻¹ =
        (walkMat H)⁻¹ * H.adjMatrix ℚ := by
      have h1 : (walkMat H)⁻¹ * (H.adjMatrix ℚ * walkMat H) * (walkMat H)⁻¹ =
          (walkMat H)⁻¹ * (walkMat H * companionMat n (G.adjMatrix ℚ).charpoly) * (walkMat H)⁻¹ := by
        rw [hH]
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunitH, Matrix.mul_one] at h1
      rw [← Matrix.mul_assoc (walkMat H)⁻¹ (walkMat H), Matrix.nonsing_inv_mul _ hunitH,
        Matrix.one_mul] at h1
      exact h1.symm
    calc G.adjMatrix ℚ * Q
        = (G.adjMatrix ℚ * walkMat G) * (walkMat H)⁻¹ := by simp [Q, Matrix.mul_assoc]
      _ = (walkMat G * companionMat n (G.adjMatrix ℚ).charpoly) * (walkMat H)⁻¹ := by rw [hG]
      _ = walkMat G * (companionMat n (G.adjMatrix ℚ).charpoly * (walkMat H)⁻¹) := by
          rw [Matrix.mul_assoc]
      _ = walkMat G * ((walkMat H)⁻¹ * H.adjMatrix ℚ) := by rw [hC]
      _ = Q * H.adjMatrix ℚ := by simp [Q, Matrix.mul_assoc]
  have hconj : Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ := by
    rw [Matrix.mul_assoc, hinter, ← Matrix.mul_assoc, horth, Matrix.one_mul]
  exact ⟨Q, horth, hones, hconj⟩

/-- An integral orthogonal matrix fixing `1` and conjugating `A_G` to `A_H` is a
permutation matrix, yielding a graph isomorphism `G ≃g H`. -/
private theorem iso_of_int_orth_intertwiner {n : ℕ} {G H : SimpleGraph (Fin n)}
    (Q : Matrix (Fin n) (Fin n) ℚ)
    (horth : Qᵀ * Q = 1) (hones : Q.mulVec (onesVec n ℚ) = onesVec n ℚ)
    (hconj : open Classical in Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ)
    (hint : ∀ i j, ∃ z : ℤ, Q i j = (z : ℚ)) :
    Nonempty (G ≃g H) := by
  classical
  choose Z hZ using hint
  have hQ_eq : ∀ i j, Q i j = (Z i j : ℚ) := hZ
  have hcol_sq : ∀ j : Fin n, ∑ i : Fin n, (Z i j) ^ 2 = 1 := by
    intro j
    have hjj := congrFun (congrFun horth j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, hQ_eq] at hjj
    have hcast : ((∑ i : Fin n, (Z i j) ^ 2 : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      simpa [sq] using hjj
    exact_mod_cast hcast
  have hQQt : Q * Qᵀ = 1 := by
    have hdetQ : IsUnit Q.det := by
      have h1 := congrArg Matrix.det horth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1)
    have hinv : Qᵀ = Q⁻¹ := by
      calc Qᵀ = Qᵀ * 1 := (Matrix.mul_one _).symm
        _ = Qᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdetQ]
        _ = (Qᵀ * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = Q⁻¹ := by rw [horth, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv _ hdetQ]
  have hrow_sq : ∀ i : Fin n, ∑ j : Fin n, (Z i j) ^ 2 = 1 := by
    intro i
    have hii := congrFun (congrFun hQQt i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, hQ_eq] at hii
    have hcast : ((∑ j : Fin n, (Z i j) ^ 2 : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      simpa [sq] using hii
    exact_mod_cast hcast
  have hrow_sum : ∀ i : Fin n, ∑ j : Fin n, Z i j = 1 := by
    intro i
    have hi := congrFun hones i
    simp only [Matrix.mulVec, dotProduct, onesVec, mul_one, hQ_eq] at hi
    exact_mod_cast hi
  have hZ01 : ∀ i j : Fin n, Z i j = 0 ∨ Z i j = 1 := by
    intro i j
    have hnonneg : ∀ k : Fin n, 0 ≤ Z i k * (Z i k - 1) := by
      intro k
      by_cases h0 : Z i k ≤ 0
      · nlinarith
      · have h1 : 1 ≤ Z i k := by omega
        nlinarith
    have hsum0 : ∑ k : Fin n, Z i k * (Z i k - 1) = 0 := by
      have hsq := hrow_sq i
      have hsm := hrow_sum i
      have hexp : ∀ k : Fin n, Z i k * (Z i k - 1) = (Z i k) ^ 2 - Z i k := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnonneg k).mp hsum0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hex_row : ∀ i : Fin n, ∃! j : Fin n, Z i j = 1 := by
    intro i
    have hex : ∃ j : Fin n, Z i j = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ j : Fin n, Z i j = 0 := fun j => (hZ01 i j).resolve_right (hnone j)
      have := hrow_sum i
      simp [h0] at this
    rcases hex with ⟨j, hj⟩
    refine ⟨j, hj, fun j' hj' => ?_⟩
    by_contra hne
    have hle : (Z i j) ^ 2 + (Z i j') ^ 2 ≤ ∑ k : Fin n, (Z i k) ^ 2 := by
      have hsub : ({j, j'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (Z i k))
      rw [Finset.sum_pair (Ne.symm hne)] at hsum_le
      exact hsum_le
    rw [hj, hj', hrow_sq i] at hle
    norm_num at hle
  choose σ hσ hσ_uniq using hex_row
  have hZ_eq : ∀ i j : Fin n, Z i j = if j = σ i then 1 else 0 := by
    intro i j
    by_cases h : j = σ i
    · subst h; rw [if_pos rfl, hσ i]
    · rw [if_neg h]
      exact (hZ01 i j).resolve_right fun h1 => h (hσ_uniq i j h1)
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ heq
    by_contra hne
    have hle : (Z i₁ (σ i₁)) ^ 2 + (Z i₂ (σ i₁)) ^ 2 ≤ ∑ k : Fin n, (Z k (σ i₁)) ^ 2 := by
      have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (Z k (σ i₁)))
      rw [Finset.sum_pair hne] at hsum_le
      exact hsum_le
    rw [hσ i₁, heq, hσ i₂, hcol_sq (σ i₂)] at hle
    norm_num at hle
  let e : Fin n ≃ Fin n := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hadj : ∀ u v : Fin n, H.Adj (e u) (e v) ↔ G.Adj u v := by
    intro u v
    have hent := congrFun (congrFun hconj (e u)) (e v)
    have hQσ : ∀ i j : Fin n, Q i j = if j = e i then (1 : ℚ) else 0 := by
      intro i j
      rw [hQ_eq i j, hZ_eq i j]
      by_cases h : j = e i <;> simp [h, e]
    have hleft : (Qᵀ * G.adjMatrix ℚ * Q) (e u) (e v) = G.adjMatrix ℚ u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hQσ]
      have hinner : ∀ k : Fin n,
          (∑ l : Fin n, (if e u = e l then (1 : ℚ) else 0) * G.adjMatrix ℚ l k) =
          G.adjMatrix ℚ u k := by
        intro k
        have hpt : ∀ l : Fin n,
            (if e u = e l then (1 : ℚ) else 0) * G.adjMatrix ℚ l k =
            if l = u then G.adjMatrix ℚ u k else 0 := by
          intro l
          by_cases hlu : l = u
          · subst hlu; simp
          · have hne : e u ≠ e l := fun h => hlu (e.injective h.symm)
            simp [hne, hlu]
        simp_rw [hpt]
        simp
      simp_rw [hinner]
      have houter : ∀ k : Fin n,
          G.adjMatrix ℚ u k * (if e v = e k then (1 : ℚ) else 0) =
          if k = v then G.adjMatrix ℚ u v else 0 := by
        intro k
        by_cases hkv : k = v
        · subst hkv; simp
        · have hne : e v ≠ e k := fun h => hkv (e.injective h.symm)
          simp [hne, hkv]
      simp_rw [houter]
      simp
    rw [hleft] at hent
    by_cases hG : G.Adj u v <;> by_cases hH : H.Adj (e u) (e v) <;>
      simp [SimpleGraph.adjMatrix_apply, hG, hH] at hent ⊢
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro u v; exact hadj u v }⟩

/-- Number of labelled simple graphs on `Fin n` equals `2 ^ (n.choose 2)`. -/
private theorem card_simpleGraph_fin (n : ℕ) :
    open Classical in
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (Nat.choose n 2) := by
  classical
  let Pairs := {p : Fin n × Fin n // p.1 < p.2}
  let toFun : SimpleGraph (Fin n) → (Pairs → Bool) := fun G p => decide (G.Adj p.1.1 p.1.2)
  let invFun : (Pairs → Bool) → SimpleGraph (Fin n) := fun f =>
    { Adj := fun u v =>
        if h : u < v then f ⟨(u, v), h⟩ = true
        else if h' : v < u then f ⟨(v, u), h'⟩ = true
        else false
      symm := ⟨fun u v => by
        by_cases h1 : u < v
        · have h2 : ¬ v < u := not_lt_of_gt h1
          simp [h1, h2]
        · by_cases h2 : v < u
          · simp [h1, h2]
          · simp [h1, h2]⟩
      loopless := ⟨fun u => by simp⟩ }
  have e : SimpleGraph (Fin n) ≃ (Pairs → Bool) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro G; ext u v
        by_cases h1 : u < v
        · simp [toFun, invFun, h1]
        · by_cases h2 : v < u
          · simp [toFun, invFun, h1, h2, G.adj_comm]
          · have heq : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst heq; simp [invFun]
      right_inv := by
        intro f; funext ⟨⟨u, v⟩, huv⟩
        simp [toFun, invFun, huv] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcard : Fintype.card Pairs = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
    let g : Pairs → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2} :=
      fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩
    have hbij : Function.Bijective g := by
      constructor
      · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
        have hset : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val heq
        have ha : a ∈ ({c, d} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({c, d} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hab (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hab hcd) (lt_irrefl _)
        · exact absurd hab (lt_irrefl _)
      · rintro ⟨s, hs⟩
        have hcard2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, Subtype.ext rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩
    rw [Fintype.card_of_bijective hbij, Fintype.card_coe]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A controllable graph with no non-integral rational orthogonal intertwiners and only
generalized cospectral mates is determined by its spectrum. -/
private theorem isDS_of_rigidity {n : ℕ} (G : SimpleGraph (Fin n))
    (hctrl : (walkMat G).det ≠ 0)
    (hrigid : IsRatOrthRigid G)
    (hgen : ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G → specPoly Hᶜ = specPoly Gᶜ) :
    IsDS G := by
  classical
  intro H hspec
  have hcompl := hgen H hspec
  obtain ⟨Q, hQorth, hQones, hQconj⟩ := wang_xu_intertwiner hctrl hspec hcompl
  have hint := hrigid Q hQorth hQones ⟨H, hQconj⟩
  exact iso_of_int_orth_intertwiner Q hQorth hQones hQconj hint

/-- Density union bound for three asymptotically full subsets of a finite type. -/
private theorem tendsto_inter_three {α : ℕ → Type} [∀ n, Fintype (α n)]
    {S₁ S₂ S₃ T : ∀ n, Set (α n)}
    (hsub : ∀ n, S₁ n ∩ S₂ n ∩ S₃ n ⊆ T n)
    (hcard : ∀ n, (Fintype.card (α n) : ℝ) = (2 : ℝ) ^ (Nat.choose n 2))
    (h1 : Filter.Tendsto (fun n => (Set.ncard (S₁ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2)) Filter.atTop (nhds 1))
    (h2 : Filter.Tendsto (fun n => (Set.ncard (S₂ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2)) Filter.atTop (nhds 1))
    (h3 : Filter.Tendsto (fun n => (Set.ncard (S₃ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (Set.ncard (T n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2)) Filter.atTop (nhds 1) := by
  have hlower : ∀ n,
      (Set.ncard (S₁ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) +
      (Set.ncard (S₂ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) +
      (Set.ncard (S₃ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) - 2 ≤
      (Set.ncard (T n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.choose n 2) := by positivity
    have hN : (Fintype.card (α n) : ℝ) = (2 : ℝ) ^ (Nat.choose n 2) := hcard n
    have hcompl_union : (T n)ᶜ ⊆ (S₁ n)ᶜ ∪ (S₂ n)ᶜ ∪ (S₃ n)ᶜ := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hx (hsub n ⟨⟨hnot.1.1, hnot.1.2⟩, hnot.2⟩)
    have hnc_compl : ∀ S : Set (α n), Set.ncard S + Set.ncard Sᶜ = Fintype.card (α n) := by
      intro S
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
    have h123 : Set.ncard (T n)ᶜ ≤ Set.ncard (S₁ n)ᶜ + Set.ncard (S₂ n)ᶜ + Set.ncard (S₃ n)ᶜ := by
      calc Set.ncard (T n)ᶜ
          ≤ Set.ncard ((S₁ n)ᶜ ∪ (S₂ n)ᶜ ∪ (S₃ n)ᶜ) :=
            Set.ncard_le_ncard hcompl_union (Set.toFinite _)
        _ ≤ Set.ncard ((S₁ n)ᶜ ∪ (S₂ n)ᶜ) + Set.ncard (S₃ n)ᶜ := Set.ncard_union_le _ _
        _ ≤ Set.ncard (S₁ n)ᶜ + Set.ncard (S₂ n)ᶜ + Set.ncard (S₃ n)ᶜ :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
    have hnat : Set.ncard (S₁ n) + Set.ncard (S₂ n) + Set.ncard (S₃ n) ≤
        2 * Fintype.card (α n) + Set.ncard (T n) := by
      have c1 := hnc_compl (S₁ n)
      have c2 := hnc_compl (S₂ n)
      have c3 := hnc_compl (S₃ n)
      have cT := hnc_compl (T n)
      omega
    have hreal : (Set.ncard (S₁ n) : ℝ) + (Set.ncard (S₂ n) : ℝ) + (Set.ncard (S₃ n) : ℝ) ≤
        2 * (2 : ℝ) ^ (Nat.choose n 2) + (Set.ncard (T n) : ℝ) := by
      rw [← hN]
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hpos)
    rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hdiv
    linarith
  have hupper : ∀ n, (Set.ncard (T n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) ≤ 1 := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.choose n 2) := by positivity
    rw [div_le_one hpos, ← hcard n]
    have hle : Set.ncard (T n) ≤ Fintype.card (α n) := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact_mod_cast hle
  have hlim_low : Filter.Tendsto
      (fun n => (Set.ncard (S₁ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) +
        (Set.ncard (S₂ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) +
        (Set.ncard (S₃ n) : ℝ) / (2 : ℝ) ^ (Nat.choose n 2) - 2)
      Filter.atTop (nhds 1) := by
    have h := ((h1.add h2).add h3).sub (tendsto_const_nhds (x := (2 : ℝ)))
    have h1eq : (1 : ℝ) + 1 + 1 - 2 = 1 := by norm_num
    rwa [h1eq] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlower hupper

/-- Controllability density (O'Rourke–Touri 2016): almost all labelled graphs have
nonsingular walk matrix `W(G)`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (Set.ncard {G : SimpleGraph (Fin n) | (walkMat G).det ≠ 0} : ℝ) /
        (2 : ℝ) ^ (Nat.choose n 2))
    Filter.atTop (nhds 1)

/-- Rational-orthogonal rigidity density (Wang–Xu program): almost all labelled graphs admit
no non-integral rational orthogonal matrix `Q` fixing `1` that conjugates `A_G` to the
adjacency matrix of another graph. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (Set.ncard {G : SimpleGraph (Fin n) | IsRatOrthRigid G} : ℝ) /
        (2 : ℝ) ^ (Nat.choose n 2))
    Filter.atTop (nhds 1)

/-- Generalized-cospectrality density: almost all labelled graphs have every cospectral
mate generalized-cospectral. -/
def H3 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (Set.ncard {G : SimpleGraph (Fin n) |
        ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G → specPoly Hᶜ = specPoly Gᶜ} : ℝ) /
        (2 : ℝ) ^ (Nat.choose n 2))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2108_01888.main := by
  classical
  intro h1 h2 h3
  have hcard : ∀ n : ℕ, (Fintype.card (SimpleGraph (Fin n)) : ℝ) = (2 : ℝ) ^ (Nat.choose n 2) := by
    intro n
    rw [card_simpleGraph_fin n]
    norm_cast
  exact tendsto_inter_three
    (α := fun n => SimpleGraph (Fin n))
    (S₁ := fun n => {G : SimpleGraph (Fin n) | (walkMat G).det ≠ 0})
    (S₂ := fun n => {G : SimpleGraph (Fin n) | IsRatOrthRigid G})
    (S₃ := fun n => {G : SimpleGraph (Fin n) |
      ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G → specPoly Hᶜ = specPoly Gᶜ})
    (T := fun n => {G : SimpleGraph (Fin n) | IsDS G})
    (fun n G ⟨⟨hctrl, hrig⟩, hgen⟩ => isDS_of_rigidity G hctrl hrig hgen)
    hcard h1 h2 h3

end OMA.R_arxiv_2108_01888_R2
