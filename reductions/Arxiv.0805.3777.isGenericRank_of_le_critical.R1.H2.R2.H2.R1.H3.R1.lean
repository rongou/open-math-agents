import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1
import Mathlib

/-!
A higher-slice pencil specialization reduction for Friedland's critical-format
conjecture on strict-interior rectangular formats with first dimension at least
four.

We formalize multi-block Zariski specialization, cyclic axis permutation, and a
zero-Vandermonde full-row two-slice pencil theorem using paired exterior
projections. This resolves three infinite higher-slice rectangular families
outright: four-slice super-diagonals (4, b, b + 1) for 4 ≤ b, four-slice even
step-two formats (4, 2k, 2k + 2) for 2 ≤ k, and six-slice even step-four
formats (6, 2k, 2k + 4) for 3 ≤ k. The five-slice super-diagonal formats
(5, m, m + 1) are isolated in H1, and the remaining strict-interior formats in
H2.
-/

namespace HigherSlicePencilEngine

open MvPolynomial

/-- A full-row-rank specialization gives a nonzero determinant polynomial.
Taking the product gives one specialization for a finite family of matrices. -/
theorem common_surjective {G V : Type*} [Fintype G] {I J : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (M : ∀ g, Matrix (I g) (J g) (MvPolynomial V ℂ))
    (each : ∀ g, ∃ v : V → ℂ, Function.Surjective ((M g).map (eval v)).mulVec) :
    ∃ p : V → ℂ, ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose v good using each
  choose B inverse using fun g => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (good g)
  let P (g : G) := (B g).map (C : ℂ →+* MvPolynomial V ℂ)
  let Q (g : G) := (M g * P g).det
  have spec (g : G) (u : V → ℂ) :
      eval u (Q g) = ((M g).map (eval u) * B g).det := by
    have constant : (P g).map (eval u) = B g := by ext; simp [P, Matrix.map_apply]
    change eval u (M g * P g).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, constant]
  have nz (g : G) : Q g ≠ 0 := by
    intro zero
    have atPoint := spec g (v g)
    rw [zero, map_zero, inverse g, Matrix.det_one] at atPoint
    exact zero_ne_one atPoint
  have allnz : (∏ g, Q g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => nz g
  obtain ⟨p, hp⟩ : ∃ p : V → ℂ, eval p (∏ g, Q g) ≠ 0 := by
    by_contra! vanish
    exact allnz (MvPolynomial.funext fun q => by rw [vanish q, map_zero])
  have eachnz : (∏ g, eval p (Q g)) ≠ 0 := by simpa only [map_prod] using hp
  refine ⟨p, fun g => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp eachnz g (Finset.mem_univ g)
  rw [spec] at hdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro t
  obtain ⟨s, hs⟩ := onto t
  exact ⟨(B g).mulVec s, (Matrix.mulVec_mulVec _ _ _).trans hs⟩

/-- In one block all sampled products have free variations in the last
factor, while only points assigned to the block have first two variations. -/
theorem common_tangents {A B C P G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [Fintype G] [DecidableEq G] (label : P → G) :
    let D (g : G) (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ) :=
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))
    (∀ g, ∃ x y z, D g x y z) → ∃ x y z, ∀ g, D g x y z := by
  classical
  intro D each
  let V := P × (A ⊕ (B ⊕ C))
  let M (g : G) : Matrix ((A × B) × C) V (MvPolynomial V ℂ) := fun row col => col.2.elim
    (fun i => if label col.1 = g ∧ i = row.1.1 then X (col.1, .inr (.inl row.1.2)) * X (col.1, .inr (.inr row.2)) else 0)
    (Sum.elim
      (fun j => if label col.1 = g ∧ j = row.1.2 then X (col.1, .inl row.1.1) * X (col.1, .inr (.inr row.2)) else 0)
      (fun k => if k = row.2 then X (col.1, .inl row.1.1) * X (col.1, .inr (.inl row.1.2)) else 0))
  let pack (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ) : V → ℂ :=
    fun (t, q) => q.elim (x t) (Sum.elim (y t) (z t))
  have action (g : G) (p q : V → ℂ) (i : A) (j : B) (k : C) :
      ((M g).map (eval p)).mulVec q ((i, j), k) = ∑ t,
        ((if label t = g then q (t, .inl i) * (p (t, .inr (.inl j)) * p (t, .inr (.inr k))) +
           p (t, .inl i) * (q (t, .inr (.inl j)) * p (t, .inr (.inr k))) else 0) +
           p (t, .inl i) * (p (t, .inr (.inl j)) * q (t, .inr (.inr k)))) := by
    change (∑ s : V, eval p (M g ((i, j), k) s) * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hit : label t = g <;> simp [M, hit, apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring
  have localFull (g : G) : ∃ p : V → ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x, y, z, h⟩ := each g
    refine ⟨pack x y z, ?_⟩
    intro T
    obtain ⟨u, v, w, cover⟩ := h fun i j k => T ((i, j), k)
    refine ⟨pack u v w, ?_⟩
    funext ⟨⟨i, j⟩, k⟩
    exact (action g (pack x y z) (pack u v w) i j k).trans (cover i j k).symm
  obtain ⟨p, good⟩ := common_surjective M localFull
  refine ⟨fun t i => p (t, .inl i), fun t j => p (t, .inr (.inl j)), fun t k => p (t, .inr (.inr k)), ?_⟩
  intro g T
  obtain ⟨q, hq⟩ := good g fun s => T s.1.1 s.1.2 s.2
  exact ⟨fun t i => q (t, .inl i), fun t j => q (t, .inr (.inl j)), fun t k => q (t, .inr (.inr k)),
    fun i j k => (congrFun hq ((i, j), k)).symm.trans (action g p q i j k)⟩

/-- Put each point's third vector in its assigned coordinate block to assemble
a global spanning tangent from blockwise witnesses. -/
theorem spans_of_blocks {A B C P G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [Fintype G] [DecidableEq G] (label : P → G)
    (one : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ Z : P → G × C → ℂ,
      ∀ T : A → B → G × C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → G × C → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * Z t k) + x t i * (v t j * Z t k) + x t i * (y t j * w t k)) := by
  classical
  obtain ⟨x, y, z, good⟩ := common_tangents label one
  let Z (t : P) (p : G × C) := if label t = p.1 then z t p.2 else 0
  refine ⟨x, y, Z, ?_⟩
  intro T
  choose U V W repr using fun g => good g (fun i j k => T i j (g, k))
  refine ⟨fun t => U (label t) t, fun t => V (label t) t, fun t k => W k.1 t k.2, ?_⟩
  rintro i j ⟨g, k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t = g <;> simp [Z, hit]

/-- Reindex a full tangent plus an external-product supplement onto any
finite point set, allowing the first two variations only on its marked set. -/
theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
      T i j k = ∑ t, ((if active t then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
        X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, x', y', hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X, Y, Z, ?_⟩
  intro T
  obtain ⟨u, v, w, w', cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0, fun p => (e.symm p).elim v 0, fun p => (e.symm p).elim w w', ?_⟩
  intro i j k
  rw [cover i j k, ← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X, Y, Z, Equiv.symm_apply_apply, Sum.elim_inl, if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X, Y, Z]

/-- Choose a complementary enumeration for one group among the r points. -/
theorem pencil_group_complement {h m r : ℕ} (slots : h * m ≤ r) (g : Fin h) :
    ∃ e : (Fin m ⊕ Fin (r - m)) ≃ ((Fin h × Fin m) ⊕ Fin (r - h * m)),
      ∀ j : Fin m, e (.inl j) = .inl (g, j) := by
  classical
  let P := (Fin h × Fin m) ⊕ Fin (r - h * m)
  let f : Fin m → P := fun j => .inl (g, j)
  have finj : Function.Injective f := fun u v ev => congrArg Prod.snd (Sum.inl.inj ev)
  let front := Equiv.ofInjective f finj
  have size : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front, Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r - m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, frontSize, size])
  let e := (Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f))
  exact ⟨e, fun _ => rfl⟩

/-- Cyclic permutation of tensor axes preserving tangent spanning. -/
theorem tangent_cycle {A B C P : Type*} [Fintype P]
    (one : ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ,
      ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k))) :
    ∃ X : P → C → ℂ, ∃ Y : P → A → ℂ, ∃ Z : P → B → ℂ,
    ∀ T : C → A → B → ℂ, ∃ u : P → C → ℂ, ∃ v : P → A → ℂ,
    ∃ w : P → B → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, cover⟩ := one
  refine ⟨z, x, y, ?_⟩
  intro T
  obtain ⟨u, v, w, rep⟩ := cover (fun i j k => T k i j)
  refine ⟨w, u, v, ?_⟩
  intro k i j
  rw [rep i j k]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Multi-pencil gluing along the third axis of length 2h. -/
theorem many_pencil_third (a b h m r : ℕ) (slots : h * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (2 * h) → ℂ,
    ∀ T : Fin a → Fin b → Fin (2 * h) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
    ∃ w : Fin r → Fin (2 * h) → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  classical
  by_cases empty : h = 0
  · subst h
    exact ⟨0, 0, 0, fun _ => ⟨0, 0, 0, fun _ _ k => Fin.elim0 k⟩⟩
  let P := (Fin h × Fin m) ⊕ Fin (r - h * m)
  let label : P → Fin h := Sum.elim Prod.fst (fun _ => ⟨0, Nat.pos_of_ne_zero empty⟩)
  have each (g : Fin h) : ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin 2 → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ, ∃ w : P → Fin 2 → ℂ,
      ∀ i j k, T i j k = ∑ t, ((if label t = g then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
        X t i * (Y t j * w t k)) := by
    obtain ⟨e, he⟩ := pencil_group_complement slots g
    apply restricted_tangent_of_split (fun t => label t = g) e _ one
    intro s
    rw [he s]
    rfl
  obtain ⟨x, y, z, span⟩ := spans_of_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq (by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let coords : (Fin h × Fin 2) ≃ Fin (2 * h) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t), fun t k => z (points.symm t) (coords.symm k), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t), fun t k => w (points.symm t) (coords.symm k), ?_⟩
  intro i j k
  have atRow := hcover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Multi-pencil gluing along the first axis of length 2h. -/
theorem many_pencil_first (a b h m r : ℕ) (slots : h * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : Fin r → Fin (2 * h) → ℂ, ∃ Y : Fin r → Fin a → ℂ, ∃ Z : Fin r → Fin b → ℂ,
    ∀ T : Fin (2 * h) → Fin a → Fin b → ℂ, ∃ u : Fin r → Fin (2 * h) → ℂ, ∃ v : Fin r → Fin a → ℂ,
    ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  exact tangent_cycle (many_pencil_third a b h m r slots one)

/-- A tensor annihilating the three tangent variations at each marked point
and the third variation at each exterior point detects surjectivity of their sum. -/
theorem augmented_span_of_annihilator {𝕜 I J K P Q : Type*} [Field 𝕜]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype Q]
    (x : P → I → 𝕜) (y : P → J → 𝕜) (z : P → K → 𝕜) (x' : Q → I → 𝕜) (y' : Q → J → 𝕜)
    (detect : ∀ H : I → J → K → 𝕜,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x' t i * y' t j) * H i j k = 0) → H = 0) :
    ∀ T : I → J → K → 𝕜,
      ∃ u : P → I → 𝕜, ∃ v : P → J → 𝕜, ∃ w : P → K → 𝕜, ∃ w' : Q → K → 𝕜, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let C := (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K)))
  let M : Matrix (I × J × K) C 𝕜
    | (i, j, k), .inl (t, h) => if h = i then y t j * z t k else 0
    | (i, j, k), .inr (.inl (t, h)) => if h = j then x t i * z t k else 0
    | (i, j, k), .inr (.inr (.inl (t, h))) => if h = k then x t i * y t j else 0
    | (i, j, k), .inr (.inr (.inr (t, h))) => if h = k then x' t i * y' t j else 0
  have no_rel (v : I × J × K → 𝕜) (hv : M.transpose.mulVec v = 0) : v = 0 := by
    let H (i : I) (j : J) (k : K) := v (i, j, k)
    have read (c : C) : (∑ q : I × J × K, M q c * v q) = 0 := congrFun hv c
    have zero := detect H
      (fun t i => by simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using read (.inl (t, i)))
      (fun t j => by simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using read (.inr (.inl (t, j))))
      (fun t k => by simpa [H, M, Fintype.sum_prod_type, ite_mul] using read (.inr (.inr (.inl (t, k)))))
      (fun t k => by simpa [H, M, Fintype.sum_prod_type, ite_mul] using read (.inr (.inr (.inr (t, k)))))
    funext ⟨i, j, k⟩
    exact congrFun (congrFun (congrFun zero i) j) k
  have ker : LinearMap.ker M.transpose.mulVecLin = ⊥ := by
    apply bot_unique
    intro u hu
    exact (Submodule.mem_bot 𝕜).mpr (no_rel u hu)
  have size := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker)
  change M.transpose.rank = Module.finrank 𝕜 (I × J × K → 𝕜) at size
  rw [Matrix.rank_transpose] at size
  have onto : Function.Surjective M.mulVec := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq size)
  intro T
  obtain ⟨p, hp⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => p (.inl (t, i)), fun t j => p (.inr (.inl (t, j))),
    fun t k => p (.inr (.inr (.inl (t, k)))), fun t k => p (.inr (.inr (.inr (t, k)))), ?_⟩
  intro i j k
  refine (congrFun hp (i, j, k)).symm.trans ?_
  change (∑ q : (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K))), M (i, j, k) q * p q) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, M, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_add_distrib]
  simp only [mul_assoc, mul_comm, add_assoc]

/-- Zero-Vandermonde full-row two-slice pencil theorem using paired exterior projections. -/
theorem local_full_row_pencil {m b q : ℕ} (hm : 2 ≤ m) (hb : m ≤ b)
    (room : (b - m) * ((m + 1) / 2) ≤ q) :
    ∃ x : Fin m → Fin m → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
    ∃ x' : Fin q → Fin m → ℂ, ∃ y' : Fin q → Fin b → ℂ,
    ∀ T : Fin m → Fin b → Fin 2 → ℂ,
      ∃ u : Fin m → Fin m → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let e := b - m
  let B := Fin m ⊕ Fin e
  let eb : B ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  let P := Fin e × Fin ((m + 1) / 2)
  have enough : Fintype.card P ≤ q := by simpa [P] using room
  let put : P ⊕ Fin (q - Fintype.card P) ≃ Fin q := Fintype.equivOfCardEq (by simp; omega)
  let t1 (s : Fin ((m + 1) / 2)) : Fin m :=
    if h : 2 * s.val + 1 < m then ⟨2 * s.val, by omega⟩ else ⟨0, by omega⟩
  let t2 (s : Fin ((m + 1) / 2)) : Fin m :=
    if h : 2 * s.val + 1 < m then ⟨2 * s.val + 1, h⟩ else ⟨m - 1, by omega⟩
  have t12_ne (s : Fin ((m + 1) / 2)) : t1 s ≠ t2 s := by
    intro he
    have hv : (t1 s).val = (t2 s).val := congrArg Fin.val he
    by_cases h : 2 * s.val + 1 < m
    · simp only [t1, t2, dif_pos h] at hv; omega
    · simp only [t1, t2, dif_neg h] at hv; omega
  let x (t : Fin m) (i : Fin m) : ℂ := if i = t then 1 else 0
  let y (t : Fin m) (j : B) : ℂ := if j = Sum.inl t then 1 else 0
  let z (t : Fin m) : Fin 2 → ℂ := ![1, (t.val : ℂ)]
  let X (p : P) (i : Fin m) : ℂ :=
    (if i = t1 p.2 then 1 else 0) + (if i = t2 p.2 then 1 else 0)
  let Y (p : P) (j : B) : ℂ := if j = Sum.inr p.1 then 1 else 0
  let xp (t : Fin q) : Fin m → ℂ := (put.symm t).elim X 0
  let yp (t : Fin q) : B → ℂ := (put.symm t).elim Y 0
  have blockSpan :
      ∀ T : Fin m → B → Fin 2 → ℂ,
        ∃ u : Fin m → Fin m → ℂ, ∃ v : Fin m → B → ℂ,
        ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
            ∑ t, xp t i * (yp t j * w' t k) := by
    refine augmented_span_of_annihilator x y z xp yp ?_
    intro H yvar xvar zvar exterior
    have eq_yvar (s i : Fin m) : H i (.inl s) 0 + (s.val : ℂ) * H i (.inl s) 1 = 0 := by
      have hraw := yvar s i
      rw [Finset.sum_eq_single (.inl s)] at hraw
      · simpa [y, z, Fin.sum_univ_two] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_xvar (t : Fin m) (j : B) : H t j 0 + (t.val : ℂ) * H t j 1 = 0 := by
      have hraw := xvar t j
      rw [Finset.sum_eq_single t] at hraw
      · simpa [x, z, Fin.sum_univ_two] using hraw
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_zvar (t : Fin m) (k : Fin 2) : H t (.inl t) k = 0 := by
      have hraw := zvar t k
      rw [Finset.sum_eq_single t, Finset.sum_eq_single (.inl t)] at hraw
      · simpa [x, y] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have kill_inl (i s : Fin m) (k : Fin 2) : H i (.inl s) k = 0 := by
      by_cases his : i = s
      · subst his; exact eq_zvar i k
      · have hne : (s.val : ℂ) - (i.val : ℂ) ≠ 0 := by
          intro hzero
          apply his
          exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero).symm)
        have h1 : H i (.inl s) 1 = 0 := by
          have hlin : ((s.val : ℂ) - (i.val : ℂ)) * H i (.inl s) 1 = 0 := by
            linear_combination eq_yvar s i - eq_xvar i (.inl s)
          exact (mul_eq_zero.mp hlin).resolve_left hne
        have h0 : H i (.inl s) 0 = 0 := by
          linear_combination eq_yvar s i - (s.val : ℂ) * h1
        fin_cases k <;> assumption
    have eq_ext (l : Fin e) (s : Fin ((m + 1) / 2)) (k : Fin 2) :
        H (t1 s) (.inr l) k + H (t2 s) (.inr l) k = 0 := by
      have hraw := exterior (put (.inl (l, s))) k
      simp only [xp, yp, Equiv.symm_apply_apply, Sum.elim_inl] at hraw
      have hsum : (∑ i : Fin m, ∑ j : B, X (l, s) i * Y (l, s) j * H i j k) =
          H (t1 s) (.inr l) k + H (t2 s) (.inr l) k := by
        calc (∑ i : Fin m, ∑ j : B, X (l, s) i * Y (l, s) j * H i j k)
            = ∑ i : Fin m, X (l, s) i * H i (.inr l) k := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single (.inr l)]
                · simp [Y]
                · intro j _ hj; simp [Y, hj]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = (∑ i : Fin m, if i = t1 s then H i (.inr l) k else 0) +
                ∑ i : Fin m, if i = t2 s then H i (.inr l) k else 0 := by
                simp only [X, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
          _ = H (t1 s) (.inr l) k + H (t2 s) (.inr l) k := by
                congr 1 <;> rw [Finset.sum_eq_single _ (fun i _ hi => if_neg hi) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      exact hsum.symm.trans hraw
    have kill_pair (l : Fin e) (s : Fin ((m + 1) / 2)) (k : Fin 2) :
        H (t1 s) (.inr l) k = 0 ∧ H (t2 s) (.inr l) k = 0 := by
      have hne : ((t1 s).val : ℂ) - ((t2 s).val : ℂ) ≠ 0 := by
        intro hzero
        apply t12_ne s
        exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero))
      have ht1_1 : H (t1 s) (.inr l) 1 = 0 := by
        have hlin : (((t1 s).val : ℂ) - ((t2 s).val : ℂ)) * H (t1 s) (.inr l) 1 = 0 := by
          linear_combination eq_xvar (t1 s) (.inr l) + eq_xvar (t2 s) (.inr l) -
            eq_ext l s 0 - ((t2 s).val : ℂ) * eq_ext l s 1
        exact (mul_eq_zero.mp hlin).resolve_left hne
      have ht2_1 : H (t2 s) (.inr l) 1 = 0 := by
        linear_combination eq_ext l s 1 - ht1_1
      have ht1_0 : H (t1 s) (.inr l) 0 = 0 := by
        linear_combination eq_xvar (t1 s) (.inr l) - ((t1 s).val : ℂ) * ht1_1
      have ht2_0 : H (t2 s) (.inr l) 0 = 0 := by
        linear_combination eq_xvar (t2 s) (.inr l) - ((t2 s).val : ℂ) * ht2_1
      fin_cases k
      · exact ⟨ht1_0, ht2_0⟩
      · exact ⟨ht1_1, ht2_1⟩
    have kill_inr (i : Fin m) (l : Fin e) (k : Fin 2) : H i (.inr l) k = 0 := by
      by_cases h : 2 * (i.val / 2) + 1 < m
      · let s : Fin ((m + 1) / 2) := ⟨i.val / 2, by omega⟩
        have hs : 2 * s.val + 1 < m := h
        by_cases heven : i.val % 2 = 0
        · have hi : i = t1 s := Fin.ext (by simp only [t1, dif_pos hs, s]; omega)
          rw [hi]
          exact (kill_pair l s k).1
        · have hi : i = t2 s := Fin.ext (by simp only [t2, dif_pos hs, s]; omega)
          rw [hi]
          exact (kill_pair l s k).2
      · let s : Fin ((m + 1) / 2) := ⟨(m - 1) / 2, by omega⟩
        have hns : ¬ (2 * s.val + 1 < m) := by simp only [s]; omega
        have hi : i = t2 s := Fin.ext (by simp only [t2, dif_neg hns]; omega)
        rw [hi]
        exact (kill_pair l s k).2
    funext i j k
    cases j with
    | inl s => exact kill_inl i s k
    | inr l => exact kill_inr i l k
  refine ⟨x, fun t j => y t (eb.symm j), z, xp, fun t j => yp t (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := blockSpan (fun i j k => T i (eb j) k)
  refine ⟨u, fun t j => v t (eb.symm j), w, w', ?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using hit i (eb.symm j) k

/-- Exact ceiling division characterization between consecutive multiples. -/
theorem ceiling_between {n d q : ℕ} (hd : 0 < d) (hlo : d * q < n) (hhi : n ≤ d * (q + 1)) :
    n ⌈/⌉ d = q + 1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

/-- Family A: four-slice super-diagonal formats (4, b, b + 1) for 4 ≤ b. -/
theorem four_superdiagonal {b : ℕ} (hb : 4 ≤ b) :
    let r := 4 * b * (b + 1) ⌈/⌉ (4 + b + (b + 1) - 2)
    let D := 2 * (4 * b * (b + 1)) + 1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin (b + 1) → Fin D,
      ∀ T : Fin 4 → Fin b → Fin (b + 1) → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin (b + 1) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  have hr : 4 * b * (b + 1) ⌈/⌉ (4 + b + (b + 1) - 2) = 2 * b := by
    have hden : 4 + b + (b + 1) - 2 = 2 * b + 3 := by omega
    rw [hden]
    let q := 2 * b - 1
    have hq : q + 1 = 2 * b := by omega
    have hlo : (2 * b + 3) * q < 4 * b * (b + 1) := by nlinarith
    have hhi : 4 * b * (b + 1) ≤ (2 * b + 3) * (q + 1) := by nlinarith
    exact (ceiling_between (n := 4 * b * (b + 1)) (d := 2 * b + 3) (q := q) (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  have hroom : ((b + 1) - b) * ((b + 1) / 2) ≤ 2 * b - b := by
    simp only [show (b + 1) - b = 1 by omega, one_mul]
    omega
  exact many_pencil_first b (b + 1) 2 b (2 * b) (by omega)
    (local_full_row_pencil (by omega) (by omega) hroom)

/-- Family B: four-slice even step-two formats (4, 2k, 2k + 2) for 2 ≤ k. -/
theorem four_even_step_two {k : ℕ} (hk : 2 ≤ k) :
    let r := 4 * (2 * k) * (2 * k + 2) ⌈/⌉ (4 + 2 * k + (2 * k + 2) - 2)
    let D := 2 * (4 * (2 * k) * (2 * k + 2)) + 1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin (2 * k) → Fin D, ∃ z : Fin r → Fin (2 * k + 2) → Fin D,
      ∀ T : Fin 4 → Fin (2 * k) → Fin (2 * k + 2) → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin (2 * k) → ℂ,
        ∃ w : Fin r → Fin (2 * k + 2) → ℂ, ∀ i j m,
          T i j m = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t m)) := by
  have hr : 4 * (2 * k) * (2 * k + 2) ⌈/⌉ (4 + 2 * k + (2 * k + 2) - 2) = 4 * k := by
    have hden : 4 + 2 * k + (2 * k + 2) - 2 = 4 * k + 4 := by omega
    rw [hden]
    let q := 4 * k - 1
    have hq : q + 1 = 4 * k := by omega
    have hlo : (4 * k + 4) * q < 4 * (2 * k) * (2 * k + 2) := by nlinarith
    have hhi : 4 * (2 * k) * (2 * k + 2) ≤ (4 * k + 4) * (q + 1) := by nlinarith
    exact (ceiling_between (n := 4 * (2 * k) * (2 * k + 2)) (d := 4 * k + 4) (q := q) (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  have hroom : ((2 * k + 2) - 2 * k) * ((2 * k + 1) / 2) ≤ 4 * k - 2 * k := by
    simp only [show (2 * k + 2) - 2 * k = 2 by omega]
    omega
  exact many_pencil_first (2 * k) (2 * k + 2) 2 (2 * k) (4 * k) (by omega)
    (local_full_row_pencil (by omega) (by omega) hroom)

/-- Family C: six-slice even step-four formats (6, 2k, 2k + 4) for 3 ≤ k. -/
theorem six_even_step_four {k : ℕ} (hk : 3 ≤ k) :
    let r := 6 * (2 * k) * (2 * k + 4) ⌈/⌉ (6 + 2 * k + (2 * k + 4) - 2)
    let D := 2 * (6 * (2 * k) * (2 * k + 4)) + 1
    ∃ x : Fin r → Fin 6 → Fin D, ∃ y : Fin r → Fin (2 * k) → Fin D, ∃ z : Fin r → Fin (2 * k + 4) → Fin D,
      ∀ T : Fin 6 → Fin (2 * k) → Fin (2 * k + 4) → ℂ, ∃ u : Fin r → Fin 6 → ℂ, ∃ v : Fin r → Fin (2 * k) → ℂ,
        ∃ w : Fin r → Fin (2 * k + 4) → ℂ, ∀ i j m,
          T i j m = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t m)) := by
  have hr : 6 * (2 * k) * (2 * k + 4) ⌈/⌉ (6 + 2 * k + (2 * k + 4) - 2) = 6 * k := by
    have hden : 6 + 2 * k + (2 * k + 4) - 2 = 4 * k + 8 := by omega
    rw [hden]
    let q := 6 * k - 1
    have hq : q + 1 = 6 * k := by omega
    have hlo : (4 * k + 8) * q < 6 * (2 * k) * (2 * k + 4) := by nlinarith
    have hhi : 6 * (2 * k) * (2 * k + 4) ≤ (4 * k + 8) * (q + 1) := by nlinarith
    exact (ceiling_between (n := 6 * (2 * k) * (2 * k + 4)) (d := 4 * k + 8) (q := q) (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  have hroom : ((2 * k + 4) - 2 * k) * ((2 * k + 1) / 2) ≤ 6 * k - 2 * k := by
    simp only [show (2 * k + 4) - 2 * k = 4 by omega]
    omega
  exact many_pencil_first (2 * k) (2 * k + 4) 3 (2 * k) (6 * k) (by omega)
    (local_full_row_pencil (by omega) (by omega) hroom)

end HigherSlicePencilEngine

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1

/-- The five-slice super-diagonal rectangular formats. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let b := m
    let c := m + 1
    let r := 5 * b * c ⌈/⌉ (5 + b + c - 2)
    let D := 2 * (5 * b * c) + 1
    ∃ x : Fin r → Fin 5 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 5 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 5 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The remaining strict-interior higher-slice rectangular formats outside the resolved pencil and five-slice families. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (a, c) ≠ (5, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 a b c ha hab hbc hc
  by_cases hA : a = 4 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := hA
    exact HigherSlicePencilEngine.four_superdiagonal hab
  have hneA : (a, c) ≠ (4, b + 1) := fun h => hA ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases h5 : a = 5 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := h5
    exact h1 b hab
  have hne5 : (a, c) ≠ (5, b + 1) := fun h => h5 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases hB : ∃ k : ℕ, (a, b, c) = (4, 2 * k, 2 * k + 2)
  · obtain ⟨k, hk⟩ := hB
    have ha4 : a = 4 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 2 := congrArg (fun t => t.2.2) hk
    subst ha4; subst hb2; subst hc2
    exact HigherSlicePencilEngine.four_even_step_two (by omega)
  have hneB : ∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2) := fun k hk => hB ⟨k, hk⟩
  by_cases hC : ∃ k : ℕ, (a, b, c) = (6, 2 * k, 2 * k + 4)
  · obtain ⟨k, hk⟩ := hC
    have ha6 : a = 6 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 4 := congrArg (fun t => t.2.2) hk
    subst ha6; subst hb2; subst hc2
    exact HigherSlicePencilEngine.six_even_step_four (by omega)
  have hneC : ∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4) := fun k hk => hC ⟨k, hk⟩
  exact h2 a b c ha hab hbc hc hneA hne5 hneB hneC

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1
