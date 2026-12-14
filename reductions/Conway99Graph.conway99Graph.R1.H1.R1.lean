import OMAReductions.R_Conway99Graph_conway99Graph_R1
import Mathlib

/-!
# Conway 99: an unlabelled quartic on 84 vertices and an independent Gram problem

Reduction Conway99Graph.conway99Graph.R1.H1.R1
Credit: @DonnieFi

The 84-vertex exterior and its spectral converse are prior work. See
https://requirebuzz.github.io/results/conway-99-graph/ and Harrison Pedrero,
https://github.com/harrisonpedrero/conway-99-graph/blob/HEAD/proofs/01_equivalences_84_83_82.md .
The packing target and its extension to the full graph come from the R1 branch.
Here the first task has no labels, multiplicities or pair caps. The second is a
classification independent of the exterior adjacency matrix. The mixed block
of the completed graph is forced by Gram cancellation, not postulated.

Why this split: deleting one closed neighbourhood in a solution gives T.
The deleted neighbours form a matching F and their incidence P with the
exterior has PPᵀ = D, PᵀP = 11I + J - F, TP + PF + P = 2J.
Multiplying the latter by Pᵀ gives exactly the first task's quartic.
On contrasts it says the only allowed eigenvalues are 3, -4, 0 and -2.

For the second task a route is to put R = 84D + 24J - 7D² and L = 84I + J - 7D.
The cubic yields R² = 140R and L² + 7R = 84L, so both forms are nonnegative.
Integrality forces D² to have diagonal 26 and D to be binary off diagonal.
The graph D - 2I then has degree 22, adjacent codegrees 10..12 and nonadjacent
codegrees 2..4. Its local complements are triangle-free of minimum degree 9
on 22 vertices, hence bipartite by a shortest odd cycle count. L bounds
cliques by 12; the fourteen 12-cliques give the sites of the factorization.
This recognition argument is a suggested route, not assumed proved here.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1

open Matrix SimpleGraph
open scoped Classical

/-- A simple 12-regular graph on 84 vertices satisfying one quartic identity.
D is specified, not another search variable. -/
def H1 : Prop :=
  ∃ T : Matrix (Fin 84) (Fin 84) ℤ,
    (∀ i j, T i j = T j i) ∧ (∀ i, T i i = 0) ∧
    (∀ i j, T i j = 0 ∨ T i j = 1) ∧ (∀ i, ∑ j, T i j = 12) ∧
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T
    T * D = D * D - (12 : ℤ) • D

/-- Recognize the norm-two Gram matrix by its cubic, with no exterior graph given.
P lists pairs of 14 sites and F is the omitted matching. -/
def H2 : Prop :=
  ∀ D : Matrix (Fin 84) (Fin 84) ℤ,
    (∀ i j, D i j = D j i) → (∀ i, D i i = 2) → (∀ i, ∑ j, D i j = 24) →
    D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ)) →
    ∃ (P : Matrix (Fin 84) (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = F j i) ∧ (∀ i, F i i = 0) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i, ∑ j, F i j = 1) ∧
      F * F = 1 ∧ P * Pᵀ = D ∧
      Pᵀ * P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F

lemma cancelGram {X Y : Type} [Fintype X] [Fintype Y]
    (L : Matrix X X ℤ) (P : Matrix X Y ℤ) (h : L * (P * Pᵀ) = 0) : L * P = 0 := by
  have hq : (L * P) * (L * P)ᵀ = 0 := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L P, h, Matrix.zero_mul]
  ext i j
  have s : ∑ k, (L * P) i k * (L * P) i k = 0 := by
    simpa only [Matrix.mul_apply (M := L * P), transpose_apply, Matrix.zero_apply] using
      congrArg (fun Q => Q i i) hq
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_self_nonneg ((L * P) i k))).mp s j (Finset.mem_univ _)
  exact mul_self_eq_zero.mp h'

lemma cubic {X : Type} [Fintype X] [DecidableEq X]
    (T D : Matrix X X ℤ)
    (d : D = (12 : ℤ) • (1 : Matrix X X ℤ) + Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T)
    (r : ∀ i, ∑ j, D i j = 24) (s : ∀ i j, D i j = D j i)
    (q : T * D = D * D - (12 : ℤ) • D) :
    D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ)) := by
  have c : (Matrix.of (fun _ _ => (2 : ℤ)) : Matrix X X ℤ) * D =
      Matrix.of (fun _ _ => (48 : ℤ)) := by
    ext i j
    simp only [Matrix.mul_apply, of_apply, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k _ => s k j), r]; norm_num
  have g := congrArg (fun A => A * D) d
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    c, Matrix.mul_assoc T T, q, Matrix.mul_sub, ← Matrix.mul_assoc T D,
    Matrix.mul_smul, q, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc D D] at g
  linear_combination (norm := module) g

lemma cross {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (T D : Matrix X X ℤ) (P : Matrix X Y ℤ) (F : Matrix Y Y ℤ)
    (q : T * D = D * D - (12 : ℤ) • D) (r : ∀ i, ∑ j, P i j = 2)
    (b : P * Pᵀ = D)
    (a : Pᵀ * P = (11 : ℤ) • (1 : Matrix Y Y ℤ) + Matrix.of (fun _ _ => (1 : ℤ)) - F) :
    T * P + P * F + P = Matrix.of (fun _ _ => (2 : ℤ)) := by
  have t : (T - D + (12 : ℤ) • (1 : Matrix X X ℤ)) * (P * Pᵀ) = 0 := by
    rw [b, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, q]
    abel
  have z := cancelGram _ P t
  have c : P * (Matrix.of (fun _ _ => (1 : ℤ)) : Matrix Y Y ℤ) =
      Matrix.of (fun _ _ => (2 : ℤ)) := by
    ext i j
    simp only [Matrix.mul_apply, of_apply, mul_one, r]
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← b,
    Matrix.mul_assoc P, a, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, c] at z
  linear_combination (norm := module) z

/-- No triangle decomposition is required to pass from 693 to 690. -/
lemma thin (G : SimpleGraph (Fin 99)) (size : G.edgeSet.ncard = 693)
    (cap : ∀ x y, x ≠ y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) :
    OMA.R_Conway99Graph_conway99Graph_R1.H1 := by
  classical
  have big : 690 ≤ G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset, size]; decide
  obtain ⟨E, sub, card⟩ := Finset.exists_subset_card_eq big
  have le : (E : Set (Sym2 (Fin 99))) ⊆ G.edgeSet := by
    rw [← G.coe_edgeFinset]; exact Finset.coe_subset.mpr sub
  let K := fromEdgeSet (E : Set (Sym2 (Fin 99)))
  have kl : K ≤ G := (fromEdgeSet_mono le).trans_eq G.fromEdgeSet_edgeSet
  refine ⟨K, ?_, ?_⟩
  · have dis : Disjoint (E : Set (Sym2 (Fin 99))) Sym2.diagSet :=
      Set.disjoint_left.mpr (fun _ he => G.edgeSet_subset_compl_diagSet (le he))
    rw [show K.edgeSet = (E : Set (Sym2 (Fin 99))) from
      (edgeSet_fromEdgeSet _).trans (sdiff_eq_left.mpr dis), Set.ncard_coe_finset, card]
  · intro x y hxy
    have mono : (K.neighborSet x ∩ K.neighborSet y).ncard ≤
        (G.neighborSet x ∩ G.neighborSet y).ncard :=
      Set.ncard_le_ncard (fun _ h => ⟨kl h.1, kl h.2⟩)
    exact ⟨mono.trans (cap x y hxy).1, fun h => mono.trans ((cap x y hxy).2 (kl h))⟩

lemma pack {V : Type} [Fintype V] [DecidableEq V] (n : Fintype.card V = 99)
    (A : V → V → ℤ) (s : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (b : ∀ i j, A i j = 0 ∨ A i j = 1)
    (eq : ∀ i j, (∑ k, A i k * A j k) + A i j = if i = j then 14 else 2) :
    OMA.R_Conway99Graph_conway99Graph_R1.H1 := by
  classical
  let e : Fin 99 ≃ V := Fintype.equivOfCardEq (by rw [n, Fintype.card_fin])
  let G : SimpleGraph (Fin 99) := {
    Adj := fun x y => A (e x) (e y) = 1
    symm := ⟨fun x y h => (s (e y) (e x)).trans h⟩
    loopless := ⟨fun x h => by change A (e x) (e x) = 1 at h; rw [d] at h; contradiction⟩ }
  have codeg (x y : Fin 99) :
      ((G.neighborSet x ∩ G.neighborSet y).ncard : ℤ) + A (e x) (e y) =
      if e x = e y then 14 else 2 := by
    have u (k : Fin 99) : A (e x) (e k) * A (e y) (e k) =
        if G.Adj x k ∧ G.Adj y k then (1 : ℤ) else 0 := by
      rcases b (e x) (e k) with h|h <;> rcases b (e y) (e k) with g|g <;> simp [G, h, g]
    have m := eq (e x) (e y)
    rw [← e.sum_comp (fun k => A (e x) k * A (e y) k)] at m
    simp_rw [u] at m
    rw [Finset.sum_boole] at m
    have E : (↑(Finset.univ.filter (fun k => G.Adj x k ∧ G.Adj y k)) : Set (Fin 99)) =
        G.neighborSet x ∩ G.neighborSet y := by ext; simp
    rw [← E, Set.ncard_coe_finset]
    exact m
  apply thin G
  · have deg (x : Fin 99) : G.degree x = 14 := by
      have h := codeg x x
      simp only [Set.inter_self, d, add_zero, if_true] at h
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        G.coe_neighborFinset]
      exact_mod_cast h
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; omega
  · intro x y h
    have m := codeg x y
    rw [if_neg (e.injective.ne h)] at m
    have p := b (e x) (e y)
    constructor
    · omega
    · intro adj
      change A (e x) (e y) = 1 at adj
      omega

set_option maxHeartbeats 1200000 in
lemma stitch {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (nx : Fintype.card X = 84) (ny : Fintype.card Y = 14)
    (T : Matrix X X ℤ) (P : Matrix X Y ℤ) (F : Matrix Y Y ℤ)
    (ts : ∀ i j, T i j = T j i) (td : ∀ i, T i i = 0)
    (tb : ∀ i j, T i j = 0 ∨ T i j = 1)
    (pb : ∀ i j, P i j = 0 ∨ P i j = 1) (pr : ∀ i, ∑ j, P i j = 2)
    (fs : ∀ i j, F i j = F j i) (fd : ∀ i, F i i = 0)
    (fb : ∀ i j, F i j = 0 ∨ F i j = 1) (fr : ∀ i, ∑ j, F i j = 1)
    (ff : F * F = 1)
    (xx : P * Pᵀ = (12 : ℤ) • (1 : Matrix X X ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T)
    (yy : Pᵀ * P = (11 : ℤ) • (1 : Matrix Y Y ℤ) +
      Matrix.of (fun _ _ => (1 : ℤ)) - F)
    (xy : T * P + P * F + P = Matrix.of (fun _ _ => (2 : ℤ))) :
    OMA.R_Conway99Graph_conway99Graph_R1.H1 := by
  let A : Option (X ⊕ Y) → Option (X ⊕ Y) → ℤ
    | none, none => 0
    | none, some (.inl _) => 0
    | none, some (.inr _) => 1
    | some (.inl _), none => 0
    | some (.inr _), none => 1
    | some (.inl i), some (.inl j) => T i j
    | some (.inl i), some (.inr j) => P i j
    | some (.inr i), some (.inl j) => P j i
    | some (.inr i), some (.inr j) => F i j
  have sym : ∀ i j, A i j = A j i := by
    rintro (_|⟨i|i⟩) (_|⟨j|j⟩) <;> first | rfl | exact ts i j | exact fs i j
  apply pack (by simp [nx, ny]) A sym
  · rintro (_|⟨i|i⟩) <;> first | rfl | exact td i | exact fd i
  · rintro (_|⟨i|i⟩) (_|⟨j|j⟩) <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact tb i j |
        exact pb i j | exact pb j i | exact fb i j
  have rev (i j : Option (X ⊕ Y)) :
      (∑ k, A i k * A j k) + A i j = (∑ k, A j k * A i k) + A j i := by
    rw [sym i j]; simp_rw [mul_comm (A i _) (A j _)]
  rintro (_|⟨i|i⟩) (_|⟨j|j⟩)
  · simp [Fintype.sum_option, Fintype.sum_sum_type, A, ny]
  · simp [Fintype.sum_option, Fintype.sum_sum_type, A, pr]
  · simp [Fintype.sum_option, Fintype.sum_sum_type, A, fr]
  · simp [Fintype.sum_option, Fintype.sum_sum_type, A, pr]
  · have h := congrArg (fun M => M i j) xx
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, of_apply] at h
    rw [Finset.sum_congr rfl (fun k _ => congrArg (T i k * ·) (ts k j))] at h
    simp [Fintype.sum_option, Fintype.sum_sum_type, A]
    split <;> split_ifs at h <;> first | contradiction | linarith
  · have h := congrArg (fun M => M i j) xy
    simp only [Matrix.mul_apply, Matrix.add_apply, of_apply] at h
    rw [Finset.sum_congr rfl (fun k _ => congrArg (P i k * ·) (fs k j))] at h
    simpa [Fintype.sum_option, Fintype.sum_sum_type, A] using h
  · simp [Fintype.sum_option, Fintype.sum_sum_type, A, fr]
  · rw [rev]
    have h := congrArg (fun M => M j i) xy
    simp only [Matrix.mul_apply, Matrix.add_apply, of_apply] at h
    rw [Finset.sum_congr rfl (fun k _ => congrArg (P j k * ·) (fs k i))] at h
    simpa [Fintype.sum_option, Fintype.sum_sum_type, A] using h
  · have h := congrArg (fun M => M i j) yy
    have g := congrArg (fun M => M i j) ff
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, of_apply] at h g
    rw [Finset.sum_congr rfl (fun k _ => congrArg (F i k * ·) (fs k j))] at g
    simp [Fintype.sum_option, Fintype.sum_sum_type, A]
    split <;> split_ifs at h g <;> first | contradiction | linarith

lemma defect {X : Type} [Fintype X] [DecidableEq X] (nx : Fintype.card X = 84)
    (T D : Matrix X X ℤ)
    (s : ∀ i j, T i j = T j i) (d : ∀ i, T i i = 0)
    (b : ∀ i j, T i j = 0 ∨ T i j = 1) (r : ∀ i, ∑ j, T i j = 12)
    (h : D = (12 : ℤ) • (1 : Matrix X X ℤ) + Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T) :
    (∀ i j, D i j = D j i) ∧ (∀ i, D i i = 2) ∧ (∀ i, ∑ j, D i j = 24) := by
  subst D
  have t : Tᵀ = T := Matrix.ext (fun i j => s j i)
  have tt : (T * T)ᵀ = T * T := by rw [transpose_mul, t]
  have sq (i : X) : (T * T) i i = 12 := by
    rw [Matrix.mul_apply, ← r i]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [s j i]
    rcases b i j with h|h <;> simp [h]
  have rows (i : X) : ∑ j, (T * T) i j = 144 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, r]
    rw [← Finset.sum_mul, r]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hs : (T * T) j i = (T * T) i j := congrArg (fun M => M i j) tt
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      of_apply, hs, s j i, eq_comm (a := j) (b := i)]
  · intro i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, of_apply, if_true, sq, d]; norm_num
  · intro i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      of_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nx, rows, r]
    norm_num

theorem main : H1 → H2 → OMA.R_Conway99Graph_conway99Graph_R1.H1 := by
  rintro ⟨T, ts, td, tb, tr, q⟩ recognize
  let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
    Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T
  obtain ⟨ds, dd, dr⟩ := defect (Fintype.card_fin 84) T D ts td tb tr rfl
  obtain ⟨P, F, pb, pr, _, fs, fd, fb, fr, ff, xx, yy⟩ :=
    recognize D ds dd dr (cubic T D rfl dr ds q)
  exact stitch (Fintype.card_fin 84) (Fintype.card_fin 14) T P F ts td tb pb pr
    fs fd fb fr ff xx yy (cross T D P F q pr xx yy)

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1
