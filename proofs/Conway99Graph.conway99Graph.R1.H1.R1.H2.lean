import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1
import Mathlib

-- Proof of Conway99Graph.conway99Graph.R1.H1.R1.H2
-- Credit: @DonnieFi
-- Prior work on the 84-vertex characterization and local cliques:
-- https://requirebuzz.github.io/results/conway-99-graph/
-- https://github.com/harrisonpedrero/conway-99-graph/blob/HEAD/proofs/01_equivalences_84_83_82.md
-- We start with the cubic alone, and use integer sums of squares and
-- a local five-walk argument. No hypothesis on an exterior is required.

/-!
Integer Gram recognition, part I. D is not assumed to come from a graph.
The row- and pair-local restrictions are consequences of the cubic and the
integrality of D. No real spectral theorem or root classification is used.
-/
namespace C99Gram
open Matrix

abbrev V := Fin 84
abbrev M := Matrix V V ℤ
def J : M := Matrix.of (fun _ _ => (1 : ℤ))
def Z (D : M) := D * D - (12 : ℤ) • D
def R (D : M) := (24 : ℤ) • J - (7 : ℤ) • Z D
def L (D : M) := (84 : ℤ) • (1 : M) + J - (7 : ℤ) • D

lemma identities (D : M) (symm : ∀ i j, D i j = D j i) (row : ∀ i, ∑ j, D i j = 24)
    (cubic : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ))) :
    R D * R D = (140 : ℤ) • R D ∧ L D * L D + (7 : ℤ) • R D = (84 : ℤ) • L D := by
  have dj : D * J = (24 : ℤ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, row]
  have jd : J * D = (24 : ℤ) • J := by
    ext i j
    simp only [J, Matrix.mul_apply, of_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun k _ => symm k j), row]
  have jj : J * J = (84 : ℤ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, V]
  have h : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D = (48 : ℤ) • J := by
    rw [cubic]
    ext i j
    simp [J]
  have h4 := congrArg (fun Q => D * Q) h
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, dj] at h4
  have zz : Z D * Z D = (-20 : ℤ) • Z D + (1056 : ℤ) • J := by
    unfold Z
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    linear_combination (norm := module) h4 - 2 • h
  have jz : J * Z D = (288 : ℤ) • J := by
    unfold Z
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, jd, Matrix.smul_mul, jd]
    module
  have zj : Z D * J = (288 : ℤ) • J := by
    unfold Z
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, dj, Matrix.mul_smul, dj]
    module
  constructor
  · unfold R
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      jz, zj, jj, zz]
    module
  · unfold L R Z
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, dj, jd, jj]
    module

lemma squareSum (D : M) (symm : ∀ i j, D i j = D j i) (i j : V) :
    (D * D) i j = ∑ k, D i k * D j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [symm k j])

lemma symR (D : M) (symm : ∀ i j, D i j = D j i) (i j : V) :
    R D i j = R D j i := by
  simp only [R, J, Z, Matrix.sub_apply, of_apply, Matrix.smul_apply, squareSum D symm]
  rw [symm i j]
  congr 3
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

lemma excess_nonneg (x : ℤ) : 0 ≤ x*x-x := by
  by_cases h : x ≤ 0
  · nlinarith [mul_self_nonneg x]
  · have hx : 1 ≤ x := by omega
    nlinarith

lemma row_binary (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (rsq : R D * R D = (140 : ℤ) • R D) (i : V) :
    R D i i ≤ 10 ∧ ∀ j, i ≠ j → D i j = 0 ∨ D i j = 1 := by
  have pos : 0 ≤ (R D * R D) i i := by
    rw [squareSum _ (symR D symm)]
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [rsq] at pos
  simp only [R, Z, J, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, of_apply, diag] at pos ⊢
  let cost (j : V) := D i j * D i j - D i j - (if i = j then 2 else 0)
  have posc (j : V) : 0 ≤ cost j := by
    by_cases h : i = j
    · subst j
      norm_num [cost, diag]
    · simpa [cost, h] using excess_nonneg (D i j)
  have sumc : ∑ j, cost j = (D * D) i i - 26 := by
    simp only [cost, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, row, squareSum D symm]
    ring
  have bot : 0 ≤ ∑ j, cost j := Finset.sum_nonneg (fun j _ => posc j)
  constructor
  · omega
  · intro j ne
    have upper : cost j ≤ ∑ k, cost k :=
      Finset.single_le_sum (fun k _ => posc k) (Finset.mem_univ j)
    simp only [cost, if_neg ne, sub_zero] at upper
    have h : D i j * D i j - D i j ≤ 1 := by
      rw [sumc] at upper
      omega
    by_contra! bad
    rcases (show D i j ≤ -1 ∨ 2 ≤ D i j by omega) with h'|h' <;> nlinarith

lemma rbound (D : M) (symm : ∀ i j, D i j = D j i)
    (rsq : R D * R D = (140 : ℤ) • R D)
    (small : ∀ i, R D i i ≤ 10) (i j : V) :
    -10 ≤ R D i j ∧ R D i j ≤ 10 := by
  have dot (u v : V) : ∑ k, R D u k * R D v k = 140 * R D u v := by
    rw [← squareSum _ (symR D symm), rsq]
    simp only [Matrix.smul_apply, smul_eq_mul]
  have p : 0 ≤ ∑ k, (R D i k + R D j k)*(R D i k + R D j k) :=
    Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have q : 0 ≤ ∑ k, (R D i k - R D j k)*(R D i k - R D j k) :=
    Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, dot, symR D symm j i] at p q
  have si := small i
  have sj := small j
  omega

theorem gramBounds (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (cubic : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ))) :
    (∀ i j, i ≠ j → D i j = 0 ∨ D i j = 1) ∧
    (∀ i j, 2 ≤ (D*D) i j - 12*D i j ∧ (D*D) i j - 12*D i j ≤ 4) := by
  have rsq := (identities D symm row cubic).1
  have r := row_binary D symm diag row rsq
  refine ⟨fun i => (r i).2, ?_⟩
  intro i j
  have h := rbound D symm rsq (fun i => (r i).1) i j
  simp only [R, Z, J, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, of_apply] at h
  omega


def blockSum (D : M) (S : Finset V) := ∑ i ∈ S, ∑ j ∈ S, D i j

lemma block_pos (D : M) (symm : ∀ i j, D i j = D j i) (S : Finset V) :
    0 ≤ blockSum (D * D) S := by
  have e : blockSum (D * D) S = ∑ k, (∑ i ∈ S, D i k) * (∑ j ∈ S, D j k) := by
    unfold blockSum
    simp_rw [squareSum D symm]
    conv_rhs =>
      arg 2
      ext k
      rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [e]
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)

lemma block_L (D : M) (symm : ∀ i j, D i j = D j i)
    (rsq : R D * R D = (140 : ℤ) • R D)
    (lsq : L D * L D + (7 : ℤ) • R D = (84 : ℤ) • L D) (S : Finset V) :
    0 ≤ blockSum (L D) S := by
  have symL (i j : V) : L D i j = L D j i := by
    simp only [L, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      of_apply, Matrix.one_apply, symm i j, eq_comm (a := i) (b := j)]
  have h := block_pos _ (symR D symm) S
  rw [rsq] at h
  have q := block_pos _ symL S
  have he := congrArg (fun A => blockSum A S) lsq
  simp only [blockSum, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h q he ⊢
  linarith

theorem cliqueBound (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (cubic : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ))) (S : Finset V)
    (clique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1) :
    S.card ≤ 12 := by
  obtain ⟨rsq,lsq⟩ := identities D symm row cubic
  have h := block_L D symm rsq lsq S
  have line (i : V) (hi : i ∈ S) :
      ∑ j ∈ S, L D i j = 77 - 6*(S.card : ℤ) := by
    calc
      _ = ∑ j ∈ S, ((if i = j then 77 else 0 : ℤ) - 6) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [L, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, of_apply, smul_eq_mul]
        by_cases ne : i = j
        · subst j
          norm_num [diag]
        · norm_num [ne,clique i hi j hj ne]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp [hi, mul_comm]
  unfold blockSum at h
  rw [Finset.sum_congr rfl line, Finset.sum_const, nsmul_eq_mul] at h
  by_contra! bad
  have b : (13 : ℤ) ≤ S.card := by omega
  nlinarith

/-! From the integer bounds to the cliques of the local graph. -/
def line (D : M) (S : Finset V) : Prop :=
  S.card = 12 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1

def A (D : M) (i j : V) : ℤ := if D i j = 1 then 1 else 0
def B (D : M) (i j : V) : ℤ := if D i j = 0 then 1 else 0
def N (D : M) (i : V) := Finset.univ.filter fun j => D i j = 1

@[simp] lemma memN (D : M) (i j : V) : j ∈ N D i ↔ D i j = 1 := by simp [N]
@[simp] lemma Aone (D : M) (i j : V) : A D i j = 1 ↔ D i j = 1 := by simp [A]
@[simp] lemma Bone (D : M) (i j : V) : B D i j = 1 ↔ D i j = 0 := by simp [B]

structure Rules (D : M) : Prop where
  sym : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 2
  bin : ∀ i j, i ≠ j → D i j = 0 ∨ D i j = 1
  size : ∀ i, (N D i).card = 22
  lower : ∀ i j, j ∈ N D i → 10 ≤ ∑ k ∈ N D i, A D j k
  upper : ∀ i j, j ∈ N D i → (∑ k ∈ N D i, A D j k) ≤ 12
  few : ∀ j k, D j k = 0 → (∑ x, A D j x * A D k x) ≤ 4
  cl : ∀ S : Finset V, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1) → S.card ≤ 12

lemma rules (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (cubic : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ))) : Rules D := by
  obtain ⟨bin,bds⟩ := gramBounds D symm diag row cubic
  have ad (i j : V) : A D i j = D i j - (if i = j then 2 else 0) := by
    by_cases ne : i = j
    · subst j
      norm_num [A,diag]
    · rcases bin i j ne with h|h <;> norm_num [A,h,ne]
  have size (i : V) : (N D i).card = 22 := by
    have h : (∑ j, A D i j) = 22 := by
      simp only [ad, Finset.sum_sub_distrib, row, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      norm_num
    unfold A at h
    rw [Finset.sum_boole] at h
    unfold N
    omega
  have count (i j : V) (ne : i ≠ j) :
      (∑ k, A D i k * A D j k) = (D * D) i j - 4 * D i j := by
    have pt (k : V) :
        A D i k * A D j k = D i k * D j k -
          (if i = k then 2 * D i j else 0) - (if j = k then 2 * D i j else 0) := by
      rw [ad,ad]
      by_cases h : i = k
      · subst k
        rw [symm j i]
        simp [Ne.symm ne]
        ring
      by_cases g : j = k
      · subst k
        simp [ne]
        ring
      simp [h,g]
    simp only [pt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, squareSum D symm]
    ring
  have edge (i j : V) (hj : j ∈ N D i) :
      10 ≤ ∑ k ∈ N D i, A D j k ∧ (∑ k ∈ N D i, A D j k) ≤ 12 := by
    have h := (memN D i j).mp hj
    have ne : i ≠ j := by rintro rfl; rw [diag] at h; contradiction
    have e := count i j ne
    have g : (∑ k ∈ N D i, A D j k) = ∑ k, A D i k * A D j k := by
      unfold N
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      unfold A
      split_ifs <;> norm_num
    have b := bds i j
    omega
  refine ⟨symm,diag,bin,size,fun i j hj => (edge i j hj).1,fun i j hj => (edge i j hj).2,
    ?_,cliqueBound D symm diag row cubic⟩
  intro j k h
  have ne : j ≠ k := by rintro rfl; rw [diag] at h; contradiction
  have c := count j k ne
  have b := bds j k
  omega

variable {D : M}
lemma fewLocal (r : Rules D) {i j k : V} (hj : j ∈ N D i) (hk : k ∈ N D i)
    (h : D j k = 0) : (∑ x ∈ N D i, A D j x * A D k x) ≤ 3 := by
  have pos (x : V) : 0 ≤ A D j x * A D k x := by
    simp only [A]
    split_ifs <;> norm_num
  have t : (∑ x ∈ insert i (N D i), A D j x * A D k x) ≤
      ∑ x, A D j x * A D k x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => pos x)
  have notin : i ∉ N D i := by simp [r.diag]
  rw [Finset.sum_insert notin, (Aone D j i).mpr ((r.sym j i).trans ((memN D i j).mp hj)),
    (Aone D k i).mpr ((r.sym k i).trans ((memN D i k).mp hk))] at t
  have u := r.few j k h
  omega

lemma dense (r : Rules D) {i j : V} (hj : j ∈ N D i) : 9 ≤ ∑ k ∈ N D i, B D j k := by
  have h (k : V) : B D j k = 1 - A D j k - (if j = k then 1 else 0) := by
    by_cases ne : j = k
    · subst k
      norm_num [A,B,r.diag]
    · rcases r.bin j k ne with w|w <;> norm_num [A,B,w,ne]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq, hj,
    if_true, nsmul_eq_mul, r.size]
  have z := r.upper i j hj
  omega

lemma noTriangle (r : Rules D) {i j k l : V} (hj : j ∈ N D i) (hk : k ∈ N D i)
    (hl : l ∈ N D i) (jk : D j k = 0) (jl : D j l = 0) (kl : D k l = 0) : False := by
  have jk' : j ≠ k := by rintro rfl; rw [r.diag] at jk; contradiction
  have jl' : j ≠ l := by rintro rfl; rw [r.diag] at jl; contradiction
  have kl' : k ≠ l := by rintro rfl; rw [r.diag] at kl; contradiction
  have pt (m : V) :
      A D j m + A D k m + A D l m - A D j m * A D k m -
        A D j m * A D l m - A D k m * A D l m ≤
      1 - (if j = m then 1 else 0) - (if k = m then 1 else 0) - (if l = m then 1 else 0) := by
    by_cases a : j = m
    · subst m
      norm_num [A, r.diag, r.sym k j, r.sym l j, jk, jl, Ne.symm jk', Ne.symm jl']
    by_cases b : k = m
    · subst m
      norm_num [A, r.diag, r.sym l k, jk, kl, jk', Ne.symm kl']
    by_cases c : l = m
    · subst m
      norm_num [A, r.diag, jl, kl, jl', kl']
    simp only [A, a, b, c, if_false]
    split_ifs <;> norm_num
  have ub := Finset.sum_le_sum (s := N D i) (fun x _ => pt x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq, hj, hk, hl, if_true, r.size] at ub
  have bj := r.lower i j hj
  have bk := r.lower i k hk
  have bl := r.lower i l hl
  have sjk := fewLocal r hj hk jk
  have sjl := fewLocal r hj hl jl
  have skl := fewLocal r hk hl kl
  omega

lemma noFive (r : Rules D) {i a b c d e : V} (ha : a ∈ N D i) (hb : b ∈ N D i)
    (hc : c ∈ N D i) (hd : d ∈ N D i) (he : e ∈ N D i)
    (ab : D a b = 0) (bc : D b c = 0) (cd : D c d = 0) (de : D d e = 0)
    (ea : D e a = 0) : False := by
  have pt (x : V) (hx : x ∈ N D i) :
      B D a x + B D b x + B D c x + B D d x + B D e x ≤ 2 := by
    have pair {u v : V} (hu : u ∈ N D i) (hv : v ∈ N D i) (uv : D u v = 0) :
        B D u x + B D v x ≤ 1 := by
      unfold B
      split_ifs with ux vx
      · exact (noTriangle r hu hv hx uv ux vx).elim
      all_goals norm_num
    have h₁ := pair ha hb ab
    have h₂ := pair hb hc bc
    have h₃ := pair hc hd cd
    have h₄ := pair hd he de
    have h₅ := pair he ha ea
    omega
  have ub := Finset.sum_le_sum (s := N D i) pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, r.size] at ub
  have h₁ := dense r ha
  have h₂ := dense r hb
  have h₃ := dense r hc
  have h₄ := dense r hd
  have h₅ := dense r he
  omega

def complete (D : M) (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1

lemma insertComplete (r : Rules D) {i : V} {S : Finset V} (sub : S ⊆ N D i)
    (h : complete D S) : complete D (insert i S) := by
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with rfl | hx₁
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · contradiction
    · exact (memN _ _ _).mp (sub hy)
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (r.sym _ _).trans ((memN _ _ _).mp (sub hx₁))
    · exact h x hx₁ y hy ne

lemma parts (r : Rules D) (i : V) :
    ∃ S T : Finset V, S ∪ T = N D i ∧ Disjoint S T ∧
      line D (insert i S) ∧ line D (insert i T) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (N D i).card by rw [r.size]; norm_num)
  let S := (N D i).filter (fun u => ∃ b ∈ N D i, D a b = 0 ∧ D u b = 0)
  let T := N D i \ S
  have ss : S ⊆ N D i := Finset.filter_subset _ _
  have st : T ⊆ N D i := Finset.sdiff_subset
  have dis : Disjoint S T := Finset.disjoint_sdiff
  have cov : S ∪ T = N D i := Finset.union_sdiff_of_subset ss
  have cs : complete D S := by
    intro u hu v hv ne
    obtain ⟨h₁,b,hb,ab,ub⟩ := Finset.mem_filter.mp hu
    obtain ⟨h₂,c,hc,ac,vc⟩ := Finset.mem_filter.mp hv
    rcases r.bin u v ne with uv|uv
    · exact (noFive r ha hb h₁ h₂ hc ab ((r.sym b u).trans ub) uv vc
        ((r.sym c a).trans ac)).elim
    · exact uv
  have ct : complete D T := by
    intro u hu v hv ne
    rcases r.bin u v ne with uv|uv
    · have pt (x : V) (hx : x ∈ N D i) : B D a x + B D u x + B D v x ≤ 1 := by
        have au (ax : D a x = 0) (ux : D u x = 0) : False :=
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨st hu,x,hx,ax,ux⟩)
        have av (ax : D a x = 0) (vx : D v x = 0) : False :=
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨st hv,x,hx,ax,vx⟩)
        have no := noTriangle r (st hu) (st hv) hx uv
        unfold B
        split_ifs <;> first | norm_num1; done | solve_by_elim
      have bd := Finset.sum_le_sum (s := N D i) pt
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, r.size] at bd
      have h₁ := dense r ha
      have h₂ := dense r (st hu)
      have h₃ := dense r (st hv)
      omega
    · exact uv
  have ns : i ∉ S := fun h => (show i ∉ N D i by simp [r.diag]) (ss h)
  have nt : i ∉ T := fun h => (show i ∉ N D i by simp [r.diag]) (st h)
  have es := insertComplete r ss cs
  have et := insertComplete r st ct
  have both := Finset.card_union_of_disjoint dis
  rw [cov, r.size] at both
  have l := r.cl _ es
  have u := r.cl _ et
  rw [Finset.card_insert_of_notMem ns] at l
  rw [Finset.card_insert_of_notMem nt] at u
  exact ⟨S,T,cov,dis,⟨by rw [Finset.card_insert_of_notMem ns]; omega,es⟩,
    ⟨by rw [Finset.card_insert_of_notMem nt]; omega,et⟩⟩

lemma overlap (r : Rules D) {S T : Finset V} (s : line D S) (t : line D T) (ne : S ≠ T) :
    (S ∩ T).card ≤ 4 := by
  have fail : ¬ complete D (S ∪ T) := by
    intro h
    have c := r.cl _ h
    have u := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := S) (s₂ := T))
      (c.trans_eq s.1.symm)
    have v := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := S) (s₂ := T))
      (c.trans_eq t.1.symm)
    exact ne (u.trans v.symm)
  unfold complete at fail
  push Not at fail
  obtain ⟨x,hx,y,hy,xy,z⟩ := fail
  have non := (r.bin x y xy).resolve_right z
  have all (u : V) (hu : u ∈ S ∪ T) (w : V) (hw : w ∈ S ∩ T) (h : u ≠ w) :
      D u w = 1 := by
    rcases Finset.mem_union.mp hu with h₁ | h₂
    · exact s.2 u h₁ w (Finset.mem_inter.mp hw).1 h
    · exact t.2 u h₂ w (Finset.mem_inter.mp hw).2 h
  have common (w : V) (hw : w ∈ S ∩ T) : (1 : ℤ) = A D x w * A D y w := by
    have wx : x ≠ w := by
      intro e
      subst w
      exact z ((r.sym x y).trans (all y hy x hw (Ne.symm xy)))
    have wy : y ≠ w := by
      intro e
      subst w
      exact z (all x hx y hw xy)
    rw [(Aone D x w).mpr (all x hx w hw wx), (Aone D y w).mpr (all y hy w hw wy)]
    norm_num
  have h : (∑ _w ∈ S ∩ T, (1:ℤ)) ≤ 4 := by
    rw [Finset.sum_congr rfl common]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => ?_)) (r.few x y non)
    unfold A
    split_ifs <;> norm_num
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  omega

theorem localLines (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (cubic : D * (D * D) - (22 : ℤ) • (D * D) + (120 : ℤ) • D =
      Matrix.of (fun _ _ => (48 : ℤ))) (i : V) :
    ∃ S T : Finset V, S ≠ T ∧ (∀ U, line D U ∧ i ∈ U ↔ U = S ∨ U = T) ∧
      (∀ j, D i j = 1 → ∃! U, line D U ∧ i ∈ U ∧ j ∈ U) := by
  have r := rules D symm diag row cubic
  obtain ⟨X,Y,cov,dis,s,t⟩ := parts r i
  let S := insert i X
  let T := insert i Y
  have si : i ∈ S := Finset.mem_insert_self _ _
  have ti : i ∈ T := Finset.mem_insert_self _ _
  have one (j : V) (hj : D i j = 1) :
      (j ∈ S ∧ j ∉ T) ∨ (j ∈ T ∧ j ∉ S) := by
    have ne : j ≠ i := by rintro rfl; rw [diag] at hj; contradiction
    have u : j ∈ X ∪ Y := by rw [cov]; exact (memN _ _ _).mpr hj
    simp only [S,T,Finset.mem_insert,ne,false_or]
    rcases Finset.mem_union.mp u with h|h
    · exact Or.inl ⟨h,Finset.disjoint_left.mp dis h⟩
    · exact Or.inr ⟨h,Finset.disjoint_right.mp dis h⟩
  have distinct : S ≠ T := by
    intro h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (N D i).card by rw [r.size]; norm_num)
    have z := one j ((memN _ _ _).mp hj)
    rw [h] at z
    tauto
  have all (U : Finset V) : line D U ∧ i ∈ U ↔ U = S ∨ U = T := by
    constructor
    · rintro ⟨u,iu⟩
      by_contra! bad
      have us := overlap r u s bad.1
      have ut := overlap r u t bad.2
      have sub : U ⊆ U ∩ S ∪ U ∩ T := by
        intro j hj
        by_cases h : i = j
        · subst j; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨iu,si⟩)
        rcases one j (u.2 i iu j hj h) with e|e
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj,e.1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj,e.1⟩)
      have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      change (U ∩ S).card ≤ 4 at us
      change (U ∩ T).card ≤ 4 at ut
      rw [u.1] at c
      omega
    · rintro (rfl|rfl)
      · exact ⟨s,si⟩
      · exact ⟨t,ti⟩
  refine ⟨S,T,distinct,all,?_⟩
  intro j hj
  rcases one j hj with e|e
  · refine ⟨S,⟨s,si,e.1⟩,?_⟩
    intro U h
    exact ((all U).mp ⟨h.1,h.2.1⟩).resolve_right (fun he => e.2 (he ▸ h.2.2))
  · refine ⟨T,⟨t,ti,e.1⟩,?_⟩
    intro U h
    exact ((all U).mp ⟨h.1,h.2.1⟩).resolve_left (fun he => e.2 (he ▸ h.2.2))

open scoped Classical
lemma match_square {Y : Type} [Fintype Y] [DecidableEq Y] (F : Matrix Y Y ℤ)
    (symm : ∀ i j, F i j = F j i) (bin : ∀ i j, F i j = 0 ∨ F i j = 1)
    (row : ∀ i, ∑ j, F i j = 1) : F * F = 1 := by
  have single (i : Y) : ∃ a, ∀ j, F i j = if a = j then 1 else 0 := by
    have e (j) : F i j = if F i j = 1 then 1 else 0 := by
      rcases bin i j with h|h <;> simp [h]
    have s : (∑ j, if F i j = 1 then (1 : ℤ) else 0) = 1 :=
      (Finset.sum_congr rfl fun j _ => (e j).symm).trans (row i)
    rw [Finset.sum_boole] at s
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show
      (Finset.univ.filter (fun j => F i j = 1)).card = 1 by exact_mod_cast s)
    refine ⟨a, fun j => ?_⟩
    have p : F i j = 1 ↔ a = j := by
      simpa [eq_comm] using (show j ∈ Finset.univ.filter (fun k => F i k = 1) ↔
        j ∈ ({a} : Finset Y) by rw [ha])
    exact (e j).trans (if_congr p rfl rfl)
  ext i j
  obtain ⟨a, ha⟩ := single i
  obtain ⟨b, hb⟩ := single a
  have e : b = i := by
    have h := symm a i
    rw [ha, hb, if_pos rfl] at h
    split at h <;> simp_all
  subst b
  simp [Matrix.mul_apply, ha, hb, Matrix.one_apply]

theorem globalLines (D : M) (diag : ∀ i, D i i = 2)
    (bits : ∀ i j, i ≠ j → D i j = 0 ∨ D i j = 1)
    (loc : ∀ i : V, ∃ S T : Finset V, S ≠ T ∧
      (∀ U, line D U ∧ i ∈ U ↔ U = S ∨ U = T) ∧
      (∀ j, D i j = 1 → ∃! U, line D U ∧ i ∈ U ∧ j ∈ U)) :
    ∃ (P : Matrix V (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = F j i) ∧ (∀ i, F i i = 0) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i, ∑ j, F i j = 1) ∧
      F * F = 1 ∧ P * Pᵀ = D ∧
      Pᵀ * P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F := by
  classical
  let L := Finset.univ.filter (line D)
  have mem (U : Finset V) : U ∈ L ↔ line D U := by simp [L]
  have two (i : V) : (L.filter (fun S => i ∈ S)).card = 2 := by
    obtain ⟨S,T,ne,h,_⟩ := loc i
    have z : L.filter (fun U => i ∈ U) = {S,T} := by
      ext U; simp only [Finset.mem_filter, mem, h, Finset.mem_insert, Finset.mem_singleton]
    rw [z]; simp [ne]
  have cnt : L.card = 14 := by
    have u : ∑ i : V, ∑ S ∈ L, (if i ∈ S then 1 else 0 : ℕ) = 168 := by
      simp [Finset.sum_boole, two, V]
    rw [Finset.sum_comm] at u
    have w : ∑ S ∈ L, ∑ i : V, (if i ∈ S then 1 else 0 : ℕ) = L.card * 12 := by
      calc
        _ = ∑ _S ∈ L, 12 := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          simpa using ((mem S).mp hS).1
        _ = _ := by simp
    omega
  let e : Fin 14 ≃ ↥L := Fintype.equivOfCardEq (by simp [cnt])
  let C (j) := (e j).val
  have prop (j) : line D (C j) := (mem _).mp (e j).property
  have inj : Function.Injective C := fun _ _ h => e.injective (Subtype.ext h)
  let P : Matrix V (Fin 14) ℤ := Matrix.of fun i j => if i ∈ C j then 1 else 0
  have pb (i j) : P i j = 0 ∨ P i j = 1 := by by_cases a : i ∈ C j <;> simp [P,a]
  have pr (i) : ∑ j, P i j = 2 := by
    change (∑ j, if i ∈ (e j).val then (1 : ℤ) else 0) = 2
    rw [e.sum_comp (fun S : ↥L => if i ∈ S.val then (1 : ℤ) else 0)]
    rw [Finset.sum_coe_sort L (fun S => if i ∈ S then (1 : ℤ) else 0)]
    simp [two]
  have pc (j) : ∑ i, P i j = 12 := by simp [P, (prop j).1]
  have uniq (i j) (h : D i j = 1) : ∃! k, i ∈ C k ∧ j ∈ C k := by
    obtain ⟨_,_,_,_,allj⟩ := loc i
    obtain ⟨U,⟨a,b,c⟩,un⟩ := allj j h
    obtain ⟨k,ek⟩ := e.surjective ⟨U,(mem U).mpr a⟩
    have ck : C k = U := congrArg Subtype.val ek
    refine ⟨k, by simpa only [ck] using (show i ∈ U ∧ j ∈ U from ⟨b,c⟩), fun l hl => inj ?_⟩
    exact (un (C l) ⟨prop l,hl⟩).trans ck.symm
  have xx : P * Pᵀ = D := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply]
    by_cases eq : i = j
    · subst j
      rw [diag, ← pr i]
      exact Finset.sum_congr rfl fun k _ => by rcases pb i k with a|a <;> simp [a]
    rcases bits i j eq with h|h
    · rw [h]
      refine Finset.sum_eq_zero ?_
      intro k _
      by_cases a : i ∈ C k
      · have b : j ∉ C k := fun b => by have := (prop k).2 i a j b eq; omega
        simp [P,b]
      · simp [P,a]
    obtain ⟨k,⟨a,b⟩,un⟩ := uniq i j h
    rw [Finset.sum_eq_single k]
    · simp [P,a,b,h]
    · intro l _ ne
      by_cases w : i ∈ C l
      · have v : j ∉ C l := fun v => ne (un l ⟨w,v⟩)
        simp [P,v]
      · simp [P,w]
    · simp
  have yy (i j) : (Pᵀ * P) i j = ((C i ∩ C j).card : ℤ) := by
    have u (k) : P k i * P k j = if k ∈ C i ∩ C j then 1 else 0 := by
      by_cases a : k ∈ C i <;> by_cases b : k ∈ C j <;> simp [P,a,b]
    simp only [Matrix.mul_apply, transpose_apply, u]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have small (i j) (ne : i ≠ j) : (C i ∩ C j).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    obtain ⟨c,d⟩ := Finset.mem_inter.mp hy
    by_contra h
    have t := uniq x y ((prop i).2 x a y c h)
    exact ne (t.unique ⟨a,c⟩ ⟨b,d⟩)
  let F : Matrix (Fin 14) (Fin 14) ℤ := (11 : ℤ) • 1 +
    Matrix.of (fun _ _ => (1 : ℤ)) - Pᵀ * P
  have formula (i j) : F i j = 11 * (if i = j then 1 else 0) + 1 -
      ((C i ∩ C j).card : ℤ) := by
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, of_apply, yy]
  have fs (i j) : F i j = F j i := by
    rw [formula, formula, Finset.inter_comm]
    by_cases e : i = j
    · subst j; rfl
    · simp [e, Ne.symm e]
  have fd (i) : F i i = 0 := by simp [formula, (prop i).1]
  have fb (i j) : F i j = 0 ∨ F i j = 1 := by
    by_cases ne : i = j
    · exact Or.inl (ne ▸ fd i)
    rw [formula, if_neg ne]
    have := small i j ne
    omega
  have fr (i) : ∑ j, F i j = 1 := by
    have w : ∑ j, (Pᵀ * P) i j = 24 := by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, pr]
      rw [← Finset.sum_mul, pc]; norm_num
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, of_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, w]
    norm_num
  exact ⟨P,F,pb,pr,pc,fs,fd,fb,fr,match_square F fs fb fr,xx,by unfold F; abel⟩
end C99Gram

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1.H2 := by
  intro D symm diag row cubic
  exact C99Gram.globalLines D diag (C99Gram.gramBounds D symm diag row cubic).1
    (C99Gram.localLines D symm diag row cubic)
