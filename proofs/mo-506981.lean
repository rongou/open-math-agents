/-
SPDX-License-Identifier: Apache-2.0
Formal statement by petepp2 (upstream commit d0a6e541d2d630cd6224d0e31b22d5bbba035bd3).
Proof from @yohann-bearzi (PR #167449, commit 448d57d6946b2666aabda858bb8e463aec136960).
Source: https://github.com/lefttosolve2/open-math-agents/blob/448d57d6946b2666aabda858bb8e463aec136960/proofs/mo-506981.lean
Changes: added source attribution, normalized line endings, and removed an unused simp argument.
-/

import OMAStatements.S_mo_506981
import Mathlib

/-
An infinite finitely presented group with a non-rigid complex representation, all of whose finite
dimensional unitary representations have finite image (MathOverflow 506981).

1. Let `Γ` be the group with the generators `x i j`, where `i` is one of three rows, `j` is one of five
   columns and `i ≠ j`, and with the relations of elementary matrices: `[x i j, x j k] = x i k` for
   different `i`, `j`, `k`, and `[x i j, x k l] = 1` for `j ≠ k` and `l ≠ i`. It is finitely presented. (It is
   the Steinberg group of size 3 over the integers acting on two copies of the column space.)
2. For a real number `t` let `rho t` send `x i j` to the elementary matrix of size 4 with the entry 1 at
   the position `(i, j)` if `j` is one of the first four columns, and send `x i 5` to the elementary
   matrix with the entry `t` at the position `(i, 4)`. This is a representation, it depends continuously
   on `t`, and `rho t` is not conjugate to `rho 0` for `t ≠ 0`, since `rho 0` is trivial on `x 1 5`.
   The powers of `x 1 4` have different images, so `Γ` is infinite.
3. Let `σ` be a unitary representation of dimension `m`. Every `σ (x i k)` is a commutator of two elements
   with which it commutes. On an eigenspace of dimension `d` for the eigenvalue `μ` the determinant of
   the commutator is `μ ^ d`, so `μ ^ d = 1`. A unitary matrix all of whose eigenvalues satisfy
   `μ ^ N = 1` satisfies this equation itself, so the generators have finite order dividing `N = m!`.
4. A group with elements `x i j` of size 3 of order dividing a prime power `n = p ^ e` is finite: the set of
   the elements `y a y⁻¹`, where `a` is a product of elements of one row and `y` is a product of
   elements of the corresponding column, is finite and closed under conjugation. For the conjugation of
   `x j i ^ a` by `x i j ^ r` there are two cases. If `u = 1 + r a` is prime to `p`, then
   `x i j ^ r x j i ^ a = x j i ^ a' h`, where `h` acts on the column and on the row with index `k` like a
   diagonal matrix; otherwise `a` is prime to `p`, and `x i j ^ r x j i ^ a = x i j ^ c h`, where `h` acts
   like an antidiagonal matrix. So the centre has finite index, and by Schur's theorem the commutator
   subgroup, which is the whole group, is finite.
5. For general `N` the group is a product of commuting subgroups that belong to the prime powers.
6. The elements `σ (x i 4)`, `σ (x i 5)` commute and have finite order, so they generate a finite group,
   which is normalized by the finite group of step 5. The image of `σ` is the product of both.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M1.FewUnitary

open scoped commutatorElement

/-! Part 1: the commutator relations of elementary matrices of size 3. -/

/-- Elements of a group that satisfy the commutator relations of the elementary matrices. -/
structure St {Q : Type} [Group Q] (x : Fin 3 → Fin 3 → Q) : Prop where
  one : ∀ i, x i i = 1
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (x i j) (x i k)
  col : ∀ i j k, i ≠ k → j ≠ k → i ≠ j → Commute (x i k) (x j k)
  rel : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → x i j * x j k = x i k * x j k * x i j

lemma pow_rel {Q : Type} [Group Q] {a b z : Q} (h : a * b = z * b * a) (hza : Commute z a)
    (hzb : Commute z b) (r s : ℤ) : a ^ r * b ^ s = z ^ (r * s) * b ^ s * a ^ r := by
  have h1 : SemiconjBy a b (z * b) := h
  have h2 : a * b ^ s = z ^ s * b ^ s * a := by
    have h1' := h1.zpow_right s
    rw [hzb.mul_zpow] at h1'
    exact h1'
  have h3 : SemiconjBy (b ^ s) a (z ^ (-s) * a) := by
    show b ^ s * a = z ^ (-s) * a * b ^ s
    rw [mul_assoc, h2, zpow_neg]
    group
  have h4 := h3.zpow_right r
  rw [(hza.zpow_left (-s)).mul_zpow] at h4
  have h5 : b ^ s * a ^ r = (z ^ (-s)) ^ r * a ^ r * b ^ s := h4
  rw [← zpow_mul] at h5
  rw [mul_assoc, h5, ← mul_assoc, ← mul_assoc, ← zpow_add,
    show r * s + -s * r = 0 by ring, zpow_zero, one_mul]

section
variable {Q : Type} [Group Q] {x : Fin 3 → Fin 3 → Q}

lemma St.prel (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : ℤ) :
    x i j ^ r * x j k ^ s = x i k ^ (r * s) * x j k ^ s * x i j ^ r :=
  pow_rel (hx.rel i j k hij hjk hik) (hx.row i k j hik hij hjk.symm)
    (hx.col i j k hik hjk hij) r s

lemma St.prow (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r s : ℤ) :
    x i j ^ r * x i k ^ s = x i k ^ s * x i j ^ r :=
  ((hx.row i j k hij hik hjk).zpow_left r).zpow_right s

lemma St.pcol (hx : St x) {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) (r s : ℤ) :
    x i k ^ r * x j k ^ s = x j k ^ s * x i k ^ r :=
  ((hx.col i j k hik hjk hij).zpow_left r).zpow_right s

/-- The product of two commuting powers. -/
def nf (P R : Q) (m n : ℤ) : Q := P ^ m * R ^ n

lemma nf_mul {P R : Q} (h : Commute P R) (m n m' n' : ℤ) :
    nf P R m n * nf P R m' n' = nf P R (m + m') (n + n') := by
  unfold nf
  rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (R ^ n),
    ((h.zpow_left m').zpow_right n).eq.symm]
  simp only [mul_assoc]

lemma nf_left (P R : Q) (m : ℤ) : nf P R m 0 = P ^ m := by
  rw [nf, zpow_zero, mul_one]

lemma nf_right (P R : Q) (n : ℤ) : nf P R 0 n = R ^ n := by
  rw [nf, zpow_zero, one_mul]

lemma nf_split (P R : Q) (m n : ℤ) : nf P R m n = nf P R m 0 * nf P R 0 n := by
  rw [nf_left, nf_right, nf]

/-- Conjugation. -/
def cj (g y : Q) : Q := g * y * g⁻¹

lemma cj_mul (g y z : Q) : cj g (y * z) = cj g y * cj g z := by
  unfold cj; group

lemma cj_cj (g h y : Q) : cj g (cj h y) = cj (g * h) y := by
  unfold cj; group

lemma cj_inv (g y : Q) : cj g y⁻¹ = (cj g y)⁻¹ := by
  unfold cj; group

lemma cj_eq {g y z : Q} (h : g * y = z * g) : cj g y = z := by
  unfold cj; rw [h, mul_inv_cancel_right]

/-- The action of the lower elementary element on a column. -/
lemma St.L1 (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a m n : ℤ) :
    cj (x j i ^ a) (nf (x i k) (x j k) m n) = nf (x i k) (x j k) m (n + a * m) := by
  refine cj_eq ?_
  unfold nf
  rw [← mul_assoc, hx.prel hij.symm hik hjk, mul_assoc _ _ (x j k ^ n),
    hx.prow hij.symm hjk hik a n, zpow_add, hx.pcol hjk hik hij.symm (a * m) m,
    ((Commute.refl (x j k)).zpow_zpow n (a * m)).eq]
  simp only [mul_assoc]

/-- The action of the upper elementary element on a column. -/
lemma St.L2 (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r m n : ℤ) :
    cj (x i j ^ r) (nf (x i k) (x j k) m n) = nf (x i k) (x j k) (m + r * n) n := by
  refine cj_eq ?_
  unfold nf
  rw [← mul_assoc, hx.prow hij hik hjk r m, mul_assoc, hx.prel hij hjk hik, zpow_add]
  simp only [mul_assoc]

/-- The action of the upper elementary element on a row. -/
lemma St.L3 (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r m n : ℤ) :
    cj (x i j ^ r) (nf (x k i) (x k j) m n) = nf (x k i) (x k j) m (n - m * r) := by
  refine cj_eq ?_
  unfold nf
  have h1 := hx.prel hik.symm hij hjk.symm m r
  have h2 : x i j ^ r * x k i ^ m = x k j ^ (-(m * r)) * x k i ^ m * x i j ^ r := by
    rw [mul_assoc, h1, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [← mul_assoc, h2, mul_assoc _ _ (x k j ^ n), hx.pcol hij hjk.symm hik r n,
    hx.prow hjk.symm hik.symm hij.symm (-(m * r)) m, sub_eq_add_neg, add_comm n, zpow_add]
  simp only [mul_assoc]

/-- The action of the lower elementary element on a row. -/
lemma St.L4 (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a m n : ℤ) :
    cj (x j i ^ a) (nf (x k i) (x k j) m n) = nf (x k i) (x k j) (m - n * a) n := by
  refine cj_eq ?_
  unfold nf
  have h1 := hx.prel hjk.symm hij.symm hik.symm n a
  have h2 : x j i ^ a * x k j ^ n = x k i ^ (-(n * a)) * x k j ^ n * x j i ^ a := by
    rw [mul_assoc, h1, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [← mul_assoc, hx.pcol hij.symm hik.symm hjk a m, mul_assoc, h2, sub_eq_add_neg, zpow_add]
  simp only [mul_assoc]

lemma St.comm_formula (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r s : ℤ) : x i k ^ (r * s) = x i j ^ r * x j k ^ s * (x i j ^ r)⁻¹ * (x j k ^ s)⁻¹ := by
  rw [hx.prel hij hjk hik]
  group

/-- If an element acts on a column and on a row like a diagonal or antidiagonal matrix, it acts
accordingly on the root element. -/
lemma St.act_root (hx : St x) {i j k i' j' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k) (hjk' : j' ≠ k) (g : Q) (α β : ℤ)
    (h1 : ∀ s : ℤ, cj g (x i k ^ s) = x i' k ^ (α * s))
    (h2 : ∀ s : ℤ, cj g (x k j ^ s) = x k j' ^ (β * s)) (s : ℤ) :
    cj g (x i j ^ s) = x i' j' ^ (α * β * s) := by
  have e : x i j ^ s = x i k ^ s * x k j ^ (1 : ℤ) * (x i k ^ s)⁻¹ * (x k j ^ (1 : ℤ))⁻¹ := by
    rw [← hx.comm_formula hik hjk.symm hij, mul_one]
  rw [e, cj_mul, cj_mul, cj_mul, cj_inv, cj_inv, h1, h2, ← hx.comm_formula hik' hjk'.symm hij']
  congr 1
  ring

end


open scoped commutatorElement

/-! Part 2: the group generated by elementary matrices of size 3 and of prime power order is finite. -/

section
variable {Q : Type} [Group Q] {x : Fin 3 → Fin 3 → Q}

/-- The conjugates of the elements of a row group by the elements of a column group. -/
def XX (x : Fin 3 → Fin 3 → Q) : Set Q :=
  {q | ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ a b s t : ℤ,
    q = cj (nf (x j i) (x k i) a b) (nf (x i j) (x i k) s t)}

lemma XX_finite {n : ℕ} (hn0 : 0 < n) (hn : ∀ i j, x i j ^ n = 1) : (XX x).Finite := by
  have hz : ∀ i j, (Set.range (fun r : ℤ => x i j ^ r)).Finite := by
    intro i j
    have h1 : (Subgroup.zpowers (x i j) : Set Q).Finite :=
      finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, hn i j⟩)
    refine h1.subset ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  have hsub : XX x ⊆ ⋃ i, ⋃ j, ⋃ k, Set.image2 cj
      (Set.image2 (fun u v => u * v) (Set.range (fun r : ℤ => x j i ^ r))
        (Set.range (fun r : ℤ => x k i ^ r)))
      (Set.image2 (fun u v => u * v) (Set.range (fun r : ℤ => x i j ^ r))
        (Set.range (fun r : ℤ => x i k ^ r))) := by
    rintro q ⟨i, j, k, -, -, -, a, b, s, t, rfl⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨k, ?_⟩⟩⟩
    exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, _, ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun k => ?_
  exact ((hz j i).image2 _ (hz k i)).image2 _ ((hz i j).image2 _ (hz i k))

lemma nf_swap {P R : Q} (h : Commute P R) (m n : ℤ) : nf P R m n = nf R P n m := by
  unfold nf
  exact ((h.zpow_left m).zpow_right n).eq

lemma cj_conj (g y z : Q) : cj g (cj y z) = cj (cj g y) (cj g z) := by
  unfold cj; group

lemma St.swap (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b s t : ℤ) : cj (nf (x j i) (x k i) a b) (nf (x i j) (x i k) s t) =
      cj (nf (x k i) (x j i) b a) (nf (x i k) (x i j) t s) := by
  rw [nf_swap (hx.col j k i hij.symm hik.symm hjk), nf_swap (hx.row i j k hij hik hjk)]

lemma St.c1 (i j k : Fin 3) (a b r : ℤ) (z : Q) :
    cj (x j i ^ r) (cj (nf (x j i) (x k i) a b) z) = cj (nf (x j i) (x k i) (r + a) b) z := by
  rw [cj_cj]
  unfold nf
  rw [← mul_assoc, ← zpow_add]

lemma St.c2 (hx : St x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b s t r : ℤ) :
    cj (x j k ^ r) (cj (nf (x j i) (x k i) a b) (nf (x i j) (x i k) s t)) =
      cj (nf (x j i) (x k i) (a + r * b) b) (nf (x i j) (x i k) s (t - s * r)) := by
  rw [cj_conj, hx.L2 hjk hij.symm hik.symm, hx.L3 hjk hij.symm hik.symm]

lemma pow_dvd_one {n : ℕ} (hn : ∀ i j, x i j ^ n = 1) (i j : Fin 3) {e : ℤ} (h : (n : ℤ) ∣ e) :
    x i j ^ e = 1 := by
  obtain ⟨w, rfl⟩ := h
  rw [zpow_mul, zpow_natCast, hn, one_zpow]

/-- The diagonal case. -/
lemma St.diag (hx : St x) {n : ℕ} (hn : ∀ i j, x i j ^ n = 1) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (r a a' : ℤ) (hd : (n : ℤ) ∣ a - a' * (1 + r * a)) (s t : ℤ) :
    cj (x j i ^ (-a') * (x i j ^ r * x j i ^ a)) (nf (x i j) (x i k) s t) =
      nf (x i j) (x i k) ((1 + r * a) * (1 + r * a) * s) ((1 + r * a) * t) := by
  have h1 : ∀ s : ℤ, cj (x j i ^ (-a') * (x i j ^ r * x j i ^ a)) (x i k ^ s) =
      x i k ^ ((1 + r * a) * s) := by
    intro s
    rw [← cj_cj, ← cj_cj, ← nf_left (x i k) (x j k) s, hx.L1 hij hik hjk, hx.L2 hij hik hjk,
      hx.L1 hij hik hjk]
    unfold nf
    rw [pow_dvd_one hn j k (e := 0 + a * s + -a' * (s + r * (0 + a * s))) ?_, mul_one]
    · congr 1; ring
    · have : 0 + a * s + -a' * (s + r * (0 + a * s)) = (a - a' * (1 + r * a)) * s := by ring
      rw [this]
      exact Dvd.dvd.mul_right hd s
  have h2 : ∀ s : ℤ, cj (x j i ^ (-a') * (x i j ^ r * x j i ^ a)) (x k j ^ s) =
      x k j ^ ((1 + r * a) * s) := by
    intro s
    rw [← cj_cj, ← cj_cj, ← nf_right (x k i) (x k j) s, hx.L4 hij hik hjk, hx.L3 hij hik hjk,
      hx.L4 hij hik hjk]
    unfold nf
    rw [pow_dvd_one hn k i (e := 0 - s * a - (s - (0 - s * a) * r) * -a') ?_, one_mul]
    · congr 1; ring
    · have : 0 - s * a - (s - (0 - s * a) * r) * -a' = (a - a' * (1 + r * a)) * (-s) := by ring
      rw [this]
      exact Dvd.dvd.mul_right hd (-s)
  unfold nf
  rw [cj_mul, hx.act_root hij hik hjk hij hik hjk _ _ _ h1 h2, h1]

/-- The antidiagonal case. -/
lemma St.anti (hx : St x) {n : ℕ} (hn : ∀ i j, x i j ^ n = 1) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (r a c : ℤ) (hd : (n : ℤ) ∣ 1 + r * a - c * a) (s t : ℤ) :
    cj (x i j ^ (-c) * (x i j ^ r * x j i ^ a)) (nf (x i j) (x i k) s t) =
      nf (x j i) (x j k) (a * -a * s) (a * t) := by
  have h1 : ∀ s : ℤ, cj (x i j ^ (-c) * (x i j ^ r * x j i ^ a)) (x i k ^ s) =
      x j k ^ (a * s) := by
    intro s
    rw [← cj_cj, ← cj_cj, ← nf_left (x i k) (x j k) s, hx.L1 hij hik hjk, hx.L2 hij hik hjk,
      hx.L2 hij hik hjk]
    unfold nf
    rw [pow_dvd_one hn i k (e := s + r * (0 + a * s) + -c * (0 + a * s)) ?_, one_mul]
    · congr 1; ring
    · have : s + r * (0 + a * s) + -c * (0 + a * s) = (1 + r * a - c * a) * s := by ring
      rw [this]
      exact Dvd.dvd.mul_right hd s
  have h2 : ∀ s : ℤ, cj (x i j ^ (-c) * (x i j ^ r * x j i ^ a)) (x k j ^ s) =
      x k i ^ (-a * s) := by
    intro s
    rw [← cj_cj, ← cj_cj, ← nf_right (x k i) (x k j) s, hx.L4 hij hik hjk, hx.L3 hij hik hjk,
      hx.L3 hij hik hjk]
    unfold nf
    rw [pow_dvd_one hn k j (e := s - (0 - s * a) * r - (0 - s * a) * -c) ?_, mul_one]
    · congr 1; ring
    · have : s - (0 - s * a) * r - (0 - s * a) * -c = (1 + r * a - c * a) * s := by ring
      rw [this]
      exact Dvd.dvd.mul_right hd s
  unfold nf
  rw [cj_mul, hx.act_root hij hik hjk hij.symm hjk hik _ _ _ h1 h2, h1]

/-- The main case of the closure under conjugation. -/
lemma St.c3 (hx : St x) {p e : ℕ} (hp : p.Prime) (hn : ∀ i j, x i j ^ (p ^ e) = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b s t r : ℤ) :
    cj (x i j ^ r) (cj (nf (x j i) (x k i) a b) (nf (x i j) (x i k) s t)) ∈ XX x := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have inv : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → ∃ v : ℤ, ((p ^ e : ℕ) : ℤ) ∣ 1 - v * u := by
    intro u hu
    have h1 : IsCoprime ((p : ℤ) ^ e) u := ((hP.coprime_iff_not_dvd).2 hu).pow_left
    obtain ⟨α, β, h⟩ := h1
    refine ⟨β, α, ?_⟩
    push_cast
    linear_combination -h
  have key : cj (x i j ^ r) (cj (nf (x j i) (x k i) a b) (nf (x i j) (x i k) s t)) =
      cj (x k j ^ (-(b * r))) (cj (x k i ^ b)
        (cj (x i j ^ r * x j i ^ a) (nf (x i j) (x i k) s t))) := by
    have h1 : nf (x j i) (x k i) a b = x k i ^ b * x j i ^ a := by
      rw [nf_swap (hx.col j k i hij.symm hik.symm hjk)]; rfl
    have h2 : cj (x i j ^ r) (x k i ^ b) = x k j ^ (-(b * r)) * x k i ^ b := by
      rw [← nf_left (x k i) (x k j) b, hx.L3 hij hik hjk,
        nf_swap (hx.row k i j hik.symm hjk.symm hij), nf_left]
      unfold nf
      rw [zero_sub]
    rw [h1, ← cj_cj, cj_conj (x i j ^ r) (x k i ^ b), h2, ← cj_cj, cj_cj (x i j ^ r)]
  rw [key]
  by_cases hu : (p : ℤ) ∣ 1 + r * a
  · have ha : ¬ (p : ℤ) ∣ a := by
      intro ha
      have : (p : ℤ) ∣ 1 := by
        have h2 := dvd_sub hu (Dvd.dvd.mul_left ha r)
        rwa [add_sub_cancel_right] at h2
      exact hP.not_dvd_one this
    obtain ⟨v, hv⟩ := inv a ha
    set c : ℤ := (1 + r * a) * v with hc
    have hd : ((p ^ e : ℕ) : ℤ) ∣ 1 + r * a - c * a := by
      have : 1 + r * a - c * a = (1 - v * a) * (1 + r * a) := by rw [hc]; ring
      rw [this]
      exact Dvd.dvd.mul_right hv _
    have h3 : cj (x i j ^ r * x j i ^ a) (nf (x i j) (x i k) s t) =
        cj (x i j ^ c) (nf (x j i) (x j k) (a * -a * s) (a * t)) := by
      rw [← hx.anti hn hij hik hjk r a c hd s t, cj_cj, ← mul_assoc, ← zpow_add, add_neg_cancel,
        zpow_zero, one_mul]
    rw [h3]
    have h4 : cj (x i j ^ c) (nf (x j i) (x j k) (a * -a * s) (a * t)) =
        cj (nf (x k j) (x i j) 0 c) (nf (x j k) (x j i) (a * t) (a * -a * s)) := by
      rw [nf_right, nf_swap (hx.row j i k hij.symm hjk hik)]
    rw [h4, hx.c2 hjk hij.symm hik.symm, St.c1]
    exact ⟨j, k, i, hjk, hij.symm, hik.symm, _, _, _, _, rfl⟩
  · obtain ⟨v, hv⟩ := inv _ hu
    set a' : ℤ := a * v with ha'
    have hd : ((p ^ e : ℕ) : ℤ) ∣ a - a' * (1 + r * a) := by
      have : a - a' * (1 + r * a) = (1 - v * (1 + r * a)) * a := by rw [ha']; ring
      rw [this]
      exact Dvd.dvd.mul_right hv _
    have h3 : cj (x i j ^ r * x j i ^ a) (nf (x i j) (x i k) s t) =
        cj (x j i ^ a') (nf (x i j) (x i k) ((1 + r * a) * (1 + r * a) * s) ((1 + r * a) * t)) := by
      rw [← hx.diag hn hij hik hjk r a a' hd s t, cj_cj, ← mul_assoc, ← zpow_add, add_neg_cancel,
        zpow_zero, one_mul]
    rw [h3]
    have h4 : cj (x j i ^ a') (nf (x i j) (x i k) ((1 + r * a) * (1 + r * a) * s)
        ((1 + r * a) * t)) = cj (nf (x k i) (x j i) 0 a')
          (nf (x i k) (x i j) ((1 + r * a) * t) ((1 + r * a) * (1 + r * a) * s)) := by
      rw [nf_right, nf_swap (hx.row i j k hij hik hjk)]
    rw [h4, St.c1, hx.c2 hik hij hjk.symm]
    exact ⟨i, k, j, hik, hij, hjk.symm, _, _, _, _, rfl⟩

lemma St.XX_cj (hx : St x) {p e : ℕ} (hp : p.Prime) (hn : ∀ i j, x i j ^ (p ^ e) = 1)
    (l m : Fin 3) (r : ℤ) {q : Q} (hq : q ∈ XX x) : cj (x l m ^ r) q ∈ XX x := by
  obtain ⟨i, j, k, hij, hik, hjk, a, b, s, t, rfl⟩ := hq
  have hcases : l = m ∨ (l = j ∧ m = i) ∨ (l = k ∧ m = i) ∨ (l = j ∧ m = k) ∨ (l = k ∧ m = j) ∨
      (l = i ∧ m = j) ∨ (l = i ∧ m = k) := by
    revert i j k l m
    decide
  rcases hcases with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · subst h
    rw [hx.one, one_zpow]
    refine ⟨i, j, k, hij, hik, hjk, a, b, s, t, ?_⟩
    unfold cj; group
  · rw [St.c1]
    exact ⟨_, _, _, hij, hik, hjk, _, _, _, _, rfl⟩
  · rw [hx.swap hij hik hjk, St.c1]
    exact ⟨_, _, _, hik, hij, hjk.symm, _, _, _, _, rfl⟩
  · rw [hx.c2 hij hik hjk]
    exact ⟨_, _, _, hij, hik, hjk, _, _, _, _, rfl⟩
  · rw [hx.swap hij hik hjk, hx.c2 hik hij hjk.symm]
    exact ⟨_, _, _, hik, hij, hjk.symm, _, _, _, _, rfl⟩
  · exact hx.c3 hp hn hij hik hjk a b s t r
  · rw [hx.swap hij hik hjk]
    exact hx.c3 hp hn hik hij hjk.symm b a t s r

lemma St.mem_XX (hx : St x) (i j : Fin 3) : x i j ∈ XX x := by
  by_cases hij : i = j
  · subst hij
    rw [hx.one]
    refine ⟨0, 1, 2, by decide, by decide, by decide, 0, 0, 0, 0, ?_⟩
    simp [cj, nf]
  · have hk : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k, hik, hjk⟩ := hk i j hij
    refine ⟨i, j, k, hij, hik, hjk, 0, 0, 1, 0, ?_⟩
    simp [cj, nf]

/-- The finiteness theorem for prime powers. -/
theorem St.finite_pp (hx : St x) {p e : ℕ} (hp : p.Prime) (hn : ∀ i j, x i j ^ (p ^ e) = 1)
    (hgen : Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) = ⊤) : Finite Q := by
  have hfin : (XX x).Finite := XX_finite (pow_pos hp.pos e) hn
  have hcl : ∀ g : Q, (∀ q ∈ XX x, cj g q ∈ XX x) ∧ (∀ q ∈ XX x, cj g⁻¹ q ∈ XX x) := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) := by
      rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · have := hx.XX_cj hp hn t.1 t.2 1 hq
        rwa [zpow_one] at this
      · have := hx.XX_cj hp hn t.1 t.2 (-1) hq
        rwa [zpow_neg_one] at this
    | one =>
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · simpa [cj] using hq
      · simpa [cj] using hq
    | mul y z _ _ hy hz =>
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rw [← cj_cj]; exact hy.1 _ (hz.1 q hq)
      · rw [mul_inv_rev, ← cj_cj]; exact hz.2 _ (hy.2 q hq)
    | inv y _ hy =>
      refine ⟨hy.2, ?_⟩
      rw [inv_inv]; exact hy.1
  have : Finite (XX x) := hfin.to_subtype
  let φ : Q → (XX x → XX x) := fun g q => ⟨cj g q.1, (hcl g).1 q.1 q.2⟩
  have hφ : ∀ g g' : Q, φ g = φ g' → ∀ h : Q, cj g h = cj g' h := by
    intro g g' hgg h
    have hg : h ∈ Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) := by
      rw [hgen]; exact Subgroup.mem_top h
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      exact congrArg Subtype.val (congrFun hgg ⟨x t.1 t.2, hx.mem_XX t.1 t.2⟩)
    | one => simp [cj]
    | mul y z _ _ hy hz => rw [cj_mul, cj_mul, hy, hz]
    | inv y _ hy => rw [cj_inv, cj_inv, hy]
  have hcomm : ∀ g g' h h' : Q, φ g = φ g' → φ h = φ h' → ⁅g, h⁆ = ⁅g', h'⁆ := by
    intro g g' h h' h1 h2
    have e1 : ⁅g, h⁆ = cj g h * h⁻¹ := by rw [commutatorElement_def]; rfl
    have e2 : ⁅g', h⁆ = cj g' h * h⁻¹ := by rw [commutatorElement_def]; rfl
    have e3 : ⁅g', h⁆ = g' * (cj h g'⁻¹) := by rw [commutatorElement_def]; unfold cj; group
    have e4 : ⁅g', h'⁆ = g' * (cj h' g'⁻¹) := by rw [commutatorElement_def]; unfold cj; group
    rw [e1, hφ g g' h1 h, ← e2, e3, hφ h h' h2, ← e4]
  have hcs : (commutatorSet Q).Finite := by
    let ψ : Q × Q → (XX x → XX x) × (XX x → XX x) := fun w => (φ w.1, φ w.2)
    refine (Set.finite_range fun z : (XX x → XX x) × (XX x → XX x) =>
      ⁅(Function.invFun ψ z).1, (Function.invFun ψ z).2⁆).subset ?_
    rintro _ ⟨g, h, rfl⟩
    refine ⟨ψ (g, h), ?_⟩
    have h1 : ψ (Function.invFun ψ (ψ (g, h))) = ψ (g, h) := Function.invFun_eq ⟨(g, h), rfl⟩
    exact hcomm _ _ _ _ (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  have : Finite (commutatorSet Q) := hcs.to_subtype
  have htop : commutator Q = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    show x i j ∈ commutator Q
    by_cases hij : i = j
    · subst hij
      rw [hx.one]
      exact Subgroup.one_mem _
    · have hk : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
      obtain ⟨k, hik, hjk⟩ := hk i j hij
      have h1 : x i j = ⁅x i k, x k j⁆ := by
        rw [commutatorElement_def, hx.rel i k j hik hjk.symm hij]
        group
      rw [h1, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hf : Finite (commutator Q) := inferInstance
  rw [htop] at hf
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

end


/-! Part 3: the group generated by elementary matrices of size 3 and of finite order is finite. -/

lemma St.zpow {G : Type} [Group G] {x : Fin 3 → Fin 3 → G} (hx : St x) {N : ℕ}
    (hn : ∀ i j, x i j ^ N = 1) {f : ℤ} (hf : (N : ℤ) ∣ f * f - f) :
    St fun i j => x i j ^ f where
  one i := by rw [hx.one, one_zpow]
  row i j k h1 h2 h3 := (hx.row i j k h1 h2 h3).zpow_zpow f f
  col i j k h1 h2 h3 := (hx.col i j k h1 h2 h3).zpow_zpow f f
  rel i j k h1 h2 h3 := by
    have h4 : x i k ^ (f * f) = x i k ^ f := by
      obtain ⟨w, hw⟩ := hf
      have : f * f = f + (N : ℤ) * w := by linear_combination hw
      rw [this, zpow_add, zpow_mul, zpow_natCast, hn, one_zpow, mul_one]
    rw [hx.prel h1 h2 h3, h4]

lemma St.comm_coprime {G : Type} [Group G] {x : Fin 3 → Fin 3 → G} (hx : St x) {N : ℕ}
    (hn : ∀ i j, x i j ^ N = 1) {e f : ℤ} (hf : (N : ℤ) ∣ f * f - f) (hef : (N : ℤ) ∣ e * f)
    (i j k l : Fin 3) : Commute (x i j ^ f) (x k l ^ e) := by
  have hone : ∀ i j, x i j ^ (e * f) = 1 := fun i j => pow_dvd_one hn i j hef
  by_cases hij : i = j
  · subst hij; rw [hx.one, one_zpow]; exact Commute.one_left _
  by_cases hkl : k = l
  · subst hkl; rw [hx.one, one_zpow]; exact Commute.one_right _
  have A : ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l → Commute (x i j ^ f) (x j l ^ e) := by
    intro i j l h1 h2 h3
    show _ * _ = _ * _
    rw [hx.prel h1 h2 h3, mul_comm f e, hone, one_mul]
  have B : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → Commute (x i j ^ f) (x k i ^ e) := by
    intro i j k h1 h2 h3
    show _ * _ = _ * _
    rw [hx.prel h2 h1 h3, hone, one_mul]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl; exact (Commute.refl _).zpow_zpow f e
    · exact (hx.row i j l hij hkl hjl).zpow_zpow f e
  by_cases hjl : j = l
  · subst hjl
    exact (hx.col i k j hij hkl hik).zpow_zpow f e
  by_cases hjk : j = k
  · subst hjk
    by_cases hil : i = l
    · subst hil
      have hm : ∀ i j : Fin 3, i ≠ j → ∃ m, i ≠ m ∧ j ≠ m := by decide
      obtain ⟨m, him, hjm⟩ := hm i j hij
      have h1 : x i j ^ f = x i j ^ (f * f) := by
        obtain ⟨w, hw⟩ := hf
        have : f * f = f + (N : ℤ) * w := by linear_combination hw
        rw [this, zpow_add, zpow_mul, zpow_natCast, hn, one_zpow, mul_one]
      rw [h1, hx.comm_formula him hjm.symm hij]
      have h2 : Commute (x i m ^ f) (x j i ^ e) := B i m j him (Ne.symm hij) hjm
      have h3 : Commute (x m j ^ f) (x j i ^ e) := A m j i hjm.symm hkl him.symm
      exact ((h2.mul_left h3).mul_left h2.inv_left).mul_left h3.inv_left
    · exact A i j l hij hkl hil
  · have key : ∀ i j k l : Fin 3, (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ j ≠ l ∧ j ≠ k) → l = i := by decide
    have hil : l = i := key i j k l ⟨hij, hkl, hik, hjl, hjk⟩
    subst hil
    exact B l j k hij (Ne.symm hik) (Ne.symm hjk)

/-- The group generated by elementary matrices of size 3 and of order dividing `N` is finite. -/
theorem St.finite_all : ∀ N : ℕ, 0 < N → ∀ (G : Type) [Group G] (x : Fin 3 → Fin 3 → G), St x →
    (∀ i j, x i j ^ N = 1) →
    ((Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) : Subgroup G) :
      Set G).Finite := by
  intro N
  induction N using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | prime_pow p e hp =>
    intro _ G _ x hx hn
    have hmem : ∀ i j, x i j ∈ Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) :=
      fun i j => Subgroup.subset_closure ⟨(i, j), rfl⟩
    let y : Fin 3 → Fin 3 → Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) :=
      fun i j => ⟨x i j, hmem i j⟩
    have hy : St y :=
      { one := fun i => Subtype.ext (hx.one i)
        row := fun i j k h1 h2 h3 => Subtype.ext (hx.row i j k h1 h2 h3)
        col := fun i j k h1 h2 h3 => Subtype.ext (hx.col i j k h1 h2 h3)
        rel := fun i j k h1 h2 h3 => Subtype.ext (hx.rel i j k h1 h2 h3) }
    have hgen : Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => y t.1 t.2) = ⊤ := by
      have h1 : (Set.range fun t : Fin 3 × Fin 3 => y t.1 t.2) =
          ((↑) : Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) → G) ⁻¹'
            (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) := by
        ext z
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩
      rw [h1]
      exact Subgroup.closure_closure_coe_preimage
    have hfin := hy.finite_pp hp (fun i j => Subtype.ext (hn i j)) hgen
    exact Set.toFinite _
  | coprime a b ha hb hab iha ihb =>
    intro _ G _ x hx hn
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hab
    set e : ℤ := α * a with he
    set f : ℤ := β * b with hf
    have hef1 : e + f = 1 := hαβ
    have hNf : ((a * b : ℕ) : ℤ) ∣ f * f - f := by
      refine ⟨-(α * β), ?_⟩
      have : f * f - f = -(e * f) := by linear_combination f * hef1
      rw [this, he, hf]; push_cast; ring
    have hNe : ((a * b : ℕ) : ℤ) ∣ e * e - e := by
      refine ⟨-(α * β), ?_⟩
      have : e * e - e = -(e * f) := by linear_combination e * hef1
      rw [this, he, hf]; push_cast; ring
    have hNef : ((a * b : ℕ) : ℤ) ∣ e * f := ⟨α * β, by rw [he, hf]; push_cast; ring⟩
    have hA := iha (by omega) G (fun i j => x i j ^ f) (hx.zpow hn hNf) (fun i j => by
      rw [← zpow_natCast, ← zpow_mul]
      exact pow_dvd_one hn i j ⟨β, by rw [hf]; push_cast; ring⟩)
    have hB := ihb (by omega) G (fun i j => x i j ^ e) (hx.zpow hn hNe) (fun i j => by
      rw [← zpow_natCast, ← zpow_mul]
      exact pow_dvd_one hn i j ⟨α, by rw [he]; push_cast; ring⟩)
    have hcomm : ∀ s ∈ Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2 ^ f),
        ∀ k l, Commute (x k l ^ e) s := by
      intro s hs k l
      induction hs using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨t, rfl⟩ := hy
        exact (hx.comm_coprime hn hNf hNef t.1 t.2 k l).symm
      | one => exact Commute.one_right _
      | mul y z _ _ hy hz => exact hy.mul_right hz
      | inv y _ hy => exact hy.inv_right
    refine (hA.image2 (fun u v => u * v) hB).subset ?_
    intro g hg
    have hg' : g ∈ Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => x t.1 t.2) := hg
    clear hg
    induction hg' using Subgroup.closure_induction_left with
    | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, mul_one 1⟩
    | mul_left y hy z _ hz =>
      obtain ⟨t, rfl⟩ := hy
      obtain ⟨s, hs, w, hw, rfl⟩ := hz
      refine ⟨x t.1 t.2 ^ f * s, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨t, rfl⟩) hs,
        x t.1 t.2 ^ e * w, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨t, rfl⟩) hw, ?_⟩
      have h1 := (hcomm s hs t.1 t.2).eq
      have h2 : x t.1 t.2 = x t.1 t.2 ^ f * x t.1 t.2 ^ e := by
        rw [← zpow_add, add_comm f e, hef1, zpow_one]
      calc x t.1 t.2 ^ f * s * (x t.1 t.2 ^ e * w)
          = x t.1 t.2 ^ f * (s * x t.1 t.2 ^ e) * w := by simp only [mul_assoc]
        _ = x t.1 t.2 ^ f * (x t.1 t.2 ^ e * s) * w := by rw [h1]
        _ = (x t.1 t.2 ^ f * x t.1 t.2 ^ e) * (s * w) := by simp only [mul_assoc]
        _ = x t.1 t.2 * (s * w) := by rw [← h2]
    | inv_mul_cancel y hy z _ hz =>
      obtain ⟨t, rfl⟩ := hy
      obtain ⟨s, hs, w, hw, rfl⟩ := hz
      refine ⟨(x t.1 t.2 ^ f)⁻¹ * s, Subgroup.mul_mem _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨t, rfl⟩)) hs, (x t.1 t.2 ^ e)⁻¹ * w, Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨t, rfl⟩)) hw, ?_⟩
      have h1 := (hcomm s hs t.1 t.2).inv_left.eq
      have h2 : (x t.1 t.2)⁻¹ = (x t.1 t.2 ^ f)⁻¹ * (x t.1 t.2 ^ e)⁻¹ := by
        rw [← mul_inv_rev, ← zpow_add, hef1, zpow_one]
      calc (x t.1 t.2 ^ f)⁻¹ * s * ((x t.1 t.2 ^ e)⁻¹ * w)
          = (x t.1 t.2 ^ f)⁻¹ * (s * (x t.1 t.2 ^ e)⁻¹) * w := by simp only [mul_assoc]
        _ = (x t.1 t.2 ^ f)⁻¹ * ((x t.1 t.2 ^ e)⁻¹ * s) * w := by rw [h1]
        _ = ((x t.1 t.2 ^ f)⁻¹ * (x t.1 t.2 ^ e)⁻¹) * (s * w) := by simp only [mul_assoc]
        _ = (x t.1 t.2)⁻¹ * (s * w) := by rw [← h2]


/-! Part 4: a central commutator of unitary matrices has finite order. -/

section
open scoped Matrix.Norms.L2Operator

/-- The linear map of a unitary matrix. -/
noncomputable def lin {m : ℕ} (g : Matrix.unitaryGroup (Fin m) ℂ) : Module.End ℂ (Fin m → ℂ) :=
  Matrix.toLin' (g : Matrix (Fin m) (Fin m) ℂ)

lemma lin_mul {m : ℕ} (g h : Matrix.unitaryGroup (Fin m) ℂ) : lin (g * h) = lin g * lin h :=
  Matrix.toLin'_mul _ _

lemma lin_one {m : ℕ} : lin (1 : Matrix.unitaryGroup (Fin m) ℂ) = 1 := Matrix.toLin'_one

lemma lin_mul_apply {m : ℕ} (g h : Matrix.unitaryGroup (Fin m) ℂ) (v : Fin m → ℂ) :
    lin (g * h) v = lin g (lin h v) := by
  rw [lin_mul]; rfl

lemma eig_pow {m : ℕ} {x y z : Matrix.unitaryGroup (Fin m) ℂ} (h : x * y = z * y * x)
    (hzx : Commute z x) (hzy : Commute z y) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (lin z) μ) : μ ^ m.factorial = 1 := by
  have inv : ∀ g : Matrix.unitaryGroup (Fin m) ℂ, Commute z g →
      ∀ v ∈ Module.End.eigenspace (lin z) μ, lin g v ∈ Module.End.eigenspace (lin z) μ := by
    intro g hg v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← lin_mul_apply, hg.eq, lin_mul_apply, hv, map_smul]
  let r : ∀ g : Matrix.unitaryGroup (Fin m) ℂ, Commute z g →
      (Module.End.eigenspace (lin z) μ →ₗ[ℂ] Module.End.eigenspace (lin z) μ) :=
    fun g hg => (lin g).restrict (inv g hg)
  have hdet : ∀ (g : Matrix.unitaryGroup (Fin m) ℂ) (hg : Commute z g),
      LinearMap.det (r g hg) ≠ 0 := by
    intro g hg h0
    have h2 : r g hg * r g⁻¹ hg.inv_right = 1 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      show lin g (lin g⁻¹ v.1) = v.1
      rw [← lin_mul_apply, mul_inv_cancel, lin_one]
      rfl
    have h3 := congrArg LinearMap.det h2
    rw [map_mul, h0, zero_mul, map_one] at h3
    exact zero_ne_one h3
  have hrel : r x hzx * r y hzy = μ • (r y hzy * r x hzx) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    show lin x (lin y v.1) = μ • lin y (lin x v.1)
    have h4 : lin y (lin x v.1) ∈ Module.End.eigenspace (lin z) μ :=
      inv y hzy _ (inv x hzx _ v.2)
    rw [← lin_mul_apply x y, h, mul_assoc, lin_mul_apply z, lin_mul_apply y]
    exact Module.End.mem_eigenspace_iff.1 h4
  have hd := congrArg LinearMap.det hrel
  rw [LinearMap.det_smul, map_mul, map_mul, mul_comm (LinearMap.det (r y hzy))] at hd
  have hne := mul_ne_zero (hdet x hzx) (hdet y hzy)
  have hpow : μ ^ Module.finrank ℂ (Module.End.eigenspace (lin z) μ) = 1 := by
    have h5 : (μ ^ Module.finrank ℂ (Module.End.eigenspace (lin z) μ) - 1) *
        (LinearMap.det (r x hzx) * LinearMap.det (r y hzy)) = 0 := by
      linear_combination -hd
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact sub_eq_zero.1 h6
    · exact absurd h6 hne
  have hpos : 1 ≤ Module.finrank ℂ (Module.End.eigenspace (lin z) μ) :=
    Submodule.one_le_finrank_iff.2 hμ
  have hle : Module.finrank ℂ (Module.End.eigenspace (lin z) μ) ≤ m := by
    have h7 := Submodule.finrank_le (Module.End.eigenspace (lin z) μ)
    rwa [Module.finrank_fin_fun] at h7
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos hle
  rw [hc, pow_mul, hpow, one_pow]

lemma unitary_fin {m : ℕ} {x y z : Matrix.unitaryGroup (Fin m) ℂ} (h : x * y = z * y * x)
    (hzx : Commute z x) (hzy : Commute z y) : z ^ m.factorial = 1 := by
  have hsp : spectrum ℂ ((z : Matrix (Fin m) (Fin m) ℂ) ^ m.factorial) ⊆ {1} := by
    rw [spectrum.map_pow_of_pos _ (Nat.factorial_pos m)]
    rintro _ ⟨μ, hμ, rfl⟩
    rw [← Matrix.spectrum_toLin'] at hμ
    exact eig_pow h hzx hzy (Module.End.hasEigenvalue_iff_mem_spectrum.2 hμ)
  have hnorm : IsStarNormal ((z : Matrix (Fin m) (Fin m) ℂ) ^ m.factorial) := by
    have h1 : IsStarNormal (((z ^ m.factorial : Matrix.unitaryGroup (Fin m) ℂ)) :
        Matrix (Fin m) (Fin m) ℂ) := inferInstance
    rwa [SubmonoidClass.coe_pow] at h1
  have hone := CFC.eq_one_of_spectrum_subset_one
    ((z : Matrix (Fin m) (Fin m) ℂ) ^ m.factorial) hsp hnorm
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact hone

end

/-- Finitely many commuting elements of finite order generate a finite group. -/
lemma finite_closure {G : Type} [Group G] {K : Set G} (hK : K.Finite) :
    (∀ a ∈ K, ∀ b ∈ K, Commute a b) → (∀ a ∈ K, IsOfFinOrder a) →
    ((Subgroup.closure K : Subgroup G) : Set G).Finite := by
  refine Set.Finite.induction_on (motive := fun K _ => (∀ a ∈ K, ∀ b ∈ K, Commute a b) →
    (∀ a ∈ K, IsOfFinOrder a) → ((Subgroup.closure K : Subgroup G) : Set G).Finite) K hK ?_ ?_
  · intro _ _
    rw [Subgroup.closure_empty]
    exact Set.finite_singleton 1
  · intro a K' _ _ ih hc ho
    have ih' := ih (fun u hu v hv => hc u (Set.mem_insert_of_mem a hu) v (Set.mem_insert_of_mem a hv))
      (fun u hu => ho u (Set.mem_insert_of_mem a hu))
    have hz : (Subgroup.zpowers a : Set G).Finite :=
      finite_zpowers.2 (ho a (Set.mem_insert a K'))
    refine (hz.image2 (fun u v => u * v) ih').subset ?_
    intro g hg
    have hg' : g ∈ Subgroup.closure (insert a K') := hg
    clear hg
    induction hg' using Subgroup.closure_induction_left with
    | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, mul_one 1⟩
    | mul_left y hy z _ hz =>
      obtain ⟨_, ⟨r, rfl⟩, v, hv, rfl⟩ := hz
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · exact ⟨y * y ^ r, Subgroup.mul_mem _ (Subgroup.mem_zpowers y) ⟨r, rfl⟩, v, hv,
          mul_assoc _ _ _⟩
      · have h1 : Commute (a ^ r) y := (hc a (Set.mem_insert a K') y hy).zpow_left r
        refine ⟨a ^ r, ⟨r, rfl⟩, y * v, Subgroup.mul_mem _ (Subgroup.subset_closure hy') hv, ?_⟩
        show a ^ r * (y * v) = y * (a ^ r * v)
        rw [← mul_assoc, h1.eq, mul_assoc]
    | inv_mul_cancel y hy z _ hz =>
      obtain ⟨_, ⟨r, rfl⟩, v, hv, rfl⟩ := hz
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · exact ⟨y⁻¹ * y ^ r, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers y))
          ⟨r, rfl⟩, v, hv, mul_assoc _ _ _⟩
      · have h1 : Commute (a ^ r) y⁻¹ := ((hc a (Set.mem_insert a K') y hy).zpow_left r).inv_right
        refine ⟨a ^ r, ⟨r, rfl⟩, y⁻¹ * v, Subgroup.mul_mem _ (Subgroup.inv_mem _
          (Subgroup.subset_closure hy')) hv, ?_⟩
        show a ^ r * (y⁻¹ * v) = y⁻¹ * (a ^ r * v)
        rw [← mul_assoc, h1.eq, mul_assoc]


/-! Part 5: the group. -/

/-- The positions of a matrix with 3 rows and 5 columns. -/
abbrev Gen : Type := Fin 3 × Fin 5

/-- The inclusion of the first three columns. -/
def em (i : Fin 3) : Fin 5 := Fin.castLE (by norm_num) i

/-- The relators. -/
def relator : Fin 3 ⊕ ((Fin 3 × Fin 3 × Fin 5) ⊕ (Gen × Gen)) → FreeGroup Gen
  | Sum.inl i => FreeGroup.of (i, em i)
  | Sum.inr (Sum.inl (i, j, k)) =>
    if i ≠ j ∧ em i ≠ k ∧ em j ≠ k then
      FreeGroup.of (i, em j) * FreeGroup.of (j, k) * (FreeGroup.of (i, em j))⁻¹ *
        (FreeGroup.of (j, k))⁻¹ * (FreeGroup.of (i, k))⁻¹
    else 1
  | Sum.inr (Sum.inr (a, b)) =>
    if em b.1 ≠ a.2 ∧ em a.1 ≠ b.2 then
      FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹
    else 1

/-- The group. -/
abbrev Γ : Type := PresentedGroup (Set.range relator)

/-- The generators. -/
def ge (a : Gen) : Γ := PresentedGroup.of a

lemma Γ_fp : Group.IsFinitelyPresented Γ := by
  have : Finite (Set.range relator) := (Set.finite_range relator).to_subtype
  infer_instance

lemma ge_one (i : Fin 3) : ge (i, em i) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range relator) ⟨Sum.inl i, rfl⟩
  exact h

lemma ge_rel (i j : Fin 3) (k : Fin 5) (hij : i ≠ j) (hik : em i ≠ k) (hjk : em j ≠ k) :
    ge (i, em j) * ge (j, k) = ge (i, k) * ge (j, k) * ge (i, em j) := by
  have h := PresentedGroup.one_of_mem (rels := Set.range relator)
    ⟨Sum.inr (Sum.inl (i, j, k)), rfl⟩
  have h2 : relator (Sum.inr (Sum.inl (i, j, k))) =
      FreeGroup.of (i, em j) * FreeGroup.of (j, k) * (FreeGroup.of (i, em j))⁻¹ *
        (FreeGroup.of (j, k))⁻¹ * (FreeGroup.of (i, k))⁻¹ := if_pos ⟨hij, hik, hjk⟩
  rw [h2, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv] at h
  have h3 : ge (i, em j) * ge (j, k) * (ge (i, em j))⁻¹ * (ge (j, k))⁻¹ * (ge (i, k))⁻¹ = 1 := h
  have h4 := mul_inv_eq_one.1 h3
  rw [← h4]
  group

lemma ge_comm (a b : Gen) (h1 : em b.1 ≠ a.2) (h2 : em a.1 ≠ b.2) : Commute (ge a) (ge b) := by
  have h := PresentedGroup.one_of_mem (rels := Set.range relator)
    ⟨Sum.inr (Sum.inr (a, b)), rfl⟩
  have h2 : relator (Sum.inr (Sum.inr (a, b))) =
      FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ :=
    if_pos ⟨h1, h2⟩
  rw [h2, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  have h3 : ge a * ge b * (ge a)⁻¹ * (ge b)⁻¹ = 1 := h
  show ge a * ge b = ge b * ge a
  have h4 := mul_inv_eq_one.1 h3
  rw [mul_inv_eq_iff_eq_mul] at h4
  exact h4

lemma ge_gen : Subgroup.closure (Set.range ge) = ⊤ := PresentedGroup.closure_range_of _

/-- An induction principle. -/
lemma ge_induction {p : Γ → Prop} (one : p 1) (mul_left : ∀ a g, p g → p (ge a * g))
    (inv_left : ∀ a g, p g → p ((ge a)⁻¹ * g)) (g : Γ) : p g := by
  have hg : g ∈ Subgroup.closure (Set.range ge) := by rw [ge_gen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left y hy z _ hz =>
    obtain ⟨a, rfl⟩ := hy
    exact mul_left a z hz
  | inv_mul_cancel y hy z _ hz =>
    obtain ⟨a, rfl⟩ := hy
    exact inv_left a z hz

lemma em_inj {i j : Fin 3} : em i = em j ↔ i = j := by
  revert i j; decide

/-! The unitary representations. -/

theorem unitary_finite (m : ℕ) (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ) :
    (Set.range σ).Finite := by
  have hN : 0 < m.factorial := Nat.factorial_pos m
  -- every generator has finite order
  have ho : ∀ a : Gen, σ (ge a) ^ m.factorial = 1 := by
    rintro ⟨i, k⟩
    by_cases hik : em i = k
    · subst hik
      rw [ge_one, map_one, one_pow]
    · have hj : ∀ (i : Fin 3) (k : Fin 5), em i ≠ k → ∃ j, i ≠ j ∧ em j ≠ k := by decide
      obtain ⟨j, hij, hjk⟩ := hj i k hik
      refine unitary_fin (x := σ (ge (i, em j))) (y := σ (ge (j, k))) ?_ ?_ ?_
      · rw [← map_mul, ge_rel i j k hij hik hjk, map_mul, map_mul]
      · exact (ge_comm (i, k) (i, em j) hik (fun h => hij (em_inj.1 h))).map σ
      · exact (ge_comm (i, k) (j, k) hjk hik).map σ
  -- the elementary part
  have hS : St fun i j => σ (ge (i, em j)) :=
    { one := fun i => by rw [ge_one, map_one]
      row := fun i j k hij hik hjk =>
        (ge_comm (i, em j) (i, em k) (fun h => hij (em_inj.1 h)) (fun h => hik (em_inj.1 h))).map σ
      col := fun i j k hik hjk hij =>
        (ge_comm (i, em k) (j, em k) (fun h => hjk (em_inj.1 h)) (fun h => hik (em_inj.1 h))).map σ
      rel := fun i j k hij hjk hik => by
        rw [← map_mul, ge_rel i j (em k) hij (fun h => hik (em_inj.1 h))
          (fun h => hjk (em_inj.1 h)), map_mul, map_mul] }
  have hSfin := St.finite_all m.factorial hN _ _ hS (fun i j => ho (i, em j))
  -- the translation part
  let K : Set (Matrix.unitaryGroup (Fin m) ℂ) :=
    Set.range fun t : Fin 3 × Bool => σ (ge (t.1, if t.2 then 3 else 4))
  have hcol : ∀ (i : Fin 3) (b : Bool), em i ≠ (if b then 3 else 4 : Fin 5) := by decide
  have hVfin : ((Subgroup.closure K : Subgroup _) : Set (Matrix.unitaryGroup (Fin m) ℂ)).Finite := by
    refine finite_closure (Set.finite_range _) ?_ ?_
    · rintro _ ⟨⟨i, b⟩, rfl⟩ _ ⟨⟨j, c⟩, rfl⟩
      exact (ge_comm _ _ (hcol j b) (hcol i c)).map σ
    · rintro _ ⟨t, rfl⟩
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨m.factorial, hN, ho _⟩
  -- the elementary part normalizes the translation part
  have hnorm : ∀ (i j : Fin 3), ∀ v ∈ Subgroup.closure K,
      σ (ge (i, em j)) * v * (σ (ge (i, em j)))⁻¹ ∈ Subgroup.closure K ∧
      (σ (ge (i, em j)))⁻¹ * v * σ (ge (i, em j)) ∈ Subgroup.closure K := by
    intro i j v hv
    induction hv using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨l, b⟩, rfl⟩ := hy
      have hmem : ∀ l, σ (ge (l, if b then 3 else 4)) ∈ Subgroup.closure K :=
        fun l => Subgroup.subset_closure ⟨(l, b), rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [ge_one, map_one]
        simpa using hmem l
      by_cases hjl : j = l
      · subst hjl
        have h1 := congrArg σ (ge_rel i j (if b then 3 else 4) hij (hcol i b) (hcol j b))
        rw [map_mul, map_mul, map_mul] at h1
        have hc : Commute (σ (ge (i, if b then 3 else 4))) (σ (ge (i, em j))) :=
          (ge_comm _ _ (hcol i b) (fun h => hij (em_inj.1 h))).map σ
        constructor
        · show σ (ge (i, em j)) * σ (ge (j, if b then 3 else 4)) * (σ (ge (i, em j)))⁻¹ ∈ _
          rw [h1, mul_inv_cancel_right]
          exact Subgroup.mul_mem _ (hmem i) (hmem j)
        · show (σ (ge (i, em j)))⁻¹ * σ (ge (j, if b then 3 else 4)) * σ (ge (i, em j)) ∈ _
          have h2 : (σ (ge (i, em j)))⁻¹ * σ (ge (j, if b then 3 else 4)) * σ (ge (i, em j)) =
              (σ (ge (i, if b then 3 else 4)))⁻¹ * σ (ge (j, if b then 3 else 4)) := by
            rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc.inv_left.eq, mul_assoc, h1,
              ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
          rw [h2]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem i)) (hmem j)
      · have hc : Commute (σ (ge (i, em j))) (σ (ge (l, if b then 3 else 4))) :=
          (ge_comm _ _ (fun h => hjl (em_inj.1 h).symm) (hcol i b)).map σ
        constructor
        · show σ (ge (i, em j)) * σ (ge (l, if b then 3 else 4)) * (σ (ge (i, em j)))⁻¹ ∈ _
          rw [hc.eq, mul_inv_cancel_right]
          exact hmem l
        · show (σ (ge (i, em j)))⁻¹ * σ (ge (l, if b then 3 else 4)) * σ (ge (i, em j)) ∈ _
          rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
          exact hmem l
    | one =>
      constructor
      · rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
      · rw [mul_one, inv_mul_cancel]; exact Subgroup.one_mem _
    | mul y z _ _ hy hz =>
      constructor
      · have := Subgroup.mul_mem _ hy.1 hz.1
        convert this using 1
        group
      · have := Subgroup.mul_mem _ hy.2 hz.2
        convert this using 1
        group
    | inv y _ hy =>
      constructor
      · have := Subgroup.inv_mem _ hy.1
        convert this using 1
        group
      · have := Subgroup.inv_mem _ hy.2
        convert this using 1
        group
  refine (hVfin.image2 (fun u v => u * v) hSfin).subset ?_
  rintro _ ⟨g, rfl⟩
  have hcase : ∀ a : Gen, (∃ i j, a = (i, em j)) ∨ (∃ (i : Fin 3) (b : Bool), a = (i, if b then 3 else 4)) := by
    decide
  refine ge_induction (p := fun g => σ g ∈ Set.image2 (fun u v => u * v)
    ((Subgroup.closure K : Subgroup _) : Set (Matrix.unitaryGroup (Fin m) ℂ))
    ((Subgroup.closure (Set.range fun t : Fin 3 × Fin 3 => σ (ge (t.1, em t.2))) : Subgroup _) :
      Set (Matrix.unitaryGroup (Fin m) ℂ))) ?_ ?_ ?_ g
  · exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by rw [map_one]; exact mul_one 1⟩
  · rintro a g ⟨v, hv, s, hs, hvs⟩
    rcases hcase a with ⟨i, j, rfl⟩ | ⟨i, b, rfl⟩
    · refine ⟨_, (hnorm i j v hv).1, σ (ge (i, em j)) * s, Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨(i, j), rfl⟩) hs, ?_⟩
      show σ (ge (i, em j)) * v * (σ (ge (i, em j)))⁻¹ * (σ (ge (i, em j)) * s) = _
      rw [map_mul, ← hvs]
      show _ = σ (ge (i, em j)) * (v * s)
      group
    · refine ⟨σ (ge (i, if b then 3 else 4)) * v, Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨(i, b), rfl⟩) hv, s, hs, ?_⟩
      show σ (ge (i, if b then 3 else 4)) * v * s = _
      rw [map_mul, ← hvs]
      exact mul_assoc _ _ _
  · rintro a g ⟨v, hv, s, hs, hvs⟩
    rcases hcase a with ⟨i, j, rfl⟩ | ⟨i, b, rfl⟩
    · refine ⟨_, (hnorm i j v hv).2, (σ (ge (i, em j)))⁻¹ * s, Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨(i, j), rfl⟩)) hs, ?_⟩
      show (σ (ge (i, em j)))⁻¹ * v * σ (ge (i, em j)) * ((σ (ge (i, em j)))⁻¹ * s) = _
      rw [map_mul, map_inv, ← hvs]
      show _ = (σ (ge (i, em j)))⁻¹ * (v * s)
      group
    · refine ⟨(σ (ge (i, if b then 3 else 4)))⁻¹ * v, Subgroup.mul_mem _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨(i, b), rfl⟩)) hv, s, hs, ?_⟩
      show (σ (ge (i, if b then 3 else 4)))⁻¹ * v * s = _
      rw [map_mul, map_inv, ← hvs]
      exact mul_assoc _ _ _


/-! Part 6: the deformation. -/

/-- Elementary matrices of size 4 (the identity if the two indices agree). -/
noncomputable def tv (p q : Fin 4) (c : ℂ) : GL (Fin 4) ℂ :=
  if h : p = q then 1 else
    ⟨Matrix.transvection p q c, Matrix.transvection p q (-c),
      by rw [Matrix.transvection_mul_transvection_same p q h, add_neg_cancel,
        Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same p q h, neg_add_cancel,
        Matrix.transvection_zero]⟩

lemma tv_self (p : Fin 4) (c : ℂ) : tv p p c = 1 := dif_pos rfl

lemma tv_val {p q : Fin 4} (h : p ≠ q) (c : ℂ) :
    (tv p q c : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.transvection p q c := by
  unfold tv
  rw [dif_neg h]

lemma tv_add {p q : Fin 4} (h : p ≠ q) (c d : ℂ) : tv p q c * tv p q d = tv p q (c + d) := by
  apply Units.ext
  rw [Units.val_mul, tv_val h, tv_val h, tv_val h, Matrix.transvection_mul_transvection_same p q h]

lemma tv_zero (p q : Fin 4) : tv p q 0 = 1 := by
  by_cases h : p = q
  · subst h; exact tv_self p 0
  · apply Units.ext
    rw [tv_val h, Matrix.transvection_zero]
    rfl

lemma tv_inv (p q : Fin 4) (c : ℂ) : (tv p q c)⁻¹ = tv p q (-c) := by
  by_cases h : p = q
  · subst h; rw [tv_self, tv_self, inv_one]
  · rw [inv_eq_iff_mul_eq_one, tv_add h, add_neg_cancel, tv_zero]

lemma tv_rel {p q s : Fin 4} (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s) (a b : ℂ) :
    tv p q a * tv q s b = tv p s (a * b) * tv q s b * tv p q a := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, tv_val hpq, tv_val hqs, tv_val hps]
  unfold Matrix.transvection
  have h1 : Matrix.single p q a * Matrix.single q s b = Matrix.single p s (a * b) :=
    Matrix.single_mul_single_same (i := p) (j := q) (k := s) (c := a) (d := b)
  have h2 : Matrix.single p s (a * b) * Matrix.single q s b = 0 :=
    Matrix.single_mul_single_of_ne (h := hqs.symm) ..
  have h3 : Matrix.single p s (a * b) * Matrix.single p q a = 0 :=
    Matrix.single_mul_single_of_ne (h := hps.symm) ..
  have h4 : Matrix.single q s b * Matrix.single p q a = 0 :=
    Matrix.single_mul_single_of_ne (h := hps.symm) ..
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1, h2, h3, h4,
    add_zero]
  abel

lemma tv_comm {p q r s : Fin 4} (hqr : q ≠ r) (hsp : s ≠ p) (a b : ℂ) :
    tv p q a * tv r s b = tv r s b * tv p q a := by
  by_cases hpq : p = q
  · subst hpq; rw [tv_self, one_mul, mul_one]
  by_cases hrs : r = s
  · subst hrs; rw [tv_self, one_mul, mul_one]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, tv_val hpq, tv_val hrs]
  unfold Matrix.transvection
  have h1 : Matrix.single p q a * Matrix.single r s b = 0 :=
    Matrix.single_mul_single_of_ne (h := hqr) ..
  have h2 : Matrix.single r s b * Matrix.single p q a = 0 :=
    Matrix.single_mul_single_of_ne (h := hsp) ..
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1, h2, add_zero]
  abel

lemma tv_pow {p q : Fin 4} (h : p ≠ q) (c : ℂ) (k : ℕ) : tv p q c ^ k = tv p q (k * c) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, tv_zero]
  | succ k ih =>
    rw [pow_succ, ih, tv_add h]
    congr 1
    push_cast; ring

lemma tv_entry (c : ℂ) : (tv 0 3 c : Matrix (Fin 4) (Fin 4) ℂ) 0 3 = c := by
  rw [tv_val (by decide)]
  simp [Matrix.transvection]

lemma tv_cont (p q : Fin 4) {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous fun t => (tv p q (c t) : Matrix (Fin 4) (Fin 4) ℂ) := by
  by_cases h : p = q
  · subst h
    simp only [tv_self]
    exact continuous_const
  · simp only [tv_val h]
    unfold Matrix.transvection
    refine continuous_const.add (continuous_matrix fun i j => ?_)
    by_cases hij : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := hij
      simpa using hc
    · have : (fun t => Matrix.single p q (c t) i j) = fun _ => (0 : ℂ) := by
        funext t
        exact Matrix.single_apply_of_ne _ _ _ _ _ hij
      rw [this]
      exact continuous_const

/-- The rows. -/
def em4 (i : Fin 3) : Fin 4 := Fin.castLE (by norm_num) i

/-- The last two columns are identified. -/
def col : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]

/-- The coefficients of the deformation. -/
noncomputable def co (t : ℝ) (k : Fin 5) : ℂ := if k = 4 then (t : ℂ) else 1

/-- The images of the generators. -/
noncomputable def fg (t : ℝ) (a : Gen) : GL (Fin 4) ℂ := tv (em4 a.1) (col a.2) (co t a.2)

lemma col_em (i : Fin 3) : col (em i) = em4 i := by
  revert i; decide

lemma em4_ne {i j : Fin 3} (h : i ≠ j) : em4 i ≠ em4 j := by
  revert i j; decide

lemma em4_ne_col {i : Fin 3} {k : Fin 5} (h : em i ≠ k) : em4 i ≠ col k := by
  revert i k; decide

lemma em_ne (i : Fin 3) : em i ≠ 4 := by
  revert i; decide

lemma co_em (t : ℝ) (i : Fin 3) : co t (em i) = 1 := if_neg (em_ne i)

lemma fg_rel (t : ℝ) (i j : Fin 3) (k : Fin 5) (hij : i ≠ j) (hik : em i ≠ k) (hjk : em j ≠ k) :
    fg t (i, em j) * fg t (j, k) = fg t (i, k) * fg t (j, k) * fg t (i, em j) := by
  show tv (em4 i) (col (em j)) (co t (em j)) * tv (em4 j) (col k) (co t k) =
    tv (em4 i) (col k) (co t k) * tv (em4 j) (col k) (co t k) *
      tv (em4 i) (col (em j)) (co t (em j))
  rw [col_em, co_em, tv_rel (em4_ne hij) (em4_ne_col hjk) (em4_ne_col hik), one_mul]

lemma fg_comm (t : ℝ) (a b : Gen) (h1 : em b.1 ≠ a.2) (h2 : em a.1 ≠ b.2) :
    fg t a * fg t b = fg t b * fg t a :=
  tv_comm (em4_ne_col h1).symm (em4_ne_col h2).symm _ _

/-- The family of representations. -/
noncomputable def rho (t : ℝ) : Γ →* GL (Fin 4) ℂ :=
  PresentedGroup.toGroup (f := fg t) (by
    rintro _ ⟨w, rfl⟩
    rcases w with i | ⟨i, j, k⟩ | ⟨a, b⟩
    · show FreeGroup.lift (fg t) (FreeGroup.of (i, em i)) = 1
      rw [FreeGroup.lift_apply_of]
      show tv (em4 i) (col (em i)) (co t (em i)) = 1
      rw [col_em, tv_self]
    · show FreeGroup.lift (fg t) (if i ≠ j ∧ em i ≠ k ∧ em j ≠ k then
        FreeGroup.of (i, em j) * FreeGroup.of (j, k) * (FreeGroup.of (i, em j))⁻¹ *
        (FreeGroup.of (j, k))⁻¹ * (FreeGroup.of (i, k))⁻¹ else 1) = 1
      split_ifs with h
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [fg_rel t i j k h.1 h.2.1 h.2.2]
        group
      · exact map_one _
    · show FreeGroup.lift (fg t) (if em b.1 ≠ a.2 ∧ em a.1 ≠ b.2 then
        FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ else 1) = 1
      split_ifs with h
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [fg_comm t a b h.1 h.2]
        group
      · exact map_one _)

lemma rho_ge (t : ℝ) (a : Gen) : rho t (ge a) = fg t a := PresentedGroup.toGroup.of _

lemma co_cont (k : Fin 5) : Continuous fun t : ℝ => co t k := by
  unfold co
  by_cases h : k = 4
  · simp only [h, if_true]
    exact Complex.continuous_ofReal
  · simp only [h, if_false]
    exact continuous_const

lemma rho_cont (g : Γ) : Continuous fun t : ℝ => (rho t g : Matrix (Fin 4) (Fin 4) ℂ) := by
  refine ge_induction (p := fun g => Continuous fun t : ℝ =>
    (rho t g : Matrix (Fin 4) (Fin 4) ℂ)) ?_ ?_ ?_ g
  · simp only [map_one]
    exact continuous_const
  · intro a g hg
    simp only [map_mul, rho_ge, Units.val_mul]
    exact (tv_cont _ _ (co_cont a.2)).matrix_mul hg
  · intro a g hg
    simp only [map_mul, map_inv, rho_ge, Units.val_mul, fg, tv_inv]
    exact (tv_cont _ _ (co_cont a.2).neg).matrix_mul hg

lemma Γ_infinite : Infinite Γ := by
  refine Infinite.of_injective (fun k : ℕ => ge (0, 3) ^ k) ?_
  intro k l hkl
  have h1 := congrArg (rho 0) hkl
  have h2 : ∀ k : ℕ, rho 0 (ge (0, 3) ^ k) = tv 0 3 (k * 1) := by
    intro k
    rw [map_pow, rho_ge]
    have : fg 0 (0, 3) = tv 0 3 1 := by
      show tv (em4 0) (col 3) (co 0 3) = tv 0 3 1
      have h3 : co 0 3 = 1 := if_neg (by decide)
      rw [h3]
      rfl
    rw [this, tv_pow (by decide)]
  have h4 : rho 0 (ge (0, 3) ^ k) = rho 0 (ge (0, 3) ^ l) := h1
  rw [h2, h2] at h4
  have h5 := congrArg (fun P : GL (Fin 4) ℂ => (P : Matrix (Fin 4) (Fin 4) ℂ) 0 3) h4
  simp only [tv_entry, mul_one] at h5
  exact_mod_cast h5

lemma rho_not_conj {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ P : GL (Fin 4) ℂ, ∀ g : Γ, rho t g = P * rho 0 g * P⁻¹ := by
  rintro ⟨P, hP⟩
  have h1 := hP (ge (0, 4))
  have h2 : ∀ t : ℝ, rho t (ge (0, 4)) = tv 0 3 t := by
    intro t
    rw [rho_ge]
    show tv (em4 0) (col 4) (co t 4) = tv 0 3 t
    have h3 : co t 4 = (t : ℂ) := if_pos rfl
    rw [h3]
    rfl
  rw [h2, h2, Complex.ofReal_zero, tv_zero, mul_one, mul_inv_cancel] at h1
  have h3 := congrArg (fun P : GL (Fin 4) ℂ => (P : Matrix (Fin 4) (Fin 4) ℂ) 0 3) h1
  simp only [tv_entry] at h3
  have h4 : (t : ℂ) = 0 := by
    rw [h3]
    simp
  exact ht (Complex.ofReal_eq_zero.1 h4)

end M1.FewUnitary

open M1.FewUnitary in
theorem OMA.solution : type_of% @OMA.S_mo_506981.main := by
  refine ⟨Γ, inferInstance, Γ_infinite, Γ_fp, ⟨4, rho 0, rho, rfl, rho_cont, ?_⟩, unitary_finite⟩
  intro ε hε
  refine ⟨ε / 2, ?_, rho_not_conj (by positivity)⟩
  rw [abs_of_pos (by positivity)]
  linarith
