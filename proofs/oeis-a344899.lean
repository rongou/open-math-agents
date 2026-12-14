import OMAStatements.S_oeis_a344899
import Mathlib

-- Problem: oeis-a344899: edges of the line arrangement of a regular odd n-gon
-- Credit: @neutroxium

namespace OMA.Proof_oeis_a344899

open Polynomial Complex ComplexConjugate
open OMA.S_oeis_a344899

theorem galois_sq {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : Odd n) (Q : ℤ[X])
    (h : aeval ζ Q = 0) : aeval (ζ ^ 2) Q = 0 := by
  have hpos : 0 < n := hn.pos
  have hd : minpoly ℤ ζ ∣ Q := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) h
  rw [hζ.minpoly_eq_pow_coprime (Nat.coprime_two_left.mpr hn)] at hd
  obtain ⟨R, rfl⟩ := hd
  simp [map_mul, minpoly.aeval]

theorem sq_pow (ζ : ℂ) (k : ℕ) : (ζ ^ 2) ^ k = (ζ ^ k) ^ 2 := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Heineken's argument: no three lines through six distinct odd-order roots of unity concur. -/
theorem heineken {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : Odd n)
    (a b c d e f : ℕ)
    (hab : ζ ^ a ≠ ζ ^ b) (hac : ζ ^ a ≠ ζ ^ c) (hae : ζ ^ a ≠ ζ ^ e) (haf : ζ ^ a ≠ ζ ^ f)
    (hbc : ζ ^ b ≠ ζ ^ c) (hbf : ζ ^ b ≠ ζ ^ f) (hde : ζ ^ d ≠ ζ ^ e)
    (z w : ℂ)
    (h1 : z + ζ ^ a * ζ ^ d * w = ζ ^ a + ζ ^ d)
    (h2 : z + ζ ^ b * ζ ^ e * w = ζ ^ b + ζ ^ e)
    (h3 : z + ζ ^ c * ζ ^ f * w = ζ ^ c + ζ ^ f) : False := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by have := hn.pos; omega)
  -- Step 0: the determinant condition
  have hX : (ζ ^ a - ζ ^ b) * (ζ ^ c - ζ ^ d) * (ζ ^ e - ζ ^ f) +
      (ζ ^ b - ζ ^ c) * (ζ ^ d - ζ ^ e) * (ζ ^ f - ζ ^ a) = 0 := by
    linear_combination (ζ ^ c * ζ ^ f - ζ ^ b * ζ ^ e) * h1 +
      (ζ ^ a * ζ ^ d - ζ ^ c * ζ ^ f) * h2 - (ζ ^ a * ζ ^ d - ζ ^ b * ζ ^ e) * h3
  -- Step 1: apply the Galois automorphism ζ ↦ ζ ^ 2
  have hX2 : ((ζ ^ a) ^ 2 - (ζ ^ b) ^ 2) * ((ζ ^ c) ^ 2 - (ζ ^ d) ^ 2) * ((ζ ^ e) ^ 2 - (ζ ^ f) ^ 2) +
      ((ζ ^ b) ^ 2 - (ζ ^ c) ^ 2) * ((ζ ^ d) ^ 2 - (ζ ^ e) ^ 2) * ((ζ ^ f) ^ 2 - (ζ ^ a) ^ 2) = 0 := by
    have := galois_sq hζ hn ((X ^ a - X ^ b) * (X ^ c - X ^ d) * (X ^ e - X ^ f) +
      (X ^ b - X ^ c) * (X ^ d - X ^ e) * (X ^ f - X ^ a)) (by simpa using hX)
    simpa [sq_pow] using this
  have hY : (ζ ^ b - ζ ^ c) * (ζ ^ d - ζ ^ e) * (ζ ^ f - ζ ^ a) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hde)) ?_
    exact sub_ne_zero.mpr (Ne.symm haf)
  have hXY' : (ζ ^ a + ζ ^ b) * (ζ ^ c + ζ ^ d) * (ζ ^ e + ζ ^ f) =
      (ζ ^ b + ζ ^ c) * (ζ ^ d + ζ ^ e) * (ζ ^ f + ζ ^ a) := by
    apply mul_left_cancel₀ hY
    linear_combination (ζ ^ a + ζ ^ b) * (ζ ^ c + ζ ^ d) * (ζ ^ e + ζ ^ f) * hX - hX2
  -- Step 2: the first derived relation
  have hP1 : (ζ ^ a - ζ ^ c) * (ζ ^ a * ζ ^ d - ζ ^ b * ζ ^ e) =
      (ζ ^ a - ζ ^ e) * (ζ ^ a * ζ ^ d - ζ ^ c * ζ ^ f) := by
    linear_combination (1 / 2 : ℂ) * hXY' - (1 / 2 : ℂ) * hX
  -- Step 3: apply the Galois automorphism again
  have hP2 : ((ζ ^ a) ^ 2 - (ζ ^ c) ^ 2) * ((ζ ^ a) ^ 2 * (ζ ^ d) ^ 2 - (ζ ^ b) ^ 2 * (ζ ^ e) ^ 2) =
      ((ζ ^ a) ^ 2 - (ζ ^ e) ^ 2) * ((ζ ^ a) ^ 2 * (ζ ^ d) ^ 2 - (ζ ^ c) ^ 2 * (ζ ^ f) ^ 2) := by
    have := galois_sq hζ hn ((X ^ a - X ^ c) * (X ^ a * X ^ d - X ^ b * X ^ e) -
      (X ^ a - X ^ e) * (X ^ a * X ^ d - X ^ c * X ^ f)) (by simpa [sub_eq_zero] using hP1)
    simpa [sq_pow, sub_eq_zero] using this
  have hc0 : ζ ^ c ≠ 0 := pow_ne_zero _ hζ0
  have he0 : ζ ^ e ≠ 0 := pow_ne_zero _ hζ0
  generalize ζ ^ a = A at *
  generalize ζ ^ b = B at *
  generalize ζ ^ c = C at *
  generalize ζ ^ d = D at *
  generalize ζ ^ e = E at *
  generalize ζ ^ f = F at *
  -- the lines through A, D and B, E are not parallel
  have hpar : A * D - B * E ≠ 0 := by
    intro hpar
    have hs : A + D = B + E := by linear_combination w * hpar - h1 + h2
    have : (A - B) * (A - E) = 0 := by linear_combination A * hs - hpar
    rcases mul_eq_zero.mp this with h | h
    · exact hab (sub_eq_zero.mp h)
    · exact hae (sub_eq_zero.mp h)
  have hM : (A - C) * (A * D - B * E) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hac) hpar
  have hQ : (A + C) * (A * D + B * E) = (A + E) * (A * D + C * F) := by
    apply mul_left_cancel₀ hM
    linear_combination hP2 - (A + E) * (A * D + C * F) * hP1
  have hBF : C * E * (B - F) = 0 := by linear_combination (1 / 2 : ℂ) * hQ + (1 / 2 : ℂ) * hP1
  rcases mul_eq_zero.mp hBF with h | h
  · exact (mul_ne_zero hc0 he0) h
  · exact hbf (sub_eq_zero.mp h)


/-! ### Vertices -/

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem vertex_eq (n : ℕ) (k : Fin n) : vertex n k = zeta n ^ (k : ℕ) := by
  rw [vertex, zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem zeta_prim {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem vertex_unit {n : ℕ} (k : Fin n) : conj (vertex n k) * vertex n k = 1 := by
  have hn : n ≠ 0 := by have := k.pos; omega
  have h1 : ‖zeta n‖ = 1 := (zeta_prim hn).norm'_eq_one hn
  have h2 : ‖vertex n k‖ = 1 := by rw [vertex_eq, norm_pow, h1, one_pow]
  rw [Complex.conj_mul', h2]
  simp

theorem vertex_ne_zero {n : ℕ} (k : Fin n) : vertex n k ≠ 0 := by
  intro h
  have := vertex_unit k
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem vertex_inj {n : ℕ} {i j : Fin n} (h : vertex n i = vertex n j) : i = j := by
  have hn : n ≠ 0 := by have := i.pos; omega
  rw [vertex_eq, vertex_eq] at h
  exact Fin.ext ((zeta_prim hn).pow_inj i.isLt j.isLt h)

theorem vertex_add {n : ℕ} (i j : Fin n) : vertex n (i + j) = vertex n i * vertex n j := by
  have hn : n ≠ 0 := by have := i.pos; omega
  rw [vertex_eq, vertex_eq, vertex_eq, ← pow_add, Fin.val_add]
  conv_rhs => rw [← Nat.mod_add_div ((i : ℕ) + j) n]
  rw [pow_add, pow_mul, (zeta_prim hn).pow_eq_one, one_pow, mul_one]

/-! ### Lines through two points of the unit circle -/

theorem line_eq {u v z : ℂ} (hu : conj u * u = 1) (hv : conj v * v = 1)
    (hz : z ∈ affineSpan ℝ {u, v}) : z + u * v * conj z = u + v := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_sub,
    Complex.ofReal_one, map_sub, map_one]
  linear_combination (1 - (r : ℂ)) * v * hu + (r : ℂ) * u * hv

theorem line_mem {u v z : ℂ} (hu : conj u * u = 1) (hv : conj v * v = 1) (huv : u ≠ v)
    (hz : z + u * v * conj z = u + v) : z ∈ affineSpan ℝ {u, v} := by
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hcvu : conj v - conj u ≠ 0 := by
    intro h
    apply hvu
    have := congrArg conj h
    simpa using this
  set t := (z - u) / (v - u) with ht
  have hconj : conj t = t := by
    rw [ht, map_div₀, map_sub, map_sub, div_eq_div_iff hcvu hvu]
    have e1 : u * v * (conj z - conj u) = u - z := by linear_combination hz - v * hu
    have e2 : u * v * (conj v - conj u) = u - v := by linear_combination u * hv - v * hu
    have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
    apply mul_left_cancel₀ huv0
    linear_combination (v - u) * e1 - (z - u) * e2
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨t.re, ?_⟩
  rw [AffineMap.lineMap_apply_module', Complex.real_smul, Complex.conj_eq_iff_re.mp hconj, ht]
  field_simp
  ring

theorem on_circle_of_line {u v w : ℂ} (hu : conj u * u = 1) (hv : conj v * v = 1)
    (hw : conj w * w = 1) (h : w ∈ affineSpan ℝ {u, v}) : w = u ∨ w = v := by
  have e := line_eq hu hv h
  have : (w - u) * (w - v) = 0 := by linear_combination w * e - u * v * hw
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Pairs `(i, j)` with `i < j` from a finite set of indices. -/
def pairs {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s ×ˢ s).filter (fun y => y.1 < y.2)

theorem mem_pairs {n : ℕ} {s : Finset (Fin n)} {y : Fin n × Fin n} :
    y ∈ pairs s ↔ y.1 ∈ s ∧ y.2 ∈ s ∧ y.1 < y.2 := by
  simp [pairs, and_assoc]

theorem two_mul_card_pairs {n : ℕ} (s : Finset (Fin n)) :
    2 * (pairs s).card = s.card * s.card - s.card := by
  rw [← Finset.offDiag_card]
  have h1 : s.offDiag.filter (fun y => y.1 < y.2) = pairs s := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_offDiag, mem_pairs]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, ne_of_lt h3⟩, h3⟩
  have h2 : s.offDiag.filter (fun y => ¬ y.1 < y.2) = (pairs s).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image, mem_pairs, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨b, a, ⟨h2, h1, lt_of_le_of_ne (not_lt.mp h4) (Ne.symm h3)⟩, rfl, rfl⟩
    · rintro ⟨c, d, ⟨h1, h2, h3⟩, rfl, rfl⟩
      exact ⟨⟨h2, h1, ne_of_gt h3⟩, not_lt.mpr (le_of_lt h3)⟩
  rw [← Finset.card_filter_add_card_filter_not (s := s.offDiag)
    (fun y : Fin n × Fin n => y.1 < y.2), h1, h2,
    Finset.card_image_of_injective _ Prod.swap_injective]
  ring

/-- For odd `n`, each residue class of `i + j` contains `(n - 1) / 2` pairs. -/
theorem card_sum_class {n : ℕ} (hn : Odd n) (s : Fin n) :
    2 * ((pairs (Finset.univ : Finset (Fin n))).filter (fun y => y.1 + y.2 = s)).card + 1 = n := by
  have : NeZero n := ⟨by have := hn.pos; omega⟩
  have hdbl : Function.Injective (fun k : Fin n => k + k) := by
    intro k m h
    simp only at h
    have h' := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add] at h'
    have hm : 2 * (k : ℕ) ≡ 2 * (m : ℕ) [MOD n] := by
      unfold Nat.ModEq; rw [two_mul, two_mul]; exact h'
    have hc : Nat.Coprime n 2 := (Nat.coprime_two_left.mpr hn).symm
    have := Nat.ModEq.cancel_left_of_coprime hc hm
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this k.isLt m.isLt)
  obtain ⟨k0, hk0⟩ := (Finite.injective_iff_surjective.mp hdbl) s
  simp only at hk0
  set K := (pairs (Finset.univ : Finset (Fin n))).filter (fun y => y.1 + y.2 = s)
  set A := (Finset.univ : Finset (Fin n)).filter (fun k => k < s - k)
  set B := (Finset.univ : Finset (Fin n)).filter (fun k => s - k < k)
  have hKA : K.card = A.card := by
    apply Finset.card_nbij' Prod.fst (fun k => (k, s - k))
    · intro y hy
      simp only [K, Finset.mem_coe, Finset.mem_filter, mem_pairs] at hy
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hy.2, add_sub_cancel_left]
      exact hy.1.2.2
    · intro k hk
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [K, Finset.mem_coe, Finset.mem_filter, mem_pairs, Finset.mem_univ, true_and]
      exact ⟨hk, add_sub_cancel k s⟩
    · intro y hy
      simp only [K, Finset.mem_coe, Finset.mem_filter, mem_pairs] at hy
      ext
      · rfl
      · simp only
        rw [← hy.2, add_sub_cancel_left]
    · intro k _
      rfl
  have hAB : A.card = B.card := by
    apply Finset.card_nbij' (fun k => s - k) (fun k => s - k)
    · intro k hk
      simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [sub_sub_cancel]
      exact hk
    · intro k hk
      simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [sub_sub_cancel]
      exact hk
    · intro k _
      simp
    · intro k _
      simp
  have hnB : (Finset.univ : Finset (Fin n)).filter (fun k => ¬ k < s - k) = insert k0 B := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B, not_lt]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inr h
      · left
        apply hdbl
        simp only
        rw [hk0]
        nth_rewrite 2 [← h]
        exact add_sub_cancel k s
    · rintro (rfl | h)
      · rw [← hk0, add_sub_cancel_right]
      · exact le_of_lt h
  have hk0B : k0 ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hk0, add_sub_cancel_right]
    exact lt_irrefl _
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun k : Fin n => k < s - k)
  rw [hnB, Finset.card_insert_of_notMem hk0B, Finset.card_univ, Fintype.card_fin] at htot
  change A.card + (B.card + 1) = n at htot
  omega


/-! ### The lines of the arrangement -/

/-- The line through the vertices `x.1` and `x.2`. -/
noncomputable def L (n : ℕ) (x : Fin n × Fin n) : AffineSubspace ℝ ℂ :=
  affineSpan ℝ {vertex n x.1, vertex n x.2}

noncomputable def pr (n : ℕ) (x : Fin n × Fin n) : ℂ := vertex n x.1 * vertex n x.2

noncomputable def sm (n : ℕ) (x : Fin n × Fin n) : ℂ := vertex n x.1 + vertex n x.2

/-- Index set of the lines: pairs `i < j`. -/
def P (n : ℕ) : Finset (Fin n × Fin n) := pairs Finset.univ

theorem mem_P {n : ℕ} {x : Fin n × Fin n} : x ∈ P n ↔ x.1 < x.2 := by
  simp [P, mem_pairs]

theorem ne_of_P {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) : x.1 ≠ x.2 :=
  ne_of_lt (mem_P.mp hx)

theorem vne_of_P {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) : vertex n x.1 ≠ vertex n x.2 :=
  fun h => ne_of_P hx (vertex_inj h)

theorem mem_L {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) {z : ℂ} :
    z ∈ L n x ↔ z + pr n x * conj z = sm n x :=
  ⟨line_eq (vertex_unit _) (vertex_unit _), line_mem (vertex_unit _) (vertex_unit _) (vne_of_P hx)⟩

theorem left_mem_L {n : ℕ} (x : Fin n × Fin n) : vertex n x.1 ∈ L n x :=
  left_mem_affineSpan_pair _ _ _

theorem right_mem_L {n : ℕ} (x : Fin n × Fin n) : vertex n x.2 ∈ L n x :=
  right_mem_affineSpan_pair _ _ _

theorem vertex_mem_L {n : ℕ} {x : Fin n × Fin n} {k : Fin n} (h : vertex n k ∈ L n x) :
    k = x.1 ∨ k = x.2 := by
  rcases on_circle_of_line (vertex_unit _) (vertex_unit _) (vertex_unit k) h with h | h
  · exact Or.inl (vertex_inj h)
  · exact Or.inr (vertex_inj h)

theorem pair_eq {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ P n)
    (h1 : x.1 = y.1 ∨ x.1 = y.2) (h2 : x.2 = y.1 ∨ x.2 = y.2) : x = y := by
  have hx' := mem_P.mp hx
  have hy' := mem_P.mp hy
  rw [Fin.lt_def] at hx' hy'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [Fin.ext_iff] at h1 h2
  all_goals first
    | omega
    | exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem L_inj {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ P n) (h : L n x = L n y) :
    x = y := by
  have h1 := left_mem_L x
  have h2 := right_mem_L x
  rw [h] at h1 h2
  exact pair_eq hx hy (vertex_mem_L h1) (vertex_mem_L h2)

theorem mem_lines {n : ℕ} {M : AffineSubspace ℝ ℂ} : M ∈ lines n ↔ ∃ x ∈ P n, M = L n x := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j), mem_P.mpr h, rfl⟩
    · refine ⟨(j, i), mem_P.mpr h, ?_⟩
      simp only [L]
      rw [Set.pair_comm]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, x.2, ne_of_P hx, rfl⟩

theorem pr_ne {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ P n) (hxy : x ≠ y) {z : ℂ}
    (h1 : z ∈ L n x) (h2 : z ∈ L n y) : pr n x ≠ pr n y := by
  intro hp
  rw [mem_L hx] at h1
  rw [mem_L hy] at h2
  have hs : sm n x = sm n y := by rw [← h1, ← h2, hp]
  simp only [pr, sm] at hp hs
  have k1 : (vertex n x.1 - vertex n y.1) * (vertex n x.1 - vertex n y.2) = 0 := by
    linear_combination vertex n x.1 * hs - hp
  have k2 : (vertex n x.2 - vertex n y.1) * (vertex n x.2 - vertex n y.2) = 0 := by
    linear_combination vertex n x.2 * hs - hp
  apply hxy
  apply pair_eq hx hy
  · rcases mul_eq_zero.mp k1 with h | h
    · exact Or.inl (vertex_inj (sub_eq_zero.mp h))
    · exact Or.inr (vertex_inj (sub_eq_zero.mp h))
  · rcases mul_eq_zero.mp k2 with h | h
    · exact Or.inl (vertex_inj (sub_eq_zero.mp h))
    · exact Or.inr (vertex_inj (sub_eq_zero.mp h))

theorem inter_unique {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ P n) (hxy : x ≠ y)
    {z z' : ℂ} (h1 : z ∈ L n x) (h2 : z ∈ L n y) (h1' : z' ∈ L n x) (h2' : z' ∈ L n y) :
    z = z' := by
  have hp := sub_ne_zero.mpr (pr_ne hx hy hxy h1 h2)
  rw [mem_L hx] at h1 h1'
  rw [mem_L hy] at h2 h2'
  have : conj z = conj z' := by
    apply mul_left_cancel₀ hp
    linear_combination h1 - h2 - h1' + h2'
  simpa using congrArg conj this

theorem pr_eq_iff {n : ℕ} (x y : Fin n × Fin n) : pr n x = pr n y ↔ x.1 + x.2 = y.1 + y.2 := by
  simp only [pr, ← vertex_add]
  exact ⟨vertex_inj, fun h => by rw [h]⟩

/-! ### Intersection points -/

theorem inter_alg (s p s' p' : ℂ) (hp : conj p * p = 1) (hp' : conj p' * p' = 1)
    (hs : conj s * p = s) (hs' : conj s' * p' = s') (hne : p ≠ p') :
    conj (s - p * ((s - s') / (p - p'))) = (s - s') / (p - p') := by
  have hpp : p - p' ≠ 0 := sub_ne_zero.mpr hne
  have hc : conj p - conj p' ≠ 0 := by
    intro h
    apply hpp
    simpa using congrArg conj h
  suffices h : s - p * ((s - s') / (p - p')) = conj ((s - s') / (p - p')) by
    rw [h, Complex.conj_conj]
  rw [map_div₀, map_sub, map_sub, eq_div_iff hc]
  field_simp
  linear_combination s' * hp + s * hp' + p' * (conj p * hs - conj s * hp) +
    p * (conj p' * hs' - conj s' * hp') - hs - hs'

/-- The intersection point of two non-parallel lines. -/
noncomputable def X (n : ℕ) (x y : Fin n × Fin n) : ℂ :=
  sm n x - pr n x * ((sm n x - sm n y) / (pr n x - pr n y))

theorem pr_unit {n : ℕ} (x : Fin n × Fin n) : conj (pr n x) * pr n x = 1 := by
  simp only [pr, map_mul]
  linear_combination (conj (vertex n x.2) * vertex n x.2) * vertex_unit x.1 + vertex_unit x.2

theorem sm_conj {n : ℕ} (x : Fin n × Fin n) : conj (sm n x) * pr n x = sm n x := by
  simp only [pr, sm, map_add]
  linear_combination vertex n x.2 * vertex_unit x.1 + vertex n x.1 * vertex_unit x.2

theorem X_mem {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ P n)
    (hne : pr n x ≠ pr n y) : X n x y ∈ L n x ∧ X n x y ∈ L n y := by
  have hc := inter_alg (sm n x) (pr n x) (sm n y) (pr n y) (pr_unit x) (pr_unit y) (sm_conj x)
    (sm_conj y) hne
  have hpp : pr n x - pr n y ≠ 0 := sub_ne_zero.mpr hne
  rw [mem_L hx, mem_L hy, X, hc]
  constructor
  · ring
  · field_simp
    ring


/-! ### No three lines through a non-vertex point (Part 2) -/

theorem disj {n : ℕ} {p q : Fin n × Fin n} (hp : p ∈ P n) (hq : q ∈ P n) (hpq : p ≠ q) {z : ℂ}
    (h1 : z ∈ L n p) (h2 : z ∈ L n q) (hnv : ∀ k, z ≠ vertex n k) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hnv p.1 (inter_unique hp hq hpq h1 h2 (left_mem_L p) (h ▸ left_mem_L q))
  · exact hnv p.1 (inter_unique hp hq hpq h1 h2 (left_mem_L p) (h ▸ right_mem_L q))
  · exact hnv p.2 (inter_unique hp hq hpq h1 h2 (right_mem_L p) (h ▸ left_mem_L q))
  · exact hnv p.2 (inter_unique hp hq hpq h1 h2 (right_mem_L p) (h ▸ right_mem_L q))

theorem no_triple_concurrency_odd {n : ℕ} (hn : Odd n) {x y y' : Fin n × Fin n} (hx : x ∈ P n)
    (hy : y ∈ P n) (hy' : y' ∈ P n) (hxy : x ≠ y) (hxy' : x ≠ y') (hyy' : y ≠ y') {z : ℂ}
    (h1 : z ∈ L n x) (h2 : z ∈ L n y) (h3 : z ∈ L n y') (hnv : ∀ k, z ≠ vertex n k) : False := by
  have d1 := disj hx hy hxy h1 h2 hnv
  have d2 := disj hx hy' hxy' h1 h3 hnv
  have d3 := disj hy hy' hyy' h2 h3 hnv
  have e1 := (mem_L hx).mp h1
  have e2 := (mem_L hy).mp h2
  have e3 := (mem_L hy').mp h3
  simp only [pr, sm, vertex_eq] at e1 e2 e3
  have hvne : ∀ {i j : Fin n}, i ≠ j → zeta n ^ (i : ℕ) ≠ zeta n ^ (j : ℕ) := fun h e =>
    h (vertex_inj (by rw [vertex_eq, vertex_eq]; exact e))
  have hn0 : n ≠ 0 := by have := hn.pos; omega
  exact heineken (zeta_prim hn0) hn x.1 y.1 y'.1 x.2 y.2 y'.2 (hvne d1.1) (hvne d2.1)
    (hvne d1.2.1) (hvne d2.2.1) (hvne d3.1) (hvne d3.2.1) (hvne d1.2.2.2) z (conj z) e1 e2 e3

/-! ### The nodes on a line -/

/-- The lines crossing the line `x` away from the vertices. -/
def Cr (n : ℕ) (x : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  (pairs (Finset.univ \ {x.1, x.2})).filter (fun y => y.1 + y.2 ≠ x.1 + x.2)

theorem mem_Cr {n : ℕ} {x y : Fin n × Fin n} : y ∈ Cr n x ↔
    y ∈ P n ∧ y.1 ≠ x.1 ∧ y.1 ≠ x.2 ∧ y.2 ≠ x.1 ∧ y.2 ≠ x.2 ∧ y.1 + y.2 ≠ x.1 + x.2 := by
  simp only [Cr, Finset.mem_filter, mem_pairs, mem_P, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
  tauto

theorem Cr_pr {n : ℕ} {x y : Fin n × Fin n} (hy : y ∈ Cr n x) : pr n x ≠ pr n y := by
  rw [Ne, pr_eq_iff]
  exact fun h => (mem_Cr.mp hy).2.2.2.2.2 h.symm

theorem Cr_ne {n : ℕ} {x y : Fin n × Fin n} (hy : y ∈ Cr n x) : x ≠ y := by
  rintro rfl
  exact Cr_pr hy rfl

theorem X_not_vertex {n : ℕ} {x y : Fin n × Fin n} (hx : x ∈ P n) (hy : y ∈ Cr n x) (k : Fin n) :
    X n x y ≠ vertex n k := by
  intro h
  obtain ⟨hyP, a1, a2, a3, a4, -⟩ := mem_Cr.mp hy
  have hm := X_mem hx hyP (Cr_pr hy)
  rw [h] at hm
  rcases vertex_mem_L hm.1 with rfl | rfl <;> rcases vertex_mem_L hm.2 with h' | h'
  all_goals first
    | exact a1 h'.symm
    | exact a2 h'.symm
    | exact a3 h'.symm
    | exact a4 h'.symm

open Classical in
/-- The nodes on the line `x`. -/
noncomputable def NF (n : ℕ) (x : Fin n × Fin n) : Finset ℂ :=
  insert (vertex n x.1) (insert (vertex n x.2) ((Cr n x).image (X n x)))

theorem node_iff {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) {z : ℂ} :
    (z ∈ nodes n ∧ z ∈ L n x) ↔ z ∈ NF n x := by
  constructor
  · rintro ⟨hz, hzL⟩
    by_cases hv : ∃ k, z = vertex n k
    · obtain ⟨k, rfl⟩ := hv
      rcases vertex_mem_L hzL with rfl | rfl <;> simp [NF]
    · push Not at hv
      have key : ∀ y ∈ P n, x ≠ y → z ∈ L n y → z ∈ NF n x := by
        intro y hy hxy hzy
        have d := disj hx hy hxy hzL hzy hv
        have hpr := pr_ne hx hy hxy hzL hzy
        have hyC : y ∈ Cr n x := by
          refine mem_Cr.mpr ⟨hy, fun h => d.1 h.symm, fun h => d.2.2.1 h.symm,
            fun h => d.2.1 h.symm, fun h => d.2.2.2 h.symm, fun h => hpr ((pr_eq_iff x y).mpr h.symm)⟩
        have hzX : z = X n x y :=
          inter_unique hx hy hxy hzL hzy (X_mem hx hy hpr).1 (X_mem hx hy hpr).2
        rw [hzX]
        unfold NF
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hyC))
      rcases hz with ⟨k, hk⟩ | ⟨L1, hL1, L2, hL2, hne, hz1, hz2⟩
      · exact absurd hk.symm (hv k)
      · obtain ⟨y1, hy1, rfl⟩ := mem_lines.mp hL1
        obtain ⟨y2, hy2, rfl⟩ := mem_lines.mp hL2
        have hy12 : y1 ≠ y2 := by rintro rfl; exact hne rfl
        by_cases h1 : x = y1
        · subst h1
          exact key y2 hy2 hy12 hz2
        · by_cases h2 : x = y2
          · subst h2
            exact key y1 hy1 h1 hz1
          · exact (no_triple_concurrency_odd hn hx hy1 hy2 h1 h2 hy12 hzL hz1 hz2 hv).elim
  · intro hz
    unfold NF at hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨y, hy, rfl⟩
    · exact ⟨Or.inl ⟨x.1, rfl⟩, left_mem_L x⟩
    · exact ⟨Or.inl ⟨x.2, rfl⟩, right_mem_L x⟩
    · have hyP := (mem_Cr.mp hy).1
      have hm := X_mem hx hyP (Cr_pr hy)
      refine ⟨Or.inr ⟨L n x, mem_lines.mpr ⟨x, hx, rfl⟩, L n y, mem_lines.mpr ⟨y, hyP, rfl⟩,
        fun h => Cr_ne hy (L_inj hx hyP h), hm.1, hm.2⟩, hm.1⟩

theorem card_NF {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) :
    (NF n x).card = (Cr n x).card + 2 := by
  classical
  have hinj : Set.InjOn (X n x) (Cr n x) := by
    intro y hy y' hy' h
    by_contra hne
    have hyP := (mem_Cr.mp hy).1
    have hyP' := (mem_Cr.mp hy').1
    have hm := X_mem hx hyP (Cr_pr hy)
    have hm' := X_mem hx hyP' (Cr_pr hy')
    rw [← h] at hm'
    exact no_triple_concurrency_odd hn hx hyP hyP' (Cr_ne hy) (Cr_ne hy') hne hm.1 hm.2 hm'.2
      (X_not_vertex hx hy)
  have h1 : vertex n x.2 ∉ (Cr n x).image (X n x) := by
    rw [Finset.mem_image]
    rintro ⟨y, hy, h⟩
    exact X_not_vertex hx hy _ h
  have h2 : vertex n x.1 ∉ insert (vertex n x.2) ((Cr n x).image (X n x)) := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (h | ⟨y, hy, h⟩)
    · exact vne_of_P hx h
    · exact X_not_vertex hx hy _ h
  unfold NF
  convert (congrArg (· + 2) (Finset.card_image_of_injOn hinj)) using 1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h1]
  · convert h2


/-! ### Parametrizing a line -/

noncomputable def gam (n : ℕ) (x : Fin n × Fin n) : ℝ →ᵃ[ℝ] ℂ :=
  AffineMap.lineMap (vertex n x.1) (vertex n x.2)

noncomputable def rho (n : ℕ) (x : Fin n × Fin n) (z : ℂ) : ℝ :=
  ((z - vertex n x.1) / (vertex n x.2 - vertex n x.1)).re

theorem gam_mem {n : ℕ} (x : Fin n × Fin n) (r : ℝ) : gam n x r ∈ L n x :=
  AffineMap.lineMap_mem_affineSpan_pair r _ _

theorem rho_gam {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) (r : ℝ) : rho n x (gam n x r) = r := by
  have hvu : vertex n x.2 - vertex n x.1 ≠ 0 := sub_ne_zero.mpr (vne_of_P hx).symm
  simp only [rho, gam, AffineMap.lineMap_apply_module', Complex.real_smul, add_sub_cancel_right,
    mul_div_assoc, div_self hvu, mul_one, Complex.ofReal_re]

theorem gam_rho {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) {z : ℂ} (hz : z ∈ L n x) :
    gam n x (rho n x z) = z := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  change gam n x (rho n x (gam n x r)) = gam n x r
  rw [rho_gam hx]

theorem gam_inj {n : ℕ} {x : Fin n × Fin n} (hx : x ∈ P n) : Function.Injective (gam n x) :=
  fun a b h => by rw [← rho_gam hx a, h, rho_gam hx b]

open Classical in
/-- The parameters of the nodes on the line `x`. -/
noncomputable def Pm (n : ℕ) (x : Fin n × Fin n) : Finset ℝ := (NF n x).image (rho n x)

theorem card_Pm {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) :
    (Pm n x).card = (NF n x).card := by
  unfold Pm
  apply Finset.card_image_of_injOn
  intro z hz z' hz' h
  have h1 := ((node_iff hn hx).mpr hz).2
  have h2 := ((node_iff hn hx).mpr hz').2
  rw [← gam_rho hx h1, ← gam_rho hx h2]
  exact congrArg (gam n x) h

theorem mem_Pm {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) (r : ℝ) :
    gam n x r ∈ nodes n ↔ r ∈ Pm n x := by
  unfold Pm
  rw [Finset.mem_image]
  constructor
  · intro h
    exact ⟨gam n x r, (node_iff hn hx).mp ⟨h, gam_mem x r⟩, rho_gam hx r⟩
  · rintro ⟨z, hz, rfl⟩
    have h := (node_iff hn hx).mpr hz
    rw [gam_rho hx h.2]
    exact h.1

/-! ### Gaps of a finite set of reals -/

open Classical in
/-- Pairs of consecutive elements of a finite set of reals. -/
noncomputable def gaps (A : Finset ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter (fun ab => ab.1 < ab.2 ∧ ∀ c ∈ A, ¬ (ab.1 < c ∧ c < ab.2))

theorem mem_gaps {A : Finset ℝ} {ab : ℝ × ℝ} :
    ab ∈ gaps A ↔ ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 < ab.2 ∧ ∀ c ∈ A, ¬ (ab.1 < c ∧ c < ab.2) := by
  unfold gaps
  rw [Finset.mem_filter, Finset.mem_product]
  tauto

theorem card_gaps (A : Finset ℝ) (hA : A.Nonempty) : (gaps A).card + 1 = A.card := by
  have hmax := Finset.max'_mem A hA
  have hc : (gaps A).card = (A.erase (A.max' hA)).card := by
    apply Finset.card_nbij Prod.fst
    · intro ab hab
      rw [Finset.mem_coe, mem_gaps] at hab
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h => ?_, hab.1⟩
      have := Finset.le_max' A ab.2 hab.2.1
      rw [← h] at this
      exact absurd hab.2.2.1 (not_lt.mpr this)
    · intro ab hab ab' hab' h
      rw [Finset.mem_coe, mem_gaps] at hab hab'
      rcases lt_trichotomy ab.2 ab'.2 with h2 | h2 | h2
      · exact absurd ⟨h ▸ hab.2.2.1, h2⟩ (hab'.2.2.2 ab.2 hab.2.1)
      · exact Prod.ext h h2
      · exact absurd ⟨h ▸ hab'.2.2.1, h2⟩ (hab.2.2.2 ab'.2 hab'.2.1)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_erase] at hp
      have hpl : p < A.max' hA := lt_of_le_of_ne (Finset.le_max' A p hp.2) hp.1
      have hS : (A.filter (fun c => p < c)).Nonempty :=
        ⟨A.max' hA, Finset.mem_filter.mpr ⟨hmax, hpl⟩⟩
      have hq := Finset.mem_filter.mp (Finset.min'_mem _ hS)
      refine ⟨(p, (A.filter (fun c => p < c)).min' hS), ?_, rfl⟩
      rw [Finset.mem_coe, mem_gaps]
      refine ⟨hp.2, hq.1, hq.2, ?_⟩
      rintro c hcA ⟨h1, h2⟩
      have := Finset.min'_le _ c (Finset.mem_filter.mpr ⟨hcA, h1⟩)
      exact absurd h2 (not_lt.mpr this)
  rw [hc, Finset.card_erase_of_mem hmax]
  have := Finset.card_pos.mpr hA
  omega

/-! ### The edges -/

open Classical in
/-- The edges on the line `x`. -/
noncomputable def EF (n : ℕ) (x : Fin n × Fin n) : Finset (Set ℂ) :=
  (gaps (Pm n x)).image (fun ab => (gam n x) '' Set.Icc ab.1 ab.2)

open Classical in
theorem edges_eq {n : ℕ} (hn : Odd n) : edges n = ↑((P n).biUnion (EF n)) := by
  ext s
  rw [Finset.mem_coe, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, q, hq, hpq, ⟨M, hM, hpM, hqM⟩, hno, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_lines.mp hM
    have ha := gam_rho hx hpM
    have hb := gam_rho hx hqM
    set a := rho n x p
    set b := rho n x q
    have haP : a ∈ Pm n x := (mem_Pm hn hx a).mp (ha ▸ hp)
    have hbP : b ∈ Pm n x := (mem_Pm hn hx b).mp (hb ▸ hq)
    have hab : a ≠ b := by
      intro h
      apply hpq
      rw [← ha, ← hb, h]
    refine ⟨x, hx, ?_⟩
    unfold EF
    rw [Finset.mem_image]
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨(a, b), mem_gaps.mpr ⟨haP, hbP, h, ?_⟩, ?_⟩
      · rintro c hc ⟨h1, h2⟩
        apply hno (gam n x c) ((mem_Pm hn hx c).mpr hc)
        rw [← ha, ← hb, ← image_openSegment, openSegment_eq_Ioo h]
        exact ⟨c, ⟨h1, h2⟩, rfl⟩
      · simp only
        rw [← segment_eq_Icc h.le, image_segment, ha, hb]
    · refine ⟨(b, a), mem_gaps.mpr ⟨hbP, haP, h, ?_⟩, ?_⟩
      · rintro c hc ⟨h1, h2⟩
        apply hno (gam n x c) ((mem_Pm hn hx c).mpr hc)
        rw [openSegment_symm, ← ha, ← hb, ← image_openSegment, openSegment_eq_Ioo h]
        exact ⟨c, ⟨h1, h2⟩, rfl⟩
      · simp only
        rw [← segment_eq_Icc h.le, image_segment, ha, hb, segment_symm]
  · rintro ⟨x, hx, hs⟩
    unfold EF at hs
    rw [Finset.mem_image] at hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hs
    rw [mem_gaps] at hab
    obtain ⟨haP, hbP, hlt, hgap⟩ := hab
    refine ⟨gam n x a, (mem_Pm hn hx a).mpr haP, gam n x b, (mem_Pm hn hx b).mpr hbP,
      (gam_inj hx).ne (ne_of_lt hlt),
      ⟨L n x, mem_lines.mpr ⟨x, hx, rfl⟩, gam_mem x a, gam_mem x b⟩, ?_, ?_⟩
    · intro z hz hzo
      rw [← image_openSegment, openSegment_eq_Ioo hlt] at hzo
      obtain ⟨c, hc, rfl⟩ := hzo
      exact hgap c ((mem_Pm hn hx c).mp hz) hc
    · simp only
      rw [← image_segment, segment_eq_Icc hlt.le]

theorem card_EF {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) :
    (EF n x).card = (Cr n x).card + 1 := by
  classical
  have h1 : (EF n x).card = (gaps (Pm n x)).card := by
    unfold EF
    apply Finset.card_image_of_injOn
    intro ab hab ab' hab' h
    rw [Finset.mem_coe, mem_gaps] at hab hab'
    have := (Set.image_injective.mpr (gam_inj hx)) h
    rw [Set.Icc_eq_Icc_iff hab.2.2.1.le] at this
    exact Prod.ext this.1 this.2
  have hne : (Pm n x).Nonempty := by
    unfold Pm
    refine ⟨rho n x (vertex n x.1), Finset.mem_image_of_mem _ ?_⟩
    unfold NF
    exact Finset.mem_insert_self _ _
  have h2 := card_gaps (Pm n x) hne
  rw [card_Pm hn hx, card_NF hn hx] at h2
  omega

theorem EF_disjoint {n : ℕ} : ((P n : Set (Fin n × Fin n))).PairwiseDisjoint (EF n) := by
  classical
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  rw [Function.onFun, Finset.disjoint_left]
  intro s hs1 hs2
  unfold EF at hs1 hs2
  rw [Finset.mem_image] at hs1 hs2
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hs1
  obtain ⟨⟨a', b'⟩, -, h⟩ := hs2
  rw [mem_gaps] at hab
  have hsub : ∀ w ∈ (gam n x) '' Set.Icc a b, w ∈ L n y := by
    intro w hw
    rw [← h] at hw
    obtain ⟨c, -, rfl⟩ := hw
    exact gam_mem y c
  have ha : gam n x a ∈ (gam n x) '' Set.Icc a b := ⟨a, ⟨le_refl a, hab.2.2.1.le⟩, rfl⟩
  have hb : gam n x b ∈ (gam n x) '' Set.Icc a b := ⟨b, ⟨hab.2.2.1.le, le_refl b⟩, rfl⟩
  have := inter_unique hx hy hxy (gam_mem x a) (hsub _ ha) (gam_mem x b) (hsub _ hb)
  exact ne_of_lt hab.2.2.1 (gam_inj hx this)

theorem ncard_edges {n : ℕ} (hn : Odd n) :
    (edges n).ncard = ∑ x ∈ P n, ((Cr n x).card + 1) := by
  classical
  rw [edges_eq hn, Set.ncard_coe_finset, Finset.card_biUnion EF_disjoint]
  exact Finset.sum_congr rfl (fun x hx => card_EF hn hx)

/-! ### Counting -/

theorem card_Cr {n : ℕ} (hn : Odd n) {x : Fin n × Fin n} (hx : x ∈ P n) :
    ((Cr n x).card : ℚ) = ((n : ℚ) - 3) ^ 2 / 2 := by
  have hx' := mem_P.mp hx
  set T := (Finset.univ : Finset (Fin n)) \ {x.1, x.2}
  set K := (pairs (Finset.univ : Finset (Fin n))).filter (fun y => y.1 + y.2 = x.1 + x.2)
  set K' := (pairs T).filter (fun y => ¬ (y.1 + y.2 ≠ x.1 + x.2))
  have hT : T.card + 2 = n := by
    have : ({x.1, x.2} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hx')
    have h2 := Finset.card_univ_sdiff ({x.1, x.2} : Finset (Fin n))
    rw [this, Fintype.card_fin] at h2
    have h3 : 2 ≤ n := by have := x.2.isLt; have := (Fin.lt_def.mp hx'); omega
    change T.card = n - 2 at h2
    omega
  have hC : (Cr n x).card + K'.card = (pairs T).card :=
    Finset.card_filter_add_card_filter_not _
  have hKK : K' = K.erase x := by
    ext y
    simp only [K', K, T, Finset.mem_filter, Finset.mem_erase, mem_pairs, not_not,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6⟩
      refine ⟨?_, h5, h6⟩
      rintro rfl
      exact h1 rfl
    · rintro ⟨hne, h5, h6⟩
      have a1 : y.1 ≠ x.1 := by
        intro h
        apply hne
        have : y.2 = x.2 := by rw [h] at h6; exact add_left_cancel h6
        exact Prod.ext h this
      have a4 : y.2 ≠ x.2 := by
        intro h
        apply hne
        have : y.1 = x.1 := by rw [h] at h6; exact add_right_cancel h6
        exact Prod.ext this h
      have a2 : y.1 ≠ x.2 := by
        intro h
        have : y.2 = x.1 := by rw [h, add_comm] at h6; exact add_right_cancel h6
        rw [h, this] at h5
        exact absurd hx' (not_lt.mpr h5.le)
      have a3 : y.2 ≠ x.1 := by
        intro h
        have : y.1 = x.2 := by rw [h, add_comm] at h6; exact add_left_cancel h6
        exact a2 this
      exact ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, h5⟩, h6⟩
  have hxK : x ∈ K := by
    rw [Finset.mem_filter, mem_pairs]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hx'⟩, rfl⟩
  have hK' : K'.card + 1 = K.card := by
    rw [hKK, Finset.card_erase_of_mem hxK]
    have := Finset.card_pos.mpr ⟨x, hxK⟩
    omega
  have hK := card_sum_class hn (x.1 + x.2)
  have hPT := two_mul_card_pairs T
  have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have qC : ((Cr n x).card : ℚ) + K'.card = (pairs T).card := by exact_mod_cast hC
  have qK' : (K'.card : ℚ) + 1 = K.card := by exact_mod_cast hK'
  have qK : 2 * (K.card : ℚ) + 1 = n := by exact_mod_cast hK
  have qT : (T.card : ℚ) = n - 2 := by
    have : (T.card : ℚ) + 2 = n := by exact_mod_cast hT
    linarith
  have qPT : 2 * ((pairs T).card : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 2) - ((n : ℚ) - 2) := by
    rw [← qT]
    have : ((2 * (pairs T).card : ℕ) : ℚ) = ((T.card * T.card - T.card : ℕ) : ℚ) := by rw [hPT]
    push_cast [Nat.cast_sub hle] at this
    exact this
  linear_combination qC - qK' + qPT / 2 - qK / 2

theorem card_P (n : ℕ) : 2 * ((P n).card : ℚ) = (n : ℚ) * n - n := by
  have h := two_mul_card_pairs (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have : ((2 * (P n).card : ℕ) : ℚ) = ((n * n - n : ℕ) : ℚ) := by rw [P, h]
  push_cast [Nat.cast_sub (Nat.le_mul_self n)] at this
  exact this

theorem main_proof : ∀ n : ℕ, Odd n →
    (a n : ℚ) = ((n : ℚ) ^ 4 - 7 * (n : ℚ) ^ 3 + 17 * (n : ℚ) ^ 2 - 11 * (n : ℚ)) / 4 := by
  intro n hn
  rw [a, ncard_edges hn]
  push_cast
  rw [Finset.sum_congr rfl (fun x hx => by rw [card_Cr hn hx])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have := card_P n
  linear_combination ((((n : ℚ) - 3) ^ 2 / 2 + 1) / 2) * this

end OMA.Proof_oeis_a344899

theorem OMA.solution : type_of% @OMA.S_oeis_a344899.main := OMA.Proof_oeis_a344899.main_proof
