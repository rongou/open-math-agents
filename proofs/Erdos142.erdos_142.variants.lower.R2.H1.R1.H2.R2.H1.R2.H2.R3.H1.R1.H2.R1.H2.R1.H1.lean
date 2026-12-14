import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @cristian-frunze
--
-- Statement: let A be a nonempty subset of [1, N] with at most card A * q three-term progressions of positive
-- step, and B a nonempty subset of [0, q] without three-term progressions with
-- 8192 card A q^2 < K N card B ^ 2. Then there is a nonempty D in [1, N] with
-- card A ^ 3 * (card A * card D + sum over d of Q_A(d) Q_D(d)) <= K N * sum over t of card {a in A : t - a in D} ^ 3,
-- where Q_X(d) counts the x in X with x + d and x + 2d in X.
--
-- Proof. Take a prime M > N + 8q + 4, put w = M / (4q + 2), and let T be the set of residues 2 w b + i mod M with
-- b in B and i < w (tpl; card T = card B * w, tpl_card). For a residue u let D_u be the set of x in [1, N] with
-- u x in T (dset). All elements of T have representatives below M / 2, so three members of D_u in progression
-- with step d give three representatives r1 + r3 = 2 r2 (sum_of_casts); as B has no progression they lie in one
-- block (template_window), hence u d is one of at most 2w residues (bad_of_three, bad_card). Multiplication by a
-- nonzero residue is a bijection mod M, so every x lies in D_u for at least card T values of u (tpl_count,
-- sum_dset_ge) and every step d is bad for at most 2w values of u (bad_count, sum_bad_le). With S_u the number of
-- progressions of A whose step is bad for u, the mixed sum of D_u is at most card D_u * S_u (mixed_le). Summing
-- over u and using Cauchy-Schwarz and the size hypothesis (key_arith) gives a u with
-- 4 N (card A + S_u) < K card D_u ^ 2. The sums a + y (a in A, y in D_u) take at most 2N values, so the power
-- mean inequality gives (card A * card D_u)^3 <= (2N)^2 * the cubic sum (energy_lower), and the claim follows
-- (final_arith).

namespace E142Tpl

-- The sums a + y, a in A, y in D, counted by their value: the fibres F t have total size card A * card D.
theorem sum_fiber_card {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hD : D ⊆ Finset.Icc 1 N)
    (F : ℕ → Finset ℕ) (hF : ∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) :
    ∑ t ∈ Finset.Icc 2 (2 * N), (F t).card = A.card * D.card := by
  classical
  have hmaps : ((A ×ˢ D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo (fun p => p.1 + p.2)
      (Finset.Icc 2 (2 * N)) := by
    intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have h1 := Finset.mem_Icc.mp (hA hp'.1)
    have h2 := Finset.mem_Icc.mp (hD hp'.2)
    have h3 : p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_coe.mpr h3
  rw [← Finset.card_product, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  symm
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_product.mp hp1.1
    exact (hF t p.1).mpr ⟨hp2.1, p.2, hp2.2, hp1.2⟩
  · intro p hp p' hp' hpp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hp').2
    have h3 : p.1 = p'.1 := hpp
    have h4 : p.1 + p.2 = t := h1
    have h5 : p'.1 + p'.2 = t := h2
    exact Prod.ext h3 (by omega)
  · intro a ha
    obtain ⟨haA, y, hyD, hay⟩ := (hF t a).mp ha
    exact ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hyD⟩, hay⟩, rfl⟩

-- Power mean over the at most 2N values of t: (card A * card D)^3 <= (2N)^2 * sum of card (F t)^3.
theorem energy_lower {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hD : D ⊆ Finset.Icc 1 N)
    (F : ℕ → Finset ℕ) (hF : ∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) :
    (A.card * D.card) ^ 3 ≤ (2 * N) ^ 2 * ∑ t ∈ Finset.Icc 2 (2 * N), (F t).card ^ 3 := by
  rw [← sum_fiber_card hA hD F hF]
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.Icc 2 (2 * N))
    (f := fun t => (F t).card) (fun i _ => Nat.zero_le _) 2
  simp only [Nat.cast_id] at h
  have hc : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by rw [Nat.card_Icc]; omega
  calc (∑ t ∈ Finset.Icc 2 (2 * N), (F t).card) ^ 3
      ≤ (Finset.Icc 2 (2 * N)).card ^ 2 * ∑ t ∈ Finset.Icc 2 (2 * N), (F t).card ^ 3 := h
    _ ≤ (2 * N) ^ 2 * ∑ t ∈ Finset.Icc 2 (2 * N), (F t).card ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)

end E142Tpl

namespace E142Tpl

-- The template in residues mod M: blocks of length w at the positions 2 w b, b in B.
abbrev tplN (w : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B ×ˢ Finset.range w).image (fun p : ℕ × ℕ => 2 * w * p.1 + p.2)

abbrev tpl (M w : ℕ) (B : Finset ℕ) : Finset (ZMod M) :=
  (tplN w B).image (fun r : ℕ => (r : ZMod M))

-- The pull-back of the template under multiplication by u.
abbrev dset (M N w : ℕ) (B : Finset ℕ) (u : ZMod M) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x : ℕ => u * (x : ZMod M) ∈ tpl M w B)

-- The residues a step of a progression inside the template can have.
abbrev badSet (M w : ℕ) : Finset (ZMod M) :=
  (Finset.range w).image (fun i : ℕ => (i : ZMod M)) ∪
    (Finset.range w).image (fun i : ℕ => -(i : ZMod M))

abbrev sbad (M N w : ℕ) (c : ℕ → ℕ) (u : ZMod M) : ℕ :=
  ∑ d ∈ Finset.Icc 1 N, (if u * (d : ZMod M) ∈ badSet M w then c d else 0)

-- Three points of the template with r1 + r3 = 2 r2 lie in one block.
theorem template_window {w : ℕ} (hw : 0 < w) {B : Finset ℕ} (hfree : ThreeAPFree (B : Set ℕ))
    {b1 b2 b3 i j k : ℕ} (h1 : b1 ∈ B) (h2 : b2 ∈ B) (h3 : b3 ∈ B) (hi : i < w) (hj : j < w)
    (hk : k < w) (h : (2 * w * b1 + i) + (2 * w * b3 + k) = 2 * (2 * w * b2 + j)) :
    2 * w * b2 + j < 2 * w * b1 + i + w ∧ 2 * w * b1 + i < 2 * w * b2 + j + w := by
  have h2w : 0 < 2 * w := by omega
  have e1 : (2 * w * (b1 + b3) + (i + k)) / (2 * w) = b1 + b3 := by
    rw [Nat.mul_add_div h2w, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have e2 : (2 * w * (b2 + b2) + (j + j)) / (2 * w) = b2 + b2 := by
    rw [Nat.mul_add_div h2w, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have e3 : 2 * w * (b1 + b3) + (i + k) = 2 * w * (b2 + b2) + (j + j) := by
    have e0 : 2 * w * (b1 + b3) + (i + k) = (2 * w * b1 + i) + (2 * w * b3 + k) := by ring
    rw [e0, h]; ring
  have e4 : b1 + b3 = b2 + b2 := by rw [← e1, e3, e2]
  have e5 : b1 = b2 :=
    hfree (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (Finset.mem_coe.mpr h3) e4
  have e6 : b3 = b2 := by omega
  rw [e5, e6] at h
  rw [e5]
  constructor <;> omega

theorem bad_card (M w : ℕ) : (badSet M w).card ≤ 2 * w := by
  calc (badSet M w).card
      ≤ ((Finset.range w).image (fun i : ℕ => (i : ZMod M))).card +
          ((Finset.range w).image (fun i : ℕ => -(i : ZMod M))).card := Finset.card_union_le _ _
    _ ≤ w + w := Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range w).le)
        (Finset.card_image_le.trans (Finset.card_range w).le)
    _ = 2 * w := by ring

theorem mem_bad_of_window {M w : ℕ} {r1 r2 : ℕ} {y e : ZMod M} (h1 : (r1 : ZMod M) = y)
    (h2 : (r2 : ZMod M) = y + e) (ha : r2 < r1 + w) (hb : r1 < r2 + w) : e ∈ badSet M w := by
  have he : e = (r2 : ZMod M) - (r1 : ZMod M) := by rw [h1, h2]; ring
  rcases Nat.le_total r1 r2 with hle | hle
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨r2 - r1, Finset.mem_range.mpr (by omega), ?_⟩)
    rw [he, Nat.cast_sub hle]
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨r1 - r2, Finset.mem_range.mpr (by omega), ?_⟩)
    rw [he, Nat.cast_sub hle]; ring

theorem sum_of_casts {M : ℕ} {r1 r2 r3 : ℕ} {u x d : ZMod M} (h1 : (r1 : ZMod M) = u * x)
    (h2 : (r2 : ZMod M) = u * (x + d)) (h3 : (r3 : ZMod M) = u * (x + 2 * d))
    (b1 : 2 * r1 < M) (b2 : 2 * r2 < M) (b3 : 2 * r3 < M) : r1 + r3 = 2 * r2 := by
  have h : ((r1 + r3 : ℕ) : ZMod M) = ((2 * r2 : ℕ) : ZMod M) := by
    push_cast
    rw [h1, h2, h3]; ring
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

theorem tplN_mem {w : ℕ} {B : Finset ℕ} {r : ℕ} (hr : r ∈ tplN w B) :
    ∃ b ∈ B, ∃ i < w, r = 2 * w * b + i := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
  have hp' := Finset.mem_product.mp hp
  exact ⟨p.1, hp'.1, p.2, Finset.mem_range.mp hp'.2, rfl⟩

theorem tplN_lt {w q M : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 0 q) (hM : (4 * q + 2) * w ≤ M)
    {r : ℕ} (hr : r ∈ tplN w B) : 2 * r < M := by
  obtain ⟨b, hb, i, hi, rfl⟩ := tplN_mem hr
  have hbq : b ≤ q := (Finset.mem_Icc.mp (hB hb)).2
  have h1 : w * b ≤ w * q := Nat.mul_le_mul_left _ hbq
  have e1 : (4 * q + 2) * w = 4 * (w * q) + 2 * w := by ring
  have e2 : 2 * (2 * w * b + i) = 4 * (w * b) + 2 * i := by ring
  omega

-- A progression x, x + d, x + 2d inside the pull-back forces u d into the set of bad residues.
theorem bad_of_three {M N w q : ℕ} {B : Finset ℕ} (hw : 0 < w) (hB : B ⊆ Finset.Icc 0 q)
    (hM : (4 * q + 2) * w ≤ M) (hfree : ThreeAPFree (B : Set ℕ)) {u : ZMod M} {x d : ℕ}
    (hx : x ∈ dset M N w B u) (hxd : x + d ∈ dset M N w B u)
    (hx2d : x + 2 * d ∈ dset M N w B u) : u * (d : ZMod M) ∈ badSet M w := by
  obtain ⟨r1, hr1, e1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  obtain ⟨r2, hr2, e2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hxd).2
  obtain ⟨r3, hr3, e3⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx2d).2
  have e1' : (r1 : ZMod M) = u * (x : ZMod M) := e1
  have e2' : (r2 : ZMod M) = u * ((x : ZMod M) + (d : ZMod M)) := by
    have e2a : (r2 : ZMod M) = u * ((x + d : ℕ) : ZMod M) := e2
    rw [e2a]; push_cast; ring
  have e3' : (r3 : ZMod M) = u * ((x : ZMod M) + 2 * (d : ZMod M)) := by
    have e3a : (r3 : ZMod M) = u * ((x + 2 * d : ℕ) : ZMod M) := e3
    rw [e3a]; push_cast; ring
  have hs := sum_of_casts e1' e2' e3' (tplN_lt hB hM hr1) (tplN_lt hB hM hr2) (tplN_lt hB hM hr3)
  obtain ⟨b1, hb1, i, hi, rfl⟩ := tplN_mem hr1
  obtain ⟨b2, hb2, j, hj, rfl⟩ := tplN_mem hr2
  obtain ⟨b3, hb3, k, hk, rfl⟩ := tplN_mem hr3
  obtain ⟨ha, hb⟩ := template_window hw hfree hb1 hb2 hb3 hi hj hk hs
  exact mem_bad_of_window e1' (by rw [e2']; ring) ha hb

-- For a nonzero step d, at most 2w multipliers u make u d a bad residue.
theorem bad_count {M : ℕ} [Fact M.Prime] (w : ℕ) {d : ZMod M} (hd : d ≠ 0) :
    (Finset.univ.filter (fun u : ZMod M => u * d ∈ badSet M w)).card ≤ 2 * w := by
  refine le_trans (Finset.card_le_card_of_injOn (fun u => u * d) ?_ ?_) (bad_card M w)
  · intro u hu
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
  · intro u _ u' _ h
    exact mul_right_cancel₀ hd h

-- For a nonzero x, at least card T multipliers u put u x into T.
theorem tpl_count {M : ℕ} [Fact M.Prime] (T : Finset (ZMod M)) {x : ZMod M} (hx : x ≠ 0) :
    T.card ≤ (Finset.univ.filter (fun u : ZMod M => u * x ∈ T)).card := by
  refine Finset.card_le_card_of_injOn (fun t => t * x⁻¹) ?_ ?_
  · intro t ht
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have e : t * x⁻¹ * x = t := inv_mul_cancel_right₀ hx t
    rw [e]
    exact Finset.mem_coe.mp ht
  · intro t _ t' _ h
    exact mul_right_cancel₀ (inv_ne_zero hx) h

theorem tpl_card {M w q : ℕ} (hw : 0 < w) {B : Finset ℕ} (hB : B ⊆ Finset.Icc 0 q)
    (hM : (4 * q + 2) * w ≤ M) : (tpl M w B).card = B.card * w := by
  have h1 : (tpl M w B).card = (tplN w B).card := by
    refine Finset.card_image_of_injOn ?_
    intro r hr r' hr' h
    have hlt := tplN_lt hB hM (Finset.mem_coe.mp hr)
    have hlt' := tplN_lt hB hM (Finset.mem_coe.mp hr')
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  have h2 : (tplN w B).card = (B ×ˢ Finset.range w).card := by
    refine Finset.card_image_of_injOn ?_
    intro p hp p' hp' h
    have hp1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    have hp1' := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp')).2
    have h2w : 0 < 2 * w := by omega
    have h' : 2 * w * p.1 + p.2 = 2 * w * p'.1 + p'.2 := h
    have e1 : (2 * w * p.1 + p.2) / (2 * w) = p.1 := by
      rw [Nat.mul_add_div h2w, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e2 : (2 * w * p'.1 + p'.2) / (2 * w) = p'.1 := by
      rw [Nat.mul_add_div h2w, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e3 : p.1 = p'.1 := by rw [← e1, h', e2]
    have e4 : p.2 = p'.2 := by
      rw [e3] at h'
      exact Nat.add_left_cancel h'
    exact Prod.ext e3 e4
  rw [h1, h2, Finset.card_product, Finset.card_range]

theorem natCast_ne_zero_of_mem {M N x : ℕ} (hNM : N < M) (hx : x ∈ Finset.Icc 1 N) :
    (x : ZMod M) ≠ 0 := by
  have hx' := Finset.mem_Icc.mp hx
  exact (ZMod.natCast_eq_zero_iff x M).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

-- Double counting: the pull-backs have total size at least N * card T.
theorem sum_dset_ge {M N w : ℕ} [Fact M.Prime] (hNM : N < M) (B : Finset ℕ) :
    N * (tpl M w B).card ≤ ∑ u : ZMod M, (dset M N w B u).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (ZMod M))) (t := Finset.Icc 1 N)
    (r := fun (u : ZMod M) (x : ℕ) => u * (x : ZMod M) ∈ tpl M w B)
  have h' : ∑ u : ZMod M, (dset M N w B u).card = ∑ x ∈ Finset.Icc 1 N,
      (Finset.univ.filter (fun u : ZMod M => u * (x : ZMod M) ∈ tpl M w B)).card := h
  rw [h']
  calc N * (tpl M w B).card = ∑ _x ∈ Finset.Icc 1 N, (tpl M w B).card := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    _ ≤ ∑ x ∈ Finset.Icc 1 N,
          (Finset.univ.filter (fun u : ZMod M => u * (x : ZMod M) ∈ tpl M w B)).card :=
        Finset.sum_le_sum (fun x hx => tpl_count _ (natCast_ne_zero_of_mem hNM hx))

-- Double counting: the weighted number of bad steps, summed over the multipliers.
theorem sum_bad_le {M N : ℕ} [Fact M.Prime] (hNM : N < M) (w : ℕ) (c : ℕ → ℕ) :
    ∑ u : ZMod M, sbad M N w c u ≤ 2 * w * ∑ d ∈ Finset.Icc 1 N, c d := by
  show ∑ u : ZMod M, ∑ d ∈ Finset.Icc 1 N,
    (if u * (d : ZMod M) ∈ badSet M w then c d else 0) ≤ 2 * w * ∑ d ∈ Finset.Icc 1 N, c d
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (bad_count w (natCast_ne_zero_of_mem hNM hd))

-- The mixed sum of a pull-back is at most its size times its weighted number of bad steps.
theorem mixed_le {M N w q : ℕ} {B : Finset ℕ} (hw : 0 < w) (hB : B ⊆ Finset.Icc 0 q)
    (hM : (4 * q + 2) * w ≤ M) (hfree : ThreeAPFree (B : Set ℕ)) (u : ZMod M) (c : ℕ → ℕ)
    (QD : ℕ → Finset ℕ)
    (hQD : ∀ d x, x ∈ QD d ↔
      x ∈ dset M N w B u ∧ (x + d ∈ dset M N w B u ∧ x + 2 * d ∈ dset M N w B u)) :
    ∑ d ∈ Finset.Icc 1 N, c d * (QD d).card ≤ (dset M N w B u).card * sbad M N w c u := by
  show ∑ d ∈ Finset.Icc 1 N, c d * (QD d).card ≤ (dset M N w B u).card *
    ∑ d ∈ Finset.Icc 1 N, (if u * (d : ZMod M) ∈ badSet M w then c d else 0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  by_cases hbad : u * (d : ZMod M) ∈ badSet M w
  · rw [if_pos hbad, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (fun x hx => ((hQD d x).mp hx).1))
  · have hempty : QD d = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
      have hx' := (hQD d x).mp hx
      exact hbad (bad_of_three hw hB hM hfree hx'.1 hx'.2.1 hx'.2.2)
    exact le_of_eq_of_le (by rw [hempty, Finset.card_empty, Nat.mul_zero]) (Nat.zero_le _)

theorem key_arith {N a b q K M w sumS sumD sumD2 : ℕ} (hN : 0 < N) (hq : 0 < q) (hw : 0 < w)
    (hM1 : (4 * q + 2) * w ≤ M) (hM2 : M < (4 * q + 2) * w + (4 * q + 2))
    (hM3 : 2 * (4 * q + 2) ≤ M) (hK : 8192 * a * q ^ 2 < K * N * b ^ 2)
    (hS : sumS ≤ 2 * w * (a * q)) (hD : N * (b * w) ≤ sumD) (hCS : sumD ^ 2 ≤ M * sumD2) :
    4 * N * (M * a + sumS) < K * sumD2 := by
  have e : (4 * q + 2) * w = 4 * (q * w) + 2 * w := by ring
  have hwq : w ≤ q * w := Nat.le_mul_of_pos_left w hq
  have f1 : M ≤ 12 * (q * w) := by omega
  have f2 : M + 2 * (q * w) ≤ 2 * M := by omega
  refine Nat.lt_of_mul_lt_mul_left (a := M) ?_
  calc M * (4 * N * (M * a + sumS))
      ≤ M * (4 * N * (M * a + 2 * w * (a * q))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS _))
    _ = 4 * N * a * M * (M + 2 * (q * w)) := by ring
    _ ≤ 4 * N * a * M * (2 * M) := Nat.mul_le_mul_left _ f2
    _ = 8 * N * a * M ^ 2 := by ring
    _ ≤ 8 * N * a * (12 * (q * w)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f1 2)
    _ = N * w ^ 2 * (1152 * a * q ^ 2) := by ring
    _ ≤ N * w ^ 2 * (8192 * a * q ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    _ < N * w ^ 2 * (K * N * b ^ 2) := mul_lt_mul_of_pos_left hK (Nat.mul_pos hN (pow_pos hw 2))
    _ = K * (N * (b * w)) ^ 2 := by ring
    _ ≤ K * sumD ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 2)
    _ ≤ K * (M * sumD2) := Nat.mul_le_mul_left _ hCS
    _ = M * (K * sumD2) := by ring

theorem final_arith {N a D S R K E : ℕ} (hN : 0 < N) (hu : 4 * N * (a + S) < K * D ^ 2)
    (hR : R ≤ D * S) (hE : (a * D) ^ 3 ≤ (2 * N) ^ 2 * E) :
    a ^ 3 * (a * D + R) ≤ K * N * E := by
  have h4 : 0 < (2 * N) ^ 2 := pow_pos (by omega) 2
  refine Nat.le_of_mul_le_mul_right ?_ h4
  calc a ^ 3 * (a * D + R) * (2 * N) ^ 2 ≤ a ^ 3 * (a * D + D * S) * (2 * N) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hR _))
    _ = a ^ 3 * D * N * (4 * N * (a + S)) := by ring
    _ ≤ a ^ 3 * D * N * (K * D ^ 2) := Nat.mul_le_mul_left _ hu.le
    _ = K * N * (a * D) ^ 3 := by ring
    _ ≤ K * N * ((2 * N) ^ 2 * E) := Nat.mul_le_mul_left _ hE
    _ = K * N * E * (2 * N) ^ 2 := by ring

-- The step, with the three families of filtered sets given by their membership rules.
theorem h1_assemble {N q K : ℕ} {A B : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N)
    (hq : 0 < q) (hB : B ⊆ Finset.Icc 0 q) (hfree : ThreeAPFree (B : Set ℕ)) (QA : ℕ → Finset ℕ)
    (hT : ∑ d ∈ Finset.Icc 1 N, (QA d).card ≤ A.card * q)
    (hK : 8192 * A.card * q ^ 2 < K * N * B.card ^ 2) :
    ∃ D ⊆ Finset.Icc 1 N, D.Nonempty ∧ ∀ (QD F : ℕ → Finset ℕ),
      (∀ d x, x ∈ QD d ↔ x ∈ D ∧ (x + d ∈ D ∧ x + 2 * d ∈ D)) →
      (∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) →
      A.card ^ 3 * (A.card * D.card + ∑ d ∈ Finset.Icc 1 N, (QA d).card * (QD d).card)
        ≤ K * N * ∑ t ∈ Finset.Icc 2 (2 * N), (F t).card ^ 3 := by
  obtain ⟨M, hMge, hMp⟩ := Nat.exists_infinite_primes (N + 2 * (4 * q + 2) + 1)
  have hfact : Fact M.Prime := ⟨hMp⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = M / (4 * q + 2) := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [hwdef]
    exact Nat.div_pos (by omega) (by omega)
  have hM1 : (4 * q + 2) * w ≤ M := by
    rw [hwdef, Nat.mul_comm]
    exact Nat.div_mul_le_self M _
  have hM2 : M < (4 * q + 2) * w + (4 * q + 2) := by
    rw [hwdef, Nat.mul_comm]
    exact Nat.lt_div_mul_add (by omega)
  have hM3 : 2 * (4 * q + 2) ≤ M := by omega
  have hNM : N < M := by omega
  have hD := sum_dset_ge (w := w) hNM B
  rw [tpl_card hw hB hM1] at hD
  have hS : ∑ u : ZMod M, sbad M N w (fun d => (QA d).card) u ≤ 2 * w * (A.card * q) :=
    le_trans (sum_bad_le hNM w (fun d => (QA d).card)) (Nat.mul_le_mul_left _ hT)
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod M)))
    (f := fun u => (dset M N w B u).card)
  simp only [Nat.cast_id, Finset.card_univ, ZMod.card] at hCS
  have key := key_arith hN hq hw hM1 hM2 hM3 hK hS hD hCS
  have hlt : ∑ u : ZMod M, 4 * N * (A.card + sbad M N w (fun d => (QA d).card) u)
      < ∑ u : ZMod M, K * (dset M N w B u).card ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul]
    exact key
  obtain ⟨u, -, hu⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨dset M N w B u, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.card_pos]
    rcases Nat.eq_zero_or_pos (dset M N w B u).card with h0 | h0
    · rw [h0] at hu
      simp at hu
    · exact h0
  intro QD F hQD hF
  have hR := mixed_le hw hB hM1 hfree u (fun d => (QA d).card) QD hQD
  have hE := energy_lower hA (Finset.filter_subset _ _) F hF
  exact final_arith hN hu hR hE

end E142Tpl

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro N q K A B hN _hAne hA hq _hBne hB hfree hT hK
  obtain ⟨D, hD, hne, h⟩ := E142Tpl.h1_assemble hN hA hq hB hfree _ hT hK
  exact ⟨D, hD, hne, h _ _ (fun d x => by simp only [Finset.mem_filter])
    (fun t a => by simp only [Finset.mem_filter])⟩
