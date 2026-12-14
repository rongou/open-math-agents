import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R2.H1.R2
-- Credit: @MatEE404
-- H2 := if every q-colouring of [0, M) has a monochromatic k-AP, then every q-colouring of Z/N
-- (N large in terms of M) has at least N monochromatic k-APs (p1, p2), p2 != 0, mod N.
-- Proof: for x < N and 1 <= y <= M^2, colour i -> c((x + i y) mod N) to get a, d; the pair
-- ((x + a y) mod N, d y) is such an AP, and (x, y) is determined by the pair and (a, d),
-- so each pair arises at most M^2 times: N M^2 <= M^2 * #pairs.

open Finset

def colAt {q : ℕ} (c : ℕ → Fin q) (N : ℕ) (xy : ℕ × ℕ) : ℕ → Fin q :=
  fun i => c ((xy.1 + i * xy.2) % N)

lemma count_copies (k M N q : ℕ) (hk : 3 ≤ k) (hM : 0 < M) (hN : 4 * M ^ 3 ≤ N)
    (h : ∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < M ∧
      ∀ j : Fin k, b (a + j.val * d) = b a)
    (c : ℕ → Fin q) :
    N ≤ (((Finset.range N) ×ˢ (Finset.range N)).filter fun p =>
        p.2 ≠ 0 ∧ ∀ j : Fin k, c ((p.1 + j.val * p.2) % N) = c p.1).card := by
  choose A D hD hAD hmono using h
  set T := ((Finset.range N) ×ˢ (Finset.range N)).filter fun p =>
        p.2 ≠ 0 ∧ ∀ j : Fin k, c ((p.1 + j.val * p.2) % N) = c p.1 with hT
  set s := (Finset.range N) ×ˢ (Finset.Icc 1 (M ^ 2)) with hs
  have hN0 : 0 < N := by
    have : 0 < M ^ 3 := by positivity
    omega
  have hdM : ∀ xy, D (colAt c N xy) < M := by
    intro xy
    have h1 := hAD (colAt c N xy)
    have h3 : D (colAt c N xy) ≤ (k - 1) * D (colAt c N xy) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have haM : ∀ xy, A (colAt c N xy) < M := by
    intro xy
    have h1 := hAD (colAt c N xy)
    omega
  let Φ : ℕ × ℕ → ℕ × ℕ := fun xy =>
    ((xy.1 + A (colAt c N xy) * xy.2) % N, D (colAt c N xy) * xy.2)
  have hmaps : ∀ xy ∈ s, Φ xy ∈ T := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hy1 := (mem_Icc.mp hy).1
    have hy2 := (mem_Icc.mp hy).2
    have hd := hD (colAt c N (x, y))
    have hdm := hdM (x, y)
    rw [hT, mem_filter, mem_product, mem_range, mem_range]
    refine ⟨⟨Nat.mod_lt _ hN0, ?_⟩, ?_, ?_⟩
    · have h1 : (D (colAt c N (x, y)) + 1) * y ≤ M * y := Nat.mul_le_mul_right _ hdm
      have h2 : M * y ≤ M * M ^ 2 := Nat.mul_le_mul_left _ hy2
      have h3 : M * M ^ 2 = M ^ 3 := by ring
      have h4 : (D (colAt c N (x, y)) + 1) * y = D (colAt c N (x, y)) * y + y := by ring
      show D (colAt c N (x, y)) * y < N
      omega
    · show D (colAt c N (x, y)) * y ≠ 0
      exact Nat.mul_ne_zero (by omega) (by omega)
    · intro j
      show c (((x + A (colAt c N (x, y)) * y) % N + j.val * (D (colAt c N (x, y)) * y)) % N)
        = c ((x + A (colAt c N (x, y)) * y) % N)
      rw [Nat.mod_add_mod]
      have h5 : c ((x + (A (colAt c N (x, y)) + j.val * D (colAt c N (x, y))) * y) % N)
          = c ((x + A (colAt c N (x, y)) * y) % N) := hmono (colAt c N (x, y)) j
      rw [← h5]
      congr 2
      ring
  have hfib : ∀ p ∈ s.image Φ, (s.filter fun xy => Φ xy = p).card ≤ M ^ 2 := by
    intro p _
    calc (s.filter fun xy => Φ xy = p).card ≤ ((Finset.range M) ×ˢ (Finset.range M)).card := by
          apply card_le_card_of_injOn (fun xy => (A (colAt c N xy), D (colAt c N xy)))
          · intro xy _
            exact mem_product.mpr ⟨mem_range.mpr (haM xy), mem_range.mpr (hdM xy)⟩
          · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' he
            simp only [Finset.mem_coe, mem_filter] at hxy hxy'
            have hpp : Φ (x, y) = Φ (x', y') := hxy.2.trans hxy'.2.symm
            simp only [Prod.mk.injEq] at he
            have e1 : (x + A (colAt c N (x, y)) * y) % N
                = (x' + A (colAt c N (x', y')) * y') % N := congrArg Prod.fst hpp
            have e2 : D (colAt c N (x, y)) * y = D (colAt c N (x', y')) * y' :=
              congrArg Prod.snd hpp
            rw [← he.2] at e2
            have hyy : y = y' := Nat.eq_of_mul_eq_mul_left (hD _) e2
            rw [← he.1, ← hyy] at e1
            have hxx : x % N = x' % N := Nat.ModEq.add_right_cancel' _ e1
            rw [Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hxy.1).1),
              Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hxy'.1).1)] at hxx
            exact Prod.ext hxx hyy
      _ = M ^ 2 := by simp [sq]
  have hcard := card_le_mul_card_image s (M ^ 2) hfib
  have himg : s.image Φ ⊆ T := by
    intro p hp
    obtain ⟨xy, hxy, rfl⟩ := mem_image.mp hp
    exact hmaps xy hxy
  have hsc : s.card = N * M ^ 2 := by simp [hs, card_product]
  have hfin : M ^ 2 * N ≤ M ^ 2 * T.card := by
    rw [mul_comm, ← hsc]
    exact hcard.trans (Nat.mul_le_mul_left _ (card_le_card himg))
  exact Nat.le_of_mul_le_mul_left hfin (by positivity)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2_H1_R2.H2 := by
  intro k N q M hk hM hN h c
  have h4 : 4 * M ^ 3 ≤ N := by
    have : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
    omega
  exact count_copies k M N q hk hM h4 h c
