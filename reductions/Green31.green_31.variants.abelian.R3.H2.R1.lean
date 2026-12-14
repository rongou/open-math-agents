import OMAReductions.R_Green31_green_31_variants_abelian_R3

/-!
Reduction R1 for `Green31.green_31.variants.abelian.R3.H2` (non-cyclic finite abelian groups).

Splits `R3.H2` into three hypotheses:
* `H1` (provable via Erdős–Turán): sharp `0.25 * √n` Sidon bound in `ZMod n` for `n > 0`.
* `H2` (provable via finite-field parabola `{(x, x^2)}` / `{(x, x^3)}`): `|K|` Sidon bound in
  `K × K` for every finite field `K`.
* `H3` (hard core): non-cyclic finite abelian groups `G` admitting neither a cyclic subgroup of
  index `≤ 625` nor a finite-field-plane subgroup `K × K` of index `≤ 10000`.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R3_H2_R1

private theorem sidon_embedding {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (f : A →+ G) (hf : Function.Injective f) (S : Finset A)
    (hS : Green31.IsGroupSidon (S : Set A)) :
    Green31.IsGroupSidon ((S.map ⟨f, hf⟩ : Finset G) : Set G) := by
  intro a b c d ha hb hc hd h
  rw [Finset.mem_coe, Finset.mem_map] at ha hb hc hd
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  have h' : a' + b' = c' + d' := by
    apply hf
    have h0 : f a' + f b' = f c' + f d' := h
    rw [map_add, map_add]
    exact h0
  rcases hS ha' hb' hc' hd' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr (Or.inl ⟨by rw [h1], by rw [h2]⟩)
  · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2]⟩)

private theorem transfer {A G : Type} [AddCommGroup A] [AddCommGroup G]
    [Fintype G] (f : A →+ G) (hf : Function.Injective f) {r : ℝ}
    (hs : ∃ S : Finset A, Green31.IsGroupSidon (S : Set A) ∧
      r ≤ (S.card : ℝ))
    (hr : 0 ≤ r)
    (hsize : (Fintype.card G : ℝ) ≤ (100 * r) ^ 2) :
    ∃ T : Finset G, Green31.IsGroupSidon (T : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (T.card : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := hs
  refine ⟨S.map ⟨f, hf⟩, sidon_embedding f hf S hS, ?_⟩
  rw [Finset.card_map]
  have hroot := Real.sqrt_le_sqrt hsize
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * r)] at hroot
  calc
    (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ)
        ≤ 0.01 * (100 * r) :=
      mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ = r := by ring
    _ ≤ (S.card : ℝ) := hcard

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ S : Finset (ZMod n), Green31.IsGroupSidon (S : Set (ZMod n)) ∧
      (0.25 : ℝ) * Real.sqrt (n : ℝ) ≤ (S.card : ℝ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    ∃ S : Finset (K × K), Green31.IsGroupSidon (S : Set (K × K)) ∧
      (Fintype.card K : ℝ) ≤ (S.card : ℝ)

def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ¬ IsAddCyclic G →
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n →+ G,
      Function.Injective f → 625 * n < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : (K × K) →+ G),
      Function.Injective f →
        10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_Green31_green_31_variants_abelian_R3.H2 := by
  classical
  intro h₁ h₂ h₃ G _ _ hG
  by_contra hnone
  apply hnone
  apply h₃ G hG
  · intro n hn f hf
    apply lt_of_not_ge
    intro hsize
    apply hnone
    refine transfer f hf (h₁ n hn)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_
    rw [← mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      show ((100 : ℝ) * 0.25) ^ 2 = 625 by norm_num]
    exact_mod_cast hsize
  · intro K _ _ f hf
    apply lt_of_not_ge
    intro hsize
    apply hnone
    refine transfer f hf (h₂ K) (Nat.cast_nonneg _) ?_
    rw [mul_pow, show (100 : ℝ) ^ 2 = 10000 by norm_num]
    exact_mod_cast hsize

end OMA.R_Green31_green_31_variants_abelian_R3_H2_R1
