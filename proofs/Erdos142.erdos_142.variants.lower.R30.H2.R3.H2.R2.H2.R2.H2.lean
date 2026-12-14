import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2

/-! Embed `B ⊆ [1, M]` into `ZMod (4 * M + 1)` by the natural cast (injective since `M < 4 * M + 1`).
If `x + i • d` lies in the image for all `i < k`, consecutive preimages differ by integers of size `< M`
that are all congruent to `d`; since `2 * M < 4 * M + 1` they all equal one integer `e`, and a nonzero `e`
would give a `k`-AP in `B` (reversed if `e < 0`), so `d = 0`. Hence only the `|B| ≤ M` pairs `(x, 0)` remain.
Proof drafted by proverW31 and finished by proverW35 (claude-code). -/

open Erdos142 Filter Finset

namespace OMA.ProverW35

theorem noapk (S : Set ℕ) (k : ℕ) (hk : 2 ≤ k) (hS : S.IsAPOfLengthFree (k : ℕ∞))
    (a d : ℕ) (hd : 0 < d) (h : ∀ n, n < k → a + n * d ∈ S) : False := by
  set t : Set ℕ := {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} with ht
  have htF : t = ↑((Finset.range k).image (fun n => a + n * d)) := by
    ext x
    simp only [ht, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt, exists_prop]
  have hsub : t ⊆ S := by
    intro x hx
    rw [htF] at hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact h n hn
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    simp only at hmn
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hap : t.IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_, rfl⟩
    show Set.encard t = _
    rw [htF, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  have h1 := hS t hsub hap
  have : (k : ℕ∞) ≤ (1 : ℕ) := by exact_mod_cast h1
  have := Nat.cast_le.mp this
  omega

theorem lift (k m : ℕ) [NeZero m] (hk : 2 ≤ k) (S : Finset ℕ) (L W : ℕ)
    (hbd : ∀ x ∈ S, L ≤ x ∧ x ≤ L + W) (hm : 2 * W < m)
    (hSfree : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) (a d : ZMod m)
    (h : ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ S.image (fun x : ℕ => (x : ZMod m))) :
    d = 0 := by
  have h' : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod m) = a + (i : ZMod m) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp (h i hi)
      exact ⟨x, fun _ => ⟨hxS, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using h'
  have hdiff : ∀ i, i + 1 < k → ((((y (i + 1) : ℤ) - y i : ℤ)) : ZMod m) = d := by
    intro i hi
    push_cast
    rw [(hy (i + 1) hi).2, (hy i (by omega)).2]
    push_cast
    ring
  set e : ℤ := (y 1 : ℤ) - y 0 with he
  have hstep : ∀ i, i + 1 < k → (y (i + 1) : ℤ) - y i = e := by
    intro i hi
    have b1 := hbd _ (hy (i + 1) hi).1
    have b2 := hbd _ (hy i (by omega)).1
    have b3 := hbd _ (hy 1 (by omega)).1
    have b4 := hbd _ (hy 0 (by omega)).1
    have hz : ((((y (i + 1) : ℤ) - y i) - e : ℤ) : ZMod m) = 0 := by
      rw [Int.cast_sub, hdiff i hi, he, hdiff 0 (by omega), sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hm' : (2 * (W : ℤ)) < m := by exact_mod_cast hm
    have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : c ≤ -1 := by omega
        have : (m : ℤ) * c ≤ -(m : ℤ) := by nlinarith
        zify at b1 b2 b3 b4
        omega
      · have : 1 ≤ c := by omega
        have : (m : ℤ) ≤ (m : ℤ) * c := by nlinarith
        zify at b1 b2 b3 b4
        omega
    rw [hc0, mul_zero] at hc
    linarith
  have hlin : ∀ i, i < k → (y i : ℤ) = y 0 + i * e := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := hstep i hi
      rw [ih (by omega)] at this
      push_cast
      linarith
  by_cases he0 : e = 0
  · have := hdiff 0 (by omega)
    rw [← this]
    have h10 : ((y (0 + 1) : ℤ) - y 0) = e := rfl
    rw [h10, he0, Int.cast_zero]
  · exfalso
    rcases lt_or_gt_of_ne he0 with hneg | hpos
    · set s := (-e).toNat with hs
      have hs' : (s : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      refine noapk (S : Set ℕ) k (by omega) hSfree (y (k - 1)) s (by omega) ?_
      intro n hn
      have hm := hy (k - 1 - n) (by omega)
      have hval : y (k - 1) + n * s = y (k - 1 - n) := by
        have h1 := hlin (k - 1) (by omega)
        have h2 := hlin (k - 1 - n) (by omega)
        have hk1 : ((k - 1 : ℕ) : ℤ) = ((k - 1 - n : ℕ) : ℤ) + n := by
          rw [← Nat.cast_add]; congr 1; omega
        zify
        rw [h1, h2, hs', hk1]
        ring
      rw [hval]
      exact hm.1
    · set s := e.toNat with hs
      have hs' : (s : ℤ) = e := Int.toNat_of_nonneg (by omega)
      refine noapk (S : Set ℕ) k (by omega) hSfree (y 0) s (by omega) ?_
      intro n hn
      have hval : y 0 + n * s = y n := by
        have h1 := hlin n hn
        zify
        rw [h1, hs']
      rw [hval]
      exact (hy n hn).1

theorem card_img (m : ℕ) (S : Finset ℕ) (L W : ℕ)
    (hbd : ∀ x ∈ S, L ≤ x ∧ x ≤ L + W) (hm : W < m) :
    (S.image (fun x : ℕ => (x : ZMod m))).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := hbd x hx; have hy' := hbd y hy
  simp only at hxy
  rw [ZMod.natCast_eq_natCast_iff'] at hxy
  have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
  have h2 : y % m + m * (y / m) = y := Nat.mod_add_div y m
  -- x ≡ y mod m and |x - y| ≤ W < m
  have hd : (m : ℤ) ∣ (x : ℤ) - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    exact hxy
  obtain ⟨c, hc⟩ := hd
  have hm' : (W : ℤ) < m := by exact_mod_cast hm
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : c ≤ -1 := by omega
      have : (m : ℤ) * c ≤ -(m : ℤ) := by nlinarith
      zify at hx' hy'
      omega
    · have : 1 ≤ c := by omega
      have : (m : ℤ) ≤ (m : ℤ) * c := by nlinarith
      zify at hx' hy'
      omega
  rw [hc0, mul_zero] at hc
  omega

theorem emb30 : ∀ k M : ℕ, 4 ≤ k → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
    (B : Set ℕ).IsAPOfLengthFree k → ∃ S : Finset (ZMod (4 * M + 1)), S.card = B.card ∧
      ((S ×ˢ (Finset.univ : Finset (ZMod (4 * M + 1)))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card ≤ M := by
  intro k M hk B hBsub hBfree
  haveI : NeZero (4 * M + 1) := ⟨by omega⟩
  have hbd : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 1 + (M - 1) := fun x hx => by
    have := Finset.mem_Icc.mp (hBsub hx); omega
  have hS := card_img (4 * M + 1) B 1 (M - 1) hbd (by omega)
  refine ⟨B.image (fun x : ℕ => (x : ZMod (4 * M + 1))), hS, ?_⟩
  have hBM : B.card ≤ M := by simpa using Finset.card_le_card hBsub
  calc ((B.image (fun x : ℕ => (x : ZMod (4 * M + 1))) ×ˢ
        (Finset.univ : Finset (ZMod (4 * M + 1)))).filter
        (fun p => ∀ i ∈ Finset.range k,
          p.1 + i • p.2 ∈ B.image (fun x : ℕ => (x : ZMod (4 * M + 1))))).card
      ≤ (B.image (fun x : ℕ => (x : ZMod (4 * M + 1))) ×ˢ
          ({0} : Finset (ZMod (4 * M + 1)))).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_product, Finset.mem_singleton]
        refine ⟨hp.1.1, ?_⟩
        refine lift k (4 * M + 1) (by omega) B 1 (M - 1) hbd (by omega) hBfree p.1 p.2 ?_
        intro i hi
        have := hp.2 i (Finset.mem_range.mpr hi)
        rwa [nsmul_eq_mul] at this
    _ = B.card := by rw [Finset.card_product, Finset.card_singleton, mul_one, hS]
    _ ≤ M := hBM

end OMA.ProverW35

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2.H2 :=
  OMA.ProverW35.emb30
