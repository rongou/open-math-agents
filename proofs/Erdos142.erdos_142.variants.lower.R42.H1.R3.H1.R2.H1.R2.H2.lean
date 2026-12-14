import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2

/-! Embed an extremal `k`-AP-free `S ⊆ [1, N]` (`Nat.sSup_mem`) into `ZMod (2 * N)`; the cast is injective on
`[1, N]`, so the image has `r k N` elements. If a modular `k`-term progression `a + i d` lies in the
image, consecutive lifts differ by less than `N`, so the lifts form an integer progression in `S`;
`k`-AP-freeness forces `d = 0`, and then `i ↦ a + i d` is not injective. -/

open Erdos142

namespace OMA.ProverW31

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

theorem extremal (k N : ℕ) (hk : 1 ≤ k) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = r k N := by
  have hne : ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    rw [Finset.coe_empty, Set.subset_empty_iff] at ht
    subst ht
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast hk))
  have hbdd : BddAbove ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x} : Set ℕ) := by
    refine ⟨N, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS1, hS2, hS3⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS1, hS2, hS3⟩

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

theorem z42 : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∃ A : Finset (ZMod (2 * N)), r k N ≤ A.card ∧
    ¬ ∃ a d : ZMod (2 * N), Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (2 * N)) * d) ∧
      ∀ i : Fin k, a + (i.val : ZMod (2 * N)) * d ∈ A := by
  intro k N hk hN
  haveI : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨S, hSsub, hSfree, hScard⟩ := extremal k N (by omega)
  have hbd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 1 + (N - 1) := fun x hx => by
    have := Finset.mem_Icc.mp (hSsub hx); omega
  refine ⟨S.image (fun x : ℕ => (x : ZMod (2 * N))), ?_, ?_⟩
  · rw [card_img (2 * N) S 1 (N - 1) hbd (by omega), hScard]
  · rintro ⟨a, d, hinj, h⟩
    have hd := lift k (2 * N) (by omega) S 1 (N - 1) hbd (by omega) hSfree a d
      (fun i hi => h ⟨i, hi⟩)
    have h01 := @hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [hd])
    simp at h01

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2.H2 := OMA.ProverW31.z42
