import OMAStatements.S_mo_345324
import Mathlib

namespace OMA.W262

open OMA.S_mo_345324

theorem stepA {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (hsub : IsCubeSubgraph V E) (x : Vertex n) :
    ∑ i : Fin n, (V.filter (fun y => E x y = true ∧ x i ≠ y i)).card = degree V E x := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  unfold degree
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hE : E x y = true
  · have hd := (hsub.2 x y hE).2.2
    unfold S_mo_345324.hammingDist at hd
    rw [Finset.card_filter] at hd
    simp only [hE, true_and, if_true]
    exact hd
  · simp [hE]

theorem stepB {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (b : Vertex n) (i : Fin n) :
    boundary V E (V.filter (fun x => x i ≠ b i)) ≤
      ∑ x ∈ V, (V.filter (fun y => E x y = true ∧ x i ≠ y i)).card := by
  unfold boundary
  calc _ ≤ ∑ x ∈ V.filter (fun x => x i ≠ b i),
        (V.filter (fun y => E x y = true ∧ x i ≠ y i)).card := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hx hy ⊢
        refine ⟨hy.1.1, hy.2, ?_⟩
        have : y i = b i := by
          by_contra hne
          exact hy.1.2 ⟨hy.1.1, hne⟩
        rw [this]; exact hx.2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem stepC {n : ℕ} (V : Finset (Vertex n)) (b : Vertex n) :
    ∑ i : Fin n, (V.filter (fun x => x i ≠ b i)).card = ∑ x ∈ V, S_mo_345324.hammingDist x b := by
  unfold S_mo_345324.hammingDist
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

theorem key {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool) (D : ℕ) (h : ℚ)
    (hsub : IsCubeSubgraph V E) (hdeg : ∀ x ∈ V, degree V E x ≤ D) (hexp : Expands V E h) :
    ∃ b : Vertex n, h * (∑ x ∈ V, S_mo_345324.hammingDist x b : ℕ) ≤ (D * V.card : ℕ) := by
  classical
  let b : Vertex n := fun i => decide (V.card < 2 * (V.filter (fun x => x i = true)).card)
  refine ⟨b, ?_⟩
  have hD : ∀ i : Fin n, h * ((V.filter (fun x => x i ≠ b i)).card : ℚ) ≤
      (boundary V E (V.filter (fun x => x i ≠ b i)) : ℚ) := by
    intro i
    rcases Nat.eq_zero_or_pos (V.filter (fun x => x i ≠ b i)).card with h0 | hpos
    · rw [h0]; simp
    apply hexp _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hpos
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := V) (fun x : Vertex n => x i = true)
    by_cases hb : b i = true
    · have hlt : V.card < 2 * (V.filter (fun x => x i = true)).card := by
        simpa [b] using hb
      have : V.filter (fun x => x i ≠ b i) = V.filter (fun x => ¬ (x i = true)) := by
        ext x; simp [hb]
      rw [this]; omega
    · have hlt : ¬ V.card < 2 * (V.filter (fun x => x i = true)).card := by
        simpa [b] using hb
      have hb' : b i = false := by simpa using hb
      have : V.filter (fun x => x i ≠ b i) = V.filter (fun x => x i = true) := by
        ext x; simp [hb']
      rw [this]; omega
  have hnat : ∑ i : Fin n, boundary V E (V.filter (fun x => x i ≠ b i)) ≤ D * V.card := by
    calc _ ≤ ∑ i : Fin n, ∑ x ∈ V, (V.filter (fun y => E x y = true ∧ x i ≠ y i)).card :=
          Finset.sum_le_sum (fun i _ => stepB V E b i)
      _ = ∑ x ∈ V, ∑ i : Fin n, (V.filter (fun y => E x y = true ∧ x i ≠ y i)).card :=
          Finset.sum_comm
      _ = ∑ x ∈ V, degree V E x := Finset.sum_congr rfl (fun x _ => stepA V E hsub x)
      _ ≤ ∑ x ∈ V, D := Finset.sum_le_sum hdeg
      _ = D * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← stepC V b]
  push_cast
  rw [Finset.mul_sum]
  calc _ ≤ ∑ i : Fin n, (boundary V E (V.filter (fun x => x i ≠ b i)) : ℚ) :=
        Finset.sum_le_sum (fun i _ => hD i)
    _ ≤ _ := by exact_mod_cast hnat

end OMA.W262

namespace OMA.W262

open OMA.S_mo_345324

theorem ball {n : ℕ} (b : Vertex n) (R : ℕ) :
    (Finset.univ.filter (fun x : Vertex n => S_mo_345324.hammingDist x b ≤ R)).card ≤ (n + 1) ^ R := by
  classical
  let g : (Fin R → Option (Fin n)) → Vertex n :=
    fun f i => xor (b i) (decide (∃ j, f j = some i))
  have hsub : Finset.univ.filter (fun x : Vertex n => S_mo_345324.hammingDist x b ≤ R) ⊆
      Finset.univ.image g := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let Dset := Finset.univ.filter (fun i => x i ≠ b i)
    have hD : Dset.card ≤ R := hx
    let l := Dset.toList
    have hl : l.length ≤ R := by simp [l, hD]
    refine Finset.mem_image.mpr ⟨fun j => l[j.val]?, Finset.mem_univ _, ?_⟩
    funext i
    have hiff : (∃ j : Fin R, l[j.val]? = some i) ↔ x i ≠ b i := by
      constructor
      · rintro ⟨j, hj⟩
        have : i ∈ l := List.mem_iff_getElem?.mpr ⟨j.val, hj⟩
        simpa [l, Dset] using this
      · intro hne
        have : i ∈ l := by simpa [l, Dset] using hne
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp this
        have hk2 : k < l.length := by
          rcases (List.getElem?_eq_some_iff.mp hk) with ⟨h1, _⟩
          exact h1
        exact ⟨⟨k, by omega⟩, hk⟩
    show xor (b i) (decide (∃ j : Fin R, l[j.val]? = some i)) = x i
    rw [decide_eq_decide.mpr hiff]
    have hbool : ∀ u w : Bool, xor u (decide (w ≠ u)) = w := by decide
    exact hbool (b i) (x i)
  calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin R → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ R := by simp

end OMA.W262

namespace OMA.W262

open OMA.S_mo_345324

theorem sizeBound {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool) (D : ℕ)
    (h : ℚ) (hh : 0 < h)
    (hsub : IsCubeSubgraph V E) (hdeg : ∀ x ∈ V, degree V E x ≤ D) (hexp : Expands V E h) :
    V.card ≤ 2 * (n + 1) ^ (⌈2 * (D : ℚ) / h⌉₊) := by
  classical
  obtain ⟨b, hb⟩ := key V E D h hsub hdeg hexp
  set R := ⌈2 * (D : ℚ) / h⌉₊ with hR
  have hRge : 2 * (D : ℚ) / h ≤ R := Nat.le_ceil _
  have hRh : 2 * (D : ℚ) ≤ h * R := by
    rw [div_le_iff₀ hh] at hRge; linarith
  set B := V.filter (fun x => S_mo_345324.hammingDist x b ≤ R)
  set C := V.filter (fun x => ¬ S_mo_345324.hammingDist x b ≤ R)
  have hsplit : B.card + C.card = V.card :=
    Finset.card_filter_add_card_filter_not _
  have hB : B.card ≤ (n + 1) ^ R := by
    refine le_trans (Finset.card_le_card ?_) (ball b R)
    intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hC : (R + 1) * C.card ≤ ∑ x ∈ V, S_mo_345324.hammingDist x b := by
    calc (R + 1) * C.card = ∑ x ∈ C, (R + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ C, S_mo_345324.hammingDist x b := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [C, Finset.mem_filter] at hx
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hCq : ((R : ℚ) + 1) * C.card ≤ ((∑ x ∈ V, S_mo_345324.hammingDist x b : ℕ) : ℚ) := by
    exact_mod_cast hC
  have hbq : h * ((∑ x ∈ V, S_mo_345324.hammingDist x b : ℕ) : ℚ) ≤ (D : ℚ) * V.card := by
    exact_mod_cast hb
  have h2C : 2 * C.card ≤ V.card := by
    by_contra hcon
    push Not at hcon
    have hc1 : (V.card : ℚ) + 1 ≤ 2 * C.card := by exact_mod_cast hcon
    have hsplitq : (B.card : ℚ) + C.card = V.card := by exact_mod_cast hsplit
    have hC0 : (1 : ℚ) ≤ C.card := by
      have : 1 ≤ C.card := by omega
      exact_mod_cast this
    have hD0 : (0 : ℚ) ≤ D := Nat.cast_nonneg D
    have e1 : h * (((R : ℚ) + 1) * C.card) ≤ (D : ℚ) * V.card := by
      have := mul_le_mul_of_nonneg_left hCq hh.le
      linarith
    nlinarith
  omega

theorem disproof_core : ¬ (type_of% @OMA.S_mo_345324.main) := by
  rintro ⟨D, h, c, hh, hc, N0, H⟩
  set R := ⌈2 * (D : ℚ) / h⌉₊
  have hcr : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt R hcr
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ R / (c : ℝ) ^ m < 1 / 2 ^ (R + 1) ∧ N0 + 1 ≤ m := by
    refine (hlim.eventually (gt_mem_nhds (by positivity))).and (Filter.eventually_ge_atTop _)
  obtain ⟨m, hm1, hm2⟩ := hev.exists
  obtain ⟨V, E, hsub, hcard, hdeg, hexp⟩ := H m (by omega)
  have hb : V.card ≤ 2 * (m + 1) ^ R := sizeBound V E D h hh hsub hdeg hexp
  have hbr : ((V.card : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ R := by exact_mod_cast hb
  have hcardr : (c : ℝ) ^ m ≤ ((V.card : ℕ) : ℝ) := by exact_mod_cast hcard
  have hm0 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hpow : ((m : ℝ) + 1) ^ R ≤ 2 ^ R * (m : ℝ) ^ R := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) R
  have hcpos : 0 < (c : ℝ) ^ m := by positivity
  rw [div_lt_iff₀ hcpos] at hm1
  have h2 : (2 : ℝ) ^ (R + 1) * (1 / 2 ^ (R + 1) * (c : ℝ) ^ m) = (c : ℝ) ^ m := by
    field_simp
  have h3 : (2 : ℝ) ^ (R + 1) = 2 * 2 ^ R := by rw [pow_succ]; ring
  have h4 : (0 : ℝ) < 2 ^ R := by positivity
  have h5 : 2 * 2 ^ R * (m : ℝ) ^ R < 2 * 2 ^ R * (1 / 2 ^ (R + 1) * (c : ℝ) ^ m) :=
    mul_lt_mul_of_pos_left hm1 (by positivity)
  rw [← h3, h2] at h5
  rw [h3] at h5
  linarith

end OMA.W262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345324.main) := OMA.W262.disproof_core
