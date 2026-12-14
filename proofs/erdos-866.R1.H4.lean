import OMAReductions.R_erdos_866_R1

open Finset

lemma cube_pairs (X : Finset ℕ) :
    X.card * X.card ≤ 2 * ((X ×ˢ X).filter (fun p => p.1 < p.2)).card + X.card := by
  let P := (X ×ˢ X).filter (fun p => p.1 < p.2)
  have hs : X.offDiag ⊆ P ∪ P.image Prod.swap := by
    intro p hp
    obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hp
    rcases lt_or_gt_of_ne hn with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, h⟩, by simp⟩
  have hc := Finset.card_le_card hs
  have hu := Finset.card_union_le P (P.image Prod.swap)
  have hi := Finset.card_image_le (s := P) (f := Prod.swap)
  rw [Finset.offDiag_card] at hc
  dsimp [P] at *
  omega

lemma cube_fiber (X : Finset ℕ) (d : ℕ) :
    (((X ×ˢ X).filter (fun p => p.1 < p.2)).filter (fun p => p.2 - p.1 = d)).card ≤
      (X.filter (fun x => x + d ∈ X)).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1.1, by convert hp.1.1.2 using 1; omega⟩
  · intro p hp q hq he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    apply Prod.ext he
    omega

lemma cube_difference (X F : Finset ℕ) (N : ℕ)
    (hX : X ⊆ Finset.Icc 1 N) (hm : 4 * (F.card + 1) < X.card) :
    ∃ d, 0 < d ∧ d ∉ F ∧
      X.card ^ 2 ≤ 4 * N * (X.filter (fun x => x + d ∈ X)).card := by
  classical
  have hmN : X.card ≤ N := by
    simpa using Finset.card_le_card hX
  have hne : (Finset.Icc 1 N \ F).Nonempty := by
    by_contra h
    have he : Finset.Icc 1 N \ F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hs : Finset.Icc 1 N ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp he
    have hc := Finset.card_le_card hs
    simp only [Nat.card_Icc] at hc
    omega
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image
    (Finset.Icc 1 N \ F) (fun d => (X.filter (fun x => x + d ∈ X)).card) hne
  have hdm := Finset.mem_sdiff.mp hd
  refine ⟨d, (Finset.mem_Icc.mp hdm.1).1, hdm.2, ?_⟩
  let P := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let t := (X.filter (fun x => x + d ∈ X)).card
  have hc : P.card = ∑ e ∈ Finset.Icc 1 N, (P.filter (fun p => p.2 - p.1 = e)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    have hx := Finset.mem_Icc.mp (hX hp.1.1)
    have hy := Finset.mem_Icc.mp (hX hp.1.2)
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hb : P.card ≤ N * t + F.card * X.card := by
    rw [hc]
    calc
      _ ≤ ∑ e ∈ Finset.Icc 1 N, (t + if e ∈ F then X.card else 0) := by
        apply Finset.sum_le_sum
        intro e he
        have hf := cube_fiber X e
        by_cases heF : e ∈ F
        · have hh := Finset.card_filter_le X (fun x => x + e ∈ X)
          simp only [if_pos heF]
          exact hf.trans (by omega)
        · have hh := hmax e (Finset.mem_sdiff.mpr ⟨he, heF⟩)
          simp only [if_neg heF, add_zero]
          exact hf.trans hh
      _ = N * t + ∑ e ∈ Finset.Icc 1 N, if e ∈ F then X.card else 0 := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ N * t + F.card * X.card := by
        apply Nat.add_le_add_left
        calc
          _ = ((Finset.Icc 1 N).filter (fun e => e ∈ F)).card * X.card := by
            rw [← Finset.sum_filter]
            simp
          _ ≤ F.card * X.card := Nat.mul_le_mul_right _ (Finset.card_le_card (by
            intro e he
            exact (Finset.mem_filter.mp he).2))
  have hp := cube_pairs X
  change X.card * X.card ≤ 2 * P.card + X.card at hp
  change X.card ^ 2 ≤ 4 * N * t
  have hm' : 2 * (2 * F.card + 1) ≤ X.card := by omega
  nlinarith

lemma cube_exponent_nonneg (n : ℕ) : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hz : (0 : ℝ) < 2 ^ n := by positivity
  have hh : 1 / (2 : ℝ) ^ n ≤ 1 := (div_le_one hz).mpr hp
  linarith

lemma cube_power_identity (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 - 1 / (2 : ℝ) ^ (n + 1))) ^ 2 = x * x ^ (1 - 1 / (2 : ℝ) ^ n) := by
  have he : (1 - 1 / (2 : ℝ) ^ (n + 1)) * 2 = 1 + (1 - 1 / (2 : ℝ) ^ n) := by
    rw [pow_succ]
    field_simp
    ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num only [Nat.cast_ofNat]
  rw [he, Real.rpow_add' hx (by have := cube_exponent_nonneg n; linarith), Real.rpow_one]

lemma cube_density (k n N : ℕ) (X F : Finset ℕ)
    (hN : 1 ≤ N) (hX : X ⊆ Finset.Icc 1 N) (hF : F.card + n ≤ k)
    (hm : (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) < X.card) :
    ∃ c : ℕ, ∃ B : Finset ℕ, 0 < c ∧ B.card = n ∧
      (∀ d ∈ B, 0 < d ∧ d ∉ F) ∧
      ∀ S ⊆ B, c + ∑ d ∈ S, d ∈ X := by
  classical
  induction n generalizing X F with
  | zero =>
    have hpos : 0 < X.card := by
      have hposR : (0 : ℝ) < X.card := lt_of_le_of_lt (by positivity) hm
      exact_mod_cast hposR
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    refine ⟨c, ∅, (Finset.mem_Icc.mp (hX hc)).1, rfl, ?_, ?_⟩
    · simp
    · intro S hS
      have : S = ∅ := Finset.subset_empty.mp hS
      simpa [this] using hc
  | succ n ih =>
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) :=
      Real.one_le_rpow hNR (cube_exponent_nonneg _)
    have hm' : 4 * (F.card + 1) < X.card := by
      have hk : (4 * (F.card + 1) : ℝ) ≤ 4 * (k + 1) := by exact_mod_cast (by omega : 4 * (F.card + 1) ≤ 4 * (k + 1))
      have hmul : (4 * (k + 1) : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) :=
        le_mul_of_one_le_right (by positivity) hpow
      exact_mod_cast lt_of_le_of_lt (hk.trans hmul) hm
    obtain ⟨d, hdpos, hdF, hd⟩ := cube_difference X F N hX hm'
    let Y := X.filter (fun x => x + d ∈ X)
    have hY : Y ⊆ Finset.Icc 1 N := (Finset.filter_subset _ X).trans hX
    have hmY : (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) < Y.card := by
      have hdR : (X.card : ℝ) ^ 2 ≤ 4 * N * (Y.card : ℝ) := by exact_mod_cast hd
      have hid := cube_power_identity (N : ℝ) (by positivity) n
      have hp0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) := by positivity
      have hq0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) := by positivity
      by_contra hh
      have hh' : (Y.card : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) := le_of_not_gt hh
      have hsq : ((4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1))) ^ 2 < (X.card : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hm (by positivity) (by norm_num)
      have hbound := mul_le_mul_of_nonneg_left hh' (show (0 : ℝ) ≤ 4 * N by positivity)
      have hk4 : (4 : ℝ) ≤ 4 * (k + 1) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
      have hconst : (4 : ℝ) * (4 * (k + 1)) ≤ (4 * (k + 1)) ^ 2 := by nlinarith
      have hhconst := mul_le_mul_of_nonneg_right hconst
        (show (0 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) by positivity)
      rw [mul_pow, hid] at hsq
      nlinarith
    have hFn : (insert d F).card + n ≤ k := by rw [Finset.card_insert_of_notMem hdF]; omega
    obtain ⟨c, B, hc, hB, hBF, hcube⟩ := ih Y (insert d F) hY hFn hmY
    have hdB : d ∉ B := by
      intro h
      exact (hBF d h).2 (Finset.mem_insert_self _ _)
    refine ⟨c, insert d B, hc, by rw [Finset.card_insert_of_notMem hdB, hB], ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨hdpos, hdF⟩
      · exact ⟨(hBF e he).1, fun h => (hBF e he).2 (Finset.mem_insert_of_mem h)⟩
    · intro S hS
      by_cases hdS : d ∈ S
      · have hSB : S.erase d ⊆ B := by
          intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          exact (Finset.mem_insert.mp (hS he)).resolve_left hne
        have hh := (Finset.mem_filter.mp (hcube (S.erase d) hSB)).2
        have he := Finset.sum_erase_add S (fun e : ℕ => e) hdS
        convert hh using 1
        omega
      · have hSB : S ⊆ B := by
          intro e he
          rcases Finset.mem_insert.mp (hS he) with rfl | hh
          · exact False.elim (hdS he)
          · exact hh
        exact (Finset.mem_filter.mp (hcube S hSB)).1


open Filter Finset

lemma cube_to_sums (k : ℕ) (A D : Finset ℕ) (c : ℕ) (B : Finset ℕ)
    (hc : 0 < c) (hB : B.card = k)
    (hD : ∀ x ∈ D, 2 * x ∈ A)
    (hcube : ∀ S ⊆ B, c + ∑ d ∈ S, d ∈ D) :
    OMA.S_erdos_866.HasPairwiseSums k A := by
  classical
  let e : Fin k → ℕ := fun i => (B.orderIsoOfFin hB i).val
  have heB (i : Fin k) : e i ∈ B := (B.orderIsoOfFin hB i).property
  have he : Function.Injective e := by
    intro i j hij
    exact (B.orderIsoOfFin hB).injective (Subtype.ext hij)
  refine ⟨fun i => c + 2 * e i, ?_, ?_, ?_⟩
  · intro i j hij
    apply he
    dsimp at hij
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : e i ≠ e j := fun hh => (ne_of_lt hij) (he hh)
    have hp := hcube {e i, e j} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact heB i
      · exact heB j)
    rw [Finset.sum_pair hne] at hp
    have hh := hD _ hp
    convert hh using 1; ring

lemma cube_even_part (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * N)) :
    ∃ D : Finset ℕ, D ⊆ Finset.Icc 1 N ∧ A.card ≤ N + D.card ∧
      ∀ x ∈ D, 2 * x ∈ A := by
  let E := A.filter (fun x => x % 2 = 0)
  let O := A.filter (fun x => ¬ x % 2 = 0)
  let D := E.image (fun x => x / 2)
  have hED : D.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp at hxy
    omega
  have hO : O.card ≤ N := by
    rw [← OMA.R_erdos_866_R1.odd_card N]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA, hx⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_Icc.mp (hA hxA)
    rw [OMA.R_erdos_866_R1.odd_image]
    omega
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haA, he⟩ := Finset.mem_filter.mp ha
    have hb := Finset.mem_Icc.mp (hA haA)
    simp only [Finset.mem_Icc]
    omega
  · have hh := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 0)
    change E.card + O.card = A.card at hh
    omega
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haA, he⟩ := Finset.mem_filter.mp ha
    convert haA using 1
    omega

lemma cube_threshold (k N : ℕ) (hN : 1 ≤ N) :
    OMA.S_erdos_866.IsThreshold k N
      (⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ + 1) := by
  intro A hA hcard
  obtain ⟨D, hD, hcardD, hDA⟩ := cube_even_part N A hA
  have hceil := Nat.le_ceil ((4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k))
  have hsize : ⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ < D.card := by omega
  have hsizeR : ((⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ : ℕ) : ℝ) < D.card := by exact_mod_cast hsize
  obtain ⟨c, B, hc, hB, _, hcube⟩ := cube_density k k N D ∅ hN hD (by simp) (hceil.trans_lt hsizeR)
  exact cube_to_sums k A D c B hc hB hDA hcube

lemma H4_cube : ∀ k : ℕ, 3 ≤ k →
    Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g k N : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) := by
  intro k _
  apply Asymptotics.IsBigO.of_bound (4 * (k + 1) + 2 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hg : OMA.S_erdos_866.g k N ≤
      ⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ + 1 :=
    Nat.sInf_le (cube_threshold k N hN)
  have hgR : (OMA.S_erdos_866.g k N : ℝ) ≤
      (⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ : ℝ) + 1 := by exact_mod_cast hg
  have hc := Nat.ceil_lt_add_one
    (show (0 : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) by positivity)
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) :=
    Real.one_le_rpow (by exact_mod_cast hN) (cube_exponent_nonneg k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith


open Finset

lemma sphere_encode_inj (n d r : ℕ) {x y : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d r) (hy : y ∈ Behrend.sphere n d r)
    (he : Behrend.map (2 * d + 1) x = Behrend.map (2 * d + 1) y) : x = y := by
  apply Behrend.map_injOn _ _ he
  · intro i
    have := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  · intro i
    have := Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i
    omega

lemma sphere_encode_add (n d r : ℕ) {w x y z : Fin n → ℕ}
    (hw : w ∈ Behrend.sphere n d r) (hx : x ∈ Behrend.sphere n d r)
    (hy : y ∈ Behrend.sphere n d r) (hz : z ∈ Behrend.sphere n d r)
    (he : Behrend.map (2 * d + 1) w + Behrend.map (2 * d + 1) x =
      Behrend.map (2 * d + 1) y + Behrend.map (2 * d + 1) z) : w + x = y + z := by
  apply Behrend.map_injOn _ _ (by simpa only [map_add] using he)
  · intro i
    have h1 := Behrend.mem_box.mp (Behrend.sphere_subset_box hw) i
    have h2 := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    change w i + x i < 2 * d + 1
    omega
  · intro i
    have h1 := Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i
    have h2 := Behrend.mem_box.mp (Behrend.sphere_subset_box hz) i
    change y i + z i < 2 * d + 1
    omega

lemma sphere_rectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D u v : E) (R : ℝ)
    (hA : ‖A‖ = R) (hB : ‖B‖ = R) (hC : ‖C‖ = R) (hD : ‖D‖ = R)
    (hu : A - B = u) (hu' : C - D = u) (hv : A - C = v) :
    inner ℝ u v = 0 := by
  have hB' : B = A - u := by rw [← hu]; abel
  have hC' : C = A - v := by rw [← hv]; abel
  have hD' : D = A - u - v := by rw [← hu', hC']; abel
  have h1 := norm_sub_sq_real A u
  have h2 := norm_sub_sq_real A v
  have h3 := norm_sub_sq_real (A - u) v
  rw [inner_sub_left] at h3
  rw [← hB', hB, hA] at h1
  rw [← hC', hC, hA] at h2
  rw [← hD', ← hB', hD, hB] at h3
  nlinarith

lemma sphere_no_configuration (n d r : ℕ) (b : Fin (2 * n + 3) → ℕ)
    (hb : Function.Injective b)
    (hs : ∀ i j, i ≠ j → ∃ x ∈ Behrend.sphere n d r,
      b i + b j = 2 * (Behrend.map (2 * d + 1) x + 1)) : False := by
  classical
  have hex (i j : Fin (2 * n + 3)) : ∃ x : Fin n → ℕ,
      i ≠ j → x ∈ Behrend.sphere n d r ∧
        b i + b j = 2 * (Behrend.map (2 * d + 1) x + 1) := by
    by_cases hij : i = j
    · exact ⟨0, fun h => False.elim (h hij)⟩
    · obtain ⟨x, hx, he⟩ := hs i j hij
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
  choose x hx using hex
  let V : Fin (2 * n + 3) → Fin (2 * n + 3) → EuclideanSpace ℝ (Fin n) :=
    fun i j => WithLp.toLp 2 (fun t => (x i j t : ℝ))
  have hnorm (i j : Fin (2 * n + 3)) (hij : i ≠ j) : ‖V i j‖ = Real.sqrt r :=
    Behrend.norm_of_mem_sphere (hx i j hij).1
  have hsym (i j : Fin (2 * n + 3)) (hij : i ≠ j) : V i j = V j i := by
    have hh : x i j = x j i := sphere_encode_inj n d r (hx i j hij).1 (hx j i hij.symm).1 (by
      have h1 := (hx i j hij).2
      have h2 := (hx j i hij.symm).2
      omega)
    simp only [V, hh]
  have hrect (i j l t : Fin (2 * n + 3))
      (hij : i ≠ j) (hlt : l ≠ t) (hit : i ≠ t) (hlj : l ≠ j) :
      V i j + V l t = V i t + V l j := by
    have hh : x i j + x l t = x i t + x l j := sphere_encode_add n d r
      (hx i j hij).1 (hx l t hlt).1 (hx i t hit).1 (hx l j hlj).1 (by
        have h1 := (hx i j hij).2
        have h2 := (hx l t hlt).2
        have h3 := (hx i t hit).2
        have h4 := (hx l j hlj).2
        omega)
    ext a
    have ha := congrFun hh a
    change (x i j a : ℝ) + x l t a = (x i t a : ℝ) + x l j a
    exact_mod_cast ha
  let a : Fin (n + 1) → Fin (2 * n + 3) := fun i => ⟨i.val + 1, by omega⟩
  let c : Fin (n + 1) → Fin (2 * n + 3) := fun i => ⟨n + 2 + i.val, by omega⟩
  have ha0 (i) : a i ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 1 = 0 at hh
    omega
  have hc0 (i) : c i ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change n + 2 + i.val = 0 at hh
    omega
  have hac (i j) : a i ≠ c j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 1 = n + 2 + j.val at hh
    omega
  have hai : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [a] at hh
    omega
  have hci : Function.Injective c := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [c] at hh
    omega
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i => V (a i) 0 - V (c i) 0
  have hv (i) : v i ≠ 0 := by
    intro hi
    have he : V (a i) 0 = V (c i) 0 := sub_eq_zero.mp hi
    have hxe : x (a i) 0 = x (c i) 0 := by
      funext t
      have ht := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp t) he
      change (x (a i) 0 t : ℝ) = (x (c i) 0 t : ℝ) at ht
      exact_mod_cast ht
    have h1 := (hx (a i) 0 (ha0 i)).2
    have h2 := (hx (c i) 0 (hc0 i)).2
    rw [hxe] at h1
    exact hac i i (hb (by omega))
  have ho : Pairwise (fun i j => inner ℝ (v i) (v j) = 0) := by
    intro i j hij
    have haa : a i ≠ a j := fun h => hij (hai h)
    have hcc : c i ≠ c j := fun h => hij (hci h)
    apply sphere_rectangle (V (a i) (a j)) (V (c i) (a j))
      (V (a i) (c j)) (V (c i) (c j)) (v i) (v j) (Real.sqrt r)
      (hnorm _ _ haa) (hnorm _ _ (hac j i).symm)
      (hnorm _ _ (hac i j)) (hnorm _ _ hcc)
    · have hh := hrect (a i) (a j) (c i) 0 haa (hc0 i) (ha0 i) (hac j i).symm
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
    · have hh := hrect (a i) (c j) (c i) 0 (hac i j) (hc0 i) (ha0 i) hcc
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
    · have hh := hrect (a j) (a i) (c j) 0 haa.symm (hc0 j) (ha0 j) (hac i j).symm
      rw [hsym (a j) (a i) haa.symm, hsym (c j) (a i) (hac i j).symm] at hh
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
  have hind := linearIndependent_of_ne_zero_of_inner_eq_zero hv ho
  have hdim := hind.fintype_card_le_finrank
  rw [finrank_euclideanSpace] at hdim
  simp only [Fintype.card_fin] at hdim
  omega


open Finset

lemma sphere_free (n d r N k : ℕ) (hk : 4 * n + 6 ≤ k) :
    ¬ OMA.S_erdos_866.HasPairwiseSums k
      (((Finset.range N).image (fun i => 2 * i + 1)) ∪
        (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1))) := by
  classical
  rintro ⟨b, hb, _, hs⟩
  have hpair (i j : Fin k) (hij : i ≠ j) : b i + b j ∈
      ((Finset.range N).image (fun i => 2 * i + 1)) ∪
        (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1)) := by
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact hs i j hh
    · simpa only [Nat.add_comm] using hs j i hh
  obtain ⟨p, _, hp⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Finset.univ) (t := Finset.range 2) (f := fun i : Fin k => b i % 2)
    (b := (2 * n + 3 : ℕ)) (by intro i hi; simp [Nat.mod_lt _ (by omega : 0 < 2)])
    (by simp) (by simpa using (show 2 * (2 * n + 3) ≤ k by omega))
  obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq hp
  let e : Fin (2 * n + 3) → Fin k := fun i => (I.orderIsoOfFin hIc i).val
  have heI (i) : e i ∈ I := (I.orderIsoOfFin hIc i).property
  have hei : Function.Injective e := by
    intro i j hh
    exact (I.orderIsoOfFin hIc).injective (Subtype.ext hh)
  have hpar (i) : b (e i) % 2 = p := (Finset.mem_filter.mp (hI (heI i))).2
  apply sphere_no_configuration n d r (fun i => b (e i)) (hb.comp hei)
  intro i j hij
  have heij : e i ≠ e j := fun h => hij (hei h)
  have hm := hpair (e i) (e j) heij
  rcases Finset.mem_union.mp hm with ho | he
  · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ho
    have hpi := hpar i
    have hpj := hpar j
    omega
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp he
    exact ⟨x, hx, he.symm⟩

lemma sphere_value_lt (n d r : ℕ) (x : Fin n → ℕ) (hx : x ∈ Behrend.sphere n d r) :
    Behrend.map (2 * d + 1) x < (2 * d + 1) ^ n := by
  calc
    _ = ∑ i, x i * (2 * d + 1) ^ i.val := Behrend.map_apply _ _
    _ ≤ ∑ i : Fin n, d * (2 * d + 1) ^ i.val := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_right
      exact (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i).le
    _ < (2 * d + 1) ^ n := Behrend.sum_lt

lemma sphere_g_lower (n d r N k : ℕ) (hk : 4 * n + 6 ≤ k)
    (hN : (2 * d + 1) ^ n ≤ N) :
    (Behrend.sphere n d r).card < OMA.S_erdos_866.g k N := by
  classical
  let O := (Finset.range N).image (fun i => 2 * i + 1)
  let E := (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1))
  have hE : E.card = (Behrend.sphere n d r).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    apply sphere_encode_inj n d r hx hy
    dsimp at he
    omega
  have hd : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro a ho he
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ho
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp he
    omega
  apply OMA.R_erdos_866_R1.lt_g_of_witness k N (Behrend.sphere n d r).card (O ∪ E)
  · intro a ha
    rcases Finset.mem_union.mp ha with ho | he
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      have hh := sphere_value_lt n d r x hx
      simp only [Finset.mem_Icc]
      omega
  · rw [Finset.card_union_of_disjoint hd, hE, OMA.R_erdos_866_R1.odd_card]
  · exact sphere_free n d r N k hk

lemma sphere_g_lower_real (n d N k : ℕ) (hk : 4 * n + 6 ≤ k)
    (hN : (2 * d + 1) ^ n ≤ N) :
    (d ^ n : ℝ) / (n * d ^ 2 : ℝ) < (OMA.S_erdos_866.g k N : ℝ) := by
  obtain ⟨r, hr⟩ := Behrend.exists_large_sphere n d
  have hg := sphere_g_lower n d r N k hk hN
  have hgR : ((Behrend.sphere n d r).card : ℝ) < (OMA.S_erdos_866.g k N : ℝ) := by exact_mod_cast hg
  have hr' : (d ^ n : ℝ) / (n * d ^ 2 : ℝ) ≤ ((Behrend.sphere n d r).card : ℝ) := by exact_mod_cast hr
  exact hr'.trans_lt hgR


open Filter

lemma sphere_uniform_lower (n N k : ℕ) (hn : 3 ≤ n) (hk : 4 * n + 6 ≤ k)
    (hroot : (6 : ℝ) ≤ (N : ℝ) ^ (1 / (n : ℝ))) :
    (N : ℝ) ^ (1 - 2 / (n : ℝ)) ≤
      ((n : ℝ) * 6 ^ (n - 2)) * (OMA.S_erdos_866.g k N : ℝ) := by
  let q : ℝ := (N : ℝ) ^ (1 / (n : ℝ))
  let d : ℕ := ⌊q / 3⌋₊
  have hq0 : 0 ≤ q := by positivity
  have hq6 : 6 ≤ q := hroot
  have hdle : (d : ℝ) ≤ q / 3 := Nat.floor_le (by positivity)
  have hdlt : q / 3 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1R : (1 : ℝ) ≤ d := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast hd1R
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbase : (2 * d + 1 : ℝ) ≤ q := by linarith
  have hqle : q ≤ 6 * (d : ℝ) := by linarith
  have hqn : q ^ n = (N : ℝ) := by
    simpa only [q, one_div] using
      (Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ N by positivity) (by omega : n ≠ 0))
  have hbound : (2 * d + 1) ^ n ≤ N := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * d + 1 by positivity) hbase n
    rw [hqn] at hh
    exact_mod_cast hh
  have hg := sphere_g_lower_real n d N k hk hbound
  have hp : (d : ℝ) ^ n = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have hquot : (d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2) = (d : ℝ) ^ (n - 2) / n := by
    rw [hp]
    field_simp
  rw [hquot] at hg
  have hgood : (d : ℝ) ^ (n - 2) < (n : ℝ) * (OMA.S_erdos_866.g k N : ℝ) := by
    have hh := (div_lt_iff₀ hnpos).mp hg
    simpa only [mul_comm] using hh
  have hqp : q ^ (n - 2) = (N : ℝ) ^ (1 - 2 / (n : ℝ)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ N by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    field_simp
  have hpower := pow_le_pow_left₀ hq0 hqle (n - 2)
  rw [hqp, mul_pow] at hpower
  have hscale := mul_le_mul_of_nonneg_left hgood.le (show (0 : ℝ) ≤ 6 ^ (n - 2) by positivity)
  calc
    _ ≤ 6 ^ (n - 2) * (d : ℝ) ^ (n - 2) := hpower
    _ ≤ 6 ^ (n - 2) * ((n : ℝ) * (OMA.S_erdos_866.g k N : ℝ)) := hscale
    _ = _ := by ring

lemma H4_large : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) < (OMA.S_erdos_866.g k N : ℝ) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε + 3)
  have hn3R : (3 : ℝ) < n := by
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  have hn3 : 3 ≤ n := by exact_mod_cast hn3R.le
  have hnpos : (0 : ℝ) < n := by linarith
  have hδ : 0 < ε - 2 / (n : ℝ) := by
    have hh : 2 / ε < (n : ℝ) := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    have : 2 / (n : ℝ) < ε := (div_lt_iff₀ hnpos).mpr (by nlinarith)
    linarith
  refine ⟨4 * n + 6, ?_⟩
  intro k hk
  have hrootlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (n : ℝ))).comp tendsto_natCast_atTop_atTop
  have hgaplim : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε - 2 / (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hrootlim.eventually_gt_atTop 6,
    hgaplim.eventually_gt_atTop ((n : ℝ) * 6 ^ (n - 2))] with N hN hroot hgap
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlower := sphere_uniform_lower n N k hn3 hk hroot.le
  have hprod : (N : ℝ) ^ (ε - 2 / (n : ℝ)) * (N : ℝ) ^ (1 - ε) =
      (N : ℝ) ^ (1 - 2 / (n : ℝ)) := by
    rw [← Real.rpow_add hNR]
    congr 1
    ring
  have hh := mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hNR (1 - ε))
  rw [hprod] at hh
  have hC : (0 : ℝ) < (n : ℝ) * 6 ^ (n - 2) := by positivity
  exact (mul_lt_mul_iff_right₀ hC).mp (hh.trans_le hlower)

theorem OMA.solution : OMA.R_erdos_866_R1.H4 := by
  exact ⟨H4_cube, H4_large⟩
