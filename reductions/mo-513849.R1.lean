import OMAStatements.S_mo_513849

/-!
# Finite density obstructions for ternary chromatic Ramsey colorings

Credit: @gearashi

At positive limiting density, the extremal densities at k and k − s become
arbitrarily close for bounded s. Consequently every vertex set avoiding s
colors is at most a prescribed factor larger than an average signature fiber.
This applies simultaneously to every choice of the deleted colors. Moreover,
every color graph requires all three vertex colors. The remaining finite
problems distinguish colorings with a monochromatic five-cycle from those
whose individual color graphs have odd girth at least seven.
-/

namespace OMA.R_mo_513849_R1
open Finset Filter OMA.S_mo_513849
open scoped Topology

private theorem bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, proper⟩ := h
  choose f hf using proper
  have injective : Function.Injective (fun (v : Fin n) (i : Fin k) => f i v) := by
    intro x y eq
    by_contra ne
    exact hf (c x y) x y ne rfl (congrFun eq (c x y))
  simpa using Fintype.card_le_of_injective _ injective

private theorem bounded (j k : ℕ) : BddAbove {n | Good j k n} :=
  ⟨j^k, fun _ h => bound h⟩

private theorem attained (j k : ℕ) : Good j k (F j k) := by
  have zero : Good j k 0 :=
    ⟨(fun x => Fin.elim0 x), (fun x => Fin.elim0 x), (fun _ x => Fin.elim0 x),
      fun _ => ⟨Fin.elim0, fun x => Fin.elim0 x⟩⟩
  exact Nat.sSup_mem ⟨0, zero⟩ (bounded j k)

private theorem restrict_colors {j k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (proper : ∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y)
    (I : Finset (Fin k)) (S : Finset (Fin n)) (room : I.card < k)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) : Good j (k - I.card) S.card := by
  classical
  let vertices : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let colors : ↥(Iᶜ) ≃ Fin (k-I.card) := Fintype.equivFinOfCardEq (by simp)
  let recolor (i : Fin k) : Fin (k-I.card) :=
    if hi : i ∈ I then ⟨0, by omega⟩ else colors ⟨i, mem_compl.mpr hi⟩
  have distinct {x y : Fin S.card} (hne : x ≠ y) :
      (vertices x : Fin n) ≠ vertices y := fun he => hne (vertices.injective (Subtype.ext he))
  have original {x y : Fin S.card} (hne : x ≠ y) {i : Fin (k-I.card)}
      (h : recolor (c (vertices x) (vertices y)) = i) :
      c (vertices x) (vertices y) = (colors.symm i).1 := by
    subst i
    simp [recolor, avoid _ (vertices x).2 _ (vertices y).2 (distinct hne)]
  refine ⟨fun x y => recolor (c (vertices x) (vertices y)), ?_, ?_, ?_⟩
  · exact fun x y => congrArg recolor (symm _ _)
  · rintro i x y z xy yz xz ⟨hxy, hyz, hxz⟩
    exact tri _ _ _ _ (distinct xy) (distinct yz) (distinct xz)
      ⟨original xy hxy, original yz hyz, original xz hxz⟩
  · intro i
    obtain ⟨f, hf⟩ := proper (colors.symm i).1
    exact ⟨fun x => f (vertices x), fun x y ne h => hf _ _ (distinct ne) (original ne h)⟩


private theorem step (k : ℕ) : F 3 (k+2) ≤ 3 * F 3 (k+1) := by
  classical
  obtain ⟨c, hs, ht, hp⟩ := attained 3 (k+2)
  let i : Fin (k+2) := 0
  obtain ⟨f, hf⟩ := hp i
  have each (z : Fin 3) : (univ.filter (fun x => f x = z)).card ≤ F 3 (k+1) := by
    let S := univ.filter (fun x => f x = z)
    have avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ ({i} : Finset _) := by
      intro x hx y hy ne h
      exact hf _ _ ne (by simpa using h) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    apply le_csSup (bounded 3 (k+1))
    simpa [S] using restrict_colors c hs ht hp {i} S (by simp) avoid
  calc
    F 3 (k+2) = ∑ z : Fin 3, (univ.filter (fun x => f x = z)).card := by
      simpa using card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp [Set.MapsTo])
    _ ≤ ∑ _z : Fin 3, F 3 (k+1) := sum_le_sum fun z _ => each z
    _ = 3 * F 3 (k+1) := by simp

private theorem density_antitone : Antitone (fun k : ℕ => (F 3 (k+1) : ℝ) / 3^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : (F 3 (k+2) : ℝ) ≤ 3 * (F 3 (k+1) : ℝ) := by exact_mod_cast step k
  change (F 3 (k+2) : ℝ) / 3^(k+1+1) ≤ (F 3 (k+1) : ℝ) / 3^(k+1)
  rw [pow_succ (3 : ℝ) (k+1), mul_comm ((3:ℝ)^(k+1)) 3, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).2 (by linarith)) (by positivity)

/-- Rule out dense colorings with nearly maximal density on every bounded color deletion
when some color graph has a five-cycle. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ (b : ℕ) (η : ℝ), 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), I.card ≤ b →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (S.card : ℝ) / 3 ^ (k-I.card) ≤ (1+η) * ((n : ℝ) / 3 ^ k)) →
    (∀ i, ¬ ∃ f : Fin n → Fin 2, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) → False

/-- Rule out dense colorings with nearly maximal density on every bounded color deletion
when all color graphs have no five-cycle. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ (b : ℕ) (η : ℝ), 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), I.card ≤ b →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (S.card : ℝ) / 3 ^ (k-I.card) ≤ (1+η) * ((n : ℝ) / 3 ^ k)) →
    (∀ i, ¬ ∃ f : Fin n → Fin 2, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ¬ (∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) → False

theorem main : H1 → H2 → type_of% @OMA.S_mo_513849.main := by
  intro withCycle withoutCycle
  refine ⟨3, by decide, ?_⟩
  let D (k : ℕ) := (F 3 (k+1) : ℝ) / 3^(k+1)
  let L := ⨅ k, D k
  have nonneg (k) : 0 ≤ D k := by dsimp [D]; positivity
  have bdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨k, rfl⟩; exact nonneg k⟩
  have lim : Tendsto D atTop (𝓝 L) := tendsto_atTop_ciInf density_antitone bdd
  have low (k) : L ≤ D k := ciInf_le bdd k
  suffices hz : L = 0 by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [D, hz, Nat.cast_ofNat] using lim
  by_contra hn
  have pos : 0 < L := lt_of_le_of_ne (le_ciInf nonneg) (Ne.symm hn)
  obtain ⟨b₁, η₁, pos₁, K₁, bad₁⟩ := withCycle L pos
  obtain ⟨b₂, η₂, pos₂, K₂, bad₂⟩ := withoutCycle L pos
  let η := min (min η₁ η₂) (1/4)
  have hη : 0 < η := lt_min (lt_min pos₁ pos₂) (by norm_num)
  have near : ∃ p, D p < (1+η)*L := by
    by_contra! h
    have hl : (1+η)*L ≤ L := le_ciInf h
    nlinarith
  obtain ⟨p, small⟩ := near
  let limit := max (max b₁ b₂) 1
  let k := max K₁ K₂ + limit + p + 1
  let n := F 3 k
  have hk : 0 < k := by dsimp [k]; omega
  have dense : L ≤ (n : ℝ) / 3^k := by
    simpa only [D, Nat.sub_add_cancel hk] using low (k-1)
  obtain ⟨c, hs, ht, hp⟩ := attained 3 k
  have sections {b : ℕ} {e : ℝ} (hb : b ≤ limit) (he : η ≤ e)
      (I : Finset (Fin k)) (S : Finset (Fin n)) (hI : I.card ≤ b)
      (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) :
      (S.card : ℝ) / 3^(k-I.card) ≤ (1+e) * ((n : ℝ) / 3^k) := by
    let r := k-I.card
    have hr : p+1 ≤ r := by dsimp [r, k]; omega
    have room : I.card < k := by dsimp [k]; omega
    have less : S.card ≤ F 3 r := le_csSup (bounded 3 r) (restrict_colors c hs ht hp I S room avoid)
    calc
      (S.card : ℝ) / 3^r ≤ (F 3 r : ℝ) / 3^r := by gcongr
      _ = D (r-1) := by simp only [D, Nat.sub_add_cancel (show 1 ≤ r by omega)]
      _ ≤ D p := density_antitone (show p ≤ r-1 by omega)
      _ ≤ (1+η)*L := small.le
      _ ≤ (1+e)*((n : ℝ) / 3^k) := by gcongr; linarith
  have noBinary (i : Fin k) : ¬ ∃ f : Fin n → Fin 2, ∀ x y, x ≠ y → c x y = i → f x ≠ f y := by
    rintro ⟨f, hf⟩
    let fiber (z : Fin 2) := univ.filter (fun x => f x = z)
    have size (z : Fin 2) : 12 * ((fiber z).card : ℝ) ≤ 5 * n := by
      have avoid : ∀ x ∈ fiber z, ∀ y ∈ fiber z, x ≠ y → c x y ∉ ({i} : Finset _) := by
        intro x hx y hy ne h
        exact hf _ _ ne (by simpa using h) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have h := sections (le_max_right _ _) (min_le_right _ _) {i} (fiber z) (by simp) avoid
      simp only [card_singleton] at h
      have power : (3:ℝ)^k = 3^(k-1) * 3 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      have rescaled : (3 * ((fiber z).card : ℝ)) / 3^k ≤ ((1 + 1/4) * (n : ℝ)) / 3^k := by
        calc
          _ = ((fiber z).card : ℝ) / 3^(k-1) := by rw [power]; field_simp
          _ ≤ _ := by simpa only [mul_div_assoc] using h
      have cancelled := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 3^k)).mp rescaled
      linarith
    have parts : (fiber 0).card + (fiber 1).card = n := by
      simpa [fiber, Fin.sum_univ_two] using
        (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp [Set.MapsTo])).symm
    have parts' : ((fiber 0).card : ℝ) + (fiber 1).card = n := by exact_mod_cast parts
    have hn : (0 : ℝ) < n := by
      by_contra! hn
      have hz : n = 0 := by exact_mod_cast (le_antisymm hn (by positivity))
      simp [hz] at dense
      linarith
    linarith [size 0, size 1]
  by_cases cycle : ∃ (i : Fin k) (v : Fin 5 ↪ Fin n), ∀ t, c (v t) (v (t+1)) = i
  · exact bad₁ k n c (by dsimp [k]; omega) dense hs ht hp
      (sections ((le_max_left _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _))) noBinary cycle
  · exact bad₂ k n c (by dsimp [k]; omega) dense hs ht hp
      (sections ((le_max_right _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _))) noBinary cycle


end OMA.R_mo_513849_R1
