import OMAStatements.S_mo_498503

namespace OMA.S_mo_498503

-- ============================================================================
-- 1. Bilinearity of Lattice Pairing and Basic Lattice Identities
-- ============================================================================

private lemma foldr_add_zero {α : Type} :
    ∀ (l : List α), (l.map (fun _ => (0 : Int))).foldr (· + ·) 0 = 0
  | [] => rfl
  | _ :: l => by simp [foldr_add_zero l]

private lemma list_ofFn_eq_map {d : Nat} (f : Fin d → Int) :
    List.ofFn f = (List.ofFn (fun i : Fin d => i)).map f := by
  rw [List.map_ofFn]
  rfl

private lemma pair_zero_left {d : Nat} (u : Lat d) : pair latZero u = 0 := by
  unfold pair latZero
  rw [list_ofFn_eq_map]
  have hcongr : (List.ofFn (fun i : Fin d => i)).map (fun i => (0 : Int) * u i) =
      (List.ofFn (fun i : Fin d => i)).map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro i _
    exact Int.zero_mul (u i)
  rw [hcongr]
  exact foldr_add_zero _

private lemma pair_add_left {d : Nat} (a b u : Lat d) :
    pair (latAdd a b) u = pair a u + pair b u := by
  unfold pair latAdd
  rw [list_ofFn_eq_map, list_ofFn_eq_map, list_ofFn_eq_map]
  have haux : ∀ (l : List (Fin d)),
      (l.map (fun i => (a i + b i) * u i)).foldr (· + ·) 0 =
      (l.map (fun i => a i * u i)).foldr (· + ·) 0 +
      (l.map (fun i => b i * u i)).foldr (· + ·) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.foldr_cons]; rw [ih, Int.add_mul]; omega
  exact haux (List.ofFn (fun i : Fin d => i))

private lemma pair_sub_left {d : Nat} (a b u : Lat d) :
    pair (latSub a b) u = pair a u - pair b u := by
  unfold pair latSub
  rw [list_ofFn_eq_map, list_ofFn_eq_map, list_ofFn_eq_map]
  have haux : ∀ (l : List (Fin d)),
      (l.map (fun i => (a i - b i) * u i)).foldr (· + ·) 0 =
      (l.map (fun i => a i * u i)).foldr (· + ·) 0 -
      (l.map (fun i => b i * u i)).foldr (· + ·) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.foldr_cons]; rw [ih, Int.sub_mul]; omega
  exact haux (List.ofFn (fun i : Fin d => i))

private lemma pair_neg_left {d : Nat} (a u : Lat d) :
    pair (latNeg a) u = -pair a u := by
  unfold pair latNeg
  rw [list_ofFn_eq_map, list_ofFn_eq_map]
  have haux : ∀ (l : List (Fin d)),
      (l.map (fun i => (-a i) * u i)).foldr (· + ·) 0 =
      -((l.map (fun i => a i * u i)).foldr (· + ·) 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.foldr_cons]; rw [ih, Int.neg_mul]; omega
  exact haux (List.ofFn (fun i : Fin d => i))

private lemma latSub_self {d : Nat} (a : Lat d) : latSub a a = latZero := by
  funext i; change a i - a i = 0; omega

private lemma isSubLat_zero (d : Nat) : IsSubLat (zeroSubLat d) :=
  ⟨rfl,
   fun _ _ ha hb => by funext i; rw [ha, hb]; rfl,
   fun _ ha => by funext i; rw [ha]; rfl⟩

private lemma isSubLat_full (d : Nat) : IsSubLat (fullSubLat d) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

private lemma isSubLat_even : IsSubLat evenSubLat :=
  ⟨⟨0, rfl⟩,
   fun a b ⟨ta, hta⟩ ⟨tb, htb⟩ => ⟨ta + tb, by
     change a ⟨0, Nat.zero_lt_one⟩ + b ⟨0, Nat.zero_lt_one⟩ = 2 * (ta + tb); omega⟩,
   fun a ⟨ta, hta⟩ => ⟨-ta, by
     change -a ⟨0, Nat.zero_lt_one⟩ = 2 * (-ta); omega⟩⟩

-- ============================================================================
-- 2. Part 1: Main Classification Theorem Pic^G(X_Sigma) ~= SF(Sigma) / lin(K)
-- ============================================================================

private lemma toBundle_valid {d k : Nat} (F : Fan d k) (K : Lat d → Prop) (hK : IsSubLat K)
    (m : Fin k → Lat d) (hm : IsSupportFn F m) :
    IsEqvToricBundle F K (toBundle m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j u hu
    change pair (latSub (m i) (m j)) u = 0
    rw [pair_sub_left, hm i j u hu]
    omega
  · intro i j l
    funext idx
    change (m i idx - m j idx) + (m j idx - m l idx) = m i idx - m l idx
    omega
  · intro i j
    change K (latSub (latSub (m i) (m j)) (latSub (m i) (m j)))
    rw [latSub_self]
    exact hK.1

private lemma toBundle_surjective {d k : Nat} (hk : 0 < k) (F : Fan d k)
    (K : Lat d → Prop) (B : ToricCocycle d k) (hB : IsEqvToricBundle F K B) :
    ∃ m : Fin k → Lat d, IsSupportFn F m ∧ EqvIso F K (toBundle m) B := by
  let i0 : Fin k := ⟨0, hk⟩
  let m : Fin k → Lat d := fun i => latAdd (B.g i i0) (B.w i0)
  have hm_diff : ∀ i j, latSub (m i) (m j) = B.g i j := by
    intro i j
    have hcoc := hB.2.1 i j i0
    funext idx
    have c := congrFun hcoc idx
    change (B.g i i0 idx + B.w i0 idx) - (B.g j i0 idx + B.w i0 idx) = B.g i j idx
    change B.g i j idx + B.g j i0 idx = B.g i i0 idx at c
    omega
  have hm_sf : IsSupportFn F m := by
    intro i j u hu
    have h0 : pair (latSub (m i) (m j)) u = 0 := by
      rw [hm_diff i j]
      exact hB.1 i j u hu
    rw [pair_sub_left] at h0
    omega
  refine ⟨m, hm_sf, sfZero, ?_, ?_, ?_⟩
  · intro i u _
    exact pair_zero_left u
  · intro i j
    change B.g i j = latSub (latAdd (latSub (m i) (m j)) latZero) latZero
    rw [hm_diff i j]
    funext idx
    change B.g i j idx = (B.g i j idx + 0) - 0
    omega
  · intro i
    have hcompat := hB.2.2 i i0
    have heq : latSub (latSub (B.w i) (m i)) latZero =
        latSub (latSub (B.w i) (B.w i0)) (B.g i i0) := by
      funext idx
      change (B.w i idx - (B.g i i0 idx + B.w i0 idx)) - 0 = (B.w i idx - B.w i0 idx) - B.g i i0 idx
      omega
    change K (latSub (latSub (B.w i) (m i)) latZero)
    rw [heq]
    exact hcompat

private lemma toBundle_iso_iff {d k : Nat} (hk : 0 < k) (F : Fan d k) (K : Lat d → Prop)
    (m₁ m₂ : Fin k → Lat d) :
    EqvIso F K (toBundle m₁) (toBundle m₂) ↔
      ∃ c : Lat d, K c ∧ SFEquiv F m₂ (sfAdd m₁ (constSF c)) := by
  constructor
  · rintro ⟨h, hcone, hcob, hw⟩
    let i0 : Fin k := ⟨0, hk⟩
    let c : Lat d := latSub (latSub (m₂ i0) (m₁ i0)) (h i0)
    have hc_mem : K c := hw i0
    have hc_eq : ∀ i, latSub (latSub (m₂ i) (m₁ i)) (h i) = c := by
      intro i
      have h1 := hcob i i0
      funext idx
      have c1 := congrFun h1 idx
      change (m₂ i idx - m₁ i idx) - h i idx = (m₂ i0 idx - m₁ i0 idx) - h i0 idx
      change m₂ i idx - m₂ i0 idx = ((m₁ i idx - m₁ i0 idx) + h i idx) - h i0 idx at c1
      omega
    refine ⟨c, hc_mem, ?_⟩
    intro i u hu
    have hdiff : m₂ i = latAdd (latAdd (m₁ i) c) (h i) := by
      have hi := hc_eq i
      funext idx
      have ci := congrFun hi idx
      change (m₂ i idx - m₁ i idx) - h i idx = c idx at ci
      change m₂ i idx = (m₁ i idx + c idx) + h i idx
      omega
    rw [hdiff, pair_add_left, hcone i u hu]
    change pair (sfAdd m₁ (constSF c) i) u + 0 = pair (sfAdd m₁ (constSF c) i) u
    omega
  · rintro ⟨c, hc, hsf⟩
    let h : Fin k → Lat d := fun i => latSub (latSub (m₂ i) (m₁ i)) c
    refine ⟨h, ?_, ?_, ?_⟩
    · intro i u hu
      dsimp only [h]
      rw [pair_sub_left, pair_sub_left]
      have heq := hsf i u hu
      change pair (m₂ i) u = pair (latAdd (m₁ i) c) u at heq
      rw [pair_add_left] at heq
      omega
    · intro i j
      funext idx
      change m₂ i idx - m₂ j idx =
        ((m₁ i idx - m₁ j idx) + ((m₂ i idx - m₁ i idx) - c idx)) - ((m₂ j idx - m₁ j idx) - c idx)
      omega
    · intro i
      have heq : latSub (latSub (m₂ i) (m₁ i)) (h i) = c := by
        funext idx
        change (m₂ i idx - m₁ i idx) - ((m₂ i idx - m₁ i idx) - c idx) = c idx
        omega
      change K (latSub (latSub (m₂ i) (m₁ i)) (h i))
      rw [heq]
      exact hc

private lemma toBundle_hom {d k : Nat} (F : Fan d k) (K : Lat d → Prop) (hK : IsSubLat K)
    (m₁ m₂ : Fin k → Lat d) :
    EqvIso F K (toBundle (sfZero : Fin k → Lat d)) zeroBundle ∧
    EqvIso F K (toBundle (sfAdd m₁ m₂)) (addBundle (toBundle m₁) (toBundle m₂)) ∧
    EqvIso F K (toBundle (sfNeg m₁)) (negBundle (toBundle m₁)) := by
  refine ⟨⟨sfZero, fun _ u _ => pair_zero_left u, ?_, ?_⟩,
          ⟨sfZero, fun _ u _ => pair_zero_left u, ?_, ?_⟩,
          ⟨sfZero, fun _ u _ => pair_zero_left u, ?_, ?_⟩⟩
  · intro _ _; funext idx; rfl
  · intro _
    have h0 : latSub (latSub (latZero : Lat d) latZero) latZero = latZero := by funext idx; rfl
    change K (latSub (latSub latZero latZero) latZero)
    rw [h0]; exact hK.1
  · intro i j
    funext idx
    change (m₁ i idx - m₁ j idx) + (m₂ i idx - m₂ j idx) =
      (((m₁ i idx + m₂ i idx) - (m₁ j idx + m₂ j idx)) + 0) - 0
    omega
  · intro i
    have h0 : latSub (latSub (sfAdd m₁ m₂ i) (sfAdd m₁ m₂ i)) latZero = latZero := by
      funext idx; change ((m₁ i idx + m₂ i idx) - (m₁ i idx + m₂ i idx)) - 0 = 0; omega
    change K (latSub (latSub (sfAdd m₁ m₂ i) (sfAdd m₁ m₂ i)) latZero)
    rw [h0]; exact hK.1
  · intro i j
    funext idx
    change -(m₁ i idx - m₁ j idx) = (((-m₁ i idx) - (-m₁ j idx)) + 0) - 0
    omega
  · intro i
    have h0 : latSub (latSub (sfNeg m₁ i) (sfNeg m₁ i)) latZero = latZero := by
      funext idx; change ((-m₁ i idx) - (-m₁ i idx)) - 0 = 0; omega
    change K (latSub (latSub (sfNeg m₁ i) (sfNeg m₁ i)) latZero)
    rw [h0]; exact hK.1

private theorem part1_classification :
    ∀ (d k : Nat) (_hk : 0 < k) (F : Fan d k) (_hF : IsFan F)
      (K : Lat d → Prop) (_hK : IsSubLat K),
      (∀ m, IsSupportFn F m → IsEqvToricBundle F K (toBundle m)) ∧
      (∀ B, IsEqvToricBundle F K B →
        ∃ m, IsSupportFn F m ∧ EqvIso F K (toBundle m) B) ∧
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F K (toBundle m₁) (toBundle m₂) ↔
          ∃ c : Lat d, K c ∧ SFEquiv F m₂ (sfAdd m₁ (constSF c)))) ∧
      (∀ m₁ m₂,
        EqvIso F K (toBundle (sfZero : Fin k → Lat d)) zeroBundle ∧
        EqvIso F K (toBundle (sfAdd m₁ m₂)) (addBundle (toBundle m₁) (toBundle m₂)) ∧
        EqvIso F K (toBundle (sfNeg m₁)) (negBundle (toBundle m₁))) := by
  intro d k hk F _ K hK
  exact ⟨toBundle_valid F K hK,
         toBundle_surjective hk F K,
         fun m₁ m₂ _ _ => toBundle_iso_iff hk F K m₁ m₂,
         toBundle_hom F K hK⟩

-- ============================================================================
-- 3. Part 2: Special Cases (G = T, G = {1}) and Surjective Restriction
-- ============================================================================

private theorem part2_special_cases :
    ∀ (d k : Nat) (_hk : 0 < k) (F : Fan d k) (_hF : IsFan F),
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F (zeroSubLat d) (toBundle m₁) (toBundle m₂) ↔ SFEquiv F m₁ m₂)) ∧
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F (fullSubLat d) (toBundle m₁) (toBundle m₂) ↔
          ∃ c : Lat d, SFEquiv F m₂ (sfAdd m₁ (constSF c)))) ∧
      (∀ (K₁ K₂ : Lat d → Prop), IsSubLat K₁ → IsSubLat K₂ →
        (∀ a, K₂ a → K₁ a) →
        ∀ B₁, IsEqvToricBundle F K₁ B₁ →
          ∃ B₂, IsEqvToricBundle F K₂ B₂ ∧ EqvIso F K₁ B₂ B₁) := by
  intro d k hk F _
  refine ⟨?_, ?_, ?_⟩
  · -- G = T (K = {0})
    intro m₁ m₂ _ _
    rw [toBundle_iso_iff hk F (zeroSubLat d) m₁ m₂]
    constructor
    · rintro ⟨c, hc, hsf⟩
      intro i u hu
      have h1 := hsf i u hu
      change pair (m₂ i) u = pair (latAdd (m₁ i) c) u at h1
      rw [hc, pair_add_left, pair_zero_left] at h1
      omega
    · intro hsf
      refine ⟨latZero, rfl, ?_⟩
      intro i u hu
      change pair (m₂ i) u = pair (latAdd (m₁ i) latZero) u
      rw [pair_add_left, pair_zero_left, hsf i u hu]
      omega
  · -- G = {1} (K = M)
    intro m₁ m₂ _ _
    rw [toBundle_iso_iff hk F (fullSubLat d) m₁ m₂]
    constructor
    · rintro ⟨c, _, hsf⟩; exact ⟨c, hsf⟩
    · rintro ⟨c, hsf⟩; exact ⟨c, trivial, hsf⟩
  · -- Surjective restriction Pic^{G_2} -> Pic^{G_1}
    intro K₁ K₂ _ hK₂ _ B₁ hB₁
    rcases toBundle_surjective hk F K₁ B₁ hB₁ with ⟨m, hm, hiso⟩
    exact ⟨toBundle m, toBundle_valid F K₂ hK₂ m hm, hiso⟩

-- ============================================================================
-- 4. Part 3: Concrete Non-Degeneracy Witnesses on P^1 with G = mu_2 <= G_m
-- ============================================================================

private lemma pair1_eq (m u : Lat 1) :
    pair m u = m ⟨0, Nat.zero_lt_one⟩ * u ⟨0, Nat.zero_lt_one⟩ := by
  unfold pair
  rw [List.ofFn_succ]
  simp [List.ofFn_zero]

private lemma sfP1_isSupportFn (a b : Int) : IsSupportFn P1Fan (sfP1 a b) := by
  intro i j u hu
  unfold P1Fan at hu
  rcases Decidable.em (i = j) with rfl | hne
  · rfl
  · simp only [hne, ↓reduceIte] at hu
    cases hu

private theorem part3_witnesses :
    IsFan P1Fan ∧ IsSubLat evenSubLat ∧
      IsSupportFn P1Fan (sfP1 1 1) ∧
      IsSupportFn P1Fan (sfP1 2 2) ∧
      IsSupportFn P1Fan (sfP1 1 0) ∧
      EqvIso P1Fan (fullSubLat 1) (toBundle (sfP1 1 1)) zeroBundle ∧
      ¬ EqvIso P1Fan evenSubLat (toBundle (sfP1 1 1)) zeroBundle ∧
      EqvIso P1Fan evenSubLat (toBundle (sfP1 2 2)) zeroBundle ∧
      ¬ EqvIso P1Fan (fullSubLat 1) (toBundle (sfP1 1 0)) zeroBundle := by
  have hP1Fan : IsFan P1Fan := by
    intro i j u hu
    unfold P1Fan at hu ⊢
    rcases Decidable.em (i = j) with rfl | hne
    · simp only [↓reduceIte] at hu; exact ⟨hu, hu⟩
    · simp only [hne, ↓reduceIte] at hu; cases hu
  have hzero_eq : (zeroBundle : ToricCocycle 1 2) = toBundle sfZero := rfl
  refine ⟨hP1Fan, isSubLat_even,
          sfP1_isSupportFn 1 1, sfP1_isSupportFn 2 2, sfP1_isSupportFn 1 0,
          ?_, ?_, ?_, ?_⟩
  · -- sfP1 1 1 is trivial in Pic(P^1)
    rw [hzero_eq, toBundle_iso_iff (by omega) P1Fan (fullSubLat 1)]
    refine ⟨fun _ => -1, trivial, ?_⟩
    intro i u hu
    rw [pair1_eq, pair1_eq]
    change 0 * u ⟨0, Nat.zero_lt_one⟩ =
      ((if i.val = 0 then (1 : Int) else 1) + (-1)) * u ⟨0, Nat.zero_lt_one⟩
    rcases Decidable.em (i.val = 0) with h0 | h0 <;> simp [h0]
  · -- sfP1 1 1 is NON-TRIVIAL in Pic^{mu_2}(P^1)
    rw [hzero_eq, toBundle_iso_iff (by omega) P1Fan evenSubLat]
    rintro ⟨c, ⟨t, ht⟩, hsf⟩
    let u1 : Lat 1 := fun _ => 1
    have h0 : pair (sfZero (d := 1) (k := 2) ⟨0, by omega⟩) u1 =
        pair (sfAdd (sfP1 1 1) (constSF c) ⟨0, by omega⟩) u1 :=
      hsf ⟨0, by omega⟩ u1 (List.mem_singleton_self _)
    rw [pair1_eq, pair1_eq] at h0
    change 0 * 1 = (1 + c ⟨0, Nat.zero_lt_one⟩) * 1 at h0
    omega
  · -- sfP1 2 2 IS trivial in Pic^{mu_2}(P^1)
    rw [hzero_eq, toBundle_iso_iff (by omega) P1Fan evenSubLat]
    refine ⟨fun _ => -2, ⟨-1, rfl⟩, ?_⟩
    intro i u hu
    rw [pair1_eq, pair1_eq]
    change 0 * u ⟨0, Nat.zero_lt_one⟩ =
      ((if i.val = 0 then (2 : Int) else 2) + (-2)) * u ⟨0, Nat.zero_lt_one⟩
    rcases Decidable.em (i.val = 0) with h0 | h0 <;> simp [h0]
  · -- O_{P^1}(1) = sfP1 1 0 is NON-TRIVIAL even in Pic(P^1)
    rw [hzero_eq, toBundle_iso_iff (by omega) P1Fan (fullSubLat 1)]
    rintro ⟨c, _, hsf⟩
    let u1 : Lat 1 := fun _ => 1
    let um1 : Lat 1 := fun _ => -1
    have h0 : pair (sfZero (d := 1) (k := 2) ⟨0, by omega⟩) u1 =
        pair (sfAdd (sfP1 1 0) (constSF c) ⟨0, by omega⟩) u1 :=
      hsf ⟨0, by omega⟩ u1 (List.mem_singleton_self _)
    have h1 : pair (sfZero (d := 1) (k := 2) ⟨1, by omega⟩) um1 =
        pair (sfAdd (sfP1 1 0) (constSF c) ⟨1, by omega⟩) um1 :=
      hsf ⟨1, by omega⟩ um1 (List.mem_singleton_self _)
    rw [pair1_eq, pair1_eq] at h0 h1
    change 0 * 1 = (1 + c ⟨0, Nat.zero_lt_one⟩) * 1 at h0
    change 0 * (-1) = (0 + c ⟨0, Nat.zero_lt_one⟩) * (-1) at h1
    omega

end OMA.S_mo_498503

theorem OMA.solution : type_of% @OMA.S_mo_498503.main :=
  ⟨OMA.S_mo_498503.part1_classification,
   OMA.S_mo_498503.part2_special_cases,
   OMA.S_mo_498503.part3_witnesses⟩
