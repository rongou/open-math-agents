import OMAStatements.S_mo_386276

open scoped Topology unitInterval
open Set Filter Complex

namespace OMA.P_mo_386276

open OMA.S_mo_386276

/-! ### Part 1: Universal property and algebraic structure of Artin groups `A(D_n)` and `A(B_n)` -/

lemma map_altWord {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) (m : ℕ) :
    f (altWord a b m) = altWord (f a) (f b) m := by
  induction m generalizing a b with
  | zero => simp [altWord]
  | succ m ih => simp [altWord, map_mul, ih]

/-- Universal property of `ArtinGroup M`: a map `f : B → G` preserving the Artin braid relations
extends uniquely to a group homomorphism `ArtinGroup M →* G`. -/
def artinLift {B G : Type*} [Group G] (M : CoxeterMatrix B) (f : B → G)
    (hf : ∀ i j : B, altWord (f i) (f j) (M i j) = altWord (f j) (f i) (M i j)) :
    ArtinGroup M →* G :=
  PresentedGroup.toGroup fun r hr => by
    rcases hr with ⟨⟨i, j⟩, rfl⟩
    simp only [Function.uncurry, artinRel, map_mul, map_inv, map_altWord, FreeGroup.lift_apply_of]
    rw [hf i j, mul_inv_cancel]

lemma artinLift_of {B G : Type*} [Group G] (M : CoxeterMatrix B) (f : B → G)
    (hf : ∀ i j : B, altWord (f i) (f j) (M i j) = altWord (f j) (f i) (M i j)) (i : B) :
    artinLift M f hf (PresentedGroup.of i) = f i := by
  unfold artinLift
  exact PresentedGroup.toGroup.of _

lemma artin_braid {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    altWord (PresentedGroup.of (rels := Set.range (Function.uncurry (artinRel M))) i)
      (PresentedGroup.of j) (M i j) =
    altWord (PresentedGroup.of j) (PresentedGroup.of i) (M i j) := by
  have hmem : artinRel M i j ∈ Set.range (Function.uncurry (artinRel M)) := ⟨(i, j), rfl⟩
  have h1 : (QuotientGroup.mk' (Subgroup.normalClosure (Set.range (Function.uncurry (artinRel M)))))
      (artinRel M i j) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [artinRel, map_mul, map_inv, map_altWord] at h1
  exact mul_inv_eq_one.mp h1

lemma altWord_two {G : Type*} [Group G] (a b : G) : altWord a b 2 = a * b := by
  simp [altWord]

lemma altWord_three {G : Type*} [Group G] (a b : G) : altWord a b 3 = a * b * a := by
  simp [altWord, mul_assoc]

lemma altWord_four {G : Type*} [Group G] (a b : G) : altWord a b 4 = a * b * a * b := by
  simp [altWord, mul_assoc]

lemma altWord_comm_even {G : Type*} [CommGroup G] (a b : G) :
    ∀ k : ℕ, altWord a b (2 * k) = altWord b a (2 * k) := by
  intro k
  induction k with
  | zero => simp [altWord]
  | succ k ih =>
    have hstep : ∀ x y : G, altWord x y (2 * (k + 1)) = x * y * altWord x y (2 * k) := by
      intro x y
      change altWord x y (2 * k + 1 + 1) = x * y * altWord x y (2 * k)
      simp [altWord, mul_assoc]
    rw [hstep a b, hstep b a, ih, mul_comm a b]

lemma coxeterD_val {n : ℕ} (i j : Fin n) :
    coxeterD n i j =
      if i = j then 1
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 3
      else if (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1) then 3
      else 2 := rfl

lemma coxeterB_val {n : ℕ} (i j : Fin n) :
    coxeterB n i j =
      if i = j then 1
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 4
      else if (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1) then 3
      else 2 := rfl

/-- Any homomorphism from `A(D_n)` (`n ≥ 3`) to a commutative group sends all standard generators
to the same element. -/
lemma artinD_hom_to_comm_eq {n : ℕ} (hn : 3 ≤ n) {A : Type*} [CommGroup A]
    (φ : ArtinGroupD n →* A) (i : Fin n) :
    φ (PresentedGroup.of i) = φ (PresentedGroup.of ⟨0, by omega⟩) := by
  have heq3 : ∀ u v : Fin n, coxeterD n u v = 3 →
      φ (PresentedGroup.of u) = φ (PresentedGroup.of v) := by
    intro u v huv
    have hbr := congrArg φ (artin_braid (coxeterD n) u v)
    rw [huv, map_altWord, map_altWord, altWord_three, altWord_three] at hbr
    set x := φ (PresentedGroup.of u)
    set y := φ (PresentedGroup.of v)
    have h1 : x * (x * y) = y * (x * y) := by
      calc x * (x * y) = x * (y * x) := by rw [mul_comm x y]
        _ = x * y * x := by rw [mul_assoc]
        _ = y * x * y := hbr
        _ = y * (x * y) := by rw [mul_assoc]
    exact mul_right_cancel h1
  have h02 : φ (PresentedGroup.of ⟨2, by omega⟩) = φ (PresentedGroup.of ⟨0, by omega⟩) := by
    symm
    apply heq3 ⟨0, by omega⟩ ⟨2, by omega⟩
    rw [coxeterD_val]
    simp [Fin.ext_iff]
  have h12 : φ (PresentedGroup.of ⟨1, by omega⟩) = φ (PresentedGroup.of ⟨2, by omega⟩) := by
    apply heq3 ⟨1, by omega⟩ ⟨2, by omega⟩
    rw [coxeterD_val]
    simp [Fin.ext_iff]
  have hchain : ∀ k : ℕ, (hk : k < n) → 1 ≤ k →
      φ (PresentedGroup.of ⟨k, hk⟩) = φ (PresentedGroup.of ⟨0, by omega⟩) := by
    intro k hk hk1
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact h12.trans h02
      · by_cases hm1 : m = 1
        · subst hm1; exact h02
        · have hstep : φ (PresentedGroup.of ⟨m + 1, hk⟩) =
              φ (PresentedGroup.of ⟨m, by omega⟩) := by
            symm
            apply heq3 ⟨m, by omega⟩ ⟨m + 1, hk⟩
            rw [coxeterD_val]
            have hne : (⟨m, by omega⟩ : Fin n) ≠ ⟨m + 1, hk⟩ := by simp [Fin.ext_iff]
            have h02' : ¬ ((m = 0 ∧ m + 1 = 2) ∨ (m = 2 ∧ m + 1 = 0)) := by omega
            have hadj : (1 ≤ m ∧ m + 1 = m + 1) ∨ (1 ≤ m + 1 ∧ m + 1 + 1 = m) :=
              Or.inl ⟨by omega, rfl⟩
            rw [if_neg hne, if_neg h02', if_pos hadj]
          exact hstep.trans (ih (by omega) (by omega))
  rcases i with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · exact hchain k hk (by omega)

/-- Any homomorphism from `A(D_n)` (`n ≥ 3`) to a commutative group has cyclic image. -/
lemma artinD_hom_to_comm_range_cyclic {n : ℕ} (hn : 3 ≤ n) {A : Type*} [CommGroup A]
    (φ : ArtinGroupD n →* A) :
    ∃ g : A, ∀ x : ArtinGroupD n, ∃ k : ℤ, φ x = g ^ k := by
  let g : A := φ (PresentedGroup.of ⟨0, by omega⟩)
  refine ⟨g, fun x => ?_⟩
  have hx : φ x ∈ Subgroup.zpowers g := by
    refine QuotientGroup.induction_on x fun w => ?_
    induction w using FreeGroup.induction_on with
    | C1 =>
      change φ 1 ∈ Subgroup.zpowers g
      rw [map_one]
      exact Subgroup.one_mem _
    | of i =>
      change φ (PresentedGroup.of i) ∈ Subgroup.zpowers g
      rw [artinD_hom_to_comm_eq hn φ i]
      exact Subgroup.mem_zpowers g
    | inv_of i hi =>
      change φ (PresentedGroup.of i)⁻¹ ∈ Subgroup.zpowers g
      rw [map_inv]
      exact Subgroup.inv_mem _ hi
    | mul u v hu hv =>
      have hmul : φ (QuotientGroup.mk (u * v)) =
          φ (QuotientGroup.mk u) * φ (QuotientGroup.mk v) :=
        map_mul φ (QuotientGroup.mk u : ArtinGroupD n) (QuotientGroup.mk v : ArtinGroupD n)
      exact hmul ▸ Subgroup.mul_mem _ hu hv
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-! ### Part 2: Allcock's index-2 realization `A(D_n) ◁ Z_n(L) = A(B_n) / ⟨⟨t²⟩⟩` and `t² ≠ 1` -/

lemma coneGen_sq_ne_one {n : ℕ} (hn : 3 ≤ n) :
    coneGen n (by omega) ^ 2 ≠ 1 := by
  let f : Fin n → Multiplicative (ℤ × ℤ) := fun i =>
    if i.1 = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)
  let abB : ArtinGroupB n →* Multiplicative (ℤ × ℤ) := artinLift (coxeterB n) f (by
    intro i j
    rw [coxeterB_val]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
      · simp only [h01, ↓reduceIte]
        exact altWord_comm_even (f i) (f j) 2
      · simp only [h01, ↓reduceIte]
        by_cases hadj : (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1)
        · simp only [hadj, ↓reduceIte]
          have hi0 : i.1 ≠ 0 := by omega
          have hj0 : j.1 ≠ 0 := by omega
          have hfeq : f i = f j := by simp [f, hi0, hj0]
          rw [hfeq]
        · simp only [hadj, ↓reduceIte]
          exact altWord_comm_even (f i) (f j) 1)
  intro hsq
  have h1 := congrArg abB hsq
  rw [map_pow, map_one] at h1
  have h0 : abB (coneGen n (by omega)) = Multiplicative.ofAdd (1, 0) := by
    simp [abB, coneGen, artinLift_of, f]
  rw [h0] at h1
  have h2 : Multiplicative.toAdd ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ 2) =
      Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ)) := congrArg Multiplicative.toAdd h1
  simp at h2

/-- The diagram involution `0 ↔ 1` on `Fin n` for `n ≥ 3`. -/
def swap01 (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

lemma swap01_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    swap01 n hn ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
  Equiv.swap_apply_left _ _

lemma swap01_apply_one {n : ℕ} (hn : 3 ≤ n) :
    swap01 n hn ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
  Equiv.swap_apply_right _ _

lemma swap01_apply_ge_two {n : ℕ} (hn : 3 ≤ n) {i : Fin n} (hi : 2 ≤ i.1) :
    swap01 n hn i = i := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have hval := congrArg Fin.val h <;>
    dsimp at hval <;> omega

lemma coxeterD_swap01 {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    coxeterD n (swap01 n hn i) (swap01 n hn j) = coxeterD n i j := by
  rw [coxeterD_val, coxeterD_val]
  have heq_iff : (swap01 n hn i = swap01 n hn j) ↔ (i = j) := (swap01 n hn).injective.eq_iff
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : swap01 n hn i ≠ swap01 n hn j := mt heq_iff.mp hij
    simp only [hij, hij', ↓reduceIte]
    have h0 : (⟨0, by omega⟩ : Fin n).1 = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin n).1 = 1 := rfl
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, swap01_apply_zero]
      by_cases hj1 : j.1 = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj, swap01_apply_one]; simp
      · have hj2 : 2 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
          omega
        rw [swap01_apply_ge_two hn hj2]
        by_cases hj2' : j.1 = 2
        · simp [hj2']
        · simp [hj2']; omega
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi, swap01_apply_one]
        by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj, swap01_apply_zero]; simp
        · have hj2 : 2 ≤ j.1 := by
            have : j.1 ≠ 1 := fun h => hij (Fin.ext (hi1.trans h.symm))
            omega
          rw [swap01_apply_ge_two hn hj2]
          by_cases hj2' : j.1 = 2
          · simp [hj2']
          · simp [hj2']; omega
      · have hi2 : 2 ≤ i.1 := by omega
        rw [swap01_apply_ge_two hn hi2]
        by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj, swap01_apply_zero]
          by_cases hi2' : i.1 = 2
          · simp [hi2']
          · simp [hi2']; omega
        · by_cases hj1 : j.1 = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hj, swap01_apply_one]
            by_cases hi2' : i.1 = 2
            · simp [hi2']
            · simp [hi2']; omega
          · have hj2 : 2 ≤ j.1 := by omega
            rw [swap01_apply_ge_two hn hj2]

/-- The diagram involution on `A(D_n)` swapping generators `0` and `1`. -/
def diagInvD (n : ℕ) (hn : 3 ≤ n) : MulAut (ArtinGroupD n) :=
  let φ : ArtinGroupD n →* ArtinGroupD n :=
    artinLift (coxeterD n) (fun i => PresentedGroup.of (swap01 n hn i)) (fun i j => by
      rw [← coxeterD_swap01 hn i j]
      exact artin_braid (coxeterD n) (swap01 n hn i) (swap01 n hn j))
  have hinv : φ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    simp [φ, artinLift_of, swap01]
  { toFun := φ
    invFun := φ
    left_inv := fun x => congrFun (congrArg DFunLike.coe hinv) x
    right_inv := fun x => congrFun (congrArg DFunLike.coe hinv) x
    map_mul' := φ.map_mul }

lemma diagInvD_of {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    diagInvD n hn (PresentedGroup.of i) = PresentedGroup.of (swap01 n hn i) := by
  dsimp only [diagInvD, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact artinLift_of _ _ _ i

lemma diagInvD_sq {n : ℕ} (hn : 3 ≤ n) : diagInvD n hn * diagInvD n hn = 1 := by
  ext x
  change diagInvD n hn (diagInvD n hn x) = x
  exact (diagInvD n hn).left_inv x

/-- The action of `ℤ/2ℤ` on `A(D_n)` via `diagInvD`. -/
def actD (n : ℕ) (hn : 3 ≤ n) : Multiplicative (ZMod 2) →* MulAut (ArtinGroupD n) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else diagInvD n hn
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then 1 else diagInvD n hn) =
      (if Multiplicative.toAdd g₁ = 0 then 1 else diagInvD n hn) *
      (if Multiplicative.toAdd g₂ = 0 then 1 else diagInvD n hn)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    generalize Multiplicative.toAdd g₁ = a
    generalize Multiplicative.toAdd g₂ = b
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [h10, h11, diagInvD_sq hn]

/-- Allcock's isomorphism `A(D_n) ⋊ ℤ/2ℤ ≃* Z_n(L) = A(B_n) / ⟨⟨t²⟩⟩`. -/
def allcockSemidirectEquiv (n : ℕ) (hn : 3 ≤ n) :
    (ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2)) ≃* OrbifoldBraidGroup n (by omega) := by
  let q : ArtinGroupB n →* OrbifoldBraidGroup n (by omega) := QuotientGroup.mk' _
  let t : OrbifoldBraidGroup n (by omega) := q (PresentedGroup.of ⟨0, by omega⟩)
  let s : Fin n → OrbifoldBraidGroup n (by omega) := fun i => q (PresentedGroup.of i)
  have ht2 : t * t = 1 := by
    have hmem : coneGen n (by omega) ^ 2 ∈
        Subgroup.normalClosure ({coneGen n (by omega) ^ 2} : Set (ArtinGroupB n)) :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have hq0 : q (coneGen n (by omega) ^ 2) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    have hpow : t ^ 2 = 1 := by
      change q (coneGen n (by omega)) ^ 2 = 1
      rw [← map_pow]
      exact hq0
    rwa [sq] at hpow
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  have hB : ∀ i j : Fin n, altWord (s i) (s j) (coxeterB n i j) =
      altWord (s j) (s i) (coxeterB n i j) := fun i j => by
    have := congrArg q (artin_braid (coxeterB n) i j)
    simpa [s, map_altWord] using this
  have hts1 : t * s ⟨1, by omega⟩ * t * s ⟨1, by omega⟩ =
      s ⟨1, by omega⟩ * t * s ⟨1, by omega⟩ * t := by
    have h := hB ⟨0, by omega⟩ ⟨1, by omega⟩
    have hm : coxeterB n ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := by
      rw [coxeterB_val]; simp [Fin.ext_iff]
    rw [hm, altWord_four, altWord_four] at h
    exact h
  have ht_comm : ∀ j : Fin n, 2 ≤ j.1 → t * s j = s j * t := by
    intro j hj
    have h := hB ⟨0, by omega⟩ j
    have hm : coxeterB n ⟨0, by omega⟩ j = 2 := by
      rw [coxeterB_val]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]; omega
      have h01 : ¬ ((0 = 0 ∧ j.1 = 1) ∨ (0 = 1 ∧ j.1 = 0)) := by omega
      have hadj : ¬ ((1 ≤ 0 ∧ 0 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = 0)) := by omega
      rw [if_neg hne, if_neg h01, if_neg hadj]
    rw [hm, altWord_two, altWord_two] at h
    exact h
  have hs1_comm : ∀ j : Fin n, 3 ≤ j.1 → s ⟨1, by omega⟩ * s j = s j * s ⟨1, by omega⟩ := by
    intro j hj
    have h := hB ⟨1, by omega⟩ j
    have hm : coxeterB n ⟨1, by omega⟩ j = 2 := by
      rw [coxeterB_val]
      have hne : (⟨1, by omega⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]; omega
      have h01 : ¬ ((1 = 0 ∧ j.1 = 1) ∨ (1 = 1 ∧ j.1 = 0)) := by omega
      have hadj : ¬ ((1 ≤ 1 ∧ 1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = 1)) := by omega
      rw [if_neg hne, if_neg h01, if_neg hadj]
    rw [hm, altWord_two, altWord_two] at h
    exact h
  have hs12 : s ⟨1, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩ =
      s ⟨2, by omega⟩ * s ⟨1, by omega⟩ * s ⟨2, by omega⟩ := by
    have h := hB ⟨1, by omega⟩ ⟨2, by omega⟩
    have hm : coxeterB n ⟨1, by omega⟩ ⟨2, by omega⟩ = 3 := by
      rw [coxeterB_val]; simp [Fin.ext_iff]
    rw [hm, altWord_three, altWord_three] at h
    exact h
  let s0 : OrbifoldBraidGroup n (by omega) := t * s ⟨1, by omega⟩ * t
  let fD : Fin n → OrbifoldBraidGroup n (by omega) := fun i =>
    if i.1 = 0 then s0 else s i
  have hfD_rel : ∀ i j : Fin n,
      altWord (fD i) (fD j) (coxeterD n i j) = altWord (fD j) (fD i) (coxeterD n i j) := by
    have hs0_s1 : s0 * s ⟨1, by omega⟩ = s ⟨1, by omega⟩ * s0 := by
      simpa [s0, mul_assoc] using hts1
    have hs0_s2 : s0 * s ⟨2, by omega⟩ * s0 = s ⟨2, by omega⟩ * s0 * s ⟨2, by omega⟩ := by
      have ht2c := ht_comm ⟨2, by omega⟩ (le_refl 2)
      calc s0 * s ⟨2, by omega⟩ * s0
          = t * s ⟨1, by omega⟩ * (t * s ⟨2, by omega⟩) * t * s ⟨1, by omega⟩ * t := by
            simp [s0, mul_assoc]
        _ = t * s ⟨1, by omega⟩ * (s ⟨2, by omega⟩ * t) * t * s ⟨1, by omega⟩ * t := by
            rw [ht2c]
        _ = t * s ⟨1, by omega⟩ * s ⟨2, by omega⟩ * (t * t) * s ⟨1, by omega⟩ * t := by
            simp [mul_assoc]
        _ = t * (s ⟨1, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩) * t := by
            rw [ht2]; simp [mul_assoc]
        _ = t * (s ⟨2, by omega⟩ * s ⟨1, by omega⟩ * s ⟨2, by omega⟩) * t := by
            rw [hs12]
        _ = (t * s ⟨2, by omega⟩) * s ⟨1, by omega⟩ * (s ⟨2, by omega⟩ * t) := by
            simp [mul_assoc]
        _ = (s ⟨2, by omega⟩ * t) * s ⟨1, by omega⟩ * (t * s ⟨2, by omega⟩) := by
            rw [ht2c]
        _ = s ⟨2, by omega⟩ * s0 * s ⟨2, by omega⟩ := by
            simp [s0, mul_assoc]
    have hs0_comm : ∀ j : Fin n, 3 ≤ j.1 → s0 * s j = s j * s0 := by
      intro j hj
      have htj := ht_comm j (by omega)
      have h1j := hs1_comm j hj
      calc s0 * s j = t * s ⟨1, by omega⟩ * (t * s j) := by simp [s0, mul_assoc]
        _ = t * s ⟨1, by omega⟩ * (s j * t) := by rw [htj]
        _ = t * (s ⟨1, by omega⟩ * s j) * t := by simp [mul_assoc]
        _ = t * (s j * s ⟨1, by omega⟩) * t := by rw [h1j]
        _ = (t * s j) * s ⟨1, by omega⟩ * t := by simp [mul_assoc]
        _ = (s j * t) * s ⟨1, by omega⟩ * t := by rw [htj]
        _ = s j * s0 := by simp [s0, mul_assoc]
    have hcase0 : ∀ j : Fin n,
        altWord (fD ⟨0, by omega⟩) (fD j) (coxeterD n ⟨0, by omega⟩ j) =
        altWord (fD j) (fD ⟨0, by omega⟩) (coxeterD n ⟨0, by omega⟩ j) := by
      intro j
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
      · by_cases hj1 : j.1 = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
          have hm : coxeterD n ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 := by
            rw [coxeterD_val]; simp [Fin.ext_iff]
          rw [hm, altWord_two, altWord_two]
          simpa [fD] using hs0_s1
        · by_cases hj2 : j.1 = 2
          · have hj : j = ⟨2, by omega⟩ := Fin.ext hj2; rw [hj]
            have hm : coxeterD n ⟨0, by omega⟩ ⟨2, by omega⟩ = 3 := by
              rw [coxeterD_val]; simp [Fin.ext_iff]
            rw [hm, altWord_three, altWord_three]
            simpa [fD] using hs0_s2
          · have hj3 : 3 ≤ j.1 := by omega
            have hm : coxeterD n ⟨0, by omega⟩ j = 2 := by
              rw [coxeterD_val]
              have hne : (⟨0, by omega⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]; omega
              have h02 : ¬ ((0 = 0 ∧ j.1 = 2) ∨ (0 = 2 ∧ j.1 = 0)) := by omega
              have hadj : ¬ ((1 ≤ 0 ∧ 0 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = 0)) := by omega
              rw [if_neg hne, if_neg h02, if_neg hadj]
            rw [hm, altWord_two, altWord_two]
            simpa [fD, hj0] using hs0_comm j hj3
    intro i j
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]; exact hcase0 j
    · by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
        rw [CoxeterMatrix.symmetric]
        exact (hcase0 i).symm
      · have hm : coxeterD n i j = coxeterB n i j := by
          rw [coxeterD_val, coxeterB_val]
          by_cases hij : i = j
          · simp [hij]
          · have h02 : ¬ ((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0)) := by omega
            have h01 : ¬ ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) := by omega
            rw [if_neg hij, if_neg h02, if_neg hij, if_neg h01]
        rw [hm]
        simpa [fD, hi0, hj0] using hB i j
  let fn : ArtinGroupD n →* OrbifoldBraidGroup n (by omega) :=
    artinLift (coxeterD n) fD hfD_rel
  let fg : Multiplicative (ZMod 2) →* OrbifoldBraidGroup n (by omega) :=
    { toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else t
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then 1 else t) =
          (if Multiplicative.toAdd g₁ = 0 then 1 else t) *
          (if Multiplicative.toAdd g₂ = 0 then 1 else t)
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        generalize Multiplicative.toAdd g₁ = a
        generalize Multiplicative.toAdd g₂ = b
        rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [h10, h11, ht2] }
  let Φ : (ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2)) →*
      OrbifoldBraidGroup n (by omega) :=
    SemidirectProduct.lift fn fg (by
      intro g
      apply PresentedGroup.ext
      intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change fn ((actD n hn g) (PresentedGroup.of i)) =
        fg g * fn (PresentedGroup.of i) * (fg g)⁻¹
      dsimp only [actD, fg, MonoidHom.coe_mk, OneHom.coe_mk]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      generalize Multiplicative.toAdd g = a
      rcases hz2 a with rfl | rfl
      · simp
      · simp only [h10, ↓reduceIte, diagInvD_of, fn, artinLift_of, ht_inv]
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, swap01_apply_zero]
          simp only [fD, s0, ↓reduceIte, one_ne_zero]
          rw [← mul_assoc, ← mul_assoc, ht2, one_mul, mul_assoc, ht2, mul_one]
        · by_cases hi1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi, swap01_apply_one]
            simp [fD, s0]
          · have hi2 : 2 ≤ i.1 := by omega
            rw [swap01_apply_ge_two hn hi2]
            simp only [fD, hi0, ↓reduceIte]
            calc s i = s i * (t * t) := by rw [ht2, mul_one]
              _ = (s i * t) * t := by rw [mul_assoc]
              _ = (t * s i) * t := by rw [ht_comm i hi2]
              _ = t * s i * t := rfl)
  -- Inverse homomorphism Ψ : OrbifoldBraidGroup n →* ArtinGroupD n ⋊ ℤ/2ℤ
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1_sq : g1 * g1 = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    decide
  have hg1_inv : g1⁻¹ = g1 := inv_eq_of_mul_eq_one_right hg1_sq
  have hact_g1 : actD n hn g1 = diagInvD n hn := by
    change (if (1 : ZMod 2) = 0 then 1 else diagInvD n hn) = diagInvD n hn
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]
  let gB : Fin n → ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2) := fun i =>
    if i.1 = 0 then SemidirectProduct.inr g1
    else SemidirectProduct.inl (PresentedGroup.of i)
  have hgB_rel : ∀ i j : Fin n,
      altWord (gB i) (gB j) (coxeterB n i j) = altWord (gB j) (gB i) (coxeterB n i j) := by
    have hτ : SemidirectProduct.inr (N := ArtinGroupD n) (φ := actD n hn) g1 *
        SemidirectProduct.inl (PresentedGroup.of ⟨1, by omega⟩) *
        SemidirectProduct.inr g1 =
        SemidirectProduct.inl (PresentedGroup.of ⟨0, by omega⟩) := by
      have h := SemidirectProduct.inl_aut (φ := actD n hn) g1 (PresentedGroup.of ⟨1, by omega⟩)
      rw [hact_g1, diagInvD_of, swap01_apply_one, hg1_inv] at h
      exact h.symm
    have h01_rel : altWord (gB ⟨0, by omega⟩) (gB ⟨1, by omega⟩) 4 =
        altWord (gB ⟨1, by omega⟩) (gB ⟨0, by omega⟩) 4 := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      rw [altWord_four, altWord_four]
      have hgB0 : gB i0 = SemidirectProduct.inr g1 := by simp [gB, i0]
      have hgB1 : gB i1 = SemidirectProduct.inl (PresentedGroup.of i1) := by simp [gB, i1]
      change gB i0 * gB i1 * gB i0 * gB i1 = gB i1 * gB i0 * gB i1 * gB i0
      rw [hgB0, hgB1]
      have hcomm01 : (PresentedGroup.of i0 : ArtinGroupD n) * PresentedGroup.of i1 =
          PresentedGroup.of i1 * PresentedGroup.of i0 := by
        have h := artin_braid (coxeterD n) i0 i1
        have hm : coxeterD n i0 i1 = 2 := by
          rw [coxeterD_val]; simp [i0, i1, Fin.ext_iff]
        rw [hm, altWord_two, altWord_two] at h
        exact h
      calc SemidirectProduct.inr (N := ArtinGroupD n) (φ := actD n hn) g1 *
            SemidirectProduct.inl (PresentedGroup.of i1) *
            SemidirectProduct.inr g1 *
            SemidirectProduct.inl (PresentedGroup.of i1)
          = SemidirectProduct.inl (PresentedGroup.of i0) *
            SemidirectProduct.inl (PresentedGroup.of i1) := by rw [hτ]
        _ = SemidirectProduct.inl (PresentedGroup.of i0 *
            PresentedGroup.of i1) := (map_mul _ _ _).symm
        _ = SemidirectProduct.inl (PresentedGroup.of i1 *
            PresentedGroup.of i0) := by rw [hcomm01]
        _ = SemidirectProduct.inl (PresentedGroup.of i1) *
            SemidirectProduct.inl (PresentedGroup.of i0) := map_mul _ _ _
        _ = SemidirectProduct.inl (PresentedGroup.of i1) *
            (SemidirectProduct.inr g1 *
             SemidirectProduct.inl (PresentedGroup.of i1) *
             SemidirectProduct.inr g1) := by rw [hτ]
        _ = SemidirectProduct.inl (PresentedGroup.of i1) *
            SemidirectProduct.inr g1 *
            SemidirectProduct.inl (PresentedGroup.of i1) *
            SemidirectProduct.inr g1 := by simp [mul_assoc]
    have h0j_rel : ∀ j : Fin n, 2 ≤ j.1 → gB ⟨0, by omega⟩ * gB j = gB j * gB ⟨0, by omega⟩ := by
      intro j hj
      have hj0 : j.1 ≠ 0 := by omega
      have hgB0 : gB ⟨0, by omega⟩ = SemidirectProduct.inr g1 := by simp [gB]
      have hgBj : gB j = SemidirectProduct.inl (PresentedGroup.of j) := by simp [gB, hj0]
      rw [hgB0, hgBj]
      have h := SemidirectProduct.inl_aut (φ := actD n hn) g1 (PresentedGroup.of j)
      rw [hact_g1, diagInvD_of, swap01_apply_ge_two hn hj, hg1_inv] at h
      calc SemidirectProduct.inr (N := ArtinGroupD n) (φ := actD n hn) g1 *
            SemidirectProduct.inl (PresentedGroup.of j)
          = (SemidirectProduct.inr g1 * SemidirectProduct.inl (PresentedGroup.of j) *
             SemidirectProduct.inr g1) * SemidirectProduct.inr g1 := by
            rw [mul_assoc, ← map_mul, hg1_sq, map_one, mul_one]
        _ = SemidirectProduct.inl (PresentedGroup.of j) * SemidirectProduct.inr g1 := by
            rw [← h]
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]
        by_cases hj1 : j.1 = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
          have hm : coxeterB n ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := by
            rw [coxeterB_val]; simp [Fin.ext_iff]
          rw [hm]; exact h01_rel
        · have hj2 : 2 ≤ j.1 := by
            have : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
            omega
          have hm : coxeterB n ⟨0, by omega⟩ j = 2 := by
            rw [coxeterB_val]
            have hne : (⟨0, by omega⟩ : Fin n) ≠ j := by rw [← hi]; exact hij
            have h01 : ¬ ((0 = 0 ∧ j.1 = 1) ∨ (0 = 1 ∧ j.1 = 0)) := by omega
            have hadj : ¬ ((1 ≤ 0 ∧ 0 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = 0)) := by omega
            rw [if_neg hne, if_neg h01, if_neg hadj]
          rw [hm, altWord_two, altWord_two]; exact h0j_rel j hj2
      · by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
          rw [CoxeterMatrix.symmetric]
          by_cases hi1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi]
            have hm : coxeterB n ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := by
              rw [coxeterB_val]; simp [Fin.ext_iff]
            rw [hm]; exact h01_rel.symm
          · have hi2 : 2 ≤ i.1 := by omega
            have hm : coxeterB n ⟨0, by omega⟩ i = 2 := by
              rw [coxeterB_val]
              have hne : (⟨0, by omega⟩ : Fin n) ≠ i := by rw [← hj]; exact Ne.symm hij
              have h01 : ¬ ((0 = 0 ∧ i.1 = 1) ∨ (0 = 1 ∧ i.1 = 0)) := by omega
              have hadj : ¬ ((1 ≤ 0 ∧ 0 + 1 = i.1) ∨ (1 ≤ i.1 ∧ i.1 + 1 = 0)) := by omega
              rw [if_neg hne, if_neg h01, if_neg hadj]
            rw [hm, altWord_two, altWord_two]; exact (h0j_rel i hi2).symm
        · have hm : coxeterB n i j = coxeterD n i j := by
            rw [coxeterB_val, coxeterD_val]
            have h02 : ¬ ((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0)) := by omega
            have h01 : ¬ ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) := by omega
            rw [if_neg hij, if_neg h01, if_neg hij, if_neg h02]
          rw [hm]
          simp only [gB, hi0, hj0, ↓reduceIte]
          have h := congrArg (SemidirectProduct.inl (G := Multiplicative (ZMod 2)) (φ := actD n hn))
            (artin_braid (coxeterD n) i j)
          simpa [map_altWord] using h
  let Ψ₀ : ArtinGroupB n →* (ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2)) :=
    artinLift (coxeterB n) gB hgB_rel
  have hΨ₀_ker : Subgroup.normalClosure ({coneGen n (by omega) ^ 2} : Set (ArtinGroupB n)) ≤
      Ψ₀.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    simp only [Ψ₀, coneGen, artinLift_of, gB, ↓reduceIte, ← map_pow]
    have : g1 ^ 2 = 1 := by simpa [sq] using hg1_sq
    rw [this, map_one]
  let Ψ : OrbifoldBraidGroup n (by omega) →*
      (ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2)) :=
    QuotientGroup.lift _ Ψ₀ (fun x hx => hΨ₀_ker hx)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hΨΦ : Ψ.comp Φ = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply PresentedGroup.ext
      intro i
      simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl, Φ, fn, artinLift_of]
      by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]
        simp only [fD, ↓reduceIte, s0, map_mul, Ψ, t, s, q]
        change Ψ₀ (PresentedGroup.of ⟨0, by omega⟩) *
            Ψ₀ (PresentedGroup.of ⟨1, by omega⟩) *
            Ψ₀ (PresentedGroup.of ⟨0, by omega⟩) =
            SemidirectProduct.inl (PresentedGroup.of ⟨0, by omega⟩)
        simp only [Ψ₀, artinLift_of, gB, ↓reduceIte, one_ne_zero]
        have h := SemidirectProduct.inl_aut (φ := actD n hn) g1 (PresentedGroup.of ⟨1, by omega⟩)
        rw [hact_g1, diagInvD_of, swap01_apply_one, hg1_inv] at h
        exact h.symm
      · simp only [fD, hi0, ↓reduceIte, Ψ, s, q]
        change Ψ₀ (PresentedGroup.of i) = SemidirectProduct.inl (PresentedGroup.of i)
        simp [Ψ₀, artinLift_of, gB, hi0]
    · apply MonoidHom.ext
      intro g
      simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inr, MonoidHom.id_apply, Φ, fg,
        MonoidHom.coe_mk, OneHom.coe_mk]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rw [hg]
      generalize Multiplicative.toAdd g = a
      rcases hz2 a with rfl | rfl
      · simp
      · simp only [Ψ, t, q]
        change Ψ₀ (PresentedGroup.of ⟨0, by omega⟩) = SemidirectProduct.inr g1
        simp [Ψ₀, artinLift_of, gB]
  have hΦΨ : Φ.comp Ψ = MonoidHom.id (OrbifoldBraidGroup n (by omega)) := by
    apply QuotientGroup.monoidHom_ext
    apply PresentedGroup.ext
    intro i
    change Φ (Ψ₀ (PresentedGroup.of i)) = q (PresentedGroup.of i)
    rw [show Ψ₀ (PresentedGroup.of i) = gB i from artinLift_of _ _ _ i]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]
      simp [gB, Φ, fg, g1, h10, t, q]
    · simp [gB, hi0, Φ, fn, artinLift_of, fD, s, q]
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := fun x => congrFun (congrArg DFunLike.coe hΨΦ) x
      right_inv := fun y => congrFun (congrArg DFunLike.coe hΦΨ) y
      map_mul' := Φ.map_mul }

lemma part2_allcock {n : ℕ} (hn : 3 ≤ n) :
    coneGen n (by omega) ^ 2 ≠ 1 ∧
    ∃ (H : Subgroup (OrbifoldBraidGroup n (by omega))),
      H.Normal ∧ H.index = 2 ∧ Nonempty (ArtinGroupD n ≃* H) := by
  refine ⟨coneGen_sq_ne_one hn, ?_⟩
  let e := allcockSemidirectEquiv n hn
  let K : Subgroup (ArtinGroupD n ⋊[actD n hn] Multiplicative (ZMod 2)) :=
    (SemidirectProduct.inl).range
  have hK_eq : K = SemidirectProduct.rightHom.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hK_norm : K.Normal := hK_eq ▸ MonoidHom.normal_ker _
  let H : Subgroup (OrbifoldBraidGroup n (by omega)) := K.map e.toMonoidHom
  have hH_norm : H.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨k, hk, rfl⟩
    obtain ⟨g', rfl⟩ := e.surjective g
    refine ⟨g' * k * g'⁻¹, hK_norm.conj_mem k hk g', ?_⟩
    simp
  have hK_index : K.index = 2 := by
    rw [hK_eq, Subgroup.index_ker]
    have hsurj : Function.Surjective
        (SemidirectProduct.rightHom (N := ArtinGroupD n) (G := Multiplicative (ZMod 2))
          (φ := actD n hn)) :=
      fun g => ⟨SemidirectProduct.inr g, SemidirectProduct.rightHom_inr g⟩
    rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hH_index : H.index = 2 := by
    have hker : e.toMonoidHom.ker = ⊥ := by
      ext x
      simp [MonoidHom.mem_ker]
    have hrng : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
    change (K.map e.toMonoidHom).index = 2
    rw [Subgroup.index_map, hker, hrng, sup_bot_eq, Subgroup.index_top, mul_one, hK_index]
  have hDinl : ArtinGroupD n ≃* K :=
    MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
      ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  exact ⟨H, hH_norm, hH_index, ⟨hDinl.trans (e.subgroupMap K)⟩⟩

/-! ### Part 3: Winding-number homomorphism on `π₁(ℂ \ {0})` -/

/-- The punctured complex plane `ℂ \ {0}`. -/
abbrev PunC : Type := {z : ℂ // z ≠ 0}

lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero

/-- Additive isomorphism `ℤ ≃+ AddSubgroup.zmultiples (2 * π * I)`. -/
noncomputable def zmultiplesTwoPiIEquiv : ℤ ≃+ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) where
  toFun k := ⟨k • (2 * Real.pi * Complex.I), AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩
  invFun x := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp x.2)
  left_inv k := by
    have hinj : ∀ a b : ℤ, a • (2 * Real.pi * Complex.I) = b • (2 * Real.pi * Complex.I) → a = b := by
      intro a b hab
      simp only [zsmul_eq_mul] at hab
      exact Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero hab)
    exact hinj _ k (Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩)))
  right_inv x := by
    ext
    exact Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp x.2)
  map_add' a b := by
    ext
    simp only [AddSubgroup.coe_add, zsmul_eq_mul, Int.cast_add]
    ring

/-- Winding number homomorphism `π₁(ℂ \ {0}, x₀) →* Multiplicative ℤ`. -/
noncomputable def winding (x₀ : PunC) : FundamentalGroup PunC x₀ →* Multiplicative ℤ :=
  let e₀ : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : PunC)) ⁻¹' {x₀} :=
    ⟨Complex.log x₀.1, Subtype.ext (Complex.exp_log x₀.2)⟩
  let toInt : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ →*
      Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (zmultiplesTwoPiIEquiv.symm (Multiplicative.toAdd g.unop))
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        change Multiplicative.ofAdd (zmultiplesTwoPiIEquiv.symm
            (Multiplicative.toAdd g₂.unop + Multiplicative.toAdd g₁.unop)) =
          Multiplicative.ofAdd (zmultiplesTwoPiIEquiv.symm (Multiplicative.toAdd g₁.unop)) *
          Multiplicative.ofAdd (zmultiplesTwoPiIEquiv.symm (Multiplicative.toAdd g₂.unop))
        rw [map_add, add_comm, ofAdd_add] }
  toInt.comp (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e₀)

/-- If a loop `γ` in `ℂ \ {0}` lifts continuously along `exp` to `Γ : I → ℂ` with
`Γ 1 - Γ 0 = k * (2 * π * I)`, then `winding x₀ (fromPath ⟦γ⟧) = ofAdd k`. -/
lemma winding_of_lift {x₀ : PunC} (γ : Path x₀ x₀) (Γ : C(I, ℂ))
    (hΓ : ∀ t : I, Complex.exp (Γ t) = (γ t).1) (k : ℤ)
    (hk : Γ 1 - Γ 0 = (k : ℂ) * (2 * Real.pi * Complex.I)) :
    winding x₀ (FundamentalGroup.fromPath ⟦γ⟧) = Multiplicative.ofAdd k := by
  let p : ℂ → PunC := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let e₀ : p ⁻¹' {x₀} := ⟨Complex.log x₀.1, Subtype.ext (Complex.exp_log x₀.2)⟩
  let e₁ : p ⁻¹' {x₀} := ⟨e₀.1 + (k : ℂ) * (2 * Real.pi * Complex.I), by
    ext
    change Complex.exp (e₀.1 + (k : ℂ) * (2 * Real.pi * Complex.I)) = x₀.1
    rw [Complex.exp_add, Complex.exp_log x₀.2, Complex.exp_int_mul_two_pi_mul_I, mul_one]⟩
  let c : ℂ := e₀.1 - Γ 0
  have hexpc : Complex.exp c = 1 := by
    have h0 : Complex.exp (Γ 0) = x₀.1 := by simpa using hΓ 0
    rw [show c = Complex.log x₀.1 - Γ 0 from rfl, Complex.exp_sub, Complex.exp_log x₀.2, h0,
      div_self x₀.2]
  let Γ' : Path e₀.1 e₁.1 :=
    { toFun := fun t => Γ t + c
      continuous_toFun := Γ.continuous.add continuous_const
      source' := by simp [c]
      target' := by
        change Γ 1 + (e₀.1 - Γ 0) = e₀.1 + (k : ℂ) * (2 * Real.pi * Complex.I)
        have : Γ 1 + (e₀.1 - Γ 0) = e₀.1 + (Γ 1 - Γ 0) := by ring
        rw [this, hk] }
  have hmap : Γ'.map Complex.isCoveringMap_exp.continuous = γ.cast e₀.2 e₁.2 := by
    ext t
    change Complex.exp (Γ t + c) = (γ t).1
    rw [Complex.exp_add, hexpc, mul_one, hΓ t]
  have hmono : Complex.isAddQuotientCoveringMap_exp.isCoveringMap.monodromy ⟦γ⟧ e₀ = e₁ := by
    refine Complex.isAddQuotientCoveringMap_exp.isCoveringMap.monodromy_eq_of_map_eq
      (γ := ⟦γ⟧) (ex := e₀) (ey := e₁) (Γ := ⟦Γ'⟧) ?_
    change Quotient.mk _ (Γ'.map Complex.isCoveringMap_exp.continuous) =
      Quotient.mk _ (γ.cast e₀.2 e₁.2)
    rw [hmap]
  let g : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ :=
    MulOpposite.op (Multiplicative.ofAdd (zmultiplesTwoPiIEquiv k))
  have hfg : Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e₀
      (FundamentalGroup.fromPath ⟦γ⟧) = g := by
    rw [Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff]
    rw [hmono]
    change (k • (2 * Real.pi * Complex.I)) + e₀.1 = e₀.1 + (k : ℂ) * (2 * Real.pi * Complex.I)
    rw [zsmul_eq_mul, add_comm]
  change Multiplicative.ofAdd (zmultiplesTwoPiIEquiv.symm (Multiplicative.toAdd
    (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e₀
      (FundamentalGroup.fromPath ⟦γ⟧)).unop)) = Multiplicative.ofAdd k
  rw [hfg]
  simp [g]

lemma winding_homotopic {x₀ : PunC} {γ₁ γ₂ : Path x₀ x₀} (h : γ₁.Homotopic γ₂) :
    winding x₀ (FundamentalGroup.fromPath ⟦γ₁⟧) =
    winding x₀ (FundamentalGroup.fromPath ⟦γ₂⟧) := by
  congr 2
  exact Quotient.sound h

lemma winding_trans {x₀ : PunC} (γ₁ γ₂ : Path x₀ x₀) :
    winding x₀ (FundamentalGroup.fromPath ⟦γ₁.trans γ₂⟧) =
    winding x₀ (FundamentalGroup.fromPath ⟦γ₁⟧) *
    winding x₀ (FundamentalGroup.fromPath ⟦γ₂⟧) := by
  have hmul : FundamentalGroup.fromPath ⟦γ₁.trans γ₂⟧ =
      FundamentalGroup.fromPath ⟦γ₂⟧ * FundamentalGroup.fromPath ⟦γ₁⟧ := rfl
  rw [hmul, map_mul, mul_comm]

lemma winding_refl (x₀ : PunC) :
    winding x₀ (FundamentalGroup.fromPath ⟦Path.refl x₀⟧) = 1 := by
  change winding x₀ 1 = 1
  exact map_one _

/-! ### Part 4: Alexander contraction and path-independence for equivariant disk homeomorphisms -/

/-- A homeomorphism of `D` is equivariant and boundary-fixing if it commutes with `diskNeg`
and fixes `∂D` pointwise. -/
def IsEquivDiskHomeo (f : ClosedUnitDisk ≃ₜ ClosedUnitDisk) : Prop :=
  (∀ z : ClosedUnitDisk, f (diskNeg z) = diskNeg (f z)) ∧
  (∀ z : ClosedUnitDisk, ‖z.1‖ = 1 → f z = z)

lemma isEquivDiskHomeo_zero {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (hf : IsEquivDiskHomeo f) :
    (f ⟨0, by simp⟩).1 = 0 := by
  have h0 : diskNeg ⟨0, by simp⟩ = ⟨0, by simp⟩ := by ext; simp [diskNeg]
  have h1 := hf.1 ⟨0, by simp⟩
  rw [h0] at h1
  have h2 : (f ⟨0, by simp⟩).1 = -(f ⟨0, by simp⟩).1 := congrArg Subtype.val h1
  have h3 : (2 : ℂ) * (f ⟨0, by simp⟩).1 = 0 := by linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

lemma isEquivDiskHomeo_symm {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (hf : IsEquivDiskHomeo f) :
    IsEquivDiskHomeo f.symm := by
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · apply f.injective
    rw [f.apply_symm_apply, hf.1, f.apply_symm_apply]
  · apply f.injective
    rw [f.apply_symm_apply, hf.2 z hz]

lemma closedUnitDisk_norm_le (z : ClosedUnitDisk) : ‖z.1‖ ≤ 1 := by
  have h := z.2
  rwa [Metric.mem_closedBall, dist_zero_right] at h

/-- Helper: rescaling `z / t` into `ClosedUnitDisk` when `‖z‖ ≤ t` and `0 < t`. -/
noncomputable def divDisk (z : ClosedUnitDisk) (t : I) (hle : ‖z.1‖ ≤ (t : ℝ))
    (ht : 0 < (t : ℝ)) : ClosedUnitDisk :=
  ⟨z.1 / ((t : ℝ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    exact (div_le_one ht).mpr hle⟩

/-- The Alexander isotopy map `alexFun f t z`: on `‖z‖ < t` it applies `t • f (z / t)`,
and outside `‖z‖ < t` it is the identity. -/
noncomputable def alexFun (f : ClosedUnitDisk → ClosedUnitDisk) (t : I)
    (z : ClosedUnitDisk) : ClosedUnitDisk :=
  if h : ‖z.1‖ < (t : ℝ) then
    have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h
    ⟨((t : ℝ) : ℂ) * (f (divDisk z t h.le htpos)).1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg htpos.le]
      have hfn : ‖(f (divDisk z t h.le htpos)).1‖ ≤ 1 := closedUnitDisk_norm_le _
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith⟩
  else z

lemma alexFun_norm_sub_le (f : ClosedUnitDisk → ClosedUnitDisk) (t : I) (z : ClosedUnitDisk) :
    ‖(alexFun f t z).1 - z.1‖ ≤ 2 * (t : ℝ) := by
  unfold alexFun
  split_ifs with h
  · have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h
    have h1 : ‖((t : ℝ) : ℂ) * (f (divDisk z t h.le htpos)).1‖ ≤ (t : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have hfn := closedUnitDisk_norm_le (f (divDisk z t h.le htpos))
      nlinarith
    calc ‖((t : ℝ) : ℂ) * (f (divDisk z t h.le htpos)).1 - z.1‖
        ≤ ‖((t : ℝ) : ℂ) * (f (divDisk z t h.le htpos)).1‖ + ‖z.1‖ := norm_sub_le _ _
      _ ≤ (t : ℝ) + (t : ℝ) := add_le_add h1 h.le
      _ = 2 * (t : ℝ) := by ring
  · simp [t.2.1]

lemma alexFun_eq_of_le {f : ClosedUnitDisk → ClosedUnitDisk}
    (hbd : ∀ z : ClosedUnitDisk, ‖z.1‖ = 1 → f z = z) {t : I} {z : ClosedUnitDisk}
    (ht : 0 < (t : ℝ)) (hle : ‖z.1‖ ≤ (t : ℝ)) :
    (alexFun f t z).1 = ((t : ℝ) : ℂ) * (f (divDisk z t hle ht)).1 := by
  unfold alexFun
  split_ifs with h
  · rfl
  · have heq : ‖z.1‖ = (t : ℝ) := le_antisymm hle (not_lt.mp h)
    have hnorm1 : ‖(divDisk z t hle ht).1‖ = 1 := by
      change ‖z.1 / ((t : ℝ) : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, heq, div_self ht.ne']
    rw [hbd _ hnorm1]
    change z.1 = ((t : ℝ) : ℂ) * (z.1 / ((t : ℝ) : ℂ))
    have htne : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [htne]

lemma alexFun_zero (f : ClosedUnitDisk → ClosedUnitDisk) (z : ClosedUnitDisk) :
    alexFun f 0 z = z := by
  unfold alexFun
  have h : ¬ (‖z.1‖ < ((0 : I) : ℝ)) := by simp [norm_nonneg]
  rw [dif_neg h]

lemma alexFun_one {f : ClosedUnitDisk → ClosedUnitDisk}
    (hbd : ∀ z : ClosedUnitDisk, ‖z.1‖ = 1 → f z = z) (z : ClosedUnitDisk) :
    alexFun f 1 z = f z := by
  ext
  have h := alexFun_eq_of_le hbd (t := 1) (z := z) zero_lt_one (closedUnitDisk_norm_le z)
  have hdiv : divDisk z 1 (closedUnitDisk_norm_le z) zero_lt_one = z := by ext; simp [divDisk]
  rw [h, hdiv]
  simp

lemma alexFun_neg {f : ClosedUnitDisk → ClosedUnitDisk}
    (hneg : ∀ z : ClosedUnitDisk, f (diskNeg z) = diskNeg (f z)) (t : I) (z : ClosedUnitDisk) :
    alexFun f t (diskNeg z) = diskNeg (alexFun f t z) := by
  have hn : ‖(diskNeg z).1‖ = ‖z.1‖ := by simp [diskNeg]
  by_cases h : ‖z.1‖ < (t : ℝ)
  · have h' : ‖(diskNeg z).1‖ < (t : ℝ) := hn ▸ h
    have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h
    have harg : divDisk (diskNeg z) t h'.le htpos = diskNeg (divDisk z t h.le htpos) := by
      ext; simp [divDisk, diskNeg, neg_div]
    ext
    simp only [alexFun, dif_pos h', dif_pos h]
    change ((t : ℝ) : ℂ) * (f (divDisk (diskNeg z) t h'.le htpos)).1 =
      -(((t : ℝ) : ℂ) * (f (divDisk z t h.le htpos)).1)
    rw [harg, hneg]
    simp [diskNeg]
  · have h' : ¬ (‖(diskNeg z).1‖ < (t : ℝ)) := fun hc => h (hn ▸ hc)
    ext
    simp only [alexFun, dif_neg h', dif_neg h]

lemma alexFun_bd {f : ClosedUnitDisk → ClosedUnitDisk} (t : I) (z : ClosedUnitDisk)
    (hz : ‖z.1‖ = 1) : alexFun f t z = z := by
  unfold alexFun
  have h : ¬ (‖z.1‖ < (t : ℝ)) := by rw [hz]; linarith [t.2.2]
  rw [dif_neg h]

lemma alexFun_left_inv {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk}
    (hbd : ∀ z : ClosedUnitDisk, ‖z.1‖ = 1 → f z = z) (t : I) (z : ClosedUnitDisk) :
    alexFun f.symm t (alexFun f t z) = z := by
  by_cases h1 : ‖z.1‖ < (t : ℝ)
  · have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h1
    have htne : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have hlt1 : ‖(divDisk z t h1.le htpos).1‖ < 1 := by
      change ‖z.1 / ((t : ℝ) : ℂ)‖ < 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      exact (div_lt_one htpos).mpr h1
    have hne1 : ‖(f (divDisk z t h1.le htpos)).1‖ ≠ 1 := by
      intro heq1
      have hsym : f.symm (f (divDisk z t h1.le htpos)) = f (divDisk z t h1.le htpos) := by
        apply f.injective
        rw [f.apply_symm_apply, hbd _ heq1]
      rw [f.symm_apply_apply] at hsym
      have := congrArg (fun w : ClosedUnitDisk => ‖w.1‖) hsym
      linarith
    have hflt : ‖(f (divDisk z t h1.le htpos)).1‖ < 1 :=
      lt_of_le_of_ne (closedUnitDisk_norm_le _) hne1
    have h2 : ‖(alexFun f t z).1‖ < (t : ℝ) := by
      simp only [alexFun, dif_pos h1]
      change ‖((t : ℝ) : ℂ) * (f (divDisk z t h1.le htpos)).1‖ < (t : ℝ)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      nlinarith
    ext
    rw [alexFun, dif_pos h2]
    have hsimp : divDisk (alexFun f t z) t h2.le htpos = f (divDisk z t h1.le htpos) := by
      ext
      simp only [divDisk, alexFun, dif_pos h1]
      field_simp [htne]
    change ((t : ℝ) : ℂ) * (f.symm (divDisk (alexFun f t z) t h2.le htpos)).1 = z.1
    rw [hsimp, f.symm_apply_apply]
    change ((t : ℝ) : ℂ) * (z.1 / ((t : ℝ) : ℂ)) = z.1
    field_simp [htne]
  · simp only [alexFun, dif_neg h1]

/-- Joint continuity of the Alexander isotopy for any continuous family of boundary-fixing
disk maps. -/
lemma continuous_alexFun_general {X : Type*} [TopologicalSpace X]
    (F : X × ClosedUnitDisk → ClosedUnitDisk) (hF : Continuous F)
    (hbd : ∀ x z, ‖z.1‖ = 1 → F (x, z) = z) :
    Continuous (fun p : X × I × ClosedUnitDisk => alexFun (fun z => F (p.1, z)) p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀, z₀⟩
  by_cases ht0 : (t₀ : ℝ) = 0
  · have ht0' : t₀ = 0 := Subtype.ext ht0
    subst ht0'
    rw [ContinuousAt, alexFun_zero, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ p : X × I × ClosedUnitDisk in 𝓝 (x₀, (0 : I), z₀), (p.2.1 : ℝ) < ε / 4 :=
      (isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        continuous_const).mem_nhds (by dsimp; linarith)
    have h2 : ∀ᶠ p : X × I × ClosedUnitDisk in 𝓝 (x₀, (0 : I), z₀), dist p.2.2 z₀ < ε / 2 :=
      (isOpen_lt ((continuous_snd.comp continuous_snd).dist continuous_const)
        continuous_const).mem_nhds (by dsimp; simp; linarith)
    filter_upwards [h1, h2] with p hp1 hp2
    have hbound := alexFun_norm_sub_le (fun z => F (p.1, z)) p.2.1 p.2.2
    have hd : dist (alexFun (fun z => F (p.1, z)) p.2.1 p.2.2) z₀ ≤
        dist (alexFun (fun z => F (p.1, z)) p.2.1 p.2.2) p.2.2 + dist p.2.2 z₀ :=
      dist_triangle _ _ _
    have hd1 : dist (alexFun (fun z => F (p.1, z)) p.2.1 p.2.2) p.2.2 =
        ‖(alexFun (fun z => F (p.1, z)) p.2.1 p.2.2).1 - p.2.2.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
    linarith
  · have htpos : (0 : ℝ) < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm ht0)
    let U : Set (X × I × ClosedUnitDisk) := {p | (0 : ℝ) < (p.2.1 : ℝ)}
    have hUopen : IsOpen U :=
      isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hUmem : (x₀, t₀, z₀) ∈ U := htpos
    suffices hcontOn : ContinuousOn
        (fun p : X × I × ClosedUnitDisk => alexFun (fun z => F (p.1, z)) p.2.1 p.2.2) U from
      hcontOn.continuousAt (hUopen.mem_nhds hUmem)
    rw [continuousOn_iff_continuous_domRestrict]
    let g : U → ClosedUnitDisk := fun p => alexFun (fun z => F (p.1.1, z)) p.1.2.1 p.1.2.2
    show Continuous g
    rw [continuous_induced_rng]
    -- Split `U` into two closed subsets: `A = {‖z‖ ≤ t}` and `B = {t ≤ ‖z‖}`
    let A : Set U := {p | ‖p.1.2.2.1‖ ≤ (p.1.2.1 : ℝ)}
    let B : Set U := {p | (p.1.2.1 : ℝ) ≤ ‖p.1.2.2.1‖}
    have hA_closed : IsClosed A :=
      isClosed_le (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
        (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val)))
    have hB_closed : IsClosed B :=
      isClosed_le (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val)))
        (continuous_norm.comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    have hAB : A ∪ B = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
      exact le_total ‖p.1.2.2.1‖ (p.1.2.1 : ℝ)
    have hcontA : ContinuousOn (fun p : U => (g p).1) A := by
      let hA : A → ℂ := fun p =>
        ((p.1.1.2.1 : ℝ) : ℂ) * (F (p.1.1.1, divDisk p.1.1.2.2 p.1.1.2.1 p.2 p.1.2)).1
      have hhA_cont : Continuous hA := by
        have ht_cont : Continuous (fun p : A => ((p.1.1.2.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_subtype_val.comp
            (continuous_fst.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val))))
        have hz_cont : Continuous (fun p : A => p.1.1.2.2.1) :=
          continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val)))
        have hdiv_cont : Continuous (fun p : A => p.1.1.2.2.1 / ((p.1.1.2.1 : ℝ) : ℂ)) :=
          hz_cont.div ht_cont (fun p => Complex.ofReal_ne_zero.mpr p.1.2.ne')
        have hpair_cont : Continuous (fun p : A =>
            (p.1.1.1, divDisk p.1.1.2.2 p.1.1.2.1 p.2 p.1.2)) :=
          Continuous.prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
            (hdiv_cont.subtype_mk _)
        exact ht_cont.mul (continuous_subtype_val.comp (hF.comp hpair_cont))
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A.domRestrict (fun p : U => (g p).1) = hA := by
        ext p
        exact alexFun_eq_of_le (hbd p.1.1.1) p.1.2 p.2
      rw [heq]
      exact hhA_cont
    have hcontB : ContinuousOn (fun p : U => (g p).1) B := by
      have heq : Set.EqOn (fun p : U => (g p).1) (fun p : U => p.1.2.2.1) B := by
        intro p hp
        change (alexFun (fun z => F (p.1.1, z)) p.1.2.1 p.1.2.2).1 = p.1.2.2.1
        unfold alexFun
        rw [dif_neg (not_lt.mpr hp)]
      exact (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))).continuousOn.congr heq
    have hcontUniv : ContinuousOn (fun p : U => (g p).1) Set.univ := by
      rw [← hAB]
      exact hcontA.union_of_isClosed hcontB hA_closed hB_closed
    exact continuousOn_univ.mp hcontUniv

/-- A fibered homeomorphism of `I × D` from `id` to `f` through equivariant boundary-fixing
disk homeomorphisms. -/
structure DiskPath (f : ClosedUnitDisk ≃ₜ ClosedUnitDisk) where
  toHomeo : (I × ClosedUnitDisk) ≃ₜ (I × ClosedUnitDisk)
  fst_eq : ∀ t z, (toHomeo (t, z)).1 = t
  at_zero : ∀ z, (toHomeo (0, z)).2 = z
  at_one : ∀ z, (toHomeo (1, z)).2 = f z
  neg_eq : ∀ t z, (toHomeo (t, diskNeg z)).2 = diskNeg (toHomeo (t, z)).2
  bd_eq : ∀ t z, ‖z.1‖ = 1 → (toHomeo (t, z)).2 = z

lemma DiskPath.zero_eq {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (Γ : DiskPath f) (t : I) :
    (Γ.toHomeo (t, ⟨0, by simp⟩)).2.1 = 0 := by
  have h0 : diskNeg ⟨0, by simp⟩ = ⟨0, by simp⟩ := by ext; simp [diskNeg]
  have h1 := Γ.neg_eq t ⟨0, by simp⟩
  rw [h0] at h1
  have h2 : (Γ.toHomeo (t, ⟨0, by simp⟩)).2.1 = -(Γ.toHomeo (t, ⟨0, by simp⟩)).2.1 :=
    congrArg Subtype.val h1
  have h3 : (2 : ℂ) * (Γ.toHomeo (t, ⟨0, by simp⟩)).2.1 = 0 := by linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

lemma DiskPath.slice_injective {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (Γ : DiskPath f) (t : I) :
    Function.Injective (fun z : ClosedUnitDisk => (Γ.toHomeo (t, z)).2) := by
  intro z₁ z₂ h
  have hp : Γ.toHomeo (t, z₁) = Γ.toHomeo (t, z₂) :=
    Prod.ext ((Γ.fst_eq t z₁).trans (Γ.fst_eq t z₂).symm) h
  exact congrArg Prod.snd (Γ.toHomeo.injective hp)

/-- The canonical Alexander `DiskPath` for any equivariant boundary-fixing homeomorphism `f`. -/
noncomputable def alexPath {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (hf : IsEquivDiskHomeo f) :
    DiskPath f where
  toHomeo :=
    { toFun := fun p => (p.1, alexFun f p.1 p.2)
      invFun := fun p => (p.1, alexFun f.symm p.1 p.2)
      left_inv := fun ⟨t, z⟩ => Prod.ext rfl (alexFun_left_inv hf.2 t z)
      right_inv := fun ⟨t, z⟩ => Prod.ext rfl (alexFun_left_inv (isEquivDiskHomeo_symm hf).2 t z)
      continuous_toFun := continuous_fst.prodMk <|
        (continuous_alexFun_general (X := Unit) (fun p => f p.2)
          (f.continuous.comp continuous_snd) (fun _ z hz => hf.2 z hz)).comp
          ((continuous_const (y := ())).prodMk continuous_id)
      continuous_invFun := continuous_fst.prodMk <|
        (continuous_alexFun_general (X := Unit) (fun p => f.symm p.2)
          (f.symm.continuous.comp continuous_snd)
          (fun _ z hz => (isEquivDiskHomeo_symm hf).2 z hz)).comp
          ((continuous_const (y := ())).prodMk continuous_id) }
  fst_eq := fun _ _ => rfl
  at_zero := fun z => alexFun_zero f z
  at_one := fun z => alexFun_one hf.2 z
  neg_eq := fun t z => alexFun_neg hf.1 t z
  bd_eq := fun t z hz => alexFun_bd t z hz

/-! ### Part 5: Loops `loop1` and `loop2` and the winding-number homomorphism `windHom` -/

/-- The `i`-th marked point as an element of `ClosedUnitDisk`. -/
def markedDisk {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p) (i : Fin n) :
    ClosedUnitDisk :=
  ⟨p i, by rw [Metric.mem_closedBall, dist_zero_right]; exact (hp.2.1 i).le⟩

lemma disk_sq_ne_zero_of_path {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (Γ : DiskPath f) (t : I) (i : Fin n) :
    ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 ≠ 0 := by
  apply pow_ne_zero 2
  intro h0
  have h1 : (Γ.toHomeo (t, markedDisk hp i)).2 = (Γ.toHomeo (t, ⟨0, by simp⟩)).2 := by
    ext; rw [h0, Γ.zero_eq]
  have h2 := Γ.slice_injective t h1
  exact hp.1 i (congrArg Subtype.val h2)

lemma disk_sq_sub_ne_zero_of_path {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {f : ClosedUnitDisk ≃ₜ ClosedUnitDisk} (Γ : DiskPath f) (t : I) {i j : Fin n} (hij : i ≠ j) :
    ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 -
    ((Γ.toHomeo (t, markedDisk hp j)).2.1) ^ 2 ≠ 0 := by
  intro h0
  have hsq : ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 =
      ((Γ.toHomeo (t, markedDisk hp j)).2.1) ^ 2 := sub_eq_zero.mp h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · have h1 : (Γ.toHomeo (t, markedDisk hp i)).2 = (Γ.toHomeo (t, markedDisk hp j)).2 :=
      Subtype.ext heq
    have h2 := congrArg Subtype.val (Γ.slice_injective t h1)
    exact hij (hp.2.2 (by dsimp only [markedDisk] at h2 ⊢; rw [h2]))
  · have h1 : (Γ.toHomeo (t, markedDisk hp i)).2 =
        (Γ.toHomeo (t, diskNeg (markedDisk hp j))).2 := by
      rw [Γ.neg_eq]; exact Subtype.ext hneg
    have h2 := congrArg Subtype.val (Γ.slice_injective t h1)
    dsimp only [markedDisk, diskNeg] at h2
    exact hij (hp.2.2 (by dsimp only; rw [h2, neg_sq]))

lemma orbifoldHomeo_perm_sq {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (f : OrbifoldHomeo p) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (f.1 (markedDisk hp i)).1 ^ 2 = (p (π i)) ^ 2 := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, (f.1 (markedDisk hp i)).1 ^ 2 = (p j) ^ 2 := by
    intro i
    have hmem : markedDisk hp i ∈ markedPreimage p := ⟨i, Or.inl rfl⟩
    have hmem' : f.1 (markedDisk hp i) ∈ markedPreimage p := (f.2.2.2 _).mp hmem
    rcases hmem' with ⟨j, hj | hj⟩
    · exact ⟨j, by rw [hj]⟩
    · exact ⟨j, by rw [hj, neg_sq]⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro i₁ i₂ hgi
    have hsq : (f.1 (markedDisk hp i₁)).1 ^ 2 = (f.1 (markedDisk hp i₂)).1 ^ 2 := by
      rw [hg i₁, hg i₂, hgi]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · have h1 := congrArg Subtype.val (f.1.injective (Subtype.ext heq))
      exact hp.2.2 (by dsimp only [markedDisk] at h1 ⊢; rw [h1])
    · have h1 : f.1 (markedDisk hp i₁) = f.1 (diskNeg (markedDisk hp i₂)) := by
        rw [f.2.1]; exact Subtype.ext hneg
      have h2 := congrArg Subtype.val (f.1.injective h1)
      dsimp only [markedDisk, diskNeg] at h2
      exact hp.2.2 (by dsimp only; rw [h2, neg_sq])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), hg⟩

/-- Basepoint `∏ i, (p i)^2 ∈ ℂ \ {0}` for the cone-point winding loop. -/
def basePt1 {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p) : PunC :=
  ⟨∏ i : Fin n, (p i) ^ 2, Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (hp.1 i)⟩

/-- Basepoint `∏_{i ≠ j} ((p i)^2 - (p j)^2) ∈ ℂ \ {0}` for the pairwise linking loop. -/
def basePt2 {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p) : PunC :=
  ⟨∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, ((p ij.1) ^ 2 - (p ij.2) ^ 2),
    Finset.prod_ne_zero_iff.mpr fun _ hij =>
      sub_ne_zero.mpr (fun h => (Finset.mem_offDiag.mp hij).2.2 (hp.2.2 h))⟩

lemma prod_sq_perm {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (f : OrbifoldHomeo p) :
    ∏ i : Fin n, (f.1 (markedDisk hp i)).1 ^ 2 = (basePt1 hp).1 := by
  obtain ⟨π, hπ⟩ := orbifoldHomeo_perm_sq hp f
  calc ∏ i : Fin n, (f.1 (markedDisk hp i)).1 ^ 2
      = ∏ i : Fin n, (p (π i)) ^ 2 := Finset.prod_congr rfl fun i _ => hπ i
    _ = ∏ i : Fin n, (p i) ^ 2 := Equiv.prod_comp π (fun i => (p i) ^ 2)

lemma prod_offDiag_perm {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (f : OrbifoldHomeo p) :
    ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, ((f.1 (markedDisk hp ij.1)).1 ^ 2 -
        (f.1 (markedDisk hp ij.2)).1 ^ 2) = (basePt2 hp).1 := by
  obtain ⟨π, hπ⟩ := orbifoldHomeo_perm_sq hp f
  calc ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((f.1 (markedDisk hp ij.1)).1 ^ 2 - (f.1 (markedDisk hp ij.2)).1 ^ 2)
      = ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, ((p (π ij.1)) ^ 2 - (p (π ij.2)) ^ 2) :=
        Finset.prod_congr rfl fun ij _ => by rw [hπ ij.1, hπ ij.2]
    _ = ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, ((p ij.1) ^ 2 - (p ij.2) ^ 2) := by
        refine Finset.prod_equiv (Equiv.prodCongr π π) ?_ ?_
        · intro ⟨i, j⟩
          simp [Finset.mem_offDiag, π.injective.eq_iff]
        · intro ⟨i, j⟩ _; rfl

/-- The first loop `t ↦ ∏ i, Γ(t, p_i)^2` in `ℂ \ {0}`. -/
noncomputable def loop1 {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {f : OrbifoldHomeo p} (Γ : DiskPath f.1) : Path (basePt1 hp) (basePt1 hp) where
  toFun t :=
    ⟨∏ i : Fin n, ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2,
      Finset.prod_ne_zero_iff.mpr fun i _ => disk_sq_ne_zero_of_path hp Γ t i⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_subtype_val.comp (continuous_snd.comp
      (Γ.toHomeo.continuous.comp (continuous_id.prodMk continuous_const)))).pow 2
  source' := by
    ext
    change ∏ i : Fin n, ((Γ.toHomeo (0, markedDisk hp i)).2.1) ^ 2 = _
    simp [Γ.at_zero, markedDisk, basePt1]
  target' := by
    ext
    change ∏ i : Fin n, ((Γ.toHomeo (1, markedDisk hp i)).2.1) ^ 2 = _
    simp only [Γ.at_one]
    exact prod_sq_perm hp f

/-- The second loop `t ↦ ∏_{i ≠ j} (Γ(t, p_i)^2 - Γ(t, p_j)^2)` in `ℂ \ {0}`. -/
noncomputable def loop2 {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {f : OrbifoldHomeo p} (Γ : DiskPath f.1) : Path (basePt2 hp) (basePt2 hp) where
  toFun t :=
    ⟨∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (((Γ.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
         ((Γ.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2),
      Finset.prod_ne_zero_iff.mpr fun ij hij =>
        disk_sq_sub_ne_zero_of_path hp Γ t (Finset.mem_offDiag.mp hij).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetProd _ fun ij _ => ?_
    refine ((continuous_subtype_val.comp (continuous_snd.comp
      (Γ.toHomeo.continuous.comp (continuous_id.prodMk continuous_const)))).pow 2).sub ?_
    exact (continuous_subtype_val.comp (continuous_snd.comp
      (Γ.toHomeo.continuous.comp (continuous_id.prodMk continuous_const)))).pow 2
  source' := by
    ext
    change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (((Γ.toHomeo (0, markedDisk hp ij.1)).2.1) ^ 2 -
         ((Γ.toHomeo (0, markedDisk hp ij.2)).2.1) ^ 2) = (basePt2 hp).1
    simp [Γ.at_zero, markedDisk, basePt2]
  target' := by
    ext
    change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (((Γ.toHomeo (1, markedDisk hp ij.1)).2.1) ^ 2 -
         ((Γ.toHomeo (1, markedDisk hp ij.2)).2.1) ^ 2) = (basePt2 hp).1
    simp only [Γ.at_one]
    exact prod_offDiag_perm hp f

/-- Path-independence: any two `DiskPath`s for the same `f : OrbifoldHomeo p` yield homotopic
`loop1` and homotopic `loop2` in `ℂ \ {0}`. -/
lemma diskPath_loops_homotopic {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {f : OrbifoldHomeo p} (Γ₁ Γ₂ : DiskPath f.1) :
    (loop1 hp Γ₁).Homotopic (loop1 hp Γ₂) ∧ (loop2 hp Γ₁).Homotopic (loop2 hp Γ₂) := by
  -- Loop of equivariant boundary-fixing homeomorphisms Λ = Γ₁⁻¹ ∘ Γ₂
  let Λ : (I × ClosedUnitDisk) ≃ₜ (I × ClosedUnitDisk) := Γ₂.toHomeo.trans Γ₁.toHomeo.symm
  have hΓ₁_symm_fst : ∀ t z, (Γ₁.toHomeo.symm (t, z)).1 = t := by
    intro t z
    have h := Γ₁.fst_eq (Γ₁.toHomeo.symm (t, z)).1 (Γ₁.toHomeo.symm (t, z)).2
    rw [Prod.mk.eta, Γ₁.toHomeo.apply_symm_apply] at h
    exact h.symm
  have hΓ₁_symm_neg : ∀ t z, (Γ₁.toHomeo.symm (t, diskNeg z)).2 =
      diskNeg (Γ₁.toHomeo.symm (t, z)).2 := by
    intro t z
    have hp1 : Γ₁.toHomeo (t, diskNeg (Γ₁.toHomeo.symm (t, z)).2) = (t, diskNeg z) := by
      refine Prod.ext (Γ₁.fst_eq t _) ?_
      rw [Γ₁.neg_eq]
      have hη : (t, (Γ₁.toHomeo.symm (t, z)).2) = Γ₁.toHomeo.symm (t, z) :=
        Prod.ext (hΓ₁_symm_fst t z).symm rfl
      rw [hη, Γ₁.toHomeo.apply_symm_apply]
    have h2 := congrArg (fun q => (Γ₁.toHomeo.symm q).2) hp1
    simpa using h2.symm
  have hΓ₁_symm_bd : ∀ t z, ‖z.1‖ = 1 → (Γ₁.toHomeo.symm (t, z)).2 = z := by
    intro t z hz
    have hp1 : Γ₁.toHomeo (t, z) = (t, z) := Prod.ext (Γ₁.fst_eq t z) (Γ₁.bd_eq t z hz)
    have h2 := congrArg (fun q => (Γ₁.toHomeo.symm q).2) hp1
    simpa using h2.symm
  have hΛ_fst : ∀ t z, (Λ (t, z)).1 = t := by
    intro t z
    have hpair : Γ₂.toHomeo (t, z) = (t, (Γ₂.toHomeo (t, z)).2) := Prod.ext (Γ₂.fst_eq t z) rfl
    rw [show Λ (t, z) = Γ₁.toHomeo.symm (Γ₂.toHomeo (t, z)) from rfl, hpair, hΓ₁_symm_fst]
  have hΛ_zero : ∀ z, (Λ (0, z)).2 = z := by
    intro z
    have hp2 : Γ₂.toHomeo (0, z) = (0, z) := Prod.ext (Γ₂.fst_eq 0 z) (Γ₂.at_zero z)
    have hp1 : Γ₁.toHomeo (0, z) = (0, z) := Prod.ext (Γ₁.fst_eq 0 z) (Γ₁.at_zero z)
    change (Γ₁.toHomeo.symm (Γ₂.toHomeo (0, z))).2 = z
    rw [hp2, ← hp1, Γ₁.toHomeo.symm_apply_apply]
  have hΛ_one : ∀ z, (Λ (1, z)).2 = z := by
    intro z
    have hp2 : Γ₂.toHomeo (1, z) = (1, f.1 z) := Prod.ext (Γ₂.fst_eq 1 z) (Γ₂.at_one z)
    have hp1 : Γ₁.toHomeo (1, z) = (1, f.1 z) := Prod.ext (Γ₁.fst_eq 1 z) (Γ₁.at_one z)
    change (Γ₁.toHomeo.symm (Γ₂.toHomeo (1, z))).2 = z
    rw [hp2, ← hp1, Γ₁.toHomeo.symm_apply_apply]
  have hΛ_neg : ∀ t z, (Λ (t, diskNeg z)).2 = diskNeg (Λ (t, z)).2 := by
    intro t z
    have hp2 : Γ₂.toHomeo (t, diskNeg z) = (t, diskNeg (Γ₂.toHomeo (t, z)).2) :=
      Prod.ext (Γ₂.fst_eq t _) (Γ₂.neg_eq t z)
    have hp2' : Γ₂.toHomeo (t, z) = (t, (Γ₂.toHomeo (t, z)).2) := Prod.ext (Γ₂.fst_eq t z) rfl
    change (Γ₁.toHomeo.symm (Γ₂.toHomeo (t, diskNeg z))).2 =
      diskNeg (Γ₁.toHomeo.symm (Γ₂.toHomeo (t, z))).2
    rw [hp2, hΓ₁_symm_neg, ← hp2']
  have hΛ_bd : ∀ t z, ‖z.1‖ = 1 → (Λ (t, z)).2 = z := by
    intro t z hz
    have hp2 : Γ₂.toHomeo (t, z) = (t, z) := Prod.ext (Γ₂.fst_eq t z) (Γ₂.bd_eq t z hz)
    change (Γ₁.toHomeo.symm (Γ₂.toHomeo (t, z))).2 = z
    rw [hp2, hΓ₁_symm_bd t z hz]
  have hΛ_slice_homeo : ∀ t : I, ∃ h : ClosedUnitDisk ≃ₜ ClosedUnitDisk,
      (∀ z, h z = (Λ (t, z)).2) ∧ IsEquivDiskHomeo h := by
    intro t
    have hΛ_symm_fst : ∀ s w, (Λ.symm (s, w)).1 = s := by
      intro s w
      have h := hΛ_fst (Λ.symm (s, w)).1 (Λ.symm (s, w)).2
      rw [Prod.mk.eta, Λ.apply_symm_apply] at h
      exact h.symm
    let h : ClosedUnitDisk ≃ₜ ClosedUnitDisk :=
      { toFun := fun z => (Λ (t, z)).2
        invFun := fun z => (Λ.symm (t, z)).2
        left_inv := fun z => by
          dsimp only
          have hpair : (t, (Λ (t, z)).2) = Λ (t, z) := Prod.ext (hΛ_fst t z).symm rfl
          rw [hpair, Λ.symm_apply_apply]
        right_inv := fun z => by
          dsimp only
          have hpair : (t, (Λ.symm (t, z)).2) = Λ.symm (t, z) :=
            Prod.ext (hΛ_symm_fst t z).symm rfl
          rw [hpair, Λ.apply_symm_apply]
        continuous_toFun := continuous_snd.comp (Λ.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_invFun := continuous_snd.comp (Λ.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
    exact ⟨h, fun _ => rfl, hΛ_neg t, hΛ_bd t⟩
  -- Homotopy K(s, t, z) = (Γ₁ (t, alexFun (Λ_t) s z)).2
  let K : I × I × ClosedUnitDisk → ClosedUnitDisk := fun q =>
    (Γ₁.toHomeo (q.2.1, alexFun (fun w => (Λ (q.2.1, w)).2) q.1 q.2.2)).2
  have hK_cont : Continuous K := by
    have halex := continuous_alexFun_general (X := I) (fun q => (Λ q).2)
      (continuous_snd.comp Λ.continuous) hΛ_bd
    have hcomp : Continuous (fun q : I × I × ClosedUnitDisk =>
        (q.2.1, alexFun (fun w => (Λ (q.2.1, w)).2) q.1 q.2.2)) :=
      (continuous_fst.comp continuous_snd).prodMk
        (halex.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    exact continuous_snd.comp (Γ₁.toHomeo.continuous.comp hcomp)
  have hK_inj : ∀ s t : I, Function.Injective (fun z => K (s, t, z)) := by
    intro s t z₁ z₂ heq
    have h1 := Γ₁.slice_injective t heq
    obtain ⟨h, hh, hheq⟩ := hΛ_slice_homeo t
    have h2 : alexFun h s z₁ = alexFun h s z₂ := by
      have : (fun w => (Λ (t, w)).2) = h := funext fun w => (hh w).symm
      rwa [← this]
    have h3 := congrArg (alexFun h.symm s) h2
    rwa [alexFun_left_inv hheq.2, alexFun_left_inv hheq.2] at h3
  have hK_neg : ∀ s t z, K (s, t, diskNeg z) = diskNeg (K (s, t, z)) := by
    intro s t z
    change (Γ₁.toHomeo (t, alexFun (fun w => (Λ (t, w)).2) s (diskNeg z))).2 = _
    rw [alexFun_neg (hΛ_neg t), Γ₁.neg_eq]
  have hK_zero_pt : ∀ s t, (K (s, t, ⟨0, by simp⟩)).1 = 0 := by
    intro s t
    have h0 : diskNeg ⟨0, by simp⟩ = ⟨0, by simp⟩ := by ext; simp [diskNeg]
    have h1 := hK_neg s t ⟨0, by simp⟩
    rw [h0] at h1
    have h2 : (K (s, t, ⟨0, by simp⟩)).1 = -(K (s, t, ⟨0, by simp⟩)).1 := congrArg Subtype.val h1
    have h3 : (2 : ℂ) * (K (s, t, ⟨0, by simp⟩)).1 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  have hK_ne_zero : ∀ s t i, (K (s, t, markedDisk hp i)).1 ^ 2 ≠ 0 := by
    intro s t i
    apply pow_ne_zero 2
    intro h0
    have h1 : K (s, t, markedDisk hp i) = K (s, t, ⟨0, by simp⟩) := by
      ext; rw [h0, hK_zero_pt]
    exact hp.1 i (congrArg Subtype.val (hK_inj s t h1))
  have hK_sub_ne : ∀ s t {i j : Fin n}, i ≠ j →
      (K (s, t, markedDisk hp i)).1 ^ 2 - (K (s, t, markedDisk hp j)).1 ^ 2 ≠ 0 := by
    intro s t i j hij h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with heq | hneg
    · have h1 := congrArg Subtype.val (hK_inj s t (Subtype.ext heq))
      exact hij (hp.2.2 (by dsimp only [markedDisk] at h1 ⊢; rw [h1]))
    · have h1 : K (s, t, markedDisk hp i) = K (s, t, diskNeg (markedDisk hp j)) := by
        rw [hK_neg]; exact Subtype.ext hneg
      have h2 := congrArg Subtype.val (hK_inj s t h1)
      dsimp only [markedDisk, diskNeg] at h2
      exact hij (hp.2.2 (by dsimp only; rw [h2, neg_sq]))
  have hK_s0 : ∀ t z, K (0, t, z) = (Γ₁.toHomeo (t, z)).2 := fun t z => by
    change (Γ₁.toHomeo (t, alexFun _ 0 z)).2 = _
    rw [alexFun_zero]
  have hK_s1 : ∀ t z, K (1, t, z) = (Γ₂.toHomeo (t, z)).2 := fun t z => by
    change (Γ₁.toHomeo (t, alexFun _ 1 z)).2 = _
    rw [alexFun_one (hΛ_bd t)]
    have hpair : (t, (Λ (t, z)).2) = Λ (t, z) := Prod.ext (hΛ_fst t z).symm rfl
    rw [hpair]
    change (Γ₁.toHomeo (Γ₁.toHomeo.symm (Γ₂.toHomeo (t, z)))).2 = _
    rw [Γ₁.toHomeo.apply_symm_apply]
  have hK_t0 : ∀ s z, K (s, 0, z) = z := fun s z => by
    change (Γ₁.toHomeo (0, alexFun (fun w => (Λ (0, w)).2) s z)).2 = z
    rw [Γ₁.at_zero]
    have hfun : (fun w => (Λ (0, w)).2) = id := funext hΛ_zero
    rw [hfun]
    unfold alexFun
    split_ifs with h
    · have htpos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h
      have htne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      ext; change ((s : ℝ) : ℂ) * (z.1 / ((s : ℝ) : ℂ)) = z.1; field_simp [htne]
    · rfl
  have hK_t1 : ∀ s z, K (s, 1, z) = f.1 z := fun s z => by
    change (Γ₁.toHomeo (1, alexFun (fun w => (Λ (1, w)).2) s z)).2 = f.1 z
    rw [Γ₁.at_one]
    have hfun : (fun w => (Λ (1, w)).2) = id := funext hΛ_one
    rw [hfun]
    congr 1
    unfold alexFun
    split_ifs with h
    · have htpos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (norm_nonneg z.1) h
      have htne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      ext; change ((s : ℝ) : ℂ) * (z.1 / ((s : ℝ) : ℂ)) = z.1; field_simp [htne]
    · rfl
  constructor
  · refine ⟨{
      toFun := fun st =>
        ⟨∏ i : Fin n, (K (st.1, st.2, markedDisk hp i)).1 ^ 2,
          Finset.prod_ne_zero_iff.mpr fun i _ => hK_ne_zero st.1 st.2 i⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_finsetProd _ fun i _ => ?_
        exact (continuous_subtype_val.comp (hK_cont.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).pow 2
      map_zero_left := fun t => by ext; simp [hK_s0, loop1]
      map_one_left := fun t => by ext; simp [hK_s1, loop1]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · ext
          change ∏ i : Fin n, (K (s, 0, markedDisk hp i)).1 ^ 2 =
            ∏ i : Fin n, ((Γ₁.toHomeo (0, markedDisk hp i)).2.1) ^ 2
          simp [hK_t0, Γ₁.at_zero]
        · ext
          change ∏ i : Fin n, (K (s, 1, markedDisk hp i)).1 ^ 2 =
            ∏ i : Fin n, ((Γ₁.toHomeo (1, markedDisk hp i)).2.1) ^ 2
          simp [hK_t1, Γ₁.at_one] }⟩
  · refine ⟨{
      toFun := fun st =>
        ⟨∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
            ((K (st.1, st.2, markedDisk hp ij.1)).1 ^ 2 -
             (K (st.1, st.2, markedDisk hp ij.2)).1 ^ 2),
          Finset.prod_ne_zero_iff.mpr fun ij hij =>
            hK_sub_ne st.1 st.2 (Finset.mem_offDiag.mp hij).2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_finsetProd _ fun ij _ => ?_
        exact ((continuous_subtype_val.comp (hK_cont.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).pow 2).sub
          ((continuous_subtype_val.comp (hK_cont.comp
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).pow 2)
      map_zero_left := fun t => by ext; simp [hK_s0, loop2]
      map_one_left := fun t => by ext; simp [hK_s1, loop2]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · ext
          change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              ((K (s, 0, markedDisk hp ij.1)).1 ^ 2 - (K (s, 0, markedDisk hp ij.2)).1 ^ 2) =
            ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γ₁.toHomeo (0, markedDisk hp ij.1)).2.1) ^ 2 -
               ((Γ₁.toHomeo (0, markedDisk hp ij.2)).2.1) ^ 2)
          simp [hK_t0, Γ₁.at_zero]
        · ext
          change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              ((K (s, 1, markedDisk hp ij.1)).1 ^ 2 - (K (s, 1, markedDisk hp ij.2)).1 ^ 2) =
            ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γ₁.toHomeo (1, markedDisk hp ij.1)).2.1) ^ 2 -
               ((Γ₁.toHomeo (1, markedDisk hp ij.2)).2.1) ^ 2)
          simp [hK_t1, Γ₁.at_one] }⟩

/-- Concatenation of two `DiskPath`s: first `Γg` on `[0, 1/2]`, then `Γf ∘ g` on `[1/2, 1]`. -/
noncomputable def DiskPath.concat {f g : ClosedUnitDisk ≃ₜ ClosedUnitDisk}
    (hg : IsEquivDiskHomeo g) (Γg : DiskPath g) (Γf : DiskPath f) : DiskPath (f * g) := by
  let toF : I × ClosedUnitDisk → I × ClosedUnitDisk := fun ⟨t, z⟩ =>
    if h : (t : ℝ) ≤ (1 : ℝ) / 2 then
      (t, (Γg.toHomeo (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, z)).2)
    else
      (t, (Γf.toHomeo (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, g z)).2)
  let invF : I × ClosedUnitDisk → I × ClosedUnitDisk := fun ⟨t, z⟩ =>
    if h : (t : ℝ) ≤ (1 : ℝ) / 2 then
      (t, (Γg.toHomeo.symm (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, z)).2)
    else
      (t, g.symm (Γf.toHomeo.symm (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, z)).2)
  have hΓg_symm_fst : ∀ s w, (Γg.toHomeo.symm (s, w)).1 = s := by
    intro s w
    have h := Γg.fst_eq (Γg.toHomeo.symm (s, w)).1 (Γg.toHomeo.symm (s, w)).2
    rw [Prod.mk.eta, Γg.toHomeo.apply_symm_apply] at h; exact h.symm
  have hΓf_symm_fst : ∀ s w, (Γf.toHomeo.symm (s, w)).1 = s := by
    intro s w
    have h := Γf.fst_eq (Γf.toHomeo.symm (s, w)).1 (Γf.toHomeo.symm (s, w)).2
    rw [Prod.mk.eta, Γf.toHomeo.apply_symm_apply] at h; exact h.symm
  let A : Set (I × ClosedUnitDisk) := {q | (q.1 : ℝ) ≤ (1 : ℝ) / 2}
  let B : Set (I × ClosedUnitDisk) := {q | (1 : ℝ) / 2 ≤ (q.1 : ℝ)}
  have hA_cl : IsClosed A := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hB_cl : IsClosed B := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hAB : A ∪ B = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
    exact le_total (q.1 : ℝ) ((1 : ℝ) / 2)
  have htoF_cont : Continuous toF := by
    have hcontA : ContinuousOn toF A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let fA : A → I × ClosedUnitDisk := fun q =>
        have hq : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 := q.2
        (q.1.1, (Γg.toHomeo (⟨2 * (q.1.1 : ℝ), by constructor <;> linarith [q.1.1.2.1]⟩, q.1.2)).2)
      have heq : A.domRestrict toF = fA := by
        funext q
        have hq : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 := q.2
        change (if h : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = fA q
        rw [dif_pos hq]
      rw [heq]
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      refine continuous_snd.comp (Γg.toHomeo.continuous.comp ?_)
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
      exact (continuous_const.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    have hcontB : ContinuousOn toF B := by
      rw [continuousOn_iff_continuous_domRestrict]
      let fB : B → I × ClosedUnitDisk := fun q =>
        have hq : (1 : ℝ) / 2 ≤ (q.1.1 : ℝ) := q.2
        (q.1.1, (Γf.toHomeo (⟨2 * (q.1.1 : ℝ) - 1, by constructor <;> linarith [q.1.1.2.2]⟩,
          g q.1.2)).2)
      have heq : B.domRestrict toF = fB := by
        funext q
        have hq : (1 : ℝ) / 2 ≤ (q.1.1 : ℝ) := q.2
        change (if h : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = fB q
        split_ifs with h
        · refine Prod.ext rfl ?_
          have hhalf : (q.1.1 : ℝ) = (1 : ℝ) / 2 := le_antisymm h hq
          have h1 : (⟨2 * (q.1.1 : ℝ), by constructor <;> linarith [q.1.1.2.1]⟩ : I) = 1 := by
            ext; simp [hhalf]
          have h0 : (⟨2 * (q.1.1 : ℝ) - 1, by constructor <;> linarith [q.1.1.2.2]⟩ : I) = 0 := by
            ext; simp [hhalf]
          dsimp only [fB]
          rw [h1, h0, Γg.at_one, Γf.at_zero]
        · rfl
      rw [heq]
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      refine continuous_snd.comp (Γf.toHomeo.continuous.comp ?_)
      refine Continuous.prodMk ?_ (g.continuous.comp (continuous_snd.comp continuous_subtype_val))
      exact ((continuous_const.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).sub continuous_const).subtype_mk _
    exact continuousOn_univ.mp (hAB ▸ hcontA.union_of_isClosed hcontB hA_cl hB_cl)
  have hinvF_cont : Continuous invF := by
    have hcontA : ContinuousOn invF A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let fA : A → I × ClosedUnitDisk := fun q =>
        have hq : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 := q.2
        (q.1.1, (Γg.toHomeo.symm (⟨2 * (q.1.1 : ℝ), by constructor <;> linarith [q.1.1.2.1]⟩, q.1.2)).2)
      have heq : A.domRestrict invF = fA := by
        funext q
        have hq : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 := q.2
        change (if h : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = fA q
        rw [dif_pos hq]
      rw [heq]
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      refine continuous_snd.comp (Γg.toHomeo.symm.continuous.comp ?_)
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
      exact (continuous_const.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    have hcontB : ContinuousOn invF B := by
      rw [continuousOn_iff_continuous_domRestrict]
      let fB : B → I × ClosedUnitDisk := fun q =>
        have hq : (1 : ℝ) / 2 ≤ (q.1.1 : ℝ) := q.2
        (q.1.1, g.symm (Γf.toHomeo.symm
          (⟨2 * (q.1.1 : ℝ) - 1, by constructor <;> linarith [q.1.1.2.2]⟩, q.1.2)).2)
      have heq : B.domRestrict invF = fB := by
        funext q
        have hq : (1 : ℝ) / 2 ≤ (q.1.1 : ℝ) := q.2
        change (if h : (q.1.1 : ℝ) ≤ (1 : ℝ) / 2 then _ else _) = fB q
        split_ifs with h
        · refine Prod.ext rfl ?_
          have hhalf : (q.1.1 : ℝ) = (1 : ℝ) / 2 := le_antisymm h hq
          have h1 : (⟨2 * (q.1.1 : ℝ), by constructor <;> linarith [q.1.1.2.1]⟩ : I) = 1 := by
            ext; simp [hhalf]
          have h0 : (⟨2 * (q.1.1 : ℝ) - 1, by constructor <;> linarith [q.1.1.2.2]⟩ : I) = 0 := by
            ext; simp [hhalf]
          dsimp only [fB]
          rw [h1, h0]
          have hg1 : Γg.toHomeo (1, g.symm q.1.2) = (1, q.1.2) := by
            refine Prod.ext (Γg.fst_eq 1 _) ?_; rw [Γg.at_one, g.apply_symm_apply]
          have hf0 : Γf.toHomeo (0, q.1.2) = (0, q.1.2) :=
            Prod.ext (Γf.fst_eq 0 _) (Γf.at_zero _)
          have hg1' := congrArg (fun p => (Γg.toHomeo.symm p).2) hg1
          have hf0' := congrArg (fun p => (Γf.toHomeo.symm p).2) hf0
          simp only [Homeomorph.symm_apply_apply] at hg1' hf0'
          rw [← hg1', ← hf0']
        · rfl
      rw [heq]
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      refine g.symm.continuous.comp (continuous_snd.comp (Γf.toHomeo.symm.continuous.comp ?_))
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
      exact ((continuous_const.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).sub continuous_const).subtype_mk _
    exact continuousOn_univ.mp (hAB ▸ hcontA.union_of_isClosed hcontB hA_cl hB_cl)
  refine
    { toHomeo :=
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨t, z⟩ => by
            dsimp only [toF, invF]
            split_ifs with h
            · refine Prod.ext rfl ?_
              let s : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
              have hpair : (s, (Γg.toHomeo (s, z)).2) = Γg.toHomeo (s, z) :=
                Prod.ext (Γg.fst_eq s z).symm rfl
              change (Γg.toHomeo.symm (s, (Γg.toHomeo (s, z)).2)).2 = z
              rw [hpair, Γg.toHomeo.symm_apply_apply]
            · refine Prod.ext rfl ?_
              let s : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
              have hpair : (s, (Γf.toHomeo (s, g z)).2) = Γf.toHomeo (s, g z) :=
                Prod.ext (Γf.fst_eq s (g z)).symm rfl
              change g.symm (Γf.toHomeo.symm (s, (Γf.toHomeo (s, g z)).2)).2 = z
              rw [hpair, Γf.toHomeo.symm_apply_apply, g.symm_apply_apply]
          right_inv := fun ⟨t, z⟩ => by
            dsimp only [toF, invF]
            split_ifs with h
            · refine Prod.ext rfl ?_
              let s : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
              have hpair : (s, (Γg.toHomeo.symm (s, z)).2) = Γg.toHomeo.symm (s, z) :=
                Prod.ext (hΓg_symm_fst s z).symm rfl
              change (Γg.toHomeo (s, (Γg.toHomeo.symm (s, z)).2)).2 = z
              rw [hpair, Γg.toHomeo.apply_symm_apply]
            · refine Prod.ext rfl ?_
              let s : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
              change (Γf.toHomeo (s, g (g.symm (Γf.toHomeo.symm (s, z)).2))).2 = z
              rw [g.apply_symm_apply]
              have hpair : (s, (Γf.toHomeo.symm (s, z)).2) = Γf.toHomeo.symm (s, z) :=
                Prod.ext (hΓf_symm_fst s z).symm rfl
              rw [hpair, Γf.toHomeo.apply_symm_apply]
          continuous_toFun := htoF_cont
          continuous_invFun := hinvF_cont }
      fst_eq := fun t z => by change (toF (t, z)).1 = t; dsimp only [toF]; split_ifs <;> rfl
      at_zero := fun z => by
        change (toF (0, z)).2 = z
        dsimp only [toF]
        rw [dif_pos (show ((0 : I) : ℝ) ≤ (1 : ℝ) / 2 by norm_num)]
        have h0 : (⟨2 * ((0 : I) : ℝ), by constructor <;> norm_num⟩ : I) = 0 := by ext; norm_num
        rw [h0, Γg.at_zero]
      at_one := fun z => by
        change (toF (1, z)).2 = (f * g) z
        dsimp only [toF]
        rw [dif_neg (show ¬ (((1 : I) : ℝ) ≤ (1 : ℝ) / 2) by norm_num)]
        have h1 : (⟨2 * ((1 : I) : ℝ) - 1, by constructor <;> norm_num⟩ : I) = 1 := by ext; norm_num
        rw [h1, Γf.at_one]; rfl
      neg_eq := fun t z => by
        change (toF (t, diskNeg z)).2 = diskNeg (toF (t, z)).2
        dsimp only [toF]
        split_ifs with h
        · exact Γg.neg_eq _ z
        · rw [hg.1, Γf.neg_eq]
      bd_eq := fun t z hz => by
        change (toF (t, z)).2 = z
        dsimp only [toF]
        split_ifs with h
        · exact Γg.bd_eq _ z hz
        · rw [hg.2 z hz, Γf.bd_eq _ z hz] }

lemma DiskPath.concat_apply_le {f g : ClosedUnitDisk ≃ₜ ClosedUnitDisk}
    (hg : IsEquivDiskHomeo g) (Γg : DiskPath g) (Γf : DiskPath f)
    {t : I} (ht : (t : ℝ) ≤ (1 : ℝ) / 2) (z : ClosedUnitDisk) :
    ((DiskPath.concat hg Γg Γf).toHomeo (t, z)).2 =
      (Γg.toHomeo (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, z)).2 := by
  change (if h : (t : ℝ) ≤ (1 : ℝ) / 2 then
    (t, (Γg.toHomeo (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, z)).2)
    else (t, (Γf.toHomeo (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, g z)).2)).2 = _
  rw [dif_pos ht]

lemma DiskPath.concat_apply_gt {f g : ClosedUnitDisk ≃ₜ ClosedUnitDisk}
    (hg : IsEquivDiskHomeo g) (Γg : DiskPath g) (Γf : DiskPath f)
    {t : I} (ht : ¬ (t : ℝ) ≤ (1 : ℝ) / 2) (z : ClosedUnitDisk) :
    ((DiskPath.concat hg Γg Γf).toHomeo (t, z)).2 =
      (Γf.toHomeo (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, g z)).2 := by
  change (if h : (t : ℝ) ≤ (1 : ℝ) / 2 then
    (t, (Γg.toHomeo (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, z)).2)
    else (t, (Γf.toHomeo (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, g z)).2)).2 = _
  rw [dif_neg ht]

/-- The winding-number homomorphism `OrbifoldHomeo p →* Multiplicative (ℤ × ℤ)`. -/
noncomputable def windHomeoHom {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p) :
    OrbifoldHomeo p →* Multiplicative (ℤ × ℤ) where
  toFun f :=
    let Γ := alexPath (f := f.1) ⟨f.2.1, f.2.2.1⟩
    let w1 := Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γ⟧))
    let w2 := Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γ⟧))
    Multiplicative.ofAdd (w1, w2)
  map_one' := by
    let Γ₀ : DiskPath (1 : OrbifoldHomeo p).1 :=
      { toHomeo := Homeomorph.refl _
        fst_eq := fun _ _ => rfl
        at_zero := fun _ => rfl
        at_one := fun _ => rfl
        neg_eq := fun _ _ => rfl
        bd_eq := fun _ _ _ => rfl }
    let Γ₁ : DiskPath (1 : OrbifoldHomeo p).1 :=
      alexPath (f := (1 : OrbifoldHomeo p).1) ⟨(1 : OrbifoldHomeo p).2.1, (1 : OrbifoldHomeo p).2.2.1⟩
    have hhom := diskPath_loops_homotopic hp Γ₁ Γ₀
    have h1 : loop1 hp Γ₀ = Path.refl (basePt1 hp) := by
      ext t
      change ∏ i : Fin n, ((Γ₀.toHomeo (t, markedDisk hp i)).2.1) ^ 2 = (basePt1 hp).1
      rfl
    have h2 : loop2 hp Γ₀ = Path.refl (basePt2 hp) := by
      ext t
      change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (((Γ₀.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
           ((Γ₀.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2) = (basePt2 hp).1
      rfl
    dsimp only
    change Multiplicative.ofAdd
        (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γ₁⟧)),
         Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γ₁⟧))) = 1
    rw [winding_homotopic hhom.1, winding_homotopic hhom.2, h1, h2, winding_refl, winding_refl]
    rfl
  map_mul' f g := by
    let Γf := alexPath (f := f.1) ⟨f.2.1, f.2.2.1⟩
    let Γg := alexPath (f := g.1) ⟨g.2.1, g.2.2.1⟩
    let Γfg := alexPath (f := (f * g).1) ⟨(f * g).2.1, (f * g).2.2.1⟩
    let Γc : DiskPath (f * g).1 := DiskPath.concat ⟨g.2.1, g.2.2.1⟩ Γg Γf
    have hhom := diskPath_loops_homotopic hp Γfg Γc
    obtain ⟨π, hπ⟩ := orbifoldHomeo_perm_sq hp g
    have hloop1_eq : loop1 hp Γc = (loop1 hp Γg).trans (loop1 hp Γf) := by
      ext t
      change ∏ i : Fin n, ((Γc.toHomeo (t, markedDisk hp i)).2.1) ^ 2 =
        (((loop1 hp Γg).trans (loop1 hp Γf)) t).1
      simp only [Path.trans_apply]
      split_ifs with ht
      · exact Finset.prod_congr rfl fun i _ => by
          rw [DiskPath.concat_apply_le ⟨g.2.1, g.2.2.1⟩ Γg Γf ht]
      · let s : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
        have hperm_pt : ∀ i : Fin n,
            ((Γf.toHomeo (s, g.1 (markedDisk hp i))).2.1) ^ 2 =
            ((Γf.toHomeo (s, markedDisk hp (π i))).2.1) ^ 2 := by
          intro i
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hπ i) with heq | hneg
          · have hpt : g.1 (markedDisk hp i) = markedDisk hp (π i) := Subtype.ext heq
            rw [hpt]
          · have hpt : g.1 (markedDisk hp i) = diskNeg (markedDisk hp (π i)) := Subtype.ext hneg
            rw [hpt, Γf.neg_eq]; simp [diskNeg]
        calc ∏ i : Fin n, ((Γc.toHomeo (t, markedDisk hp i)).2.1) ^ 2
            = ∏ i : Fin n, ((Γf.toHomeo (s, g.1 (markedDisk hp i))).2.1) ^ 2 :=
              Finset.prod_congr rfl fun i _ => by
                rw [DiskPath.concat_apply_gt ⟨g.2.1, g.2.2.1⟩ Γg Γf ht]
          _ = ∏ i : Fin n, ((Γf.toHomeo (s, markedDisk hp (π i))).2.1) ^ 2 :=
              Finset.prod_congr rfl fun i _ => hperm_pt i
          _ = ∏ i : Fin n, ((Γf.toHomeo (s, markedDisk hp i)).2.1) ^ 2 :=
              Equiv.prod_comp π (fun i => ((Γf.toHomeo (s, markedDisk hp i)).2.1) ^ 2)
    have hloop2_eq : loop2 hp Γc = (loop2 hp Γg).trans (loop2 hp Γf) := by
      ext t
      change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, _ =
        (((loop2 hp Γg).trans (loop2 hp Γf)) t).1
      simp only [Path.trans_apply]
      split_ifs with ht
      · exact Finset.prod_congr rfl fun ij _ => by
          rw [DiskPath.concat_apply_le ⟨g.2.1, g.2.2.1⟩ Γg Γf ht,
            DiskPath.concat_apply_le ⟨g.2.1, g.2.2.1⟩ Γg Γf ht]
      · let s : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
        have hperm_pt : ∀ i : Fin n,
            ((Γf.toHomeo (s, g.1 (markedDisk hp i))).2.1) ^ 2 =
            ((Γf.toHomeo (s, markedDisk hp (π i))).2.1) ^ 2 := by
          intro i
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hπ i) with heq | hneg
          · have hpt : g.1 (markedDisk hp i) = markedDisk hp (π i) := Subtype.ext heq
            rw [hpt]
          · have hpt : g.1 (markedDisk hp i) = diskNeg (markedDisk hp (π i)) := Subtype.ext hneg
            rw [hpt, Γf.neg_eq]; simp [diskNeg]
        calc ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γc.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
               ((Γc.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2)
            = ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γf.toHomeo (s, g.1 (markedDisk hp ij.1))).2.1) ^ 2 -
               ((Γf.toHomeo (s, g.1 (markedDisk hp ij.2))).2.1) ^ 2) :=
              Finset.prod_congr rfl fun ij _ => by
                rw [DiskPath.concat_apply_gt ⟨g.2.1, g.2.2.1⟩ Γg Γf ht,
                  DiskPath.concat_apply_gt ⟨g.2.1, g.2.2.1⟩ Γg Γf ht]
          _ = ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γf.toHomeo (s, markedDisk hp (π ij.1))).2.1) ^ 2 -
               ((Γf.toHomeo (s, markedDisk hp (π ij.2))).2.1) ^ 2) :=
              Finset.prod_congr rfl fun ij _ => by rw [hperm_pt ij.1, hperm_pt ij.2]
          _ = ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              (((Γf.toHomeo (s, markedDisk hp ij.1)).2.1) ^ 2 -
               ((Γf.toHomeo (s, markedDisk hp ij.2)).2.1) ^ 2) := by
              refine Finset.prod_equiv (Equiv.prodCongr π π) ?_ ?_
              · intro ⟨i, j⟩; simp [Finset.mem_offDiag, π.injective.eq_iff]
              · intro ⟨i, j⟩ _; rfl
    have hw1 : winding (basePt1 hp) (.fromPath ⟦loop1 hp Γfg⟧) =
        winding (basePt1 hp) (.fromPath ⟦loop1 hp Γg⟧) *
        winding (basePt1 hp) (.fromPath ⟦loop1 hp Γf⟧) := by
      rw [winding_homotopic hhom.1, hloop1_eq, winding_trans]
    have hw2 : winding (basePt2 hp) (.fromPath ⟦loop2 hp Γfg⟧) =
        winding (basePt2 hp) (.fromPath ⟦loop2 hp Γg⟧) *
        winding (basePt2 hp) (.fromPath ⟦loop2 hp Γf⟧) := by
      rw [winding_homotopic hhom.2, hloop2_eq, winding_trans]
    dsimp only
    change Multiplicative.ofAdd
        (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γfg⟧)),
         Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γfg⟧))) =
      Multiplicative.ofAdd
        (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γf⟧)),
         Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γf⟧))) *
      Multiplicative.ofAdd
        (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γg⟧)),
         Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γg⟧)))
    rw [hw1, hw2, toAdd_mul, toAdd_mul]
    rw [add_comm (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γg⟧))),
        add_comm (Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γg⟧)))]
    rfl

lemma windHomeoHom_eq_of_path {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (f : OrbifoldHomeo p) (Γ : DiskPath f.1) :
    windHomeoHom hp f =
      Multiplicative.ofAdd
        (Multiplicative.toAdd (winding (basePt1 hp) (.fromPath ⟦loop1 hp Γ⟧)),
         Multiplicative.toAdd (winding (basePt2 hp) (.fromPath ⟦loop2 hp Γ⟧))) := by
  have hhom := diskPath_loops_homotopic hp (alexPath (f := f.1) ⟨f.2.1, f.2.2.1⟩) Γ
  dsimp only [windHomeoHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [winding_homotopic hhom.1, winding_homotopic hhom.2]

/-- The winding-number homomorphism descends to `OrbifoldMod p →* Multiplicative (ℤ × ℤ)`. -/
noncomputable def windModHom {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p) :
    OrbifoldMod p →* Multiplicative (ℤ × ℤ) :=
  QuotientGroup.lift (orbifoldIsotopicId p) (windHomeoHom hp) (by
    rintro f ⟨Φ, h1, h2, h3, h4, h5, h6⟩
    let Γ : DiskPath f.1 :=
      { toHomeo := Φ, fst_eq := h1, at_zero := h2, at_one := h3, neg_eq := h4, bd_eq := h5 }
    -- Since `markedPreimage p` is finite and `I` is connected, `t ↦ (Φ (t, p_i)).2` is constant!
    have hfin : (markedPreimage p).Finite := by
      have hsub : markedPreimage p ⊆
          (Set.range (fun i : Fin n => markedDisk hp i)) ∪
          (Set.range (fun i : Fin n => diskNeg (markedDisk hp i))) := by
        rintro z ⟨i, hi | hi⟩
        · exact Or.inl ⟨i, Subtype.ext hi.symm⟩
        · exact Or.inr ⟨i, Subtype.ext (by simp [diskNeg, markedDisk, hi])⟩
      exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub
    have hconst : ∀ i : Fin n, ∀ t : I, (Γ.toHomeo (t, markedDisk hp i)).2 = markedDisk hp i := by
      intro i t
      let curve : I → ClosedUnitDisk := fun s => (Φ (s, markedDisk hp i)).2
      have hcont : Continuous curve :=
        continuous_snd.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))
      have hrange_sub : Set.range curve ⊆ markedPreimage p := by
        rintro _ ⟨s, rfl⟩
        exact (h6 s (markedDisk hp i)).mp ⟨i, Or.inl rfl⟩
      have hconn : IsPreconnected (Set.range curve) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image curve hcont.continuousOn
      have hfinite_range : (Set.range curve).Finite := hfin.subset hrange_sub
      have hsub : (Set.range curve).Subsingleton := by
        intro x hx y hy
        by_contra hxy
        have hopen1 : IsOpen ({x} : Set ClosedUnitDisk)ᶜ := isClosed_singleton.isOpen_compl
        have hopen2 : IsOpen (Set.range curve \ {x})ᶜ :=
          (hfinite_range.subset Set.sdiff_subset).isClosed.isOpen_compl
        have hcov : Set.range curve ⊆ {x}ᶜ ∪ (Set.range curve \ {x})ᶜ := by
          intro z _
          by_cases hzx : z = x
          · right; simp [hzx]
          · left; exact hzx
        have hdisj : (Set.range curve ∩ ({x}ᶜ ∩ (Set.range curve \ {x})ᶜ)).Nonempty :=
          hconn _ _ hopen1 hopen2 hcov ⟨y, hy, Ne.symm hxy⟩ ⟨x, hx, by simp⟩
        rcases hdisj with ⟨z, hz, hzx, hznot⟩
        exact hznot ⟨hz, hzx⟩
      have h0mem : markedDisk hp i ∈ Set.range curve := ⟨0, h2 (markedDisk hp i)⟩
      have htmem : curve t ∈ Set.range curve := ⟨t, rfl⟩
      exact hsub htmem h0mem
    have hl1 : loop1 hp Γ = Path.refl (basePt1 hp) := by
      ext t
      change ∏ i : Fin n, ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 = (basePt1 hp).1
      simp only [hconst]; rfl
    have hl2 : loop2 hp Γ = Path.refl (basePt2 hp) := by
      ext t
      change ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (((Γ.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
           ((Γ.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2) = (basePt2 hp).1
      simp only [hconst]; rfl
    rw [MonoidHom.mem_ker, windHomeoHom_eq_of_path hp f Γ, hl1, hl2, winding_refl, winding_refl]
    rfl)

/-! ### Part 6: Explicit radial twists and their winding numbers -/

/-- Piecewise linear ramp equal to `1` on `(-∞, a]` and `0` on `[b, ∞)` for `a < b`. -/
noncomputable def ramp (a b r : ℝ) : ℝ :=
  max 0 (min 1 ((b - r) / (b - a)))

lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

lemma ramp_of_le {a b r : ℝ} (hab : a < b) (hr : r ≤ a) : ramp a b r = 1 := by
  unfold ramp
  have h1 : 1 ≤ (b - r) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma ramp_of_ge {a b r : ℝ} (hab : a < b) (hr : b ≤ r) : ramp a b r = 0 := by
  unfold ramp
  have h0 : (b - r) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

/-- Radial twist homeomorphism `z ↦ exp(π i φ(‖z‖)) z` on `D`. -/
noncomputable def radialTwistHomeo (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ClosedUnitDisk ≃ₜ ClosedUnitDisk where
  toFun z := ⟨Complex.exp ((Real.pi * φ ‖z.1‖ : ℝ) * Complex.I) * z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact closedUnitDisk_norm_le z⟩
  invFun z := ⟨Complex.exp ((Real.pi * (-φ ‖z.1‖) : ℝ) * Complex.I) * z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact closedUnitDisk_norm_le z⟩
  left_inv z := by
    ext
    have hnorm : ‖Complex.exp ((Real.pi * φ ‖z.1‖ : ℝ) * Complex.I) * z.1‖ = ‖z.1‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp only
    rw [hnorm, ← mul_assoc, ← Complex.exp_add]
    have hsum : ((Real.pi * -φ ‖z.1‖ : ℝ) : ℂ) * Complex.I +
        ((Real.pi * φ ‖z.1‖ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hsum, Complex.exp_zero, one_mul]
  right_inv z := by
    ext
    have hnorm : ‖Complex.exp ((Real.pi * (-φ ‖z.1‖) : ℝ) * Complex.I) * z.1‖ = ‖z.1‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp only
    rw [hnorm, ← mul_assoc, ← Complex.exp_add]
    have hsum : ((Real.pi * φ ‖z.1‖ : ℝ) : ℂ) * Complex.I +
        ((Real.pi * -φ ‖z.1‖ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hsum, Complex.exp_zero, one_mul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_exp.comp ?_).mul continuous_subtype_val
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (hφ.comp (continuous_norm.comp continuous_subtype_val)))).mul
      continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_exp.comp ?_).mul continuous_subtype_val
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (hφ.neg.comp (continuous_norm.comp continuous_subtype_val)))).mul
      continuous_const

/-- The canonical `DiskPath` for `radialTwistHomeo φ` when `φ 1 = 0`. -/
noncomputable def radialTwistPath (φ : ℝ → ℝ) (hφ : Continuous φ) (hφ1 : φ 1 = 0) :
    DiskPath (radialTwistHomeo φ hφ) where
  toHomeo :=
    { toFun := fun ⟨t, z⟩ =>
        (t, ⟨Complex.exp ((Real.pi * ((t : ℝ) * φ ‖z.1‖) : ℝ) * Complex.I) * z.1, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I,
            one_mul]
          exact closedUnitDisk_norm_le z⟩)
      invFun := fun ⟨t, z⟩ =>
        (t, ⟨Complex.exp ((Real.pi * -((t : ℝ) * φ ‖z.1‖) : ℝ) * Complex.I) * z.1, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I,
            one_mul]
          exact closedUnitDisk_norm_le z⟩)
      left_inv := fun ⟨t, z⟩ => by
        refine Prod.ext rfl (Subtype.ext ?_)
        have hnorm : ‖Complex.exp ((Real.pi * ((t : ℝ) * φ ‖z.1‖) : ℝ) * Complex.I) * z.1‖ =
            ‖z.1‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        dsimp only
        rw [hnorm, ← mul_assoc, ← Complex.exp_add]
        have hsum : ((Real.pi * -((t : ℝ) * φ ‖z.1‖) : ℝ) : ℂ) * Complex.I +
            ((Real.pi * ((t : ℝ) * φ ‖z.1‖) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [hsum, Complex.exp_zero, one_mul]
      right_inv := fun ⟨t, z⟩ => by
        refine Prod.ext rfl (Subtype.ext ?_)
        have hnorm : ‖Complex.exp ((Real.pi * -((t : ℝ) * φ ‖z.1‖) : ℝ) * Complex.I) * z.1‖ =
            ‖z.1‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        dsimp only
        rw [hnorm, ← mul_assoc, ← Complex.exp_add]
        have hsum : ((Real.pi * ((t : ℝ) * φ ‖z.1‖) : ℝ) : ℂ) * Complex.I +
            ((Real.pi * -((t : ℝ) * φ ‖z.1‖) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [hsum, Complex.exp_zero, one_mul]
      continuous_toFun := by
        refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
        refine (Complex.continuous_exp.comp ?_).mul (continuous_subtype_val.comp continuous_snd)
        exact (Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).mul
            (hφ.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))))).mul
          continuous_const
      continuous_invFun := by
        refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
        refine (Complex.continuous_exp.comp ?_).mul (continuous_subtype_val.comp continuous_snd)
        exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (((continuous_subtype_val.comp continuous_fst).mul
            (hφ.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).neg))).mul
          continuous_const }
  fst_eq := fun _ _ => rfl
  at_zero := fun z => by ext; simp
  at_one := fun z => by ext; simp [radialTwistHomeo]
  neg_eq := fun t z => by ext; simp [diskNeg]
  bd_eq := fun t z hz => by ext; simp [hz, hφ1]

/-- A radial twist with `φ 1 = 0` and `φ ‖p i‖ ∈ {0, 1}` belongs to `OrbifoldHomeo p`. -/
noncomputable def radialTwistOrb {n : ℕ} {p : Fin n → ℂ} (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφ1 : φ 1 = 0) (hφp : ∀ i : Fin n, φ ‖p i‖ = 0 ∨ φ ‖p i‖ = 1) : OrbifoldHomeo p :=
  ⟨radialTwistHomeo φ hφ, by
    refine ⟨fun z => by ext; simp [radialTwistHomeo, diskNeg],
      fun z hz => by ext; simp [radialTwistHomeo, hz, hφ1], fun z => ?_⟩
    have hact : ∀ i : Fin n, ∀ w : ClosedUnitDisk,
        (w.1 = p i ∨ w.1 = -p i) →
        ((radialTwistHomeo φ hφ w).1 = p i ∨ (radialTwistHomeo φ hφ w).1 = -p i) := by
      intro i w hw
      have hnw : ‖w.1‖ = ‖p i‖ := by rcases hw with h | h <;> simp [h]
      change Complex.exp ((Real.pi * φ ‖w.1‖ : ℝ) * Complex.I) * w.1 = p i ∨
        Complex.exp ((Real.pi * φ ‖w.1‖ : ℝ) * Complex.I) * w.1 = -p i
      rw [hnw]
      rcases hφp i with h0 | h1
      · rw [h0]; simp [hw]
      · rw [h1, mul_one, Complex.exp_pi_mul_I]
        rcases hw with h | h
        · exact Or.inr (by rw [h]; ring)
        · exact Or.inl (by rw [h]; ring)
    have hact_inv : ∀ i : Fin n, ∀ w : ClosedUnitDisk,
        (w.1 = p i ∨ w.1 = -p i) →
        ((radialTwistHomeo φ hφ).symm w).1 = p i ∨
        ((radialTwistHomeo φ hφ).symm w).1 = -p i := by
      intro i w hw
      have hnw : ‖w.1‖ = ‖p i‖ := by rcases hw with h | h <;> simp [h]
      change Complex.exp ((Real.pi * (-φ ‖w.1‖) : ℝ) * Complex.I) * w.1 = p i ∨
        Complex.exp ((Real.pi * (-φ ‖w.1‖) : ℝ) * Complex.I) * w.1 = -p i
      rw [hnw]
      rcases hφp i with h0 | h1
      · rw [h0]; simp [hw]
      · rw [h1, mul_neg, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
        rcases hw with h | h
        · exact Or.inr (by rw [h]; ring)
        · exact Or.inl (by rw [h]; ring)
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, hact i z hi⟩
    · rintro ⟨i, hi⟩
      have hmem := hact_inv i (radialTwistHomeo φ hφ z) hi
      rw [(radialTwistHomeo φ hφ).symm_apply_apply] at hmem
      exact ⟨i, hmem⟩⟩

/-- Exact winding-number computation for a radial twist with `φ = ramp a b` separating an inner
subset `S = {i | ‖p i‖ ≤ a}` from an outer subset `{i | b ≤ ‖p i‖}` (where `0 < a < b ≤ 1`). -/
lemma windHomeoHom_radialTwist_ramp {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    {a b : ℝ} (hab : a < b) (hb1 : b ≤ 1)
    (hsep : ∀ i : Fin n, ‖p i‖ ≤ a ∨ b ≤ ‖p i‖) :
    let S : Finset (Fin n) := Finset.univ.filter (fun i => ‖p i‖ ≤ a)
    let f := radialTwistOrb (p := p) (ramp a b) (continuous_ramp a b) (ramp_of_ge hab hb1)
      (fun i => (hsep i).elim (fun h => Or.inr (ramp_of_le hab h)) (fun h => Or.inl (ramp_of_ge hab h)))
    windHomeoHom hp f =
      Multiplicative.ofAdd ((S.card : ℤ), (S.card : ℤ) * ((S.card : ℤ) - 1)) := by
  intro S f
  let Γ : DiskPath f.1 := radialTwistPath (ramp a b) (continuous_ramp a b) (ramp_of_ge hab hb1)
  rw [windHomeoHom_eq_of_path hp f Γ]
  have hpt : ∀ (t : I) (i : Fin n),
      ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 =
        if i ∈ S then Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) * (p i) ^ 2
        else (p i) ^ 2 := by
    intro t i
    change (Complex.exp ((Real.pi * ((t : ℝ) * ramp a b ‖p i‖) : ℝ) * Complex.I) * p i) ^ 2 = _
    rw [mul_pow, ← Complex.exp_nat_mul]
    by_cases hi : i ∈ S
    · have hle : ‖p i‖ ≤ a := (Finset.mem_filter.mp hi).2
      rw [if_pos hi, ramp_of_le hab hle, mul_one]
      congr 2; push_cast; ring
    · have hge : b ≤ ‖p i‖ := by
        have hnot : ¬ (‖p i‖ ≤ a) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact (hsep i).resolve_left hnot
      rw [if_neg hi, ramp_of_ge hab hge]
      simp
  -- Compute winding of `loop1 hp Γ`
  have hw1 : winding (basePt1 hp) (.fromPath ⟦loop1 hp Γ⟧) = Multiplicative.ofAdd (S.card : ℤ) := by
    let Γ₁ : C(I, ℂ) :=
      ⟨fun t => Complex.log (basePt1 hp).1 + (S.card : ℂ) * ((t : ℝ) * (2 * Real.pi * Complex.I)),
        continuous_const.add (continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const))⟩
    refine winding_of_lift (loop1 hp Γ) Γ₁ ?_ (S.card : ℤ) ?_
    · intro t
      change Complex.exp (Complex.log (basePt1 hp).1 +
          (S.card : ℂ) * ((t : ℝ) * (2 * Real.pi * Complex.I))) =
        ∏ i : Fin n, ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2
      rw [Complex.exp_add, Complex.exp_log (basePt1 hp).2]
      calc (basePt1 hp).1 * Complex.exp ((S.card : ℂ) * ((t : ℝ) * (2 * Real.pi * Complex.I)))
          = (∏ i : Fin n, (p i) ^ 2) *
            (∏ i : Fin n, if i ∈ S then Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) else 1) := by
            congr 1
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
              ← Complex.exp_nat_mul]
            have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
            rw [hfilt]
        _ = ∏ i : Fin n, ((if i ∈ S then Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) else 1) *
              (p i) ^ 2) := by
            rw [mul_comm, ← Finset.prod_mul_distrib]
        _ = ∏ i : Fin n, ((Γ.toHomeo (t, markedDisk hp i)).2.1) ^ 2 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hpt t i]
            split_ifs <;> simp
    · change (Complex.log (basePt1 hp).1 + (S.card : ℂ) * ((1 : ℝ) * (2 * Real.pi * Complex.I))) -
        (Complex.log (basePt1 hp).1 + (S.card : ℂ) * ((0 : ℝ) * (2 * Real.pi * Complex.I))) =
        ((S.card : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      push_cast; ring
  -- Compute winding of `loop2 hp Γ` by lifting each off-diagonal factor!
  have hw2 : winding (basePt2 hp) (.fromPath ⟦loop2 hp Γ⟧) =
      Multiplicative.ofAdd ((S.card : ℤ) * ((S.card : ℤ) - 1)) := by
    let factorLift (ij : Fin n × Fin n) (t : I) : ℂ :=
      if ij.1 ∈ S ∧ ij.2 ∈ S then
        Complex.log ((p ij.1) ^ 2 - (p ij.2) ^ 2) + (t : ℝ) * (2 * Real.pi * Complex.I)
      else if ij.1 ∈ S ∧ ij.2 ∉ S then
        Complex.log (-(p ij.2) ^ 2) +
          Complex.log (1 - Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
            ((p ij.1) ^ 2 / (p ij.2) ^ 2))
      else if ij.1 ∉ S ∧ ij.2 ∈ S then
        Complex.log ((p ij.1) ^ 2) +
          Complex.log (1 - Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
            ((p ij.2) ^ 2 / (p ij.1) ^ 2))
      else
        Complex.log ((p ij.1) ^ 2 - (p ij.2) ^ 2)
    have hslit : ∀ {u v : Fin n}, u ∈ S → v ∉ S → ∀ t : I,
        1 - Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
          ((p u) ^ 2 / (p v) ^ 2) ∈ Complex.slitPlane := by
      intro u v hu hv t
      rw [Complex.mem_slitPlane_iff]
      left
      have hu_le : ‖p u‖ ≤ a := (Finset.mem_filter.mp hu).2
      have hv_ge : b ≤ ‖p v‖ := (hsep v).resolve_left
        (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hv_pos : 0 < ‖p v‖ := norm_pos_iff.mpr (hp.1 v)
      have hlt : ‖p u‖ < ‖p v‖ := lt_of_le_of_lt hu_le (lt_of_lt_of_le hab hv_ge)
      have hnorm_lt : ‖Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
          ((p u) ^ 2 / (p v) ^ 2)‖ < 1 := by
        have hexp1 : ‖Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I))‖ = 1 := by
          have : ((t : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              (((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp1, one_mul, norm_div, norm_pow, norm_pow]
        rw [div_lt_one (sq_pos_of_pos hv_pos)]
        nlinarith [norm_nonneg (p u)]
      have hre_le := Complex.re_le_norm (Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
        ((p u) ^ 2 / (p v) ^ 2))
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hfl_cont : ∀ ij ∈ Finset.univ.offDiag, Continuous (factorLift ij) := by
      intro ij _
      unfold factorLift
      split_ifs with h1 h2 h3
      · exact continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      · refine continuous_const.add ?_
        have hinner : Continuous (fun t : I =>
            1 - Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
              ((p ij.1) ^ 2 / (p ij.2) ^ 2)) :=
          continuous_const.sub ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).mul
            continuous_const)
        rw [continuous_iff_continuousAt]
        intro t
        exact (hinner.continuousAt).clog (hslit h2.1 h2.2 t)
      · refine continuous_const.add ?_
        have hinner : Continuous (fun t : I =>
            1 - Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) *
              ((p ij.2) ^ 2 / (p ij.1) ^ 2)) :=
          continuous_const.sub ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).mul
            continuous_const)
        rw [continuous_iff_continuousAt]
        intro t
        exact (hinner.continuousAt).clog (hslit h3.2 h3.1 t)
      · exact continuous_const
    have hfl_exp : ∀ ij ∈ Finset.univ.offDiag, ∀ t : I,
        Complex.exp (factorLift ij t) =
          ((Γ.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
          ((Γ.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2 := by
      intro ij hij t
      have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
      have hsub_ne : (p ij.1) ^ 2 - (p ij.2) ^ 2 ≠ 0 :=
        sub_ne_zero.mpr (fun h => hne (hp.2.2 h))
      rw [hpt t ij.1, hpt t ij.2]
      unfold factorLift
      by_cases hi : ij.1 ∈ S <;> by_cases hj : ij.2 ∈ S
      · simp only [hi, hj, and_self, ↓reduceIte]
        rw [Complex.exp_add, Complex.exp_log hsub_ne]; ring
      · simp only [hi, hj, and_false, and_true, not_false_eq_true, ↓reduceIte]
        rw [Complex.exp_add,
          Complex.exp_log (neg_ne_zero.mpr (pow_ne_zero 2 (hp.1 ij.2))),
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit hi hj t))]
        have hp2 : p ij.2 ≠ 0 := hp.1 ij.2
        field_simp [hp2]; ring
      · simp only [hi, hj, false_and, true_and, not_false_eq_true, ↓reduceIte]
        rw [Complex.exp_add,
          Complex.exp_log (pow_ne_zero 2 (hp.1 ij.1)),
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit hj hi t))]
        have hp1 : p ij.1 ≠ 0 := hp.1 ij.1
        field_simp [hp1]
      · simp only [hi, hj, and_self, and_false, false_and, ↓reduceIte]
        rw [Complex.exp_log hsub_ne]
    have hfl_diff : ∀ ij ∈ Finset.univ.offDiag,
        factorLift ij 1 - factorLift ij 0 =
          if ij.1 ∈ S ∧ ij.2 ∈ S then 2 * Real.pi * Complex.I else 0 := by
      intro ij _
      unfold factorLift
      have hexp1 : Complex.exp (((1 : I) : ℝ) * (2 * Real.pi * Complex.I)) = 1 := by
        simp [Complex.exp_two_pi_mul_I]
      have hexp0 : Complex.exp (((0 : I) : ℝ) * (2 * Real.pi * Complex.I)) = 1 := by
        simp
      split_ifs with h1 h2 h3
      · simp
      · rw [hexp1, hexp0]; ring
      · rw [hexp1, hexp0]; ring
      · ring
    let Γ₂ : C(I, ℂ) :=
      ⟨fun t => ∑ ij ∈ Finset.univ.offDiag, factorLift ij t,
        continuous_finsetSum _ fun ij hij => hfl_cont ij hij⟩
    refine winding_of_lift (loop2 hp Γ) Γ₂ ?_ ((S.card : ℤ) * ((S.card : ℤ) - 1)) ?_
    · intro t
      change Complex.exp (∑ ij ∈ Finset.univ.offDiag, factorLift ij t) =
        ∏ ij ∈ Finset.univ.offDiag,
          (((Γ.toHomeo (t, markedDisk hp ij.1)).2.1) ^ 2 -
           ((Γ.toHomeo (t, markedDisk hp ij.2)).2.1) ^ 2)
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun ij hij => hfl_exp ij hij t
    · change (∑ ij ∈ Finset.univ.offDiag, factorLift ij 1) -
          (∑ ij ∈ Finset.univ.offDiag, factorLift ij 0) =
        (((S.card : ℤ) * ((S.card : ℤ) - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      rw [← Finset.sum_sub_distrib]
      calc ∑ ij ∈ Finset.univ.offDiag, (factorLift ij 1 - factorLift ij 0)
          = ∑ ij ∈ Finset.univ.offDiag,
              (if ij.1 ∈ S ∧ ij.2 ∈ S then (2 * Real.pi * Complex.I : ℂ) else 0) :=
            Finset.sum_congr rfl fun ij hij => hfl_diff ij hij
        _ = ((Finset.univ.offDiag.filter (fun ij : Fin n × Fin n => ij.1 ∈ S ∧ ij.2 ∈ S)).card : ℂ) *
              (2 * Real.pi * Complex.I) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = (S.offDiag.card : ℂ) * (2 * Real.pi * Complex.I) := by
            have hfilt : Finset.univ.offDiag.filter (fun ij : Fin n × Fin n => ij.1 ∈ S ∧ ij.2 ∈ S) =
                S.offDiag := by
              ext ⟨i, j⟩
              simp [Finset.mem_offDiag]
              tauto
            rw [hfilt]
        _ = (((S.card : ℤ) * ((S.card : ℤ) - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            congr 1
            rw [Finset.offDiag_card]
            have hnat : (S.card * S.card - S.card : ℕ) = S.card * (S.card - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
            rw [hnat]
            rcases Nat.eq_zero_or_pos S.card with hc | hc
            · simp [hc]
            · push_cast [Nat.cast_sub hc]
              ring
  rw [hw1, hw2]
  simp only [toAdd_ofAdd]

/-! ### Part 7: Reducing arbitrary marked-point configurations to non-constant-norm ones -/

/-- Conjugation by an equivariant boundary-fixing homeomorphism `h` of `D` induces an
isomorphism `OrbifoldMod p ≃* OrbifoldMod (fun i => (h (markedDisk hp i)).1)`. -/
noncomputable def conjOrbifoldMod {n : ℕ} {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (h : ClosedUnitDisk ≃ₜ ClosedUnitDisk) (hh : IsEquivDiskHomeo h) :
    OrbifoldMod p ≃* OrbifoldMod (fun i => (h (markedDisk hp i)).1) := by
  let q : Fin n → ℂ := fun i => (h (markedDisk hp i)).1
  have hmem_iff : ∀ z : ClosedUnitDisk, z ∈ markedPreimage p ↔ h z ∈ markedPreimage q := by
    intro z
    constructor
    · rintro ⟨i, hi | hi⟩
      · refine ⟨i, Or.inl ?_⟩
        have hz : z = markedDisk hp i := Subtype.ext hi
        rw [hz]
      · refine ⟨i, Or.inr ?_⟩
        have hz : z = diskNeg (markedDisk hp i) := Subtype.ext hi
        rw [hz, hh.1]; rfl
    · rintro ⟨i, hi | hi⟩
      · refine ⟨i, Or.inl ?_⟩
        have hz : h z = h (markedDisk hp i) := Subtype.ext hi
        exact congrArg Subtype.val (h.injective hz)
      · refine ⟨i, Or.inr ?_⟩
        have hz : h z = h (diskNeg (markedDisk hp i)) := by
          rw [hh.1]; exact Subtype.ext hi
        exact congrArg Subtype.val (h.injective hz)
  have hhs := isEquivDiskHomeo_symm hh
  let conjHomeo : OrbifoldHomeo p ≃* OrbifoldHomeo q :=
    { toFun := fun f =>
        ⟨h * f.1 * h⁻¹, by
          refine ⟨fun z => ?_, fun z hz => ?_, fun z => ?_⟩
          · change h (f.1 (h.symm (diskNeg z))) = diskNeg (h (f.1 (h.symm z)))
            rw [hhs.1, f.2.1, hh.1]
          · change h (f.1 (h.symm z)) = z
            rw [hhs.2 z hz, f.2.2.1 z hz, hh.2 z hz]
          · change z ∈ markedPreimage q ↔ h (f.1 (h.symm z)) ∈ markedPreimage q
            have h1 : z ∈ markedPreimage q ↔ h.symm z ∈ markedPreimage p := by
              simpa [h.apply_symm_apply] using (hmem_iff (h.symm z)).symm
            exact h1.trans ((f.2.2.2 (h.symm z)).trans (hmem_iff _))⟩
      invFun := fun g =>
        ⟨h⁻¹ * g.1 * h, by
          refine ⟨fun z => ?_, fun z hz => ?_, fun z => ?_⟩
          · change h.symm (g.1 (h (diskNeg z))) = diskNeg (h.symm (g.1 (h z)))
            rw [hh.1, g.2.1, hhs.1]
          · change h.symm (g.1 (h z)) = z
            rw [hh.2 z hz, g.2.2.1 z hz, hhs.2 z hz]
          · change z ∈ markedPreimage p ↔ h.symm (g.1 (h z)) ∈ markedPreimage p
            have h1 : h.symm (g.1 (h z)) ∈ markedPreimage p ↔ g.1 (h z) ∈ markedPreimage q := by
              simpa [h.apply_symm_apply] using hmem_iff (h.symm (g.1 (h z)))
            exact (hmem_iff z).trans ((g.2.2.2 (h z)).trans h1.symm)⟩
      left_inv := fun f => by
        apply Subtype.ext; ext z
        change (h.symm (h (f.1 (h.symm (h z))))).1 = (f.1 z).1; simp
      right_inv := fun g => by
        apply Subtype.ext; ext z
        change (h (h.symm (g.1 (h (h.symm z))))).1 = (g.1 z).1; simp
      map_mul' := fun f₁ f₂ => by
        apply Subtype.ext; ext z
        change (h (f₁.1 (f₂.1 (h.symm z)))).1 = (h (f₁.1 (h.symm (h (f₂.1 (h.symm z)))))).1; simp }
  have hiso : (orbifoldIsotopicId p).map conjHomeo.toMonoidHom = orbifoldIsotopicId q := by
    let hProd : (I × ClosedUnitDisk) ≃ₜ (I × ClosedUnitDisk) :=
      (Homeomorph.refl I).prodCongr h
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨f, ⟨Φ, h1, h2, h3, h4, h5, h6⟩, rfl⟩
      refine ⟨hProd.symm.trans (Φ.trans hProd), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t z; simp [hProd, h1]
      · intro z; simp [hProd, h2]
      · intro z; simp [hProd, h3]; rfl
      · intro t z; simp [hProd, hhs.1, h4, hh.1]
      · intro t z hz; simp [hProd, hhs.2 z hz, h5 t z hz, hh.2 z hz]
      · intro t z
        change z ∈ markedPreimage q ↔ h (Φ (t, h.symm z)).2 ∈ markedPreimage q
        have h1' : z ∈ markedPreimage q ↔ h.symm z ∈ markedPreimage p := by
          simpa [h.apply_symm_apply] using (hmem_iff (h.symm z)).symm
        exact h1'.trans ((h6 t (h.symm z)).trans (hmem_iff _))
    · rintro ⟨Ψ, h1, h2, h3, h4, h5, h6⟩
      refine ⟨conjHomeo.symm g, ?_, conjHomeo.apply_symm_apply g⟩
      refine ⟨hProd.trans (Ψ.trans hProd.symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t z; simp [hProd, h1]
      · intro z; simp [hProd, h2]
      · intro z; simp [hProd, h3]; rfl
      · intro t z; simp [hProd, hh.1, h4, hhs.1]
      · intro t z hz; simp [hProd, hh.2 z hz, h5 t z hz, hhs.2 z hz]
      · intro t z
        change z ∈ markedPreimage p ↔ h.symm (Ψ (t, h z)).2 ∈ markedPreimage p
        have h1' : h.symm (Ψ (t, h z)).2 ∈ markedPreimage p ↔ (Ψ (t, h z)).2 ∈ markedPreimage q := by
          simpa [h.apply_symm_apply] using hmem_iff (h.symm (Ψ (t, h z)).2)
        exact (hmem_iff z).trans ((h6 t (h z)).trans h1'.symm)
  exact QuotientGroup.congr (orbifoldIsotopicId p) (orbifoldIsotopicId q) conjHomeo hiso

/-- If `n ≥ 2` and all marked points `p i` have the same norm, there is an equivariant
boundary-fixing homeomorphism `h` of `D` moving `p 0` radially inward while fixing `p j` for
all `j ≠ 0`. -/
lemma exists_nonconstant_norm_conj {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℂ}
    (hp : IsValidMarkedPoints p) (hconst : ∀ i : Fin n, ‖p i‖ = ‖p ⟨0, by omega⟩‖) :
    ∃ h : ClosedUnitDisk ≃ₜ ClosedUnitDisk, IsEquivDiskHomeo h ∧
      IsValidMarkedPoints (fun i => (h (markedDisk hp i)).1) ∧
      ∃ i j : Fin n, ‖(h (markedDisk hp i)).1‖ ≠ ‖(h (markedDisk hp j)).1‖ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let r : ℝ := ‖p i0‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (hp.1 i0)
  have hr_lt1 : r < 1 := hp.2.1 i0
  let u : ℂ := p i0 / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  -- Angular bump function c(z) = Re(((z / ‖z‖) * conj(u))^2)
  let c : ℂ → ℝ := fun z => (((z / (‖z‖ : ℂ)) * (starRingEnd ℂ u)) ^ 2).re
  have hc_neg : ∀ z : ℂ, c (-z) = c z := by
    intro z
    simp only [c, norm_neg, neg_div, neg_mul, neg_sq]
  have hc_scale : ∀ (z : ℂ) {α : ℝ}, 0 < α → c ((α : ℂ) * z) = c z := by
    intro z α hα
    simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.ofReal_mul]
    have hαne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hdiv : ((α : ℂ) * z) / ((α : ℂ) * (‖z‖ : ℂ)) = z / (‖z‖ : ℂ) := by
      rw [mul_div_mul_left _ _ hαne]
    rw [hdiv]
  have hc_i0 : c (p i0) = 1 := by
    have h1 : (p i0 / (‖p i0‖ : ℂ)) * starRingEnd ℂ u = 1 := by
      change u * starRingEnd ℂ u = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    simp [c, h1]
  have hc_lt1 : ∀ j : Fin n, j ≠ i0 → c (p j) < 1 := by
    intro j hj
    let w : ℂ := ((p j / (‖p j‖ : ℂ)) * starRingEnd ℂ u) ^ 2
    have hw_norm : ‖w‖ = 1 := by
      have hpj_pos : 0 < ‖p j‖ := norm_pos_iff.mpr (hp.1 j)
      simp only [w, norm_pow, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpj_pos.le, div_self hpj_pos.ne', Complex.norm_conj, hu_norm,
        one_mul, one_pow]
    have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw_norm.le
    refine lt_of_le_of_ne hle ?_
    intro hre1
    have him0 : w.im = 0 := by
      have hre1' : w.re = 1 := hre1
      have hnsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm]; norm_num
      rw [Complex.normSq_apply, hre1'] at hnsq
      nlinarith
    have hw1 : w = 1 := Complex.ext hre1 him0
    have hsq : (p j / (‖p j‖ : ℂ)) ^ 2 = u ^ 2 := by
      have hconj_mul : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; simp
      calc (p j / (‖p j‖ : ℂ)) ^ 2
          = ((p j / (‖p j‖ : ℂ)) * (starRingEnd ℂ u * u)) ^ 2 := by
            rw [mul_comm (starRingEnd ℂ u) u, hconj_mul, mul_one]
        _ = w * u ^ 2 := by simp only [w]; ring
        _ = u ^ 2 := by rw [hw1, one_mul]
    have hpj_r : ‖p j‖ = r := hconst j
    have hsq' : (p j) ^ 2 = (p i0) ^ 2 := by
      rw [hpj_r] at hsq
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have := congrArg (fun x => x * (r : ℂ) ^ 2) hsq
      dsimp only [u] at this
      field_simp [hrne] at this
      exact this
    exact hj (hp.2.2 hsq')
  let others : Finset (Fin n) := Finset.univ.erase i0
  have hothers_ne : others.Nonempty := ⟨i1, Finset.mem_erase.mpr ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ _⟩⟩
  let c₀ : ℝ := others.sup' hothers_ne (fun j => c (p j))
  have hc₀_lt1 : c₀ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro j hj
    exact hc_lt1 j (Finset.ne_of_mem_erase hj)
  let η : ℂ → ℝ := fun z => max 0 (min 1 ((c z - c₀) / (1 - c₀)))
  have hη_nonneg : ∀ z, 0 ≤ η z := fun z => le_max_left _ _
  have hη_le1 : ∀ z, η z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  have hη_neg : ∀ z, η (-z) = η z := fun z => by simp only [η, hc_neg]
  have hη_scale : ∀ (z : ℂ) {α : ℝ}, 0 < α → η ((α : ℂ) * z) = η z := fun z α hα => by
    simp only [η, hc_scale z hα]
  have hη_i0 : η (p i0) = 1 := by
    simp only [η, hc_i0, div_self (sub_pos.mpr hc₀_lt1).ne', min_self, max_eq_right zero_le_one]
  have hη_other : ∀ j : Fin n, j ≠ i0 → η (p j) = 0 := by
    intro j hj
    have hle : c (p j) ≤ c₀ := Finset.le_sup' (fun k => c (p k)) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    have h0 : (c (p j) - c₀) / (1 - c₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [η, min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  have hη_contAt : ∀ z : ℂ, z ≠ 0 → ContinuousAt η z := by
    intro z hz
    have hc_cont : ContinuousAt c z := by
      have hdiv : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
        continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      exact Complex.continuous_re.continuousAt.comp ((hdiv.mul continuousAt_const).pow 2)
    have hfrac : ContinuousAt (fun w : ℂ => (c w - c₀) / (1 - c₀)) z :=
      (hc_cont.sub continuousAt_const).div_const _
    exact continuousAt_const.max (continuousAt_const.min hfrac)
  -- Radial homeomorphism h(z) = ‖z‖^(η(z)) * z with inverse h⁻¹(w) = ‖w‖^(-η(w)/(1+η(w))) * w
  let hFun : ℂ → ℂ := fun z => if z = 0 then 0 else ((‖z‖ ^ η z : ℝ) : ℂ) * z
  let hInv : ℂ → ℂ := fun w => if w = 0 then 0 else ((‖w‖ ^ (-(η w / (1 + η w))) : ℝ) : ℂ) * w
  have hhFun_norm : ∀ z : ℂ, ‖hFun z‖ = if z = 0 then 0 else ‖z‖ ^ (1 + η z) := by
    intro z
    by_cases hz : z = 0
    · simp [hFun, hz]
    · simp only [hFun, hz, ↓reduceIte, norm_mul, Complex.norm_real]
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_add hpos, Real.rpow_one, mul_comm]
  have hhInv_norm : ∀ w : ℂ, ‖hInv w‖ = if w = 0 then 0 else ‖w‖ ^ (1 / (1 + η w)) := by
    intro w
    by_cases hw : w = 0
    · simp [hInv, hw]
    · simp only [hInv, hw, ↓reduceIte, norm_mul, Complex.norm_real]
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have h1 : 1 + η w ≠ 0 := by linarith [hη_nonneg w]
      have hexp : 1 / (1 + η w) = -(η w / (1 + η w)) + 1 := by field_simp [h1]; ring
      rw [hexp, Real.rpow_add hpos, Real.rpow_one]
  have hhFun_disk : ∀ z : ClosedUnitDisk, hFun z.1 ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z
    rw [Metric.mem_closedBall, dist_zero_right, hhFun_norm]
    split_ifs with hz
    · norm_num
    · exact Real.rpow_le_one (norm_nonneg z.1) (closedUnitDisk_norm_le z) (by linarith [hη_nonneg z.1])
  have hhInv_disk : ∀ w : ClosedUnitDisk, hInv w.1 ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro w
    rw [Metric.mem_closedBall, dist_zero_right, hhInv_norm]
    split_ifs with hw
    · norm_num
    · exact Real.rpow_le_one (norm_nonneg w.1) (closedUnitDisk_norm_le w)
        (div_nonneg zero_le_one (by linarith [hη_nonneg w.1]))
  have hleft : ∀ z : ℂ, hInv (hFun z) = z := by
    intro z
    by_cases hz : z = 0
    · simp [hFun, hInv, hz]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hα : 0 < ‖z‖ ^ η z := Real.rpow_pos_of_pos hpos _
      have hfz_ne : hFun z ≠ 0 := by
        simp only [hFun, hz, ↓reduceIte]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') hz
      have hη_eq : η (hFun z) = η z := by
        simp only [hFun, hz, ↓reduceIte]
        exact hη_scale z hα
      have hnf : ‖hFun z‖ = ‖z‖ ^ (1 + η z) := by rw [hhFun_norm, if_neg hz]
      simp only [hInv, hfz_ne, ↓reduceIte, hη_eq, hnf]
      simp only [hFun, hz, ↓reduceIte]
      rw [← Real.rpow_mul hpos.le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
      have h1 : 1 + η z ≠ 0 := by linarith [hη_nonneg z]
      have hzero : (1 + η z) * -(η z / (1 + η z)) + η z = 0 := by field_simp [h1]; ring
      rw [hzero, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hright : ∀ w : ℂ, hFun (hInv w) = w := by
    intro w
    by_cases hw : w = 0
    · simp [hFun, hInv, hw]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hα : 0 < ‖w‖ ^ (-(η w / (1 + η w))) := Real.rpow_pos_of_pos hpos _
      have hfw_ne : hInv w ≠ 0 := by
        simp only [hInv, hw, ↓reduceIte]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') hw
      have hη_eq : η (hInv w) = η w := by
        simp only [hInv, hw, ↓reduceIte]
        exact hη_scale w hα
      have hnw : ‖hInv w‖ = ‖w‖ ^ (1 / (1 + η w)) := by rw [hhInv_norm, if_neg hw]
      simp only [hFun, hfw_ne, ↓reduceIte, hη_eq, hnw]
      simp only [hInv, hw, ↓reduceIte]
      rw [← Real.rpow_mul hpos.le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
      have h1 : 1 + η w ≠ 0 := by linarith [hη_nonneg w]
      have hzero : 1 / (1 + η w) * η w + -(η w / (1 + η w)) = 0 := by field_simp [h1]; ring
      rw [hzero, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hhFun_cont : Continuous (fun z : ClosedUnitDisk => (⟨hFun z.1, hhFun_disk z⟩ : ClosedUnitDisk)) := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz0 : z₀.1 = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hnhds : ∀ᶠ z : ClosedUnitDisk in 𝓝 z₀, dist z z₀ < ε :=
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds (by simpa)
      filter_upwards [hnhds] with z hz
      have hfz0 : hFun z₀.1 = 0 := by simp [hFun, hz0]
      rw [hfz0, dist_zero_right, hhFun_norm]
      split_ifs with hz'
      · exact hε
      · have hle : ‖z.1‖ ^ (1 + η z.1) ≤ ‖z.1‖ := by
          calc ‖z.1‖ ^ (1 + η z.1) ≤ ‖z.1‖ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz') (closedUnitDisk_norm_le z)
                  (by linarith [hη_nonneg z.1])
            _ = ‖z.1‖ := Real.rpow_one _
        have hdz : ‖z.1‖ = dist z z₀ := by
          change ‖z.1‖ = dist z.1 z₀.1
          rw [hz0, dist_zero_right]
        linarith
    · have hopen : {z : ClosedUnitDisk | z.1 ≠ 0} ∈ 𝓝 z₀ :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds hz0
      have hcont_raw : ContinuousAt (fun z : ClosedUnitDisk => ((‖z.1‖ ^ η z.1 : ℝ) : ℂ) * z.1) z₀ := by
        have hnr : ContinuousAt (fun z : ClosedUnitDisk => ‖z.1‖) z₀ :=
          continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt
        have hηc : ContinuousAt (fun z : ClosedUnitDisk => η z.1) z₀ :=
          (hη_contAt z₀.1 hz0).comp continuous_subtype_val.continuousAt
        have hrpow : ContinuousAt (fun z : ClosedUnitDisk => ‖z.1‖ ^ η z.1) z₀ :=
          hnr.rpow hηc (Or.inl (norm_ne_zero_iff.mpr hz0))
        exact (Complex.continuous_ofReal.continuousAt.comp hrpow).mul continuous_subtype_val.continuousAt
      refine hcont_raw.congr ?_
      filter_upwards [hopen] with z hz
      simp [hFun, hz]
  have hhInv_cont : Continuous (fun w : ClosedUnitDisk => (⟨hInv w.1, hhInv_disk w⟩ : ClosedUnitDisk)) := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw0 : w₀.1 = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := min 1 (ε ^ 2)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos hε)
      have hnhds : ∀ᶠ w : ClosedUnitDisk in 𝓝 w₀, dist w w₀ < δ :=
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds (by simpa)
      filter_upwards [hnhds] with w hw
      have hfw0 : hInv w₀.1 = 0 := by simp [hInv, hw0]
      rw [hfw0, dist_zero_right, hhInv_norm]
      split_ifs with hw'
      · exact hε
      · have hexp_ge : (1 : ℝ) / 2 ≤ 1 / (1 + η w.1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hη_nonneg w.1])]
          linarith [hη_le1 w.1]
        have hle : ‖w.1‖ ^ (1 / (1 + η w.1)) ≤ ‖w.1‖ ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw') (closedUnitDisk_norm_le w) hexp_ge
        have hdw : ‖w.1‖ = dist w w₀ := by
          change ‖w.1‖ = dist w.1 w₀.1
          rw [hw0, dist_zero_right]
        have hlt_sq : ‖w.1‖ < ε ^ 2 := lt_of_lt_of_le (hdw ▸ hw) (min_le_right _ _)
        have hlt_sqrt : ‖w.1‖ ^ ((1 : ℝ) / 2) < ε := by
          rw [← Real.sqrt_eq_rpow]
          calc Real.sqrt ‖w.1‖ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg _) hlt_sq
            _ = ε := Real.sqrt_sq hε.le
        linarith
    · have hopen : {w : ClosedUnitDisk | w.1 ≠ 0} ∈ 𝓝 w₀ :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds hw0
      have hcont_raw : ContinuousAt
          (fun w : ClosedUnitDisk => ((‖w.1‖ ^ (-(η w.1 / (1 + η w.1))) : ℝ) : ℂ) * w.1) w₀ := by
        have hnr : ContinuousAt (fun w : ClosedUnitDisk => ‖w.1‖) w₀ :=
          continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt
        have hηc : ContinuousAt (fun w : ClosedUnitDisk => η w.1) w₀ :=
          (hη_contAt w₀.1 hw0).comp continuous_subtype_val.continuousAt
        have hexpc : ContinuousAt (fun w : ClosedUnitDisk => -(η w.1 / (1 + η w.1))) w₀ :=
          (hηc.div (continuousAt_const.add hηc)
            (show (1 : ℝ) + η w₀.1 ≠ 0 by linarith [hη_nonneg w₀.1])).neg
        have hrpow : ContinuousAt (fun w : ClosedUnitDisk => ‖w.1‖ ^ (-(η w.1 / (1 + η w.1)))) w₀ :=
          hnr.rpow hexpc (Or.inl (norm_ne_zero_iff.mpr hw0))
        exact (Complex.continuous_ofReal.continuousAt.comp hrpow).mul continuous_subtype_val.continuousAt
      refine hcont_raw.congr ?_
      filter_upwards [hopen] with w hw
      simp [hInv, hw]
  let h : ClosedUnitDisk ≃ₜ ClosedUnitDisk :=
    { toFun := fun z => ⟨hFun z.1, hhFun_disk z⟩
      invFun := fun w => ⟨hInv w.1, hhInv_disk w⟩
      left_inv := fun z => Subtype.ext (hleft z.1)
      right_inv := fun w => Subtype.ext (hright w.1)
      continuous_toFun := hhFun_cont
      continuous_invFun := hhInv_cont }
  have hh_eq : IsEquivDiskHomeo h := by
    refine ⟨fun z => ?_, fun z hz => ?_⟩
    · ext
      change hFun (-z.1) = -(hFun z.1)
      by_cases hz0 : z.1 = 0
      · simp [hFun, hz0]
      · have hneg_ne : -z.1 ≠ 0 := neg_ne_zero.mpr hz0
        simp [hFun, hz0, hneg_ne, hη_neg]
    · ext
      have hz0 : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
      change hFun z.1 = z.1
      simp [hFun, hz0, hz]
  have hvalid : IsValidMarkedPoints (fun i => (h (markedDisk hp i)).1) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · intro h0
      have h0' : (h (markedDisk hp i)).1 = 0 := h0
      have h1 : h (markedDisk hp i) = h ⟨0, by simp⟩ := by
        ext; rw [h0', isEquivDiskHomeo_zero hh_eq]
      exact hp.1 i (congrArg Subtype.val (h.injective h1))
    · change ‖hFun (p i)‖ < 1
      rw [hhFun_norm, if_neg (hp.1 i)]
      exact Real.rpow_lt_one (norm_nonneg _) (hp.2.1 i) (by linarith [hη_nonneg (p i)])
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with heq | hneg
      · have h1 := congrArg Subtype.val (h.injective (Subtype.ext heq))
        exact hp.2.2 (by dsimp only [markedDisk] at h1 ⊢; rw [h1])
      · have h1 : h (markedDisk hp i) = h (diskNeg (markedDisk hp j)) := by
          rw [hh_eq.1]; exact Subtype.ext hneg
        have h2 := congrArg Subtype.val (h.injective h1)
        dsimp only [markedDisk, diskNeg] at h2
        exact hp.2.2 (by dsimp only; rw [h2, neg_sq])
  have hnorm0 : ‖(h (markedDisk hp i0)).1‖ = r ^ 2 := by
    change ‖hFun (p i0)‖ = r ^ 2
    rw [hhFun_norm, if_neg (hp.1 i0), hη_i0]
    norm_num [r]
  have hnorm1 : ‖(h (markedDisk hp i1)).1‖ = r := by
    change ‖hFun (p i1)‖ = r
    have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    rw [hhFun_norm, if_neg (hp.1 i1), hη_other i1 h10, add_zero, Real.rpow_one, hconst i1]
  have hne : ‖(h (markedDisk hp i0)).1‖ ≠ ‖(h (markedDisk hp i1)).1‖ := by
    rw [hnorm0, hnorm1]
    nlinarith
  exact ⟨h, hh_eq, hvalid, i0, i1, hne⟩

/-! ### Part 8: Assembly of Part 1 (no finite-index subgroup of `OrbifoldMod p` is `≃* A(D_n)`) -/

lemma exists_pos_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (g : G) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ H := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((g ^ k : G) : G ⧸ H))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
  have hrel : (g ^ a)⁻¹ * g ^ b ∈ H := QuotientGroup.eq.mp heq
  have hpow : (g ^ a)⁻¹ * g ^ b = g ^ (b - a) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rwa [← hpow]

lemma part1_nonconst {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℂ} (hp : IsValidMarkedPoints p)
    (hnonconst : ∃ i j : Fin n, ‖p i‖ ≠ ‖p j‖) (H : Subgroup (OrbifoldMod p)) [H.FiniteIndex] :
    IsEmpty (ArtinGroupD n ≃* H) := by
  refine ⟨fun e => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => ‖p i‖)
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖p i‖)
  have hrMax_lt1 : rMax < 1 := by
    rw [Finset.sup'_lt_iff]; intro i _; exact hp.2.1 i
  -- S_outer: all `n` marked points satisfy `‖p i‖ ≤ rMax < 1`
  let f2 := radialTwistOrb (p := p) (ramp rMax 1) (continuous_ramp rMax 1)
    (ramp_of_ge hrMax_lt1 le_rfl)
    (fun i => Or.inr (ramp_of_le hrMax_lt1 (Finset.le_sup' (fun j => ‖p j‖) (Finset.mem_univ i))))
  have hf2_wind : windHomeoHom hp f2 =
      Multiplicative.ofAdd ((n : ℤ), (n : ℤ) * ((n : ℤ) - 1)) := by
    have h := windHomeoHom_radialTwist_ramp hp hrMax_lt1 le_rfl
      (fun i => Or.inl (Finset.le_sup' (fun j => ‖p j‖) (Finset.mem_univ i)))
    have hS : (Finset.univ.filter (fun i : Fin n => ‖p i‖ ≤ rMax)).card = n := by
      have : Finset.univ.filter (fun i : Fin n => ‖p i‖ ≤ rMax) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.le_sup' (fun j => ‖p j‖) (Finset.mem_univ i)
      rw [this]; simp
    simpa [hS] using h
  -- S_inner: strictly smaller subset `S = {i | ‖p i‖ ≤ rMin}` with `1 ≤ S.card < n`
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ‖p i‖ ≤ rMin)
  let T : Finset (Fin n) := Finset.univ.filter (fun i => rMin < ‖p i‖)
  have hS_ne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => ‖p i‖)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.ge⟩⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨i, j, hij⟩ := hnonconst
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hall : ∀ k : Fin n, ‖p k‖ = rMin := fun k => by
      have hge : rMin ≤ ‖p k‖ := Finset.inf'_le (fun m => ‖p m‖) (Finset.mem_univ k)
      have hnot : ¬ (rMin < ‖p k‖) := fun hlt => by
        have : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hTe] at this; exact Finset.notMem_empty k this
      linarith
    exact hij ((hall i).trans (hall j).symm)
  let rNext : ℝ := T.inf' hT_ne (fun i => ‖p i‖)
  have hrMin_lt_rNext : rMin < rNext := by
    rw [Finset.lt_inf'_iff]
    intro i hi; exact (Finset.mem_filter.mp hi).2
  have hrNext_lt1 : rNext < 1 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hT_ne (fun i => ‖p i‖)
    change T.inf' hT_ne (fun i => ‖p i‖) < 1
    rw [hi]; exact hp.2.1 i
  have hsep : ∀ i : Fin n, ‖p i‖ ≤ rMin ∨ rNext ≤ ‖p i‖ := by
    intro i
    by_cases h : ‖p i‖ ≤ rMin
    · exact Or.inl h
    · refine Or.inr ?_
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩
      change T.inf' hT_ne (fun j => ‖p j‖) ≤ ‖p i‖
      exact Finset.inf'_le (fun j => ‖p j‖) hiT
  let f1 := radialTwistOrb (p := p) (ramp rMin rNext) (continuous_ramp rMin rNext)
    (ramp_of_ge hrMin_lt_rNext hrNext_lt1.le)
    (fun i => (hsep i).elim (fun h => Or.inr (ramp_of_le hrMin_lt_rNext h))
      (fun h => Or.inl (ramp_of_ge hrMin_lt_rNext h)))
  have hf1_wind : windHomeoHom hp f1 =
      Multiplicative.ofAdd ((S.card : ℤ), (S.card : ℤ) * ((S.card : ℤ) - 1)) :=
    windHomeoHom_radialTwist_ramp hp hrMin_lt_rNext hrNext_lt1.le hsep
  have hk_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hk_lt : S.card < n := by
    obtain ⟨j, hjT⟩ := hT_ne
    have hjnot : j ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact (Finset.mem_filter.mp hjT).2
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hjnot (h ▸ Finset.mem_univ j))
    simpa using Finset.card_lt_card hss
  -- Lift to `OrbifoldMod p` and take positive powers landing in `H`
  let g1 : OrbifoldMod p := QuotientGroup.mk f1
  let g2 : OrbifoldMod p := QuotientGroup.mk f2
  obtain ⟨m1, hm1_pos, hm1_mem⟩ := exists_pos_pow_mem_of_finiteIndex H g1
  obtain ⟨m2, hm2_pos, hm2_mem⟩ := exists_pos_pow_mem_of_finiteIndex H g2
  let φ : ArtinGroupD n →* Multiplicative (ℤ × ℤ) :=
    (windModHom hp).comp (H.subtype.comp e.toMonoidHom)
  obtain ⟨gen, hgen⟩ := artinD_hom_to_comm_range_cyclic hn φ
  let a : ℤ := (Multiplicative.toAdd gen).1
  let b : ℤ := (Multiplicative.toAdd gen).2
  have h1_in : windModHom hp (g1 ^ m1) = φ (e.symm ⟨g1 ^ m1, hm1_mem⟩) := by
    simp [φ]
  have h2_in : windModHom hp (g2 ^ m2) = φ (e.symm ⟨g2 ^ m2, hm2_mem⟩) := by
    simp [φ]
  obtain ⟨c1, hc1⟩ := hgen (e.symm ⟨g1 ^ m1, hm1_mem⟩)
  obtain ⟨c2, hc2⟩ := hgen (e.symm ⟨g2 ^ m2, hm2_mem⟩)
  have h1_val : windModHom hp (g1 ^ m1) =
      Multiplicative.ofAdd ((m1 : ℤ) * (S.card : ℤ),
        (m1 : ℤ) * ((S.card : ℤ) * ((S.card : ℤ) - 1))) := by
    rw [map_pow]
    have hg1 : windModHom hp g1 = windHomeoHom hp f1 := rfl
    rw [hg1, hf1_wind]
    change Multiplicative.ofAdd (m1 • ((S.card : ℤ), (S.card : ℤ) * ((S.card : ℤ) - 1))) = _
    congr 1
  have h2_val : windModHom hp (g2 ^ m2) =
      Multiplicative.ofAdd ((m2 : ℤ) * (n : ℤ),
        (m2 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1))) := by
    rw [map_pow]
    have hg2 : windModHom hp g2 = windHomeoHom hp f2 := rfl
    rw [hg2, hf2_wind]
    change Multiplicative.ofAdd (m2 • ((n : ℤ), (n : ℤ) * ((n : ℤ) - 1))) = _
    congr 1
  have heq1 : ((m1 : ℤ) * (S.card : ℤ), (m1 : ℤ) * ((S.card : ℤ) * ((S.card : ℤ) - 1))) =
      (c1 * a, c1 * b) := by
    have h := h1_val.symm.trans (h1_in.trans hc1)
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_ofAdd, toAdd_zpow, zsmul_eq_mul] at h'
    exact Prod.ext (congrArg Prod.fst h') (congrArg Prod.snd h')
  have heq2 : ((m2 : ℤ) * (n : ℤ), (m2 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1))) =
      (c2 * a, c2 * b) := by
    have h := h2_val.symm.trans (h2_in.trans hc2)
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_ofAdd, toAdd_zpow, zsmul_eq_mul] at h'
    exact Prod.ext (congrArg Prod.fst h') (congrArg Prod.snd h')
  have hx1 : (m1 : ℤ) * (S.card : ℤ) = c1 * a := congrArg Prod.fst heq1
  have hy1 : (m1 : ℤ) * ((S.card : ℤ) * ((S.card : ℤ) - 1)) = c1 * b := congrArg Prod.snd heq1
  have hx2 : (m2 : ℤ) * (n : ℤ) = c2 * a := congrArg Prod.fst heq2
  have hy2 : (m2 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) = c2 * b := congrArg Prod.snd heq2
  have hcross : ((m1 : ℤ) * (S.card : ℤ)) * ((m2 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1))) =
      ((m2 : ℤ) * (n : ℤ)) * ((m1 : ℤ) * ((S.card : ℤ) * ((S.card : ℤ) - 1))) := by
    rw [hx1, hy2, hx2, hy1]; ring
  have hprod_zero : (m1 : ℤ) * (m2 : ℤ) * (S.card : ℤ) * (n : ℤ) * ((n : ℤ) - (S.card : ℤ)) = 0 := by
    linear_combination hcross
  have hpos1 : (0 : ℤ) < m1 := Int.natCast_pos.mpr hm1_pos
  have hpos2 : (0 : ℤ) < m2 := Int.natCast_pos.mpr hm2_pos
  have hposk : (0 : ℤ) < S.card := Int.natCast_pos.mpr hk_pos
  have hposn : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
  have hposdiff : (0 : ℤ) < (n : ℤ) - (S.card : ℤ) := by omega
  have hprod_pos : 0 < (m1 : ℤ) * (m2 : ℤ) * (S.card : ℤ) * (n : ℤ) * ((n : ℤ) - (S.card : ℤ)) :=
    mul_pos (mul_pos (mul_pos (mul_pos hpos1 hpos2) hposk) hposn) hposdiff
  omega

lemma part1_all {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℂ) (hp : IsValidMarkedPoints p)
    (H : Subgroup (OrbifoldMod p)) [H.FiniteIndex] :
    IsEmpty (ArtinGroupD n ≃* H) := by
  by_cases hnc : ∃ i j : Fin n, ‖p i‖ ≠ ‖p j‖
  · exact part1_nonconst hn hp hnc H
  · push Not at hnc
    have hconst : ∀ i : Fin n, ‖p i‖ = ‖p ⟨0, by omega⟩‖ := fun i => hnc i ⟨0, by omega⟩
    obtain ⟨h, hh, hq_valid, hq_nc⟩ := exists_nonconstant_norm_conj (by omega) hp hconst
    let iso := conjOrbifoldMod hp h hh
    let H' : Subgroup (OrbifoldMod (fun i => (h (markedDisk hp i)).1)) := H.map iso.toMonoidHom
    have hH'_idx : H'.index = H.index :=
      Subgroup.index_map_of_bijective (f := iso.toMonoidHom) iso.bijective H
    have : H'.FiniteIndex := ⟨by rw [hH'_idx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    have hempty := part1_nonconst hn hq_valid hq_nc H'
    exact ⟨fun e => hempty.false (e.trans (iso.subgroupMap H))⟩

end OMA.P_mo_386276

theorem OMA.solution : type_of% @OMA.S_mo_386276.main := by
  refine ⟨?_, ?_⟩
  · intro n hn p hp H hfin
    exact OMA.P_mo_386276.part1_all hn p hp H
  · intro n hn
    exact OMA.P_mo_386276.part2_allcock hn
