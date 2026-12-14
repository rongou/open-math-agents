import OMAStatements.S_mo_448241

private abbrev G448241 := Multiplicative (ℕ →₀ ZMod 2)
private abbrev M448241 := MonoidAlgebra (ZMod 3) G448241

private noncomputable def mapToM : MonoidAlgebra ℤ G448241 →+* M448241 :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap (ZMod 3) M448241).comp (Int.castRingHom (ZMod 3)))
    (MonoidAlgebra.of (ZMod 3) G448241)
    (fun _ _ => Commute.all _ _)

private noncomputable instance instModM : Module (MonoidAlgebra ℤ G448241) M448241 :=
  RingHom.toModule mapToM

private lemma instModM_smul (a : MonoidAlgebra ℤ G448241) (x : M448241) :
    a • x = mapToM a * x := rfl

private lemma mapToM_surjective : Function.Surjective mapToM := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  | single g c =>
    have h1 : mapToM (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single g (1 : ZMod 3) := by
      unfold mapToM
      rw [MonoidAlgebra.liftNCRingHom_single]
      simp [MonoidAlgebra.of_apply]
    fin_cases c
    · refine ⟨0, ?_⟩
      change mapToM 0 = MonoidAlgebra.single g (0 : ZMod 3)
      rw [map_zero, MonoidAlgebra.single_zero]
    · exact ⟨MonoidAlgebra.single g 1, h1⟩
    · refine ⟨MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1, ?_⟩
      rw [map_add, h1, ← MonoidAlgebra.single_add]
      rfl

private lemma instModM_finite : Module.Finite (MonoidAlgebra ℤ G448241) M448241 := by
  rw [Module.finite_def]
  refine ⟨{(1 : M448241)}, ?_⟩
  rw [eq_top_iff]
  intro y _
  rcases mapToM_surjective y with ⟨a, rfl⟩
  have h1 : (1 : M448241) ∈ Submodule.span (MonoidAlgebra ℤ G448241) ({(1 : M448241)} : Set M448241) :=
    Submodule.subset_span (Set.mem_singleton 1)
  have h2 := Submodule.smul_mem _ a h1
  simpa [instModM_smul] using h2

private noncomputable def genG (i : ℕ) : G448241 :=
  Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2))

private lemma genG_sq (i : ℕ) : genG i * genG i = 1 := by
  change Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2) + Finsupp.single i (1 : ZMod 2)) =
    Multiplicative.ofAdd 0
  congr 1
  rw [← Finsupp.single_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, Finsupp.single_zero]

private noncomputable def idemE (i : ℕ) : M448241 :=
  (2 : ZMod 3) • (1 + MonoidAlgebra.single (genG i) (1 : ZMod 3))

private lemma idemE_sq (i : ℕ) : idemE i * idemE i = idemE i := by
  unfold idemE
  have h1 : MonoidAlgebra.single (genG i) (1 : ZMod 3) *
      MonoidAlgebra.single (genG i) (1 : ZMod 3) = 1 := by
    rw [MonoidAlgebra.single_mul_single, genG_sq, one_mul]
    rfl
  rw [smul_mul_smul_comm]
  have h2 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [h2, one_smul]
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, h1]
  have h3 : (1 : M448241) + MonoidAlgebra.single (genG i) 1 +
      (MonoidAlgebra.single (genG i) 1 + 1) =
      (2 : ZMod 3) • (1 + MonoidAlgebra.single (genG i) (1 : ZMod 3)) := by
    rw [smul_add]
    have h4 : (2 : ZMod 3) • (1 : M448241) = 1 + 1 := by
      change ((1 + 1 : ZMod 3) • (1 : M448241)) = 1 + 1
      rw [add_smul, one_smul]
    have h5 : (2 : ZMod 3) • MonoidAlgebra.single (genG i) (1 : ZMod 3) =
        MonoidAlgebra.single (genG i) 1 + MonoidAlgebra.single (genG i) 1 := by
      change ((1 + 1 : ZMod 3) • MonoidAlgebra.single (genG i) (1 : ZMod 3)) = _
      rw [add_smul, one_smul]
    rw [h4, h5]
    abel
  exact h3

private noncomputable def prodQ (n : ℕ) : M448241 :=
  ∏ i ∈ Finset.range n, idemE i

private lemma prodQ_succ (n : ℕ) : prodQ (n + 1) = prodQ n * idemE n := by
  unfold prodQ
  exact Finset.prod_range_succ idemE n

private lemma prodQ_sq (n : ℕ) : prodQ n * prodQ n = prodQ n := by
  induction n with
  | zero => simp [prodQ]
  | succ n ih =>
    rw [prodQ_succ]
    calc
      (prodQ n * idemE n) * (prodQ n * idemE n)
        = (prodQ n * prodQ n) * (idemE n * idemE n) := by ring
      _ = prodQ n * idemE n := by rw [ih, idemE_sq]

private noncomputable def idemP (n : ℕ) : M448241 := 1 - prodQ n

private lemma idemP_sq (n : ℕ) : idemP n * idemP n = idemP n := by
  unfold idemP
  calc
    (1 - prodQ n) * (1 - prodQ n) = 1 - prodQ n - prodQ n + prodQ n * prodQ n := by ring
    _ = 1 - prodQ n := by rw [prodQ_sq]; ring

private lemma idemP_mul_succ (n : ℕ) : idemP (n + 1) * idemP n = idemP n := by
  unfold idemP
  rw [prodQ_succ]
  calc
    (1 - prodQ n * idemE n) * (1 - prodQ n)
      = 1 - prodQ n - prodQ n * idemE n + (prodQ n * prodQ n) * idemE n := by ring
    _ = 1 - prodQ n := by rw [prodQ_sq]; ring

private noncomputable def mulP (n : ℕ) : M448241 →ₗ[MonoidAlgebra ℤ G448241] M448241 where
  toFun x := idemP n * x
  map_add' x y := mul_add _ _ _
  map_smul' a x := by
    simp only [RingHom.id_apply, instModM_smul]
    ring

private noncomputable def subM (n : ℕ) : Submodule (MonoidAlgebra ℤ G448241) M448241 :=
  LinearMap.range (mulP n)

private lemma subM_isRetract (n : ℕ) : OMA.S_mo_448241.IsRetract (subM n) := by
  refine ⟨LinearMap.rangeRestrict (mulP n), ?_⟩
  rintro ⟨x, y, rfl⟩
  apply Subtype.ext
  change idemP n * (idemP n * y) = idemP n * y
  rw [← mul_assoc, idemP_sq]

private lemma subM_mono : Monotone subM := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro x ⟨y, rfl⟩
  refine ⟨idemP n * y, ?_⟩
  change idemP (n + 1) * (idemP n * y) = idemP n * y
  rw [← mul_assoc, idemP_mul_succ]

private noncomputable def charG (n : ℕ) : G448241 →* (ZMod 3)ˣ :=
  { toFun := fun g => if (Multiplicative.toAdd g) n = 0 then 1 else (-1 : (ZMod 3)ˣ)
    map_one' := by simp
    map_mul' := fun g h => by
      have hadd : Multiplicative.toAdd (g * h) n =
          Multiplicative.toAdd g n + Multiplicative.toAdd h n := rfl
      rw [hadd]
      generalize Multiplicative.toAdd g n = a
      generalize Multiplicative.toAdd h n = b
      fin_cases a <;> fin_cases b <;> decide }

private noncomputable def charM (n : ℕ) : M448241 →ₐ[ZMod 3] ZMod 3 :=
  MonoidAlgebra.lift (ZMod 3) (ZMod 3) G448241 ((Units.coeHom (ZMod 3)).comp (charG n))

private lemma charM_single (n : ℕ) (g : G448241) :
    charM n (MonoidAlgebra.single g (1 : ZMod 3)) = (charG n g : ZMod 3) := by
  simp [charM, MonoidAlgebra.lift_single]

private lemma charM_idemE_lt (n i : ℕ) (hi : i < n) : charM n (idemE i) = 1 := by
  unfold idemE
  rw [map_smul, map_add, map_one, charM_single]
  have hne : n ≠ i := ne_of_gt hi
  have h0 : Multiplicative.toAdd (genG i) n = 0 := by
    change Finsupp.single i (1 : ZMod 2) n = 0
    exact Finsupp.single_eq_of_ne hne
  simp [charG, h0]
  decide

private lemma charM_idemE_eq (n : ℕ) : charM n (idemE n) = 0 := by
  unfold idemE
  rw [map_smul, map_add, map_one, charM_single]
  have h1 : Multiplicative.toAdd (genG n) n = 1 := by
    change Finsupp.single n (1 : ZMod 2) n = 1
    exact Finsupp.single_eq_same
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [charG, h1, hne]

private lemma charM_prodQ (n : ℕ) : charM n (prodQ n) = 1 := by
  unfold prodQ
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i hi
  exact charM_idemE_lt n i (Finset.mem_range.mp hi)

private lemma subM_strictMono : StrictMono subM := by
  refine strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne (subM_mono (Nat.le_succ n)) ?_
  intro heq
  let w : M448241 := prodQ n * (1 - idemE n)
  have hw_succ : w ∈ subM (n + 1) := by
    refine ⟨w, ?_⟩
    change idemP (n + 1) * w = w
    unfold idemP w
    rw [prodQ_succ]
    calc
      (1 - prodQ n * idemE n) * (prodQ n * (1 - idemE n))
        = prodQ n * (1 - idemE n) - (prodQ n * prodQ n) * (idemE n - idemE n * idemE n) := by ring
      _ = prodQ n * (1 - idemE n) := by rw [idemE_sq]; ring
  rw [← heq] at hw_succ
  rcases hw_succ with ⟨y, hy⟩
  change idemP n * y = w at hy
  have hzero : idemP n * w = 0 := by
    unfold idemP w
    calc
      (1 - prodQ n) * (prodQ n * (1 - idemE n))
        = (prodQ n - prodQ n * prodQ n) * (1 - idemE n) := by ring
      _ = 0 := by rw [prodQ_sq]; ring
  have hw_eq : w = 0 := by
    calc
      w = idemP n * y := hy.symm
      _ = idemP n * (idemP n * y) := by rw [← mul_assoc, idemP_sq]
      _ = idemP n * w := by rw [hy]
      _ = 0 := hzero
  have hch : charM n w = 1 := by
    unfold w
    rw [map_mul, map_sub, map_one, charM_prodQ, charM_idemE_eq]
    decide
  rw [hw_eq, map_zero] at hch
  exact absurd hch (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_448241.main := by
  exact ⟨G448241, inferInstance, M448241, inferInstance, instModM, instModM_finite,
    subM, subM_isRetract, subM_strictMono⟩
