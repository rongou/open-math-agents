import OMAStatements.S_mo_441353

/-!
# Proof of `mo-441353`: Local Cohomology with Coefficients in Ideals of Parameters

We prove `OMA.S_mo_441353.main` from first principles using only `OMAStatements.S_mo_441353`
(zero additional imports):
1. Basic Čech complex identities (`faceLocMap_mk`, `d ∘ d = 0`, functoriality, exactness of
   localization).
2. General short-exact-sequence long exact sequence (snake lemma) for cochain complexes of
   `R`-modules.
3. Mapping cone exact sequence for `Č•((f', g); N)` and the unified mixed regular-sequence /
   zero-annihilator vanishing theorem `localCohomology_vanish_mixed`.
4. Part 1: Complete classification of `Hⁱ_I(M)` for permutable regular sequences (Cohen–Macaulay
   rings) in all three cases `S ∩ T = ∅`, `|S ∩ T| = 1`, `|S ∩ T| ≥ 2`, with the explicit
   combinatorial inclusion–exclusion cocycle.
5. Part 2: Affine space `𝔸ⁿ` (`k[x₀, ..., xₙ₋₁]`, `CharZero k`), `H⁰` vanishing, `H¹` exact
   dichotomy, quotient-rule partial derivatives on local cohomology, and `D`-module cyclicity
   of `Hˢ_I(R)` and `Hʳ⁺¹_I(M)`.
-/

namespace OMA.P_mo_441353

open OMA.S_mo_441353

universe u v

/-! ## Section 1: Basic Čech Complex Identities -/

section CechBasics

variable {R : Type u} [CommRing R]

lemma tupleProd_eq_mul_face {s p : Nat} (f : Fin s → R)
    (τ : OrderedSubset s (p + 1)) (j : Fin (p + 1)) :
    tupleProd f τ = f (τ.1 j) * tupleProd f (faceSubset τ j) := by
  simpa [tupleProd, faceSubset] using Fin.prod_univ_succAbove (fun i => f (τ.1 i)) j

lemma faceLocMap_mk {s p : Nat} (f : Fin s → R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (τ : OrderedSubset s (p + 1)) (j : Fin (p + 1)) (m : M) (e : Nat) :
    faceLocMap f M τ j
      (LocalizedModule.mk m
        ⟨tupleProd f (faceSubset τ j) ^ e,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩) =
    LocalizedModule.mk (f (τ.1 j) ^ e • m)
      ⟨tupleProd f τ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
  classical
  dsimp only [faceLocMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LocalizedModule.liftOn_mk]
  set e' := Classical.choose
    ((Submonoid.mem_powers_iff (tupleProd f (faceSubset τ j) ^ e)
      (tupleProd f (faceSubset τ j))).mp (Submonoid.pow_mem _ (Submonoid.mem_powers _) e))
  have he' : tupleProd f (faceSubset τ j) ^ e' = tupleProd f (faceSubset τ j) ^ e :=
    Classical.choose_spec
      ((Submonoid.mem_powers_iff (tupleProd f (faceSubset τ j) ^ e)
        (tupleProd f (faceSubset τ j))).mp (Submonoid.pow_mem _ (Submonoid.mem_powers _) e))
  have hprod := tupleProd_eq_mul_face f τ j
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, smul_smul]
  congr 1
  rw [hprod, mul_pow, mul_pow, he']
  ring

lemma succAbove_val {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  split_ifs with h
  · have hlt : i.castSucc < p := h
    rw [Fin.succAbove_of_castSucc_lt p i hlt, Fin.val_castSucc]
  · have hle : p ≤ i.castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc p i hle, Fin.val_succ]

lemma faceSubset_faceSubset_of_lt {s p : Nat} (τ : OrderedSubset s (p + 2))
    (i : Fin (p + 1)) (j : Fin (p + 2)) (hij : i.castSucc < j) :
    faceSubset (faceSubset τ j) i =
      faceSubset (faceSubset τ i.castSucc)
        (j.pred (fun h => by subst h; exact Nat.not_lt_zero _ hij)) := by
  apply Subtype.ext
  funext k
  change τ.1 (j.succAbove (i.succAbove k)) =
    τ.1 (i.castSucc.succAbove ((j.pred _).succAbove k))
  apply congrArg τ.1
  apply Fin.ext
  simp only [succAbove_val, Fin.val_castSucc, Fin.val_pred]
  have hij' : i.1 < j.1 := hij
  split_ifs <;> omega

lemma faceLocMap_comp_of_lt {s p : Nat} (f : Fin s → R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (τ : OrderedSubset s (p + 2)) (i : Fin (p + 1)) (j : Fin (p + 2)) (hij : i.castSucc < j)
    (c : CechModule f M p) :
    let j' := j.pred (fun h => by subst h; exact Nat.not_lt_zero _ hij)
    faceLocMap f M τ j (faceLocMap f M (faceSubset τ j) i (c (faceSubset (faceSubset τ j) i))) =
      faceLocMap f M τ i.castSucc
        (faceLocMap f M (faceSubset τ i.castSucc) j'
          (c (faceSubset (faceSubset τ i.castSucc) j'))) := by
  intro j'
  have hface : faceSubset (faceSubset τ j) i = faceSubset (faceSubset τ i.castSucc) j' :=
    faceSubset_faceSubset_of_lt τ i j hij
  have hex : ∃ (m : M) (e : Nat),
      c (faceSubset (faceSubset τ j) i) =
        LocalizedModule.mk m
          ⟨tupleProd f (faceSubset (faceSubset τ j) i) ^ e,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
    refine LocalizedModule.induction_on (fun m u => ?_) (c (faceSubset (faceSubset τ j) i))
    obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 _).mp u.2
    exact ⟨m, e, by congr 1; exact Subtype.ext he.symm⟩
  obtain ⟨m, e, hm1⟩ := hex
  have hm2 : c (faceSubset (faceSubset τ i.castSucc) j') =
      LocalizedModule.mk m
        ⟨tupleProd f (faceSubset (faceSubset τ i.castSucc) j') ^ e,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
    have haux : ∀ {σ₁ σ₂ : OrderedSubset s p} (h : σ₁ = σ₂),
        c σ₁ = LocalizedModule.mk m
          ⟨tupleProd f σ₁ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ →
        c σ₂ = LocalizedModule.mk m
          ⟨tupleProd f σ₂ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
      rintro σ₁ _ rfl h; exact h
    exact haux hface hm1
  rw [hm1, hm2, faceLocMap_mk, faceLocMap_mk, faceLocMap_mk, faceLocMap_mk]
  simp only [smul_smul]
  have hval1 : (faceSubset τ j).1 i = τ.1 i.castSucc := by
    change τ.1 (j.succAbove i) = τ.1 i.castSucc
    rw [Fin.succAbove_of_castSucc_lt j i hij]
  have hval2 : (faceSubset τ i.castSucc).1 j' = τ.1 j := by
    change τ.1 (i.castSucc.succAbove j') = τ.1 j
    have hle : i.castSucc ≤ j'.castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_castSucc, j', Fin.val_pred]
      have : i.1 < j.1 := hij; omega
    rw [Fin.succAbove_of_le_castSucc i.castSucc j' hle, Fin.succ_pred]
  rw [hval1, hval2, mul_comm]

lemma cechDiff_comp_cechDiff {s : Nat} (f : Fin s → R)
    (M : Type v) [AddCommGroup M] [Module R M] (p : Nat) (c : CechModule f M p) :
    cechDiff f M (p + 1) (cechDiff f M p c) = 0 := by
  ext τ
  change ∑ j : Fin (p + 2), ((-1 : R) ^ j.1) •
      faceLocMap f M τ j
        (∑ i : Fin (p + 1), ((-1 : R) ^ i.1) •
          faceLocMap f M (faceSubset τ j) i (c (faceSubset (faceSubset τ j) i))) = 0
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  let F : Fin (p + 2) → Fin (p + 1) →
      LocalizedModule (Submonoid.powers (tupleProd f τ)) M := fun j i =>
    ((-1 : R) ^ j.1 * (-1 : R) ^ i.1) •
      faceLocMap f M τ j (faceLocMap f M (faceSubset τ j) i (c (faceSubset (faceSubset τ j) i)))
  change ∑ j : Fin (p + 2), ∑ i : Fin (p + 1), F j i = 0
  rw [← Fintype.sum_prod_type']
  let S_lt : Finset (Fin (p + 2) × Fin (p + 1)) :=
    Finset.univ.filter (fun q => q.2.castSucc < q.1)
  let S_ge : Finset (Fin (p + 2) × Fin (p + 1)) :=
    Finset.univ.filter (fun q => ¬ q.2.castSucc < q.1)
  have hsplit : (∑ q : Fin (p + 2) × Fin (p + 1), F q.1 q.2) =
      (∑ q ∈ S_lt, F q.1 q.2) + (∑ q ∈ S_ge, F q.1 q.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (p + 2) × Fin (p + 1) => q.2.castSucc < q.1)]
  rw [hsplit]
  have hneg : (∑ q ∈ S_lt, F q.1 q.2) = - ∑ q ∈ S_ge, F q.1 q.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun q => (q.2.castSucc,
      if h : q.1 = 0 then ⟨0, Nat.zero_lt_succ p⟩ else q.1.pred h)) ?_ ?_ ?_ ?_
    · intro ⟨j, i⟩ hq
      simp only [S_lt, S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hq
      simp only [dif_neg hj0]
      intro hlt
      have h1 : j.1 - 1 < i.1 := by simpa [Fin.lt_def, Fin.val_pred] using hlt
      have h2 : i.1 < j.1 := hq
      omega
    · intro ⟨j₁, i₁⟩ hq₁ ⟨j₂, i₂⟩ hq₂ heq
      simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      have hj₁ : j₁ ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hq₁
      have hj₂ : j₂ ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hq₂
      simp only [dif_neg hj₁, dif_neg hj₂, Prod.mk.injEq] at heq
      have hi : i₁ = i₂ := Fin.castSucc_injective _ heq.1
      have hj : j₁ = j₂ := by
        have := congrArg Fin.succ heq.2
        rwa [Fin.succ_pred, Fin.succ_pred] at this
      exact Prod.ext hj hi
    · intro ⟨a, b⟩ hq
      simp only [S_ge, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      have ha_lt : a.1 < p + 1 := by
        have : a.1 ≤ b.1 := hq
        have : b.1 < p + 1 := b.2
        omega
      refine ⟨(b.succ, ⟨a.1, ha_lt⟩), ?_, ?_⟩
      · simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have : a.1 ≤ b.1 := hq; omega
      · have hbs : b.succ ≠ 0 := Fin.succ_ne_zero b
        simp only [dif_neg hbs, Fin.pred_succ, Prod.mk.injEq]
        exact ⟨Fin.ext rfl, trivial⟩
    · intro ⟨j, i⟩ hq
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hq
      simp only [dif_neg hj0, F]
      rw [← neg_smul, faceLocMap_comp_of_lt f M τ i j hq c]
      congr 1
      have hjval : j.1 = (j.pred hj0).1 + 1 := by
        simp only [Fin.val_pred]
        have : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        omega
      rw [hjval, pow_succ]
      simp only [Fin.val_castSucc]
      ring
  rw [hneg, neg_add_cancel]

lemma cechMap_comm_cechDiff {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (p : Nat) (c : CechModule f M p) :
    cechDiff f N p (cechMap f φ p c) = cechMap f φ (p + 1) (cechDiff f M p c) := by
  ext τ
  change ∑ j : Fin (p + 1), ((-1 : R) ^ j.1) •
      faceLocMap f N τ j
        ((LocalizedModule.map (Submonoid.powers (tupleProd f (faceSubset τ j))) φ).restrictScalars R
          (c (faceSubset τ j))) =
    (LocalizedModule.map (Submonoid.powers (tupleProd f τ)) φ).restrictScalars R
      (∑ j : Fin (p + 1), ((-1 : R) ^ j.1) • faceLocMap f M τ j (c (faceSubset τ j)))
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine LocalizedModule.induction_on (fun m u => ?_) (c (faceSubset τ j))
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 _).mp u.2
  have hu : u = ⟨tupleProd f (faceSubset τ j) ^ e,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := Subtype.ext he.symm
  subst hu
  change faceLocMap f N τ j
      (LocalizedModule.map _ φ (LocalizedModule.mk m _)) =
    LocalizedModule.map _ φ (faceLocMap f M τ j (LocalizedModule.mk m _))
  rw [LocalizedModule.map_mk, faceLocMap_mk, faceLocMap_mk, LocalizedModule.map_mk, map_smul]

lemma cechMap_comp {s : Nat} (f : Fin s → R)
    {L M N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ψ : M →ₗ[R] N) (φ : L →ₗ[R] M) (p : Nat) (c : CechModule f L p) :
    cechMap f (ψ.comp φ) p c = cechMap f ψ p (cechMap f φ p c) := by
  ext σ
  change (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) (ψ.comp φ)) (c σ) =
    (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) ψ)
      ((LocalizedModule.map (Submonoid.powers (tupleProd f σ)) φ) (c σ))
  refine LocalizedModule.induction_on (fun m u => ?_) (c σ)
  rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
  rfl

lemma cechMap_id {s : Nat} (f : Fin s → R)
    (M : Type v) [AddCommGroup M] [Module R M] (p : Nat) (c : CechModule f M p) :
    cechMap f LinearMap.id p c = c := by
  ext σ
  change (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) LinearMap.id) (c σ) = c σ
  refine LocalizedModule.induction_on (fun m u => ?_) (c σ)
  rw [LocalizedModule.map_mk]
  rfl

lemma cechMap_injective {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {φ : M →ₗ[R] N} (hφ : Function.Injective φ) (p : Nat) :
    Function.Injective (cechMap f φ p) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext σ
  have hσ : (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) φ) (c σ) = 0 := congrFun hc σ
  revert hσ
  refine LocalizedModule.induction_on (fun m u hmk => ?_) (c σ)
  rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hmk
  obtain ⟨v, hv⟩ := hmk
  simp only [Submonoid.smul_def, one_smul, smul_zero] at hv
  change LocalizedModule.mk m u = 0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  refine ⟨v, ?_⟩
  simp only [Submonoid.smul_def, one_smul, smul_zero]
  apply hφ
  rw [map_zero, map_smul]
  exact hv

lemma cechMap_surjective {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {φ : M →ₗ[R] N} (hφ : Function.Surjective φ) (p : Nat) :
    Function.Surjective (cechMap f φ p) := by
  intro d
  have hlift : ∀ σ : OrderedSubset s p,
      ∃ x : LocalizedModule (Submonoid.powers (tupleProd f σ)) M,
        LocalizedModule.map (Submonoid.powers (tupleProd f σ)) φ x = d σ := by
    intro σ
    refine LocalizedModule.induction_on (fun n u => ?_) (d σ)
    obtain ⟨m, rfl⟩ := hφ n
    exact ⟨LocalizedModule.mk m u, LocalizedModule.map_mk _ φ m u⟩
  choose c hc using hlift
  exact ⟨c, funext hc⟩

lemma cechMap_exact {s : Nat} (f : Fin s → R)
    {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    {ι : A →ₗ[R] B} {π : B →ₗ[R] C}
    (hex : LinearMap.range ι = LinearMap.ker π) (p : Nat) :
    LinearMap.range (cechMap f ι p) = LinearMap.ker (cechMap f π p) := by
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker, ← cechMap_comp]
    have hcomp : π.comp ι = 0 := by
      ext x
      have hx : ι x ∈ LinearMap.ker π := hex ▸ ⟨x, rfl⟩
      exact hx
    rw [hcomp]
    ext σ
    change (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) (0 : A →ₗ[R] C)) (a σ) = 0
    refine LocalizedModule.induction_on (fun m u => ?_) (a σ)
    rw [LocalizedModule.map_mk, LinearMap.zero_apply, LocalizedModule.zero_mk]
  · intro hd
    rw [LinearMap.mem_ker] at hd
    have hlift : ∀ σ : OrderedSubset s p,
        ∃ x : LocalizedModule (Submonoid.powers (tupleProd f σ)) A,
          LocalizedModule.map (Submonoid.powers (tupleProd f σ)) ι x = d σ := by
      intro σ
      have hσ : (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) π) (d σ) = 0 :=
        congrFun hd σ
      revert hσ
      refine LocalizedModule.induction_on (fun b u hmk => ?_) (d σ)
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hmk
      obtain ⟨v, hv⟩ := hmk
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hv
      have hvb : v.1 • b ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_smul]; exact hv
      rw [← hex] at hvb
      obtain ⟨a, ha⟩ := hvb
      refine ⟨LocalizedModule.mk a (v * u), ?_⟩
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul]
      rw [ha, mul_comm, ← smul_smul]
    choose a ha using hlift
    exact ⟨a, funext ha⟩

/-- Canonical induced map on local cohomology `Hᵖ(f; M) →ₗ[R] Hᵖ(f; N)`. -/
noncomputable def localCohomologyMap {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (p : Nat) :
    LocalCohomology f M p →ₗ[R] LocalCohomology f N p :=
  let onZ : cechCocycle f M p →ₗ[R] cechCocycle f N p :=
    { toFun := fun z => ⟨cechMap f φ p z.1, by
        rw [cechCocycle, LinearMap.mem_ker, cechMap_comm_cechDiff,
          LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add _ z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul _ r z.1) }
  Submodule.liftQ (cechCoboundary f M p) ((cechCoboundary f N p).mkQ.comp onZ)
    (by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
        rw [cechCoboundary, Submodule.mem_bot] at hz
        rw [hz]; simp
      | succ q =>
        rw [cechCoboundary, Submodule.mem_comap] at hz
        obtain ⟨c, hc⟩ := hz
        rw [cechCoboundary, Submodule.mem_comap]
        exact ⟨cechMap f φ q c, by
          change cechDiff f N q (cechMap f φ q c) = cechMap f φ (q + 1) z.1
          rw [cechMap_comm_cechDiff, hc]; rfl⟩)

lemma localCohomologyMap_mk {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (p : Nat) (z : cechCocycle f M p) :
    ∃ hz, localCohomologyMap f φ p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨cechMap f φ p z.1, hz⟩ :=
  ⟨by rw [cechCocycle, LinearMap.mem_ker, cechMap_comm_cechDiff,
        LinearMap.mem_ker.mp z.2, map_zero],
    by dsimp only [localCohomologyMap]; rw [Submodule.liftQ_apply]; rfl⟩

end CechBasics

/-! ## Section 2: General Cochain Complex Short Exact Sequence (Snake Lemma / LES) -/

section CochainLES

variable {R : Type u} [CommRing R]

/-- A non-negatively graded cochain complex of `R`-modules. -/
structure CochainComplex (R : Type u) [CommRing R] where
  X : Nat → Type v
  [add : ∀ p, AddCommGroup (X p)]
  [mod : ∀ p, Module R (X p)]
  d : ∀ p, X p →ₗ[R] X (p + 1)
  d_comp : ∀ p x, d (p + 1) (d p x) = 0

instance (C : CochainComplex R) (p : Nat) : AddCommGroup (C.X p) := C.add p
instance (C : CochainComplex R) (p : Nat) : Module R (C.X p) := C.mod p

def CochainComplex.Z (A : CochainComplex.{u, v} R) (p : Nat) : Submodule R (A.X p) :=
  LinearMap.ker (A.d p)

def CochainComplex.B (A : CochainComplex.{u, v} R) : (p : Nat) → Submodule R (A.Z p)
  | 0 => ⊥
  | q + 1 => (LinearMap.range (A.d q)).comap (A.Z (q + 1)).subtype

abbrev CochainComplex.H (A : CochainComplex.{u, v} R) (p : Nat) : Type v :=
  A.Z p ⧸ A.B p

/-- A morphism of cochain complexes. -/
structure CochainMap (A B : CochainComplex.{u, v} R) where
  f : ∀ p, A.X p →ₗ[R] B.X p
  comm : ∀ p x, B.d p (f p x) = f (p + 1) (A.d p x)

/-- Induced map on cohomology `Hᵖ(A) →ₗ[R] Hᵖ(B)`. -/
def CochainMap.onH {A B : CochainComplex.{u, v} R} (φ : CochainMap A B) (p : Nat) :
    A.H p →ₗ[R] B.H p :=
  let onZ : A.Z p →ₗ[R] B.Z p :=
    { toFun := fun z => ⟨φ.f p z.1, by
        rw [CochainComplex.Z, LinearMap.mem_ker, φ.comm, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add _ z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul _ r z.1) }
  Submodule.liftQ (A.B p) ((B.B p).mkQ.comp onZ)
    (by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
        rw [CochainComplex.B, Submodule.mem_bot] at hz
        rw [hz]; simp
      | succ q =>
        rw [CochainComplex.B, Submodule.mem_comap] at hz
        obtain ⟨x, hx⟩ := hz
        rw [CochainComplex.B, Submodule.mem_comap]
        exact ⟨φ.f q x, by change B.d q (φ.f q x) = φ.f (q + 1) z.1; rw [φ.comm, hx]; rfl⟩)

lemma CochainMap.onH_mk {A B : CochainComplex.{u, v} R} (φ : CochainMap A B) (p : Nat)
    (z : A.Z p) :
    φ.onH p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ.f p z.1, by
        rw [CochainComplex.Z, LinearMap.mem_ker, φ.comm, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  dsimp only [CochainMap.onH]; rw [Submodule.liftQ_apply]; rfl

/-- A short exact sequence of cochain complexes `0 → A →[ι] B →[π] C → 0`. -/
structure CochainSES (A B C : CochainComplex.{u, v} R) where
  ι : CochainMap A B
  π : CochainMap B C
  inj : ∀ p, Function.Injective (ι.f p)
  surj : ∀ p, Function.Surjective (π.f p)
  exact : ∀ p, LinearMap.range (ι.f p) = LinearMap.ker (π.f p)

lemma CochainSES.delta_lift {A B C : CochainComplex.{u, v} R}
    (E : CochainSES A B C) (p : Nat) (z : C.Z p) :
    ∃ a : A.Z (p + 1), ∃ b : B.X p, E.π.f p b = z.1 ∧ E.ι.f (p + 1) a.1 = B.d p b := by
  obtain ⟨b, hb⟩ := E.surj p z.1
  have hker : B.d p b ∈ LinearMap.ker (E.π.f (p + 1)) := by
    rw [LinearMap.mem_ker, ← E.π.comm, hb, LinearMap.mem_ker.mp z.2]
  rw [← E.exact (p + 1)] at hker
  obtain ⟨a, ha⟩ := hker
  have haZ : a ∈ A.Z (p + 1) := by
    rw [CochainComplex.Z, LinearMap.mem_ker]
    apply E.inj (p + 2)
    rw [map_zero, ← E.ι.comm, ha, B.d_comp]
  exact ⟨⟨a, haZ⟩, b, hb, ha⟩

lemma CochainSES.delta_uniq {A B C : CochainComplex.{u, v} R}
    (E : CochainSES A B C) (p : Nat) (z : C.Z p) (a₁ a₂ : A.Z (p + 1)) (b₁ b₂ : B.X p)
    (hb₁ : E.π.f p b₁ = z.1) (ha₁ : E.ι.f (p + 1) a₁.1 = B.d p b₁)
    (hb₂ : E.π.f p b₂ = z.1) (ha₂ : E.ι.f (p + 1) a₂.1 = B.d p b₂) :
    Submodule.Quotient.mk (p := A.B (p + 1)) a₁ = Submodule.Quotient.mk a₂ := by
  rw [Submodule.Quotient.eq]
  have hdiff : b₁ - b₂ ∈ LinearMap.ker (E.π.f p) := by
    rw [LinearMap.mem_ker, map_sub, hb₁, hb₂, sub_self]
  rw [← E.exact p] at hdiff
  obtain ⟨a₀, ha₀⟩ := hdiff
  rw [CochainComplex.B, Submodule.mem_comap]
  refine ⟨a₀, ?_⟩
  apply E.inj (p + 1)
  change E.ι.f (p + 1) (A.d p a₀) = E.ι.f (p + 1) (a₁.1 - a₂.1)
  rw [← E.ι.comm, ha₀, map_sub, map_sub, ha₁, ha₂]

/-- The connecting homomorphism `δᵖ : Hᵖ(C) →ₗ[R] Hᵖ⁺¹(A)` of a short exact sequence of
cochain complexes. -/
noncomputable def CochainSES.delta {A B C : CochainComplex.{u, v} R}
    (E : CochainSES A B C) (p : Nat) : C.H p →ₗ[R] A.H (p + 1) := by
  classical
  let raw : C.Z p →ₗ[R] A.H (p + 1) :=
    { toFun := fun z => Submodule.Quotient.mk (Classical.choose (E.delta_lift p z))
      map_add' := fun z₁ z₂ => by
        let a₁ := Classical.choose (E.delta_lift p z₁)
        let a₂ := Classical.choose (E.delta_lift p z₂)
        let a₁₂ := Classical.choose (E.delta_lift p (z₁ + z₂))
        obtain ⟨b₁, hb₁, ha₁⟩ := Classical.choose_spec (E.delta_lift p z₁)
        obtain ⟨b₂, hb₂, ha₂⟩ := Classical.choose_spec (E.delta_lift p z₂)
        obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := Classical.choose_spec (E.delta_lift p (z₁ + z₂))
        rw [← Submodule.Quotient.mk_add]
        exact E.delta_uniq p (z₁ + z₂) a₁₂ (a₁ + a₂) b₁₂ (b₁ + b₂) hb₁₂ ha₁₂
          (by rw [map_add, hb₁, hb₂]; rfl)
          (by change E.ι.f (p + 1) (a₁.1 + a₂.1) = B.d p (b₁ + b₂); rw [map_add, map_add, ha₁, ha₂])
      map_smul' := fun r z => by
        let a := Classical.choose (E.delta_lift p z)
        let ar := Classical.choose (E.delta_lift p (r • z))
        obtain ⟨b, hb, ha⟩ := Classical.choose_spec (E.delta_lift p z)
        obtain ⟨br, hbr, har⟩ := Classical.choose_spec (E.delta_lift p (r • z))
        dsimp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        exact E.delta_uniq p (r • z) ar (r • a) br (r • b) hbr har
          (by rw [map_smul, hb]; rfl)
          (by change E.ι.f (p + 1) (r • a.1) = B.d p (r • b); rw [map_smul, map_smul, ha]) }
  refine Submodule.liftQ (C.B p) raw ?_
  intro z hz
  rw [LinearMap.mem_ker]
  let a := Classical.choose (E.delta_lift p z)
  obtain ⟨b, hb, ha⟩ := Classical.choose_spec (E.delta_lift p z)
  cases p with
  | zero =>
    rw [CochainComplex.B, Submodule.mem_bot] at hz
    have h0 : Submodule.Quotient.mk (p := A.B 1) a = Submodule.Quotient.mk 0 :=
      E.delta_uniq 0 z a 0 b 0 hb ha (by rw [map_zero, hz]; rfl) (by rw [map_zero]; exact map_zero _)
    simpa [raw] using h0
  | succ q =>
    rw [CochainComplex.B, Submodule.mem_comap] at hz
    obtain ⟨c₀, hc₀⟩ := hz
    obtain ⟨b₀, hb₀⟩ := E.surj q c₀
    have h0 : Submodule.Quotient.mk (p := A.B (q + 2)) a = Submodule.Quotient.mk 0 :=
      E.delta_uniq (q + 1) z a 0 b (B.d q b₀) hb ha
        (by rw [← E.π.comm, hb₀]; exact hc₀)
        (by rw [B.d_comp]; exact map_zero _)
    simpa [raw] using h0

lemma CochainSES.delta_mk {A B C : CochainComplex.{u, v} R}
    (E : CochainSES A B C) (p : Nat) (z : C.Z p) (a : A.Z (p + 1)) (b : B.X p)
    (hb : E.π.f p b = z.1) (ha : E.ι.f (p + 1) a.1 = B.d p b) :
    E.delta p (Submodule.Quotient.mk z) = Submodule.Quotient.mk a := by
  classical
  dsimp only [CochainSES.delta]
  rw [Submodule.liftQ_apply]
  let a' := Classical.choose (E.delta_lift p z)
  obtain ⟨b', hb', ha'⟩ := Classical.choose_spec (E.delta_lift p z)
  exact E.delta_uniq p z a' a b' b hb' ha' hb ha

lemma CochainSES.pi_comp_iota {A B C : CochainComplex.{u, v} R} (E : CochainSES A B C)
    (p : Nat) (a : A.X p) : E.π.f p (E.ι.f p a) = 0 :=
  LinearMap.mem_ker.mp (E.exact p ▸ ⟨a, rfl⟩)

lemma CochainSES.inj_H0 {A B C : CochainComplex.{u, v} R} (E : CochainSES A B C) :
    Function.Injective (E.ι.onH 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [CochainMap.onH_mk, Submodule.Quotient.mk_eq_zero, CochainComplex.B, Submodule.mem_bot] at hx
  rw [Submodule.Quotient.mk_eq_zero, CochainComplex.B, Submodule.mem_bot]
  apply Subtype.ext
  apply E.inj 0
  change E.ι.f 0 z.1 = E.ι.f 0 0
  rw [map_zero]
  exact congrArg Subtype.val hx

lemma CochainSES.exact_at_B {A B C : CochainComplex.{u, v} R} (E : CochainSES A B C) (p : Nat) :
    LinearMap.range (E.ι.onH p) = LinearMap.ker (E.π.onH p) := by
  ext y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, ← hx, CochainMap.onH_mk, CochainMap.onH_mk, Submodule.Quotient.mk_eq_zero]
    have h0 : E.π.f p (E.ι.f p a.1) = 0 := E.pi_comp_iota p a.1
    have hsub : (⟨E.π.f p (E.ι.f p a.1), by
        rw [CochainComplex.Z, LinearMap.mem_ker, h0, map_zero]⟩ : C.Z p) = 0 := Subtype.ext h0
    rw [hsub]; exact Submodule.zero_mem _
  · intro hy
    rw [LinearMap.mem_ker, CochainMap.onH_mk, Submodule.Quotient.mk_eq_zero] at hy
    cases p with
    | zero =>
      rw [CochainComplex.B, Submodule.mem_bot] at hy
      have hker : z.1 ∈ LinearMap.ker (E.π.f 0) := congrArg Subtype.val hy
      rw [← E.exact 0] at hker
      obtain ⟨a, ha⟩ := hker
      have haZ : a ∈ A.Z 0 := by
        rw [CochainComplex.Z, LinearMap.mem_ker]
        apply E.inj 1
        rw [map_zero, ← E.ι.comm, ha, LinearMap.mem_ker.mp z.2]
      refine ⟨Submodule.Quotient.mk ⟨a, haZ⟩, ?_⟩
      rw [CochainMap.onH_mk]
      congr 1; exact Subtype.ext ha
    | succ q =>
      rw [CochainComplex.B, Submodule.mem_comap] at hy
      obtain ⟨c, hc⟩ := hy
      obtain ⟨b, hb⟩ := E.surj q c
      have hc' : C.d q c = E.π.f (q + 1) z.1 := hc
      have hker : z.1 - B.d q b ∈ LinearMap.ker (E.π.f (q + 1)) := by
        rw [LinearMap.mem_ker, map_sub, ← E.π.comm, hb, hc', sub_self]
      rw [← E.exact (q + 1)] at hker
      obtain ⟨a, ha⟩ := hker
      have haZ : a ∈ A.Z (q + 1) := by
        rw [CochainComplex.Z, LinearMap.mem_ker]
        apply E.inj (q + 2)
        rw [map_zero, ← E.ι.comm, ha, map_sub, LinearMap.mem_ker.mp z.2, B.d_comp, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨a, haZ⟩, ?_⟩
      rw [CochainMap.onH_mk, Submodule.Quotient.eq, CochainComplex.B, Submodule.mem_comap]
      exact ⟨-b, by change B.d q (-b) = E.ι.f (q + 1) a - z.1; rw [map_neg, ha]; abel⟩

lemma CochainSES.exact_at_C {A B C : CochainComplex.{u, v} R} (E : CochainSES A B C) (p : Nat) :
    LinearMap.range (E.π.onH p) = LinearMap.ker (E.delta p) := by
  ext y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, ← hx, CochainMap.onH_mk]
    exact E.delta_mk p ⟨E.π.f p b.1, by
        rw [CochainComplex.Z, LinearMap.mem_ker, E.π.comm, LinearMap.mem_ker.mp b.2, map_zero]⟩
      0 b.1 rfl (by rw [LinearMap.mem_ker.mp b.2]; exact map_zero _)
  · intro hy
    rw [LinearMap.mem_ker] at hy
    obtain ⟨b, hb⟩ := E.surj p z.1
    have hker : B.d p b ∈ LinearMap.ker (E.π.f (p + 1)) := by
      rw [LinearMap.mem_ker, ← E.π.comm, hb, LinearMap.mem_ker.mp z.2]
    rw [← E.exact (p + 1)] at hker
    obtain ⟨a, ha⟩ := hker
    have haZ : a ∈ A.Z (p + 1) := by
      rw [CochainComplex.Z, LinearMap.mem_ker]
      apply E.inj (p + 2)
      rw [map_zero, ← E.ι.comm, ha, B.d_comp]
    have hδ := E.delta_mk p z ⟨a, haZ⟩ b hb ha
    rw [hδ, Submodule.Quotient.mk_eq_zero, CochainComplex.B, Submodule.mem_comap] at hy
    obtain ⟨a₀, ha₀⟩ := hy
    have ha₀' : A.d p a₀ = a := ha₀
    have hbZ : b - E.ι.f p a₀ ∈ B.Z p := by
      rw [CochainComplex.Z, LinearMap.mem_ker, map_sub, E.ι.comm, ha₀', ha, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨b - E.ι.f p a₀, hbZ⟩, ?_⟩
    rw [CochainMap.onH_mk]
    congr 1
    apply Subtype.ext
    change E.π.f p (b - E.ι.f p a₀) = z.1
    rw [map_sub, hb, E.pi_comp_iota p a₀, sub_zero]

lemma CochainSES.exact_at_A {A B C : CochainComplex.{u, v} R} (E : CochainSES A B C) (p : Nat) :
    LinearMap.range (E.delta p) = LinearMap.ker (E.ι.onH (p + 1)) := by
  ext y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, ← hx]
    obtain ⟨b, hb⟩ := E.surj p z.1
    have hker : B.d p b ∈ LinearMap.ker (E.π.f (p + 1)) := by
      rw [LinearMap.mem_ker, ← E.π.comm, hb, LinearMap.mem_ker.mp z.2]
    rw [← E.exact (p + 1)] at hker
    obtain ⟨a', ha'⟩ := hker
    have ha'Z : a' ∈ A.Z (p + 1) := by
      rw [CochainComplex.Z, LinearMap.mem_ker]
      apply E.inj (p + 2)
      rw [map_zero, ← E.ι.comm, ha', B.d_comp]
    rw [E.delta_mk p z ⟨a', ha'Z⟩ b hb ha', CochainMap.onH_mk,
      Submodule.Quotient.mk_eq_zero, CochainComplex.B, Submodule.mem_comap]
    exact ⟨b, ha'.symm⟩
  · intro hy
    rw [LinearMap.mem_ker, CochainMap.onH_mk,
      Submodule.Quotient.mk_eq_zero, CochainComplex.B, Submodule.mem_comap] at hy
    obtain ⟨b, hb⟩ := hy
    have hb' : B.d p b = E.ι.f (p + 1) a.1 := hb
    have hz : E.π.f p b ∈ C.Z p := by
      rw [CochainComplex.Z, LinearMap.mem_ker, E.π.comm, hb']
      exact E.pi_comp_iota (p + 1) a.1
    refine ⟨Submodule.Quotient.mk ⟨E.π.f p b, hz⟩, ?_⟩
    exact E.delta_mk p ⟨E.π.f p b, hz⟩ a b rfl hb.symm

/-- Package the Čech complex `Č•(f; M)` as a `CochainComplex R`. -/
noncomputable def cechComplex {s : Nat} (f : Fin s → R)
    (M : Type v) [AddCommGroup M] [Module R M] : CochainComplex.{u, max u v} R where
  X := CechModule f M
  d := cechDiff f M
  d_comp := cechDiff_comp_cechDiff f M

/-- Package `cechMap f φ` as a `CochainMap`. -/
noncomputable def cechCochainMap {s : Nat} (f : Fin s → R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) : CochainMap (cechComplex f M) (cechComplex f N) where
  f := cechMap f φ
  comm := cechMap_comm_cechDiff f φ

end CochainLES

/-! ## Section 3: Mapping Cone Exact Sequence and Mixed Regular-Sequence Vanishing -/

section MappingCone

variable {R : Type u} [CommRing R]

/-- Shift a cochain complex up by 1 degree, placing `PUnit` in degree 0. -/
def shiftComplex (A : CochainComplex.{u, v} R) : CochainComplex.{u, v} R where
  X
    | 0 => PUnit
    | p + 1 => A.X p
  add
    | 0 => inferInstanceAs (AddCommGroup PUnit)
    | p + 1 => A.add p
  mod
    | 0 => inferInstanceAs (Module R PUnit)
    | p + 1 => A.mod p
  d
    | 0 => 0
    | p + 1 => A.d p
  d_comp
    | 0, _ => by change A.d 0 0 = 0; exact map_zero _
    | p + 1, x => A.d_comp p x

lemma shiftComplex_H0_subsingleton (A : CochainComplex.{u, v} R) :
    Subsingleton ((shiftComplex A).H 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1; apply Subtype.ext; exact @Subsingleton.elim PUnit _ a.1 b.1

/-- Canonical isomorphism `H^{p+1}(shiftComplex A) ≃ₗ[R] H^p(A)`. -/
def shiftComplex_H_succ (A : CochainComplex.{u, v} R) (p : Nat) :
    (shiftComplex A).H (p + 1) ≃ₗ[R] A.H p := by
  have hB : (shiftComplex A).B (p + 1) = A.B p := by
    cases p with
    | zero =>
      ext z
      simp only [CochainComplex.B, shiftComplex]
      constructor
      · rintro ⟨_, h⟩; exact Subtype.ext h.symm
      · intro h; exact ⟨PUnit.unit, by rw [h]; rfl⟩
    | succ q => rfl
  exact Submodule.quotEquivOfEq _ _ hB

/-- Canonical `R`-linear localization map `N →ₗ[R] N_g`. -/
noncomputable def toLocMap (g : R) (N : Type u) [AddCommGroup N] [Module R N] :
    N →ₗ[R] LocalizedModule (Submonoid.powers g) N :=
  (LocalizedModule.mkLinearMap (Submonoid.powers g) N).restrictScalars R

/-- Canonical isomorphism `(N_g)_a ≃ₗ[R] N_{a * g}`. -/
noncomputable def locLocEquiv (a g : R) (N : Type v) [AddCommGroup N] [Module R N] :
    LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) N) ≃ₗ[R]
      LocalizedModule (Submonoid.powers (a * g)) N := by
  classical
  let toFunRaw : LocalizedModule (Submonoid.powers g) N × Submonoid.powers a →
      LocalizedModule (Submonoid.powers (a * g)) N := fun q =>
    let e₁ := Classical.choose ((Submonoid.mem_powers_iff q.2.1 a).mp q.2.2)
    LocalizedModule.liftOn q.1
      (fun r =>
        let e₂ := Classical.choose ((Submonoid.mem_powers_iff r.2.1 g).mp r.2.2)
        LocalizedModule.mk ((a ^ e₂ * g ^ e₁) • r.1)
          ⟨(a * g) ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩)
      (by
        intro ⟨m₁, u₁⟩ ⟨m₂, u₂⟩ h
        let e₂₁ := Classical.choose ((Submonoid.mem_powers_iff u₁.1 g).mp u₁.2)
        let e₂₂ := Classical.choose ((Submonoid.mem_powers_iff u₂.1 g).mp u₂.2)
        have hu₁ : g ^ e₂₁ = u₁.1 := Classical.choose_spec ((Submonoid.mem_powers_iff u₁.1 g).mp u₁.2)
        have hu₂ : g ^ e₂₂ = u₂.1 := Classical.choose_spec ((Submonoid.mem_powers_iff u₂.1 g).mp u₂.2)
        obtain ⟨⟨v, hv⟩, hEq⟩ := h
        obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v g).mp hv
        have hEq' : g ^ k • (g ^ e₂₂ • m₁) = g ^ k • (g ^ e₂₁ • m₂) := by
          simpa [Submonoid.smul_def, hk, hu₁, hu₂] using hEq
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨(a * g) ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩, ?_⟩
        change (a * g) ^ k • ((a * g) ^ (e₁ + e₂₂) • ((a ^ e₂₁ * g ^ e₁) • m₁)) =
          (a * g) ^ k • ((a * g) ^ (e₁ + e₂₁) • ((a ^ e₂₂ * g ^ e₁) • m₂))
        have hmul := congrArg (fun x => (a ^ (k + e₁ + e₂₁ + e₂₂) * g ^ (2 * e₁)) • x) hEq'
        simp only [smul_smul] at hmul ⊢
        have hL : (a * g) ^ k * ((a * g) ^ (e₁ + e₂₂) * (a ^ e₂₁ * g ^ e₁)) =
            a ^ (k + e₁ + e₂₁ + e₂₂) * g ^ (2 * e₁) * (g ^ k * g ^ e₂₂) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, two_mul, pow_add]; ring
        have hR : (a * g) ^ k * ((a * g) ^ (e₁ + e₂₁) * (a ^ e₂₂ * g ^ e₁)) =
            a ^ (k + e₁ + e₂₁ + e₂₂) * g ^ (2 * e₁) * (g ^ k * g ^ e₂₁) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, two_mul, pow_add]; ring
        rw [hL, hR]; exact hmul)
  have toFun_mk : ∀ (m : N) (e₁ e₂ : Nat),
      toFunRaw (LocalizedModule.mk m ⟨g ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂⟩,
        ⟨a ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁⟩) =
      LocalizedModule.mk ((a ^ e₂ * g ^ e₁) • m)
        ⟨(a * g) ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩ := by
    intro m e₁ e₂
    dsimp only [toFunRaw]
    rw [LocalizedModule.liftOn_mk]
    set e₁' := Classical.choose ((Submonoid.mem_powers_iff (a ^ e₁) a).mp (Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁))
    set e₂' := Classical.choose ((Submonoid.mem_powers_iff (g ^ e₂) g).mp (Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂))
    have he₁' : a ^ e₁' = a ^ e₁ := Classical.choose_spec ((Submonoid.mem_powers_iff (a ^ e₁) a).mp (Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁))
    have he₂' : g ^ e₂' = g ^ e₂ := Classical.choose_spec ((Submonoid.mem_powers_iff (g ^ e₂) g).mp (Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂))
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_smul]
    congr 1
    rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add]
    have h1 : a ^ e₁' = a ^ e₁ := he₁'
    have h2 : g ^ e₂' = g ^ e₂ := he₂'
    calc a ^ e₁ * a ^ e₂ * (g ^ e₁ * g ^ e₂) * (a ^ e₂' * g ^ e₁')
        = a ^ e₁ * a ^ e₂ * a ^ e₂' * (g ^ e₁ * g ^ e₁' * g ^ e₂) := by ring
      _ = a ^ e₁' * a ^ e₂ * a ^ e₂' * (g ^ e₁ * g ^ e₁' * g ^ e₂') := by rw [h1, h2]
      _ = _ := by ring
  have hwd : ∀ q₁ q₂ : LocalizedModule (Submonoid.powers g) N × Submonoid.powers a,
      q₁ ≈ q₂ → toFunRaw q₁ = toFunRaw q₂ := by
    intro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    obtain ⟨e₁, he₁⟩ := (Submonoid.mem_powers_iff s₁.1 a).mp s₁.2
    obtain ⟨e₂, he₂⟩ := (Submonoid.mem_powers_iff s₂.1 a).mp s₂.2
    have hs₁ : s₁ = ⟨a ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁⟩ := Subtype.ext he₁.symm
    have hs₂ : s₂ = ⟨a ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₂⟩ := Subtype.ext he₂.symm
    subst hs₁ hs₂
    revert h
    refine LocalizedModule.induction_on₂ (fun m₁ m₂ u₁ u₂ h => ?_) x₁ x₂
    obtain ⟨d₁, hd₁⟩ := (Submonoid.mem_powers_iff u₁.1 g).mp u₁.2
    obtain ⟨d₂, hd₂⟩ := (Submonoid.mem_powers_iff u₂.1 g).mp u₂.2
    have hu₁ : u₁ = ⟨g ^ d₁, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₁⟩ := Subtype.ext hd₁.symm
    have hu₂ : u₂ = ⟨g ^ d₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₂⟩ := Subtype.ext hd₂.symm
    subst hu₁ hu₂
    rw [toFun_mk, toFun_mk]
    obtain ⟨⟨v, hv⟩, hEq⟩ := h
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v a).mp hv
    have hEq' : LocalizedModule.mk ((a ^ k * a ^ e₂) • m₁)
          ⟨g ^ d₁, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₁⟩ =
        LocalizedModule.mk ((a ^ k * a ^ e₁) • m₂)
          ⟨g ^ d₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₂⟩ := by
      simpa [Submonoid.smul_def, hk, LocalizedModule.smul'_mk, smul_smul] using hEq
    rw [LocalizedModule.mk_eq] at hEq'
    obtain ⟨⟨w, hw⟩, hEq''⟩ := hEq'
    obtain ⟨l, hl⟩ := (Submonoid.mem_powers_iff w g).mp hw
    have hEq''' : g ^ l • (g ^ d₂ • ((a ^ k * a ^ e₂) • m₁)) =
        g ^ l • (g ^ d₁ • ((a ^ k * a ^ e₁) • m₂)) := by
      simpa [Submonoid.smul_def, hl] using hEq''
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨(a * g) ^ (k + l), Submonoid.pow_mem _ (Submonoid.mem_powers _) (k + l)⟩, ?_⟩
    change (a * g) ^ (k + l) • ((a * g) ^ (e₂ + d₂) • ((a ^ d₁ * g ^ e₁) • m₁)) =
      (a * g) ^ (k + l) • ((a * g) ^ (e₁ + d₁) • ((a ^ d₂ * g ^ e₂) • m₂))
    have hmul := congrArg (fun x => (a ^ (l + d₁ + d₂) * g ^ (k + e₁ + e₂)) • x) hEq'''
    simp only [smul_smul] at hmul ⊢
    have hL : (a * g) ^ (k + l) * ((a * g) ^ (e₂ + d₂) * (a ^ d₁ * g ^ e₁)) =
        a ^ (l + d₁ + d₂) * g ^ (k + e₁ + e₂) * (g ^ l * (g ^ d₂ * (a ^ k * a ^ e₂))) := by
      rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
      ring
    have hR : (a * g) ^ (k + l) * ((a * g) ^ (e₁ + d₁) * (a ^ d₂ * g ^ e₂)) =
        a ^ (l + d₁ + d₂) * g ^ (k + e₁ + e₂) * (g ^ l * (g ^ d₁ * (a ^ k * a ^ e₁))) := by
      rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
      ring
    rw [hL, hR]; exact hmul
  let invFunRaw : N × Submonoid.powers (a * g) →
      LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) N) := fun q =>
    let e := Classical.choose ((Submonoid.mem_powers_iff q.2.1 (a * g)).mp q.2.2)
    LocalizedModule.mk
      (LocalizedModule.mk q.1 ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩)
      ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers a) e⟩
  have hwd_inv : ∀ q₁ q₂ : N × Submonoid.powers (a * g),
      q₁ ≈ q₂ → invFunRaw q₁ = invFunRaw q₂ := by
    intro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
    dsimp only [invFunRaw]
    let e₁ := Classical.choose ((Submonoid.mem_powers_iff s₁.1 (a * g)).mp s₁.2)
    let e₂ := Classical.choose ((Submonoid.mem_powers_iff s₂.1 (a * g)).mp s₂.2)
    have hs₁ : (a * g) ^ e₁ = s₁.1 := Classical.choose_spec ((Submonoid.mem_powers_iff s₁.1 (a * g)).mp s₁.2)
    have hs₂ : (a * g) ^ e₂ = s₂.1 := Classical.choose_spec ((Submonoid.mem_powers_iff s₂.1 (a * g)).mp s₂.2)
    obtain ⟨⟨v, hv⟩, hEq⟩ := h
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v (a * g)).mp hv
    have hEq' : (a * g) ^ k • ((a * g) ^ e₂ • m₁) = (a * g) ^ k • ((a * g) ^ e₁ • m₂) := by
      simpa [Submonoid.smul_def, hk, hs₁, hs₂] using hEq
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩, ?_⟩
    simp only [Submonoid.smul_def, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨⟨g ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers g) k⟩, ?_⟩
    simp only [smul_smul] at hEq' ⊢
    have hL : g ^ k * (g ^ e₂ * (a ^ k * a ^ e₂)) = (a * g) ^ k * (a * g) ^ e₂ := by
      rw [mul_pow, mul_pow]; ring
    have hR : g ^ k * (g ^ e₁ * (a ^ k * a ^ e₁)) = (a * g) ^ k * (a * g) ^ e₁ := by
      rw [mul_pow, mul_pow]; ring
    rw [hL, hR]; exact hEq'
  have invFun_mk : ∀ (m : N) (e : Nat),
      invFunRaw (m, ⟨(a * g) ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩) =
      LocalizedModule.mk
        (LocalizedModule.mk m ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩)
        ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers a) e⟩ := by
    intro m e
    dsimp only [invFunRaw]
    set e' := Classical.choose ((Submonoid.mem_powers_iff ((a * g) ^ e) (a * g)).mp (Submonoid.pow_mem _ (Submonoid.mem_powers _) e))
    have he' : (a * g) ^ e' = (a * g) ^ e :=
      Classical.choose_spec ((Submonoid.mem_powers_iff ((a * g) ^ e) (a * g)).mp (Submonoid.pow_mem _ (Submonoid.mem_powers _) e))
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [smul_smul]
    congr 1
    have h1 : g ^ e * a ^ e = (a * g) ^ e := by rw [mul_pow, mul_comm]
    have h2 : g ^ e' * a ^ e' = (a * g) ^ e' := by rw [mul_pow, mul_comm]
    rw [h1, h2, he']
  refine
    { toFun := fun x => LocalizedModule.liftOn x toFunRaw hwd
      invFun := fun y => LocalizedModule.liftOn y invFunRaw hwd_inv
      map_add' := fun x₁ x₂ => by
        refine LocalizedModule.induction_on₂ (fun y₁ y₂ s₁ s₂ => ?_) x₁ x₂
        obtain ⟨e₁, he₁⟩ := (Submonoid.mem_powers_iff s₁.1 a).mp s₁.2
        obtain ⟨e₂, he₂⟩ := (Submonoid.mem_powers_iff s₂.1 a).mp s₂.2
        have hs₁ : s₁ = ⟨a ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁⟩ := Subtype.ext he₁.symm
        have hs₂ : s₂ = ⟨a ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₂⟩ := Subtype.ext he₂.symm
        subst hs₁ hs₂
        refine LocalizedModule.induction_on₂ (fun m₁ m₂ u₁ u₂ => ?_) y₁ y₂
        obtain ⟨d₁, hd₁⟩ := (Submonoid.mem_powers_iff u₁.1 g).mp u₁.2
        obtain ⟨d₂, hd₂⟩ := (Submonoid.mem_powers_iff u₂.1 g).mp u₂.2
        have hu₁ : u₁ = ⟨g ^ d₁, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₁⟩ := Subtype.ext hd₁.symm
        have hu₂ : u₂ = ⟨g ^ d₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₂⟩ := Subtype.ext hd₂.symm
        subst hu₁ hu₂
        rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
        have hs12 : (⟨a ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁⟩ : Submonoid.powers a) *
            ⟨a ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₂⟩ =
            ⟨a ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers a) (e₁ + e₂)⟩ :=
          Subtype.ext (pow_add a e₁ e₂).symm
        have hu12 : (⟨g ^ d₁, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₁⟩ : Submonoid.powers g) *
            ⟨g ^ d₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) d₂⟩ =
            ⟨g ^ (d₁ + d₂), Submonoid.pow_mem _ (Submonoid.mem_powers g) (d₁ + d₂)⟩ :=
          Subtype.ext (pow_add g d₁ d₂).symm
        rw [hs12, Submonoid.smul_def, Submonoid.smul_def, LocalizedModule.smul'_mk,
          LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk, hu12, LocalizedModule.liftOn_mk]
        rw [toFun_mk, toFun_mk, toFun_mk, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul, smul_add, smul_smul]
        congr 1 <;> congr 1 <;>
          (rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
            pow_add, pow_add, pow_add, pow_add]; ring)
      map_smul' := fun r x => by
        refine LocalizedModule.induction_on (fun y s => ?_) x
        obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff s.1 a).mp s.2
        have hs : s = ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers a) e⟩ := Subtype.ext he.symm
        subst hs
        refine LocalizedModule.induction_on (fun m u => ?_) y
        obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff u.1 g).mp u.2
        have hu : u = ⟨g ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers g) d⟩ := Subtype.ext hd.symm
        subst hu
        dsimp only [RingHom.id_apply]
        rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
          LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk, toFun_mk, toFun_mk,
          LocalizedModule.smul'_mk, smul_comm]
      left_inv := fun x => by
        refine LocalizedModule.induction_on (fun y s => ?_) x
        obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff s.1 a).mp s.2
        have hs : s = ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers a) e⟩ := Subtype.ext he.symm
        subst hs
        refine LocalizedModule.induction_on (fun m u => ?_) y
        obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff u.1 g).mp u.2
        have hu : u = ⟨g ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers g) d⟩ := Subtype.ext hd.symm
        subst hu
        dsimp only
        rw [LocalizedModule.liftOn_mk, toFun_mk, LocalizedModule.liftOn_mk, invFun_mk]
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [smul_smul]
        congr 1
        rw [pow_add, pow_add]; ring
      right_inv := fun y => by
        refine LocalizedModule.induction_on (fun m u => ?_) y
        obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 (a * g)).mp u.2
        have hu : u = ⟨(a * g) ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ :=
          Subtype.ext he.symm
        subst hu
        dsimp only
        rw [LocalizedModule.liftOn_mk, invFun_mk, LocalizedModule.liftOn_mk, toFun_mk]
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, smul_smul]
        congr 1
        rw [pow_add, mul_pow] }

lemma locLocEquiv_mk (a g : R) (N : Type v) [AddCommGroup N] [Module R N]
    (m : N) (e₁ e₂ : Nat) :
    locLocEquiv a g N
      (LocalizedModule.mk
        (LocalizedModule.mk m ⟨g ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂⟩)
        ⟨a ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁⟩) =
    LocalizedModule.mk ((a ^ e₂ * g ^ e₁) • m)
      ⟨(a * g) ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩ := by
  classical
  dsimp only [locLocEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
  set e₁' := Classical.choose ((Submonoid.mem_powers_iff (a ^ e₁) a).mp (Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁))
  set e₂' := Classical.choose ((Submonoid.mem_powers_iff (g ^ e₂) g).mp (Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂))
  have he₁' : a ^ e₁' = a ^ e₁ := Classical.choose_spec ((Submonoid.mem_powers_iff (a ^ e₁) a).mp (Submonoid.pow_mem _ (Submonoid.mem_powers a) e₁))
  have he₂' : g ^ e₂' = g ^ e₂ := Classical.choose_spec ((Submonoid.mem_powers_iff (g ^ e₂) g).mp (Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂))
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, smul_smul]
  congr 1
  rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add]
  calc a ^ e₁ * a ^ e₂ * (g ^ e₁ * g ^ e₂) * (a ^ e₂' * g ^ e₁')
      = a ^ e₁ * a ^ e₂ * a ^ e₂' * (g ^ e₁ * g ^ e₁' * g ^ e₂) := by ring
    _ = a ^ e₁' * a ^ e₂ * a ^ e₂' * (g ^ e₁ * g ^ e₁' * g ^ e₂') := by rw [he₁', he₂']
    _ = _ := by ring

/-- Embed a strictly increasing `p`-tuple in `Fin s` into `Fin (s + 1)` via `Fin.castSucc`. -/
def embedLast {s p : Nat} (σ : OrderedSubset s p) : OrderedSubset (s + 1) p :=
  ⟨Fin.castSucc ∘ σ.1, Fin.strictMono_castSucc.comp σ.2⟩

/-- Append `Fin.last s` to a strictly increasing `p`-tuple in `Fin s`. -/
def appendLast {s p : Nat} (σ : OrderedSubset s p) : OrderedSubset (s + 1) (p + 1) :=
  ⟨Fin.snoc (Fin.castSucc ∘ σ.1) (Fin.last s), by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun j _ => ?_) a
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
      exact Fin.castSucc_lt_last _
    · refine Fin.lastCases (fun h => by exfalso; exact not_lt_of_ge (Fin.le_last _) h) (fun j hji => ?_) a
      simp only [Fin.snoc_castSucc, Function.comp_apply]
      exact Fin.strictMono_castSucc (σ.2 (Fin.castSucc_lt_castSucc_iff.mp hji))⟩

lemma tupleProd_embedLast {s p : Nat} (f : Fin (s + 1) → R) (σ : OrderedSubset s p) :
    tupleProd f (embedLast σ) = tupleProd (f ∘ Fin.castSucc) σ := rfl

lemma tupleProd_appendLast {s p : Nat} (f : Fin (s + 1) → R) (σ : OrderedSubset s p) :
    tupleProd f (appendLast σ) = tupleProd (f ∘ Fin.castSucc) σ * f (Fin.last s) := by
  simp only [tupleProd, appendLast, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Function.comp_apply]

lemma orderedSubset_cases {s p : Nat} (τ : OrderedSubset (s + 1) (p + 1)) :
    (∃ σ : OrderedSubset s (p + 1), τ = embedLast σ) ∨
    (∃ σ : OrderedSubset s p, τ = appendLast σ) := by
  by_cases hlast : τ.1 (Fin.last p) = Fin.last s
  · right
    have hlt : ∀ i : Fin p, (τ.1 i.castSucc).1 < s := by
      intro i
      have h1 : τ.1 i.castSucc < τ.1 (Fin.last p) := τ.2 (Fin.castSucc_lt_last i)
      rw [hlast] at h1
      exact h1
    refine ⟨⟨fun i => ⟨(τ.1 i.castSucc).1, hlt i⟩, fun a b hab => ?_⟩, ?_⟩
    · exact τ.2 (Fin.strictMono_castSucc hab)
    · apply Subtype.ext
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [appendLast, hlast]
      · simp [appendLast]
  · left
    have hlt : ∀ i : Fin (p + 1), (τ.1 i).1 < s := by
      intro i
      have hle : τ.1 i ≤ τ.1 (Fin.last p) := τ.2.monotone (Fin.le_last i)
      have hne : (τ.1 (Fin.last p)).1 ≠ s := fun h => hlast (Fin.ext h)
      have hlt' : (τ.1 (Fin.last p)).1 < s + 1 := (τ.1 (Fin.last p)).2
      have hle' : (τ.1 i).1 ≤ (τ.1 (Fin.last p)).1 := hle
      omega
    refine ⟨⟨fun i => ⟨(τ.1 i).1, hlt i⟩, fun a b hab => τ.2 hab⟩, ?_⟩
    apply Subtype.ext; funext k; simp [embedLast]

lemma embedLast_ne_appendLast {s p : Nat} (σ₁ : OrderedSubset s (p + 1)) (σ₂ : OrderedSubset s p) :
    embedLast σ₁ ≠ appendLast σ₂ := by
  intro h
  have hlast := congrArg (fun τ : OrderedSubset (s + 1) (p + 1) => τ.1 (Fin.last p)) h
  simp only [embedLast, appendLast, Function.comp_apply, Fin.snoc_last] at hlast
  exact (Fin.castSucc_lt_last _).ne hlast

lemma embedLast_injective {s p : Nat} : Function.Injective (@embedLast s p) := by
  intro σ₁ σ₂ h
  apply Subtype.ext; funext i
  exact Fin.castSucc_injective s (congrArg (fun τ : OrderedSubset (s + 1) p => τ.1 i) h)

lemma appendLast_injective {s p : Nat} : Function.Injective (@appendLast s p) := by
  intro σ₁ σ₂ h
  apply Subtype.ext; funext i
  have hi := congrArg (fun τ : OrderedSubset (s + 1) (p + 1) => τ.1 i.castSucc) h
  simp only [appendLast, Fin.snoc_castSucc, Function.comp_apply] at hi
  exact Fin.castSucc_injective s hi

/-- Transport `LocalizedModule (Submonoid.powers a) N` along an equality `a = b`. -/
noncomputable def locEquivOfEq {a b : R} (h : a = b)
    (N : Type u) [AddCommGroup N] [Module R N] :
    LocalizedModule (Submonoid.powers a) N ≃ₗ[R] LocalizedModule (Submonoid.powers b) N := by
  subst h; exact LinearEquiv.refl R _

lemma locEquivOfEq_apply_eq {α : Type*} (φ : α → R)
    (N : Type u) [AddCommGroup N] [Module R N]
    (F : ∀ a : α, LocalizedModule (Submonoid.powers (φ a)) N)
    {a b : α} (h : a = b) (hp : φ a = φ b) :
    locEquivOfEq hp N (F a) = F b := by
  subst h; rfl

/-- Helper map for the mapping cone inclusion on `appendLast` simplices. -/
noncomputable def mappingConeFromAppend {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat) (σ : OrderedSubset s p) :
    LocalizedModule (Submonoid.powers (tupleProd (f ∘ Fin.castSucc) σ))
      (LocalizedModule (Submonoid.powers (f (Fin.last s))) N) →ₗ[R]
      LocalizedModule (Submonoid.powers (tupleProd f (appendLast σ))) N :=
  (locEquivOfEq (tupleProd_appendLast f σ).symm N).toLinearMap.comp
    (locLocEquiv (tupleProd (f ∘ Fin.castSucc) σ) (f (Fin.last s)) N).toLinearMap

lemma mappingConeFromAppend_bijective {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat) (σ : OrderedSubset s p) :
    Function.Bijective (mappingConeFromAppend f N p σ) :=
  (locEquivOfEq (tupleProd_appendLast f σ).symm N).bijective.comp
    (locLocEquiv (tupleProd (f ∘ Fin.castSucc) σ) (f (Fin.last s)) N).bijective

lemma mappingConeFromAppend_mk {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat) (σ : OrderedSubset s p)
    (m : N) (e₁ e₂ : Nat) :
    mappingConeFromAppend f N p σ
      (LocalizedModule.mk
        (LocalizedModule.mk m ⟨f (Fin.last s) ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers _) e₂⟩)
        ⟨tupleProd (f ∘ Fin.castSucc) σ ^ e₁, Submonoid.pow_mem _ (Submonoid.mem_powers _) e₁⟩) =
    LocalizedModule.mk ((tupleProd (f ∘ Fin.castSucc) σ ^ e₂ * f (Fin.last s) ^ e₁) • m)
      ⟨tupleProd f (appendLast σ) ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩ := by
  dsimp only [mappingConeFromAppend, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [locLocEquiv_mk]
  have hcast : ∀ {a b : R} (h : a = b) (v : N) (k : Nat),
      (locEquivOfEq h.symm N)
        (LocalizedModule.mk v ⟨b ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers b) k⟩) =
      LocalizedModule.mk v ⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩ := by
    rintro a _ rfl v k; rfl
  exact hcast (tupleProd_appendLast f σ) _ _

/-- Degree-`p` inclusion of the mapping cone SES. -/
noncomputable def mappingConeIota {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] :
    ∀ p, (shiftComplex (cechComplex (f ∘ Fin.castSucc)
      (LocalizedModule (Submonoid.powers (f (Fin.last s))) N))).X p →ₗ[R]
      (cechComplex f N).X p
  | 0 => 0
  | p + 1 => by
      classical
      exact
        { toFun := fun c τ =>
            if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
              locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                (mappingConeFromAppend f N p (Classical.choose h) (c (Classical.choose h)))
            else 0
          map_add' := fun c₁ c₂ => by
            funext τ
            change (if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
                locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                  (mappingConeFromAppend f N p (Classical.choose h)
                    (c₁ (Classical.choose h) + c₂ (Classical.choose h)))
              else 0) =
              (if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
                locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                  (mappingConeFromAppend f N p (Classical.choose h) (c₁ (Classical.choose h)))
              else 0) +
              (if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
                locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                  (mappingConeFromAppend f N p (Classical.choose h) (c₂ (Classical.choose h)))
              else 0)
            by_cases h : ∃ σ : OrderedSubset s p, τ = appendLast σ
            · simp only [dif_pos h, map_add]
            · simp only [dif_neg h, add_zero]
          map_smul' := fun r c => by
            funext τ
            change (if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
                locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                  (mappingConeFromAppend f N p (Classical.choose h) (r • c (Classical.choose h)))
              else 0) =
              r • (if h : ∃ σ : OrderedSubset s p, τ = appendLast σ then
                locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N
                  (mappingConeFromAppend f N p (Classical.choose h) (c (Classical.choose h)))
              else 0)
            by_cases h : ∃ σ : OrderedSubset s p, τ = appendLast σ
            · simp only [dif_pos h, map_smul]
            · simp only [dif_neg h, smul_zero] }

lemma mappingConeIota_append {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat)
    (c : CechModule (f ∘ Fin.castSucc) (LocalizedModule (Submonoid.powers (f (Fin.last s))) N) p)
    (σ : OrderedSubset s p) :
    mappingConeIota f N (p + 1) c (appendLast σ) = mappingConeFromAppend f N p σ (c σ) := by
  classical
  change (if h : ∃ σ' : OrderedSubset s p, appendLast σ = appendLast σ' then _ else 0) = _
  rw [dif_pos (⟨σ, rfl⟩ : ∃ σ' : OrderedSubset s p, appendLast σ = appendLast σ')]
  have hc : Classical.choose (⟨σ, rfl⟩ : ∃ σ' : OrderedSubset s p, appendLast σ = appendLast σ') = σ :=
    appendLast_injective (Classical.choose_spec (⟨σ, rfl⟩ : ∃ σ', appendLast σ = appendLast σ')).symm
  exact locEquivOfEq_apply_eq (fun σ' => tupleProd f (appendLast σ')) N
    (fun σ' => mappingConeFromAppend f N p σ' (c σ')) hc _

lemma mappingConeIota_embed {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat)
    (c : CechModule (f ∘ Fin.castSucc) (LocalizedModule (Submonoid.powers (f (Fin.last s))) N) p)
    (σ : OrderedSubset s (p + 1)) :
    mappingConeIota f N (p + 1) c (embedLast σ) = 0 := by
  classical
  change (if h : ∃ σ' : OrderedSubset s p, embedLast σ = appendLast σ' then _ else 0) = 0
  rw [dif_neg]
  rintro ⟨σ', h'⟩
  exact embedLast_ne_appendLast σ σ' h'

lemma mappingConeIota_comm {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat)
    (x : (shiftComplex (cechComplex (f ∘ Fin.castSucc)
      (LocalizedModule (Submonoid.powers (f (Fin.last s))) N))).X p) :
    cechDiff f N p (mappingConeIota f N p x) =
      mappingConeIota f N (p + 1)
        ((shiftComplex (cechComplex (f ∘ Fin.castSucc)
          (LocalizedModule (Submonoid.powers (f (Fin.last s))) N))).d p x) := by
  let f' : Fin s → R := f ∘ Fin.castSucc
  let g : R := f (Fin.last s)
  let Ng := LocalizedModule (Submonoid.powers g) N
  cases p with
  | zero =>
    change cechDiff f N 0 0 = mappingConeIota f N 1 0
    rw [map_zero, map_zero]; rfl
  | succ q =>
    change (cechDiff f N (q + 1) (mappingConeIota f N (q + 1) x) : CechModule f N (q + 2)) =
      mappingConeIota f N (q + 2) (cechDiff f' Ng q x)
    funext τ
    rcases orderedSubset_cases τ with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · rw [mappingConeIota_embed]
      change ∑ j : Fin (q + 2), ((-1 : R) ^ j.1) •
          faceLocMap f N (embedLast σ) j
            (mappingConeIota f N (q + 1) x (faceSubset (embedLast σ) j)) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : mappingConeIota f N (q + 1) x (faceSubset (embedLast σ) j) = 0 := by
        have hface : faceSubset (embedLast σ) j = embedLast (faceSubset σ j) := by
          apply Subtype.ext; funext i; rfl
        have hgen : ∀ {τ₁ τ₂ : OrderedSubset (s + 1) (q + 1)} (h : τ₁ = τ₂),
            mappingConeIota f N (q + 1) x τ₁ =
              locEquivOfEq (congrArg (tupleProd f) h.symm) N (mappingConeIota f N (q + 1) x τ₂) := by
          rintro τ₁ _ rfl; rfl
        exact (hgen hface).trans ((congrArg _ (mappingConeIota_embed f N q x (faceSubset σ j))).trans (map_zero _))
      rw [h0, map_zero, smul_zero]
    · rw [mappingConeIota_append]
      change ∑ j : Fin (q + 2), ((-1 : R) ^ j.1) •
          faceLocMap f N (appendLast σ) j
            (mappingConeIota f N (q + 1) x (faceSubset (appendLast σ) j)) =
        mappingConeFromAppend f N (q + 1) σ (cechDiff f' Ng q x σ)
      rw [Fin.sum_univ_castSucc]
      have hlast0 : mappingConeIota f N (q + 1) x (faceSubset (appendLast σ) (Fin.last (q + 1))) = 0 := by
        have hlast_face : faceSubset (appendLast σ) (Fin.last (q + 1)) = embedLast σ := by
          apply Subtype.ext; funext i
          simp [faceSubset, appendLast, embedLast, Fin.succAbove_last]
        have hgen : ∀ {τ₁ τ₂ : OrderedSubset (s + 1) (q + 1)} (h : τ₁ = τ₂),
            mappingConeIota f N (q + 1) x τ₁ =
              locEquivOfEq (congrArg (tupleProd f) h.symm) N (mappingConeIota f N (q + 1) x τ₂) := by
          rintro τ₁ _ rfl; rfl
        exact (hgen hlast_face).trans ((congrArg _ (mappingConeIota_embed f N q x σ)).trans (map_zero _))
      rw [hlast0, map_zero, smul_zero, add_zero]
      change ∑ i : Fin (q + 1), ((-1 : R) ^ i.1) •
          faceLocMap f N (appendLast σ) i.castSucc
            (mappingConeIota f N (q + 1) x (faceSubset (appendLast σ) i.castSucc)) =
        mappingConeFromAppend f N (q + 1) σ
          (∑ i : Fin (q + 1), ((-1 : R) ^ i.1) • faceLocMap f' Ng σ i (x (faceSubset σ i)))
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hface : faceSubset (appendLast σ) i.castSucc = appendLast (faceSubset σ i) := by
        apply Subtype.ext; funext k
        refine Fin.lastCases ?_ (fun m => ?_) k
        · simp only [faceSubset, appendLast, Function.comp_apply, Fin.snoc_last]
          have hle : i.castSucc ≤ (Fin.last q).castSucc := by
            rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]; omega
          rw [Fin.succAbove_of_le_castSucc i.castSucc (Fin.last q) hle]
          exact Fin.snoc_last _ _
        · simp only [faceSubset, appendLast, Function.comp_apply, Fin.snoc_castSucc]
          have hval : i.castSucc.succAbove m.castSucc = (i.succAbove m).castSucc := by
            apply Fin.ext; simp only [succAbove_val, Fin.val_castSucc]
          rw [hval, Fin.snoc_castSucc]; rfl
      have hι_face : mappingConeIota f N (q + 1) x (faceSubset (appendLast σ) i.castSucc) =
          locEquivOfEq (congrArg (tupleProd f) hface.symm) N
            (mappingConeFromAppend f N q (faceSubset σ i) (x (faceSubset σ i))) := by
        have hgen : ∀ {τ₁ τ₂ : OrderedSubset (s + 1) (q + 1)} (h : τ₁ = τ₂),
            mappingConeIota f N (q + 1) x τ₁ =
              locEquivOfEq (congrArg (tupleProd f) h.symm) N (mappingConeIota f N (q + 1) x τ₂) := by
          rintro τ₁ _ rfl; rfl
        exact (hgen hface).trans (congrArg _ (mappingConeIota_append f N q x (faceSubset σ i)))
      rw [hι_face]
      refine LocalizedModule.induction_on (fun y s₁ => ?_) (x (faceSubset σ i))
      obtain ⟨e₁, he₁⟩ := (Submonoid.mem_powers_iff s₁.1 _).mp s₁.2
      have hs₁ : s₁ = ⟨tupleProd f' (faceSubset σ i) ^ e₁,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e₁⟩ := Subtype.ext he₁.symm
      subst hs₁
      refine LocalizedModule.induction_on (fun m u => ?_) y
      obtain ⟨e₂, he₂⟩ := (Submonoid.mem_powers_iff u.1 g).mp u.2
      have hu : u = ⟨g ^ e₂, Submonoid.pow_mem _ (Submonoid.mem_powers g) e₂⟩ := Subtype.ext he₂.symm
      subst hu
      rw [mappingConeFromAppend_mk, faceLocMap_mk, LocalizedModule.smul'_mk, mappingConeFromAppend_mk]
      have hloc_lhs : faceLocMap f N (appendLast σ) i.castSucc
          (locEquivOfEq (congrArg (tupleProd f) hface.symm) N
            (LocalizedModule.mk ((tupleProd f' (faceSubset σ i) ^ e₂ * g ^ e₁) • m)
              ⟨tupleProd f (appendLast (faceSubset σ i)) ^ (e₁ + e₂),
                Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩)) =
          LocalizedModule.mk
            (f ((appendLast σ).1 i.castSucc) ^ (e₁ + e₂) •
              ((tupleProd f' (faceSubset σ i) ^ e₂ * g ^ e₁) • m))
            ⟨tupleProd f (appendLast σ) ^ (e₁ + e₂),
              Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩ := by
        have haux : ∀ {σ₁ : OrderedSubset (s + 1) (q + 1)} (h : σ₁ = faceSubset (appendLast σ) i.castSucc),
            faceLocMap f N (appendLast σ) i.castSucc
              (locEquivOfEq (congrArg (tupleProd f) h) N
                (LocalizedModule.mk ((tupleProd f' (faceSubset σ i) ^ e₂ * g ^ e₁) • m)
                  ⟨tupleProd f σ₁ ^ (e₁ + e₂), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩)) =
            LocalizedModule.mk
              (f ((appendLast σ).1 i.castSucc) ^ (e₁ + e₂) •
                ((tupleProd f' (faceSubset σ i) ^ e₂ * g ^ e₁) • m))
              ⟨tupleProd f (appendLast σ) ^ (e₁ + e₂),
                Submonoid.pow_mem _ (Submonoid.mem_powers _) (e₁ + e₂)⟩ := by
          rintro _ rfl; exact faceLocMap_mk f N (appendLast σ) i.castSucc _ (e₁ + e₂)
        exact haux hface.symm
      rw [hloc_lhs]
      congr 1
      simp only [smul_smul]
      congr 1
      have hval : f ((appendLast σ).1 i.castSucc) = f' (σ.1 i) := by
        simp [appendLast, f']
      rw [hval, tupleProd_eq_mul_face f' σ i, mul_pow, pow_add]
      ring

/-- Degree-`p` projection of the mapping cone SES. -/
noncomputable def mappingConePi {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] (p : Nat) :
    (cechComplex f N).X p →ₗ[R] (cechComplex (f ∘ Fin.castSucc) N).X p :=
  { toFun := fun c σ => c (embedLast σ)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The mapping cone short exact sequence
`0 → shiftComplex (Č•(f'; N_g)) → Č•(f; N) → Č•(f'; N) → 0`. -/
noncomputable def mappingConeSES {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] :
    CochainSES
      (shiftComplex (cechComplex (f ∘ Fin.castSucc)
        (LocalizedModule (Submonoid.powers (f (Fin.last s))) N)))
      (cechComplex f N)
      (cechComplex (f ∘ Fin.castSucc) N) :=
  { ι := ⟨mappingConeIota f N, mappingConeIota_comm f N⟩
    π := ⟨mappingConePi f N, fun p x => by
      funext τ
      change ∑ j : Fin (p + 1), ((-1 : R) ^ j.1) •
          faceLocMap (f ∘ Fin.castSucc) N τ j (x (embedLast (faceSubset τ j))) =
        ∑ j : Fin (p + 1), ((-1 : R) ^ j.1) •
          faceLocMap f N (embedLast τ) j (x (faceSubset (embedLast τ) j))
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1⟩
    inj := fun p => by
      cases p with
      | zero => intro a b _; exact @Subsingleton.elim PUnit _ a b
      | succ q =>
        intro c₁ c₂ h
        funext σ
        have hσ : mappingConeIota f N (q + 1) c₁ (appendLast σ) =
            mappingConeIota f N (q + 1) c₂ (appendLast σ) := congrFun h (appendLast σ)
        exact (mappingConeFromAppend_bijective f N q σ).1
          ((mappingConeIota_append f N q c₁ σ).symm.trans
            (hσ.trans (mappingConeIota_append f N q c₂ σ)))
    surj := fun p => by
      intro d
      cases p with
      | zero =>
        refine ⟨fun _ => d ⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_⟩
        funext σ
        have hσ : σ = ⟨Fin.elim0, fun a => Fin.elim0 a⟩ := by
          apply Subtype.ext; funext i; exact Fin.elim0 i
        subst hσ; rfl
      | succ q =>
        classical
        let d' : CechModule (f ∘ Fin.castSucc) N (q + 1) := d
        refine ⟨fun τ =>
          if h : ∃ σ : OrderedSubset s (q + 1), τ = embedLast σ then
            locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N (d' (Classical.choose h))
          else 0, ?_⟩
        funext σ
        have hex : ∃ σ' : OrderedSubset s (q + 1), embedLast σ = embedLast σ' := ⟨σ, rfl⟩
        change (if h : ∃ σ' : OrderedSubset s (q + 1), embedLast σ = embedLast σ' then
            locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N (d' (Classical.choose h))
          else 0) = d' σ
        rw [dif_pos hex]
        have hc : Classical.choose hex = σ := embedLast_injective (Classical.choose_spec hex).symm
        exact locEquivOfEq_apply_eq (fun σ' => tupleProd f (embedLast σ')) N d' hc _
    exact := fun p => by
      cases p with
      | zero =>
        ext c
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro hc
          refine ⟨PUnit.unit, ?_⟩
          funext τ
          have hτ : τ = embedLast ⟨Fin.elim0, fun a => Fin.elim0 a⟩ := by
            apply Subtype.ext; funext i; exact Fin.elim0 i
          rw [hτ]
          exact (congrFun hc ⟨Fin.elim0, fun a => Fin.elim0 a⟩).symm
      | succ q =>
        ext c
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨a, rfl⟩
          funext σ; exact mappingConeIota_embed f N q a σ
        · intro hc
          have hinv : ∀ σ : OrderedSubset s q,
              ∃ y, mappingConeFromAppend f N q σ y = c (appendLast σ) :=
            fun σ => (mappingConeFromAppend_bijective f N q σ).2 (c (appendLast σ))
          choose a ha using hinv
          refine ⟨a, ?_⟩
          funext τ
          rcases orderedSubset_cases τ with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
          · exact (mappingConeIota_embed f N q a σ).trans (congrFun hc σ).symm
          · exact (mappingConeIota_append f N q a σ).trans (ha σ) }

/-- When `g • N = 0`, the localized module `N_g` is subsingleton. -/
lemma localizedModule_subsingleton_of_smul_zero (g : R)
    (N : Type v) [AddCommGroup N] [Module R N] (hg : ∀ m : N, g • m = 0) :
    Subsingleton (LocalizedModule (Submonoid.powers g) N) := by
  refine ⟨fun x y => ?_⟩
  refine LocalizedModule.induction_on₂ (fun m₁ m₂ s₁ s₂ => ?_) x y
  rw [LocalizedModule.mk_eq]
  refine ⟨⟨g, Submonoid.mem_powers g⟩, ?_⟩
  simp only [Submonoid.smul_def, smul_comm g, hg, smul_zero]

/-- If `f (Fin.last s)` annihilates `N`, then `Hᵖ(f; N) ≃ₗ[R] Hᵖ(f ∘ Fin.castSucc; N)`. -/
noncomputable def localCohomology_equiv_drop_zero {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N]
    (hg : ∀ m : N, f (Fin.last s) • m = 0) (p : Nat) :
    LocalCohomology f N p ≃ₗ[R] LocalCohomology (f ∘ Fin.castSucc) N p := by
  let E := mappingConeSES f N
  have hNg : Subsingleton (LocalizedModule (Submonoid.powers (f (Fin.last s))) N) :=
    localizedModule_subsingleton_of_smul_zero _ N hg
  have hA_sub : ∀ q, Subsingleton ((shiftComplex (cechComplex (f ∘ Fin.castSucc)
      (LocalizedModule (Submonoid.powers (f (Fin.last s))) N))).H q) := by
    intro q
    cases q with
    | zero => exact shiftComplex_H0_subsingleton _
    | succ r =>
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      congr 1; apply Subtype.ext; funext σ
      refine LocalizedModule.induction_on₂ (fun u₁ u₂ s₁ s₂ => ?_) (a.1 σ) (b.1 σ)
      rw [Subsingleton.elim u₁ u₂]
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul]
      exact Subsingleton.elim _ _
  have hinj : Function.Injective (E.π.onH p) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ LinearMap.range (E.ι.onH p) := E.exact_at_B p ▸ hx
    obtain ⟨a, rfl⟩ := hmem
    rw [Subsingleton.elim a 0, map_zero]
  have hsurj : Function.Surjective (E.π.onH p) := by
    intro y
    have hker : y ∈ LinearMap.ker (E.delta p) := by
      rw [LinearMap.mem_ker]
      exact @Subsingleton.elim _ (hA_sub (p + 1)) _ 0
    rw [← E.exact_at_C p] at hker; exact hker
  exact LinearEquiv.ofBijective (E.π.onH p) ⟨hinj, hsurj⟩

/-- `f : Fin s → R` restricted to `Zᶜ` is a permutable regular sequence on `N`. -/
def IsPermutableRegularOn (N : Type u) [AddCommGroup N] [Module R N]
    {s : Nat} (f : Fin s → R) (Z : Finset (Fin s)) : Prop :=
  (∀ i ∈ Z, ∀ m : N, f i • m = 0) ∧
  (∀ (A : Finset (Fin s)), Disjoint A Z → ∀ j : Fin s, j ∉ A → j ∉ Z →
    Function.Injective (fun (q : N ⧸ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a)))) =>
      f j • q))

/-- Localization at `g` preserves `IsPermutableRegularOn`. -/
lemma isPermutableRegularOn_localized {s : Nat} (f : Fin s → R) (Z : Finset (Fin s))
    (N : Type u) [AddCommGroup N] [Module R N] (g : R)
    (hreg : IsPermutableRegularOn N f Z) :
    IsPermutableRegularOn (LocalizedModule (Submonoid.powers g) N) f Z := by
  refine ⟨fun i hi x => ?_, fun A hdisj j hjA hjZ => ?_⟩
  · refine LocalizedModule.induction_on (fun m u => ?_) x
    rw [LocalizedModule.smul'_mk, hreg.1 i hi m, LocalizedModule.zero_mk]
  · change Function.Injective (LinearMap.lsmul R _ (f j))
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    dsimp only [LinearMap.lsmul_apply] at hq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    -- `f j • x ∈ ⨆ a ∈ A, range (lsmul (f a))`, i.e., `f j • x = ∑ a ∈ A, f a • y_a`
    have hsum : ∃ y : Fin s → LocalizedModule (Submonoid.powers g) N,
        f j • x = ∑ a ∈ A, f a • y a := by
      have hsup : ∀ z ∈ (⨆ a ∈ A, LinearMap.range
            (LinearMap.lsmul R (LocalizedModule (Submonoid.powers g) N) (f a))),
          ∃ y : Fin s → LocalizedModule (Submonoid.powers g) N,
            z = ∑ a ∈ A, f a • y a := by
        intro z hz
        refine Submodule.iSup_induction' (fun a => _) ?_ ?_ ?_ hz
        · intro a z' hz'
          by_cases ha : a ∈ A
          · simp only [iSup_pos ha] at hz'
            obtain ⟨w, rfl⟩ := hz'
            classical
            refine ⟨fun i => if i = a then w else 0, ?_⟩
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba]
            · intro hna; exact (hna ha).elim
          · simp only [iSup_neg ha, Submodule.mem_bot] at hz'
            subst hz'
            exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · intro z₁ z₂ _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          exact ⟨y₁ + y₂, by rw [hy₁, hy₂, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by simp [smul_add]⟩
      exact hsup _ hq
    obtain ⟨y, hy⟩ := hsum
    -- Clear denominators in `x` and all `y a` (`a ∈ A`) simultaneously
    have hx_rep : ∃ (m : N) (e : Nat),
        x = LocalizedModule.mk m ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩ := by
      refine LocalizedModule.induction_on (fun m u => ?_) x
      obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 g).mp u.2
      exact ⟨m, e, by congr 1; exact Subtype.ext he.symm⟩
    obtain ⟨m, em, rfl⟩ := hx_rep
    have hy_rep : ∀ a : Fin s, ∃ (n : N) (e : Nat),
        y a = LocalizedModule.mk n ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩ := by
      intro a
      refine LocalizedModule.induction_on (fun n u => ?_) (y a)
      obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 g).mp u.2
      exact ⟨n, e, by congr 1; exact Subtype.ext he.symm⟩
    choose ny ey hey using hy_rep
    let E : Nat := max em (Finset.univ.sup ey)
    have hE_em : em ≤ E := le_max_left _ _
    have hE_ey : ∀ a : Fin s, ey a ≤ E := fun a =>
      (Finset.le_sup (f := ey) (Finset.mem_univ a)).trans (le_max_right _ _)
    have hmk_lift : ∀ (w : N) (e : Nat) (he : e ≤ E),
        LocalizedModule.mk w ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩ =
        LocalizedModule.mk (g ^ (E - e) • w) ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ := by
      intro w e he
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_smul]
      rw [← pow_add, Nat.add_sub_cancel' he]
    let m' : N := g ^ (E - em) • m
    let ny' : Fin s → N := fun a => g ^ (E - ey a) • ny a
    have hy' : LocalizedModule.mk (f j • m') ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ =
        LocalizedModule.mk (∑ a ∈ A, f a • ny' a) ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ := by
      have h1 : f j • LocalizedModule.mk m ⟨g ^ em, Submonoid.pow_mem _ (Submonoid.mem_powers g) em⟩ =
          LocalizedModule.mk (f j • m') ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ := by
        rw [hmk_lift m em hE_em, LocalizedModule.smul'_mk]
      have h2 : ∑ a ∈ A, f a • y a =
          LocalizedModule.mk (∑ a ∈ A, f a • ny' a) ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ := by
        have hterm : ∀ a ∈ A, f a • y a =
            LocalizedModule.mk (f a • ny' a) ⟨g ^ E, Submonoid.pow_mem _ (Submonoid.mem_powers g) E⟩ := by
          intro a _
          rw [hey a, hmk_lift (ny a) (ey a) (hE_ey a), LocalizedModule.smul'_mk]
        rw [Finset.sum_congr rfl hterm]
        clear hterm hy h1 hdisj hjA hq
        induction A using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ih, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul]
          rw [smul_add, smul_add, mul_smul, mul_smul]
      rw [← h1, ← h2, hy]
    rw [LocalizedModule.mk_eq] at hy'
    obtain ⟨⟨v, hv⟩, hEq⟩ := hy'
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v g).mp hv
    have hEq' : f j • (g ^ (k + E) • m') = ∑ a ∈ A, f a • (g ^ (k + E) • ny' a) := by
      have h0 : g ^ (k + E) • (f j • m') = g ^ (k + E) • ∑ a ∈ A, f a • ny' a := by
        rw [pow_add, mul_smul, mul_smul]
        change g ^ k • (g ^ E • (f j • m')) = g ^ k • (g ^ E • ∑ a ∈ A, f a • ny' a)
        rw [hk]
        simpa [Submonoid.smul_def] using hEq
      rw [smul_comm (f j) (g ^ (k + E)) m', h0, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => smul_comm _ _ _
    have hmem_N : g ^ (k + E) • m' ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) := by
      have h0 : Submodule.Quotient.mk
          (p := ⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) (g ^ (k + E) • m') = 0 := by
        apply hreg.2 A hdisj j hjA hjZ
        dsimp only
        rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hEq']
        refine Submodule.sum_mem _ fun a ha => ?_
        exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨g ^ (k + E) • ny' a, rfl⟩)
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    -- Lift membership in `⨆ a ∈ A` back to `LocalizedModule`
    have hlift_mem : ∀ w ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))),
        LocalizedModule.mk w ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩ ∈
          (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R (LocalizedModule (Submonoid.powers g) N) (f a))) := by
      intro w hw
      refine Submodule.iSup_induction' (fun a => _) ?_ ?_ ?_ hw
      · intro a w' hw'
        by_cases ha : a ∈ A
        · simp only [iSup_pos ha, LinearMap.mem_range] at hw'
          obtain ⟨u, rfl⟩ := hw'
          refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ?_)
          refine ⟨LocalizedModule.mk u ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩, ?_⟩
          exact LocalizedModule.smul'_mk _ _ _
        · simp only [iSup_neg ha, Submodule.mem_bot] at hw'
          subst hw'; rw [LocalizedModule.zero_mk]; exact Submodule.zero_mem _
      · rw [LocalizedModule.zero_mk]; exact Submodule.zero_mem _
      · intro w₁ w₂ _ _ hw₁ hw₂
        have hadd : LocalizedModule.mk (w₁ + w₂)
              ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩ =
            LocalizedModule.mk w₁ ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩ +
            LocalizedModule.mk w₂ ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩ := by
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul, smul_add, smul_smul]
        rw [hadd]; exact Submodule.add_mem _ hw₁ hw₂
    have heq_x : LocalizedModule.mk m ⟨g ^ em, Submonoid.pow_mem _ (Submonoid.mem_powers g) em⟩ =
        LocalizedModule.mk (g ^ (k + E) • m')
          ⟨g ^ (k + 2 * E), Submonoid.pow_mem _ (Submonoid.mem_powers g) (k + 2 * E)⟩ := by
      rw [hmk_lift m em hE_em, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_smul, m']
      congr 1
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [heq_x]
    exact hlift_mem _ hmem_N

/-- Passing to `N / g • N` preserves `IsPermutableRegularOn` on the remaining indices. -/
lemma isPermutableRegularOn_quot {s : Nat} (f : Fin (s + 1) → R) (Z : Finset (Fin (s + 1)))
    (N : Type u) [AddCommGroup N] [Module R N]
    (hlast : Fin.last s ∉ Z)
    (hreg : IsPermutableRegularOn N f Z) :
    IsPermutableRegularOn
      (N ⧸ LinearMap.range (LinearMap.lsmul R N (f (Fin.last s))))
      (f ∘ Fin.castSucc)
      (Z.preimage Fin.castSucc (Fin.castSucc_injective s).injOn) := by
  let Z' := Z.preimage Fin.castSucc (Fin.castSucc_injective s).injOn
  let g := f (Fin.last s)
  let Ng := LinearMap.range (LinearMap.lsmul R N g)
  refine ⟨fun i hi q => ?_, fun A' hdisj j hjA' hjZ' => ?_⟩
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (p := Ng) (f i.castSucc • m) = 0
    rw [hreg.1 i.castSucc (Finset.mem_preimage.mp hi) m]; rfl
  · let A : Finset (Fin (s + 1)) := insert (Fin.last s) (A'.image Fin.castSucc)
    have hdisjA : Disjoint A Z := by
      rw [Finset.disjoint_left]
      intro a ha haZ
      simp only [A, Finset.mem_insert, Finset.mem_image] at ha
      rcases ha with rfl | ⟨i, hiA', rfl⟩
      · exact hlast haZ
      · exact Finset.disjoint_left.mp hdisj hiA' (Finset.mem_preimage.mpr haZ)
    have hjA : j.castSucc ∉ A := by
      simp only [A, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨(Fin.castSucc_lt_last j).ne, fun i hiA' heq => hjA' ?_⟩
      exact Fin.castSucc_injective s heq ▸ hiA'
    have hjZ : j.castSucc ∉ Z := fun h => hjZ' (Finset.mem_preimage.mpr h)
    change Function.Injective (LinearMap.lsmul R _ (f j.castSucc))
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    dsimp only [LinearMap.lsmul_apply] at hq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    -- Show `f j.castSucc • m ∈ ⨆ a ∈ A, range (lsmul (f a))`
    have hmemA : f j.castSucc • m ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) := by
      have hsup : ∀ u ∈ (⨆ a ∈ A', LinearMap.range (LinearMap.lsmul R (N ⧸ Ng) (f a.castSucc))),
          ∀ w : N, Submodule.Quotient.mk w = u →
            w ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) := by
        intro u hu
        refine Submodule.iSup_induction' (fun a => _) ?_ ?_ ?_ hu
        · intro a u' hu' w hw
          by_cases ha : a ∈ A'
          · simp only [iSup_pos ha, LinearMap.mem_range] at hu'
            obtain ⟨y, rfl⟩ := hu'
            obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            have hdiff : w - f a.castSucc • v ∈ Ng := by
              dsimp only [LinearMap.lsmul_apply] at hw
              rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hw,
                Submodule.Quotient.mk_smul, sub_self]
            obtain ⟨t, ht⟩ := hdiff
            have hw_eq : w = g • t + f a.castSucc • v := by
              have : g • t = w - f a.castSucc • v := ht
              rw [this]; abel
            rw [hw_eq]
            refine Submodule.add_mem _ ?_ ?_
            · exact Submodule.mem_iSup_of_mem (Fin.last s)
                (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) ⟨t, rfl⟩)
            · exact Submodule.mem_iSup_of_mem a.castSucc
                (Submodule.mem_iSup_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)) ⟨v, rfl⟩)
          · simp only [iSup_neg ha, Submodule.mem_bot] at hu'
            subst hu'
            have hmemNg : w ∈ Ng := (Submodule.Quotient.mk_eq_zero _).mp hw
            obtain ⟨t, ht⟩ := hmemNg
            rw [← ht]
            exact Submodule.mem_iSup_of_mem (Fin.last s)
              (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) ⟨t, rfl⟩)
        · intro w hw
          have hmemNg : w ∈ Ng := (Submodule.Quotient.mk_eq_zero _).mp hw
          obtain ⟨t, ht⟩ := hmemNg
          rw [← ht]
          exact Submodule.mem_iSup_of_mem (Fin.last s)
            (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) ⟨t, rfl⟩)
        · intro u₁ u₂ _ _ ih₁ ih₂ w hw
          obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
          obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
          have hdiff : w - (w₁ + w₂) ∈ Ng := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
              Submodule.Quotient.mk_add, hw, sub_self]
          obtain ⟨t, ht⟩ := hdiff
          have hw_eq : w = g • t + (w₁ + w₂) := by
            have : g • t = w - (w₁ + w₂) := ht; rw [this]; abel
          rw [hw_eq]
          exact Submodule.add_mem _
            (Submodule.mem_iSup_of_mem (Fin.last s)
              (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) ⟨t, rfl⟩))
            (Submodule.add_mem _ (ih₁ w₁ rfl) (ih₂ w₂ rfl))
      exact hsup _ hq (f j.castSucc • m) (Submodule.Quotient.mk_smul _ _ _)
    have hmA : m ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) := by
      have h0 : Submodule.Quotient.mk (p := ⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) m = 0 := by
        apply hreg.2 A hdisjA j.castSucc hjA hjZ
        dsimp only
        rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hmemA
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    -- Project `hmA` to `N / Ng`
    refine Submodule.iSup_induction' (fun a => _) ?_ ?_ ?_ hmA
    · intro a w hw
      by_cases ha : a ∈ A
      · simp only [iSup_pos ha, LinearMap.mem_range] at hw
        obtain ⟨v, rfl⟩ := hw
        simp only [A, Finset.mem_insert, Finset.mem_image] at ha
        rcases ha with rfl | ⟨i, hiA', rfl⟩
        · have : Submodule.Quotient.mk (p := Ng) (g • v) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
          change Submodule.Quotient.mk (p := Ng) (g • v) ∈ _
          rw [this]; exact Submodule.zero_mem _
        · refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiA' ?_)
          exact ⟨Submodule.Quotient.mk v, (Submodule.Quotient.mk_smul _ _ _).symm⟩
      · simp only [iSup_neg ha, Submodule.mem_bot] at hw
        subst hw; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · intro w₁ w₂ _ _ hw₁ hw₂; rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hw₁ hw₂

/-- Kernel of `localCohomologyMap f (toLocMap g N) p` is `g`-power torsion. -/
lemma localCohomology_toLoc_ker_torsion {s : Nat} (f : Fin s → R)
    (N : Type u) [AddCommGroup N] [Module R N] (g : R) (p : Nat)
    (x : LocalCohomology f N p)
    (hx : localCohomologyMap f (toLocMap g N) p x = 0) :
    ∃ k : Nat, g ^ k • x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨hz', hmk⟩ := localCohomologyMap_mk f (toLocMap g N) p z
  rw [hmk, Submodule.Quotient.mk_eq_zero] at hx
  cases p with
  | zero =>
    rw [cechCoboundary, Submodule.mem_bot] at hx
    have h0 : cechMap f (toLocMap g N) 0 z.1 = 0 := congrArg Subtype.val hx
    -- Finite index set `OrderedSubset s 0` (size 1)
    have hper : ∀ σ : OrderedSubset s 0, ∃ k : Nat, g ^ k • z.1 σ = 0 := by
      intro σ
      have hσ : (LocalizedModule.map (Submonoid.powers (tupleProd f σ)) (toLocMap g N)) (z.1 σ) = 0 :=
        congrFun h0 σ
      revert hσ
      refine LocalizedModule.induction_on (fun m u hσ => ?_) (z.1 σ)
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hσ
      obtain ⟨v, hv⟩ := hσ
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hv
      have hvg : LocalizedModule.mk (v.1 • m) (1 : Submonoid.powers g) = 0 := by
        simpa [toLocMap, LocalizedModule.smul'_mk] using hv
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hvg
      obtain ⟨⟨w, hw⟩, hEq⟩ := hvg
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff w g).mp hw
      refine ⟨k, ?_⟩
      rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨v, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero]
      rw [smul_comm v.1 (g ^ k) m]
      simpa [Submonoid.smul_def, one_smul, hk] using hEq
    choose ks hks using hper
    let K := Finset.univ.sup ks
    refine ⟨K, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, cechCoboundary, Submodule.mem_bot]
    apply Subtype.ext; ext σ
    have hle : ks σ ≤ K := Finset.le_sup (f := ks) (Finset.mem_univ σ)
    have hpow : g ^ K = g ^ (K - ks σ) * g ^ (ks σ) := by rw [← pow_add, Nat.sub_add_cancel hle]
    change g ^ K • z.1 σ = 0
    rw [hpow, mul_smul, hks σ, smul_zero]
  | succ q =>
    rw [cechCoboundary, Submodule.mem_comap] at hx
    obtain ⟨w, hw⟩ := hx
    -- `hw : cechDiff f N_g q w = cechMap f (toLocMap g N) (q + 1) z.1`
    -- Step 1: Clear `g`-denominators in `w` (finite index set `OrderedSubset s q`)
    have hw_rep : ∀ σ : OrderedSubset s q,
        ∃ (e : Nat) (x : LocalizedModule (Submonoid.powers (tupleProd f σ)) N),
          g ^ e • w σ = LocalizedModule.map (Submonoid.powers (tupleProd f σ)) (toLocMap g N) x := by
      intro σ
      refine LocalizedModule.induction_on (fun y u => ?_) (w σ)
      refine LocalizedModule.induction_on (fun m v => ?_) y
      obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff v.1 g).mp v.2
      have hv : v = ⟨g ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers g) e⟩ := Subtype.ext he.symm
      subst hv
      refine ⟨e, LocalizedModule.mk m u, ?_⟩
      rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, LocalizedModule.map_mk]
      congr 1
      change LocalizedModule.mk (g ^ e • m) ⟨g ^ e, _⟩ = LocalizedModule.mk m 1
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul]
    choose ew xw hxw using hw_rep
    let E₁ := Finset.univ.sup ew
    let c : CechModule f N q := fun σ => g ^ (E₁ - ew σ) • xw σ
    have hc : cechMap f (toLocMap g N) q c = g ^ E₁ • w := by
      ext σ
      change ((LocalizedModule.map (Submonoid.powers (tupleProd f σ)) (toLocMap g N)).restrictScalars R)
        (g ^ (E₁ - ew σ) • xw σ) = g ^ E₁ • w σ
      have hle : ew σ ≤ E₁ := Finset.le_sup (f := ew) (Finset.mem_univ σ)
      have hpow : g ^ E₁ = g ^ (E₁ - ew σ) * g ^ (ew σ) := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [map_smul]; change g ^ (E₁ - ew σ) • LocalizedModule.map _ (toLocMap g N) (xw σ) = g ^ E₁ • w σ
      rw [← hxw σ, ← mul_smul, ← hpow]
    -- Step 2: `cechMap f (toLocMap g N) (q + 1) (g ^ E₁ • z.1 - cechDiff f N q c) = 0`
    have hdiff0 : cechMap f (toLocMap g N) (q + 1) (g ^ E₁ • z.1 - cechDiff f N q c) = 0 := by
      rw [map_sub, map_smul, ← cechMap_comm_cechDiff, hc, map_smul]
      have hw' : cechDiff f (LocalizedModule (Submonoid.powers g) N) q w =
          cechMap f (toLocMap g N) (q + 1) z.1 := hw
      rw [hw', sub_self]
    have hper : ∀ τ : OrderedSubset s (q + 1),
        ∃ k : Nat, g ^ k • (g ^ E₁ • z.1 - cechDiff f N q c) τ = 0 := by
      intro τ
      have hτ : (LocalizedModule.map (Submonoid.powers (tupleProd f τ)) (toLocMap g N))
          ((g ^ E₁ • z.1 - cechDiff f N q c) τ) = 0 := congrFun hdiff0 τ
      revert hτ
      refine LocalizedModule.induction_on (fun m u hτ => ?_) ((g ^ E₁ • z.1 - cechDiff f N q c) τ)
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hτ
      obtain ⟨v, hv⟩ := hτ
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hv
      have hvg : LocalizedModule.mk (v.1 • m) (1 : Submonoid.powers g) = 0 := by
        simpa [toLocMap, LocalizedModule.smul'_mk] using hv
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hvg
      obtain ⟨⟨w', hw'⟩, hEq⟩ := hvg
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff w' g).mp hw'
      refine ⟨k, ?_⟩
      rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨v, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero]
      rw [smul_comm v.1 (g ^ k) m]
      simpa [Submonoid.smul_def, one_smul, hk] using hEq
    choose kt hkt using hper
    let E₂ := Finset.univ.sup kt
    refine ⟨E₂ + E₁, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, cechCoboundary, Submodule.mem_comap]
    refine ⟨g ^ E₂ • c, ?_⟩
    change cechDiff f N q (g ^ E₂ • c) = g ^ (E₂ + E₁) • z.1
    rw [map_smul, pow_add, mul_smul]
    symm
    rw [← sub_eq_zero]
    ext τ
    have hle : kt τ ≤ E₂ := Finset.le_sup (f := kt) (Finset.mem_univ τ)
    have hpow : g ^ E₂ = g ^ (E₂ - kt τ) * g ^ (kt τ) := by rw [← pow_add, Nat.sub_add_cancel hle]
    have hsub : (g ^ E₂ • (g ^ E₁ • z.1) - g ^ E₂ • cechDiff f N q c) τ =
        g ^ E₂ • (g ^ E₁ • z.1 - cechDiff f N q c) τ := by
      simp [smul_sub]
    rw [hsub, hpow, mul_smul, hkt τ, smul_zero]; rfl

/-- Extend a Čech `p`-cochain for `f ∘ Fin.castSucc` to `f` by `0` on `appendLast` simplices. -/
noncomputable def extendByZero {s : Nat} (f : Fin (s + 1) → R)
    (N : Type u) [AddCommGroup N] [Module R N] :
    (p : Nat) → CechModule (f ∘ Fin.castSucc) N p → CechModule f N p
  | 0, z0 => fun _ => z0 ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  | q + 1, zq => fun τ => by
      classical
      exact if h : ∃ σ : OrderedSubset s (q + 1), τ = embedLast σ then
        locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N (zq (Classical.choose h))
      else 0

/-- **Unified Mixed Regular-Sequence / Zero-Annihilator Vanishing Theorem**:
If `Z ⊆ Fin s` annihilates `N` and `f` restricted to `Zᶜ` is a permutable regular sequence on `N`,
then `Hᵖ(f; N) = 0` for all `p ≠ s - Z.card`. -/
theorem localCohomology_vanish_mixed :
    ∀ {s : Nat} (f : Fin s → R) (Z : Finset (Fin s))
      (N : Type u) [AddCommGroup N] [Module R N],
      IsPermutableRegularOn N f Z →
      ∀ p : Nat, p ≠ s - Z.card → Subsingleton (LocalCohomology f N p) := by
  intro s
  induction s with
  | zero =>
    intro f Z N _ _ _ p hp
    have hZ0 : Z.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty Z)
    have hp0 : p ≠ 0 := by omega
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    congr 1; apply Subtype.ext; ext σ
    exact Fin.elim0 (σ.1 ⟨0, Nat.pos_of_ne_zero hp0⟩)
  | succ s ih =>
    intro f Z N _ _ hreg p hp
    let f' : Fin s → R := f ∘ Fin.castSucc
    let g : R := f (Fin.last s)
    let Z' : Finset (Fin s) := Z.preimage Fin.castSucc (Fin.castSucc_injective s).injOn
    by_cases hlast : Fin.last s ∈ Z
    · -- Case 1: `g = f (Fin.last s)` annihilates `N`
      have hcard : Z.card = Z'.card + 1 := by
        have hEq : Z = insert (Fin.last s) (Z'.image Fin.castSucc) := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hlast]
          · simp only [Finset.mem_insert, Finset.mem_image, Z', Finset.mem_preimage]
            constructor
            · intro h; right; exact ⟨j, h, rfl⟩
            · rintro (h | ⟨k, hk, heq⟩)
              · exact ((Fin.castSucc_lt_last j).ne h).elim
              · exact Fin.castSucc_injective s heq ▸ hk
        have hnot : Fin.last s ∉ Z'.image Fin.castSucc := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro i _; exact (Fin.castSucc_lt_last i).ne
        rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Fin.castSucc_injective s)]
      have hp' : p ≠ s - Z'.card := by omega
      have hreg' : IsPermutableRegularOn N f' Z' := by
        refine ⟨fun i hi m => hreg.1 i.castSucc (Finset.mem_preimage.mp hi) m, fun A' hdisj j hjA' hjZ' => ?_⟩
        let A := A'.image Fin.castSucc
        have hdisjA : Disjoint A Z := by
          rw [Finset.disjoint_left]; intro a ha haZ
          obtain ⟨i, hiA', rfl⟩ := Finset.mem_image.mp ha
          exact Finset.disjoint_left.mp hdisj hiA' (Finset.mem_preimage.mpr haZ)
        have hjA : j.castSucc ∉ A := by
          simp only [A, Finset.mem_image, not_exists, not_and]
          intro i hiA' heq; exact hjA' (Fin.castSucc_injective s heq ▸ hiA')
        have hjZ : j.castSucc ∉ Z := fun h => hjZ' (Finset.mem_preimage.mpr h)
        have hsub : (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) =
            (⨆ a ∈ A', LinearMap.range (LinearMap.lsmul R N (f' a))) := by
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun a ha => ?_
            obtain ⟨i, hiA', rfl⟩ := Finset.mem_image.mp ha
            exact le_iSup₂ (f := fun b (_ : b ∈ A') => LinearMap.range (LinearMap.lsmul R N (f' b))) i hiA'
          · refine iSup₂_le fun i hiA' => ?_
            exact le_iSup₂ (f := fun a (_ : a ∈ A) => LinearMap.range (LinearMap.lsmul R N (f a)))
              i.castSucc (Finset.mem_image_of_mem Fin.castSucc hiA')
        have hinj := hreg.2 A hdisjA j.castSucc hjA hjZ
        intro q₁ q₂ hq
        let e := Submodule.quotEquivOfEq _ _ hsub
        apply e.symm.injective
        apply hinj
        have hq' := congrArg e.symm hq
        rw [map_smul, map_smul] at hq'
        exact hq'
      have hsub := ih f' Z' N hreg' p hp'
      exact (localCohomology_equiv_drop_zero f N (hreg.1 (Fin.last s) hlast) p).toEquiv.subsingleton
    · -- Case 2: `g = f (Fin.last s)` extends the permutable regular sequence on `N`
      have hcard : Z.card = Z'.card := by
        have hEq : Z = Z'.image Fin.castSucc := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Finset.mem_image, not_exists, not_and, hlast, false_iff]
            intro k _; exact (Fin.castSucc_lt_last k).ne
          · simp only [Finset.mem_image, Z', Finset.mem_preimage]
            constructor
            · intro h; exact ⟨j, h, rfl⟩
            · rintro ⟨k, hk, heq⟩; exact Fin.castSucc_injective s heq ▸ hk
        rw [hEq, Finset.card_image_of_injective _ (Fin.castSucc_injective s)]
      have hZle : Z'.card ≤ s := by
        have := Finset.card_le_univ Z'; simpa using this
      let r : Nat := s - Z'.card
      have hp' : p ≠ r + 1 := by omega
      have hreg' : IsPermutableRegularOn N f' Z' := by
        refine ⟨fun i hi m => hreg.1 i.castSucc (Finset.mem_preimage.mp hi) m, fun A' hdisj j hjA' hjZ' => ?_⟩
        let A := A'.image Fin.castSucc
        have hdisjA : Disjoint A Z := by
          rw [Finset.disjoint_left]; intro a ha haZ
          obtain ⟨i, hiA', rfl⟩ := Finset.mem_image.mp ha
          exact Finset.disjoint_left.mp hdisj hiA' (Finset.mem_preimage.mpr haZ)
        have hjA : j.castSucc ∉ A := by
          simp only [A, Finset.mem_image, not_exists, not_and]
          intro i hiA' heq; exact hjA' (Fin.castSucc_injective s heq ▸ hiA')
        have hjZ : j.castSucc ∉ Z := fun h => hjZ' (Finset.mem_preimage.mpr h)
        have hsub : (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R N (f a))) =
            (⨆ a ∈ A', LinearMap.range (LinearMap.lsmul R N (f' a))) := by
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun a ha => ?_
            obtain ⟨i, hiA', rfl⟩ := Finset.mem_image.mp ha
            exact le_iSup₂ (f := fun b (_ : b ∈ A') => LinearMap.range (LinearMap.lsmul R N (f' b))) i hiA'
          · refine iSup₂_le fun i hiA' => ?_
            exact le_iSup₂ (f := fun a (_ : a ∈ A) => LinearMap.range (LinearMap.lsmul R N (f a)))
              i.castSucc (Finset.mem_image_of_mem Fin.castSucc hiA')
        have hinj := hreg.2 A hdisjA j.castSucc hjA hjZ
        intro q₁ q₂ hq
        let e := Submodule.quotEquivOfEq _ _ hsub
        apply e.symm.injective
        apply hinj
        have hq' := congrArg e.symm hq
        rw [map_smul, map_smul] at hq'
        exact hq'
      have hreg_loc : IsPermutableRegularOn (LocalizedModule (Submonoid.powers g) N) f' Z' :=
        isPermutableRegularOn_localized f' Z' N g hreg'
      have hreg_quot : IsPermutableRegularOn
          (N ⧸ LinearMap.range (LinearMap.lsmul R N g)) f' Z' :=
        isPermutableRegularOn_quot f Z N hlast hreg
      -- Mapping cone LES
      let E := mappingConeSES f N
      by_cases hpr : p = s - Z'.card
      · -- Critical degree `p = s - Z'.card`: show `H^p(f; N) = 0` via injectivity of `loc_g` on `H^p(f'; N)`
        -- First show `H^p(shiftComplex (Č•(f'; N_g))) = 0`
        have hA_zero : Subsingleton ((shiftComplex (cechComplex f' (LocalizedModule (Submonoid.powers g) N))).H p) := by
          cases p with
          | zero => exact shiftComplex_H0_subsingleton _
          | succ q =>
            have hsub := ih f' Z' (LocalizedModule (Submonoid.powers g) N) hreg_loc q (by omega)
            exact @Equiv.subsingleton _ _ (shiftComplex_H_succ _ q).toEquiv hsub
        -- Show `·g` is injective on `N`
        have hg_inj_N : Function.Injective (LinearMap.lsmul R N g) := by
          have h0 := hreg.2 ∅ (Finset.disjoint_empty_left Z) (Fin.last s) (Finset.notMem_empty _) hlast
          have hbot : (⨆ a ∈ (∅ : Finset (Fin (s + 1))), LinearMap.range (LinearMap.lsmul R N (f a))) = ⊥ := by
            simp
          let e := Submodule.quotEquivOfEqBot _ hbot
          intro m₁ m₂ hm
          apply e.symm.injective
          apply h0
          have hm' := congrArg e.symm hm
          simpa [map_smul] using hm'
        -- SES `0 → N →[·g] N → N / gN → 0` induces `H^{p-1}(f'; N/gN) → H^p(f'; N) →[·g] H^p(f'; N)`
        let Ng := LinearMap.range (LinearMap.lsmul R N g)
        let Eg : CochainSES (cechComplex f' N) (cechComplex f' N) (cechComplex f' (N ⧸ Ng)) :=
          { ι := cechCochainMap f' (LinearMap.lsmul R N g)
            π := cechCochainMap f' Ng.mkQ
            inj := fun q => cechMap_injective f' hg_inj_N q
            surj := fun q => cechMap_surjective f' (Submodule.mkQ_surjective Ng) q
            exact := fun q => cechMap_exact f' (Submodule.ker_mkQ Ng).symm q }
        have hg_inj_H : Function.Injective (fun x : LocalCohomology f' N p => g • x) := by
          have heq_map : ∀ x : (cechComplex f' N).H p, Eg.ι.onH p x = g • x := by
            intro x
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            rw [Eg.ι.onH_mk p z]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk (g • z)
            congr 1; apply Subtype.ext; funext σ
            change (LocalizedModule.map _ (LinearMap.lsmul R N g)) (z.1 σ) = g • z.1 σ
            refine LocalizedModule.induction_on (fun m u => ?_) (z.1 σ)
            rw [LocalizedModule.map_mk, LocalizedModule.smul'_mk]; rfl
          change Function.Injective (LinearMap.lsmul R _ g)
          rw [injective_iff_map_eq_zero]
          intro x hx
          dsimp only [LinearMap.lsmul_apply] at hx
          cases p with
          | zero => exact Eg.inj_H0 ((heq_map x).trans (hx.trans (map_zero _).symm))
          | succ q =>
            have hx' : (x : (cechComplex f' N).H (q + 1)) ∈ LinearMap.ker (Eg.ι.onH (q + 1)) :=
              (heq_map x).trans hx
            rw [← Eg.exact_at_A q] at hx'
            obtain ⟨y, hy⟩ := hx'
            have hq_zero := ih f' Z' (N ⧸ Ng) hreg_quot q (by omega)
            exact hy.symm.trans ((congrArg (Eg.delta q) (@Subsingleton.elim _ hq_zero y 0)).trans (map_zero _))
        -- Show `E.delta p` has trivial kernel (since `E.delta p` = `± loc_g` via `shiftComplex_H_succ`)
        have hker_delta : ∀ x : LocalCohomology f' N p, E.delta p x = 0 → x = 0 := by
          intro x hx
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          let b : CechModule f N p := extendByZero f N p z.1
          have hb_π : E.π.f p b = z.1 := by
            cases p with
            | zero =>
              funext σ
              have hσ : σ = ⟨Fin.elim0, fun a => Fin.elim0 a⟩ := by
                apply Subtype.ext; funext i; exact Fin.elim0 i
              subst hσ; rfl
            | succ q =>
              funext σ
              have hex : ∃ σ' : OrderedSubset s (q + 1), embedLast σ = embedLast σ' := ⟨σ, rfl⟩
              change (if h : ∃ σ' : OrderedSubset s (q + 1), embedLast σ = embedLast σ' then
                  locEquivOfEq (congrArg (tupleProd f) (Classical.choose_spec h).symm) N (z.1 (Classical.choose h))
                else 0) = z.1 σ
              rw [dif_pos hex]
              have hc : Classical.choose hex = σ := embedLast_injective (Classical.choose_spec hex).symm
              exact locEquivOfEq_apply_eq (fun σ' => tupleProd f (embedLast σ')) N z.1 hc _
          let a_val : CechModule f' (LocalizedModule (Submonoid.powers g) N) p :=
            ((-1 : R) ^ p) • cechMap f' (toLocMap g N) p z.1
          have ha_Z : a_val ∈ (shiftComplex (cechComplex f' (LocalizedModule (Submonoid.powers g) N))).Z (p + 1) := by
            change cechDiff f' (LocalizedModule (Submonoid.powers g) N) p a_val = 0
            rw [map_smul, cechMap_comm_cechDiff, LinearMap.mem_ker.mp z.2, map_zero, smul_zero]
          have hι_a : E.ι.f (p + 1) a_val = cechDiff f N p b := by
            funext τ
            rcases orderedSubset_cases τ with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
            · have hL : E.ι.f (p + 1) a_val (embedLast σ) = 0 := by
                change (if h : ∃ σ', embedLast σ = appendLast σ' then _ else 0) = 0
                rw [dif_neg]; rintro ⟨σ', h'⟩; exact embedLast_ne_appendLast σ σ' h'
              rw [hL]
              symm
              have hR : cechDiff f N p b (embedLast σ) = cechDiff f' N p (E.π.f p b) σ :=
                (congrFun (E.π.comm p b) σ).symm
              rw [hR, hb_π, LinearMap.mem_ker.mp z.2]; rfl
            · have hL : E.ι.f (p + 1) a_val (appendLast σ) =
                  (locEquivOfEq (tupleProd_appendLast f σ).symm N).toLinearMap
                    (locLocEquiv (tupleProd f' σ) g N (a_val σ)) := by
                change (if h : ∃ σ', appendLast σ = appendLast σ' then _ else 0) = _
                rw [dif_pos ⟨σ, rfl⟩]
                have hc : Classical.choose (⟨σ, rfl⟩ : ∃ σ', appendLast σ = appendLast σ') = σ :=
                  appendLast_injective (Classical.choose_spec (⟨σ, rfl⟩ : ∃ σ', appendLast σ = appendLast σ')).symm
                exact locEquivOfEq_apply_eq (fun σ' => tupleProd f (appendLast σ')) N
                  (fun σ' => (locEquivOfEq (tupleProd_appendLast f σ').symm N).toLinearMap
                    (locLocEquiv (tupleProd f' σ') g N (a_val σ'))) hc _
              rw [hL]
              change _ = ∑ j : Fin (p + 1), ((-1 : R) ^ j.1) •
                faceLocMap f N (appendLast σ) j (b (faceSubset (appendLast σ) j))
              rw [Fin.sum_univ_castSucc]
              have hzero_sum : ∑ i : Fin p, ((-1 : R) ^ i.castSucc.1) •
                  faceLocMap f N (appendLast σ) i.castSucc (b (faceSubset (appendLast σ) i.castSucc)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                cases p with
                | zero => exact Fin.elim0 i
                | succ q =>
                  have hface : faceSubset (appendLast σ) i.castSucc = appendLast (faceSubset σ i) := by
                    apply Subtype.ext; funext k
                    refine Fin.lastCases ?_ (fun m => ?_) k
                    · simp only [faceSubset, appendLast, Function.comp_apply, Fin.snoc_last]
                      have hle : i.castSucc ≤ (Fin.last q).castSucc := by
                        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]; omega
                      rw [Fin.succAbove_of_le_castSucc i.castSucc (Fin.last q) hle]
                      exact Fin.snoc_last _ _
                    · simp only [faceSubset, appendLast, Function.comp_apply, Fin.snoc_castSucc]
                      have hval : i.castSucc.succAbove m.castSucc = (i.succAbove m).castSucc := by
                        apply Fin.ext; simp only [succAbove_val, Fin.val_castSucc]
                      rw [hval, Fin.snoc_castSucc]; rfl
                  have hterm0 : b (faceSubset (appendLast σ) i.castSucc) = 0 := by
                    have hmem : ¬ ∃ σ' : OrderedSubset s (q + 1),
                        faceSubset (appendLast σ) i.castSucc = embedLast σ' := by
                      rintro ⟨σ', h'⟩
                      exact embedLast_ne_appendLast σ' (faceSubset σ i) (h'.symm.trans hface)
                    change (if h : ∃ σ' : OrderedSubset s (q + 1),
                        faceSubset (appendLast σ) i.castSucc = embedLast σ' then _ else 0) = 0
                    rw [dif_neg hmem]
                  rw [hterm0, map_zero, smul_zero]
              rw [hzero_sum, zero_add]
              have hlast_face : faceSubset (appendLast σ) (Fin.last p) = embedLast σ := by
                apply Subtype.ext; funext i
                simp [faceSubset, appendLast, embedLast, Fin.succAbove_last]
              have hb_face : b (faceSubset (appendLast σ) (Fin.last p)) =
                  locEquivOfEq (congrArg (tupleProd f) hlast_face.symm) N (z.1 σ) := by
                have hb_emb : b (embedLast σ) = z.1 σ := congrFun hb_π σ
                have hgen : ∀ {τ₁ τ₂ : OrderedSubset (s + 1) p} (h : τ₁ = τ₂),
                    b τ₁ = locEquivOfEq (congrArg (tupleProd f) h.symm) N (b τ₂) := by
                  rintro τ₁ _ rfl; rfl
                rw [hgen hlast_face, hb_emb]
              rw [hb_face]
              simp only [a_val, Pi.smul_apply, map_smul, Fin.val_last]
              congr 1
              change (locEquivOfEq (tupleProd_appendLast f σ).symm N).toLinearMap
                  (locLocEquiv (tupleProd f' σ) g N
                    (LocalizedModule.map (Submonoid.powers (tupleProd f' σ)) (toLocMap g N) (z.1 σ))) =
                faceLocMap f N (appendLast σ) (Fin.last p)
                  (locEquivOfEq (congrArg (tupleProd f) hlast_face.symm) N (z.1 σ))
              refine LocalizedModule.induction_on (fun m u => ?_) (z.1 σ)
              obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff u.1 _).mp u.2
              have hu : u = ⟨tupleProd f' σ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ :=
                Subtype.ext he.symm
              subst hu
              rw [LocalizedModule.map_mk]
              have hto : toLocMap g N m =
                  LocalizedModule.mk m ⟨g ^ 0, Submonoid.pow_mem _ (Submonoid.mem_powers g) 0⟩ := by
                change LocalizedModule.mk m (1 : Submonoid.powers g) = _
                congr 1; exact Subtype.ext (pow_zero g).symm
              rw [hto, locLocEquiv_mk]
              have hcast : ∀ {a b : R} (h : a = b) (v : N) (k : Nat),
                  (locEquivOfEq h.symm N).toLinearMap
                    (LocalizedModule.mk v ⟨b ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers b) k⟩) =
                  LocalizedModule.mk v ⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩ := by
                rintro a _ rfl v k; rfl
              rw [hcast (tupleProd_appendLast f σ), add_zero, pow_zero, one_mul]
              have haux : ∀ {σ₁ : OrderedSubset (s + 1) p} (h : σ₁ = faceSubset (appendLast σ) (Fin.last p)),
                  faceLocMap f N (appendLast σ) (Fin.last p)
                    (locEquivOfEq (congrArg (tupleProd f) h) N
                      (LocalizedModule.mk m ⟨tupleProd f σ₁ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩)) =
                  LocalizedModule.mk (f ((appendLast σ).1 (Fin.last p)) ^ e • m)
                    ⟨tupleProd f (appendLast σ) ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
                rintro _ rfl; exact faceLocMap_mk f N (appendLast σ) (Fin.last p) m e
              have hR := haux hlast_face.symm
              have hf : f ((appendLast σ).1 (Fin.last p)) = g := by simp [appendLast, g]
              rw [hf] at hR
              exact hR.symm
          have hδ := E.delta_mk p z ⟨a_val, ha_Z⟩ b hb_π hι_a
          have hax : Submodule.Quotient.mk (p := (shiftComplex (cechComplex f' (LocalizedModule (Submonoid.powers g) N))).B (p + 1))
              ⟨a_val, ha_Z⟩ = 0 := by
            have hx0 : E.delta p (Submodule.Quotient.mk z) = 0 := hx
            exact hδ.symm.trans hx0
          have hx' : (shiftComplex_H_succ (cechComplex f' (LocalizedModule (Submonoid.powers g) N)) p)
              (Submodule.Quotient.mk ⟨a_val, ha_Z⟩) = 0 := by
            rw [hax, map_zero]
          have hloc_zero : localCohomologyMap f' (toLocMap g N) p (Submodule.Quotient.mk z) = 0 := by
            obtain ⟨hz', hmk⟩ := localCohomologyMap_mk f' (toLocMap g N) p z
            have hsign : ((-1 : R) ^ p) • localCohomologyMap f' (toLocMap g N) p (Submodule.Quotient.mk z) = 0 := by
              rw [hmk]
              exact hx'
            have hmul := congrArg (fun v => ((-1 : R) ^ p) • v) hsign
            rw [smul_zero, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at hmul
            exact hmul
          obtain ⟨k, hk⟩ := localCohomology_toLoc_ker_torsion f' N g p (Submodule.Quotient.mk z) hloc_zero
          clear hloc_zero hx hx' hax hδ hι_a ha_Z hb_π
          induction k with
          | zero => simpa using hk
          | succ k ihk =>
            apply ihk
            apply hg_inj_H
            dsimp only
            rw [smul_zero, ← mul_smul, ← pow_succ']
            exact hk
        -- Conclude `H^p(f; N) = 0` from `hA_zero` and `hker_delta`
        refine ⟨fun x y => ?_⟩
        suffices h0 : ∀ w : LocalCohomology f N p, w = 0 by rw [h0 x, h0 y]
        intro w
        have hπ0 : E.π.onH p w = 0 := by
          apply hker_delta
          have hmem : E.π.onH p w ∈ LinearMap.ker (E.delta p) := E.exact_at_C p ▸ ⟨w, rfl⟩
          exact hmem
        have hmem : w ∈ LinearMap.range (E.ι.onH p) := E.exact_at_B p ▸ hπ0
        obtain ⟨a, rfl⟩ := hmem
        rw [@Subsingleton.elim _ hA_zero a 0, map_zero]; rfl
      · -- Off-critical degree `p ≠ s - Z'.card` and `p ≠ s - Z'.card + 1`: both flanking terms vanish!
        have hB_zero : Subsingleton (LocalCohomology f' N p) := ih f' Z' N hreg' p hpr
        have hA_zero : Subsingleton ((shiftComplex (cechComplex f' (LocalizedModule (Submonoid.powers g) N))).H p) := by
          cases p with
          | zero => exact shiftComplex_H0_subsingleton _
          | succ q =>
            have hq : q ≠ s - Z'.card := fun h => hp' (by omega)
            have hsub := ih f' Z' (LocalizedModule (Submonoid.powers g) N) hreg_loc q hq
            exact @Equiv.subsingleton _ _ (shiftComplex_H_succ _ q).toEquiv hsub
        refine ⟨fun x y => ?_⟩
        suffices h0 : ∀ w : LocalCohomology f N p, w = 0 by rw [h0 x, h0 y]
        intro w
        have hπ0 : E.π.onH p w = 0 := @Subsingleton.elim _ hB_zero _ 0
        have hmem : w ∈ LinearMap.range (E.ι.onH p) := E.exact_at_B p ▸ hπ0
        obtain ⟨a, rfl⟩ := hmem
        rw [@Subsingleton.elim _ hA_zero a 0, map_zero]; rfl

end MappingCone


/-! ### Section 4: General Permutable Regular Sequence Classification (Part 1) -/

section Part1

variable {R : Type u} [CommRing R]

lemma localCohomology_subsingleton_of_gt {s : Nat} (f : Fin s → R)
    (N : Type v) [AddCommGroup N] [Module R N] {i : Nat} (hi : s < i) :
    Subsingleton (LocalCohomology f N i) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1; apply Subtype.ext; ext σ
  have hle : Fintype.card (Fin i) ≤ Fintype.card (Fin s) :=
    Fintype.card_le_of_injective σ.1 σ.2.injective
  simp only [Fintype.card_fin] at hle
  omega

lemma idealOfSubset_eq_iSup {n : Nat} (x : Fin n → R) (B : Finset (Fin n)) :
    (idealOfSubset x B : Submodule R R) =
      ⨆ b ∈ B, LinearMap.range (LinearMap.lsmul R R (x b)) := by
  refine le_antisymm ?_ ?_
  · rw [idealOfSubset, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨1, mul_one (x b)⟩)
  · refine iSup₂_le fun b hb => ?_
    rintro _ ⟨r, rfl⟩
    exact Ideal.mul_mem_right r _ (Ideal.subset_span ⟨b, hb, rfl⟩)

lemma isPermutableRegularOn_self {n : Nat} (x : Fin n → R)
    (hx : IsPermutableRegularSeq x) (S : Finset (Fin n)) :
    IsPermutableRegularOn R (subsetTuple x S) ∅ := by
  refine ⟨fun i hi => (Finset.notMem_empty i hi).elim, fun A _ j hjA _ => ?_⟩
  let B : Finset (Fin n) := A.image (S.orderEmbOfFin rfl)
  have hjB : S.orderEmbOfFin rfl j ∉ B := by
    simp only [B, Finset.mem_image, not_exists, not_and]
    intro i hiA heq
    exact hjA ((S.orderEmbOfFin rfl).injective heq ▸ hiA)
  have hsub : (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R R (subsetTuple x S a))) =
      (idealOfSubset x B : Submodule R R) := by
    rw [idealOfSubset_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun a ha => ?_
      exact le_iSup₂ (f := fun b (_ : b ∈ B) => LinearMap.range (LinearMap.lsmul R R (x b)))
        (S.orderEmbOfFin rfl a) (Finset.mem_image_of_mem _ ha)
    · refine iSup₂_le fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact le_iSup₂ (f := fun a (_ : a ∈ A) => LinearMap.range (LinearMap.lsmul R R (subsetTuple x S a))) a ha
  let e := Submodule.quotEquivOfEq _ _ hsub
  have hinj := hx B (S.orderEmbOfFin rfl j) hjB
  intro q₁ q₂ hq
  apply e.injective
  apply hinj
  have hq' := congrArg e hq
  rw [map_smul, map_smul] at hq'
  exact hq'

/-- The subset of indices in `Fin S.card` whose image under `S.orderEmbOfFin rfl` lies in `T`. -/
def overlapFinset {n : Nat} (S T : Finset (Fin n)) : Finset (Fin S.card) :=
  Finset.univ.filter (fun i => S.orderEmbOfFin rfl i ∈ T)

lemma overlapFinset_card {n : Nat} (S T : Finset (Fin n)) :
    (overlapFinset S T).card = (S ∩ T).card := by
  refine Finset.card_bij (fun i _ => S.orderEmbOfFin rfl i) ?_ ?_ ?_
  · intro i hi
    simp only [overlapFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_inter.mpr ⟨S.orderEmbOfFin_mem rfl i, hi⟩
  · intro i₁ _ i₂ _ h
    exact (S.orderEmbOfFin rfl).injective h
  · intro a ha
    obtain ⟨haS, haT⟩ := Finset.mem_inter.mp ha
    have hmem : a ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact haS
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, by simp [overlapFinset, haT], rfl⟩

lemma sdiff_card_eq_sub_overlap {n : Nat} (S T : Finset (Fin n)) :
    S.card - (overlapFinset S T).card = (S \ T).card := by
  rw [overlapFinset_card]
  have h := Finset.card_sdiff_add_card_inter S T
  omega

lemma isPermutableRegularOn_quot_ideal {n : Nat} (x : Fin n → R)
    (hx : IsPermutableRegularSeq x) (S T : Finset (Fin n)) :
    IsPermutableRegularOn (R ⧸ idealOfSubset x T) (subsetTuple x S) (overlapFinset S T) := by
  let M := idealOfSubset x T
  let fS := subsetTuple x S
  let Z := overlapFinset S T
  refine ⟨fun i hi q => ?_, fun A hdisj j hjA hjZ => ?_⟩
  · simp only [overlapFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (p := M) (fS i • r) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right r M (Ideal.subset_span ⟨S.orderEmbOfFin rfl i, hi, rfl⟩)
  · let B : Finset (Fin n) := T ∪ A.image (S.orderEmbOfFin rfl)
    have hjT : S.orderEmbOfFin rfl j ∉ T := by
      simpa [Z, overlapFinset] using hjZ
    have hjB : S.orderEmbOfFin rfl j ∉ B := by
      simp only [B, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨hjT, fun i hiA heq => hjA ?_⟩
      exact (S.orderEmbOfFin rfl).injective heq ▸ hiA
    change Function.Injective (LinearMap.lsmul R _ (fS j))
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨q', rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    dsimp only [LinearMap.lsmul_apply] at hq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    have hsup : ∀ u ∈ (⨆ a ∈ A, LinearMap.range (LinearMap.lsmul R (R ⧸ M) (fS a))),
        ∀ w : R, Submodule.Quotient.mk (p := M) w = u → w ∈ idealOfSubset x B := by
      intro u hu
      refine Submodule.iSup_induction' (fun a => _) ?_ ?_ ?_ hu
      · intro a u' hu' w hw
        by_cases ha : a ∈ A
        · simp only [iSup_pos ha, LinearMap.mem_range] at hu'
          obtain ⟨y, rfl⟩ := hu'
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          dsimp only [LinearMap.lsmul_apply] at hw
          have hdiff : w - fS a * v ∈ M := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hw]
            change fS a • Submodule.Quotient.mk (p := M) v -
              Submodule.Quotient.mk (p := M) (fS a • v) = 0
            rw [Submodule.Quotient.mk_smul, sub_self]
          have hM_le : M ≤ idealOfSubset x B :=
            Ideal.span_mono (Set.image_mono (Finset.subset_union_left))
          have hmem1 : w - fS a * v ∈ idealOfSubset x B := hM_le hdiff
          have hmem2 : fS a * v ∈ idealOfSubset x B :=
            Ideal.mul_mem_right v _ (Ideal.subset_span
              ⟨S.orderEmbOfFin rfl a, Finset.mem_union_right T (Finset.mem_image_of_mem _ ha), rfl⟩)
          have hw_eq : w = (w - fS a * v) + fS a * v := by ring
          rw [hw_eq]
          exact (idealOfSubset x B).add_mem hmem1 hmem2
        · simp only [iSup_neg ha, Submodule.mem_bot] at hu'
          subst hu'
          have hM_le : M ≤ idealOfSubset x B :=
            Ideal.span_mono (Set.image_mono (Finset.subset_union_left))
          exact hM_le ((Submodule.Quotient.mk_eq_zero M).mp hw)
      · intro w hw
        have hM_le : M ≤ idealOfSubset x B :=
          Ideal.span_mono (Set.image_mono (Finset.subset_union_left))
        exact hM_le ((Submodule.Quotient.mk_eq_zero M).mp hw)
      · intro u₁ u₂ _ _ ih₁ ih₂ w hw
        obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
        obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
        have hdiff : w - (w₁ + w₂) ∈ M := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
            Submodule.Quotient.mk_add, hw, sub_self]
        have hM_le : M ≤ idealOfSubset x B :=
          Ideal.span_mono (Set.image_mono (Finset.subset_union_left))
        have hw_eq : w = (w - (w₁ + w₂)) + (w₁ + w₂) := by ring
        rw [hw_eq]
        exact (idealOfSubset x B).add_mem (hM_le hdiff)
          ((idealOfSubset x B).add_mem (ih₁ w₁ rfl) (ih₂ w₂ rfl))
    have hmemB : fS j * r ∈ idealOfSubset x B :=
      hsup _ hq (fS j * r) (Submodule.Quotient.mk_smul M (fS j) r)
    have hrB : r ∈ idealOfSubset x B := by
      have h0 : Submodule.Quotient.mk (p := idealOfSubset x B) r = 0 := by
        apply hx B (S.orderEmbOfFin rfl j) hjB
        dsimp only
        rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hmemB
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    -- Project `hrB` to `R / M`
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hrB
    · rintro _ ⟨b, hb, rfl⟩
      rcases Finset.mem_union.mp hb with hbT | hbA
      · have h0 : Submodule.Quotient.mk (p := M) (x b) = 0 :=
          (Submodule.Quotient.mk_eq_zero M).mpr (Ideal.subset_span ⟨b, hbT, rfl⟩)
        rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbA
        refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ?_)
        refine ⟨Submodule.Quotient.mk (p := M) 1, ?_⟩
        change fS a • Submodule.Quotient.mk (p := M) 1 = Submodule.Quotient.mk (p := M) (fS a)
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    · exact Submodule.zero_mem _
    · intro w₁ w₂ _ _ hw₁ hw₂
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hw₁ hw₂
    · intro c w _ hw
      rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ c hw

/-- Uniqueness of the face `j` whose image is `S \ T` inside a `(r + 1)`-tuple `τ`. -/
lemma face_image_eq_sdiff_unique {n : Nat} (S T : Finset (Fin n))
    (τ : OrderedSubset S.card ((S \ T).card + 1))
    {j₁ j₂ : Fin ((S \ T).card + 1)}
    (h₁ : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j₁).1 i)) = S \ T)
    (h₂ : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j₂).1 i)) = S \ T) :
    j₁ = j₂ := by
  by_contra hne
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  have hmem₂ : S.orderEmbOfFin rfl (τ.1 j₁) ∈
      Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j₂).1 i)) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by simp [faceSubset, hk]⟩
  have hmem : S.orderEmbOfFin rfl (τ.1 j₁) ∈ S \ T := by simpa [h₂] using hmem₂
  have hmem₁ : S.orderEmbOfFin rfl (τ.1 j₁) ∈
      Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j₁).1 i)) := by
    simpa [h₁] using hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem₁
  have heq : j₁.succAbove i = j₁ := τ.2.injective ((S.orderEmbOfFin rfl).injective hi)
  exact Fin.succAbove_ne j₁ i heq

/-- If `im(faceSubset τ j) = S \ T`, then `τ j ∈ T`. -/
lemma face_image_eq_sdiff_mem_T {n : Nat} (S T : Finset (Fin n))
    (τ : OrderedSubset S.card ((S \ T).card + 1))
    {j : Fin ((S \ T).card + 1)}
    (hj : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j).1 i)) = S \ T) :
    S.orderEmbOfFin rfl (τ.1 j) ∈ T := by
  by_contra hnotT
  have hmem : S.orderEmbOfFin rfl (τ.1 j) ∈ S \ T :=
    Finset.mem_sdiff.mpr ⟨S.orderEmbOfFin_mem rfl (τ.1 j), hnotT⟩
  have hmem' : S.orderEmbOfFin rfl (τ.1 j) ∈
      Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j).1 i)) := by
    simpa [hj] using hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem'
  exact Fin.succAbove_ne j i (τ.2.injective ((S.orderEmbOfFin rfl).injective hi))

/-- The quotient fundamental cochain is always a Čech `r`-cocycle. -/
lemma quotientFundamentalCochain_mem_cocycle {n : Nat} (x : Fin n → R) (S T : Finset (Fin n)) :
    quotientFundamentalCochain x S T ∈
      cechCocycle (subsetTuple x S) (R ⧸ idealOfSubset x T) (S \ T).card := by
  classical
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  rw [cechCocycle, LinearMap.mem_ker]
  ext τ
  change ∑ j : Fin ((S \ T).card + 1), ((-1 : R) ^ j.1) •
      faceLocMap fS (R ⧸ M) τ j (quotientFundamentalCochain x S T (faceSubset τ j)) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only [quotientFundamentalCochain]
  by_cases hj : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j).1 i)) = S \ T
  · rw [if_pos hj]
    have hmk : LocalizedModule.mk (Ideal.Quotient.mk M (1 : R))
          ⟨tupleProd fS (faceSubset τ j), Submonoid.mem_powers _⟩ =
        LocalizedModule.mk (Ideal.Quotient.mk M (1 : R))
          ⟨tupleProd fS (faceSubset τ j) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      congr 1; exact Subtype.ext (pow_one _).symm
    rw [hmk, faceLocMap_mk, pow_one]
    have hmemT : S.orderEmbOfFin rfl (τ.1 j) ∈ T := face_image_eq_sdiff_mem_T S T τ hj
    have hzero : fS (τ.1 j) • Ideal.Quotient.mk M (1 : R) = 0 := by
      change Submodule.Quotient.mk (p := M) (fS (τ.1 j) * 1) = 0
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      exact Ideal.subset_span ⟨S.orderEmbOfFin rfl (τ.1 j), hmemT, rfl⟩
    rw [hzero, LocalizedModule.zero_mk, smul_zero]
  · rw [if_neg hj, map_zero, smul_zero]

/-- The canonical short exact sequence `0 → Č•(fS; M) → Č•(fS; R) → Č•(fS; R/M) → 0`. -/
noncomputable def idealSES {n : Nat} (x : Fin n → R) (S T : Finset (Fin n)) :
    CochainSES
      (cechComplex (subsetTuple x S) (idealOfSubset x T))
      (cechComplex (subsetTuple x S) R)
      (cechComplex (subsetTuple x S) (R ⧸ idealOfSubset x T)) :=
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  { ι := cechCochainMap fS M.subtype
    π := cechCochainMap fS M.mkQ
    inj := fun p => cechMap_injective fS Subtype.val_injective p
    surj := fun p => cechMap_surjective fS (Submodule.mkQ_surjective M) p
    exact := fun p => cechMap_exact fS (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) p }

/-- Explicit connecting homomorphism computation:
`δ^r([quotientFundamentalCochain]) = [inclExclCochain]`, and `inclExclCochain` is a cocycle. -/
lemma idealSES_delta_quotientFundamental {n : Nat} (x : Fin n → R) (S T : Finset (Fin n)) :
    ∃ (hzQ : quotientFundamentalCochain x S T ∈
        cechCocycle (subsetTuple x S) (R ⧸ idealOfSubset x T) (S \ T).card)
      (hzM : inclExclCochain x S T ∈
        cechCocycle (subsetTuple x S) (idealOfSubset x T) ((S \ T).card + 1)),
      (idealSES x S T).delta (S \ T).card
          (Submodule.Quotient.mk ⟨quotientFundamentalCochain x S T, hzQ⟩) =
        Submodule.Quotient.mk ⟨inclExclCochain x S T, hzM⟩ := by
  classical
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  let r := (S \ T).card
  let E := idealSES x S T
  have hzQ : quotientFundamentalCochain x S T ∈ cechCocycle fS (R ⧸ M) r :=
    quotientFundamentalCochain_mem_cocycle x S T
  let b : CechModule fS R r := fun σ =>
    if Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) = S \ T then
      LocalizedModule.mk (1 : R) ⟨tupleProd fS σ, Submonoid.mem_powers _⟩
    else 0
  have hb_π : E.π.f r b = quotientFundamentalCochain x S T := by
    funext σ
    change (LocalizedModule.map (Submonoid.powers (tupleProd fS σ)) M.mkQ) (b σ) =
      quotientFundamentalCochain x S T σ
    dsimp only [b, quotientFundamentalCochain]
    split_ifs
    · rw [LocalizedModule.map_mk]; rfl
    · exact map_zero _
  have hι_a : E.ι.f (r + 1) (inclExclCochain x S T) = cechDiff fS R r b := by
    funext τ
    change (LocalizedModule.map (Submonoid.powers (tupleProd fS τ)) M.subtype)
        (inclExclCochain x S T τ) =
      ∑ j : Fin (r + 1), ((-1 : R) ^ j.1) • faceLocMap fS R τ j (b (faceSubset τ j))
    dsimp only [inclExclCochain]
    by_cases hex : ∃ j : Fin (r + 1),
        Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j).1 i)) = S \ T ∧
        S.orderEmbOfFin rfl (τ.1 j) ∈ T
    · rw [dif_pos hex]
      set j₀ := Classical.choose hex
      have hj₀ := Classical.choose_spec hex
      rw [Finset.sum_eq_single j₀]
      · dsimp only [b]
        rw [if_pos hj₀.1]
        change ((LocalizedModule.map (Submonoid.powers (tupleProd fS τ)) M.subtype).restrictScalars R)
            (((-1 : R) ^ j₀.1) • LocalizedModule.mk ⟨fS (τ.1 j₀), _⟩ _) = _
        rw [map_smul]
        congr 1
        change (LocalizedModule.map (Submonoid.powers (tupleProd fS τ)) M.subtype)
            (LocalizedModule.mk ⟨fS (τ.1 j₀), _⟩ _) =
          faceLocMap fS R τ j₀ (LocalizedModule.mk (1 : R) _)
        rw [LocalizedModule.map_mk]
        have hmk : LocalizedModule.mk (1 : R) ⟨tupleProd fS (faceSubset τ j₀), Submonoid.mem_powers _⟩ =
            LocalizedModule.mk (1 : R)
              ⟨tupleProd fS (faceSubset τ j₀) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
          congr 1; exact Subtype.ext (pow_one _).symm
        rw [hmk, faceLocMap_mk, pow_one, smul_eq_mul, mul_one]
        congr 1; exact Subtype.ext (pow_one _).symm
      · intro k _ hkne
        dsimp only [b]
        have hnot : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ k).1 i)) ≠ S \ T :=
          fun hk => hkne (face_image_eq_sdiff_unique S T τ hk hj₀.1)
        rw [if_neg hnot, map_zero, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    · rw [dif_neg hex, map_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [b]
      have hnot : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ k).1 i)) ≠ S \ T :=
        fun hk => hex ⟨k, hk, face_image_eq_sdiff_mem_T S T τ hk⟩
      rw [if_neg hnot, map_zero, smul_zero]
  have hzM : inclExclCochain x S T ∈ cechCocycle fS M (r + 1) := by
    rw [cechCocycle, LinearMap.mem_ker]
    have h1 : E.ι.f (r + 2) (cechDiff fS M (r + 1) (inclExclCochain x S T)) = E.ι.f (r + 2) 0 := by
      rw [map_zero]
      exact (E.ι.comm (r + 1) (inclExclCochain x S T)).symm.trans
        ((congrArg (cechDiff fS R (r + 1)) hι_a).trans (cechDiff_comp_cechDiff fS R r b))
    exact E.inj (r + 2) h1
  refine ⟨hzQ, hzM, ?_⟩
  exact E.delta_mk r ⟨quotientFundamentalCochain x S T, hzQ⟩
    ⟨inclExclCochain x S T, hzM⟩ b hb_π hι_a

/-- Transport `LocalCohomology f N p` along a degree equality `p = q`. -/
noncomputable def locCohEquivOfEq {s : Nat} (f : Fin s → R)
    (N : Type u) [AddCommGroup N] [Module R N] {p q : Nat} (h : p = q) :
    LocalCohomology f N p ≃ₗ[R] LocalCohomology f N q := by
  subst h; exact LinearEquiv.refl R _

/-- **Part 1 of `main`**: Complete local cohomology classification for a permutable regular sequence. -/
theorem part1_main (R : Type u) [CommRing R] (n : Nat) (x : Fin n → R)
    (hx : IsPermutableRegularSeq x) (S T : Finset (Fin n)) :
    let fS := subsetTuple x S
    let M := idealOfSubset x T
    let s := S.card
    let r := (S \ T).card
    (S ∩ T = ∅ →
      (∀ i ≠ s, Subsingleton (LocalCohomology fS M i)) ∧
      ∃ (ι : LocalCohomology fS M s →ₗ[R] LocalCohomology fS R s)
        (π : LocalCohomology fS R s →ₗ[R] LocalCohomology fS (R ⧸ M) s),
        (∀ z, ∃ hz, ι (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨cechMap fS M.subtype s z.1, hz⟩) ∧
        (∀ z, ∃ hz, π (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨cechMap fS M.mkQ s z.1, hz⟩) ∧
        Function.Injective ι ∧ Function.Surjective π ∧
        LinearMap.range ι = LinearMap.ker π) ∧
    ((S ∩ T).card = 1 →
      (∀ i ≠ s, Subsingleton (LocalCohomology fS M i)) ∧
      ∃ (δ : LocalCohomology fS (R ⧸ M) r →ₗ[R] LocalCohomology fS M s)
        (ι : LocalCohomology fS M s →ₗ[R] LocalCohomology fS R s),
        (∀ z, ∃ hz, ι (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨cechMap fS M.subtype s z.1, hz⟩) ∧
        Function.Injective δ ∧ Function.Surjective ι ∧
        LinearMap.range δ = LinearMap.ker ι) ∧
    (2 ≤ (S ∩ T).card →
      (∀ i, i ≠ r + 1 → i ≠ s → Subsingleton (LocalCohomology fS M i)) ∧
      (∃ (e₁ : LocalCohomology fS (R ⧸ M) r ≃ₗ[R] LocalCohomology fS M (r + 1))
         (hzQ : quotientFundamentalCochain x S T ∈ cechCocycle fS (R ⧸ M) r)
         (hzM : inclExclCochain x S T ∈ cechCocycle fS M (r + 1)),
        e₁ (Submodule.Quotient.mk ⟨quotientFundamentalCochain x S T, hzQ⟩) =
          Submodule.Quotient.mk ⟨inclExclCochain x S T, hzM⟩) ∧
      (∃ (e₂ : LocalCohomology fS M s ≃ₗ[R] LocalCohomology fS R s),
        ∀ z, ∃ hz, e₂ (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨cechMap fS M.subtype s z.1, hz⟩)) := by
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  let s := S.card
  let r := (S \ T).card
  let E := idealSES x S T
  have hcard : r + (S ∩ T).card = s := Finset.card_sdiff_add_card_inter S T
  have hR_van : ∀ i ≠ s, Subsingleton (LocalCohomology fS R i) := by
    intro i hi
    have h0 := localCohomology_vanish_mixed fS ∅ R (isPermutableRegularOn_self x hx S) i
      (by simpa using hi)
    exact h0
  have hQ_van : ∀ i ≠ r, Subsingleton (LocalCohomology fS (R ⧸ M) i) := by
    intro i hi
    have h0 := localCohomology_vanish_mixed fS (overlapFinset S T) (R ⧸ M)
      (isPermutableRegularOn_quot_ideal x hx S T) i
      (by rw [sdiff_card_eq_sub_overlap]; exact hi)
    exact h0
  -- Helper: if `H^i(R) = 0` and (`i = 0` or `H^{i-1}(R/M) = 0`), then `H^i(M) = 0`
  have hM_van : ∀ i, i ≠ s → (i ≠ r + 1) → Subsingleton (LocalCohomology fS M i) := by
    intro i his hir
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ w : LocalCohomology fS M i, w = 0 by rw [h0 a, h0 b]
    intro w
    have hι0 : E.ι.onH i w = 0 := @Subsingleton.elim _ (hR_van i his) _ 0
    cases i with
    | zero => exact E.inj_H0 (hι0.trans (map_zero _).symm)
    | succ q =>
      have hmem : (w : (cechComplex fS M).H (q + 1)) ∈ LinearMap.range (E.delta q) :=
        (E.exact_at_A q).symm ▸ hι0
      obtain ⟨y, hy⟩ := hmem
      have hq : q ≠ r := fun h => hir (by omega)
      exact hy.symm.trans ((congrArg (E.delta q) (@Subsingleton.elim _ (hQ_van q hq) y 0)).trans (map_zero _))
  refine ⟨?_, ?_, ?_⟩
  · -- (1a) `S ∩ T = ∅` (`r = s`)
    intro hST
    have hrs : r = s := by
      have : (S ∩ T).card = 0 := by rw [hST]; exact Finset.card_empty
      omega
    refine ⟨fun i hi => ?_, E.ι.onH s, E.π.onH s,
      fun z => ⟨_, E.ι.onH_mk s z⟩,
      fun z => ⟨_, E.π.onH_mk s z⟩, ?_, ?_, E.exact_at_B s⟩
    · by_cases hgt : s < i
      · exact localCohomology_subsingleton_of_gt fS M hgt
      · exact hM_van i hi (by omega)
    · have hinj_gen : ∀ p, (∀ q, p = q + 1 → Subsingleton (LocalCohomology fS (R ⧸ M) q)) →
          Function.Injective (E.ι.onH p) := by
        intro p hp
        cases p with
        | zero => exact E.inj_H0
        | succ q =>
          rw [injective_iff_map_eq_zero]
          intro w hw
          have hmem : w ∈ LinearMap.range (E.delta q) := (E.exact_at_A q).symm ▸ hw
          obtain ⟨y, hy⟩ := hmem
          exact hy.symm.trans ((congrArg (E.delta q) (@Subsingleton.elim _ (hp q rfl) y 0)).trans (map_zero _))
      exact hinj_gen s (fun q hq => hQ_van q (by omega))
    · intro y
      have hker : (y : (cechComplex fS (R ⧸ M)).H s) ∈ LinearMap.ker (E.delta s) :=
        @Subsingleton.elim _ (localCohomology_subsingleton_of_gt fS M (Nat.lt_succ_self s)) _ 0
      rw [← E.exact_at_C s] at hker
      exact hker
  · -- (1b) `(S ∩ T).card = 1` (`r + 1 = s`)
    intro hST
    have hrs : r + 1 = s := by omega
    let eEq : LocalCohomology fS M (r + 1) ≃ₗ[R] LocalCohomology fS M s :=
      locCohEquivOfEq fS M hrs
    refine ⟨fun i hi => ?_, eEq.toLinearMap.comp (E.delta r), E.ι.onH s,
      fun z => ⟨_, E.ι.onH_mk s z⟩, ?_, ?_, ?_⟩
    · by_cases hgt : s < i
      · exact localCohomology_subsingleton_of_gt fS M hgt
      · exact hM_van i hi (by omega)
    · refine eEq.injective.comp ?_
      change Function.Injective (E.delta r)
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hmem : y ∈ LinearMap.range (E.π.onH r) := (E.exact_at_C r).symm ▸ hy
      obtain ⟨z, hz⟩ := hmem
      exact hz.symm.trans ((congrArg (E.π.onH r) (@Subsingleton.elim _ (hR_van r (by omega)) z 0)).trans (map_zero _))
    · intro z
      have hker : (z : (cechComplex fS R).H s) ∈ LinearMap.ker (E.π.onH s) :=
        @Subsingleton.elim _ (hQ_van s (by omega)) _ 0
      rw [← E.exact_at_B s] at hker
      exact hker
    · have hrange : ∀ {p q : Nat} (h : p + 1 = q),
          LinearMap.range ((locCohEquivOfEq fS M h).toLinearMap.comp (E.delta p)) =
            LinearMap.ker (E.ι.onH q) := by
        rintro p _ rfl
        change LinearMap.range (LinearMap.id.comp (E.delta p)) = LinearMap.ker (E.ι.onH (p + 1))
        rw [LinearMap.id_comp]
        exact E.exact_at_A p
      exact hrange hrs
  · -- (1c) `2 ≤ (S ∩ T).card` (`r + 1 < s`)
    intro hST
    refine ⟨fun i hir his => hM_van i his hir, ?_, ?_⟩
    · have hδ_inj : Function.Injective (E.delta r) := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have hmem : y ∈ LinearMap.range (E.π.onH r) := (E.exact_at_C r).symm ▸ hy
        obtain ⟨z, hz⟩ := hmem
        exact hz.symm.trans ((congrArg (E.π.onH r) (@Subsingleton.elim _ (hR_van r (by omega)) z 0)).trans (map_zero _))
      have hδ_surj : Function.Surjective (E.delta r) := by
        intro w
        have hker : (w : (cechComplex fS M).H (r + 1)) ∈ LinearMap.ker (E.ι.onH (r + 1)) :=
          @Subsingleton.elim _ (hR_van (r + 1) (by omega)) _ 0
        rw [← E.exact_at_A r] at hker
        exact hker
      obtain ⟨hzQ, hzM, hδ_eq⟩ := idealSES_delta_quotientFundamental x S T
      exact ⟨LinearEquiv.ofBijective (E.delta r) ⟨hδ_inj, hδ_surj⟩, hzQ, hzM, hδ_eq⟩
    · have hι_inj : Function.Injective (E.ι.onH s) := by
        have hinj_gen : ∀ p, (∀ q, p = q + 1 → Subsingleton (LocalCohomology fS (R ⧸ M) q)) →
            Function.Injective (E.ι.onH p) := by
          intro p hp
          cases p with
          | zero => exact E.inj_H0
          | succ q =>
            rw [injective_iff_map_eq_zero]
            intro w hw
            have hmem : w ∈ LinearMap.range (E.delta q) := (E.exact_at_A q).symm ▸ hw
            obtain ⟨y, hy⟩ := hmem
            exact hy.symm.trans ((congrArg (E.delta q) (@Subsingleton.elim _ (hp q rfl) y 0)).trans (map_zero _))
        exact hinj_gen s (fun q hq => hQ_van q (by omega))
      have hι_surj : Function.Surjective (E.ι.onH s) := by
        intro z
        have hker : (z : (cechComplex fS R).H s) ∈ LinearMap.ker (E.π.onH s) :=
          @Subsingleton.elim _ (hQ_van s (by omega)) _ 0
        rw [← E.exact_at_B s] at hker
        exact hker
      exact ⟨LinearEquiv.ofBijective (E.ι.onH s) ⟨hι_inj, hι_surj⟩, fun z => ⟨_, E.ι.onH_mk s z⟩⟩

end Part1

/-! ### Section 5: Affine space `𝔸ⁿ`, partial derivatives on local cohomology, and `D`-module cyclicity -/

section Part2

/-- Membership in `idealOfSubset MvPolynomial.X A` is equivalent to every monomial in the support
having positive degree in some variable `a ∈ A`. -/
lemma mem_idealOfSubset_X_iff {k : Type u} [Field k] {n : Nat}
    (A : Finset (Fin n)) (p : MvPolynomial (Fin n) k) :
    p ∈ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) A ↔
      ∀ d ∈ p.support, ∃ a ∈ A, 0 < d a := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro g ⟨a, ha, rfl⟩ d hd
      have hne : MvPolynomial.coeff d (MvPolynomial.X a : MvPolynomial (Fin n) k) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hd
      have hdeq : d = Finsupp.single a 1 := by
        by_contra hne'
        apply hne
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne')]
      subst hdeq
      exact ⟨a, ha, by simp⟩
    · intro d hd; simp at hd
    · intro p₁ p₂ _ _ hp₁ hp₂ d hd
      have hmem := MvPolynomial.support_add hd
      rcases Finset.mem_union.mp hmem with hd₁ | hd₂
      · exact hp₁ d hd₁
      · exact hp₂ d hd₂
    · intro c q _ hq d hd
      have hne : MvPolynomial.coeff d (c * q) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨⟨x, y⟩, hxy, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hy : y ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
      obtain ⟨a, ha, hya⟩ := hq y hy
      have hadd : x + y = d := Finset.mem_antidiagonal.mp hxy
      refine ⟨a, ha, ?_⟩
      have : d a = x a + y a := by rw [← hadd, Finsupp.add_apply]
      omega
  · intro h
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ fun d hd => ?_
    obtain ⟨a, ha, hda⟩ := h d hd
    have hle : Finsupp.single a 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt hda)
    have hsplit : Finsupp.single a 1 + (d - Finsupp.single a 1) = d := add_tsub_cancel_of_le hle
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.X a * MvPolynomial.monomial (d - Finsupp.single a 1) (MvPolynomial.coeff d p) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hsplit]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)

/-- The coordinate variables `X 0, ..., X (n-1)` form a permutable regular sequence in `k[X₀, ..., Xₙ₋₁]`. -/
lemma isPermutableRegularSeq_mvPolynomial_X {k : Type u} [Field k] (n : Nat) :
    IsPermutableRegularSeq (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) := by
  intro A j hj
  let M := idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) A
  change Function.Injective (LinearMap.lsmul (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ M) (MvPolynomial.X j))
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective M q
  change Submodule.Quotient.mk (p := M) (MvPolynomial.X j * p) = 0 at hq
  rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
  rw [mem_idealOfSubset_X_iff] at hq ⊢
  intro d hd
  have hmem : Finsupp.single j 1 + d ∈ (MvPolynomial.X j * p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨a, ha, hpos⟩ := hq _ hmem
  have hne : a ≠ j := fun h => hj (h ▸ ha)
  have h0 : (Finsupp.single j (1 : Nat)) a = 0 := Finsupp.single_eq_of_ne hne
  refine ⟨a, ha, ?_⟩
  have : (Finsupp.single j (1 : Nat) + d) a = 0 + d a := by rw [Finsupp.add_apply, h0]
  omega

/-- For `i ∉ T`, the partial derivative `∂ᵢ` preserves `idealOfSubset X T`. -/
lemma pderiv_mem_idealOfSubset_X {k : Type u} [Field k] {n : Nat}
    (T : Finset (Fin n)) {i : Fin n} (hi : i ∉ T)
    (m : MvPolynomial (Fin n) k)
    (hm : m ∈ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T) :
    MvPolynomial.pderiv i m ∈ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T := by
  rw [mem_idealOfSubset_X_iff] at hm ⊢
  intro d hd
  have hne : MvPolynomial.coeff d (MvPolynomial.pderiv i m) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  have hmem : d + Finsupp.single i 1 ∈ m.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  obtain ⟨a, ha, hpos⟩ := hm _ hmem
  have hnea : a ≠ i := fun h => hi (h ▸ ha)
  have h0 : (Finsupp.single i (1 : Nat)) a = 0 := Finsupp.single_eq_of_ne hnea
  refine ⟨a, ha, ?_⟩
  have : (d + Finsupp.single i (1 : Nat)) a = d a + 0 := by rw [Finsupp.add_apply, h0]
  omega

/-- Power rule identity `∂ᵢ(aᵉ) · a = e · aᵉ · ∂ᵢ(a)`. -/
lemma pderiv_pow_mul {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k) (e : Nat) :
    MvPolynomial.pderiv i (a ^ e) * a = (e : MvPolynomial (Fin n) k) * a ^ e * MvPolynomial.pderiv i a := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    calc (a ^ e * MvPolynomial.pderiv i a + a * MvPolynomial.pderiv i (a ^ e)) * a
        = a ^ e * a * MvPolynomial.pderiv i a + a * (MvPolynomial.pderiv i (a ^ e) * a) := by ring
      _ = a ^ e * a * MvPolynomial.pderiv i a +
          a * ((e : MvPolynomial (Fin n) k) * a ^ e * MvPolynomial.pderiv i a) := by rw [ih]
      _ = ((e : MvPolynomial (Fin n) k) + 1) * (a ^ e * a) * MvPolynomial.pderiv i a := by ring

/-- Well-definedness of the quotient-rule lift `pderivLocGen`. -/
lemma pderivLocGen_wd {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (p p' : P × Submonoid.powers a) (h : p ≈ p') :
    LocalizedModule.mk (p.2.1 • dP p.1 - MvPolynomial.pderiv i p.2.1 • p.1) (p.2 * p.2) =
      LocalizedModule.mk (p'.2.1 • dP p'.1 - MvPolynomial.pderiv i p'.2.1 • p'.1) (p'.2 * p'.2) := by
  rcases p with ⟨m, s⟩
  rcases p' with ⟨m', s'⟩
  rcases h with ⟨u, hu⟩
  change u.1 • s'.1 • m = u.1 • s.1 • m' at hu
  have hu' : (u.1 * s'.1) • m = (u.1 * s.1) • m' := by simpa [mul_smul] using hu
  rw [LocalizedModule.mk_eq]
  refine ⟨u * u, ?_⟩
  change (u.1 * u.1) • (s'.1 * s'.1) • (s.1 • dP m - MvPolynomial.pderiv i s.1 • m) =
    (u.1 * u.1) • (s.1 * s.1) • (s'.1 • dP m' - MvPolynomial.pderiv i s'.1 • m')
  have h1 : (u.1 * s.1 * s'.1) • dP ((u.1 * s'.1) • m) =
      (u.1 * s.1 * s'.1) • dP ((u.1 * s.1) • m') := congrArg ((u.1 * s.1 * s'.1) • ·) (congrArg dP hu')
  rw [hLeib, hLeib, Derivation.leibniz, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
  have hU : (s.1 * s'.1 * MvPolynomial.pderiv i u.1) • ((u.1 * s'.1) • m) =
      (s.1 * s'.1 * MvPolynomial.pderiv i u.1) • ((u.1 * s.1) • m') :=
    congrArg ((s.1 * s'.1 * MvPolynomial.pderiv i u.1) • ·) hu'
  have hS' : (u.1 * s.1 * MvPolynomial.pderiv i s'.1) • ((u.1 * s'.1) • m) =
      (u.1 * s.1 * MvPolynomial.pderiv i s'.1) • ((u.1 * s.1) • m') :=
    congrArg ((u.1 * s.1 * MvPolynomial.pderiv i s'.1) • ·) hu'
  have hS : (u.1 * s'.1 * MvPolynomial.pderiv i s.1) • ((u.1 * s'.1) • m) =
      (u.1 * s'.1 * MvPolynomial.pderiv i s.1) • ((u.1 * s.1) • m') :=
    congrArg ((u.1 * s'.1 * MvPolynomial.pderiv i s.1) • ·) hu'
  simp only [add_smul, smul_add, smul_sub, ← mul_smul] at h1 hU hS' hS ⊢
  have hL1 : (u.1 * s.1 * s'.1 * (u.1 * MvPolynomial.pderiv i s'.1)) • m =
      (u.1 * s.1 * MvPolynomial.pderiv i s'.1 * (u.1 * s'.1)) • m := by congr 1; ring
  have hL2 : (u.1 * s.1 * s'.1 * (s'.1 * MvPolynomial.pderiv i u.1)) • m =
      (s.1 * s'.1 * MvPolynomial.pderiv i u.1 * (u.1 * s'.1)) • m := by congr 1; ring
  have hR1 : (u.1 * s.1 * s'.1 * (u.1 * MvPolynomial.pderiv i s.1)) • m' =
      (u.1 * s'.1 * MvPolynomial.pderiv i s.1 * (u.1 * s.1)) • m' := by congr 1; ring
  have hR2 : (u.1 * s.1 * s'.1 * (s.1 * MvPolynomial.pderiv i u.1)) • m' =
      (s.1 * s'.1 * MvPolynomial.pderiv i u.1 * (u.1 * s.1)) • m' := by congr 1; ring
  rw [hL1, hL2, hR1, hR2, hU, hS', ← hS] at h1
  have h1' : (u.1 * s.1 * s'.1 * (u.1 * s'.1)) • dP m +
      (u.1 * s.1 * MvPolynomial.pderiv i s'.1 * (u.1 * s.1)) • m' =
      (u.1 * s.1 * s'.1 * (u.1 * s.1)) • dP m' +
      (u.1 * s'.1 * MvPolynomial.pderiv i s.1 * (u.1 * s'.1)) • m := by
    have h0 := sub_eq_zero.mpr h1
    rw [← sub_eq_zero, ← h0]
    abel
  have hsub := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h1')
  have hc1 : u.1 * u.1 * (s'.1 * s'.1 * s.1) = u.1 * s.1 * s'.1 * (u.1 * s'.1) := by ring
  have hc2 : u.1 * u.1 * (s'.1 * s'.1 * MvPolynomial.pderiv i s.1) =
      u.1 * s'.1 * MvPolynomial.pderiv i s.1 * (u.1 * s'.1) := by ring
  have hc3 : u.1 * u.1 * (s.1 * s.1 * s'.1) = u.1 * s.1 * s'.1 * (u.1 * s.1) := by ring
  have hc4 : u.1 * u.1 * (s.1 * s.1 * MvPolynomial.pderiv i s'.1) =
      u.1 * s.1 * MvPolynomial.pderiv i s'.1 * (u.1 * s.1) := by ring
  rw [hc1, hc2, hc3, hc4]
  exact hsub

/-- Generic quotient-rule lift of a `∂ᵢ`-Leibniz derivation `dP : P →ₗ[k] P` to
`LocalizedModule (Submonoid.powers a) P`. -/
noncomputable def pderivLocGen {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m) :
    LocalizedModule (Submonoid.powers a) P →ₗ[k] LocalizedModule (Submonoid.powers a) P where
  toFun := fun x => LocalizedModule.liftOn x
    (fun p => LocalizedModule.mk (p.2.1 • dP p.1 - MvPolynomial.pderiv i p.2.1 • p.1) (p.2 * p.2))
    (pderivLocGen_wd i a dP hLeib)
  map_add' := fun x y => by
    refine LocalizedModule.induction_on₂ (fun m₁ m₂ s₁ s₂ => ?_) x y
    rw [LocalizedModule.mk_add_mk]
    change LocalizedModule.mk ((s₁.1 * s₂.1) • dP (s₂.1 • m₁ + s₁.1 • m₂) -
        MvPolynomial.pderiv i (s₁.1 * s₂.1) • (s₂.1 • m₁ + s₁.1 • m₂)) ((s₁ * s₂) * (s₁ * s₂)) =
      LocalizedModule.mk (s₁.1 • dP m₁ - MvPolynomial.pderiv i s₁.1 • m₁) (s₁ * s₁) +
      LocalizedModule.mk (s₂.1 • dP m₂ - MvPolynomial.pderiv i s₂.1 • m₂) (s₂ * s₂)
    rw [LocalizedModule.mk_add_mk, map_add, hLeib, hLeib, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1
    · change (s₁.1 * s₂.1) • (MvPolynomial.pderiv i s₂.1 • m₁ + s₂.1 • dP m₁ +
          (MvPolynomial.pderiv i s₁.1 • m₂ + s₁.1 • dP m₂)) -
          (s₁.1 * MvPolynomial.pderiv i s₂.1 + s₂.1 * MvPolynomial.pderiv i s₁.1) • (s₂.1 • m₁ + s₁.1 • m₂) =
        (s₂.1 * s₂.1) • (s₁.1 • dP m₁ - MvPolynomial.pderiv i s₁.1 • m₁) +
        (s₁.1 * s₁.1) • (s₂.1 • dP m₂ - MvPolynomial.pderiv i s₂.1 • m₂)
      simp only [smul_add, smul_sub, add_mul, add_smul, ← mul_smul]
      have hA : s₁.1 * s₂.1 * MvPolynomial.pderiv i s₂.1 = s₁.1 * MvPolynomial.pderiv i s₂.1 * s₂.1 := by ring
      have hB : s₁.1 * s₂.1 * MvPolynomial.pderiv i s₁.1 = s₂.1 * MvPolynomial.pderiv i s₁.1 * s₁.1 := by ring
      have hC : s₁.1 * s₂.1 * s₂.1 = s₂.1 * s₂.1 * s₁.1 := by ring
      have hD : s₁.1 * s₂.1 * s₁.1 = s₁.1 * s₁.1 * s₂.1 := by ring
      have hE : s₂.1 * MvPolynomial.pderiv i s₁.1 * s₂.1 = s₂.1 * s₂.1 * MvPolynomial.pderiv i s₁.1 := by ring
      have hF : s₁.1 * MvPolynomial.pderiv i s₂.1 * s₁.1 = s₁.1 * s₁.1 * MvPolynomial.pderiv i s₂.1 := by ring
      rw [hA, hB, hC, hD, hE, hF]
      abel
    · exact Subtype.ext (by change (s₁.1 * s₂.1) * (s₁.1 * s₂.1) = (s₁.1 * s₁.1) * (s₂.1 * s₂.1); ring)
  map_smul' := fun c x => by
    refine LocalizedModule.induction_on (fun m s => ?_) x
    rw [LocalizedModule.smul'_mk (R₀ := k), RingHom.id_apply]
    change LocalizedModule.mk (s.1 • dP (c • m) - MvPolynomial.pderiv i s.1 • (c • m)) (s * s) =
      c • LocalizedModule.mk (s.1 • dP m - MvPolynomial.pderiv i s.1 • m) (s * s)
    rw [LocalizedModule.smul'_mk (R₀ := k), map_smul, smul_sub]
    have hc : ∀ (r : MvPolynomial (Fin n) k) (y : P), r • (c • y) = c • (r • y) := fun r y => by
      rw [← algebraMap_smul (MvPolynomial (Fin n) k) c y,
        ← algebraMap_smul (MvPolynomial (Fin n) k) c (r • y), ← mul_smul, ← mul_smul, mul_comm]
    rw [hc, hc]

lemma pderivLocGen_mk {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (m : P) (s : Submonoid.powers a) :
    pderivLocGen i a dP hLeib (LocalizedModule.mk m s) =
      LocalizedModule.mk (s.1 • dP m - MvPolynomial.pderiv i s.1 • m) (s * s) := rfl

lemma pderivLocGen_mk_pow {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (m : P) (e : Nat) :
    pderivLocGen i a dP hLeib
        (LocalizedModule.mk m ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers a) e⟩) =
      LocalizedModule.mk
        (a • dP m - ((e : MvPolynomial (Fin n) k) * MvPolynomial.pderiv i a) • m)
        ⟨a ^ (e + 1), Submonoid.pow_mem _ (Submonoid.mem_powers a) (e + 1)⟩ := by
  rw [pderivLocGen_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  change (1 : MvPolynomial (Fin n) k) • a ^ (e + 1) • (a ^ e • dP m - MvPolynomial.pderiv i (a ^ e) • m) =
    (1 : MvPolynomial (Fin n) k) • (a ^ e * a ^ e) •
      (a • dP m - ((e : MvPolynomial (Fin n) k) * MvPolynomial.pderiv i a) • m)
  rw [one_smul, one_smul]
  simp only [smul_sub, ← mul_smul]
  congr 1
  · congr 1; ring
  · congr 1
    calc a ^ (e + 1) * MvPolynomial.pderiv i (a ^ e)
        = a ^ e * (MvPolynomial.pderiv i (a ^ e) * a) := by ring
      _ = a ^ e * ((e : MvPolynomial (Fin n) k) * a ^ e * MvPolynomial.pderiv i a) := by
          rw [pderiv_pow_mul]
      _ = a ^ e * a ^ e * ((e : MvPolynomial (Fin n) k) * MvPolynomial.pderiv i a) := by ring

/-- `pderivLocGen` commutes with `faceLocMap`. -/
lemma pderivLocGen_comm_faceLocMap {k : Type u} [Field k] {n s p : Nat}
    (f : Fin s → MvPolynomial (Fin n) k) (i : Fin n)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (τ : OrderedSubset s (p + 1)) (j : Fin (p + 1))
    (x : LocalizedModule (Submonoid.powers (tupleProd f (faceSubset τ j))) P) :
    pderivLocGen i (tupleProd f τ) dP hLeib (faceLocMap f P τ j x) =
      faceLocMap f P τ j (pderivLocGen i (tupleProd f (faceSubset τ j)) dP hLeib x) := by
  refine LocalizedModule.induction_on (fun m u => ?_) x
  obtain ⟨e, he⟩ := u.2
  have hu : u = ⟨tupleProd f (faceSubset τ j) ^ e,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := Subtype.ext he.symm
  subst hu
  rw [faceLocMap_mk, pderivLocGen_mk, pderivLocGen_mk]
  have hpow : (⟨tupleProd f (faceSubset τ j) ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ :
        Submonoid.powers (tupleProd f (faceSubset τ j))) *
      ⟨tupleProd f (faceSubset τ j) ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ =
      ⟨tupleProd f (faceSubset τ j) ^ (2 * e), Submonoid.pow_mem _ (Submonoid.mem_powers _) (2 * e)⟩ := by
    apply Subtype.ext
    change tupleProd f (faceSubset τ j) ^ e * tupleProd f (faceSubset τ j) ^ e =
      tupleProd f (faceSubset τ j) ^ (2 * e)
    rw [← pow_add, two_mul]
  rw [hpow, faceLocMap_mk]
  have hpow2 : (⟨tupleProd f τ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ :
        Submonoid.powers (tupleProd f τ)) *
      ⟨tupleProd f τ ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ =
      ⟨tupleProd f τ ^ (2 * e), Submonoid.pow_mem _ (Submonoid.mem_powers _) (2 * e)⟩ := by
    apply Subtype.ext
    change tupleProd f τ ^ e * tupleProd f τ ^ e = tupleProd f τ ^ (2 * e)
    rw [← pow_add, two_mul]
  rw [hpow2]
  congr 1
  set b := f (τ.1 j)
  set a := tupleProd f (faceSubset τ j)
  have hab : tupleProd f τ = b * a := tupleProd_eq_mul_face f τ j
  dsimp only
  rw [hab, mul_pow, hLeib, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  simp only [smul_add, smul_sub, add_mul, add_smul, ← mul_smul]
  have h1 : b ^ e * a ^ e * b ^ e = b ^ (2 * e) * a ^ e := by rw [two_mul, pow_add]; ring
  have h2 : b ^ e * a ^ e * MvPolynomial.pderiv i (b ^ e) =
      a ^ e * MvPolynomial.pderiv i (b ^ e) * b ^ e := by ring
  have h3 : b ^ e * MvPolynomial.pderiv i (a ^ e) * b ^ e =
      b ^ (2 * e) * MvPolynomial.pderiv i (a ^ e) := by rw [two_mul, pow_add]; ring
  rw [h1, h2, h3]
  abel

/-- `pderivLocGen` commutes with any `R`-linear map intertwining the derivations. -/
lemma pderivLocGen_comm_map {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k)
    {P Q : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    [AddCommGroup Q] [Module (MvPolynomial (Fin n) k) Q]
    [Module k Q] [IsScalarTower k (MvPolynomial (Fin n) k) Q]
    (dP : P →ₗ[k] P) (dQ : Q →ₗ[k] Q)
    (hLP : ∀ (r : MvPolynomial (Fin n) k) (m : P), dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (hLQ : ∀ (r : MvPolynomial (Fin n) k) (m : Q), dQ (r • m) = MvPolynomial.pderiv i r • m + r • dQ m)
    (φ : P →ₗ[MvPolynomial (Fin n) k] Q)
    (hφ : ∀ m, φ (dP m) = dQ (φ m))
    (x : LocalizedModule (Submonoid.powers a) P) :
    LocalizedModule.map (Submonoid.powers a) φ (pderivLocGen i a dP hLP x) =
      pderivLocGen i a dQ hLQ (LocalizedModule.map (Submonoid.powers a) φ x) := by
  refine LocalizedModule.induction_on (fun m s => ?_) x
  rw [pderivLocGen_mk, LocalizedModule.map_mk, LocalizedModule.map_mk, pderivLocGen_mk,
    map_sub, map_smul, map_smul, hφ]

/-- Componentwise `∂ᵢ` on Čech cochains `Čᵖ(f; P)`. -/
noncomputable def pderivCochainGen {k : Type u} [Field k] {n s : Nat}
    (f : Fin s → MvPolynomial (Fin n) k) (i : Fin n)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P), dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m) (p : Nat) :
    CechModule f P p →ₗ[k] CechModule f P p where
  toFun := fun c σ => pderivLocGen i (tupleProd f σ) dP hLeib (c σ)
  map_add' := fun c₁ c₂ => by funext σ; exact map_add _ _ _
  map_smul' := fun r c => by funext σ; exact map_smul (pderivLocGen i (tupleProd f σ) dP hLeib) r (c σ)

lemma pderivCochainGen_comm_cechDiff {k : Type u} [Field k] {n s : Nat}
    (f : Fin s → MvPolynomial (Fin n) k) (i : Fin n)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P), dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m) (p : Nat)
    (c : CechModule f P p) :
    pderivCochainGen f i dP hLeib (p + 1) (cechDiff f P p c) =
      cechDiff f P p (pderivCochainGen f i dP hLeib p c) := by
  funext τ
  change pderivLocGen i (tupleProd f τ) dP hLeib
      (∑ j : Fin (p + 1), ((-1 : MvPolynomial (Fin n) k) ^ j.1) • faceLocMap f P τ j (c (faceSubset τ j))) =
    ∑ j : Fin (p + 1), ((-1 : MvPolynomial (Fin n) k) ^ j.1) •
      faceLocMap f P τ j (pderivLocGen i (tupleProd f (faceSubset τ j)) dP hLeib (c (faceSubset τ j)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsign : ∀ (y : LocalizedModule (Submonoid.powers (tupleProd f τ)) P),
      ((-1 : MvPolynomial (Fin n) k) ^ j.1) • y = ((-1 : k) ^ j.1) • y := fun y => by
    have : ((-1 : MvPolynomial (Fin n) k) ^ j.1) = algebraMap k (MvPolynomial (Fin n) k) ((-1 : k) ^ j.1) := by
      rw [map_pow, map_neg, map_one]
    rw [this, algebraMap_smul]
  rw [hsign, hsign, map_smul, pderivLocGen_comm_faceLocMap]

/-- Induced `k`-linear endomorphism `∂ᵢ` on `LocalCohomology f P p`. -/
noncomputable def pderivCohGen {k : Type u} [Field k] {n s : Nat}
    (f : Fin s → MvPolynomial (Fin n) k) (i : Fin n)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P), dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m) (p : Nat) :
    LocalCohomology f P p →ₗ[k] LocalCohomology f P p :=
  let gZ : cechCocycle f P p →ₗ[k] cechCocycle f P p :=
    { toFun := fun z => ⟨pderivCochainGen f i dP hLeib p z.1, by
        change cechDiff f P p (pderivCochainGen f i dP hLeib p z.1) = 0
        rw [← pderivCochainGen_comm_cechDiff, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add _ _ _)
      map_smul' := fun r z => Subtype.ext (map_smul _ _ _) }
  let qMap : cechCocycle f P p →ₗ[k] LocalCohomology f P p :=
    ((cechCoboundary f P p).mkQ.restrictScalars k).comp gZ
  Submodule.liftQ ((cechCoboundary f P p).restrictScalars k) qMap (by
    intro z hz
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := cechCoboundary f P p) (gZ z) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    cases p with
    | zero =>
      have h0 : z = 0 := by simpa [cechCoboundary] using hz
      subst h0
      simp
    | succ q =>
      obtain ⟨b, hb⟩ := hz
      refine ⟨pderivCochainGen f i dP hLeib q b, ?_⟩
      change cechDiff f P q (pderivCochainGen f i dP hLeib q b) =
        pderivCochainGen f i dP hLeib (q + 1) z.1
      rw [← pderivCochainGen_comm_cechDiff]
      exact congrArg (pderivCochainGen f i dP hLeib (q + 1)) hb)

lemma pderivCohGen_mk {k : Type u} [Field k] {n s : Nat}
    (f : Fin s → MvPolynomial (Fin n) k) (i : Fin n)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P), dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m) (p : Nat)
    (z : cechCocycle f P p) :
    ∃ hz : pderivCochainGen f i dP hLeib p z.1 ∈ cechCocycle f P p,
      pderivCohGen f i dP hLeib p (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk ⟨pderivCochainGen f i dP hLeib p z.1, hz⟩ :=
  ⟨_, rfl⟩

/-- Restriction of `∂ᵢ` to an ideal `N` preserved by `∂ᵢ`. -/
noncomputable def pderivIdeal {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (N : Ideal (MvPolynomial (Fin n) k))
    (hN : ∀ m ∈ N, MvPolynomial.pderiv i m ∈ N) : N →ₗ[k] N where
  toFun := fun m => ⟨MvPolynomial.pderiv i m.1, hN m.1 m.2⟩
  map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
  map_smul' := fun c m => Subtype.ext (map_smul (MvPolynomial.pderiv i).toLinearMap c m.1)

lemma pderivIdeal_leib {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (N : Ideal (MvPolynomial (Fin n) k))
    (hN : ∀ m ∈ N, MvPolynomial.pderiv i m ∈ N)
    (r : MvPolynomial (Fin n) k) (m : N) :
    pderivIdeal i N hN (r • m) = MvPolynomial.pderiv i r • m + r • pderivIdeal i N hN m := by
  apply Subtype.ext
  change MvPolynomial.pderiv i (r * m.1) = MvPolynomial.pderiv i r * m.1 + r * MvPolynomial.pderiv i m.1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma pderivLocGen_implements {k : Type u} [Field k] {n : Nat} (i : Fin n)
    (a : MvPolynomial (Fin n) k) (N : Ideal (MvPolynomial (Fin n) k))
    (hN : ∀ m ∈ N, MvPolynomial.pderiv i m ∈ N) :
    ImplementsPDerivOnLoc i a N hN
      (pderivLocGen i a (pderivIdeal i N hN) (pderivIdeal_leib i N hN)) := by
  intro m e
  rw [pderivLocGen_mk_pow]
  congr 1
  apply Subtype.ext
  change a * MvPolynomial.pderiv i m.1 -
      ((e : MvPolynomial (Fin n) k) * MvPolynomial.pderiv i a) * m.1 =
    MvPolynomial.pderiv i m.1 * a -
      (e : MvPolynomial (Fin n) k) * m.1 * MvPolynomial.pderiv i a
  ring

lemma pderivCohGen_implements {k : Type u} [Field k] {n : Nat}
    (S : Finset (Fin n)) (p : Nat) (i : Fin n)
    (N : Ideal (MvPolynomial (Fin n) k))
    (hN : ∀ m ∈ N, MvPolynomial.pderiv i m ∈ N) :
    ImplementsPDerivOnCoh S p i N hN
      (pderivCohGen (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S) i
        (pderivIdeal i N hN) (pderivIdeal_leib i N hN) p) := by
  refine ⟨fun σ => pderivLocGen i _ (pderivIdeal i N hN) (pderivIdeal_leib i N hN),
    fun σ => pderivLocGen_implements i _ N hN,
    fun z => pderivCohGen_mk _ i _ _ p z⟩

/-- Induced `∂ᵢ` on `R ⧸ idealOfSubset X T` for `i ∉ T`. -/
noncomputable def pderivQuot {k : Type u} [Field k] {n : Nat}
    (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) :
    (MvPolynomial (Fin n) k ⧸ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T) →ₗ[k]
    (MvPolynomial (Fin n) k ⧸ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T) :=
  let M := idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T
  let dR : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
    (MvPolynomial.pderiv i).toLinearMap
  Submodule.liftQ (M.restrictScalars k) ((M.mkQ.restrictScalars k).comp dR) (by
    intro m hm
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := M) (MvPolynomial.pderiv i m) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact pderiv_mem_idealOfSubset_X T hi m hm)

lemma pderivQuot_mk {k : Type u} [Field k] {n : Nat}
    (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) (r : MvPolynomial (Fin n) k) :
    pderivQuot T i hi (Ideal.Quotient.mk (idealOfSubset MvPolynomial.X T) r) =
      Ideal.Quotient.mk (idealOfSubset MvPolynomial.X T) (MvPolynomial.pderiv i r) := rfl

lemma pderivQuot_leib {k : Type u} [Field k] {n : Nat}
    (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T)
    (r : MvPolynomial (Fin n) k)
    (q : MvPolynomial (Fin n) k ⧸ idealOfSubset (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) T) :
    pderivQuot T i hi (r • q) = MvPolynomial.pderiv i r • q + r • pderivQuot T i hi q := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change pderivQuot T i hi (Ideal.Quotient.mk _ (r * m)) =
    Ideal.Quotient.mk _ (MvPolynomial.pderiv i r * m + r * MvPolynomial.pderiv i m)
  rw [pderivQuot_mk, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  congr 1; ring

/-- `pderivCohGen` commutes with the connecting homomorphism `(idealSES X S T).delta r` for `i ∉ T`. -/
lemma pderivCohGen_comm_idealSES_delta {k : Type u} [Field k] {n : Nat}
    (S T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) (p : Nat)
    (w : LocalCohomology (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S)
      (MvPolynomial (Fin n) k ⧸ idealOfSubset MvPolynomial.X T) p) :
    pderivCohGen (subsetTuple MvPolynomial.X S) i
        (pderivIdeal i (idealOfSubset MvPolynomial.X T) (pderiv_mem_idealOfSubset_X T hi))
        (pderivIdeal_leib i (idealOfSubset MvPolynomial.X T) (pderiv_mem_idealOfSubset_X T hi))
        (p + 1)
        ((idealSES (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S T).delta p w) =
      (idealSES (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S T).delta p
        (pderivCohGen (subsetTuple MvPolynomial.X S) i
          (pderivQuot T i hi) (pderivQuot_leib T i hi) p w) := by
  let R := MvPolynomial (Fin n) k
  let fS := subsetTuple (MvPolynomial.X : Fin n → R) S
  let M := idealOfSubset (MvPolynomial.X : Fin n → R) T
  let E := idealSES (MvPolynomial.X : Fin n → R) S T
  let dM := pderivIdeal i M (pderiv_mem_idealOfSubset_X T hi)
  let hLM := pderivIdeal_leib i M (pderiv_mem_idealOfSubset_X T hi)
  let dR : R →ₗ[k] R := (MvPolynomial.pderiv i).toLinearMap
  have hLR : ∀ r m : R, dR (r • m) = MvPolynomial.pderiv i r • m + r • dR m := by
    intro r m
    change MvPolynomial.pderiv i (r * m) = MvPolynomial.pderiv i r * m + r * MvPolynomial.pderiv i m
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  let dQ := pderivQuot (k := k) T i hi
  let hLQ := pderivQuot_leib (k := k) T i hi
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨(b : CechModule fS R p), hb⟩ := E.surj p z.1
  have hdb_ker : cechDiff fS R p b ∈ LinearMap.ker (E.π.f (p + 1)) :=
    (E.π.comm p b).symm.trans ((congrArg (cechDiff fS (R ⧸ M) p) hb).trans (LinearMap.mem_ker.mp z.2))
  rw [← E.exact (p + 1)] at hdb_ker
  obtain ⟨(a : CechModule fS M (p + 1)), ha⟩ := hdb_ker
  have haZ : a ∈ cechCocycle fS M (p + 1) := by
    change cechDiff fS M (p + 1) a = 0
    apply E.inj (p + 2)
    exact (E.ι.comm (p + 1) a).symm.trans
      ((congrArg (cechDiff fS R (p + 1)) ha).trans
        ((cechDiff_comp_cechDiff fS R p b).trans (map_zero (E.ι.f (p + 2))).symm))
  have hδ1 : E.delta p (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨a, haZ⟩ :=
    E.delta_mk p z ⟨a, haZ⟩ b hb ha
  obtain ⟨hz', hQz⟩ := pderivCohGen_mk fS i dQ hLQ p z
  obtain ⟨ha', hMa⟩ := pderivCohGen_mk fS i dM hLM (p + 1) ⟨a, haZ⟩
  change pderivCohGen fS i dM hLM (p + 1) (E.delta p (Submodule.Quotient.mk z)) =
    E.delta p (pderivCohGen fS i dQ hLQ p (Submodule.Quotient.mk z))
  rw [hδ1]
  refine hMa.trans ?_
  rw [hQz]
  symm
  refine E.delta_mk p ⟨pderivCochainGen fS i dQ hLQ p z.1, hz'⟩
    ⟨pderivCochainGen fS i dM hLM (p + 1) a, ha'⟩
    (pderivCochainGen fS i dR hLR p b) ?_ ?_
  · funext σ
    change LocalizedModule.map (Submonoid.powers (tupleProd fS σ)) M.mkQ
        (pderivLocGen i (tupleProd fS σ) dR hLR (b σ)) =
      pderivLocGen i (tupleProd fS σ) dQ hLQ (z.1 σ)
    rw [pderivLocGen_comm_map i (tupleProd fS σ) dR dQ hLR hLQ M.mkQ (fun _ => rfl)]
    exact congrArg (pderivLocGen i (tupleProd fS σ) dQ hLQ) (congrFun hb σ)
  · funext τ
    change LocalizedModule.map (Submonoid.powers (tupleProd fS τ)) M.subtype
        (pderivLocGen i (tupleProd fS τ) dM hLM (a τ)) =
      cechDiff fS R p (pderivCochainGen fS i dR hLR p b) τ
    rw [pderivLocGen_comm_map i (tupleProd fS τ) dM dR hLM hLR M.subtype (fun _ => rfl)]
    have h1 : pderivLocGen i (tupleProd fS τ) dR hLR
        (LocalizedModule.map (Submonoid.powers (tupleProd fS τ)) M.subtype (a τ)) =
        pderivCochainGen fS i dR hLR (p + 1) (cechDiff fS R p b) τ :=
      congrArg (pderivLocGen i (tupleProd fS τ) dR hLR) (congrFun ha τ)
    rw [h1, pderivCochainGen_comm_cechDiff]

/-- Product rule for `∂_b` applied to `∏ j ∈ A, X j ^ (β j)` when `b ∈ A`. -/
lemma pderiv_prod_pow_X {k : Type u} [Field k] {n : Nat} (A : Finset (Fin n))
    (β : Fin n → Nat) {b : Fin n} (hb : b ∈ A) :
    MvPolynomial.pderiv b (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) *
        MvPolynomial.X b =
      (β b : MvPolynomial (Fin n) k) *
        (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) := by
  classical
  rw [← Finset.mul_prod_erase A (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hrest : MvPolynomial.pderiv b
      (∏ j ∈ A.erase b, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) = 0 := by
    have hgen : ∀ (B : Finset (Fin n)), b ∉ B →
        MvPolynomial.pderiv b (∏ j ∈ B, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) = 0 := by
      intro B
      induction B using Finset.induction_on with
      | empty => intro _; simp
      | @insert c B hc ih =>
        intro hb'
        have hne : c ≠ b := fun h => hb' (h ▸ Finset.mem_insert_self c B)
        have hbB : b ∉ B := fun h => hb' (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hc, Derivation.leibniz, ih hbB, smul_zero, zero_add]
        have hpow : MvPolynomial.pderiv b ((MvPolynomial.X c : MvPolynomial (Fin n) k) ^ (β c)) = 0 := by
          induction (β c) with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Derivation.leibniz, ihm, MvPolynomial.pderiv_X_of_ne hne,
              smul_zero, smul_zero, add_zero]
        rw [hpow, smul_zero]
    exact hgen (A.erase b) (Finset.notMem_erase b A)
  rw [hrest, mul_zero, zero_add]
  calc ((∏ j ∈ A.erase b, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) *
        MvPolynomial.pderiv b ((MvPolynomial.X b : MvPolynomial (Fin n) k) ^ (β b))) * MvPolynomial.X b
      = (∏ j ∈ A.erase b, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) *
        (MvPolynomial.pderiv b ((MvPolynomial.X b : MvPolynomial (Fin n) k) ^ (β b)) * MvPolynomial.X b) := by ring
    _ = (∏ j ∈ A.erase b, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) *
        ((β b : MvPolynomial (Fin n) k) * (MvPolynomial.X b : MvPolynomial (Fin n) k) ^ (β b) *
          MvPolynomial.pderiv b (MvPolynomial.X b)) := by rw [pderiv_pow_mul]
    _ = (β b : MvPolynomial (Fin n) k) *
        ((MvPolynomial.X b : MvPolynomial (Fin n) k) ^ (β b) *
          ∏ j ∈ A.erase b, (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ (β j)) := by
        rw [MvPolynomial.pderiv_X_self]; ring

/-- Core `D`-module cyclicity theorem on a single localized module `P[1 / ∏_{a ∈ A} X a]` over a
`CharZero` field `k`: any `R`-submodule containing `m₀ / ∏_{a ∈ A} X a` (with `∂_b m₀ = 0` for `b ∈ A`)
and closed under `∂_b` for all `b ∈ A` contains `m₀ / (∏_{a ∈ A} X a)ᵉ` for every `e : Nat`. -/
lemma cyclic_of_pderiv_powers {k : Type u} [Field k] [CharZero k] {n : Nat}
    (A : Finset (Fin n))
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : (b : Fin n) → b ∈ A → (P →ₗ[k] P))
    (hLeib : ∀ (b : Fin n) (hb : b ∈ A) (r : MvPolynomial (Fin n) k) (m : P),
      dP b hb (r • m) = MvPolynomial.pderiv b r • m + r • dP b hb m)
    (m₀ : P) (hm₀ : ∀ (b : Fin n) (hb : b ∈ A), dP b hb m₀ = 0)
    (W : Submodule (MvPolynomial (Fin n) k)
      (LocalizedModule (Submonoid.powers (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k))) P))
    (hgen : LocalizedModule.mk m₀
      ⟨∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k), Submonoid.mem_powers _⟩ ∈ W)
    (hclosed : ∀ (b : Fin n) (hb : b ∈ A) (w : _), w ∈ W →
      pderivLocGen b (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k)) (dP b hb) (hLeib b hb) w ∈ W) :
    ∀ e : Nat, LocalizedModule.mk m₀
      ⟨(∏ j ∈ A, (MvPolynomial.X j : MvPolynomial (Fin n) k)) ^ e,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ ∈ W := by
  classical
  let R := MvPolynomial (Fin n) k
  let a : R := ∏ j ∈ A, MvPolynomial.X j
  -- Prove by induction on `N = ∑ j ∈ A, α j` that for every `α : Fin n → Nat` and every `e`
  -- with `∀ j ∈ A, α j < e`, `mk ((∏ j ∈ A, X j ^ (e - 1 - α j)) • m₀) ⟨a ^ e, _⟩ ∈ W`.
  have hmain : ∀ (N : Nat) (α : Fin n → Nat), (∑ j ∈ A, α j) = N →
      ∀ (e : Nat), (∀ j ∈ A, α j < e) →
        LocalizedModule.mk ((∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α j)) • m₀)
          ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ ∈ W := by
    intro N
    induction N with
    | zero =>
      intro α hsum e he
      have hα0 : ∀ j ∈ A, α j = 0 := fun j hj =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans hsum.le)
      by_cases he0 : e = 0
      · subst he0
        have hAempty : A = ∅ := by
          ext j; simp only [Finset.notMem_empty, iff_false]
          intro hj; exact Nat.not_lt_zero _ (he j hj)
        have ha1 : a = 1 := by simp [a, hAempty]
        have heq : LocalizedModule.mk ((∏ j ∈ A, (MvPolynomial.X j : R) ^ (0 - 1 - α j)) • m₀)
              ⟨a ^ 0, Submonoid.pow_mem _ (Submonoid.mem_powers _) 0⟩ =
            LocalizedModule.mk m₀ ⟨a, Submonoid.mem_powers _⟩ := by
          simp [hAempty, ha1]
        rw [heq]; exact hgen
      · have hprod : (∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α j)) = a ^ (e - 1) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [hα0 j hj, Nat.sub_zero]
        have heq : LocalizedModule.mk ((∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α j)) • m₀)
              ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ =
            LocalizedModule.mk m₀ ⟨a, Submonoid.mem_powers _⟩ := by
          rw [hprod, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          change (1 : R) • a • (a ^ (e - 1) • m₀) = (1 : R) • a ^ e • m₀
          rw [one_smul, one_smul, ← mul_smul]
          congr 1
          conv_rhs => rw [← Nat.succ_pred_eq_of_ne_zero he0, pow_succ', Nat.pred_eq_sub_one]
        rw [heq]; exact hgen
    | succ N ih =>
      intro α hsum e he
      have hex : ∃ b ∈ A, 0 < α b := by
        by_contra hall
        push Not at hall
        have : ∑ j ∈ A, α j = 0 := Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j hj)
        omega
      obtain ⟨b, hbA, hbpos⟩ := hex
      let α' : Fin n → Nat := Function.update α b (α b - 1)
      have hsum' : ∑ j ∈ A, α' j = N := by
        have h1 := Finset.add_sum_erase A α hbA
        have h2 := Finset.add_sum_erase A α' hbA
        have heq_erase : ∑ j ∈ A.erase b, α' j = ∑ j ∈ A.erase b, α j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        have hb' : α' b = α b - 1 := Function.update_self b _ _
        omega
      -- Use exponent `e' = e` if `e ≥ 2`, wait: `α' j < e` holds for all `j ∈ A`!
      have he' : ∀ j ∈ A, α' j < e := by
        intro j hj
        by_cases hjb : j = b
        · subst hjb; dsimp only [α']; rw [Function.update_self]; have := he j hj; omega
        · dsimp only [α']; rw [Function.update_of_ne hjb]; exact he j hj
      have hW' : LocalizedModule.mk ((∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α' j)) • m₀)
          ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ ∈ W :=
        ih α' hsum' e he'
      have hder := hclosed b hbA _ hW'
      rw [pderivLocGen_mk_pow] at hder
      set P' : R := ∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α' j)
      have hLeib_m₀ : dP b hbA (P' • m₀) = MvPolynomial.pderiv b P' • m₀ := by
        rw [hLeib, hm₀ b hbA, smul_zero, add_zero]
      rw [hLeib_m₀] at hder
      -- Show `a • (∂_b P' • m₀) - (e * ∂_b a) • (P' • m₀) = (-(α b : k)) • ((P_α * a) • m₀)`!
      set P_α : R := ∏ j ∈ A, (MvPolynomial.X j : R) ^ (e - 1 - α j)
      have hP'eq : P' = MvPolynomial.X b * P_α := by
        dsimp only [P', P_α]
        rw [← Finset.mul_prod_erase A _ hbA, ← Finset.mul_prod_erase A _ hbA]
        have hrest : ∏ j ∈ A.erase b, (MvPolynomial.X j : R) ^ (e - 1 - α' j) =
            ∏ j ∈ A.erase b, (MvPolynomial.X j : R) ^ (e - 1 - α j) :=
          Finset.prod_congr rfl fun j hj => by dsimp only [α']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, ← mul_assoc]
        congr 1
        have hα'b : α' b = α b - 1 := Function.update_self b _ _
        have hlt := he b hbA
        have hexp : e - 1 - α' b = (e - 1 - α b) + 1 := by omega
        rw [hexp, pow_succ']
      have hcoef : a * MvPolynomial.pderiv b P' -
          (e : R) * MvPolynomial.pderiv b a * P' =
          -((α b : R)) * (a * P_α) := by
        have h1 : MvPolynomial.pderiv b P' * MvPolynomial.X b =
            ((e - 1 - α' b : Nat) : R) * P' :=
          pderiv_prod_pow_X A (fun j => e - 1 - α' j) hbA
        have h2 : MvPolynomial.pderiv b a * MvPolynomial.X b = a := by
          have := pderiv_prod_pow_X (k := k) A (fun _ => 1) hbA
          simpa [a] using this
        have ha_split : a = MvPolynomial.X b * (∏ j ∈ A.erase b, (MvPolynomial.X j : R)) :=
          (Finset.mul_prod_erase A (fun j => (MvPolynomial.X j : R)) hbA).symm
        set a' : R := ∏ j ∈ A.erase b, (MvPolynomial.X j : R)
        have h1' : MvPolynomial.pderiv b P' * MvPolynomial.X b =
            ((e - 1 - α' b : Nat) : R) * (MvPolynomial.X b * P_α) := by rw [h1, hP'eq]
        have hXne : (MvPolynomial.X b : R) ≠ 0 := fun h =>
          (one_ne_zero : (1 : k) ≠ 0) (by simpa [MvPolynomial.X] using congrArg (MvPolynomial.coeff (Finsupp.single b 1)) h)
        have hdP' : MvPolynomial.pderiv b P' = ((e - 1 - α' b : Nat) : R) * P_α :=
          mul_right_cancel₀ hXne (by calc MvPolynomial.pderiv b P' * MvPolynomial.X b
              = ((e - 1 - α' b : Nat) : R) * (MvPolynomial.X b * P_α) := h1'
            _ = ((e - 1 - α' b : Nat) : R) * P_α * MvPolynomial.X b := by ring)
        have hda : MvPolynomial.pderiv b a = a' :=
          mul_right_cancel₀ hXne (by rw [h2, ha_split, mul_comm])
        have hα'b : α' b = α b - 1 := Function.update_self b _ _
        have hlt := he b hbA
        have hnat : (e - 1 - α' b) + α b = e := by omega
        have hcast : ((e - 1 - α' b : Nat) : R) + (α b : R) = (e : R) := by rw [← Nat.cast_add, hnat]
        rw [hdP', hda, hP'eq, ha_split]
        calc MvPolynomial.X b * a' * (((e - 1 - α' b : Nat) : R) * P_α) -
              (e : R) * a' * (MvPolynomial.X b * P_α)
            = (((e - 1 - α' b : Nat) : R) - (e : R)) * (MvPolynomial.X b * a' * P_α) := by ring
          _ = -((α b : R)) * (MvPolynomial.X b * a' * P_α) := by
              have : ((e - 1 - α' b : Nat) : R) - (e : R) = -((α b : R)) := by
                rw [← hcast]; ring
              rw [this]
      have hnum : a • (MvPolynomial.pderiv b P' • m₀) -
          ((e : R) * MvPolynomial.pderiv b a) • (P' • m₀) =
          (-((α b : R))) • (a • (P_α • m₀)) := by
        simp only [← mul_smul, ← sub_smul]
        rw [hcoef]
      rw [hnum] at hder
      have hcne : (-((α b : k))) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbpos))
      have hscaled := W.smul_mem (MvPolynomial.C ((-((α b : k)))⁻¹)) hder
      rw [LocalizedModule.smul'_mk, ← mul_smul] at hscaled
      have hinv : MvPolynomial.C ((-((α b : k)))⁻¹) * (-((α b : R))) = 1 := by
        have : -((α b : R)) = MvPolynomial.C (-((α b : k))) := by simp
        rw [this, ← map_mul, inv_mul_cancel₀ hcne, map_one]
      rw [hinv, one_smul] at hscaled
      have heq_cancel : LocalizedModule.mk (a • (P_α • m₀))
            ⟨a ^ (e + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (e + 1)⟩ =
          LocalizedModule.mk (P_α • m₀)
            ⟨a ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        change (1 : R) • a ^ e • (a • (P_α • m₀)) = (1 : R) • a ^ (e + 1) • (P_α • m₀)
        rw [one_smul, one_smul, ← mul_smul, ← pow_succ]
      rw [heq_cancel] at hscaled
      exact hscaled
  intro e
  cases e with
  | zero =>
    have h1 := W.smul_mem a hgen
    rw [LocalizedModule.smul'_mk] at h1
    have heq : LocalizedModule.mk (a • m₀) ⟨a, Submonoid.mem_powers _⟩ =
        LocalizedModule.mk m₀ ⟨a ^ 0, Submonoid.pow_mem _ (Submonoid.mem_powers _) 0⟩ := by
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      change (1 : R) • (1 : R) • (a • m₀) = (1 : R) • a • m₀
      simp
    rw [← heq]; exact h1
  | succ e =>
    let α : Fin n → Nat := fun _ => e
    have hW := hmain (∑ j ∈ A, α j) α rfl (e + 1) (fun _ _ => Nat.lt_succ_self e)
    have hprod : (∏ j ∈ A, (MvPolynomial.X j : R) ^ (e + 1 - 1 - α j)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      simp [α]
    rw [hprod, one_smul] at hW
    exact hW

/-- For `σ : OrderedSubset S.card S.card`, `σ.1` is the identity and `tupleProd fS σ = ∏ a ∈ S, x a`. -/
lemma orderedSubset_top_eq_id {s : Nat} (σ : OrderedSubset s s) :
    σ.1 = id := by
  have hbij : Function.Bijective σ.1 := Finite.injective_iff_bijective.mp σ.2.injective
  have hsum : ∑ i : Fin s, (σ.1 i).1 = ∑ i : Fin s, i.1 :=
    Fintype.sum_bijective σ.1 hbij _ _ (fun _ => rfl)
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin s)), i.1 ≤ (σ.1 i).1 := fun i _ =>
    StrictMono.id_le σ.2 i
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
  funext i
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

lemma tupleProd_top_eq_prod {R : Type u} [CommRing R] {n : Nat}
    (x : Fin n → R) (S : Finset (Fin n)) (σ : OrderedSubset S.card S.card) :
    tupleProd (subsetTuple x S) σ = ∏ a ∈ S, x a := by
  have hid := orderedSubset_top_eq_id σ
  rw [tupleProd, hid]
  change ∏ i : Fin S.card, x (S.orderEmbOfFin rfl i) = ∏ a ∈ S, x a
  exact Finset.prod_nbij (fun i => S.orderEmbOfFin rfl i)
    (fun i _ => S.orderEmbOfFin_mem rfl i)
    (fun i _ j _ h => (S.orderEmbOfFin rfl).injective h)
    (fun a ha => by
      have hmem : a ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ => rfl)

/-- Unique `σ₀ : OrderedSubset S.card (S \ T).card` whose image in `S` is `S \ T`. -/
lemma existsUnique_orderedSubset_sdiff {n : Nat} (S T : Finset (Fin n)) :
    ∃! σ₀ : OrderedSubset S.card (S \ T).card,
      Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ₀.1 j)) = S \ T := by
  classical
  let eS := S.orderEmbOfFin rfl
  let eST := (S \ T).orderEmbOfFin rfl
  have hex : ∀ j : Fin (S \ T).card, ∃ i : Fin S.card, eS i = eST j := fun j => by
    have hmem : eST j ∈ (S : Set (Fin n)) := (Finset.mem_sdiff.mp ((S \ T).orderEmbOfFin_mem rfl j)).1
    rw [← Finset.range_orderEmbOfFin S rfl] at hmem
    exact hmem
  let f : Fin (S \ T).card → Fin S.card := fun j => Classical.choose (hex j)
  have hf : ∀ j, eS (f j) = eST j := fun j => Classical.choose_spec (hex j)
  have hf_mono : StrictMono f := fun j₁ j₂ h => by
    have : eS (f j₁) < eS (f j₂) := by rw [hf, hf]; exact eST.strictMono h
    exact eS.lt_iff_lt.mp this
  refine ⟨⟨f, hf_mono⟩, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; rw [hf]; exact (S \ T).orderEmbOfFin_mem rfl j
    · intro ha
      have hmem : a ∈ Set.range eST := by rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, by rw [hf, hj]⟩
  · intro σ hσ
    apply Subtype.ext
    have hsm : StrictMono (fun j => eS (σ.1 j)) := eS.strictMono.comp σ.2
    have heq_fun : (fun j => eS (σ.1 j)) = eST :=
      Finset.orderEmbOfFin_unique (s := S \ T) rfl
        (fun j => Eq.mp (congrArg (eS (σ.1 j) ∈ ·) hσ) (Finset.mem_image_of_mem (fun j => eS (σ.1 j)) (Finset.mem_univ j)))
        hsm
    funext j
    apply eS.injective
    exact (congrFun heq_fun j).trans (hf j).symm

/-- For `σ₀` with image `S \ T`, `tupleProd fS σ₀ = ∏ a ∈ S \ T, x a`. -/
lemma tupleProd_sdiff_eq_prod {R : Type u} [CommRing R] {n : Nat}
    (x : Fin n → R) (S T : Finset (Fin n)) (σ₀ : OrderedSubset S.card (S \ T).card)
    (hσ₀ : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ₀.1 j)) = S \ T) :
    tupleProd (subsetTuple x S) σ₀ = ∏ a ∈ S \ T, x a := by
  rw [tupleProd]
  change ∏ j : Fin (S \ T).card, x (S.orderEmbOfFin rfl (σ₀.1 j)) = ∏ a ∈ S \ T, x a
  refine Finset.prod_nbij (fun j => S.orderEmbOfFin rfl (σ₀.1 j))
    (fun j _ => by simpa [hσ₀] using Finset.mem_image_of_mem (fun j => S.orderEmbOfFin rfl (σ₀.1 j)) (Finset.mem_univ j))
    (fun j₁ _ j₂ _ h => σ₀.2.injective ((S.orderEmbOfFin rfl).injective h))
    (fun a ha => by
      have ha' : a ∈ Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ₀.1 j)) := by
        simpa [hσ₀] using Finset.mem_coe.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩)
    (fun _ _ => rfl)

/-- Any `σ : OrderedSubset S.card (S \ T).card` with image `≠ S \ T` contains an index in `T`. -/
lemma orderedSubset_ne_sdiff_exists_mem_T {n : Nat} (S T : Finset (Fin n))
    (σ : OrderedSubset S.card (S \ T).card)
    (hne : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) ≠ S \ T) :
    ∃ j : Fin (S \ T).card, S.orderEmbOfFin rfl (σ.1 j) ∈ T := by
  classical
  by_contra hall
  push Not at hall
  have hsub : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) ⊆ S \ T := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_sdiff.mpr ⟨S.orderEmbOfFin_mem rfl (σ.1 j), hall j⟩
  have hcard : (Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j))).card = (S \ T).card := by
    rw [Finset.card_image_of_injective Finset.univ
        (fun j₁ j₂ h => σ.2.injective ((S.orderEmbOfFin rfl).injective h)),
      Finset.card_univ, Fintype.card_fin]
  exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)

/-- In `Čʳ(fS; R/M)`, every component `σ` with image `≠ S \ T` is `Subsingleton`. -/
lemma cechModule_quot_subsingleton_of_ne_sdiff {R : Type u} [CommRing R] {n : Nat}
    (x : Fin n → R) (S T : Finset (Fin n))
    (σ : OrderedSubset S.card (S \ T).card)
    (hne : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) ≠ S \ T) :
    Subsingleton (LocalizedModule
      (Submonoid.powers (tupleProd (subsetTuple x S) σ))
      (R ⧸ idealOfSubset x T)) := by
  obtain ⟨j, hj⟩ := orderedSubset_ne_sdiff_exists_mem_T S T σ hne
  have hmemM : tupleProd (subsetTuple x S) σ ∈ idealOfSubset x T := by
    rw [tupleProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ.1 j), hj, rfl⟩)
  refine ⟨fun u v => ?_⟩
  suffices h0 : ∀ w : LocalizedModule (Submonoid.powers (tupleProd (subsetTuple x S) σ))
      (R ⧸ idealOfSubset x T), w = 0 by rw [h0 u, h0 v]
  intro w
  refine LocalizedModule.induction_on (fun m s => ?_) w
  rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
  refine ⟨⟨tupleProd (subsetTuple x S) σ, Submonoid.mem_powers _⟩, ?_⟩
  change tupleProd (subsetTuple x S) σ • s.1 • m = tupleProd (subsetTuple x S) σ • s.1 • 0
  rw [smul_zero, smul_zero, smul_comm]
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change s.1 • Submodule.Quotient.mk (p := idealOfSubset x T) (tupleProd (subsetTuple x S) σ * r) = 0
  have hzero : Submodule.Quotient.mk (p := idealOfSubset x T) (tupleProd (subsetTuple x S) σ * r) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right r _ hmemM
  rw [hzero, smul_zero]

/-- **Part (2a) & (2b) of `main`**: `H⁰_I(M) = 0` for `S.Nonempty`, and exact `H¹_I(M)` dichotomy for `2 ≤ |S|`. -/
lemma part2_H0_H1 (k : Type u) [Field k] [CharZero k] (n : Nat) (S T : Finset (Fin n)) :
    let R := MvPolynomial (Fin n) k
    let x : Fin n → R := MvPolynomial.X
    let fS := subsetTuple x S
    let M := idealOfSubset x T
    let s := S.card
    (S.Nonempty → Subsingleton (LocalCohomology fS M 0)) ∧
    (2 ≤ s →
      (¬ S ⊆ T → Subsingleton (LocalCohomology fS M 1)) ∧
      (∀ hST : S ⊆ T,
        ∃ (e : LocalCohomology fS M 1 ≃ₗ[R] (R ⧸ M))
          (hz : (fun (σ : OrderedSubset s 1) =>
            LocalizedModule.mk
              ⟨fS (σ.1 0), Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ.1 0),
                hST (S.orderEmbOfFin_mem rfl (σ.1 0)), rfl⟩⟩
              ⟨tupleProd fS σ, Submonoid.mem_powers _⟩) ∈
            cechCocycle fS M 1),
          e (Submodule.Quotient.mk ⟨_, hz⟩) = Ideal.Quotient.mk M 1)) := by
  classical
  let R := MvPolynomial (Fin n) k
  let x : Fin n → R := MvPolynomial.X
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  let s := S.card
  let r := (S \ T).card
  have hx : IsPermutableRegularSeq x := isPermutableRegularSeq_mvPolynomial_X n
  obtain ⟨h1a, h1b, h1c⟩ := part1_main R n x hx S T
  have hvan_all : ∀ i, i ≠ r + 1 → i ≠ s → Subsingleton (LocalCohomology fS M i) := by
    intro i hir his
    rcases Nat.lt_trichotomy (S ∩ T).card 1 with hlt | heq | hgt
    · exact (h1a (Finset.card_eq_zero.mp (by omega))).1 i his
    · exact (h1b heq).1 i his
    · exact (h1c (by omega)).1 i hir his
  refine ⟨fun hne => hvan_all 0 (by omega) (by have := Finset.card_pos.mpr hne; omega), fun hs2 => ⟨?_, ?_⟩⟩
  · intro hnot
    have hr : 0 < r := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnot)
    exact hvan_all 1 (by omega) (by omega)
  · intro hST
    have hr0 : r = 0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hST)
    have hsdiff : S \ T = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hST
    have hinter : 2 ≤ (S ∩ T).card := by rw [Finset.inter_eq_left.mpr hST]; exact hs2
    obtain ⟨_, ⟨e₁, hzQ, hzM, he₁⟩, _⟩ := h1c hinter
    let eEq0 : LocalCohomology fS (R ⧸ M) 0 ≃ₗ[R] LocalCohomology fS (R ⧸ M) r :=
      locCohEquivOfEq fS (R ⧸ M) hr0.symm
    let eEq1 : LocalCohomology fS M (r + 1) ≃ₗ[R] LocalCohomology fS M 1 :=
      locCohEquivOfEq fS M (by omega)
    let σ₀ : OrderedSubset s 0 := ⟨Fin.elim0, fun i => i.elim0⟩
    have htp0 : tupleProd fS σ₀ = 1 := by simp [tupleProd]
    have h1_unit : ∀ (u : Submonoid.powers (tupleProd fS σ₀)), u.1 = 1 := fun u => by
      obtain ⟨e, he⟩ := u.2; change tupleProd fS σ₀ ^ e = u.1 at he; rw [← he, htp0, one_pow]
    let eval0 : LocalizedModule (Submonoid.powers (tupleProd fS σ₀)) (R ⧸ M) →ₗ[R] (R ⧸ M) :=
      { toFun := fun w => LocalizedModule.liftOn w (fun p => p.1) (by
          rintro ⟨m, u⟩ ⟨m', u'⟩ ⟨v, hv⟩
          change v.1 • u'.1 • m = v.1 • u.1 • m' at hv
          rw [h1_unit v, h1_unit u, h1_unit u', one_smul, one_smul, one_smul, one_smul] at hv
          exact hv)
        map_add' := fun x y => by
          refine LocalizedModule.induction_on₂ (fun m₁ m₂ u₁ u₂ => ?_) x y
          rw [LocalizedModule.mk_add_mk]
          change u₂.1 • m₁ + u₁.1 • m₂ = m₁ + m₂
          rw [h1_unit u₁, h1_unit u₂, one_smul, one_smul]
        map_smul' := fun c x => by
          refine LocalizedModule.induction_on (fun m u => ?_) x
          rw [LocalizedModule.smul'_mk (R₀ := R)]; rfl }
    let eQ_fun : LocalCohomology fS (R ⧸ M) 0 →ₗ[R] (R ⧸ M) :=
      Submodule.liftQ (cechCoboundary fS (R ⧸ M) 0)
        (eval0.comp ((LinearMap.proj σ₀).comp (cechCocycle fS (R ⧸ M) 0).subtype))
        (by intro z hz; simp [cechCoboundary] at hz; subst hz; simp)
    have heQ_bij : Function.Bijective eQ_fun := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro w hw
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        have hz0 : z = 0 := by
          apply Subtype.ext; funext σ
          have hσ : σ = σ₀ := Subtype.ext (funext fun i => i.elim0)
          subst hσ
          change eval0 (z.1 σ₀) = 0 at hw
          revert hw
          refine LocalizedModule.induction_on (fun m u hm => ?_) (z.1 σ₀)
          change m = 0 at hm
          rw [hm]
          exact LocalizedModule.zero_mk u
        rw [hz0]; rfl
      · intro q
        let c : CechModule fS (R ⧸ M) 0 := fun σ =>
          LocalizedModule.mk q ⟨tupleProd fS σ, Submonoid.mem_powers _⟩
        have hcZ : c ∈ cechCocycle fS (R ⧸ M) 0 := by
          rw [cechCocycle, LinearMap.mem_ker]
          funext τ
          change ∑ j : Fin 1, ((-1 : R) ^ j.1) • faceLocMap fS (R ⧸ M) τ j (c (faceSubset τ j)) = 0
          rw [Fin.sum_univ_one]
          dsimp only [c]
          have hmk : LocalizedModule.mk q ⟨tupleProd fS (faceSubset τ 0), Submonoid.mem_powers _⟩ =
              LocalizedModule.mk q ⟨tupleProd fS (faceSubset τ 0) ^ 1,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
            congr 1; exact Subtype.ext (pow_one _).symm
          rw [hmk, faceLocMap_mk, pow_one]
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          have hzero : fS (τ.1 0) • Submodule.Quotient.mk (p := M) p = 0 := by
            change Submodule.Quotient.mk (p := M) (fS (τ.1 0) * p) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact Ideal.mul_mem_right p _
              (Ideal.subset_span ⟨S.orderEmbOfFin rfl (τ.1 0), hST (S.orderEmbOfFin_mem rfl (τ.1 0)), rfl⟩)
          rw [hzero, LocalizedModule.zero_mk, smul_zero]
        exact ⟨Submodule.Quotient.mk ⟨c, hcZ⟩, rfl⟩
    let eQ : LocalCohomology fS (R ⧸ M) 0 ≃ₗ[R] (R ⧸ M) :=
      LinearEquiv.ofBijective eQ_fun heQ_bij
    let e : LocalCohomology fS M 1 ≃ₗ[R] (R ⧸ M) :=
      eEq1.symm.trans (e₁.symm.trans (eEq0.symm.trans eQ))
    let target : CechModule fS M 1 := fun σ =>
      LocalizedModule.mk
        ⟨fS (σ.1 0), Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ.1 0),
          hST (S.orderEmbOfFin_mem rfl (σ.1 0)), rfl⟩⟩
        ⟨tupleProd fS σ, Submonoid.mem_powers _⟩
    have hgen : ∀ (σ' : OrderedSubset s (r + 1)),
        inclExclCochain x S T σ' =
          LocalizedModule.mk
            ⟨fS (σ'.1 ⟨0, Nat.zero_lt_succ _⟩),
              Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ'.1 ⟨0, Nat.zero_lt_succ _⟩),
                hST (S.orderEmbOfFin_mem rfl (σ'.1 ⟨0, Nat.zero_lt_succ _⟩)), rfl⟩⟩
            ⟨tupleProd fS σ', Submonoid.mem_powers _⟩ := by
      intro σ'
      dsimp only [inclExclCochain]
      have hex : ∃ j : Fin (r + 1),
          Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset σ' j).1 i)) = S \ T ∧
          S.orderEmbOfFin rfl (σ'.1 j) ∈ T := by
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, hST (S.orderEmbOfFin_mem rfl _)⟩
        rw [hsdiff, Finset.image_eq_empty]
        ext i; have hlt := i.2; omega
      rw [dif_pos hex]
      have hj0 : Classical.choose hex = ⟨0, Nat.zero_lt_succ _⟩ := by
        apply Fin.ext; have hlt := (Classical.choose hex).2; omega
      have hstep : ∀ (j : Fin (r + 1)) (hmem : S.orderEmbOfFin rfl (σ'.1 j) ∈ T),
          j = ⟨0, Nat.zero_lt_succ _⟩ →
          ((-1 : R) ^ j.1) • LocalizedModule.mk
            (⟨subsetTuple x S (σ'.1 j), Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ'.1 j), hmem, rfl⟩⟩ : M)
            ⟨tupleProd (subsetTuple x S) σ', Submonoid.mem_powers _⟩ =
          LocalizedModule.mk
            (⟨fS (σ'.1 ⟨0, Nat.zero_lt_succ _⟩),
              Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ'.1 ⟨0, Nat.zero_lt_succ _⟩),
                hST (S.orderEmbOfFin_mem rfl (σ'.1 ⟨0, Nat.zero_lt_succ _⟩)), rfl⟩⟩ : M)
            ⟨tupleProd fS σ', Submonoid.mem_powers _⟩ := by
        rintro _ _ rfl
        simp; rfl
      exact hstep (Classical.choose hex) (Classical.choose_spec hex).2 hj0
    have htr : ∀ {p' : Nat} (hp' : p' = 1) (c : CechModule fS M p')
        (hcZ : c ∈ cechCocycle fS M p')
        (hc : ∀ σ' : OrderedSubset s p',
          c σ' = LocalizedModule.mk
            ⟨fS (σ'.1 ⟨0, hp'.symm ▸ Nat.zero_lt_one⟩),
              Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ'.1 ⟨0, hp'.symm ▸ Nat.zero_lt_one⟩),
                hST (S.orderEmbOfFin_mem rfl (σ'.1 ⟨0, hp'.symm ▸ Nat.zero_lt_one⟩)), rfl⟩⟩
            ⟨tupleProd fS σ', Submonoid.mem_powers _⟩),
        ∃ hz' : target ∈ cechCocycle fS M 1,
          locCohEquivOfEq fS M hp' (Submodule.Quotient.mk ⟨c, hcZ⟩) =
            Submodule.Quotient.mk ⟨target, hz'⟩ := by
      rintro _ rfl c hcZ hc
      have hce : c = target := funext hc
      subst hce
      exact ⟨hcZ, rfl⟩
    obtain ⟨hz', htarget_mk⟩ := htr (by omega) (inclExclCochain x S T) hzM hgen
    refine ⟨e, hz', ?_⟩
    dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    rw [← htarget_mk, LinearEquiv.symm_apply_apply, ← he₁, LinearEquiv.symm_apply_apply]
    have hq0 : ∀ {r'' : Nat} (hr'' : 0 = r'') (c : CechModule fS (R ⧸ M) r'')
        (hcZ : c ∈ cechCocycle fS (R ⧸ M) r'')
        (hcval : ∀ σ : OrderedSubset s r'',
          c σ = LocalizedModule.mk (Ideal.Quotient.mk M 1) ⟨tupleProd fS σ, Submonoid.mem_powers _⟩),
        eQ ((locCohEquivOfEq fS (R ⧸ M) hr'').symm (Submodule.Quotient.mk ⟨c, hcZ⟩)) =
          Ideal.Quotient.mk M 1 := by
      rintro _ rfl c hcZ hcval
      change eval0 (c σ₀) = Ideal.Quotient.mk M 1
      rw [hcval σ₀]; rfl
    refine hq0 hr0.symm (quotientFundamentalCochain x S T) hzQ (fun σ => ?_)
    dsimp only [quotientFundamentalCochain]
    rw [if_pos]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _⟩; have hlt := i.2; omega
    · intro ha; rw [hsdiff] at ha; exact (Finset.notMem_empty a ha).elim

/-- **Part (2c) of `main`**: `D`-module cyclicity of `Hˢ_I(R)` generated by `[fundamentalCochain]`. -/
lemma part2_top_cyclic (k : Type u) [Field k] [CharZero k] (n : Nat) (S : Finset (Fin n)) :
    let R := MvPolynomial (Fin n) k
    let x : Fin n → R := MvPolynomial.X
    let fS := subsetTuple x S
    let s := S.card
    ∃ (hz : fundamentalCochain x S ∈ cechCocycle fS (⊤ : Ideal R) s)
      (D : (i : Fin n) →
        LocalCohomology fS (⊤ : Ideal R) s →ₗ[k]
          LocalCohomology fS (⊤ : Ideal R) s),
      (∀ i, ImplementsPDerivOnCoh S s i (⊤ : Ideal R) (fun _ _ => trivial) (D i)) ∧
      ∀ W : Submodule R (LocalCohomology fS (⊤ : Ideal R) s),
        Submodule.Quotient.mk ⟨fundamentalCochain x S, hz⟩ ∈ W →
        (∀ i w, w ∈ W → D i w ∈ W) → W = ⊤ := by
  classical
  let R := MvPolynomial (Fin n) k
  let x : Fin n → R := MvPolynomial.X
  let fS := subsetTuple x S
  let s := S.card
  let N : Ideal R := ⊤
  have hN : ∀ i (m : R), m ∈ N → MvPolynomial.pderiv i m ∈ N := fun _ _ _ => trivial
  have hz : fundamentalCochain x S ∈ cechCocycle fS N s := by
    rw [cechCocycle, LinearMap.mem_ker]
    funext τ
    have hle := Fintype.card_le_of_injective τ.1 τ.2.injective
    simp only [Fintype.card_fin] at hle
    omega
  let D : (i : Fin n) → LocalCohomology fS N s →ₗ[k] LocalCohomology fS N s :=
    fun i => pderivCohGen fS i (pderivIdeal i N (hN i)) (pderivIdeal_leib i N (hN i)) s
  refine ⟨hz, D, fun i => pderivCohGen_implements S s i N (hN i), ?_⟩
  intro W hgen hclosed
  rw [eq_top_iff]
  intro w _
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  let σ₀ : OrderedSubset s s := ⟨id, strictMono_id⟩
  have htp : tupleProd fS σ₀ = ∏ j ∈ S, MvPolynomial.X j := tupleProd_top_eq_prod x S σ₀
  let locIso : LocalizedModule (Submonoid.powers (∏ j ∈ S, (MvPolynomial.X j : R))) N ≃ₗ[R]
      LocalizedModule (Submonoid.powers (tupleProd fS σ₀)) N :=
    locEquivOfEq htp.symm N
  let mkCoh : LocalizedModule (Submonoid.powers (∏ j ∈ S, (MvPolynomial.X j : R))) N →ₗ[R]
      LocalCohomology fS N s :=
    { toFun := fun u => Submodule.Quotient.mk ⟨fun σ =>
        (locEquivOfEq (congrArg (tupleProd fS) (Subtype.ext (orderedSubset_top_eq_id σ).symm)) N) (locIso u), by
          rw [cechCocycle, LinearMap.mem_ker]
          funext τ
          have hle := Fintype.card_le_of_injective τ.1 τ.2.injective
          simp only [Fintype.card_fin] at hle
          omega⟩
      map_add' := fun u₁ u₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; funext σ; simp [map_add]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; funext σ; simp [map_smul] }
  let W₀ := W.comap mkCoh
  have hgen₀ : LocalizedModule.mk (⟨1, trivial⟩ : N)
      ⟨∏ j ∈ S, (MvPolynomial.X j : R), Submonoid.mem_powers _⟩ ∈ W₀ := by
    change mkCoh _ ∈ W
    have heq : mkCoh (LocalizedModule.mk (⟨1, trivial⟩ : N)
          ⟨∏ j ∈ S, (MvPolynomial.X j : R), Submonoid.mem_powers _⟩) =
        Submodule.Quotient.mk ⟨fundamentalCochain x S, hz⟩ := by
      dsimp only [mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; apply Subtype.ext; funext σ
      have hσ : σ = σ₀ := Subtype.ext (orderedSubset_top_eq_id σ)
      subst hσ
      change locEquivOfEq htp.symm N (LocalizedModule.mk ⟨1, trivial⟩ _) = _
      have : ∀ {a b : R} (hab : a = b),
          locEquivOfEq hab N (LocalizedModule.mk (⟨1, trivial⟩ : N) ⟨a, Submonoid.mem_powers _⟩) =
            LocalizedModule.mk (⟨1, trivial⟩ : N) ⟨b, Submonoid.mem_powers _⟩ := by
        rintro _ _ rfl; rfl
      exact this htp.symm
    rw [heq]; exact hgen
  have hclosed₀ : ∀ (b : Fin n) (hb : b ∈ S) (u : _), u ∈ W₀ →
      pderivLocGen b (∏ j ∈ S, (MvPolynomial.X j : R))
        (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) u ∈ W₀ := by
    intro b _ u hu
    change mkCoh _ ∈ W
    have hcomm : mkCoh (pderivLocGen b (∏ j ∈ S, (MvPolynomial.X j : R))
          (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) u) =
        D b (mkCoh u) := by
      dsimp only [D, mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨hz', hD⟩ := pderivCohGen_mk fS b (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) s _
      rw [hD]
      congr 1; apply Subtype.ext; funext σ
      have hσ : σ = σ₀ := Subtype.ext (orderedSubset_top_eq_id σ)
      subst hσ
      change locEquivOfEq htp.symm N
          (pderivLocGen b (∏ j ∈ S, (MvPolynomial.X j : R)) (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) u) =
        pderivLocGen b (tupleProd fS σ₀) (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b))
          (locEquivOfEq htp.symm N u)
      have hgen_eq : ∀ {a b' : R} (hab : a = b') (v : LocalizedModule (Submonoid.powers a) N),
          locEquivOfEq hab N (pderivLocGen b a (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) v) =
            pderivLocGen b b' (pderivIdeal b N (hN b)) (pderivIdeal_leib b N (hN b)) (locEquivOfEq hab N v) := by
        rintro _ _ rfl _; rfl
      exact hgen_eq htp.symm u
    rw [hcomm]; exact hclosed b (mkCoh u) hu
  have hpow := cyclic_of_pderiv_powers S
    (fun b _ => pderivIdeal b N (hN b))
    (fun b _ => pderivIdeal_leib b N (hN b))
    (⟨1, trivial⟩ : N)
    (fun b _ => Subtype.ext (by simp [pderivIdeal]))
    W₀ hgen₀ hclosed₀
  have hz_eq : Submodule.Quotient.mk z = mkCoh (locIso.symm (z.1 σ₀)) := by
    dsimp only [mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; apply Subtype.ext; funext σ
    have hσ : σ = σ₀ := Subtype.ext (orderedSubset_top_eq_id σ)
    subst hσ
    change z.1 σ₀ = locIso (locIso.symm (z.1 σ₀))
    rw [LinearEquiv.apply_symm_apply]
  rw [hz_eq]
  change locIso.symm (z.1 σ₀) ∈ W₀
  refine LocalizedModule.induction_on (fun m u => ?_) (locIso.symm (z.1 σ₀))
  obtain ⟨e, he⟩ := u.2
  have hu : u = ⟨(∏ j ∈ S, (MvPolynomial.X j : R)) ^ e,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := Subtype.ext he.symm
  subst hu
  have hm_eq : LocalizedModule.mk m ⟨(∏ j ∈ S, (MvPolynomial.X j : R)) ^ e,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ =
      m.1 • LocalizedModule.mk (⟨1, trivial⟩ : N)
        ⟨(∏ j ∈ S, (MvPolynomial.X j : R)) ^ e,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
    rw [LocalizedModule.smul'_mk (R₀ := R)]
    congr 1; apply Subtype.ext; change m.1 = m.1 * 1; rw [mul_one]
  rw [hm_eq]
  exact W₀.smul_mem m.1 (hpow e)

lemma locEquivOfEq_comm_pderivLocGen {k : Type u} [Field k] {n : Nat} (i : Fin n)
    {a b : MvPolynomial (Fin n) k} (hab : a = b)
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin n) k) P]
    [Module k P] [IsScalarTower k (MvPolynomial (Fin n) k) P]
    (dP : P →ₗ[k] P)
    (hLeib : ∀ (r : MvPolynomial (Fin n) k) (m : P),
      dP (r • m) = MvPolynomial.pderiv i r • m + r • dP m)
    (x : LocalizedModule (Submonoid.powers a) P) :
    locEquivOfEq hab P (pderivLocGen i a dP hLeib x) =
      pderivLocGen i b dP hLeib (locEquivOfEq hab P x) := by
  subst hab; rfl

/-- Bijectivity of `(idealSES X S T).delta r` when `2 ≤ (S ∩ T).card`. -/
lemma idealSES_delta_r_bijective {k : Type u} [Field k] {n : Nat}
    (S T : Finset (Fin n)) (hinter : 2 ≤ (S ∩ T).card) :
    Function.Bijective
      ((idealSES (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S T).delta (S \ T).card) := by
  let R := MvPolynomial (Fin n) k
  let x : Fin n → R := MvPolynomial.X
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  let s := S.card
  let r := (S \ T).card
  let E := idealSES x S T
  have hx : IsPermutableRegularSeq x := isPermutableRegularSeq_mvPolynomial_X n
  have hR_van : ∀ i ≠ s, Subsingleton (LocalCohomology fS R i) := fun i hi =>
    localCohomology_vanish_mixed fS ∅ R (isPermutableRegularOn_self x hx S) i (by simpa using hi)
  have hcard : r + (S ∩ T).card = s := Finset.card_sdiff_add_card_inter S T
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hmem : y ∈ LinearMap.range (E.π.onH r) := (E.exact_at_C r).symm ▸ hy
    obtain ⟨z, hz⟩ := hmem
    exact hz.symm.trans ((congrArg (E.π.onH r) (@Subsingleton.elim _ (hR_van r (by omega)) z 0)).trans (map_zero _))
  · intro w
    have hker : (w : (cechComplex fS M).H (r + 1)) ∈ LinearMap.ker (E.ι.onH (r + 1)) :=
      @Subsingleton.elim _ (hR_van (r + 1) (by omega)) _ 0
    rw [← E.exact_at_A r] at hker
    exact hker

/-- Helper: embed `LocalizedModule (powers (∏ j ∈ S \ T, X j)) (R ⧸ M)` into `Čʳ(fS; R ⧸ M)`
supported at the unique simplex `σ₀` with image `S \ T`. -/
noncomputable def singleQuotCochain {k : Type u} [Field k] {n : Nat}
    (S T : Finset (Fin n)) (σ₀ : OrderedSubset S.card (S \ T).card)
    (htp : tupleProd (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S) σ₀ =
      ∏ j ∈ S \ T, (MvPolynomial.X j : MvPolynomial (Fin n) k)) :
    LocalizedModule (Submonoid.powers (∏ j ∈ S \ T, (MvPolynomial.X j : MvPolynomial (Fin n) k)))
      (MvPolynomial (Fin n) k ⧸ idealOfSubset MvPolynomial.X T) →ₗ[MvPolynomial (Fin n) k]
      CechModule (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S)
        (MvPolynomial (Fin n) k ⧸ idealOfSubset MvPolynomial.X T) (S \ T).card := by
  classical
  let R := MvPolynomial (Fin n) k
  let fS := subsetTuple (MvPolynomial.X : Fin n → R) S
  let M := idealOfSubset (MvPolynomial.X : Fin n → R) T
  exact
    { toFun := fun u σ =>
        if h : σ = σ₀ then
          locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) u
        else 0
      map_add' := fun u₁ u₂ => by
        funext σ
        change (if h : σ = σ₀ then locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) (u₁ + u₂) else 0) =
          (if h : σ = σ₀ then locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) u₁ else 0) +
          (if h : σ = σ₀ then locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) u₂ else 0)
        split_ifs with h <;> simp [map_add]
      map_smul' := fun c u => by
        funext σ
        change (if h : σ = σ₀ then locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) (c • u) else 0) =
          c • (if h : σ = σ₀ then locEquivOfEq (htp.symm.trans (congrArg (tupleProd fS) h.symm)) (R ⧸ M) u else 0)
        split_ifs with h <;> simp [map_smul] }

lemma singleQuotCochain_mem_cocycle {k : Type u} [Field k] {n : Nat}
    (S T : Finset (Fin n)) (σ₀ : OrderedSubset S.card (S \ T).card)
    (hσ₀ : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ₀.1 j)) = S \ T)
    (htp : tupleProd (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S) σ₀ =
      ∏ j ∈ S \ T, (MvPolynomial.X j : MvPolynomial (Fin n) k))
    (u : LocalizedModule (Submonoid.powers (∏ j ∈ S \ T, (MvPolynomial.X j : MvPolynomial (Fin n) k)))
      (MvPolynomial (Fin n) k ⧸ idealOfSubset MvPolynomial.X T)) :
    singleQuotCochain S T σ₀ htp u ∈
      cechCocycle (subsetTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) S)
        (MvPolynomial (Fin n) k ⧸ idealOfSubset MvPolynomial.X T) (S \ T).card := by
  classical
  let R := MvPolynomial (Fin n) k
  let fS := subsetTuple (MvPolynomial.X : Fin n → R) S
  let M := idealOfSubset (MvPolynomial.X : Fin n → R) T
  let r := (S \ T).card
  rw [cechCocycle, LinearMap.mem_ker]
  funext τ
  change ∑ j : Fin (r + 1), ((-1 : R) ^ j.1) • faceLocMap fS (R ⧸ M) τ j (singleQuotCochain S T σ₀ htp u (faceSubset τ j)) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only [singleQuotCochain, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · have hj : Finset.univ.image (fun i => S.orderEmbOfFin rfl ((faceSubset τ j).1 i)) = S \ T := by
      rw [h]; exact hσ₀
    have hmemT : S.orderEmbOfFin rfl (τ.1 j) ∈ T := face_image_eq_sdiff_mem_T S T τ hj
    have hsub : Subsingleton (LocalizedModule (Submonoid.powers (tupleProd fS τ)) (R ⧸ M)) := by
      have hmemM : tupleProd fS τ ∈ M := by
        rw [tupleProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨S.orderEmbOfFin rfl (τ.1 j), hmemT, rfl⟩)
      refine ⟨fun a b => ?_⟩
      suffices h0 : ∀ w : LocalizedModule (Submonoid.powers (tupleProd fS τ)) (R ⧸ M), w = 0 by
        rw [h0 a, h0 b]
      intro w
      refine LocalizedModule.induction_on (fun m s' => ?_) w
      rw [← LocalizedModule.zero_mk s', LocalizedModule.mk_eq]
      refine ⟨⟨tupleProd fS τ, Submonoid.mem_powers _⟩, ?_⟩
      change tupleProd fS τ • s'.1 • m = tupleProd fS τ • s'.1 • 0
      rw [smul_zero, smul_zero, smul_comm]
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      have hz0 : Submodule.Quotient.mk (p := M) (tupleProd fS τ * q) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mul_mem_right q _ hmemM
      change s'.1 • Submodule.Quotient.mk (p := M) (tupleProd fS τ * q) = 0
      rw [hz0, smul_zero]
    exact @Subsingleton.elim _ hsub _ 0
  · rw [map_zero, smul_zero]

/-- **Part (2d) of `main`**: Tangential `D`-module cyclicity of `Hʳ⁺¹_I(M)` generated by `[inclExclCochain]`. -/
lemma part2_inclExcl_cyclic (k : Type u) [Field k] [CharZero k] (n : Nat) (S T : Finset (Fin n))
    (hinter : 2 ≤ (S ∩ T).card) :
    let R := MvPolynomial (Fin n) k
    let x : Fin n → R := MvPolynomial.X
    let fS := subsetTuple x S
    let M := idealOfSubset x T
    let r := (S \ T).card
    ∃ (hz : inclExclCochain x S T ∈ cechCocycle fS M (r + 1))
      (D : (i : { i : Fin n // i ∉ T }) →
        LocalCohomology fS M (r + 1) →ₗ[k] LocalCohomology fS M (r + 1)),
      (∀ i : { i : Fin n // i ∉ T },
        ∃ hM : ∀ m ∈ M, MvPolynomial.pderiv i.1 m ∈ M,
          ImplementsPDerivOnCoh S (r + 1) i.1 M hM (D i)) ∧
      ∀ W : Submodule R (LocalCohomology fS M (r + 1)),
        Submodule.Quotient.mk ⟨inclExclCochain x S T, hz⟩ ∈ W →
        (∀ i w, w ∈ W → D i w ∈ W) → W = ⊤ := by
  classical
  let R := MvPolynomial (Fin n) k
  let x : Fin n → R := MvPolynomial.X
  let fS := subsetTuple x S
  let M := idealOfSubset x T
  let r := (S \ T).card
  let E := idealSES x S T
  obtain ⟨hzQ', hzM', hδ_eq⟩ := idealSES_delta_quotientFundamental x S T
  let eδ : LocalCohomology fS (R ⧸ M) r ≃ₗ[R] LocalCohomology fS M (r + 1) :=
    LinearEquiv.ofBijective (E.delta r) (idealSES_delta_r_bijective S T hinter)
  let D : (i : { i : Fin n // i ∉ T }) →
      LocalCohomology fS M (r + 1) →ₗ[k] LocalCohomology fS M (r + 1) :=
    fun i => pderivCohGen fS i.1
      (pderivIdeal i.1 M (pderiv_mem_idealOfSubset_X T i.2))
      (pderivIdeal_leib i.1 M (pderiv_mem_idealOfSubset_X T i.2)) (r + 1)
  refine ⟨hzM', D, fun i => ⟨pderiv_mem_idealOfSubset_X T i.2,
    pderivCohGen_implements S (r + 1) i.1 M (pderiv_mem_idealOfSubset_X T i.2)⟩, ?_⟩
  intro W hgen hclosed
  let W' : Submodule R (LocalCohomology fS (R ⧸ M) r) := W.comap eδ.toLinearMap
  suffices hW' : W' = ⊤ by
    rw [eq_top_iff]
    intro w _
    have hmem : eδ.symm w ∈ W' := by rw [hW']; trivial
    change eδ (eδ.symm w) ∈ W at hmem
    rwa [LinearEquiv.apply_symm_apply] at hmem
  have hgen' : Submodule.Quotient.mk ⟨quotientFundamentalCochain x S T, hzQ'⟩ ∈ W' := by
    change (idealSES x S T).delta (S \ T).card (Submodule.Quotient.mk ⟨quotientFundamentalCochain x S T, hzQ'⟩) ∈ W
    rw [hδ_eq]; exact hgen
  have hclosed' : ∀ (i : Fin n) (hi : i ∉ T) (w : LocalCohomology fS (R ⧸ M) r), w ∈ W' →
      pderivCohGen fS i (pderivQuot T i hi) (pderivQuot_leib T i hi) r w ∈ W' := by
    intro i hi w hw
    change E.delta r _ ∈ W
    rw [← pderivCohGen_comm_idealSES_delta S T i hi r w]
    exact hclosed ⟨i, hi⟩ (E.delta r w) hw
  obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := existsUnique_orderedSubset_sdiff S T
  have htp : tupleProd fS σ₀ = ∏ j ∈ S \ T, MvPolynomial.X j := tupleProd_sdiff_eq_prod x S T σ₀ hσ₀
  let locIso : LocalizedModule (Submonoid.powers (∏ j ∈ S \ T, (MvPolynomial.X j : R))) (R ⧸ M) ≃ₗ[R]
      LocalizedModule (Submonoid.powers (tupleProd fS σ₀)) (R ⧸ M) :=
    locEquivOfEq htp.symm (R ⧸ M)
  let mkCoh : LocalizedModule (Submonoid.powers (∏ j ∈ S \ T, (MvPolynomial.X j : R))) (R ⧸ M) →ₗ[R]
      LocalCohomology fS (R ⧸ M) r :=
    { toFun := fun u => Submodule.Quotient.mk ⟨singleQuotCochain S T σ₀ htp u, singleQuotCochain_mem_cocycle S T σ₀ hσ₀ htp u⟩
      map_add' := fun u₁ u₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (singleQuotCochain S T σ₀ htp) u₁ u₂
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (singleQuotCochain S T σ₀ htp) c u }
  let W₀ := W'.comap mkCoh
  have hgen₀ : LocalizedModule.mk (Ideal.Quotient.mk M 1)
      ⟨∏ j ∈ S \ T, (MvPolynomial.X j : R), Submonoid.mem_powers _⟩ ∈ W₀ := by
    change mkCoh _ ∈ W'
    have heq : mkCoh (LocalizedModule.mk (Ideal.Quotient.mk M 1)
          ⟨∏ j ∈ S \ T, (MvPolynomial.X j : R), Submonoid.mem_powers _⟩) =
        Submodule.Quotient.mk ⟨quotientFundamentalCochain x S T, hzQ'⟩ := by
      dsimp only [mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; apply Subtype.ext; funext σ
      dsimp only [singleQuotCochain, LinearMap.coe_mk, AddHom.coe_mk, quotientFundamentalCochain]
      by_cases hσ : σ = σ₀
      · rw [dif_pos hσ, if_pos (by rw [hσ]; exact hσ₀)]
        have : ∀ {a b : R} (hab : a = b),
            locEquivOfEq hab (R ⧸ M) (LocalizedModule.mk (Ideal.Quotient.mk M 1) ⟨a, Submonoid.mem_powers _⟩) =
              LocalizedModule.mk (Ideal.Quotient.mk M 1) ⟨b, Submonoid.mem_powers _⟩ := by
          rintro _ _ rfl; rfl
        exact this _
      · have hne : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) ≠ S \ T :=
          fun h => hσ (hσ₀_uniq σ h)
        rw [dif_neg hσ, if_neg hne]
    rw [heq]; exact hgen'
  have hclosed₀ : ∀ (b : Fin n) (hb : b ∈ S \ T) (u : _), u ∈ W₀ →
      pderivLocGen b (∏ j ∈ S \ T, (MvPolynomial.X j : R))
        (pderivQuot T b (Finset.mem_sdiff.mp hb).2)
        (pderivQuot_leib T b (Finset.mem_sdiff.mp hb).2) u ∈ W₀ := by
    intro b hb u hu
    have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
    change mkCoh _ ∈ W'
    have hcomm : mkCoh (pderivLocGen b (∏ j ∈ S \ T, (MvPolynomial.X j : R))
          (pderivQuot T b hbT) (pderivQuot_leib T b hbT) u) =
        pderivCohGen fS b (pderivQuot T b hbT) (pderivQuot_leib T b hbT) r (mkCoh u) := by
      dsimp only [mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨hz', hD⟩ := pderivCohGen_mk fS b (pderivQuot T b hbT) (pderivQuot_leib T b hbT) r _
      rw [hD]
      congr 1; apply Subtype.ext; funext σ
      dsimp only [singleQuotCochain, LinearMap.coe_mk, AddHom.coe_mk, pderivCochainGen]
      split_ifs with hσ
      · exact locEquivOfEq_comm_pderivLocGen b _ (pderivQuot T b hbT) (pderivQuot_leib T b hbT) u
      · exact (map_zero _).symm
    rw [hcomm]; exact hclosed' b hbT (mkCoh u) hu
  have hpow := cyclic_of_pderiv_powers (S \ T)
    (fun b hb => pderivQuot T b (Finset.mem_sdiff.mp hb).2)
    (fun b hb => pderivQuot_leib T b (Finset.mem_sdiff.mp hb).2)
    (Ideal.Quotient.mk M 1)
    (fun b hb => by rw [pderivQuot_mk, Derivation.map_one_eq_zero]; rfl)
    W₀ hgen₀ hclosed₀
  rw [eq_top_iff]
  intro w _
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hz_eq : Submodule.Quotient.mk z = mkCoh (locIso.symm (z.1 σ₀)) := by
    dsimp only [mkCoh, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; apply Subtype.ext; funext σ
    dsimp only [singleQuotCochain, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hσ
    · subst hσ
      change z.1 σ = locIso (locIso.symm (z.1 σ))
      rw [LinearEquiv.apply_symm_apply]
    · have hne : Finset.univ.image (fun j => S.orderEmbOfFin rfl (σ.1 j)) ≠ S \ T :=
        fun h => hσ (hσ₀_uniq σ h)
      exact @Subsingleton.elim _ (cechModule_quot_subsingleton_of_ne_sdiff x S T σ hne) _ 0
  rw [hz_eq]
  change locIso.symm (z.1 σ₀) ∈ W₀
  refine LocalizedModule.induction_on (fun m u => ?_) (locIso.symm (z.1 σ₀))
  obtain ⟨e, he⟩ := u.2
  have hu : u = ⟨(∏ j ∈ S \ T, (MvPolynomial.X j : R)) ^ e,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := Subtype.ext he.symm
  subst hu
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
  have hm_eq : LocalizedModule.mk (Ideal.Quotient.mk M p)
        ⟨(∏ j ∈ S \ T, (MvPolynomial.X j : R)) ^ e,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ =
      p • LocalizedModule.mk (Ideal.Quotient.mk M 1)
        ⟨(∏ j ∈ S \ T, (MvPolynomial.X j : R)) ^ e,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) e⟩ := by
    rw [LocalizedModule.smul'_mk (R₀ := R)]
    congr 1
    change Submodule.Quotient.mk (p := M) p = Submodule.Quotient.mk (p := M) (p * 1)
    rw [mul_one]
  rw [hm_eq]
  exact W₀.smul_mem p (hpow e)

/-- **Part 2 of `main`**: Affine space `𝔸ⁿ` over a `CharZero` field `k`:
`H⁰ = 0`, exact `H¹` dichotomy, and `D`-module cyclicity of `Hˢ(R)` and `Hʳ⁺¹(M)`. -/
theorem part2_main (k : Type u) [Field k] [CharZero k] (n : Nat) (S T : Finset (Fin n)) :
    let R := MvPolynomial (Fin n) k
    let x : Fin n → R := MvPolynomial.X
    let fS := subsetTuple x S
    let M := idealOfSubset x T
    let s := S.card
    let r := (S \ T).card
    (S.Nonempty → Subsingleton (LocalCohomology fS M 0)) ∧
    (2 ≤ s →
      (¬ S ⊆ T → Subsingleton (LocalCohomology fS M 1)) ∧
      (∀ hST : S ⊆ T,
        ∃ (e : LocalCohomology fS M 1 ≃ₗ[R] (R ⧸ M))
          (hz : (fun (σ : OrderedSubset s 1) =>
            LocalizedModule.mk
              ⟨fS (σ.1 0), Ideal.subset_span ⟨S.orderEmbOfFin rfl (σ.1 0),
                hST (S.orderEmbOfFin_mem rfl (σ.1 0)), rfl⟩⟩
              ⟨tupleProd fS σ, Submonoid.mem_powers _⟩) ∈
            cechCocycle fS M 1),
          e (Submodule.Quotient.mk ⟨_, hz⟩) = Ideal.Quotient.mk M 1)) ∧
    (∃ (hz : fundamentalCochain x S ∈ cechCocycle fS (⊤ : Ideal R) s)
       (D : (i : Fin n) →
         LocalCohomology fS (⊤ : Ideal R) s →ₗ[k]
           LocalCohomology fS (⊤ : Ideal R) s),
      (∀ i, ImplementsPDerivOnCoh S s i (⊤ : Ideal R) (fun _ _ => trivial) (D i)) ∧
      ∀ W : Submodule R (LocalCohomology fS (⊤ : Ideal R) s),
        Submodule.Quotient.mk ⟨fundamentalCochain x S, hz⟩ ∈ W →
        (∀ i w, w ∈ W → D i w ∈ W) → W = ⊤) ∧
    (2 ≤ (S ∩ T).card →
      ∃ (hz : inclExclCochain x S T ∈ cechCocycle fS M (r + 1))
        (D : (i : { i : Fin n // i ∉ T }) →
          LocalCohomology fS M (r + 1) →ₗ[k] LocalCohomology fS M (r + 1)),
        (∀ i : { i : Fin n // i ∉ T },
          ∃ hM : ∀ m ∈ M, MvPolynomial.pderiv i.1 m ∈ M,
            ImplementsPDerivOnCoh S (r + 1) i.1 M hM (D i)) ∧
        ∀ W : Submodule R (LocalCohomology fS M (r + 1)),
          Submodule.Quotient.mk ⟨inclExclCochain x S T, hz⟩ ∈ W →
          (∀ i w, w ∈ W → D i w ∈ W) → W = ⊤) :=
  let h01 := part2_H0_H1 k n S T
  ⟨h01.1, h01.2, part2_top_cyclic k n S, fun h => part2_inclExcl_cyclic k n S T h⟩

end Part2

end OMA.P_mo_441353

theorem OMA.solution : type_of% @OMA.S_mo_441353.main :=
  ⟨OMA.P_mo_441353.part1_main, OMA.P_mo_441353.part2_main⟩
