import OMAReductions.R_arxiv_2107_02037_R1
-- Credit: @mrcoven94
-- Adapted from proofs/arxiv-2107.02037.R1.H1.lean

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial

section CharTheory

variable {K : Type} [Field K]

lemma isUnit_mk_iff {F A : K[X]} : IsUnit (AdjoinRoot.mk F A) ↔ IsCoprime A F := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot F)
    have h1 : AdjoinRoot.mk F (A * B) = AdjoinRoot.mk F 1 := by
      rw [map_mul, ← hu, hB, Units.mul_inv, map_one]
    obtain ⟨C, hC⟩ := AdjoinRoot.mk_eq_mk.1 h1
    exact ⟨B, -C, by linear_combination hC⟩
  · rintro ⟨u, v, h⟩
    have h1 : AdjoinRoot.mk F (A * u) = AdjoinRoot.mk F 1 :=
      AdjoinRoot.mk_eq_mk.2 ⟨-v, by linear_combination h⟩
    exact isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk F u, by rw [← map_mul, h1, map_one]⟩

noncomputable def red {F R : K[X]} (h : F ∣ R) : AdjoinRoot R →+* AdjoinRoot F :=
  AdjoinRoot.lift (AdjoinRoot.of F) (AdjoinRoot.root F) (by
    rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact h)

lemma red_mk {F R : K[X]} (h : F ∣ R) (A : K[X]) :
    red h (AdjoinRoot.mk R A) = AdjoinRoot.mk F A := by
  classical
  rw [red, AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

noncomputable def pull {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) :
    MulChar (AdjoinRoot R) ℂ :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (Units.map (red h).toMonoidHom))

open Classical in
lemma pull_mk {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) (A : K[X]) :
    pull h ψ (AdjoinRoot.mk R A) = if IsCoprime A R then ψ (AdjoinRoot.mk F A) else 0 := by
  split_ifs with hA
  · have hu := isUnit_mk_iff.2 hA
    rw [← hu.unit_spec, pull, MulChar.ofUnitHom_coe]
    simp [Units.coe_map, red_mk]
  · exact MulChar.map_nonunit _ (mt isUnit_mk_iff.1 hA)

open Classical in
lemma mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) :
    P ∈ UniqueFactorizationMonoid.normalizedFactors R := Multiset.mem_toFinset.1 h

open Classical in
lemma monic_of_mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) : P.Monic :=
  monic_of_mem_normalizedFactors (mem_primeDivisors h)

open Classical in
lemma dvd_of_mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) : P ∣ R :=
  UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (mem_primeDivisors h)

lemma isCoprime_of_forall {R X : K[X]} (hR : R ≠ 0)
    (H : ∀ P ∈ primeDivisors R, ¬ P ∣ X) : IsCoprime X R := by
  classical
  apply isCoprime_of_irreducible_dvd (fun h0 => hR h0.2)
  intro Q hQ hQX hQR
  obtain ⟨P, hP, hQP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hR hQ hQR
  exact H P (Multiset.mem_toFinset.2 hP) (hQP.symm.dvd.trans hQX)

lemma not_dvd_of_isCoprime {R X P : K[X]} (hX : IsCoprime X R) (hP : P ∈ primeDivisors R) :
    ¬ P ∣ X := fun h =>
  (irreducible_of_mem_primeDivisors hP).not_isUnit (hX.isUnit_of_dvd' h (dvd_of_mem_primeDivisors hP))

lemma exists_coprime_lift {F R : K[X]} (hR : R ≠ 0) {A : K[X]} (hA : IsCoprime A F) :
    ∃ t : K[X], IsCoprime (A + F * t) R := by
  classical
  refine ⟨∏ P ∈ (primeDivisors R).filter (fun P => ¬ P ∣ A), P, isCoprime_of_forall hR ?_⟩
  intro P hP hPX
  have hPirr := irreducible_of_mem_primeDivisors hP
  by_cases hPF : P ∣ F
  · have : P ∣ A := (dvd_add_left (dvd_mul_of_dvd_left hPF _)).1 hPX
    exact hPirr.not_isUnit (hA.isUnit_of_dvd' this hPF)
  · by_cases hPA : P ∣ A
    · have hFt := (dvd_add_right hPA).1 hPX
      rcases hPirr.prime.dvd_or_dvd hFt with h1 | h1
      · exact hPF h1
      · obtain ⟨P', hP', hPP'⟩ := (Prime.dvd_finsetProd_iff hPirr.prime _).1 h1
        rw [Finset.mem_filter] at hP'
        have hass := hPirr.associated_of_dvd (irreducible_of_mem_primeDivisors hP'.1) hPP'
        exact hP'.2 (hass.symm.dvd.trans hPA)
    · have hPt : P ∣ ∏ P ∈ (primeDivisors R).filter (fun P => ¬ P ∣ A), P :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hP, hPA⟩)
      exact hPA ((dvd_add_left (dvd_mul_of_dvd_right hPt F)).1 hPX)

lemma units_map_red_surjective {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) :
    Function.Surjective (Units.map (red h).toMonoidHom) := by
  classical
  intro v
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (v : AdjoinRoot F)
  have hAc : IsCoprime A F := isUnit_mk_iff.1 (hA ▸ v.isUnit)
  obtain ⟨t, ht⟩ := exists_coprime_lift hR hAc
  refine ⟨(isUnit_mk_iff.2 ht).unit, Units.ext ?_⟩
  simp [Units.coe_map, red_mk, AdjoinRoot.mk_self, hA]

lemma pull_injective {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) : Function.Injective (pull h) := by
  classical
  intro ψ ψ' hψ
  refine MulChar.ext fun v => ?_
  obtain ⟨u, rfl⟩ := units_map_red_surjective hR h v
  have := congrArg (fun χ : MulChar (AdjoinRoot R) ℂ => χ (u : AdjoinRoot R)) hψ
  simpa [pull, MulChar.ofUnitHom_coe, MulChar.coe_toUnitHom] using this

def Triv {R : K[X]} (χ : MulChar (AdjoinRoot R) ℂ) (G : K[X]) : Prop :=
  ∀ A : K[X], IsCoprime A R → G ∣ A - 1 → χ (AdjoinRoot.mk R A) = 1

lemma triv_pull {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) : Triv (pull h ψ) F := by
  classical
  intro A hA hFA
  rw [pull_mk, if_pos hA]
  have : AdjoinRoot.mk F A = 1 := by
    rw [← map_one (AdjoinRoot.mk F)]
    exact AdjoinRoot.mk_eq_mk.2 hFA
  rw [this, map_one]

lemma triv_mono {R G G' : K[X]} {χ : MulChar (AdjoinRoot R) ℂ} (hG : G ∣ G') (h : Triv χ G) :
    Triv χ G' := fun A hA hGA => h A hA (hG.trans hGA)

lemma exists_pull_of_triv {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) {χ : MulChar (AdjoinRoot R) ℂ}
    (ht : Triv χ F) : ∃ ψ, pull h ψ = χ := by
  classical
  set f := Units.map (red h).toMonoidHom with hf
  have hsurj := units_map_red_surjective hR h
  have hker : f.ker ≤ χ.toUnitHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot R)
    have hAc : IsCoprime A R := isUnit_mk_iff.1 (hA ▸ u.isUnit)
    have h1 : AdjoinRoot.mk F A = 1 := by
      have := congrArg Units.val hu
      simpa [hf, Units.coe_map, ← hA, red_mk] using this
    have hFA : F ∣ A - 1 := by
      rw [← map_one (AdjoinRoot.mk F)] at h1
      exact AdjoinRoot.mk_eq_mk.1 h1
    apply Units.ext
    rw [MulChar.coe_toUnitHom, ← hA, ht A hAc hFA, Units.val_one]
  refine ⟨MulChar.ofUnitHom (f.liftOfSurjective hsurj ⟨χ.toUnitHom, hker⟩), MulChar.ext fun u => ?_⟩
  have : f u = Units.map (red h).toMonoidHom u := rfl
  rw [pull, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom,
    MulChar.ofUnitHom_coe, ← this, MonoidHom.liftOfRightInverse_comp_apply, MulChar.coe_toUnitHom]

lemma isCoprime_of_mem_primeDivisors {R P Q : K[X]} (hP : P ∈ primeDivisors R)
    (hQ : Q ∈ primeDivisors R) (hPQ : P ≠ Q) : IsCoprime P Q := by
  classical
  rw [Irreducible.coprime_iff_not_dvd (irreducible_of_mem_primeDivisors hP)]
  intro hdvd
  apply hPQ
  have hass := (irreducible_of_mem_primeDivisors hP).associated_of_dvd
    (irreducible_of_mem_primeDivisors hQ) hdvd
  exact eq_of_monic_of_associated (monic_of_mem_primeDivisors hP) (monic_of_mem_primeDivisors hQ) hass

lemma isCoprime_prod_of_not_mem {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (hPs : P ∉ s) : IsCoprime (∏ Q ∈ s, Q) P := by
  classical
  refine IsCoprime.prod_left fun Q hQ => (isCoprime_of_mem_primeDivisors (hs hQ) hP ?_)
  rintro rfl
  exact hPs hQ

lemma triv_decomp {R : K[X]} (hR : R ≠ 0) (χ : MulChar (AdjoinRoot R) ℂ) (s : Finset K[X])
    (hs : s ⊆ primeDivisors R) :
    ∀ M : K[X], M * ∏ P ∈ s, P = R → (∀ P ∈ s, ∀ G : K[X], G * P = R → Triv χ G) → Triv χ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M hM _ A _ hMA
    rw [Finset.prod_empty, mul_one] at hM
    subst hM
    have : AdjoinRoot.mk M A = 1 := by
      rw [← map_one (AdjoinRoot.mk M)]
      exact AdjoinRoot.mk_eq_mk.2 hMA
    rw [this, map_one]
  | insert P s₀ hPs ih =>
    intro M hM hT A hA hMA
    have hs₀ : s₀ ⊆ primeDivisors R := fun Q hQ => hs (Finset.mem_insert_of_mem hQ)
    have hP : P ∈ primeDivisors R := hs (Finset.mem_insert_self P s₀)
    rw [Finset.prod_insert hPs] at hM
    obtain ⟨t, ht⟩ := hMA
    obtain ⟨α, β, hαβ⟩ := isCoprime_prod_of_not_mem hs₀ hP hPs
    set E₀ := ∏ Q ∈ s₀, Q
    have hvw : R ∣ (1 + M * E₀ * (α * t)) * (1 + M * P * (β * t)) - A := ⟨M * α * β * t ^ 2, by
      rw [← hM]
      linear_combination (M * t) * hαβ - ht⟩
    have hcop : IsCoprime ((1 + M * E₀ * (α * t)) * (1 + M * P * (β * t))) R := by
      obtain ⟨c, hc⟩ := hvw
      have : (1 + M * E₀ * (α * t)) * (1 + M * P * (β * t)) = A + R * c := by
        linear_combination hc
      rw [this]
      exact hA.add_mul_left_left c
    have hv : χ (AdjoinRoot.mk R (1 + M * E₀ * (α * t))) = 1 :=
      hT P (Finset.mem_insert_self P s₀) (M * E₀) (by rw [← hM]; ring) _ hcop.of_mul_left_left
        ⟨α * t, by ring⟩
    have hw : χ (AdjoinRoot.mk R (1 + M * P * (β * t))) = 1 :=
      ih hs₀ (M * P) (by rw [← hM]; ring)
        (fun Q hQ G hG => hT Q (Finset.mem_insert_of_mem hQ) G hG) _ hcop.of_mul_left_right
        ⟨β * t, by ring⟩
    have heq : AdjoinRoot.mk R A =
        AdjoinRoot.mk R ((1 + M * E₀ * (α * t)) * (1 + M * P * (β * t))) := AdjoinRoot.mk_eq_mk.2 (by
      obtain ⟨c, hc⟩ := hvw
      exact ⟨-c, by linear_combination -hc⟩)
    rw [heq, map_mul, map_mul, hv, hw, mul_one]

end CharTheory

section Prim

variable {K : Type} [Field K]

lemma divByMonic_mul_eq {R P : K[X]} (hP : P.Monic) (h : P ∣ R) : (R /ₘ P) * P = R := by
  classical
  have := modByMonic_add_div R P
  rw [(modByMonic_eq_zero_iff_dvd hP).2 h, zero_add] at this
  rw [mul_comm]
  exact this

lemma monic_divByMonic_of_dvd {R P : K[X]} (hR : R.Monic) (hP : P.Monic) (h : P ∣ R) :
    (R /ₘ P).Monic := by
  classical
  have h1 : (R /ₘ P * P).Monic := by rw [divByMonic_mul_eq hP h]; exact hR
  exact hP.of_mul_monic_right h1

lemma divByMonic_eq_of_mul_eq {R P G : K[X]} (hP : P.Monic) (h : G * P = R) : R /ₘ P = G := by
  classical
  rw [← h, mul_comm]
  exact mul_divByMonic_cancel_left G hP

lemma prod_dvd_of_subset {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    ∏ P ∈ s, P ∣ R := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ fun P hP => dvd_of_mem_primeDivisors (hs hP)
  intro P hP Q hQ hPQ
  exact isCoprime_of_mem_primeDivisors (hs hP) (hs hQ) hPQ

lemma monic_prod_primes {R : K[X]} (s : Finset K[X]) (hs : s ⊆ primeDivisors R) :
    (∏ P ∈ s, P).Monic :=
  monic_prod_of_monic _ _ fun _ hP => monic_of_mem_primeDivisors (hs hP)

lemma isPrimitive_iff {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) :
    S_arxiv_2107_02037.IsPrimitive χ ↔ ∀ P ∈ primeDivisors R, ¬ Triv χ (R /ₘ P) := by
  classical
  constructor
  · intro hprim P hP htriv
    have hPm := monic_of_mem_primeDivisors hP
    have hPR := dvd_of_mem_primeDivisors hP
    have hdvd : R /ₘ P ∣ R := ⟨P, (divByMonic_mul_eq hPm hPR).symm⟩
    obtain ⟨ψ, hψ⟩ := exists_pull_of_triv hR.ne_zero hdvd htriv
    apply hprim
    refine ⟨R /ₘ P, monic_divByMonic_of_dvd hR hPm hPR, ?_, hdvd, ψ, fun A hA => ?_⟩
    · rw [natDegree_divByMonic R hPm]
      have := (irreducible_of_mem_primeDivisors hP).natDegree_pos
      have := natDegree_le_of_dvd hPR hR.ne_zero
      omega
    · rw [← hψ, pull_mk, if_pos hA]
  · rintro h ⟨S, hSm, hSdeg, ⟨Q, hQ⟩, χ₁, hχ₁⟩
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hR.ne_zero hQ
    have hQu : ¬ IsUnit Q := by
      intro hu
      have := natDegree_eq_zero_of_isUnit hu
      rw [hQ, natDegree_mul hSm.ne_zero hQ0, this, add_zero] at hSdeg
      exact lt_irrefl _ hSdeg
    obtain ⟨P₀, hP₀, hP₀Q⟩ := WfDvdMonoid.exists_irreducible_factor hQu hQ0
    obtain ⟨P, hP, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hR.ne_zero hP₀
      (hP₀Q.trans ⟨S, by rw [hQ]; ring⟩)
    obtain ⟨Q', hQ'⟩ := hass.symm.dvd.trans hP₀Q
    have hPmem : P ∈ primeDivisors R := Multiset.mem_toFinset.2 hP
    apply h P hPmem
    intro A hA hdiv
    have hRP : R /ₘ P = S * Q' :=
      divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors hPmem) (by rw [hQ, hQ']; ring)
    rw [hRP] at hdiv
    have hSA : S ∣ A - 1 := (dvd_mul_right S Q').trans hdiv
    rw [hχ₁ A hA]
    have : AdjoinRoot.mk S A = 1 := by
      rw [← map_one (AdjoinRoot.mk S)]
      exact AdjoinRoot.mk_eq_mk.2 hSA
    rw [this, map_one]

lemma triv_prod_iff {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) {s : Finset K[X]}
    (hs : s ⊆ primeDivisors R) :
    Triv χ (R /ₘ ∏ P ∈ s, P) ↔ ∀ P ∈ s, Triv χ (R /ₘ P) := by
  classical
  have hE := monic_prod_primes s hs
  have hER := divByMonic_mul_eq hE (prod_dvd_of_subset hs)
  constructor
  · intro ht P hP
    refine triv_mono ⟨∏ Q ∈ s.erase P, Q, ?_⟩ ht
    refine divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors (hs hP)) ?_
    rw [mul_assoc, Finset.prod_erase_mul _ _ hP]
    exact hER
  · intro ht
    refine triv_decomp hR.ne_zero χ s hs _ hER fun P hP G hG => ?_
    have := divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors (hs hP)) hG
    rw [← this]
    exact ht P hP

open Classical in
lemma indicator_prim {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) :
    (if S_arxiv_2107_02037.IsPrimitive χ then (1 : ℝ) else 0) =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        (if Triv χ (R /ₘ ∏ P ∈ s, P) then 1 else 0) := by
  have h1 : (if S_arxiv_2107_02037.IsPrimitive χ then (1 : ℝ) else 0) =
      ∏ P ∈ primeDivisors R, (-(if Triv χ (R /ₘ P) then (1 : ℝ) else 0) + 1) := by
    have : ∀ P ∈ primeDivisors R, (-(if Triv χ (R /ₘ P) then (1 : ℝ) else 0) + 1) =
        if ¬ Triv χ (R /ₘ P) then 1 else 0 := by
      intro _ _
      split_ifs <;> simp_all
    rw [Finset.prod_congr rfl this, Finset.prod_boole]
    exact if_congr (isPrimitive_iff hR χ) rfl rfl
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 1
  exact if_congr (triv_prod_iff hR χ (Finset.mem_powerset.1 hs)).symm rfl rfl

open Classical in
lemma sum_prim_eq {R : K[X]} (hR : R.Monic) [Fintype (MulChar (AdjoinRoot R) ℂ)]
    (g : MulChar (AdjoinRoot R) ℂ → ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ => S_arxiv_2107_02037.IsPrimitive χ), g χ =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        ∑ χ ∈ Finset.univ.filter (fun χ => Triv χ (R /ₘ ∏ P ∈ s, P)), g χ := by
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have := congrArg (· * g χ) (indicator_prim hR χ)
  simp only [Finset.sum_mul] at this
  rw [ite_mul, one_mul, zero_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

open Classical in
lemma sum_triv_eq {R F : K[X]} (hR : R ≠ 0) (h : F ∣ R) [Fintype (MulChar (AdjoinRoot R) ℂ)]
    [Fintype (MulChar (AdjoinRoot F) ℂ)] (g : MulChar (AdjoinRoot R) ℂ → ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ => Triv χ F), g χ = ∑ ψ, g (pull h ψ) := by
  have himg : Finset.univ.filter (fun χ => Triv χ F) = Finset.univ.image (pull h) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      exact exists_pull_of_triv hR h ht
    · rintro ⟨ψ, rfl⟩
      exact triv_pull h ψ
  rw [himg, Finset.sum_image fun ψ _ ψ' _ hψ => pull_injective hR h hψ]

end Prim

section Orth

variable {K : Type} [Field K]

open Classical in
lemma sum_mulChar_eq {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] (a : M) :
    ∑ ψ : MulChar M ℂ, ψ a = if a = 1 then (Nat.card Mˣ : ℂ) else 0 := by
  have : NeZero ((Monoid.exponent Mˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with ha
  · rw [ha]
    simp only [MulChar.map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

open Classical in
lemma sum_mulChar_mul_star {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] {a b : M}
    (hb : IsUnit b) :
    ∑ ψ : MulChar M ℂ, ψ a * star (ψ b) = if a = b then (Nat.card Mˣ : ℂ) else 0 := by
  have : ∀ ψ : MulChar M ℂ, ψ a * star (ψ b) = ψ (a * Ring.inverse b) := by
    intro ψ
    rw [MulChar.star_apply', MulChar.inv_apply, map_mul]
  simp_rw [this]
  rw [sum_mulChar_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (· * b) h
    simp only [one_mul, mul_assoc, Ring.inverse_mul_cancel _ hb, mul_one] at this
    exact this
  · rintro rfl
    exact Ring.mul_inverse_cancel _ hb

open Classical in
lemma sum_norm_sq {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (a : ι → M) (ha : ∀ i ∈ S, IsUnit (a i)) :
    ∑ ψ : MulChar M ℂ, ‖∑ i ∈ S, (c i : ℂ) * ψ (a i)‖ ^ 2 =
      (Nat.card Mˣ : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if a i = a j then c i * c j else 0 := by
  have key : ∀ ψ : MulChar M ℂ, ((‖∑ i ∈ S, (c i : ℂ) * ψ (a i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ((c i * c j : ℝ) : ℂ) * (ψ (a i) * star (ψ (a j))) := by
    intro ψ
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, sum_mulChar_mul_star (ha j hj)]
  split_ifs <;> push_cast <;> ring

end Orth

section Moment

variable {K : Type} [Field K] [Fintype K]

noncomputable def wt (K : Type) [Field K] [Fintype K] (A : K[X]) : ℝ :=
  ((Real.sqrt (Fintype.card K)) ^ A.natDegree)⁻¹

open Classical in
noncomputable def Mon (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  (Finset.range m).biUnion (monicOfDegree K)

lemma mem_Mon {m : ℕ} {A : K[X]} : A ∈ Mon K m ↔ A.Monic ∧ A.natDegree < m := by
  classical
  rw [Mon, Finset.mem_biUnion]
  constructor
  · rintro ⟨n, hn, hA⟩
    obtain ⟨h1, h2⟩ := mem_monicOfDegree.1 hA
    exact ⟨h1, h2 ▸ Finset.mem_range.1 hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨A.natDegree, Finset.mem_range.2 h2, mem_monicOfDegree.2 ⟨h1, rfl⟩⟩

lemma sum_Mon {M : Type*} [AddCommMonoid M] (m : ℕ) (f : K[X] → M) :
    ∑ A ∈ Mon K m, f A = ∑ n ∈ Finset.range m, ∑ A ∈ monicOfDegree K n, f A := by
  classical
  rw [Mon, Finset.sum_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.2 fun A ha hb => hab ?_
  rw [← (mem_monicOfDegree.1 ha).2, (mem_monicOfDegree.1 hb).2]

lemma finite_adjoinRoot {F : K[X]} (hF : F.Monic) : Finite (AdjoinRoot F) := by
  classical
  have := (AdjoinRoot.powerBasis' hF).finite
  exact Module.finite_of_finite K

omit [Fintype K] in
open Classical in
lemma finsum_prim {R : K[X]} [Fintype (MulChar (AdjoinRoot R) ℂ)] (g : DirichletChar R → ℝ) :
    ∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ), g χ =
      ∑ χ ∈ Finset.univ.filter (fun χ => S_arxiv_2107_02037.IsPrimitive χ), g χ := by
  rw [Finset.sum_filter, ← finsum_eq_sum_of_fintype]
  exact finsum_congr fun χ => finsum_eq_if

omit [Fintype K] in
lemma quo_dvd {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    R /ₘ ∏ P ∈ s, P ∣ R :=
  ⟨∏ P ∈ s, P, (divByMonic_mul_eq (monic_prod_primes s hs) (prod_dvd_of_subset hs)).symm⟩

omit [Fintype K] in
lemma quo_monic {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (R /ₘ ∏ P ∈ s, P).Monic :=
  monic_divByMonic_of_dvd hR (monic_prod_primes s hs) (prod_dvd_of_subset hs)

theorem phiStar_eq {R : K[X]} (hR : R.Monic) :
    (phiStar R : ℝ) = ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
      (Nat.card (AdjoinRoot (R /ₘ ∏ P ∈ s, P))ˣ : ℝ) := by
  classical
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  have h1 : (phiStar R : ℝ) =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletChar R => S_arxiv_2107_02037.IsPrimitive χ),
        (1 : ℝ) := by
    unfold phiStar
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_one]
  rw [h1, sum_prim_eq hR]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  congr 1
  have hF := quo_monic hR hs'
  have := finite_adjoinRoot hF
  let _ : Fintype (MulChar (AdjoinRoot (R /ₘ ∏ P ∈ s, P)) ℂ) := Fintype.ofFinite _
  rw [sum_triv_eq hR.ne_zero (quo_dvd hs')]
  have : NeZero ((Monoid.exponent (AdjoinRoot (R /ₘ ∏ P ∈ s, P))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]

end Moment

end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

omit [Fintype K] in
lemma twist_invariant [Fintype (AdjoinRoot R)] (χ : DirichletChar R)
    (f : AdjoinRoot R → ℂ) {a : AdjoinRoot R} (ha : IsUnit a) :
    (∑ x, χ x * f x) = χ a * ∑ x, χ x * f (a * x) := by
  classical
  symm
  rw [Finset.mul_sum]
  have hb : Function.Bijective (fun x => a * x) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x => Ring.inverse a * x, ?_, ?_⟩
    · intro x
      dsimp
      rw [← mul_assoc, Ring.inverse_mul_cancel _ ha, one_mul]
    · intro x
      dsimp
      rw [← mul_assoc, Ring.mul_inverse_cancel _ ha, one_mul]
  exact Fintype.sum_bijective _ hb _ _ fun x => by rw [map_mul, mul_assoc]

omit [Fintype K] in
lemma twist [Fintype (AdjoinRoot R)] (hR : R.Monic) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) (f : AdjoinRoot R → ℂ) (A : K[X]) :
    (∑ x, χ x * f (AdjoinRoot.mk R A * x)) =
      star (χ (AdjoinRoot.mk R A)) * ∑ x, χ x * f x := by
  classical
  by_cases ha : IsUnit (AdjoinRoot.mk R A)
  · rw [twist_invariant χ f ha, ← mul_assoc, MulChar.star_apply', MulChar.inv_apply,
      ← map_mul, Ring.inverse_mul_cancel _ ha, map_one, one_mul]
  rw [MulChar.map_nonunit χ ha, star_zero, zero_mul]
  have hc := mt (isUnit_mk_iff (F := R) (A := A)).2 ha
  obtain ⟨P,hP,hPA⟩ : ∃ P ∈ primeDivisors R, P ∣ A := by
    by_contra! h
    exact hc (isCoprime_of_forall hR.ne_zero h)
  have hv := (isPrimitive_iff hR χ).1 hp P hP
  unfold Triv at hv
  push Not at hv
  obtain ⟨B,hB,hdiv,hn⟩ := hv
  have hab : AdjoinRoot.mk R A * AdjoinRoot.mk R B = AdjoinRoot.mk R A := by
    rw [← map_mul, AdjoinRoot.mk_eq_mk, ← mul_sub_one]
    have hd := mul_dvd_mul hPA hdiv
    rwa [mul_comm P, divByMonic_mul_eq (monic_of_mem_primeDivisors hP)
      (dvd_of_mem_primeDivisors hP)] at hd
  have he := twist_invariant χ (fun x => f (AdjoinRoot.mk R A * x)) (isUnit_mk_iff.2 hB)
  simp only [← mul_assoc, hab] at he
  exact eq_zero_of_mul_eq_self_left hn he.symm

omit [Fintype K] in
lemma low_mk (hR : R.Monic) {A : K[X]} (ha : A.natDegree < R.natDegree) :
    AdjoinRoot.modByMonicHom hR (AdjoinRoot.mk R A) = A := by
  classical
  rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hR, degree_eq_natDegree hR.ne_zero]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast ha)

open Classical in
lemma residue_sum [Fintype (AdjoinRoot R)] (hR : R.Monic) (hn : 0 < R.natDegree)
    (g : AdjoinRoot R → ℂ) (hg : g 0 = 0) :
    ∑ x, g x = ∑ M ∈ Mon K R.natDegree, ∑ c : Kˣ, g (AdjoinRoot.mk R (C (c : K) * M)) := by
  classical
  let p := AdjoinRoot.modByMonicHom hR
  have hr : R ≠ 1 := by rintro rfl; simp at hn
  have hdeg (x : AdjoinRoot R) : (p x).natDegree < R.natDegree := by
    obtain ⟨B,rfl⟩ := AdjoinRoot.mk_surjective x
    exact natDegree_modByMonic_lt B hR hr
  have hc (x : AdjoinRoot R) (hx : x ≠ 0) : (p x).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    intro he
    apply hx
    rw [← AdjoinRoot.mk_leftInverse hR x, show AdjoinRoot.modByMonicHom hR x = 0 from he, map_zero]
  have hz := Finset.sum_erase_eq_sub (f := g) (Finset.mem_univ (0 : AdjoinRoot R))
  rw [hg, sub_zero] at hz
  rw [← hz]
  symm
  rw [← Finset.sum_product']
  let i := fun z : K[X] × Kˣ => AdjoinRoot.mk R (C (z.2 : K) * z.1)
  have he (z : K[X] × Kˣ) (hz : z.1 ∈ Mon K R.natDegree) :
      p (i z) = C (z.2 : K) * z.1 :=
    low_mk hR (by rw [natDegree_C_mul z.2.ne_zero]; exact (mem_Mon.1 hz).2)
  refine Finset.sum_nbij i ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have hm := (Finset.mem_product.1 hz).1
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    have hu := he z hm
    rw [h, map_zero] at hu
    exact (mul_ne_zero (C_ne_zero.mpr z.2.ne_zero) (mem_Mon.1 hm).1.ne_zero) hu.symm
  · intro z hz w hw e
    have hz' := (Finset.mem_product.1 hz).1
    have hw' := (Finset.mem_product.1 hw).1
    have ha := congrArg p e
    rw [he z hz', he w hw'] at ha
    have h := congrArg leadingCoeff ha
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
      (mem_Mon.1 hz').1.leadingCoeff, (mem_Mon.1 hw').1.leadingCoeff, mul_one, mul_one] at h
    rw [← h] at ha
    exact Prod.ext (mul_left_cancel₀ (C_ne_zero.mpr z.2.ne_zero) ha) (Units.ext h)
  · intro x hx
    have hu := hc x (Finset.mem_erase.1 hx).1
    refine ⟨(C (p x).leadingCoeff⁻¹ * p x, Units.mk0 _ hu),
      Finset.mem_product.2 ⟨mem_Mon.2 ⟨monic_C_mul_of_mul_leadingCoeff_eq_one
        (inv_mul_cancel₀ hu), ?_⟩, Finset.mem_univ _⟩, ?_⟩
    · rw [natDegree_C_mul (inv_ne_zero hu)]
      exact hdeg x
    · simp only [i, Units.val_mk0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      exact AdjoinRoot.mk_leftInverse hR x

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def delta (x : K) : ℂ := if x = 1 then 1 else 0
def top (hR : R.Monic) (x : AdjoinRoot R) : K :=
  (AdjoinRoot.modByMonicHom hR x).coeff (R.natDegree - 1)
def test (hR : R.Monic) (x : AdjoinRoot R) : ℂ :=
  delta (top hR x) - delta (top hR x + 1)

omit [Fintype K] in
open Classical in
lemma top_mul (hR : R.Monic) {A B : K[X]} (h : A.natDegree + B.natDegree < R.natDegree) :
    top hR (AdjoinRoot.mk R A * AdjoinRoot.mk R B) =
      if A.natDegree + B.natDegree = R.natDegree - 1 then
        A.leadingCoeff * B.leadingCoeff else 0 := by
  have hm := natDegree_mul_le (p := A) (q := B)
  rw [top, ← map_mul, low_mk hR (hm.trans_lt h)]
  split_ifs with e
  · rw [← e, coeff_mul_degree_add_degree]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma sum_test_zero (hR : R.Monic) (n : ℕ) {B : K[X]} (hb : B.natDegree < R.natDegree)
    (hb0 : B ≠ 0) (h : R.natDegree ≤ n + B.natDegree) :
    ∑ A ∈ monicOfDegree K n, test hR (AdjoinRoot.mk R A * AdjoinRoot.mk R B) = 0 := by
  classical
  let k := R.natDegree - 1 - B.natDegree
  let D : K[X] := C B.leadingCoeff⁻¹ * X ^ k
  have hd : D.natDegree = k := by
    unfold D
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hb0)),
      natDegree_X_pow]
  have ht : top hR (AdjoinRoot.mk R D * AdjoinRoot.mk R B) = 1 := by
    have he : D.natDegree + B.natDegree = R.natDegree - 1 := by unfold k at *; omega
    rw [top_mul hR (by omega), if_pos he]
    simp only [D, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hb0)
  have shift {P A : K[X]} (hp : P.natDegree = k) (ha : A ∈ monicOfDegree K n) :
      A + P ∈ monicOfDegree K n := by
    obtain ⟨hm,hn⟩ := mem_monicOfDegree.1 ha
    have hlt : P.degree < A.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast (show P.natDegree < A.natDegree by unfold k at *; omega)
    exact mem_monicOfDegree.2 ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hn⟩
  unfold test
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  symm
  refine Finset.sum_nbij' (· + D) (· + -D) (fun _ => shift hd)
    (fun _ => shift (by rw [natDegree_neg, hd])) (fun _ _ => by abel)
    (fun _ _ => by abel) (fun A _ => ?_)
  rw [map_add, add_mul, top, top, map_add, coeff_add, ← ht]
  rfl

open Classical in
lemma sum_test (hR : R.Monic) {m n : ℕ} (hm : m + n + 1 = R.natDegree)
    {B : K[X]} (hb : B.natDegree < R.natDegree) (hb0 : B ≠ 0) :
    ∑ A ∈ monicOfDegree K n, test hR (AdjoinRoot.mk R A * AdjoinRoot.mk R B) =
      (Fintype.card K : ℂ) ^ n *
        (if B.natDegree = m then delta B.leadingCoeff else if B.natDegree < m then -1 else 0) := by
  by_cases h : m < B.natDegree
  · rw [sum_test_zero hR n hb hb0 (by omega), if_neg h.ne', if_neg (not_lt.mpr h.le), mul_zero]
  have hh : (Fintype.card K : ℂ) ^ n = ((monicOfDegree K n).card : ℂ) := by
    rw [card_monicOfDegree, Nat.cast_pow]
  rw [hh, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun A ha => ?_
  obtain ⟨ham,han⟩ := mem_monicOfDegree.1 ha
  rw [test, top_mul hR (by omega), ham.leadingCoeff, one_mul]
  by_cases he : B.natDegree = m
  · rw [if_pos he, if_pos (by omega : A.natDegree + B.natDegree = R.natDegree - 1)]
    simp [delta, leadingCoeff_ne_zero.mpr hb0]
  · rw [if_neg he, if_pos (by omega : B.natDegree < m),
      if_neg (by omega : A.natDegree + B.natDegree ≠ R.natDegree - 1)]
    simp [delta]

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def coeffL (χ : DirichletChar R) (n : ℕ) : ℂ :=
  ∑ A ∈ monicOfDegree K n, χ (AdjoinRoot.mk R A)

open Classical in
def paritySum (χ : DirichletChar R) : ℂ :=
  ∑ c : Kˣ, χ (AdjoinRoot.mk R (C (c : K)))

lemma parity_cases (χ : DirichletChar R) :
    paritySum χ = 0 ∨ paritySum χ = (Fintype.card K : ℂ) - 1 := by
  classical
  by_cases h : ∀ c : Kˣ, χ (AdjoinRoot.mk R (C (c : K))) = 1
  · right
    simp only [paritySum, h, Finset.sum_const, Finset.card_univ, nsmul_one,
      Fintype.card_units, Nat.cast_sub (show 1 ≤ Fintype.card K from Fintype.card_pos), Nat.cast_one]
  push Not at h
  obtain ⟨c,hc⟩ := h
  left
  apply eq_zero_of_mul_eq_self_left hc
  rw [paritySum, Finset.mul_sum]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective c) _ _
    (fun d => by simp only [Units.val_mul, map_mul])

lemma primitive_zero (hR : R.Monic) (hn : 0 < R.natDegree) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) :
    χ 0 = 0 ∧ paritySum χ * (∑ i ∈ Finset.range R.natDegree, coeffL χ i) = 0 := by
  classical
  have hz : χ 0 = 0 := by
    rw [← map_zero (AdjoinRoot.mk R)]
    apply MulChar.map_nonunit
    rw [isUnit_mk_iff, isCoprime_zero_left]
    intro h
    exact hn.ne' (natDegree_eq_zero_of_isUnit h)
  refine ⟨hz, ?_⟩
  have := finite_adjoinRoot hR
  let _ : Fintype (AdjoinRoot R) := Fintype.ofFinite _
  have he := twist hR hp (fun _ => 1) 0
  simp only [map_zero, hz, star_zero, zero_mul, mul_one] at he
  rw [residue_sum hR hn χ hz, sum_Mon] at he
  simp only [map_mul, ← Finset.sum_mul, ← Finset.mul_sum] at he
  exact he

open Classical in
lemma monic_transform (hR : R.Monic) {χ : DirichletChar R}
    {m n : ℕ} (hm : m + n + 1 = R.natDegree)
    {B : K[X]} (hb : B ∈ Mon K R.natDegree) :
    (∑ c : Kˣ, χ (AdjoinRoot.mk R (C (c : K) * B)) *
      ∑ A ∈ monicOfDegree K n, test hR (AdjoinRoot.mk R A * AdjoinRoot.mk R (C (c : K) * B))) =
    (Fintype.card K : ℂ) ^ n *
      ((if B.natDegree = m then χ (AdjoinRoot.mk R B) else 0) -
       (if B.natDegree < m then paritySum χ * χ (AdjoinRoot.mk R B) else 0)) := by
  obtain ⟨bm,bd⟩ := mem_Mon.1 hb
  have aux (c : Kˣ) := sum_test hR hm
    (show (C (c : K) * B).natDegree < R.natDegree by rw [natDegree_C_mul c.ne_zero]; exact bd)
    (mul_ne_zero (C_ne_zero.mpr c.ne_zero) bm.ne_zero)
  simp only [aux]
  have hd (c : Kˣ) : (C (c : K) * B).natDegree = B.natDegree := natDegree_C_mul c.ne_zero
  simp only [hd, leadingCoeff_mul, leadingCoeff_C,
    bm.leadingCoeff, mul_one, map_mul]
  by_cases h : B.natDegree = m
  · simp only [if_pos h, if_neg (not_lt.mpr h.ge), sub_zero]
    rw [Finset.sum_eq_single (1 : Kˣ)]
    · simp [delta, mul_comm]
    · intro c _ hc
      have hne : (c : K) ≠ 1 := fun he => hc (Units.ext he)
      simp [delta, hne]
    · simp
  by_cases hl : B.natDegree < m
  · simp only [if_neg h, if_pos hl, zero_sub, ← Finset.sum_mul, paritySum]
    ring
  simp [h,hl]

lemma reflect_coeff (hR : R.Monic) (hn : 0 < R.natDegree) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) :
    ∃ t : ℂ, ∀ m n : ℕ, m + n + 1 = R.natDegree →
      star (coeffL χ n) * t = (Fintype.card K : ℂ) ^ n *
        (coeffL χ m - paritySum χ * ∑ j ∈ Finset.range m, coeffL χ j) := by
  classical
  have := finite_adjoinRoot hR
  let _ : Fintype (AdjoinRoot R) := Fintype.ofFinite _
  refine ⟨∑ x, χ x * test hR x, ?_⟩
  intro m n hm
  have hz := (primitive_zero hR hn hp).1
  have he : star (coeffL χ n) * (∑ x, χ x * test hR x) =
      ∑ x, χ x * ∑ A ∈ monicOfDegree K n, test hR (AdjoinRoot.mk R A * x) := by
    rw [coeffL, star_sum, Finset.sum_mul]
    simp_rw [← twist hR hp (test hR), Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he, residue_sum hR hn _ (by rw [hz, zero_mul])]
  rw [Finset.sum_congr rfl (fun B hB => monic_transform (χ := χ) hR hm hB), ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  congr 2
  · rw [← Finset.sum_filter]
    have heq : (Mon K R.natDegree).filter (fun B => B.natDegree = m) = monicOfDegree K m := by
      ext B
      rw [Finset.mem_filter, mem_Mon, mem_monicOfDegree]
      grind
    rw [heq, coeffL]
  · rw [← Finset.sum_filter]
    have heq : (Mon K R.natDegree).filter (fun B => B.natDegree < m) = Mon K m := by
      ext B
      rw [Finset.mem_filter, mem_Mon, mem_Mon]
      grind
    rw [heq, ← Finset.mul_sum, sum_Mon]
    rfl

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def diff (a : ℕ → ℂ) (q : ℂ) (i : ℕ) : ℂ :=
  a i - q * (if i = 0 then 0 else a (i-1))

open Classical in
def cut (a : ℕ → ℂ) (N i : ℕ) := if i < N then a i else 0

lemma coeffL_zero (χ : DirichletChar R) : coeffL χ 0 = 1 := by
  classical
  have he : monicOfDegree K 0 = {1} := by
    ext A
    rw [mem_monicOfDegree, Finset.mem_singleton]
    exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; simp⟩
  simp [coeffL, he]

lemma diff_even {a : ℕ → ℂ} {N : ℕ} {q t : ℂ}
    (hN : 0 < N) (hs : (q-1) * (∑ i ∈ Finset.range N, a i) = 0)
    (hq : star q = q)
    (he : ∀ m n : ℕ, m + n + 1 = N →
      star (a n) * t = q ^ n * (a m - (q-1) * ∑ j ∈ Finset.range m, a j)) :
    ∀ m n : ℕ, m + n = N →
      star (diff (cut a N) q n) * t = -(q ^ n) * diff (cut a N) q m := by
  classical
  intro m n h
  cases n with
  | zero =>
    rw [Nat.add_zero] at h
    subst m
    have ha := he (N-1) 0 (by omega)
    rw [show Finset.range N = Finset.range ((N-1)+1) by rw [Nat.sub_add_cancel hN],
      Finset.sum_range_succ] at hs
    simp only [diff, cut, hN, if_true, lt_self_iff_false, if_false, hN.ne',
      show N-1 < N by omega, mul_zero, sub_zero, pow_zero, zero_sub]
    rw [ha, pow_zero]
    linear_combination -hs
  | succ n =>
    cases m with
    | zero =>
      have hn : N = n+1 := by omega
      clear h
      subst N
      have ha := he 0 n (by omega)
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at ha
      simp only [diff, cut, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, lt_self_iff_false,
        Nat.lt_succ_self, if_true, Nat.zero_lt_succ, mul_zero, sub_zero, zero_sub,
        star_neg, star_mul, hq, pow_succ]
      linear_combination -q * ha
    | succ m =>
      have h1 := he m (n+1) (by omega)
      have h2 := he (m+1) n (by omega)
      rw [Finset.sum_range_succ] at h2
      simp only [diff, cut, Nat.succ_ne_zero, if_false, Nat.succ_sub_one,
        show m+1 < N by omega, show n+1 < N by omega, show m < N by omega,
        show n < N by omega, if_true, star_sub, star_mul, hq]
      rw [sub_mul, mul_comm (star (a n)) q, mul_assoc q, h1, h2, pow_succ]
      ring

def scaleSeq (s : ℂ) (a : ℕ → ℂ) (i : ℕ) := a i / s ^ i

lemma mirror_aux {d : ℕ → ℂ} {N : ℕ} {t s : ℂ}
    (hs : star s = s) (hs0 : s ≠ 0) (hd : d 0 = 1) (sg : ℂ) (hsg : sg = 1 ∨ sg = -1)
    (he : ∀ m n, m + n = N → star (d n) * t = sg * (s ^ 2) ^ n * d m) :
    ∃ w : ℂ, w * star w = 1 ∧ ∀ i j, i + j = N →
      scaleSeq s d j = w * star (scaleSeq s d i) := by
  classical
  have ha := he N 0 (by omega)
  have hb := he 0 N (by omega)
  rw [hd, star_one, one_mul, pow_zero, mul_one] at ha
  rw [hd, mul_one] at hb
  have hsg2 : sg * sg = 1 := by rcases hsg with h|h <;> rw [h] <;> norm_num
  have hw : star (d N) * d N = (s ^ 2) ^ N := by
    rw [ha] at hb
    linear_combination sg * hb - (star (d N) * d N - (s ^ 2) ^ N) * hsg2
  refine ⟨d N / s ^ N, ?_, ?_⟩
  · rw [star_div₀, star_pow, hs, div_mul_div_comm, mul_comm (d N), hw, pow_right_comm, sq,
      div_self (by positivity)]
  · intro i j hij
    have hc := he j i (by omega)
    rw [ha] at hc
    have hh : star (d i) * d N = (s ^ 2) ^ i * d j := by
      linear_combination sg * hc - (star (d i) * d N - (s ^ 2) ^ i * d j) * hsg2
    rw [scaleSeq, scaleSeq, star_div₀, star_pow, hs, div_mul_div_comm,
      mul_comm (d N), hh, pow_right_comm, ← hij, pow_add]
    field_simp

def rootQ (K : Type) [Field K] [Fintype K] : ℂ := Real.sqrt (Fintype.card K)

lemma rootQ_sq : rootQ K ^ 2 = (Fintype.card K : ℂ) := by
  classical
  rw [rootQ, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

lemma rootQ_ne : rootQ K ≠ 0 := by
  classical
  unfold rootQ
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'

lemma star_rootQ : star (rootQ K) = rootQ K := Complex.conj_ofReal _

def terms (χ : DirichletChar R) := scaleSeq (rootQ K) (cut (coeffL χ) R.natDegree)

def mirror (a : ℕ → ℂ) (N : ℕ) := ∃ w : ℂ, w * star w = 1 ∧
  ∀ i j, i + j = N → a j = w * star (a i)

lemma parity_mirror (hR : R.Monic) (hn : 0 < R.natDegree) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) :
    mirror (terms χ) (R.natDegree-1) ∨ mirror (diff (terms χ) (rootQ K)) R.natDegree := by
  classical
  obtain ⟨t,ht⟩ := reflect_coeff hR hn hp
  have h0 : cut (coeffL χ) R.natDegree 0 = 1 := by simp [cut, hn, coeffL_zero]
  rcases parity_cases χ with h | h
  · left
    refine mirror_aux (t := t) star_rootQ rootQ_ne h0 1 (Or.inl rfl) ?_
    intro m n he
    simp only [cut, if_pos (show m < R.natDegree by omega), if_pos (show n < R.natDegree by omega),
      rootQ_sq, one_mul]
    simpa only [h, zero_mul, sub_zero] using ht m n (by omega)
  · right
    have hs := (primitive_zero hR hn hp).2
    rw [h] at hs ht
    have hd : diff (terms χ) (rootQ K) =
        scaleSeq (rootQ K) (diff (cut (coeffL χ) R.natDegree) (Fintype.card K)) := by
      funext n
      cases n with
      | zero => simp [diff, terms, scaleSeq]
      | succ n =>
        simp only [diff, terms, scaleSeq, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, pow_succ]
        rw [← rootQ_sq]
        have hk := rootQ_ne (K := K)
        field_simp

    rw [hd]
    refine mirror_aux (t := t) star_rootQ rootQ_ne (by simp [diff, h0]) (-1) (Or.inr rfl) ?_
    intro m n he
    rw [rootQ_sq, neg_one_mul]
    exact diff_even hn hs (by simp) ht m n he

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def tri (a b : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, a i * ∑ j ∈ Finset.range (n-i), star (b j)

open Classical in
lemma tri_square (a b : ℕ → ℂ) {m n : ℕ} (hm : n ≤ m) :
    tri a b n = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      if i+j < n then a i * star (b j) else 0 := by
  have hf (i : ℕ) : (Finset.range m).filter (fun j => i+j < n) = Finset.range (n-i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [← Finset.sum_filter, hf, ← Finset.mul_sum]
  apply Finset.sum_subset (Finset.range_mono hm)
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i)]
  simp

lemma mirror_tri {a : ℕ → ℂ} {n : ℕ} (h : mirror a n) :
    (∑ i ∈ Finset.range (n+1), a i) * star (∑ i ∈ Finset.range (n+1), a i) =
      tri a a n + tri a a (n+1) := by
  classical
  obtain ⟨w, hw, ha⟩ := h
  let r := Finset.range (n+1)
  let f := fun i j => if i+j < n then a i * star (a j) else (0 : ℂ)
  have hr : (∑ i ∈ r, ∑ j ∈ r, f i j) = ∑ i ∈ r, ∑ j ∈ r, f (n-j) (n-i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_nbij' (fun x => n-x) (fun x => n-x) ?_ ?_ ?_ ?_ ?_
    · simp [r]
    · simp [r]
    · simp [r]; omega
    · simp [r]; omega
    · intro i hi
      have ht := Finset.mem_range.mp hi
      rw [show n-(n-i) = i by omega]
      refine Finset.sum_nbij' (fun x => n-x) (fun x => n-x) ?_ ?_ ?_ ?_ ?_
      · simp [r]
      · simp [r]
      · simp [r]; omega
      · simp [r]; omega
      · intro j hj
        have ht' := Finset.mem_range.mp hj
        rw [show n-(n-j) = j by omega]
  rw [star_sum, Finset.sum_mul_sum, tri_square _ _ (Nat.le_succ n), tri_square _ _ (le_refl (n+1)),
    show (∑ i ∈ r, ∑ j ∈ r, if i+j < n then a i * star (a j) else 0) = _ from hr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  dsimp only [f]
  split_ifs with h1 h2
  · omega
  · rw [ha j (n-j) (by omega), ha i (n-i) (by omega), star_mul, star_star, add_zero]
    linear_combination -a i * star (a j) * hw
  · rw [zero_add]
  · omega

lemma sum_diff (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, diff a s i =
      (∑ i ∈ Finset.range n, a i) - s * ∑ i ∈ Finset.range (n-1), a i := by
  classical
  rw [show (∑ i ∈ Finset.range n, diff a s i) =
      ∑ i ∈ Finset.range n, (a i - s * if i = 0 then 0 else a (i-1)) from rfl,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  cases n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ' (f := fun i => if i = 0 then 0 else a (i-1))]; simp

lemma tri_diff_left (a b : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    tri (diff a s) b n = tri a b n - s * tri a b (n-1) := by
  classical
  simp only [tri, diff, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  cases n with
  | zero => simp
  | succ n =>
    congr 2
    rw [Finset.sum_range_succ']
    simp

lemma tri_diff_right (a b : ℕ → ℂ) {s : ℂ} (hs : star s = s) (n : ℕ) :
    tri a (diff b s) n = tri a b n - s * tri a b (n-1) := by
  classical
  have flip (x y : ℕ → ℂ) (m : ℕ) : tri x y m = star (tri y x m) := by
    rw [tri_square _ _ (le_refl m), tri_square _ _ (le_refl m), star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm j i]
    split_ifs <;> simp [mul_comm]
  rw [flip, tri_diff_left, star_sub, star_mul, hs, ← flip, ← flip, mul_comm _ s]

lemma tri_diff (a : ℕ → ℂ) {s : ℂ} (hs : star s = s) (n : ℕ) :
    tri (diff a s) (diff a s) n =
      tri a a n - 2*s*tri a a (n-1) + s^2*tri a a (n-2) := by
  classical
  rw [tri_diff_left, tri_diff_right _ _ hs, tri_diff_right _ _ hs, Nat.sub_sub]
  ring

lemma sum_terms (χ : DirichletChar R) :
    ∑ i ∈ Finset.range R.natDegree, terms χ i = Lhalf χ := by
  classical
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [terms, scaleSeq, cut, if_pos (Finset.mem_range.mp hi), coeffL, Finset.sum_div]
  rfl

lemma terms_final (χ : DirichletChar R) : terms χ R.natDegree = 0 := by
  classical
  simp [terms, scaleSeq, cut]

def short (χ : DirichletChar R) (n : ℕ) := tri (terms χ) (terms χ) n

-- Reflection gives a triangular sum for the central value squared.
-- The boundary coefficients depend on the restriction to constant units.
lemma short_eq (hR : R.Monic) (hn : 0 < R.natDegree) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) :
    let N := R.natDegree
    let s := rootQ K
    ((‖Lhalf χ‖ ^ 2 : ℝ) : ℂ) = short χ (N-1) + short χ N ∨
    (1-s)^2 * ((‖Lhalf χ‖ ^ 2 : ℝ) : ℂ) =
      short χ (N+1) + (1-2*s)*short χ N + (s^2-2*s)*short χ (N-1) + s^2*short χ (N-2) := by
  classical
  dsimp only
  rw [Complex.sq_norm, ← Complex.mul_conj, starRingEnd_apply, ← sum_terms]
  rcases parity_mirror hR hn hp with h|h
  · left
    have e := mirror_tri h
    rw [Nat.sub_add_cancel hn] at e
    exact e
  · right
    have e := mirror_tri h
    rw [sum_diff, Finset.sum_range_succ, terms_final, add_zero, Nat.add_sub_cancel,
      star_sub, star_mul, star_rootQ, tri_diff _ star_rootQ, tri_diff _ star_rootQ,
      Nat.add_sub_cancel, show R.natDegree + 1 - 2 = R.natDegree - 1 by omega] at e
    unfold short
    linear_combination e

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def pairs (R : K[X]) (n : ℕ) : Finset (K[X] × K[X]) :=
  ((Mon K R.natDegree) ×ˢ (Mon K R.natDegree)).filter fun z =>
    z.1.natDegree + z.2.natDegree < n ∧ IsCoprime z.1 R ∧ IsCoprime z.2 R

def mass (z : K[X] × K[X]) : ℝ := wt K z.1 * wt K z.2

def frac (F : K[X]) (z : K[X] × K[X]) : AdjoinRoot F :=
  AdjoinRoot.mk F z.1 * Ring.inverse (AdjoinRoot.mk F z.2)

lemma sum_terms_at (χ : DirichletChar R) {n : ℕ} (hn : n < R.natDegree) :
    terms χ n = ∑ A ∈ monicOfDegree K n, (wt K A : ℂ) * χ (AdjoinRoot.mk R A) := by
  classical
  rw [terms, scaleSeq, cut, if_pos hn, coeffL, Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [wt, (mem_monicOfDegree.mp hA).2, rootQ]
  push_cast
  ring

lemma short_pairs (hR : R.Monic) (χ : DirichletChar R) {n : ℕ}
    (hn : n ≤ R.natDegree + 1) :
    short χ n = ∑ z ∈ pairs R n, (mass z : ℂ) * χ (frac R z) := by
  classical
  have := finite_adjoinRoot hR
  have hz : tri (terms χ) (terms χ) n =
      ∑ i ∈ Finset.range R.natDegree, ∑ j ∈ Finset.range R.natDegree,
        if i+j < n then terms χ i * star (terms χ j) else 0 := by
    rw [tri_square _ _ hn, Finset.sum_range_succ]
    simp only [terms_final, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ, terms_final, star_zero, mul_zero, ite_self, add_zero]
  rw [short, hz, pairs, Finset.sum_filter, Finset.sum_product, sum_Mon]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp_rw [sum_Mon (K := K) R.natDegree]
  rw [Finset.sum_comm (s := monicOfDegree K i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sum_terms_at χ (Finset.mem_range.mp hi), sum_terms_at χ (Finset.mem_range.mp hj),
    star_sum, Finset.sum_mul_sum]
  by_cases hij : i+j < n
  · rw [if_pos hij]
    refine Finset.sum_congr rfl fun A ha => Finset.sum_congr rfl fun B hb => ?_
    simp only [(mem_monicOfDegree.mp ha).2, (mem_monicOfDegree.mp hb).2, hij, true_and,
      frac, mass, star_mul, MulChar.star_apply', MulChar.inv_apply, map_mul, Complex.ofReal_mul,
      Complex.star_def, Complex.conj_ofReal]
    by_cases hA : IsCoprime A R
    · by_cases hB : IsCoprime B R
      · rw [if_pos ⟨hA,hB⟩]
        ring
      · have he : χ (Ring.inverse (AdjoinRoot.mk R B)) = 0 := by
          rw [← MulChar.inv_apply, ← MulChar.star_apply',
            MulChar.map_nonunit _ (mt isUnit_mk_iff.1 hB), star_zero]
        simp [hB,he]
    · simp [hA, MulChar.map_nonunit χ (mt isUnit_mk_iff.1 hA)]
  · rw [if_neg hij]
    symm
    refine Finset.sum_eq_zero fun A ha => Finset.sum_eq_zero fun B hb => ?_
    simp only [(mem_monicOfDegree.mp ha).2, (mem_monicOfDegree.mp hb).2, hij, false_and, if_false]

lemma unit_frac {F : K[X]} (h : F ∣ R) {n : ℕ} {z : K[X] × K[X]} (hz : z ∈ pairs R n) :
    IsUnit (frac F z) := by
  classical
  obtain ⟨_,_,ha,hb⟩ := Finset.mem_filter.mp hz
  have hu := isUnit_mk_iff.2 (hb.of_isCoprime_of_dvd_right h)
  exact (isUnit_mk_iff.2 (ha.of_isCoprime_of_dvd_right h)).mul
    (isUnit_iff_exists_inv.2 ⟨_, Ring.inverse_mul_cancel _ hu⟩)

lemma frac_mul {F : K[X]} (h : F ∣ R) {n : ℕ} {z : K[X] × K[X]} (hz : z ∈ pairs R n) :
    frac F z * AdjoinRoot.mk F z.2 = AdjoinRoot.mk F z.1 := by
  classical
  have hu := isUnit_mk_iff.2 ((Finset.mem_filter.mp hz).2.2.2.of_isCoprime_of_dvd_right h)
  rw [frac, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

lemma frac_iff {F : K[X]} (h : F ∣ R) {n : ℕ} {z w : K[X] × K[X]}
    (hz : z ∈ pairs R n) (hw : w ∈ pairs R n) :
    frac F z = frac F w ↔ F ∣ z.1 * w.2 - w.1 * z.2 := by
  classical
  have uz := isUnit_mk_iff.2 ((Finset.mem_filter.mp hz).2.2.2.of_isCoprime_of_dvd_right h)
  have uw := isUnit_mk_iff.2 ((Finset.mem_filter.mp hw).2.2.2.of_isCoprime_of_dvd_right h)
  rw [← AdjoinRoot.mk_eq_mk, map_mul, map_mul, ← frac_mul h hz, ← frac_mul h hw,
    mul_assoc, mul_assoc, mul_comm (AdjoinRoot.mk F w.2), (uz.mul uw).mul_left_inj]

lemma pull_frac {F : K[X]} (h : F ∣ R) (ψ : DirichletChar F)
    {n : ℕ} {z : K[X] × K[X]} (hz : z ∈ pairs R n) :
    pull h ψ (frac R z) = ψ (frac F z) := by
  classical
  have hu := unit_frac (dvd_refl R) hz
  have he : red h (frac R z) = frac F z := by
    have uz := isUnit_mk_iff.2 ((Finset.mem_filter.mp hz).2.2.2.of_isCoprime_of_dvd_right h)
    apply uz.mul_left_inj.mp
    rw [frac_mul h hz, ← red_mk h, ← map_mul, frac_mul (dvd_refl R) hz, red_mk]
  rw [← hu.unit_spec, pull, MulChar.ofUnitHom_coe]
  simp [Units.coe_map, he]

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def energy (p : Finset (K[X] × K[X])) (F : K[X]) : ℝ :=
  ∑ z ∈ p, ∑ w ∈ p,
    if F ∣ z.1 * w.2 - w.1 * z.2 then mass z * mass w else 0

open Classical in
def off (p : Finset (K[X] × K[X])) (F : K[X]) : ℝ :=
  ∑ z ∈ p, ∑ w ∈ p,
    if F ∣ z.1 * w.2 - w.1 * z.2 ∧ z.1 * w.2 ≠ w.1 * z.2 then mass z * mass w else 0

lemma energy_split (p : Finset (K[X] × K[X])) (F : K[X]) :
    energy p F = energy p 0 + off p F := by
  classical
  unfold energy off
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : z.1 * w.2 = w.1 * z.2
  · simp [h]
  simp [zero_dvd_iff, sub_eq_zero, h]

def polySum (p : Finset (K[X] × K[X])) (χ : DirichletChar R) :=
  ∑ z ∈ p, (mass z : ℂ) * χ (frac R z)

def unitsCount (F : K[X]) : ℝ := Nat.card (AdjoinRoot F)ˣ

lemma mean_induced {F : K[X]} (hF : F.Monic) (h : F ∣ R)
    [Fintype (MulChar (AdjoinRoot F) ℂ)] {p : Finset (K[X] × K[X])}
    {n : ℕ} (hp : p ⊆ pairs R n) :
    ∑ ψ : DirichletChar F, ‖polySum p (pull h ψ)‖ ^ 2 = unitsCount F * energy p F := by
  classical
  have := finite_adjoinRoot hF
  have he (ψ : DirichletChar F) :
      polySum p (pull h ψ) = ∑ z ∈ p, (mass z : ℂ) * ψ (frac F z) :=
    Finset.sum_congr rfl fun z hz => by rw [pull_frac h ψ (hp hz)]
  simp_rw [he]
  rw [sum_norm_sq p mass (frac F) (fun _ hz => unit_frac h (hp hz))]
  congr 1
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
  rw [frac_iff h (hp hz) (hp hw)]

def prSum (R : K[X]) (g : DirichletChar R → ℝ) :=
  ∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ), g χ

def offPrim (R : K[X]) (p : Finset (K[X] × K[X])) : ℝ :=
  ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
    (unitsCount (R /ₘ ∏ P ∈ s, P) * off p (R /ₘ ∏ P ∈ s, P))

lemma mean_primitive (hR : R.Monic) {p : Finset (K[X] × K[X])}
    {n : ℕ} (hp : p ⊆ pairs R n) :
    prSum R (fun χ => ‖polySum p χ‖ ^ 2) =
      (phiStar R : ℝ) * energy p 0 + offPrim R p := by
  classical
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  rw [prSum, finsum_prim, sum_prim_eq hR, phiStar_eq hR, Finset.sum_mul, offPrim,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.mp hs
  have hF := quo_monic hR hs'
  have := finite_adjoinRoot hF
  let _ : Fintype (MulChar (AdjoinRoot (R /ₘ ∏ P ∈ s, P)) ℂ) := Fintype.ofFinite _
  rw [sum_triv_eq hR.ne_zero (quo_dvd hs'), mean_induced hF (quo_dvd hs') hp,
      energy_split p (R /ₘ ∏ P ∈ s, P), unitsCount]
  ring

lemma mean_short (hR : R.Monic) {n : ℕ} (hn : n ≤ R.natDegree + 1) :
    prSum R (fun χ => ‖short χ n‖ ^ 2) =
      (phiStar R : ℝ) * energy (pairs R n) 0 + offPrim R (pairs R n) := by
  classical
  simp_rw [short_pairs hR _ hn]
  exact mean_primitive hR (Finset.Subset.refl _)

lemma pair_mono (R : K[X]) {m n : ℕ} (h : m ≤ n) : pairs R m ⊆ pairs R n := by
  classical
  intro z hz
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨h1,h2.trans_le h,h3⟩

open Classical in
lemma short_band (hR : R.Monic) (χ : DirichletChar R) {m n : ℕ} (hm : m ≤ n)
    (hn : n ≤ R.natDegree + 1) :
    short χ n - short χ m = polySum (pairs R n \ pairs R m) χ := by
  rw [short_pairs hR χ hn, short_pairs hR χ (hm.trans hn), polySum]
  exact (Finset.sum_sdiff_eq_sub (pair_mono R hm)).symm

open Classical in
lemma mean_band_le (hR : R.Monic) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ R.natDegree + 1) :
    prSum R (fun χ => ‖short χ n - short χ m‖ ^ 2) ≤
      unitsCount R * energy (pairs R n \ pairs R m) R := by
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  have hid (χ : DirichletChar R) : pull (dvd_refl R) χ = χ := by
    refine MulChar.ext fun u => ?_
    obtain ⟨A,ha⟩ := AdjoinRoot.mk_surjective (↑u : AdjoinRoot R)
    have hu := isUnit_mk_iff.mp (ha ▸ u.isUnit : IsUnit (AdjoinRoot.mk R A))
    rw [← ha, pull_mk, if_pos hu]
  rw [prSum, finsum_prim, ← mean_induced hR (dvd_refl R) (Finset.sdiff_subset
    (s := pairs R n) (t := pairs R m))]
  simp_rw [hid, short_band hR _ hm hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def coeffBound (K : Type) [Field K] [Fintype K] : ℝ :=
  let s := rootQ K
  1 + ‖((1-s)^2)⁻¹‖ * (1 + ‖1-2*s‖ + ‖s^2-2*s‖ + ‖s^2‖)

lemma coeffBound_pos : 0 < coeffBound K := by unfold coeffBound; positivity

lemma one_sub_rootQ_ne : 1 - rootQ K ≠ 0 := by
  classical
  intro h
  have he := rootQ_sq (K := K)
  rw [← sub_eq_zero.mp h, one_pow] at he
  have hf : (1 : ℝ) = Fintype.card K := by exact_mod_cast he
  exact card_gt_one.ne hf

lemma four_norm (a b c d u v w x : ℂ) :
    ‖a*u + b*v + c*w + d*x‖ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * (‖u‖ + ‖v‖ + ‖w‖ + ‖x‖) := by
  classical
  calc
    _ ≤ ‖a*u‖ + ‖b*v‖ + ‖c*w‖ + ‖d*x‖ := by
      linarith [norm_add_le (a*u) (b*v), norm_add_le (a*u+b*v) (c*w),
        norm_add_le (a*u+b*v+c*w) (d*x)]
    _ ≤ _ := by
      simp only [norm_mul]
      rw [← sub_nonneg]
      ring_nf
      positivity

lemma pointwise (hR : R.Monic) (hn : 0 < R.natDegree)
    {χ : DirichletChar R} (hp : S_arxiv_2107_02037.IsPrimitive χ) (y : ℂ) :
    let N := R.natDegree
    ‖((‖Lhalf χ‖ ^ 2 : ℝ) : ℂ) - 2*y‖ ^ 2 ≤ 4 * coeffBound K ^ 2 *
      (‖short χ (N+1)-y‖^2 + ‖short χ N-y‖^2 + ‖short χ (N-1)-y‖^2 + ‖short χ (N-2)-y‖^2) := by
  classical
  let N := R.natDegree
  let u := short χ (N+1)-y
  let v := short χ N-y
  let w := short χ (N-1)-y
  let x := short χ (N-2)-y
  let z := ((‖Lhalf χ‖ ^ 2 : ℝ) : ℂ) - 2*y
  let s := rootQ K
  have ht : ‖z‖ ≤ coeffBound K * (‖u‖ + ‖v‖ + ‖w‖ + ‖x‖) := by
    have ha := norm_nonneg u
    have hb := norm_nonneg v
    have hc := norm_nonneg w
    have hd := norm_nonneg x
    rcases short_eq hR hn hp with h|h
    · have he : z = w + v := by unfold z w v N; rw [h]; ring
      rw [he]
      refine (norm_add_le _ _).trans ((show ‖w‖ + ‖v‖ ≤ 1 * (‖u‖ + ‖v‖ + ‖w‖ + ‖x‖) by
        linarith).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      unfold coeffBound
      exact le_add_of_nonneg_right (by positivity)
    · have he : z = ((1-s)^2)⁻¹ * (1*u + (1-2*s)*v + (s^2-2*s)*w + s^2*x) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (show 1-s ≠ 0 from one_sub_rootQ_ne))
        rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (show 1-s ≠ 0 from one_sub_rootQ_ne))]
        unfold z u v w x N s
        linear_combination h
      rw [he, norm_mul]
      refine (mul_le_mul_of_nonneg_left (four_norm _ _ _ _ _ _ _ _) (norm_nonneg _)).trans ?_
      rw [← mul_assoc, norm_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h4 (a b c d : ℝ) :
      (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (c-d), sq_nonneg (a+b-c-d)]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  rw [mul_pow, mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4 _ _ _ _) (sq_nonneg _)

lemma square_perturb (a b : ℂ) {δ : ℝ} (hd : 0 < δ) :
    |‖a‖^2 - ‖b‖^2| ≤ δ * ‖b‖^2 + (1+δ⁻¹)*‖a-b‖^2 := by
  classical
  have h := abs_norm_sub_norm_le a b
  have hab := norm_add_le (a-b) b
  rw [sub_add_cancel] at hab
  rw [sq_sub_sq, mul_comm (‖a‖ + ‖b‖), abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul h (show ‖a‖ + ‖b‖ ≤ ‖a-b‖ + 2 * ‖b‖ by linarith)
    (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg (δ*‖b‖ - ‖a-b‖)]

def cost (K : Type) [Field K] [Fintype K] (δ : ℝ) :=
  (1+δ⁻¹) * (4 * coeffBound K ^ 2)

lemma per_char (hR : R.Monic) (hn : 0 < R.natDegree) {χ : DirichletChar R}
    (hp : S_arxiv_2107_02037.IsPrimitive χ) (y : ℂ) {δ : ℝ} (hd : 0 < δ) :
    let N := R.natDegree
    |‖Lhalf χ‖ ^ 4 - 4 * ‖y‖^2| ≤ δ * (4 * ‖y‖^2) + cost K δ *
      (‖short χ (N+1)-y‖^2 + ‖short χ N-y‖^2 + ‖short χ (N-1)-y‖^2 + ‖short χ (N-2)-y‖^2) := by
  classical
  have h := (square_perturb ((‖Lhalf χ‖ ^ 2 : ℝ) : ℂ) (2*y) hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pointwise hR hn hp y) (by positivity)))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Lhalf χ‖),
    ← pow_mul, norm_mul, Complex.norm_two, mul_pow, ← mul_assoc (1+δ⁻¹)] at h
  norm_num [cost] at h ⊢
  exact h

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma mass_nonneg (z : K[X] × K[X]) : 0 ≤ mass z := by
  classical
  unfold mass wt
  positivity

lemma energy_mono {p p' : Finset (K[X] × K[X])} (h : p ⊆ p') (F : K[X]) :
    energy p F ≤ energy p' F := by
  classical
  have hn (z w : K[X] × K[X]) :
      0 ≤ if F ∣ z.1*w.2 - w.1*z.2 then mass z * mass w else 0 := by
    split_ifs
    · exact mul_nonneg (mass_nonneg _) (mass_nonneg _)
    · exact le_rfl
  unfold energy
  exact (Finset.sum_le_sum fun z _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h fun w _ _ => hn z w).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h fun z _ _ => Finset.sum_nonneg fun w _ => hn z w)

open Classical in
def tailMean (R : K[X]) (m : ℕ) :=
  unitsCount R * energy (pairs R (R.natDegree+1) \ pairs R m) R

def shortMean (R : K[X]) (m : ℕ) :=
  4 * prSum R (fun χ => ‖short χ m‖ ^ 2)

def total (R : K[X]) := prSum R (fun χ => ‖Lhalf χ‖ ^ 4)

lemma tail_le (hR : R.Monic) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ R.natDegree+1) :
    prSum R (fun χ => ‖short χ n - short χ m‖ ^ 2) ≤ tailMean R m := by
  classical
  refine (mean_band_le hR hm hn).trans (mul_le_mul_of_nonneg_left (energy_mono ?_ _)
    (by unfold unitsCount; positivity))
  exact Finset.sdiff_subset_sdiff (pair_mono _ hn) (Finset.Subset.refl _)

lemma moment_compare (hR : R.Monic) {m : ℕ} (hm : m+2 ≤ R.natDegree)
    {δ : ℝ} (hd : 0 < δ) :
    |total R - shortMean R m| ≤ δ * shortMean R m + cost K δ * (4 * tailMean R m) := by
  classical
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  let E := fun n => prSum R (fun χ => ‖short χ n - short χ m‖ ^ 2)
  let N := R.natDegree
  have hs : E (N+1) + E N + E (N-1) + E (N-2) ≤ 4 * tailMean R m := by
    have hu (n : ℕ) (h : m ≤ n) (hn : n ≤ N+1) : E n ≤ tailMean R m := tail_le hR h hn
    change m+2 ≤ N at hm
    linarith [hu (N+1) (by omega) le_rfl, hu N (by omega) (by omega),
      hu (N-1) (by omega) (by omega), hu (N-2) (by omega) (by omega)]
  have hc : 0 ≤ cost K δ := by unfold cost; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hc))
  unfold total shortMean E prSum
  simp only [finsum_prim, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
  exact per_char hR (by omega) (Finset.mem_filter.mp hχ).2 (short χ m) hd

def scaleMain (R : K[X]) := (phiStar R : ℝ) * mainTerm 2 R

lemma scale_nonneg (R : K[X]) : 0 ≤ scaleMain R := by
  classical
  rw [scaleMain, mainTerm_two]
  have hq : 0 < 1 - (Fintype.card K : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ card_gt_one)
  have hp : 0 < ∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)^3 / (1 + (absVal P)⁻¹) := by
    refine Finset.prod_pos fun P h => ?_
    have ha := sub_pos.mpr (absVal_inv_lt_one (irreducible_of_mem_primeDivisors h).natDegree_pos)
    have hb := absVal_inv_pos P
    positivity
  positivity

lemma shortMean_eq (hR : R.Monic) {m : ℕ} (hm : m ≤ R.natDegree+1) :
    shortMean R m = 4 * ((phiStar R : ℝ) * energy (pairs R m) 0 + offPrim R (pairs R m)) := by
  classical
  rw [shortMean, mean_short hR hm]

-- The cutoff m separates the short sum from its final band of degrees.
-- Orthogonality on primitive characters gives the diagonal and off-diagonal
-- terms for the short sum. We bound the band using all characters.
def Estimates (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
    ∃ m : ℕ, m+2 ≤ R.natDegree ∧
      |4 * energy (pairs R m) 0 - mainTerm 2 R| ≤ η * mainTerm 2 R ∧
      |offPrim R (pairs R m)| ≤ η * scaleMain R ∧
      tailMean R m ≤ η * scaleMain R

theorem fourth_of_estimates (h : ∀ (K : Type) [Field K] [Fintype K], Estimates K) :
    OMA.R_arxiv_2107_02037_R1.H2 := by
  classical
  intro K _ _ ε he
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hc : 0 ≤ cost K δ := by unfold cost; positivity
  let D := 5*δ + 4*cost K δ + 5
  have hD : 0 < D := by unfold D; positivity
  let η := δ / D
  obtain ⟨N,hN⟩ := h K η (by unfold η; positivity)
  refine ⟨N, fun R hR hn hp => ?_⟩
  obtain ⟨m,hm,ha,hb,ht⟩ := hN R hR hn hp
  have hφ : (0 : ℝ) < phiStar R := by exact_mod_cast hp
  have hs : |shortMean R m - scaleMain R| ≤ 5 * η * scaleMain R := by
    rw [shortMean_eq hR (by omega), scaleMain]
    rw [abs_le] at hb ⊢
    have hg' := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hφ.le
    have hg'' := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hφ.le
    unfold scaleMain at hb
    constructor <;> linarith
  have hh := moment_compare hR hm hd
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hd.le
  have h2 := mul_le_mul_of_nonneg_left ht hc
  have h3 : D * η = δ := mul_div_cancel₀ _ hD.ne'
  have h4 := congrArg (fun x => x * scaleMain R) h3
  dsimp only [D] at h4
  have h5 : |total R - scaleMain R| ≤ ε * scaleMain R := by
    have ht' := abs_sub_le (total R) (shortMean R m) (scaleMain R)
    have he' : ε * scaleMain R = 2 * δ * scaleMain R := by unfold δ; ring
    linarith
  rw [← mainTerm_two]
  change |total R / (phiStar R : ℝ) - mainTerm 2 R| ≤ ε * mainTerm 2 R
  rw [div_sub' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  unfold scaleMain at h5
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h5

end
end OMA.AY

-- Adapted from proofs/arxiv-2107.02037.R1.H1.lean
namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial

open Classical in
lemma incl_excl {ι : Type*} (t : Finset ι) (p : ι → Prop) :
    (if ∀ i ∈ t, ¬ p i then (1 : ℝ) else 0) =
      ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * (if ∀ i ∈ u, p i then 1 else 0) := by
  have h1 : (if ∀ i ∈ t, ¬ p i then (1 : ℝ) else 0) =
      ∏ i ∈ t, (-(if p i then (1 : ℝ) else 0) + 1) := by
    have : ∀ i ∈ t, (-(if p i then (1 : ℝ) else 0) + 1) = if ¬ p i then 1 else 0 := by
      intro _ _
      split_ifs <;> simp_all
    rw [Finset.prod_congr rfl this, Finset.prod_boole]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]

section Sieve

variable {K : Type} [Field K]

lemma prod_dvd_iff {R A : K[X]} {u : Finset K[X]} (hu : u ⊆ primeDivisors R) :
    (∏ P ∈ u, P) ∣ A ↔ ∀ P ∈ u, P ∣ A := by
  classical
  constructor
  · intro h P hP
    exact (Finset.dvd_prod_of_mem _ hP).trans h
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ h
    intro P hP Q hQ hPQ
    exact isCoprime_of_mem_primeDivisors (hu hP) (hu hQ) hPQ

open Classical in
lemma sieve_indicator {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) (A : K[X]) :
    (if ∀ P ∈ t, ¬ P ∣ A then (1 : ℝ) else 0) =
      ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * (if (∏ P ∈ u, P) ∣ A then 1 else 0) := by
  rw [incl_excl]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  exact if_congr (prod_dvd_iff ((Finset.mem_powerset.1 hu).trans ht)).symm rfl rfl

end Sieve

section Van

variable {K : Type} [Field K] [Fintype K]

lemma wt_mul {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) : wt K (A * B) = wt K A * wt K B := by
  classical
  rw [wt, wt, wt, natDegree_mul hA hB, pow_add, mul_inv]

open Classical in
lemma sum_Mon_dvd {M : Type*} [AddCommMonoid M] {G : K[X]} (hG : G.Monic) (m : ℕ) (f : K[X] → M) :
    ∑ A ∈ Mon K m, (if G ∣ A then f A else 0) = ∑ A ∈ Mon K (m - G.natDegree), f (G * A) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun A => G * A) (fun A => A /ₘ G) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_Mon] at hA
    rw [Finset.mem_filter, mem_Mon]
    refine ⟨⟨hG.mul hA.1, ?_⟩, dvd_mul_right G A⟩
    rw [hG.natDegree_mul hA.1]
    omega
  · intro A hA
    rw [Finset.mem_filter, mem_Mon] at hA
    rw [mem_Mon]
    refine ⟨monic_divByMonic_of_dvd hA.1.1 hG hA.2, ?_⟩
    rw [natDegree_divByMonic A hG]
    have := natDegree_le_of_dvd hA.2 hA.1.1.ne_zero
    omega
  · intro A _
    exact mul_divByMonic_cancel_left A hG
  · intro A hA
    rw [Finset.mem_filter] at hA
    rw [mul_comm]
    exact divByMonic_mul_eq hG hA.2
  · intro A _
    rfl

noncomputable def Gp (t : Finset K[X]) : K[X] := ∏ P ∈ t, P

open Classical in
noncomputable def CopF (F : K[X]) (m : ℕ) : Finset K[X] :=
  (Mon K m).filter (fun A => IsCoprime A F)

omit [Fintype K] in
lemma monic_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) : (Gp t).Monic :=
  monic_prod_primes t ht

end Van
lemma prod_one_sub_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ P ∈ t, x P = ∏ P ∈ s, (1 - x P) := by
  classical
  have : ∏ P ∈ s, (1 - x P) = ∏ P ∈ s, (-x P + 1) := by
    refine Finset.prod_congr rfl fun P _ => ?_
    ring
  rw [this, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

lemma prod_one_add_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, ∏ P ∈ t, x P = ∏ P ∈ s, (1 + x P) := by
  classical
  have : ∏ P ∈ s, (1 + x P) = ∏ P ∈ s, (x P + 1) := by
    refine Finset.prod_congr rfl fun P _ => ?_
    ring
  rw [this, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one]

lemma der_bound {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) :
    ∑ t ∈ s.powerset, (∑ i ∈ t, a i) * ∏ i ∈ t, x i ≤ (∑ i ∈ s, a i * x i) * ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_powerset_insert hb, Finset.sum_insert hb, Finset.prod_insert hb]
    have hA : ∀ t ∈ s.powerset, b ∉ t := fun t ht h => hb (Finset.mem_powerset.1 ht h)
    have e : ∑ t ∈ s.powerset, (∑ i ∈ insert b t, a i) * ∏ i ∈ insert b t, x i =
        x b * ∑ t ∈ s.powerset, (∑ i ∈ t, a i) * ∏ i ∈ t, x i +
          a b * x b * ∑ t ∈ s.powerset, ∏ i ∈ t, x i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.sum_insert (hA t ht), Finset.prod_insert (hA t ht)]
      ring
    rw [e, prod_one_add_eq]
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i _ => by linarith [hx i]
    have hS : 0 ≤ ∑ i ∈ s, a i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hx i)
    nlinarith [hx b, ha b, mul_nonneg (ha b) (hx b), mul_nonneg (hx b) hP, mul_nonneg hS hP,
      mul_nonneg (mul_nonneg (ha b) (hx b)) hP]

section Bounds

variable {K : Type} [Field K] [Fintype K]

lemma two_le_card : (2 : ℝ) ≤ Fintype.card K := by
  classical
  exact_mod_cast Fintype.one_lt_card

lemma sqrt_card_pos : 0 < Real.sqrt (Fintype.card K) :=
  Real.sqrt_pos.2 (by linarith [two_le_card (K := K)])

omit [Field K] in
lemma sqrt_card_sq : Real.sqrt (Fintype.card K) ^ 2 = Fintype.card K :=
  Real.sq_sqrt (Nat.cast_nonneg _)

lemma sqrt_two_le_sqrt_card : Real.sqrt 2 ≤ Real.sqrt (Fintype.card K) :=
  Real.sqrt_le_sqrt two_le_card

lemma wt_nonneg (A : K[X]) : 0 ≤ wt K A :=
  inv_nonneg.2 (pow_nonneg sqrt_card_pos.le _)

lemma wt_pos (A : K[X]) : 0 < wt K A :=
  inv_pos.2 (pow_pos sqrt_card_pos _)

lemma wt_sq (A : K[X]) : wt K A ^ 2 = ((Fintype.card K : ℝ) ^ A.natDegree)⁻¹ := by
  classical
  rw [wt, inv_pow, ← pow_mul, mul_comm, pow_mul, sqrt_card_sq]

lemma wt_le_one (A : K[X]) : wt K A ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [two_le_card (K := K)])))

lemma wt_lt_one {A : K[X]} (hA : 0 < A.natDegree) : wt K A < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [two_le_card (K := K)])) hA.ne')

lemma wt_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) :
    wt K (Gp t) = ∏ P ∈ t, wt K P := by
  classical
  rw [wt, Gp, natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (ht hP),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  rfl

lemma wt_eq_of_natDegree {A : K[X]} {n : ℕ} (h : A.natDegree = n) :
    wt K A = (Real.sqrt (Fintype.card K) ^ n)⁻¹ := by rw [wt, h]

lemma sum_wt_sq_Mon (m : ℕ) : ∑ A ∈ Mon K m, wt K A ^ 2 = m := by
  classical
  rw [sum_Mon]
  have h : ∀ n ∈ Finset.range m, ∑ A ∈ monicOfDegree K n, wt K A ^ 2 = 1 := by
    intro n _
    rw [Finset.sum_congr rfl fun A hA => by rw [wt_sq, (mem_monicOfDegree.1 hA).2],
      Finset.sum_const, card_monicOfDegree, nsmul_eq_mul]
    push_cast
    have : (0 : ℝ) < (Fintype.card K : ℝ) ^ n := pow_pos (by linarith [two_le_card (K := K)]) n
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_one]

omit [Fintype K] in
lemma natDegree_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) :
    (Gp t).natDegree = ∑ P ∈ t, P.natDegree := by
  classical
  rw [Gp, natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (ht hP)]

end Bounds
section DFsec

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma mem_primeDivisors_iff {F P : K[X]} (hF : F ≠ 0) :
    P ∈ primeDivisors F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  classical
  constructor
  · intro h
    exact ⟨monic_of_mem_primeDivisors h, irreducible_of_mem_primeDivisors h,
      dvd_of_mem_primeDivisors h⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨Q, hQ, hPQ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF h2 h3
    rw [eq_of_monic_of_associated h1 (monic_of_mem_normalizedFactors hQ) hPQ]
    exact Multiset.mem_toFinset.2 hQ

omit [Fintype K] in
lemma isCoprime_iff_forall {F A : K[X]} (hF : F ≠ 0) :
    IsCoprime A F ↔ ∀ P ∈ primeDivisors F, ¬ P ∣ A :=
  ⟨fun h _ hP => not_dvd_of_isCoprime h hP, isCoprime_of_forall hF⟩

noncomputable def DF (F : K[X]) (m : ℕ) : ℝ := ∑ C ∈ CopF F m, wt K C ^ 2

noncomputable def PiF (F : K[X]) : ℝ := ∏ P ∈ primeDivisors F, (1 - wt K P ^ 2)

noncomputable def LamF (F : K[X]) : ℝ :=
  ∑ u ∈ (primeDivisors F).powerset, wt K (Gp u) ^ 2 * ((Gp u).natDegree : ℝ)

open Classical in
lemma sum_Mon_wt_sq_dvd {G : K[X]} (hG : G.Monic) (m : ℕ) :
    ∑ C ∈ Mon K m, (if G ∣ C then wt K C ^ 2 else 0) =
      wt K G ^ 2 * ((m - G.natDegree : ℕ) : ℝ) := by
  rw [sum_Mon_dvd hG m (fun C => wt K C ^ 2), ← sum_wt_sq_Mon (K := K), Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [wt_mul hG.ne_zero (mem_Mon.1 hC).1.ne_zero, mul_pow]

lemma DF_eq {F : K[X]} (hF : F.Monic) (m : ℕ) :
    DF F m = ∑ u ∈ (primeDivisors F).powerset,
      (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * ((m - (Gp u).natDegree : ℕ) : ℝ)) := by
  classical
  have h1 : DF F m = ∑ C ∈ Mon K m,
      (if ∀ P ∈ primeDivisors F, ¬ P ∣ C then (1 : ℝ) else 0) * wt K C ^ 2 := by
    rw [DF, CopF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases h : IsCoprime C F
    · rw [if_pos h, if_pos ((isCoprime_iff_forall hF.ne_zero).1 h), one_mul]
    · rw [if_neg h, if_neg (mt (isCoprime_iff_forall hF.ne_zero).2 h), zero_mul]
  rw [h1, Finset.sum_congr rfl fun C _ => by
    rw [sieve_indicator (Finset.Subset.refl (primeDivisors F)) C, Finset.sum_mul],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_powerset.1 hu
  rw [← sum_Mon_wt_sq_dvd (monic_Gp hu') m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show (∏ P ∈ u, P) = Gp u from rfl]
  split_ifs <;> ring

lemma PiF_eq (F : K[X]) :
    PiF F = ∑ u ∈ (primeDivisors F).powerset, (-1 : ℝ) ^ u.card * wt K (Gp u) ^ 2 := by
  classical
  rw [PiF, ← prod_one_sub_eq]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wt_Gp (Finset.mem_powerset.1 hu), Finset.prod_pow]

lemma DF_approx {F : K[X]} (hF : F.Monic) (m : ℕ) : |DF F m - PiF F * m| ≤ LamF F := by
  classical
  rw [DF_eq hF, PiF_eq, Finset.sum_mul, ← Finset.sum_sub_distrib, LamF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have h0 : 0 ≤ wt K (Gp u) ^ 2 := sq_nonneg _
  have h : |((m - (Gp u).natDegree : ℕ) : ℝ) - m| ≤ (Gp u).natDegree := by
    rcases le_total (Gp u).natDegree m with h | h
    · rw [Nat.cast_sub h, abs_le]
      constructor <;> linarith
    · rw [Nat.sub_eq_zero_of_le h, abs_le]
      have : (m : ℝ) ≤ (Gp u).natDegree := by exact_mod_cast h
      constructor <;> push_cast <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * ((m - (Gp u).natDegree : ℕ) : ℝ)) -
      (-1 : ℝ) ^ u.card * wt K (Gp u) ^ 2 * m =
        (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * (((m - (Gp u).natDegree : ℕ) : ℝ) - m)) := by ring
  rw [e, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h h0

lemma PiF_nonneg (F : K[X]) : 0 ≤ PiF F :=
  Finset.prod_nonneg fun P _ => by
    have := wt_le_one (K := K) P
    have := wt_nonneg (K := K) P
    nlinarith

lemma PiF_le_one (F : K[X]) : PiF F ≤ 1 :=
  Finset.prod_le_one (fun P _ => by
    have := wt_le_one (K := K) P
    have := wt_nonneg (K := K) P
    nlinarith) fun P _ => by nlinarith [sq_nonneg (wt K P)]

lemma LamF_le (F : K[X]) :
    LamF F ≤ (∑ P ∈ primeDivisors F, (P.natDegree : ℝ) * wt K P ^ 2) *
      ∏ P ∈ primeDivisors F, (1 + wt K P ^ 2) := by
  classical
  have := der_bound (primeDivisors F) (fun P => (P.natDegree : ℝ)) (fun P => wt K P ^ 2)
    (fun _ => Nat.cast_nonneg _) (fun _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_powerset.1 ht
  rw [wt_Gp ht', natDegree_Gp ht', ← Finset.prod_pow]
  push_cast
  ring

lemma LamF_nonneg (F : K[X]) : 0 ≤ LamF F :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

end DFsec

end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def reduced (z : K[X] × K[X]) : K[X] × K[X] :=
  (z.1 / GCDMonoid.gcd z.1 z.2, z.2 / GCDMonoid.gcd z.1 z.2)

def height (z : K[X] × K[X]) := z.1.natDegree + z.2.natDegree

def scalePair (z : K[X] × K[X]) (A : K[X]) : K[X] × K[X] := (A*z.1, A*z.2)

open Classical in
def roots (R : K[X]) (m : ℕ) :=
  (pairs R m).filter (fun z => IsCoprime z.1 z.2)

lemma pairs_iff {m : ℕ} {z : K[X] × K[X]} (hm : m ≤ R.natDegree) :
    z ∈ pairs R m ↔ z.1.Monic ∧ z.2.Monic ∧ height z < m ∧ IsCoprime z.1 R ∧ IsCoprime z.2 R := by
  classical
  simp only [pairs, Finset.mem_filter, Finset.mem_product, mem_Mon, height]
  grind

lemma red_exists {m : ℕ} {z : K[X] × K[X]} (hm : m ≤ R.natDegree) (hz : z ∈ pairs R m) :
    reduced z ∈ roots R m ∧
      ∃ A : K[X], A.Monic ∧ IsCoprime A R ∧ z = scalePair (reduced z) A := by
  classical
  obtain ⟨ha,hb,hh,hc,hd⟩ := (pairs_iff hm).mp hz
  let g := GCDMonoid.gcd z.1 z.2
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb.ne_zero
  have hgm : g.Monic := by
    have h := monic_normalize hg
    unfold g at *
    rwa [normalize_gcd] at h
  have hu : g * (reduced z).1 = z.1 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hv : g * (reduced z).2 = z.2 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hum := hgm.of_mul_monic_left (hu.symm ▸ ha : (g * (reduced z).1).Monic)
  have hvm := hgm.of_mul_monic_left (hv.symm ▸ hb : (g * (reduced z).2).Monic)
  rw [← hu, IsCoprime.mul_left_iff] at hc
  rw [← hv, IsCoprime.mul_left_iff] at hd
  refine ⟨Finset.mem_filter.mpr ⟨(pairs_iff hm).mpr ⟨hum,hvm,?_,hc.2,hd.2⟩,
    isCoprime_div_gcd_div_gcd hb.ne_zero⟩, g, hgm, hc.1, Prod.ext hu.symm hv.symm⟩
  unfold height at hh ⊢
  rw [← hu, ← hv, hgm.natDegree_mul hum, hgm.natDegree_mul hvm] at hh
  omega

lemma roots_unique {m : ℕ} {z w : K[X] × K[X]} (hz : z ∈ roots R m)
    (hw : w ∈ roots R m) (he : z.1*w.2 = w.1*z.2) : z = w := by
  classical
  have hz' := Finset.mem_filter.mp hz
  have hw' := Finset.mem_filter.mp hw
  have za := (mem_Mon.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz'.1).1).1).1
  have wa := (mem_Mon.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw'.1).1).1).1
  have hd : z.1 ∣ w.1 := hz'.2.dvd_of_dvd_mul_right (he ▸ dvd_mul_right z.1 w.2)
  have hd' : w.1 ∣ z.1 := hw'.2.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right w.1 z.2)
  have e := eq_of_monic_of_dvd_of_natDegree_le za wa hd (natDegree_le_of_dvd hd' za.ne_zero)
  rw [e] at he
  exact Prod.ext e.symm (mul_left_cancel₀ za.ne_zero he.symm)

lemma red_iff {m : ℕ} {z w : K[X] × K[X]} (hm : m ≤ R.natDegree)
    (hz : z ∈ pairs R m) (hw : w ∈ pairs R m) :
    z.1*w.2 = w.1*z.2 ↔ reduced z = reduced w := by
  classical
  obtain ⟨hz',A,ha,_,hA⟩ := red_exists hm hz
  obtain ⟨hw',B,hb,_,hB⟩ := red_exists hm hw
  have h1 : z.1*w.2 = A*B*((reduced z).1*(reduced w).2) := by
    calc
      _ = (scalePair (reduced z) A).1 * (scalePair (reduced w) B).2 :=
        congrArg₂ (· * ·) (congrArg Prod.fst hA) (congrArg Prod.snd hB)
      _ = _ := by simp only [scalePair]; ring
  have h2 : w.1*z.2 = A*B*((reduced w).1*(reduced z).2) := by
    calc
      _ = (scalePair (reduced w) B).1 * (scalePair (reduced z) A).2 :=
        congrArg₂ (· * ·) (congrArg Prod.fst hB) (congrArg Prod.snd hA)
      _ = _ := by simp only [scalePair]; ring
  rw [h1, h2, mul_right_inj' (ha.mul hb).ne_zero]
  exact ⟨roots_unique hz' hw', fun h => by rw [h]⟩

open Classical in
lemma diag_fiber {m : ℕ} (hm : m ≤ R.natDegree) {p : Finset (K[X] × K[X])}
    (hp : p ⊆ pairs R m) :
    energy p 0 = ∑ r ∈ roots R m, (∑ z ∈ p with reduced z = r, mass z)^2 := by
  classical
  let f := fun z : K[X] × K[X] => ∑ w ∈ p, if (0 : K[X]) ∣ z.1*w.2 - w.1*z.2 then mass z * mass w else 0
  have hmap : ∀ z ∈ p, reduced z ∈ roots R m := fun z hz => (red_exists hm (hp hz)).1
  change ∑ z ∈ p, f z = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hz',hr⟩ := Finset.mem_filter.mp hz
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [zero_dvd_iff, sub_eq_zero, red_iff hm (hp hz') (hp hw), hr, eq_comm (a := r)]
  split_ifs <;> simp

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def room (m h : ℕ) := (m+1-h)/2

lemma room_iff {m h k : ℕ} : k < room m h ↔ 2*k + h < m := by unfold room; omega

lemma scale_mem {n m : ℕ} (hn : n ≤ R.natDegree) (hm : m ≤ n)
    {r : K[X] × K[X]} (hr : r ∈ roots R n)
    {A : K[X]} (ha : A ∈ CopF R (room m (height r))) :
    scalePair r A ∈ pairs R m ∧ reduced (scalePair r A) = r := by
  classical
  obtain ⟨ha',hc⟩ := Finset.mem_filter.mp ha
  obtain ⟨am,ad⟩ := mem_Mon.mp ha'
  obtain ⟨hu,hv,_,cu,cv⟩ := (pairs_iff hn).mp (Finset.mem_filter.mp hr).1
  have hz : scalePair r A ∈ pairs R m := by
    refine (pairs_iff (hm.trans hn)).mpr ⟨am.mul hu, am.mul hv, ?_,hc.mul_left cu,hc.mul_left cv⟩
    rw [room_iff] at ad
    simp only [scalePair, height, am.natDegree_mul hu, am.natDegree_mul hv]
    unfold height at ad
    omega
  refine ⟨hz, ?_⟩
  obtain ⟨h',B,bm,_,he⟩ := red_exists hn (pair_mono _ hm hz)
  apply roots_unique h' hr
  apply mul_left_cancel₀ bm.ne_zero
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  change A * r.1 = B * (reduced (scalePair r A)).1 at he1
  change A * r.2 = B * (reduced (scalePair r A)).2 at he2
  rw [← mul_assoc, ← he1, mul_left_comm B r.1, ← he2]
  ring

open Classical in
lemma fiber_sum {n m : ℕ} (hn : n ≤ R.natDegree) (hm : m ≤ n)
    {r : K[X] × K[X]} (hr : r ∈ roots R n) (f : K[X] × K[X] → ℝ) :
    ∑ z ∈ pairs R m with reduced z = r, f z =
      ∑ A ∈ CopF R (room m (height r)), f (scalePair r A) := by
  classical
  obtain ⟨hu,hv,_,_,_⟩ := (pairs_iff hn).mp (Finset.mem_filter.mp hr).1
  symm
  refine Finset.sum_nbij (scalePair r) (fun _ ha => Finset.mem_filter.mpr (scale_mem hn hm hr ha))
    ?_ ?_ (fun _ _ => rfl)
  · intro A _ B _ h
    exact mul_right_cancel₀ hu.ne_zero (congrArg Prod.fst h)
  · intro z hz
    obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,A,am,hc,ha⟩ := red_exists (hm.trans hn) hz'
    rw [he] at ha
    refine ⟨A, Finset.mem_filter.mpr ⟨mem_Mon.mpr ⟨am,room_iff.mpr ?_⟩,hc⟩,ha.symm⟩
    have hh := ((pairs_iff (hm.trans hn)).mp hz').2.2.1
    rw [ha] at hh
    simp only [scalePair, height, am.natDegree_mul hu, am.natDegree_mul hv] at hh
    unfold height
    omega

open Classical in
lemma fiber_mass {n m : ℕ} (hn : n ≤ R.natDegree) (hm : m ≤ n)
    {r : K[X] × K[X]} (hr : r ∈ roots R n) :
    ∑ z ∈ pairs R m with reduced z = r, mass z =
      mass r * DF R (room m (height r)) := by
  obtain ⟨hu,hv,_,_,_⟩ := (pairs_iff hn).mp (Finset.mem_filter.mp hr).1
  rw [fiber_sum hn hm hr, DF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A ha => ?_
  have am := (mem_Mon.mp (Finset.mem_filter.mp ha).1).1
  simp only [scalePair, mass, wt_mul am.ne_zero hu.ne_zero, wt_mul am.ne_zero hv.ne_zero]
  ring

lemma diagonal_formula {m : ℕ} (hm : m ≤ R.natDegree) :
    energy (pairs R m) 0 =
      ∑ r ∈ roots R m, mass r ^ 2 * DF R (room m (height r)) ^ 2 := by
  classical
  rw [diag_fiber hm (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [fiber_mass hm (le_refl m) hr, mul_pow]

open Classical in
lemma diagonal_band {m n : ℕ} (hn : n ≤ R.natDegree) (hm : m ≤ n) :
    energy (pairs R n \ pairs R m) 0 =
      ∑ r ∈ roots R n, mass r ^ 2 * (DF R (room n (height r)) - DF R (room m (height r))) ^ 2 := by
  classical
  rw [diag_fiber hn Finset.sdiff_subset]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hset : ((pairs R n \ pairs R m).filter fun z => reduced z = r) =
      ((pairs R n).filter fun z => reduced z = r) \ ((pairs R m).filter fun z => reduced z = r) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hset, Finset.sum_sdiff_eq_sub (Finset.filter_subset_filter _ (pair_mono R hm)),
    fiber_mass hn (le_refl n) hr, fiber_mass hn hm hr, ← mul_sub, mul_pow]

lemma DF_le (R : K[X]) (m : ℕ) : DF R m ≤ m := by
  classical
  rw [DF, ← sum_wt_sq_Mon (K := K)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

lemma DF_nonneg (R : K[X]) (m : ℕ) : 0 ≤ DF R m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mass_roots_le {m : ℕ} (hm : m ≤ R.natDegree) :
    ∑ r ∈ roots R m, mass r ^ 2 ≤ DF R m ^ 2 := by
  classical
  have hsub : roots R m ⊆ CopF R m ×ˢ CopF R m := by
    intro r hr
    obtain ⟨hu,hv,h,cu,cv⟩ := (pairs_iff hm).mp (Finset.mem_filter.mp hr).1
    unfold height at h
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_Mon.mpr ⟨hu,by omega⟩,cu⟩,
      Finset.mem_filter.mpr ⟨mem_Mon.mpr ⟨hv,by omega⟩,cv⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_product, DF, sq (∑ C ∈ CopF R m, _), Finset.sum_mul_sum]
  simp only [mass, mul_pow]

open Classical in
lemma band_bound (hR : R.Monic) {m n : ℕ} (hn : n ≤ R.natDegree) (hm : m ≤ n) :
    energy (pairs R n \ pairs R m) 0 ≤
      (PiF R * n + LamF R)^2 * (PiF R * (n-m+1 : ℝ) + 2*LamF R)^2 := by
  have hπ := PiF_nonneg R
  have hlam := LamF_nonneg R
  rw [diagonal_band hn hm]
  have hb : (∑ r ∈ roots R n, mass r ^ 2) ≤ (PiF R * n + LamF R)^2 :=
    (mass_roots_le hn).trans (pow_le_pow_left₀ (DF_nonneg _ _) (by
      linarith [(abs_le.mp (DF_approx hR n)).2]) 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h0 : (room m (height r) : ℝ) ≤ room n (height r) := by
    exact_mod_cast (show room m (height r) ≤ room n (height r) by unfold room; omega)
  have h1 : (room n (height r) : ℝ) + m ≤ room m (height r) + (n : ℝ) + 1 := by
    exact_mod_cast (show room n (height r) + m ≤ room m (height r) + n + 1 by unfold room; omega)
  rw [← sq_abs (DF R _ - _)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have ha := abs_le.mp (DF_approx hR (room n (height r)))
  have hc := abs_le.mp (DF_approx hR (room m (height r)))
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h0 hπ, mul_le_mul_of_nonneg_left h1 hπ]

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def smooth (R : K[X]) (k m : ℕ) :=
  ∑ A ∈ CopF R m, wt K A ^ 2 * ((m - A.natDegree : ℕ) : ℝ)^k

lemma smooth_recur (R : K[X]) (k m : ℕ) :
    smooth R k (m+1) =
      ∑ A ∈ CopF R (m+1), wt K A^2 * (((m-A.natDegree : ℕ) : ℝ)+1)^k := by
  classical
  refine Finset.sum_congr rfl fun A ha => ?_
  have h := (mem_Mon.mp (Finset.mem_filter.mp ha).1).2
  rw [show m+1-A.natDegree = m-A.natDegree+1 by omega, Nat.cast_add, Nat.cast_one]

lemma smooth_extend (R : K[X]) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    smooth R k m = ∑ A ∈ CopF R (m+1), wt K A^2 * ((m-A.natDegree : ℕ) : ℝ)^k := by
  classical
  apply Finset.sum_subset
  · intro A ha
    simp only [CopF, Finset.mem_filter, mem_Mon] at ha ⊢
    exact ⟨⟨ha.1.1,by omega⟩,ha.2⟩
  · intro A ha h
    simp only [CopF, Finset.mem_filter, mem_Mon] at ha h
    have he : m ≤ A.natDegree := by
      by_contra! hh
      exact h ⟨⟨ha.1.1,hh⟩,ha.2⟩
    rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, zero_pow hk.ne', mul_zero]

lemma smooth_succ (R : K[X]) (m : ℕ) :
    smooth R 1 (m+1) = smooth R 1 m + DF R (m+1) ∧
    smooth R 2 (m+1) = smooth R 2 m + 2*smooth R 1 m + DF R (m+1) ∧
    smooth R 3 (m+1) = smooth R 3 m + 3*smooth R 2 m + 3*smooth R 1 m + DF R (m+1) := by
  classical
  rw [smooth_recur R 1, smooth_recur R 2, smooth_recur R 3,
    smooth_extend R (by decide : 0 < 1), smooth_extend R (by decide : 0 < 2),
    smooth_extend R (by decide : 0 < 3), DF]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring,
    Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

lemma smooth_zero (R : K[X]) (k : ℕ) : smooth R k 0 = 0 := by
  classical
  simp [smooth, CopF, Mon]

lemma smooth_approx (hR : R.Monic) (m : ℕ) :
    |smooth R 1 m - PiF R * (m:ℝ)*(m+1)/2| ≤ LamF R * m ∧
    |smooth R 2 m - PiF R * (m:ℝ)*(m+1)*(2*m+1)/6| ≤ LamF R * (m:ℝ)^2 ∧
    |smooth R 3 m - PiF R * (m:ℝ)^2*(m+1)^2/4| ≤ LamF R * (m:ℝ)^3 := by
  classical
  induction m with
  | zero => simp [smooth_zero]
  | succ m ih =>
    obtain ⟨h1,h2,h3⟩ := smooth_succ R m
    have h := DF_approx hR (m+1)
    simp only [abs_le] at ih h ⊢
    push_cast at h ⊢
    rw [h1,h2,h3]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma smooth_bound (hR : R.Monic) (m : ℕ) :
    |smooth R 2 m - PiF R * (m:ℝ)^3/3| ≤ (LamF R + 1)*(m:ℝ)^2 ∧
    |smooth R 3 m - PiF R * (m:ℝ)^4/4| ≤ (LamF R + 1)*(m:ℝ)^3 := by
  classical
  by_cases hm : m = 0
  · simp [hm,smooth_zero]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h := smooth_approx hR m
  have hu := PiF_le_one R
  have hl := PiF_nonneg R
  have h1 := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ m by positivity)
  have h2 := mul_le_mul_of_nonneg_right hu (sq_nonneg (m:ℝ))
  have h3 := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (m:ℝ)^3 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ m by positivity)
  have h5 := mul_le_mul_of_nonneg_left hm' (sq_nonneg (m:ℝ))
  have h6 : 0 ≤ PiF R * (m:ℝ) := by positivity
  have h7 : 0 ≤ PiF R * (m:ℝ)^2 := by positivity
  have h8 : 0 ≤ PiF R * (m:ℝ)^3 := by positivity
  simp only [abs_le] at h ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def quad (m : ℕ) (z : K[X] × K[X]) :=
  mass z^2 * ((m-height z : ℕ) : ℝ)^2

lemma quad_eq {m : ℕ} (hm : m ≤ R.natDegree) :
    ∑ z ∈ pairs R m, quad m z =
      ∑ A ∈ CopF R m, wt K A^2 * smooth R 2 (m-A.natDegree) := by
  classical
  let p := (CopF R m).sigma (fun A => CopF R (m-A.natDegree))
  have mem (A B : K[X]) : (⟨A,B⟩ : Σ _ : K[X], K[X]) ∈ p ↔ (A,B) ∈ pairs R m := by
    rw [pairs_iff hm]
    simp only [p, Finset.mem_sigma, CopF, Finset.mem_filter, mem_Mon, height]
    grind
  simp only [smooth, Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun z => (z.1,z.2)) (fun z => ⟨z.1,z.2⟩)
    (fun z => (mem _ _).mp) (fun z => (mem _ _).mpr) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun z _ => ?_)
  simp only [quad, mass, height, Nat.sub_sub, mul_pow, mul_assoc]

lemma quad_approx (hR : R.Monic) {m : ℕ} (hm : m ≤ R.natDegree) :
    |(∑ z ∈ pairs R m, quad m z) - PiF R^2 * (m:ℝ)^4 / 12| ≤
      2 * (LamF R + 1) * (m:ℝ)^3 := by
  classical
  have hl := LamF_nonneg R
  have hp := PiF_nonneg R
  have hA : |(∑ z ∈ pairs R m, quad m z) - PiF R/3 * smooth R 3 m| ≤
      (LamF R + 1) * (m:ℝ)^3 := by
    rw [quad_eq hm, show smooth R 3 m = ∑ A ∈ CopF R m, wt K A ^ 2 * ((m-A.natDegree : ℕ) : ℝ)^3 from rfl, Finset.mul_sum (a := PiF R / 3), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ A ∈ CopF R m, wt K A^2 * ((LamF R + 1)*(m:ℝ)^2) := by
        refine Finset.sum_le_sum fun A _ => ?_
        rw [show wt K A^2 * smooth R 2 (m-A.natDegree) -
            PiF R/3 * (wt K A^2 * ((m-A.natDegree : ℕ) : ℝ)^3) =
            wt K A^2 * (smooth R 2 (m-A.natDegree) - PiF R * ((m-A.natDegree : ℕ) : ℝ)^3 / 3)
            by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((smooth_bound hR _).1.trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.sub_le _ _)) _) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (DF_le R m) (by positivity :
          0 ≤ (LamF R + 1)*(m:ℝ)^2)).trans_eq (by ring)
  have hB := mul_le_mul_of_nonneg_left (smooth_bound hR m).2 (show 0 ≤ PiF R/3 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ PiF R / 3 by positivity), ← abs_mul] at hB
  have hC := mul_le_mul_of_nonneg_right (PiF_le_one R)
    (show 0 ≤ (LamF R + 1)*(m:ℝ)^3 by positivity)
  have hD : 0 ≤ (LamF R + 1)*(m:ℝ)^3 := by positivity
  rw [abs_of_nonneg (show 0 ≤ PiF R / 3 by positivity), abs_le] at hB
  rw [abs_le] at hA ⊢
  constructor <;> linarith

def rootQuad (R : K[X]) (m : ℕ) := ∑ r ∈ roots R m, quad m r

-- On each reduced fraction, the admissible common factors have degree
-- less than half the remaining degree. Squaring their mass gives the factor 4.
lemma diagonal_quad (hR : R.Monic) {m : ℕ} (hm : m ≤ R.natDegree) :
    |4 * energy (pairs R m) 0 - PiF R^2 * rootQuad R m| ≤
      6*(LamF R+1)*(m:ℝ)^3 := by
  classical
  have hl := LamF_nonneg R
  have hp := PiF_nonneg R
  have hu := PiF_le_one R
  have hmass := (mass_roots_le hm).trans (pow_le_pow_left₀ (DF_nonneg R m) (DF_le R m) 2)
  rw [diagonal_formula hm, rootQuad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ r ∈ roots R m, mass r^2 * (6*(LamF R+1)*m))
    (Finset.sum_le_sum fun r _ => ?_) ?_
  · let a := room m (height r)
    let b := m-height r
    have hab : (b:ℝ) ≤ 2*a ∧ 2*(a:ℝ) ≤ b+1 := by
      exact_mod_cast (show b ≤ 2*a ∧ 2*a ≤ b+1 by unfold a b room; omega)
    have ha : (a:ℝ) ≤ m := by exact_mod_cast (show a ≤ m by unfold a room; omega)
    have hb : (b:ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hf := abs_le.mp (DF_approx hR a)
    have hx : |2 * DF R a - PiF R * b| ≤ 2*(LamF R+1) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hab.1 hp, mul_le_mul_of_nonneg_left hab.2 hp]
    have hy : |2 * DF R a + PiF R * b| ≤ 3*(m:ℝ) := by
      rw [abs_of_nonneg (by have := DF_nonneg R a; positivity : 0 ≤ 2 * DF R a + PiF R * b)]
      nlinarith [DF_le R a, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    rw [show 4*(mass r^2 * DF R (room m (height r))^2) - PiF R^2 * quad m r =
        mass r^2 * ((2*DF R a-PiF R*b)*(2*DF R a+PiF R*b)) by unfold quad a b; ring,
      abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq
      (by ring)) (sq_nonneg _)
  · rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 6*(LamF R+1)*m)).trans_eq
      (by ring)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def sqProd (R : K[X]) := ∏ P ∈ primeDivisors R, (1 - wt K P ^ 4)
def xi (K : Type) [Field K] [Fintype K] := (Fintype.card K : ℝ)⁻¹

lemma xi_pos : 0 < xi K := by unfold xi; positivity

lemma xi_half : xi K ≤ 1/2 := by
  classical
  rw [xi, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) two_le_card

lemma wt_xi (G : K[X]) : wt K G ^ 2 = xi K ^ G.natDegree := by rw [wt_sq, xi, inv_pow]

lemma degree_four (m : ℕ) (f : ℕ → ℝ) :
    ∑ A ∈ Mon K m, wt K A ^ 4 * f A.natDegree =
      ∑ i ∈ Finset.range m, xi K ^ i * f i := by
  classical
  rw [sum_Mon]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun A hA => by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, wt_sq, (mem_monicOfDegree.mp hA).2],
    Finset.sum_const, card_monicOfDegree, nsmul_eq_mul, xi, inv_pow]
  push_cast
  have h : (0:ℝ) < Fintype.card K := by positivity
  rw [← inv_pow]
  have hn := pow_ne_zero i h.ne'
  field_simp
  rw [one_div, inv_pow, mul_right_comm, mul_inv_cancel₀ hn, one_mul]

lemma geom_exact (m : ℕ) :
    (1 - xi K) * (∑ A ∈ Mon K m, wt K A ^ 4) = 1 - xi K ^ m := by
  classical
  have h := degree_four (K := K) m (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  linear_combination -mul_geom_sum (xi K) m

lemma geom_deg (m : ℕ) : (∑ A ∈ Mon K m, wt K A ^ 4 * A.natDegree) ≤ 2 := by
  classical
  rw [degree_four (K := K) m (fun i => (i : ℝ))]
  have hx := xi_half (K := K)
  have hp := xi_pos (K := K)
  suffices (∑ i ∈ Finset.range m, xi K ^ i * (i:ℝ)) + 2*((m:ℝ)+1)*xi K ^ m ≤ 2 by
    exact (le_add_of_nonneg_right (by positivity)).trans this
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((m:ℝ)+2)*xi K ^ m by positivity)
    linarith

lemma xi_small (m : ℕ) : (m:ℝ) * xi K ^ m ≤ 1 := by
  classical
  have hp := xi_pos (K := K)
  suffices ((m:ℝ)+1) * xi K ^ m ≤ 1 by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans this
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have h := mul_le_mul_of_nonneg_left (xi_half (K := K))
      (show 0 ≤ ((m:ℝ)+2)*xi K ^ m by positivity)
    linarith [show 0 ≤ (m:ℝ) * xi K ^ m by positivity]

lemma geom_sieved (hR : R.Monic) (m : ℕ) :
    (1-xi K) * (∑ A ∈ CopF R m, wt K A ^ 4) =
      ∑ u ∈ (primeDivisors R).powerset, (-1:ℝ)^u.card *
        (wt K (Gp u)^4 * (1 - xi K ^ (m-(Gp u).natDegree))) := by
  classical
  have h : (∑ A ∈ CopF R m, wt K A ^ 4) =
      ∑ A ∈ Mon K m, (if ∀ P ∈ primeDivisors R, ¬ P ∣ A then (1:ℝ) else 0)*wt K A ^ 4 := by
    rw [CopF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [isCoprime_iff_forall hR.ne_zero]
    split_ifs <;> simp
  rw [h, Finset.sum_congr rfl fun A _ => by
    rw [sieve_indicator (Finset.Subset.refl (primeDivisors R)) A, Finset.sum_mul],
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hg := monic_Gp (Finset.mem_powerset.mp hu)
  rw [← geom_exact]
  have he : (∑ A ∈ Mon K m, if Gp u ∣ A then wt K A^4 else 0) =
      wt K (Gp u)^4 * ∑ A ∈ Mon K (m-(Gp u).natDegree), wt K A^4 := by
    rw [sum_Mon_dvd hg m (fun A => wt K A ^ 4), Finset.mul_sum]
    refine Finset.sum_congr rfl fun A ha => ?_
    rw [wt_mul hg.ne_zero (mem_Mon.mp ha).1.ne_zero, mul_pow]
  rw [show (-1:ℝ)^u.card * (wt K (Gp u)^4 * ((1-xi K) *
      ∑ A ∈ Mon K (m-(Gp u).natDegree), wt K A^4)) =
      (1-xi K) * ((-1:ℝ)^u.card * (wt K (Gp u)^4 *
      ∑ A ∈ Mon K (m-(Gp u).natDegree), wt K A^4)) by ring, ← he, Finset.mul_sum (a := (-1:ℝ)^u.card)]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold Gp
  split_ifs <;> ring

def plusProd (R : K[X]) := ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2)

lemma geom_approx (hR : R.Monic) (m : ℕ) :
    (m:ℝ) * |(1-xi K) * (∑ A ∈ CopF R m, wt K A ^ 4) - sqProd R| ≤ plusProd R := by
  classical
  have hp := xi_pos (K := K)
  have hq : xi K ≤ 1 := by linarith [xi_half (K := K)]
  rw [geom_sieved hR, sqProd, ← prod_one_sub_eq, ← Finset.sum_sub_distrib, plusProd, ← prod_one_add_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg m)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hg := wt_Gp (Finset.mem_powerset.mp hu)
  rw [Finset.prod_pow, Finset.prod_pow, ← hg, ← mul_sub,
    show ∀ x y : ℝ, x*(1-y)-x = -(x*y) by intros; ring, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_neg, abs_of_nonneg (by positivity)]
  let d := (Gp u).natDegree
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, wt_xi]
  have hn : xi K ^ (d+(m-d)) ≤ xi K ^ m := pow_le_pow_of_le_one hp.le hq (by omega)
  calc
    _ = ((m:ℝ) * xi K ^ (d+(m-d))) * xi K ^ d := by rw [pow_add]; unfold d; ring
    _ ≤ 1 * xi K ^ d := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)).trans (xi_small m)) (by positivity)
    _ = _ := one_mul _

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
lemma fiber_quad {m : ℕ} (hm : m ≤ R.natDegree)
    {r : K[X] × K[X]} (hr : r ∈ roots R m) :
    ∑ z ∈ pairs R m with reduced z = r, quad m z =
      ∑ A ∈ CopF R m, mass r^2 * wt K A^4 *
        ((m-height r-2*A.natDegree : ℕ) : ℝ)^2 := by
  obtain ⟨hu,hv,_,_,_⟩ := (pairs_iff hm).mp (Finset.mem_filter.mp hr).1
  rw [fiber_sum hm (le_refl m) hr]
  have hsub : CopF R (room m (height r)) ⊆ CopF R m := by
    intro A ha
    simp only [CopF, Finset.mem_filter, mem_Mon, room_iff] at ha ⊢
    exact ⟨⟨ha.1.1,by omega⟩,ha.2⟩
  have he := Finset.sum_subset hsub (f := fun A => mass r^2 * wt K A^4 *
    ((m-height r-2*A.natDegree : ℕ) : ℝ)^2)
  refine Eq.trans ?_ (he ?_)
  · refine Finset.sum_congr rfl fun A ha => ?_
    have am := (mem_Mon.mp (Finset.mem_filter.mp ha).1).1
    simp only [quad, mass, height, scalePair, wt_mul am.ne_zero hu.ne_zero,
      wt_mul am.ne_zero hv.ne_zero, am.natDegree_mul hu, am.natDegree_mul hv]
    rw [show m - (A.natDegree + r.1.natDegree + (A.natDegree + r.2.natDegree)) =
      m - (r.1.natDegree + r.2.natDegree) - 2*A.natDegree by omega]
    ring
  · intro A ha hb
    obtain ⟨ha',hc⟩ := Finset.mem_filter.mp ha
    have h : ¬ 2*A.natDegree + height r < m := fun hh => hb (Finset.mem_filter.mpr
      ⟨mem_Mon.mpr ⟨(mem_Mon.mp ha').1,room_iff.mpr hh⟩,hc⟩)
    rw [show m-height r-2*A.natDegree = 0 by omega]
    simp

lemma sq_shift (m h d : ℕ) :
    |((m-h-2*d : ℕ):ℝ)^2 - ((m-h : ℕ):ℝ)^2| ≤ 4 * (m:ℝ) * d := by
  classical
  let a : ℝ := (m-h-2*d : ℕ)
  let b : ℝ := (m-h : ℕ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : a ≤ b := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc : b ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hd : b ≤ a + 2*(d:ℝ) := by
    unfold a b
    exact_mod_cast (show m-h ≤ m-h-2*d+2*d by omega)
  change |a^2-b^2| ≤ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)),
    sq_sub_sq]
  exact (mul_le_mul (show b+a ≤ 2*(m:ℝ) by linarith) (show b-a ≤ 2*(d:ℝ) by linarith)
    (by linarith) (by positivity)).trans_eq (by ring)

lemma quad_remove {m : ℕ} (hm : m ≤ R.natDegree) :
    |(∑ z ∈ pairs R m, quad m z) - rootQuad R m * (∑ A ∈ CopF R m, wt K A^4)| ≤
      8 * (m:ℝ)^3 := by
  classical
  have hmap : ∀ z ∈ pairs R m, reduced z ∈ roots R m := fun _ hz => (red_exists hm hz).1
  have hg : (∑ A ∈ CopF R m, wt K A^4 * A.natDegree) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)).trans
      (geom_deg m)
  have hs := (mass_roots_le hm).trans (pow_le_pow_left₀ (DF_nonneg R m) (DF_le R m) 2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, rootQuad, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ r ∈ roots R m, mass r^2 * (4*(m:ℝ)) * 2)
    (Finset.sum_le_sum fun r hr => ?_) ?_
  · rw [fiber_quad hm hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ mass r^2 * (4*(m:ℝ))))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [show mass r^2 * wt K A^4 * ((m-height r-2*A.natDegree : ℕ) : ℝ)^2 -
        quad m r * wt K A^4 = mass r^2 * wt K A^4 *
        (((m-height r-2*A.natDegree : ℕ) : ℝ)^2 - ((m-height r : ℕ) : ℝ)^2) by unfold quad; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ mass r^2 * wt K A^4)]
    exact (mul_le_mul_of_nonneg_left (sq_shift m (height r) A.natDegree)
      (by positivity : 0 ≤ mass r^2 * wt K A^4)).trans_eq (by ring)
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ 4*(m:ℝ))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma rootQuad_le {m : ℕ} (hm : m ≤ R.natDegree) : rootQuad R m ≤ (m:ℝ)^4 := by
  classical
  have hs := (mass_roots_le hm).trans (pow_le_pow_left₀ (DF_nonneg R m) (DF_le R m) 2)
  refine le_trans ?_ (show (∑ r ∈ roots R m, mass r ^ 2) * (m:ℝ)^2 ≤ (m:ℝ)^4 from
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le m (height r))) 2) (sq_nonneg _)

lemma rootQuad_asymp (hR : R.Monic) {m : ℕ} (hm : m ≤ R.natDegree) :
    |sqProd R * rootQuad R m - (1-xi K) * (PiF R^2 * (m:ℝ)^4/12)| ≤
      (plusProd R + 8 + 2*(LamF R+1)) * (m:ℝ)^3 := by
  classical
  have hx := xi_pos (K := K)
  have hy := xi_half (K := K)
  have hq : 0 ≤ 1-xi K := by linarith
  have hr : 0 ≤ rootQuad R m := Finset.sum_nonneg (fun _ _ => by unfold quad; positivity)
  have hl := LamF_nonneg R
  have h1 := mul_le_mul_of_nonneg_left (geom_approx hR m) (pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) 3)
  have h2 := mul_le_mul_of_nonneg_right (rootQuad_le hm)
    (abs_nonneg ((1-xi K) * (∑ A ∈ CopF R m, wt K A ^ 4) - sqProd R))
  have h5 := mul_le_mul_of_nonneg_left (neg_le_abs ((1-xi K) * (∑ A ∈ CopF R m, wt K A ^ 4) - sqProd R)) hr
  have h6 := mul_le_mul_of_nonneg_left (le_abs_self ((1-xi K) * (∑ A ∈ CopF R m, wt K A ^ 4) - sqProd R)) hr
  have h7 := abs_le.mp (quad_remove hm)
  have h8 := abs_le.mp (quad_approx hR hm)
  have h9 : 0 ≤ xi K * (m:ℝ)^3 := by positivity
  have h10 : 0 ≤ xi K * LamF R * (m:ℝ)^3 := by positivity
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h7.1 hq, mul_le_mul_of_nonneg_left h7.2 hq,
    mul_le_mul_of_nonneg_left h8.1 hq, mul_le_mul_of_nonneg_left h8.2 hq]

end
end OMA.AY

-- Adapted from proofs/arxiv-2107.02037.R1.H1.lean
namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial

section PerS

variable {K : Type} [Field K] [Fintype K]

noncomputable def Fs (R : K[X]) (s : Finset K[X]) : K[X] := R /ₘ Gp s

open Classical in
noncomputable def Ss (R : K[X]) (s : Finset K[X]) : Finset K[X] := s.filter (fun P => ¬ P ∣ Fs R s)

omit [Fintype K] in
lemma Fs_mul {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) : Fs R s * Gp s = R :=
  divByMonic_mul_eq (monic_Gp hs) (prod_dvd_of_subset hs)

omit [Fintype K] in
lemma Fs_monic {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fs R s).Monic :=
  quo_monic hR hs

omit [Fintype K] in
lemma natDegree_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fs R s).natDegree + (Gp s).natDegree = R.natDegree := by
  classical
  conv_rhs => rw [← Fs_mul hs]
  rw [(Fs_monic hR hs).natDegree_mul (monic_Gp hs)]

omit [Fintype K] in
lemma mem_of_dvd_Gp {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (h : P ∣ Gp s) : P ∈ s := by
  classical
  by_contra hPs
  have hc := isCoprime_prod_of_not_mem hs hP hPs
  exact (irreducible_of_mem_primeDivisors hP).not_isUnit (hc.isUnit_of_dvd' h dvd_rfl)

omit [Fintype K] in
lemma dvd_Fs_of_not_mem {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (hPs : P ∉ s) : P ∣ Fs R s := by
  classical
  have hdvd : P ∣ Fs R s * Gp s := by
    rw [Fs_mul hs]
    exact dvd_of_mem_primeDivisors hP
  rcases (irreducible_of_mem_primeDivisors hP).prime.dvd_or_dvd hdvd with h | h
  · exact h
  · exact absurd (mem_of_dvd_Gp hs hP h) hPs

omit [Fintype K] in
open Classical in
lemma Ss_subset (R : K[X]) (s : Finset K[X]) : Ss R s ⊆ s := Finset.filter_subset _ _

omit [Fintype K] in
open Classical in
lemma not_dvd_of_mem_Ss {R P : K[X]} {s : Finset K[X]} (h : P ∈ Ss R s) : ¬ P ∣ Fs R s :=
  (Finset.mem_filter.1 h).2

omit [Fintype K] in
lemma hcop_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) (A : K[X]) :
    IsCoprime A R ↔ IsCoprime A (Fs R s) ∧ ∀ P ∈ Ss R s, ¬ P ∣ A := by
  classical
  constructor
  · intro h
    refine ⟨h.of_isCoprime_of_dvd_right ⟨Gp s, (Fs_mul hs).symm⟩, fun P hP => ?_⟩
    exact not_dvd_of_isCoprime h (hs (Ss_subset R s hP))
  · rintro ⟨h1, h2⟩
    refine isCoprime_of_forall hR.ne_zero fun P hP hPA => ?_
    by_cases hPF : P ∣ Fs R s
    · have hPF' : P ∈ primeDivisors (Fs R s) :=
        (mem_primeDivisors_iff (Fs_monic hR hs).ne_zero).2
          ⟨monic_of_mem_primeDivisors hP, irreducible_of_mem_primeDivisors hP, hPF⟩
      exact not_dvd_of_isCoprime h1 hPF' hPA
    · have hPs : P ∈ s := by
        by_contra hPs
        exact hPF (dvd_Fs_of_not_mem hs hP hPs)
      exact h2 P (Finset.mem_filter.2 ⟨hPs, hPF⟩) hPA

omit [Fintype K] in
open Classical in
lemma primes_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    primeDivisors (Fs R s) = primeDivisors R \ Ss R s := by
  ext P
  rw [Finset.mem_sdiff, mem_primeDivisors_iff (Fs_monic hR hs).ne_zero,
    mem_primeDivisors_iff hR.ne_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, h3.trans ⟨Gp s, (Fs_mul hs).symm⟩⟩, fun h => not_dvd_of_mem_Ss h h3⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_⟩
    have hP : P ∈ primeDivisors R := (mem_primeDivisors_iff hR.ne_zero).2 ⟨h1, h2, h3⟩
    by_cases hPs : P ∈ s
    · by_contra hPF
      exact h4 (Finset.mem_filter.2 ⟨hPs, hPF⟩)
    · exact dvd_Fs_of_not_mem hs hP hPs

omit [Fintype K] in
lemma primes_Fs_subset {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    primeDivisors (Fs R s) ⊆ primeDivisors R := by
  classical
  rw [primes_Fs hR hs]
  exact Finset.sdiff_subset

lemma PiF_Fs_mul {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    PiF (Fs R s) * ∏ P ∈ Ss R s, (1 - wt K P ^ 2) = PiF R := by
  classical
  rw [PiF, PiF, primes_Fs hR hs]
  exact Finset.prod_sdiff ((Ss_subset R s).trans hs)

lemma card_adjoinRoot {F : K[X]} (hF : F.Monic) :
    Nat.card (AdjoinRoot F) = Fintype.card K ^ F.natDegree := by
  classical
  have := hF.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis' hF).finrank,
    AdjoinRoot.powerBasis'_dim, Nat.card_eq_fintype_card]

lemma card_units_le {F : K[X]} (hF : F.Monic) :
    (Nat.card (AdjoinRoot F)ˣ : ℝ) ≤ (Fintype.card K : ℝ) ^ F.natDegree := by
  classical
  have := finite_adjoinRoot hF
  have h : Nat.card (AdjoinRoot F)ˣ ≤ Nat.card (AdjoinRoot F) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  rw [card_adjoinRoot hF] at h
  exact_mod_cast h

noncomputable def LamR (R : K[X]) : ℝ :=
  (∑ P ∈ primeDivisors R, (P.natDegree : ℝ) * wt K P ^ 2) *
    ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2)

noncomputable def X4 (R : K[X]) : ℝ := ∏ P ∈ primeDivisors R, (1 + 4 * wt K P ^ 2)

noncomputable def Sig1 (R : K[X]) : ℝ := ∑ P ∈ primeDivisors R, (P.natDegree : ℝ) * wt K P ^ 2

lemma pow_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fintype.card K : ℝ) ^ (Fs R s).natDegree =
      (Fintype.card K : ℝ) ^ R.natDegree * ∏ P ∈ s, wt K P ^ 2 := by
  classical
  rw [Finset.prod_pow, ← wt_Gp hs, wt_sq, ← natDegree_Fs hR hs, pow_add]
  have : (0 : ℝ) < (Fintype.card K : ℝ) ^ (Gp s).natDegree :=
    pow_pos (by linarith [two_le_card (K := K)]) _
  field_simp

end PerS
section Units

variable {K : Type} [Field K] [Fintype K]

lemma monicOfDegree_mk_inj {F A B : K[X]} (hF : F.Monic) (hA : A ∈ monicOfDegree K F.natDegree)
    (hB : B ∈ monicOfDegree K F.natDegree) (h : AdjoinRoot.mk F A = AdjoinRoot.mk F B) :
    A = B := by
  classical
  rw [mem_monicOfDegree] at hA hB
  have hdvd : F ∣ A - B := AdjoinRoot.mk_eq_mk.1 h
  by_contra hne
  have hlt : degree (A - B) < degree A := by
    refine degree_sub_lt_left ?_ hA.1.ne_zero ?_
    · rw [degree_eq_natDegree hA.1.ne_zero, degree_eq_natDegree hB.1.ne_zero, hA.2, hB.2]
    · rw [hA.1.leadingCoeff, hB.1.leadingCoeff]
  have hFA : degree A = degree F := by
    rw [degree_eq_natDegree hA.1.ne_zero, degree_eq_natDegree hF.ne_zero, hA.2]
  rw [hFA] at hlt
  exact hne (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hdvd hlt))

open Classical in
lemma card_units_eq {F : K[X]} (hF : F.Monic) :
    Nat.card (AdjoinRoot F)ˣ =
      ((monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F)).card := by
  have := finite_adjoinRoot hF
  set S := (monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F) with hS
  let g : S → (AdjoinRoot F)ˣ := fun A => (isUnit_mk_iff.2 (Finset.mem_filter.1 A.2).2).unit
  have hg : Function.Bijective g := by
    constructor
    · intro A B h
      have h' : AdjoinRoot.mk F A.1 = AdjoinRoot.mk F B.1 := by
        have := congrArg Units.val h
        simpa only [g, IsUnit.unit_spec] using this
      exact Subtype.ext (monicOfDegree_mk_inj hF (Finset.mem_filter.1 A.2).1
        (Finset.mem_filter.1 B.2).1 h')
    · intro u
      obtain ⟨C, hC⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot F)
      have hlt : degree (C %ₘ F) < degree F := degree_modByMonic_lt C hF
      have hmk : AdjoinRoot.mk F (F + C %ₘ F) = u := by
        rw [map_add, AdjoinRoot.mk_self, zero_add, ← hC]
        refine AdjoinRoot.mk_eq_mk.2 ⟨-(C /ₘ F), ?_⟩
        rw [modByMonic_eq_sub_mul_div C F]
        ring
      have hmem : F + C %ₘ F ∈ S := by
        rw [hS, Finset.mem_filter, mem_monicOfDegree]
        refine ⟨⟨hF.add_of_left hlt, natDegree_add_eq_left_of_degree_lt hlt⟩, ?_⟩
        apply isUnit_mk_iff.1
        rw [hmk]
        exact u.isUnit
      refine ⟨⟨F + C %ₘ F, hmem⟩, Units.ext ?_⟩
      simp only [g, IsUnit.unit_spec]
      exact hmk
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_coe]

open Classical in
lemma card_monicOfDegree_dvd {G : K[X]} (hG : G.Monic) {n : ℕ} (h : G.natDegree ≤ n) :
    ((monicOfDegree K n).filter (fun A => G ∣ A)).card = Fintype.card K ^ (n - G.natDegree) := by
  rw [← card_monicOfDegree]
  refine Finset.card_nbij' (fun A => A /ₘ G) (fun C => G * C) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree] at hA
    rw [Finset.mem_coe, mem_monicOfDegree]
    refine ⟨monic_divByMonic_of_dvd hA.1.1 hG hA.2, ?_⟩
    rw [natDegree_divByMonic A hG, hA.1.2]
  · intro C hC
    rw [Finset.mem_coe, mem_monicOfDegree] at hC
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree]
    refine ⟨⟨hG.mul hC.1, ?_⟩, dvd_mul_right G C⟩
    rw [hG.natDegree_mul hC.1, hC.2]
    omega
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA
    dsimp only
    rw [mul_comm]
    exact divByMonic_mul_eq hG hA.2
  · intro C _
    exact mul_divByMonic_cancel_left C hG

theorem card_units_formula {F : K[X]} (hF : F.Monic) :
    (Nat.card (AdjoinRoot F)ˣ : ℝ) = (Fintype.card K : ℝ) ^ F.natDegree * PiF F := by
  classical
  rw [card_units_eq hF]
  have h1 : (((monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F)).card : ℝ) =
      ∑ A ∈ monicOfDegree K F.natDegree,
        (if ∀ P ∈ primeDivisors F, ¬ P ∣ A then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2
    exact Finset.filter_congr fun A _ => isCoprime_iff_forall hF.ne_zero
  rw [h1, Finset.sum_congr rfl fun A _ => sieve_indicator (Finset.Subset.refl _) A,
    Finset.sum_comm, PiF_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_powerset.1 hu
  have hG := monic_Gp hu'
  have hdeg : (Gp u).natDegree ≤ F.natDegree :=
    natDegree_le_of_dvd (prod_dvd_of_subset hu') hF.ne_zero
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc := card_monicOfDegree_dvd (K := K) hG hdeg
  have e : ((monicOfDegree K F.natDegree).filter (fun A => (∏ P ∈ u, P) ∣ A)).card =
      ((monicOfDegree K F.natDegree).filter (fun A => Gp u ∣ A)).card := rfl
  rw [e, hc, wt_sq]
  push_cast
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ (Gp u).natDegree :=
    pow_pos (by linarith [two_le_card (K := K)]) _
  have hpow : (Fintype.card K : ℝ) ^ F.natDegree =
      (Fintype.card K : ℝ) ^ (F.natDegree - (Gp u).natDegree) *
        (Fintype.card K : ℝ) ^ (Gp u).natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  rw [hpow]
  field_simp

end Units

section PhiStar

variable {K : Type} [Field K] [Fintype K]

open Classical in
noncomputable def yP (R P : K[X]) : ℝ :=
  if P ^ 2 ∣ R then wt K P ^ 2 else wt K P ^ 2 / (1 - wt K P ^ 2)

lemma wt_sq_le_half {P : K[X]} (hP : 0 < P.natDegree) : wt K P ^ 2 ≤ 1 / 2 := by
  classical
  rw [wt_sq]
  have h1 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
    calc (2 : ℝ) ≤ Fintype.card K := two_le_card
      _ = (Fintype.card K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith [two_le_card (K := K)]) hP
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

omit [Fintype K] in
lemma natDegree_pos_of_mem_primes {R P : K[X]} (hP : P ∈ primeDivisors R) : 0 < P.natDegree :=
  (irreducible_of_mem_primeDivisors hP).natDegree_pos

omit [Fintype K] in
lemma dvd_Fs_iff {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hPs : P ∈ s) : P ∣ Fs R s ↔ P ^ 2 ∣ R := by
  classical
  have hP := hs hPs
  have hGp : Gp s = P * Gp (s.erase P) := by
    rw [Gp, Gp, Finset.mul_prod_erase s (fun Q => Q) hPs]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c * Gp (s.erase P), ?_⟩
    rw [← Fs_mul hs, hc, hGp]
    ring
  · intro h
    have hR' : R = Fs R s * P * Gp (s.erase P) := by
      rw [mul_assoc, ← hGp, Fs_mul hs]
    rw [hR', sq] at h
    have hP0 : P ≠ 0 := (monic_of_mem_primeDivisors hP).ne_zero
    have h2 : P ∣ Fs R s * Gp (s.erase P) := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have : P * (Fs R s * Gp (s.erase P)) = P * (P * c) := by
        linear_combination hc
      exact mul_left_cancel₀ hP0 this
    rcases (irreducible_of_mem_primeDivisors hP).prime.dvd_or_dvd h2 with h3 | h3
    · exact h3
    · have hsub : s.erase P ⊆ primeDivisors R := (Finset.erase_subset P s).trans hs
      have := mem_of_dvd_Gp hsub hP h3
      exact absurd this (Finset.notMem_erase P s)

lemma prod_x_mul_PiF {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (∏ P ∈ s, wt K P ^ 2) * PiF (Fs R s) = PiF R * ∏ P ∈ s, yP R P := by
  classical
  have hx : ∏ P ∈ s, wt K P ^ 2 =
      (∏ P ∈ s, yP R P) * ∏ P ∈ Ss R s, (1 - wt K P ^ 2) := by
    have e1 : ∏ P ∈ Ss R s, (1 - wt K P ^ 2) =
        ∏ P ∈ s, (if ¬ P ∣ Fs R s then (1 - wt K P ^ 2) else 1) := by
      rw [Ss, Finset.prod_filter]
    rw [e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hpos := natDegree_pos_of_mem_primes (hs hP)
    have hhalf := wt_sq_le_half (K := K) hpos
    have hne : (1 : ℝ) - wt K P ^ 2 ≠ 0 := by linarith
    rw [yP]
    by_cases h : P ∣ Fs R s
    · rw [if_pos ((dvd_Fs_iff hs hP).1 h), if_neg (not_not.2 h), mul_one]
    · rw [if_neg (mt (dvd_Fs_iff hs hP).2 h), if_pos h]
      field_simp
  rw [hx, mul_assoc, mul_comm (∏ P ∈ Ss R s, (1 - wt K P ^ 2)), PiF_Fs_mul hR hs]
  ring

theorem phiStar_formula {R : K[X]} (hR : R.Monic) :
    (phiStar R : ℝ) = (Fintype.card K : ℝ) ^ R.natDegree * PiF R *
      ∏ P ∈ primeDivisors R, (1 - yP R P) := by
  classical
  rw [phiStar_eq hR, mul_assoc, ← prod_one_sub_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  have e : R /ₘ ∏ P ∈ s, P = Fs R s := rfl
  rw [e, card_units_formula (Fs_monic hR hs'), pow_Fs hR hs']
  have := prod_x_mul_PiF hR hs'
  calc (-1 : ℝ) ^ s.card * (((Fintype.card K : ℝ) ^ R.natDegree * ∏ P ∈ s, wt K P ^ 2) *
        PiF (Fs R s))
      = (Fintype.card K : ℝ) ^ R.natDegree * ((-1 : ℝ) ^ s.card *
          ((∏ P ∈ s, wt K P ^ 2) * PiF (Fs R s))) := by ring
    _ = _ := by rw [this]; ring

lemma one_sub_yP_nonneg {R P : K[X]} (hP : P ∈ primeDivisors R) : 0 ≤ 1 - yP R P := by
  classical
  have hpos := natDegree_pos_of_mem_primes hP
  have hhalf := wt_sq_le_half (K := K) hpos
  have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
  rw [yP]
  split_ifs
  · linarith
  · rw [sub_nonneg, div_le_one (by linarith)]
    linarith

lemma one_le_one_sub_yP_mul {R P : K[X]} (hP : P ∈ primeDivisors R) (h : 0 < 1 - yP R P) :
    1 ≤ (1 - yP R P) * (1 + 4 * wt K P ^ 2) := by
  classical
  have hpos := natDegree_pos_of_mem_primes hP
  have hhalf := wt_sq_le_half (K := K) hpos
  have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
  rw [yP] at h ⊢
  split_ifs at h ⊢ with hc
  · nlinarith
  · have hlt : wt K P ^ 2 < 1 / 2 := by
      have h1 : wt K P ^ 2 / (1 - wt K P ^ 2) < 1 := by linarith
      rw [div_lt_one (by linarith)] at h1
      linarith
    have hthird : wt K P ^ 2 ≤ 1 / 3 := by
      rw [wt_sq] at hlt ⊢
      have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree :=
        pow_pos (by linarith [two_le_card (K := K)]) _
      have h2 : (2 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree := by
        rw [inv_lt_comm₀ hq (by norm_num)] at hlt
        linarith
      have h3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
        have : (2 : ℕ) < Fintype.card K ^ P.natDegree := by exact_mod_cast h2
        exact_mod_cast this
      rw [inv_le_comm₀ hq (by norm_num)]
      linarith
    have hne : 0 < 1 - wt K P ^ 2 := by linarith
    rw [div_eq_mul_inv]
    have e : (1 - wt K P ^ 2 * (1 - wt K P ^ 2)⁻¹) = (1 - 2 * wt K P ^ 2) / (1 - wt K P ^ 2) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hne]
    nlinarith

theorem phiStar_lower {R : K[X]} (hR : R.Monic) (hφ : 0 < phiStar R) :
    1 ≤ (∏ P ∈ primeDivisors R, (1 - yP R P)) * X4 R := by
  classical
  have hpos : 0 < ∏ P ∈ primeDivisors R, (1 - yP R P) := by
    have h := phiStar_formula hR
    have hφ' : (0 : ℝ) < phiStar R := by exact_mod_cast hφ
    rw [h] at hφ'
    have hq : 0 < (Fintype.card K : ℝ) ^ R.natDegree := pow_pos (by linarith [two_le_card (K := K)]) _
    have hP0 := PiF_nonneg (K := K) R
    have hprod0 : 0 ≤ ∏ P ∈ primeDivisors R, (1 - yP R P) :=
      Finset.prod_nonneg fun P hP => one_sub_yP_nonneg hP
    rcases hprod0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hφ'
      exact absurd hφ' (lt_irrefl 0)
  have hfac : ∀ P ∈ primeDivisors R, 0 < 1 - yP R P := by
    intro P hP
    rcases (one_sub_yP_nonneg hP).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : ∏ P ∈ primeDivisors R, (1 - yP R P) = 0 := Finset.prod_eq_zero hP h1.symm
      rw [this] at hpos
      exact lt_irrefl 0 hpos
  rw [X4, ← Finset.prod_mul_distrib]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => (1 - yP R P) * (1 + 4 * wt K P ^ 2)) (fun _ _ => zero_le_one)
    (fun P hP => one_le_one_sub_yP_mul hP (hfac P hP))
  rwa [Finset.prod_const_one] at this

lemma PiF_X4 (R : K[X]) : 1 ≤ PiF R * X4 R := by
  classical
  rw [PiF, X4, ← Finset.prod_mul_distrib]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => (1 - wt K P ^ 2) * (1 + 4 * wt K P ^ 2)) (fun _ _ => zero_le_one)
    (fun P hP => by
      have hhalf := wt_sq_le_half (K := K) (natDegree_pos_of_mem_primes hP)
      have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
      nlinarith)
  rwa [Finset.prod_const_one] at this

lemma X4_ge_one (R : K[X]) : 1 ≤ X4 R := by
  classical
  rw [X4]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => 1 + 4 * wt K P ^ 2) (fun _ _ => zero_le_one)
    (fun P _ => by nlinarith [sq_nonneg (wt K P)])
  rwa [Finset.prod_const_one] at this

end PhiStar

section Count

variable {K : Type} [Field K] [Fintype K]

lemma dvd_X_pow_sub_X {P : K[X]} (hP : Irreducible P) (hPm : P.Monic) :
    P ∣ X ^ (Fintype.card K ^ P.natDegree) - X := by
  classical
  have : Fact (Irreducible P) := ⟨hP⟩
  have hfin := finite_adjoinRoot hPm
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card K ^ P.natDegree := by
    rw [← Nat.card_eq_fintype_card, card_adjoinRoot hPm]
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, ← hcard,
    FiniteField.pow_card, sub_self]

open Classical in
lemma count_deg_le (R : K[X]) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * ((primeDivisors R).filter (fun P => P.natDegree = d)).card ≤
      (Fintype.card K : ℝ) ^ d := by
  set S := (primeDivisors R).filter (fun P => P.natDegree = d) with hS
  have hdvd : ∏ P ∈ S, P ∣ X ^ (Fintype.card K ^ d) - X := by
    refine Finset.prod_dvd_of_coprime ?_ fun P hP => ?_
    · intro P hP Q hQ hPQ
      exact isCoprime_of_mem_primeDivisors (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1 hPQ
    · have h1 := Finset.mem_filter.1 hP
      rw [← h1.2]
      exact dvd_X_pow_sub_X (irreducible_of_mem_primeDivisors h1.1)
        (monic_of_mem_primeDivisors h1.1)
  have h1 : 1 < Fintype.card K ^ d := Nat.one_lt_pow hd.ne' Fintype.one_lt_card
  have hdeg : (X ^ (Fintype.card K ^ d) - X : K[X]).natDegree = Fintype.card K ^ d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact h1),
      natDegree_X_pow]
  have hne : (X ^ (Fintype.card K ^ d) - X : K[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hle := natDegree_le_of_dvd hdvd hne
  rw [natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_primeDivisors
    (Finset.mem_filter.1 hP).1), hdeg, Finset.sum_congr rfl (fun P hP => (Finset.mem_filter.1 hP).2),
    Finset.sum_const, smul_eq_mul] at hle
  have : (S.card : ℝ) * d ≤ (Fintype.card K ^ d : ℕ) := by exact_mod_cast hle
  push_cast at this
  linarith

omit [Fintype K] in
lemma sum_deg_le {R : K[X]} (hR : R.Monic) :
    ∑ P ∈ primeDivisors R, (P.natDegree : ℝ) ≤ R.natDegree := by
  classical
  have h := natDegree_le_of_dvd (prod_dvd_of_subset (Finset.Subset.refl (primeDivisors R)))
    hR.ne_zero
  rw [natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors hP] at h
  exact_mod_cast h

noncomputable def Sig0 (R : K[X]) : ℝ := ∑ P ∈ primeDivisors R, wt K P ^ 2

omit [Fintype K] in
open Classical in
lemma sum_head (R : K[X]) (D : ℕ) (φ : ℕ → ℝ) (hφ : ∀ d, 0 ≤ φ d) :
    ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), φ P.natDegree ≤
      ∑ d ∈ Finset.Icc 1 D,
        (((primeDivisors R).filter (fun P => P.natDegree = d)).card : ℝ) * φ d := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.Icc 1 D) (g := Polynomial.natDegree)
    (fun P hP => ?_) φ]
  · refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hφ d)
    have hsub : ((primeDivisors R).filter (fun P => P.natDegree ≤ D)).filter
        (fun P => P.natDegree = d) ⊆ (primeDivisors R).filter (fun P => P.natDegree = d) := by
      intro P hP
      rw [Finset.mem_filter, Finset.mem_filter] at hP
      exact Finset.mem_filter.2 ⟨hP.1.1, hP.2⟩
    exact_mod_cast Finset.card_le_card hsub
  · rw [Finset.mem_filter] at hP
    rw [Finset.mem_Icc]
    exact ⟨natDegree_pos_of_mem_primes hP.1, hP.2⟩

open Classical in
lemma tail_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) :
    ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ 1 := by
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ D := pow_pos (by linarith [two_le_card (K := K)]) _
  have h1 : ∀ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ (P.natDegree : ℝ) * ((Fintype.card K : ℝ) ^ D)⁻¹ := by
    intro P hP
    rw [Finset.mem_filter] at hP
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [wt_sq]
    exact inv_anti₀ hq (pow_le_pow_right₀ (by linarith [two_le_card (K := K)]) (by omega))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h2 : ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D), (P.natDegree : ℝ) ≤
      R.natDegree :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => Nat.cast_nonneg _).trans (sum_deg_le hR)
  calc _ ≤ (R.natDegree : ℝ) * ((Fintype.card K : ℝ) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hq.le)
    _ ≤ (Fintype.card K : ℝ) ^ D * ((Fintype.card K : ℝ) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right hD (inv_nonneg.2 hq.le)
    _ = 1 := mul_inv_cancel₀ hq.ne'

lemma Sig1_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) : Sig1 R ≤ D + 1 := by
  classical
  rw [Sig1, ← Finset.sum_filter_add_sum_filter_not (primeDivisors R) (fun P => P.natDegree ≤ D)]
  have ht := tail_bound hR hD
  have hh : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ D := by
    have e : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
        (P.natDegree : ℝ) * wt K P ^ 2 =
        ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
          (fun d : ℕ => (d : ℝ) * ((Fintype.card K : ℝ) ^ d)⁻¹) P.natDegree := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [wt_sq]
    rw [e]
    refine (sum_head R D (fun d : ℕ => (d : ℝ) * ((Fintype.card K : ℝ) ^ d)⁻¹)
      fun d => mul_nonneg (Nat.cast_nonneg _)
        (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
          have hc := count_deg_le (K := K) R hd1
          have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ d :=
            pow_pos (by linarith [two_le_card (K := K)]) _
          rw [← mul_assoc, mul_comm _ (d : ℝ), ← div_eq_mul_inv, div_le_one hq]
          exact hc
      _ = D := by rw [Finset.sum_const, Nat.card_Icc, nsmul_one]; push_cast; ring
  linarith

lemma Sig0_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) :
    Sig0 R ≤ (∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹) + 1 := by
  classical
  rw [Sig0, ← Finset.sum_filter_add_sum_filter_not (primeDivisors R) (fun P => P.natDegree ≤ D)]
  have ht := tail_bound hR hD
  have ht' : ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D), wt K P ^ 2 ≤
      ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
        (P.natDegree : ℝ) * wt K P ^ 2 := by
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 : (1 : ℝ) ≤ P.natDegree := by
      exact_mod_cast natDegree_pos_of_mem_primes (Finset.mem_filter.1 hP).1
    nlinarith [sq_nonneg (wt K P)]
  have hh : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), wt K P ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ := by
    have e : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), wt K P ^ 2 =
        ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
          (fun d : ℕ => ((Fintype.card K : ℝ) ^ d)⁻¹) P.natDegree := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [wt_sq]
    rw [e]
    refine (sum_head R D (fun d : ℕ => ((Fintype.card K : ℝ) ^ d)⁻¹)
      fun d => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
    have hc := count_deg_le (K := K) R hd1
    have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ d :=
      pow_pos (by linarith [two_le_card (K := K)]) _
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [← div_eq_mul_inv, div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hdpos]
    linarith
  linarith

lemma X4_le_exp (R : K[X]) : X4 R ≤ Real.exp (4 * Sig0 R) := by
  classical
  rw [X4, Sig0, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun P _ => by nlinarith [sq_nonneg (wt K P)]) fun P _ => ?_
  have := Real.add_one_le_exp (4 * wt K P ^ 2)
  linarith

lemma harmonic_bound (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ ≤ 1 + Real.log D := by
  classical
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

end Count

section Final

theorem final_bound (K : Type) [Field K] [Fintype K] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ R : K[X], R.Monic → N ≤ R.natDegree →
      X4 R ^ 5 * (61 * Sig1 R + 6) ≤ ε * R.natDegree := by
  classical
  set q := Fintype.card K with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  set c := ε / (256 * Real.exp 40) with hc
  have hc0 : 0 < c := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 21 (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨D0, hD0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 c hc0)
  refine ⟨q ^ D0, Nat.one_le_pow _ _ (by omega), fun R hR hN => ?_⟩
  set n := R.natDegree with hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ q ^ D0 := Nat.one_le_pow _ _ (by omega)
    omega
  set D := Nat.log q n + 1 with hD
  have hD1 : 1 ≤ D := by omega
  have hDD0 : D0 ≤ D := by
    have h1 : Nat.log q (q ^ D0) ≤ Nat.log q n := Nat.log_mono_right hN
    rw [Nat.log_pow hq1] at h1
    omega
  have hlt : n < q ^ D := Nat.lt_pow_succ_log_self hq1 n
  have hle : q ^ (D - 1) ≤ n := by
    rw [show D - 1 = Nat.log q n by omega]
    exact Nat.pow_log_le_self q hn0
  have hltR : (n : ℝ) ≤ (q : ℝ) ^ D := by exact_mod_cast hlt.le
  have hS1 := Sig1_bound (K := K) hR hltR
  have hS0 := Sig0_bound (K := K) hR hltR
  have hH := harmonic_bound D
  have hX := X4_le_exp (K := K) R
  have hX1 := X4_ge_one (K := K) R
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hX5 : X4 R ^ 5 ≤ Real.exp 40 * (D : ℝ) ^ 20 := by
    have h1 : X4 R ^ 5 ≤ Real.exp (4 * Sig0 R) ^ 5 := pow_le_pow_left₀ (by linarith) hX 5
    have h2 : Real.exp (4 * Sig0 R) ^ 5 = Real.exp (20 * Sig0 R) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h3 : Real.exp (20 * Sig0 R) ≤ Real.exp (20 * (2 + Real.log D)) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (20 * (2 + Real.log D)) = Real.exp 40 * (D : ℝ) ^ 20 := by
      rw [show (20 : ℝ) * (2 + Real.log D) = 40 + (20 : ℕ) * Real.log D by push_cast; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hDpos]
    linarith
  have hS1' : 61 * Sig1 R + 6 ≤ 128 * (D : ℝ) := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    linarith
  have hS1pos : 0 ≤ 61 * Sig1 R + 6 := by
    have : 0 ≤ Sig1 R := Finset.sum_nonneg fun P _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have hstep1 : X4 R ^ 5 * (61 * Sig1 R + 6) ≤ Real.exp 40 * (D : ℝ) ^ 20 * (128 * D) :=
    mul_le_mul hX5 hS1' hS1pos (by positivity)
  have hlim := hD0 D hDD0
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  rw [div_lt_iff₀ h2D] at hlim
  have h2n : (2 : ℝ) ^ D ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hD1]
    have h2 : (2 : ℝ) ^ (D - 1) ≤ (q : ℝ) ^ (D - 1) := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq1
      exact pow_le_pow_left₀ (by norm_num) this _
    have h3 : (q : ℝ) ^ (D - 1) ≤ n := by exact_mod_cast hle
    linarith
  have he : 0 < Real.exp 40 := Real.exp_pos 40
  have key : Real.exp 40 * (D : ℝ) ^ 20 * (128 * D) = 128 * Real.exp 40 * (D : ℝ) ^ 21 := by ring
  have hfin : 128 * Real.exp 40 * (D : ℝ) ^ 21 ≤ ε * n := by
    have h1 : 128 * Real.exp 40 * (D : ℝ) ^ 21 ≤ 128 * Real.exp 40 * (c * 2 ^ D) :=
      mul_le_mul_of_nonneg_left hlim.le (by positivity)
    have h2 : 128 * Real.exp 40 * (c * 2 ^ D) = ε * 2 ^ D / 2 := by
      rw [hc]
      field_simp
      ring
    have h3 : ε * 2 ^ D / 2 ≤ ε * n := by
      have := mul_le_mul_of_nonneg_left h2n hε.le
      linarith
    linarith
  linarith

end Final

end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma prod_bounds (R : K[X]) : 0 < sqProd R ∧ sqProd R ≤ 1 ∧ plusProd R ≤ X4 R := by
  classical
  have h (P : K[X]) (hp : P ∈ primeDivisors R) : 0 < 1 - wt K P ^ 4 := by
    exact sub_pos.mpr (pow_lt_one₀ (wt_nonneg P) (wt_lt_one (natDegree_pos_of_mem_primes hp))
      (by decide))
  exact ⟨Finset.prod_pos h, Finset.prod_le_one (fun P hp => (h P hp).le)
    (fun _ _ => sub_le_self _ (by positivity)),
    Finset.prod_le_prod (fun _ _ => by positivity) (fun P _ => by nlinarith [sq_nonneg (wt K P)])⟩

lemma main_normalized (R : K[X]) :
    sqProd R * mainTerm 2 R = (1-xi K) * PiF R ^ 4 * (R.natDegree:ℝ)^4/12 := by
  classical
  rw [mainTerm_two]
  have e : sqProd R * (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)^3/(1+(absVal P)⁻¹)) =
      PiF R^4 := by
    rw [sqProd, PiF, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [show (absVal P)⁻¹ = wt K P ^ 2 from (wt_sq P).symm]
    have h : 1 + wt K P ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [← e, xi]
  ring

lemma main_diag_bound (hR : R.Monic) {m : ℕ} (hm : m ≤ R.natDegree) :
    |sqProd R * (4 * energy (pairs R m) 0) - (1-xi K) * PiF R^4 * (m:ℝ)^4/12| ≤
      3 * (61 * Sig1 R + 6) * X4 R * (m:ℝ)^3 := by
  classical
  have hh := diagonal_quad hR hm
  have hu := rootQuad_asymp hR hm
  obtain ⟨ha,hb,hc⟩ := prod_bounds R
  have hd := X4_ge_one R
  have hl := LamF_nonneg R
  have hj : 0 ≤ Sig1 R := Finset.sum_nonneg (fun _ _ => by positivity)
  have he : LamF R ≤ Sig1 R * X4 R :=
    (LamF_le _).trans (mul_le_mul_of_nonneg_left hc hj)
  have ht := PiF_nonneg R
  have hf : PiF R ^ 2 ≤ 1 := pow_le_one₀ ht (PiF_le_one R)
  have h2 := mul_le_mul hb hh (abs_nonneg _) zero_le_one
  have h3 := mul_le_mul hf hu (abs_nonneg _) zero_le_one
  rw [← abs_of_pos ha, ← abs_mul, one_mul, abs_le] at h2
  rw [← abs_of_nonneg (sq_nonneg (PiF R)), ← abs_mul, one_mul, abs_le] at h3
  simp only [abs_of_nonneg (sq_nonneg (PiF R))] at h3
  have h4 := mul_le_mul_of_nonneg_right (show
    6*(LamF R+1) + (plusProd R + 8 + 2*(LamF R+1)) ≤ 3 * (61*Sig1 R + 6)*X4 R by
    nlinarith [mul_nonneg hj (show 0 ≤ X4 R by linarith)]) (pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) 3)
  rw [abs_le]
  constructor <;> linarith

theorem diagonal_uniform (K : Type) [Field K] [Fintype K] (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ R : K[X], R.Monic → N ≤ R.natDegree →
      ∀ m : ℕ, m ≤ R.natDegree → (R.natDegree:ℝ)-m ≤ η*R.natDegree/8 →
        |4*energy (pairs R m) 0 - mainTerm 2 R| ≤ η * mainTerm 2 R := by
  classical
  obtain ⟨N,_,hN⟩ := final_bound K (η/144) (by positivity)
  refine ⟨N, fun R hR hn m hm hg => ?_⟩
  have h1 := hN R hR hn
  have h2 := main_diag_bound hR hm
  have hx := X4_ge_one R
  have hp := PiF_nonneg R
  have hx0 : 0 < X4 R := by linarith
  have hs : 0 ≤ Sig1 R := Finset.sum_nonneg fun _ _ => by positivity
  have h3 := one_le_pow₀ (PiF_X4 R) (n := 4)
  rw [mul_pow] at h3
  have h4 : 3*(61*Sig1 R + 6)*X4 R ≤ η/48*R.natDegree*PiF R^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos hx0 4)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ η/48*R.natDegree by positivity)
    linarith
  let n := (R.natDegree:ℝ)
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hn0 : 0 ≤ n := hm0.trans hmn
  have hg' : n^4 - (m:ℝ)^4 ≤ η/2*n^4 := by
    have hpow : n^3 + n^2*m + n*m^2 + (m:ℝ)^3 ≤ 4*n^3 := by
      linarith [mul_le_mul_of_nonneg_left hmn (sq_nonneg n),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmn 2) hn0,
        pow_le_pow_left₀ hm0 hmn 3]
    change n - m ≤ η*n/8 at hg
    linarith [mul_le_mul hg hpow (by positivity) (by positivity)]
  have hξ : 1/2 ≤ 1 - xi K := by linarith [xi_half (K := K)]
  let B := (1-xi K) * PiF R^4 / 12
  have hB : PiF R^4/24 ≤ B := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right hξ (show 0 ≤ PiF R^4 by positivity)]
  have hb0 : 0 ≤ B := (by positivity : 0 ≤ PiF R^4/24).trans hB
  have h5 := h2.trans (mul_le_mul h4 (pow_le_pow_left₀ hm0 hmn 3) (by positivity) (by positivity))
  have h6 := mul_le_mul_of_nonneg_left hB (show 0 ≤ η/2*n^4 by positivity)
  have h7 := mul_le_mul_of_nonneg_left hg' hb0
  have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmn 4) hb0
  have hu := (prod_bounds R).1
  apply le_of_mul_le_mul_left _ hu
  rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, mul_sub, mul_left_comm _ η,
    main_normalized, abs_le]
  rw [abs_le] at h5
  dsimp only [B, n] at *
  constructor <;> linarith

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def divs (A : K[X]) := (Mon K (A.natDegree+1)).filter (fun D => D ∣ A)
def tau (A : K[X]) : ℝ := (divs A).card

lemma mem_divs {A D : K[X]} (ha : A.Monic) :
    D ∈ divs A ↔ D.Monic ∧ D ∣ A := by
  classical
  rw [divs, Finset.mem_filter, mem_Mon]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,Nat.lt_succ_of_le (natDegree_le_of_dvd h.2 ha.ne_zero)⟩,h.2⟩⟩

lemma tau_nonneg (A : K[X]) : 0 ≤ tau A := Nat.cast_nonneg _

lemma tau_ge_one {A : K[X]} (ha : A.Monic) : 1 ≤ tau A := by
  classical
  have h : 0 < (divs A).card := Finset.card_pos.mpr
    ⟨1,(mem_divs ha).mpr ⟨monic_one,one_dvd _⟩⟩
  unfold tau
  exact_mod_cast (show 1 ≤ (divs A).card from h)

lemma tau_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic) :
    tau (A*B) ≤ tau A * tau B := by
  classical
  have hs : Set.SurjOn (fun z : K[X] × K[X] => z.1*z.2)
      (↑(divs A ×ˢ divs B) : Set (K[X] × K[X])) ↑(divs (A*B)) := by
    intro D hd
    obtain ⟨dm,dd⟩ := (mem_divs (ha.mul hb)).mp hd
    let g := GCDMonoid.gcd D A
    have hg : g ≠ 0 := gcd_ne_zero_of_right ha.ne_zero
    have hgm : g.Monic := by
      have h := monic_normalize hg
      unfold g at *
      rwa [normalize_gcd] at h
    have hu : g * (D/g) = D := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
    have hv : g * (A/g) = A := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
    have hdm : (D/g).Monic := hgm.of_mul_monic_left (by rw [hu]; exact dm)
    have he : D/g ∣ A/g * B := by
      obtain ⟨Z,hZ⟩ := dd
      refine ⟨Z, mul_left_cancel₀ hg ?_⟩
      rw [← mul_assoc, hv, ← mul_assoc, hu, hZ]
    have hc : IsCoprime (D/g) (A/g) := isCoprime_div_gcd_div_gcd ha.ne_zero
    exact ⟨(g,D/g),Finset.mem_product.mpr ⟨(mem_divs ha).mpr ⟨hgm,gcd_dvd_right _ _⟩,
      (mem_divs hb).mpr ⟨hdm,hc.dvd_of_dvd_mul_left he⟩⟩,hu⟩
  have he := Finset.card_le_card_of_surjOn _ hs
  rw [Finset.card_product] at he
  unfold tau
  exact_mod_cast he

lemma tau_moment (K : Type) [Field K] [Fintype K] (m k : ℕ) :
    ∑ T ∈ Mon K m, wt K T^2 * tau T^k ≤ (m:ℝ)^(2^k : ℕ) := by
  classical
  induction k with
  | zero => simp [sum_wt_sq_Mon]
  | succ k ih =>
    let f := fun T : K[X] => wt K T^2 * tau T^k
    have hf (T : K[X]) : 0 ≤ f T := mul_nonneg (sq_nonneg _) (pow_nonneg (tau_nonneg _) _)
    have he (T : K[X]) (ht : T ∈ Mon K m) :
        wt K T^2 * tau T^(k+1) = ∑ D ∈ Mon K m, if D ∣ T then f T else 0 := by
      obtain ⟨tm,td⟩ := mem_Mon.mp ht
      have hd : (Mon K m).filter (fun D => D ∣ T) = divs T := by
        ext D
        rw [Finset.mem_filter, mem_Mon, mem_divs tm]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,
          (natDegree_le_of_dvd h.2 tm.ne_zero).trans_lt td⟩,h.2⟩⟩
      rw [← Finset.sum_filter, hd, Finset.sum_const, nsmul_eq_mul, pow_succ]
      unfold f tau
      ring
    rw [Finset.sum_congr rfl he, Finset.sum_comm, pow_succ 2 k, pow_mul]
    have hi : 0 ≤ ∑ T ∈ Mon K m, f T := Finset.sum_nonneg fun T _ => hf T
    refine le_trans ?_ (pow_le_pow_left₀ hi ih 2)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun D hd => ?_
    have dm := (mem_Mon.mp hd).1
    rw [sum_Mon_dvd dm m f]
    have hsub : Mon K (m-D.natDegree) ⊆ Mon K m := by
      intro B hb
      rw [mem_Mon] at hb ⊢
      exact ⟨hb.1,hb.2.trans_le (Nat.sub_le _ _)⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun T => f D * f T) hsub
      (fun T _ _ => mul_nonneg (hf _) (hf _)))
    refine Finset.sum_le_sum fun B hb => ?_
    have bm := (mem_Mon.mp hb).1
    unfold f
    rw [wt_mul dm.ne_zero bm.ne_zero, mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) (tau_mul dm bm) k)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by rw [mul_pow (tau D)]; ring)

lemma tau_prime {P : K[X]} (pm : P.Monic) (hp : Irreducible P) : tau P ≤ 2 := by
  classical
  have hs : divs P ⊆ {1,P} := by
    intro A ha
    obtain ⟨am,hd⟩ := (mem_divs pm).mp ha
    obtain ⟨B,e⟩ := hd
    have bm := am.of_mul_monic_left (show (A*B).Monic by rw [← e]; exact pm)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (pm.irreducible_iff_natDegree.mp hp).2 A B am bm e.symm with h|h
    · exact Or.inl (am.natDegree_eq_zero.mp h)
    · rw [bm.natDegree_eq_zero.mp h, mul_one] at e
      exact Or.inr e.symm
  have hl : (divs P).card ≤ 2 :=
    (Finset.card_le_card hs).trans (by simp [hp.ne_one.symm])
  unfold tau
  exact_mod_cast hl

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma chunk {T : K[X]} (ht : T.Monic) {L : ℕ} (hn : L ≤ T.natDegree) :
    ∃ A : K[X], A.Monic ∧ A ∣ T ∧ L ≤ A.natDegree ∧
      (A.natDegree ≤ 2*L ∨ Irreducible A) := by
  classical
  let p := (divs T).filter fun A => L ≤ A.natDegree
  have hp : p.Nonempty := ⟨T,Finset.mem_filter.mpr ⟨(mem_divs ht).mpr ⟨ht,dvd_refl _⟩, hn⟩⟩
  obtain ⟨A,ha,hm⟩ := Finset.exists_min_image p Polynomial.natDegree hp
  obtain ⟨ha',hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨am,hA⟩ := (mem_divs ht).mp ha'
  refine ⟨A,am,hA,hd,or_iff_not_imp_left.mpr fun h => ?_⟩
  rw [am.irreducible_iff_natDegree]
  refine ⟨fun he => h (by rw [he,natDegree_one]; omega),fun B C bm cm he => ?_⟩
  have hu := bm.natDegree_mul cm
  rw [he] at hu
  by_cases hb : L ≤ B.natDegree
  · have hbt : B ∣ T := (show B ∣ A from ⟨C,he.symm⟩).trans hA
    have := hm B (Finset.mem_filter.mpr ⟨(mem_divs ht).mpr ⟨bm,hbt⟩,hb⟩)
    omega
  · have hct : C ∣ T := (show C ∣ A from ⟨B,by rw [mul_comm,he]⟩).trans hA
    have := hm C (Finset.mem_filter.mpr ⟨(mem_divs ht).mpr ⟨cm,hct⟩,by omega⟩)
    omega

lemma tau_small {T : K[X]} (ht : T.Monic) {L : ℕ} {M : ℝ} (hm : 1 ≤ M)
    (h : ∀ D : K[X], D.Monic → D ∣ T → D.natDegree ≤ 2*L → tau D ≤ M)
    (k : ℕ) (hk : T.natDegree < (k+1)*L) : tau T ≤ (2*M)^(k+1) := by
  classical
  have hb : 1 ≤ 2*M := by linarith
  induction k generalizing T with
  | zero =>
    rw [zero_add,one_mul] at hk
    rw [zero_add,pow_one]
    exact (h T ht (dvd_refl _) (by omega)).trans (by linarith)
  | succ k ih =>
    by_cases hh : T.natDegree < L
    · exact (h T ht (dvd_refl _) (by omega)).trans ((show M ≤ 2*M by linarith).trans
        (le_self_pow₀ hb (by omega)))
    obtain ⟨A,am,hA,hd,he⟩ := chunk ht (le_of_not_gt hh)
    obtain ⟨B,hB⟩ := hA
    have bm := am.of_mul_monic_left (show (A*B).Monic by rw [← hB]; exact ht)
    have ht' : B.natDegree < (k+1)*L := by
      rw [hB,am.natDegree_mul bm, Nat.succ_mul (k+1)] at hk
      omega
    have hl := ih bm (fun D dm hdv => h D dm (hdv.trans ⟨A,by rw [hB,mul_comm]⟩)) ht'
    have hu : tau A ≤ 2*M := by
      rcases he with he|he
      · exact (h A am (show A ∣ T from ⟨B,hB⟩) he).trans (by linarith)
      · linarith [tau_prime am he]
    rw [hB,pow_succ' _ (k+1)]
    exact (tau_mul am bm).trans (mul_le_mul hu hl (tau_nonneg _) (by linarith))

open Classical in
def major (K : Type) [Field K] [Fintype K] (L k : ℕ) (T : K[X]) : ℝ :=
  ∑ D ∈ Mon K (2*L+1), if D ∣ T then tau D^k else 0

lemma major_nonneg (L k : ℕ) (T : K[X]) : 0 ≤ major K L k T := by
  classical
  refine Finset.sum_nonneg fun D _ => ?_
  split_ifs
  · exact pow_nonneg (tau_nonneg _) _
  · exact le_rfl

lemma tau_major {T : K[X]} (ht : T.Monic) {L k : ℕ}
    (hk : T.natDegree < (k+1)*L) :
    tau T ^ 2 ≤ 2 ^ (2*(k+1)) * major K L (2*(k+1)) T := by
  classical
  let p := (Mon K (2*L+1)).filter fun D => D ∣ T
  have hp : p.Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨mem_Mon.mpr ⟨monic_one,by simp⟩,one_dvd _⟩⟩
  obtain ⟨A,ha,hm⟩ := Finset.exists_max_image p tau hp
  have hA := tau_ge_one (mem_Mon.mp (Finset.mem_filter.mp ha).1).1
  have hu := tau_small ht hA (fun D dm hd hD =>
    hm D (Finset.mem_filter.mpr ⟨mem_Mon.mpr ⟨dm,by omega⟩,hd⟩)) k hk
  have hs : tau A^(2*(k+1)) ≤ major K L (2*(k+1)) T := by
    rw [major, ← Finset.sum_filter]
    exact Finset.single_le_sum (f := fun D => tau D^(2*(k+1)))
      (fun D _ => pow_nonneg (tau_nonneg _) _) ha
  refine (pow_le_pow_left₀ (tau_nonneg T) hu 2).trans ?_
  rw [← pow_mul, Nat.mul_comm (k+1), mul_pow]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end
end OMA.AY

-- Adapted from proofs/arxiv-2107.02037.R1.H1.lean
namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
lemma card_fiber_le {F : K[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree ≤ n) (x y : AdjoinRoot F) :
    ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = x)).card ≤
      ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = y)).card := by
  by_cases hF1 : F = 1
  · subst hF1
    have : x = y := by
      obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
      obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
      exact AdjoinRoot.mk_eq_mk.2 (one_dvd _)
    rw [this]
  obtain ⟨D₀, hD₀⟩ := AdjoinRoot.mk_surjective (y - x)
  have hD : AdjoinRoot.mk F (D₀ %ₘ F) = y - x := by
    rw [← hD₀]
    refine AdjoinRoot.mk_eq_mk.2 ⟨-(D₀ /ₘ F), ?_⟩
    rw [modByMonic_eq_sub_mul_div D₀ F]
    ring
  have hDdeg : (D₀ %ₘ F).degree < F.degree := degree_modByMonic_lt D₀ hF
  refine Finset.card_le_card_of_injOn (fun A => A + D₀ %ₘ F) ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree] at hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree]
    have hlt : (D₀ %ₘ F).degree < A.degree := by
      refine hDdeg.trans_le ?_
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hA.1.1.ne_zero, hA.1.2]
      exact_mod_cast hn
    refine ⟨⟨hA.1.1.add_of_left hlt, ?_⟩, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hlt]
      exact hA.1.2
    · rw [map_add, hA.2, hD]
      ring
  · intro A _ B _ h
    exact add_right_cancel h

open Classical in
lemma card_fiber_eq {F : K[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree ≤ n) (x y : AdjoinRoot F) :
    ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = x)).card =
      ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = y)).card :=
  le_antisymm (card_fiber_le hF hn x y) (card_fiber_le hF hn y x)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def prog (F : K[X]) (x y : ℕ) :=
  ((monicOfDegree K x) ×ˢ (monicOfDegree K y)).filter (fun z =>
    AdjoinRoot.mk F z.1 = AdjoinRoot.mk F z.2)

open Classical in
lemma fiber_size {F : K[X]} (hf : F.Monic) {x : ℕ} (hx : F.natDegree ≤ x)
    (b : AdjoinRoot F) :
    ((monicOfDegree K x).filter (fun A => AdjoinRoot.mk F A = b)).card =
      Fintype.card K ^ (x - F.natDegree) := by
  rw [card_fiber_eq hf hx b 0]
  simp_rw [AdjoinRoot.mk_eq_zero]
  exact card_monicOfDegree_dvd hf hx

lemma prog_snd {F : K[X]} (hf : F.Monic) {x : ℕ} (hx : F.natDegree ≤ x)
    (y : ℕ) (f : K[X] → ℝ) :
    ∑ z ∈ prog F x y, f z.2 =
      (Fintype.card K : ℝ) ^ (x - F.natDegree) * ∑ Y ∈ monicOfDegree K y, f Y := by
  classical
  rw [prog, Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiber_size hf hx, Nat.cast_pow]

lemma prog_card {F : K[X]} (hf : F.Monic) {x : ℕ} (hx : F.natDegree ≤ x) (y : ℕ) :
    ((prog F x y).card : ℝ) = (Fintype.card K : ℝ) ^ (x - F.natDegree + y) := by
  classical
  simpa [card_monicOfDegree, pow_add] using prog_snd hf hx y (fun _ => 1)

omit [Fintype K] in
lemma rep_lt {D : K[X]} (hd : D.Monic) (a : AdjoinRoot D) :
    (AdjoinRoot.modByMonicHom hd a).degree < D.degree := by
  classical
  obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective a
  exact degree_modByMonic_lt A hd

omit [Fintype K] in
lemma prog_shift {D F : K[X]} (hd : D.Monic) (hf : F.Monic) (hc : IsCoprime D F)
    {x y : ℕ} (hxy : y ≤ x) (h : D.natDegree ≤ y ∨ F.natDegree + D.natDegree ≤ x)
    (a : AdjoinRoot D) : ∃ U V : K[X], U.degree < (x : WithBot ℕ) ∧
      V.degree < (y : WithBot ℕ) ∧ AdjoinRoot.mk F U = AdjoinRoot.mk F V ∧
      AdjoinRoot.mk D U = a := by
  classical
  have hl (b : AdjoinRoot D) : (AdjoinRoot.modByMonicHom hd b).degree < (D.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hd.ne_zero]
    exact rep_lt hd b
  rcases h with h|h
  · exact ⟨_,_,(hl a).trans_le (by exact_mod_cast (h.trans hxy)),(hl a).trans_le
      (by exact_mod_cast h),rfl,AdjoinRoot.mk_leftInverse hd a⟩
  · let b := Ring.inverse (AdjoinRoot.mk D F) * a
    let P := AdjoinRoot.modByMonicHom hd b
    refine ⟨F*P,0,?_,by simp,?_,?_⟩
    · rw [degree_mul, degree_eq_natDegree hf.ne_zero]
      have hu : (F.natDegree : WithBot ℕ) + P.degree < ↑F.natDegree + (D.natDegree : WithBot ℕ) :=
        WithBot.add_lt_add_left (by simp) (hl b)
      exact hu.trans_le (by exact_mod_cast h)
    · rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_zero]
    · rw [map_mul, show AdjoinRoot.mk D P = b from AdjoinRoot.mk_leftInverse hd b]
      unfold b
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_mk_iff.mpr hc.symm), one_mul]

lemma shift_monic {x : ℕ} {U X : K[X]} (hu : U.degree < (x : WithBot ℕ))
    (hx : X ∈ monicOfDegree K x) : X+U ∈ monicOfDegree K x := by
  classical
  obtain ⟨h1,h2⟩ := mem_monicOfDegree.mp hx
  have hd : U.degree < X.degree := by rw [degree_eq_natDegree h1.ne_zero,h2]; exact hu
  exact mem_monicOfDegree.mpr ⟨h1.add_of_left hd,(natDegree_add_eq_left_of_degree_lt hd).trans h2⟩

open Classical in
lemma prog_uniform {D F : K[X]} (hd : D.Monic) (hf : F.Monic) (hc : IsCoprime D F)
    {x y : ℕ} (hxy : y ≤ x) (h : D.natDegree ≤ y ∨ F.natDegree + D.natDegree ≤ x) :
    (((prog F x y).filter (fun z => D ∣ z.1)).card : ℝ) =
      (prog F x y).card * wt K D^2 := by
  classical
  have := finite_adjoinRoot hd
  let _ : Fintype (AdjoinRoot D) := Fintype.ofFinite _
  let S := fun a => (prog F x y).filter fun z => AdjoinRoot.mk D z.1 = a
  have hle (a b : AdjoinRoot D) : (S a).card ≤ (S b).card := by
    obtain ⟨U,V,hu,hv,he,ha⟩ := prog_shift hd hf hc hxy h (b-a)
    refine Finset.card_le_card_of_injOn (fun z => (z.1+U,z.2+V)) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, S, prog, Finset.mem_filter, Finset.mem_product] at hz ⊢
      refine ⟨⟨⟨shift_monic hu hz.1.1.1, shift_monic hv hz.1.1.2⟩, ?_⟩,?_⟩
      · rw [map_add,map_add,hz.1.2,he]
      · rw [map_add,hz.2,ha]; ring
    · intro z _ w _ heq
      exact Prod.ext (add_right_cancel (congrArg Prod.fst heq)) (add_right_cancel (congrArg Prod.snd heq))
  have he (a : AdjoinRoot D) : (S a).card = (S 0).card := le_antisymm (hle _ _) (hle _ _)
  have hcard : (prog F x y).card = Fintype.card K ^ D.natDegree * (S 0).card := by
    have ht := Finset.sum_fiberwise (prog F x y) (fun z => AdjoinRoot.mk D z.1) (fun _ => (1:ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at ht
    rw [← ht]
    change ∑ a, (S a).card = _
    simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := AdjoinRoot D), card_adjoinRoot hd]
  have heq : (prog F x y).filter (fun z => D ∣ z.1) = S 0 := by
    simp only [S, AdjoinRoot.mk_eq_zero]
  rw [heq,hcard,Nat.cast_mul,Nat.cast_pow,wt_sq]
  have hq := card_gt_one (K := K)
  have hq0 : (0:ℝ) < Fintype.card K := by linarith
  field_simp

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
def good (F : K[X]) (x y : ℕ) :=
  (prog F x y).filter (fun z => IsCoprime z.1 F ∧ IsCoprime z.2 F)

lemma avg_major {F : K[X]} (hf : F.Monic) {x y L : ℕ} (hxy : y ≤ x)
    (hl : 2*L ≤ y ∨ F.natDegree+2*L ≤ x) (k : ℕ) :
    ∑ z ∈ good F x y, major K L k z.1 ≤
      (prog F x y).card * ((2*L+1:ℕ):ℝ)^(2^k : ℕ) := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_moment K (2*L+1) k) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  unfold major
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun D hd => ?_
  obtain ⟨dm,dd⟩ := mem_Mon.mp hd
  have ht := pow_nonneg (tau_nonneg D) k
  by_cases hc : IsCoprime D F
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hsub : ((good F x y).filter fun z => D ∣ z.1) ⊆
        ((prog F x y).filter fun z => D ∣ z.1) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    rw [← prog_uniform dm hf hc hxy (by omega)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) ht
  · have hz (z : K[X] × K[X]) (hz : z ∈ good F x y) : ¬ D ∣ z.1 :=
      fun h => hc ((Finset.mem_filter.mp hz).2.1.of_isCoprime_of_dvd_left h)
    rw [Finset.sum_eq_zero (fun z hz' => if_neg (hz z hz'))]
    positivity

lemma avg_second (K : Type) [Field K] [Fintype K] (k y : ℕ) :
    ∑ Y ∈ monicOfDegree K y, tau Y ^ k ≤
      (Fintype.card K : ℝ)^y * ((y+1:ℕ):ℝ)^(2^k : ℕ) := by
  classical
  have hsub : monicOfDegree K y ⊆ Mon K (y+1) := by
    intro Y hY
    obtain ⟨ym,yd⟩ := mem_monicOfDegree.mp hY
    exact mem_Mon.mpr ⟨ym,by omega⟩
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun Y => wt K Y^2 * tau Y^k) hsub
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg (tau_nonneg _) _))).trans
      (tau_moment K (y+1) k)
  rw [Finset.sum_congr rfl (fun Y hy => by rw [wt_sq,(mem_monicOfDegree.mp hy).2]),
    ← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)] at h
  exact h

lemma prog_tau_snd {F : K[X]} (hf : F.Monic) {x : ℕ} (hx : F.natDegree ≤ x) (y : ℕ) :
    ∑ z ∈ good F x y, tau z.2^2 ≤ (prog F x y).card * ((y+1:ℕ):ℝ)^(2^2 : ℕ) := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [prog_snd hf hx y (fun Y => tau Y ^ 2), prog_card hf hx, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (avg_second K 2 y) (by positivity)

def envelope (n k : ℕ) : ℝ := 2 ^ k * ((2*n+2:ℕ):ℝ)^(2^k : ℕ)

lemma envelope_mono {n k j m : ℕ} (hj : j ≤ k) (hm : m ≤ 2*n+2) :
    ((m:ℝ)^(2^j : ℕ)) ≤ envelope n k := by
  classical
  have h : (1:ℝ) ≤ ((2*n+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n+2 by omega)
  exact ((pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hm) _).trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right (by decide : 0 < 2) hj))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

lemma prog_tau_fst {F : K[X]} (hf : F.Monic) {x y n : ℕ}
    (hn : 16 ≤ n) (hxy : y ≤ x) (hx : x ≤ 2*n) (hf' : F.natDegree ≤ n)
    (ht : 3*n ≤ 2*(x+y)) :
    ∑ z ∈ good F x y, tau z.1^2 ≤ (prog F x y).card * envelope n 64 := by
  classical
  let L := n/8
  have hl : 2*L ≤ y ∨ F.natDegree+2*L ≤ x := by unfold L; omega
  refine le_trans (b := ∑ z ∈ good F x y, (2:ℝ)^64 * major K L 64 z.1)
    (Finset.sum_le_sum fun z hz => ?_) ?_
  · have hz' := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
    obtain ⟨zm,zd⟩ := mem_monicOfDegree.mp hz'
    exact tau_major zm (k := 31) (L := L) (by unfold L; omega)
  · rw [← Finset.mul_sum, envelope, mul_left_comm ((prog F x y).card : ℝ)]
    refine mul_le_mul_of_nonneg_left ((avg_major hf hxy hl 64).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (show 2*L+1 ≤ 2*n+2 by unfold L; omega)) _) (by positivity)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def rt (K : Type) [Field K] [Fintype K] := Real.sqrt (Fintype.card K)
lemma rt_ge : 1 ≤ rt K := by
  classical
  unfold rt
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt card_gt_one.le
lemma rt_pos : 0 < rt K := zero_lt_one.trans_le rt_ge
lemma rt_sq : rt K ^ 2 = (Fintype.card K : ℝ) := sqrt_card_sq

lemma tau_low {n x g : ℕ} (hx : x ≤ 2*n) (hg : 2*x ≤ 16*g)
    {X : K[X]} (hX : X ∈ monicOfDegree K x) :
    tau X^2 ≤ rt K ^ g * envelope n 64 := by
  classical
  have hp := rt_pos (K := K)
  have hq : 1 ≤ envelope n 64 := by
    simpa using envelope_mono (n := n) (j := 0) (k := 64) (m := 1) (by decide) (by omega)
  have ht := (Finset.single_le_sum (f := fun T => tau T^32)
    (fun T _ => pow_nonneg (tau_nonneg _) _) hX).trans (avg_second K 32 x)
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (mul_nonneg (pow_nonneg hp.le g) (zero_le_one.trans hq))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  refine ht.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · rw [← rt_sq, ← pow_mul]
    exact pow_le_pow_right₀ rt_ge (by omega : 2*x ≤ g*16)
  · exact (envelope_mono (by decide : 32 ≤ 64) (by omega : x+1 ≤ 2*n+2)).trans
      (le_self_pow₀ hq (by decide))

lemma cell_bound {F : K[X]} (hf : F.Monic) {n x y m : ℕ}
    (hn : 16 ≤ n) (hxy : y ≤ x) (hf' : F.natDegree ≤ n) (hfx : F.natDegree ≤ x)
    (hm : m ≤ n) (hm' : 15*n ≤ 16*m) (ht : x+y ≤ 2*m) :
    ∑ z ∈ good F x y, tau z.1 * tau z.2 ≤
      (prog F x y).card * (rt K ^ (2*m-(x+y)) * envelope n 64) := by
  classical
  let b := rt K ^ (2*m-(x+y)) * envelope n 64
  have he : envelope n 64 ≤ b :=
    le_mul_of_one_le_left (by unfold envelope; positivity) (one_le_pow₀ rt_ge)
  have h1 : ∑ z ∈ good F x y, tau z.1^2 ≤ (prog F x y).card * b := by
    by_cases hh : 3*n ≤ 2*(x+y)
    · exact (prog_tau_fst hf hn hxy (by omega) hf' hh).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
    · have ha : 0 ≤ b := (show 0 ≤ envelope n 64 by unfold envelope; positivity).trans he
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun z hz => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => ha))
      exact tau_low (by omega : x ≤ 2*n) (by omega : 2*x ≤ 16*(2*m-(x+y)))
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
  have h2 : ∑ z ∈ good F x y, tau z.2^2 ≤ (prog F x y).card * b :=
    (prog_tau_snd hf hfx y).trans (mul_le_mul_of_nonneg_left
      ((envelope_mono (by decide : 2 ≤ 64) (by omega : y+1 ≤ 2*n+2)).trans he) (by positivity))
  have h3 : ∑ z ∈ good F x y, 2*(tau z.1 * tau z.2) ≤
      ∑ z ∈ good F x y, (tau z.1^2 + tau z.2^2) :=
    Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (tau z.1 - tau z.2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h3
  change _ ≤ (prog F x y).card * b
  linarith

open Classical in
def cell (F : K[X]) (x y : ℕ) :=
  (good F x y).filter (fun z => z.1 ≠ z.2)

lemma cell_degree {F : K[X]} {x y : ℕ} (hxy : y ≤ x) {z : K[X] × K[X]}
    (hz : z ∈ cell F x y) : F.natDegree ≤ x := by
  classical
  obtain ⟨hz',hne⟩ := Finset.mem_filter.mp hz
  obtain ⟨hab,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz').1
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp he) (sub_ne_zero.mpr hne)
  refine h.trans (natDegree_sub_le _ _ |>.trans ?_)
  rw [(mem_monicOfDegree.mp ha).2, (mem_monicOfDegree.mp hb).2, max_eq_left hxy]

-- Group unequal cross products by their two degrees. Each product has
-- at most tau possible monic factorizations.
lemma weighted_cell {F : K[X]} (hf : F.Monic) {n x y m : ℕ}
    (hn : 16 ≤ n) (hxy : y ≤ x) (hf' : F.natDegree ≤ n)
    (hm : m ≤ n) (hm' : 15*n ≤ 16*m) (ht : x+y ≤ 2*m) :
    unitsCount F * (∑ z ∈ cell F x y, (wt K z.1 * wt K z.2) * (tau z.1 * tau z.2)) ≤
      (Fintype.card K : ℝ)^m * envelope n 64 := by
  classical
  have hp := rt_pos (K := K)
  have hq : 0 ≤ envelope n 64 := by unfold envelope; positivity
  by_cases he : (cell F x y).Nonempty
  · obtain ⟨z,hz⟩ := he
    have hfx := cell_degree hxy hz
    have hw (w : K[X] × K[X]) (hw : w ∈ cell F x y) :
        wt K w.1 * wt K w.2 = (rt K ^ (x+y))⁻¹ := by
      have hw' := Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
      rw [wt,wt,(mem_monicOfDegree.mp hw'.1).2,(mem_monicOfDegree.mp hw'.2).2,
        pow_add,mul_inv]
      rfl
    rw [Finset.sum_congr rfl (fun w h => by rw [hw w h]), ← Finset.mul_sum]
    have hb := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : K[X] × K[X] => tau w.1 * tau w.2)
      (show cell F x y ⊆ good F x y from Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (tau_nonneg _))).trans (cell_bound hf hn hxy hf' hfx hm hm' ht)
    have hnn := Finset.sum_nonneg (s := cell F x y) (fun w _ =>
      mul_nonneg (tau_nonneg w.1) (tau_nonneg w.2))
    rw [prog_card hf hfx] at hb
    refine (mul_le_mul (card_units_le hf)
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (rt K ^ (x+y))⁻¹))
      (by positivity) (by positivity)).trans_eq ?_
    have ha : (Fintype.card K : ℝ)^F.natDegree * (Fintype.card K : ℝ)^(x-F.natDegree+y) =
        (rt K ^ (x+y))^2 := by
      rw [← pow_add, show F.natDegree+(x-F.natDegree+y)=x+y by omega, pow_right_comm, rt_sq]
    have hb' : rt K ^ (x+y) * rt K ^ (2*m-(x+y)) = (Fintype.card K : ℝ)^m := by
      rw [← pow_add, Nat.add_sub_of_le ht, pow_mul, rt_sq]
    rw [← hb']
    calc
      _ = ((Fintype.card K : ℝ)^F.natDegree * (Fintype.card K : ℝ)^(x-F.natDegree+y)) *
          (rt K ^ (x+y))⁻¹ * rt K ^ (2*m-(x+y)) * envelope n 64 := by ring
      _ = _ := by rw [ha, sq, mul_assoc (rt K ^ (x+y)), mul_inv_cancel₀ (by positivity), mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, mul_zero]
    positivity

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def cross (z : (K[X] × K[X]) × K[X] × K[X]) :=
  (z.1.1 * z.2.2, z.2.1 * z.1.2)

open Classical in
def neqPairs (F : K[X]) (p : Finset (K[X] × K[X])) :=
  (p ×ˢ p).filter fun z => AdjoinRoot.mk F (cross z).1 = AdjoinRoot.mk F (cross z).2 ∧
    (cross z).1 ≠ (cross z).2

open Classical in
def oriented (F : K[X]) (p : Finset (K[X] × K[X])) :=
  (neqPairs F p).filter fun z => (cross z).2.natDegree ≤ (cross z).1.natDegree

lemma off_oriented (F : K[X]) (p : Finset (K[X] × K[X])) :
    off p F ≤ 2 * ∑ z ∈ oriented F p, mass z.1 * mass z.2 := by
  classical
  let s := neqPairs F p
  let f := fun z : (K[X] × K[X]) × K[X] × K[X] => mass z.1 * mass z.2
  have he : off p F = ∑ z ∈ s, f z := by
    simp only [s,neqPairs,Finset.sum_filter,Finset.sum_product,cross,AdjoinRoot.mk_eq_mk,f,off]
  have hsub : s ⊆ oriented F p ∪ (oriented F p).image Prod.swap := by
    intro z hz
    rcases le_total (cross z).2.natDegree (cross z).1.natDegree with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.swap,?_,Prod.swap_swap _⟩)
    obtain ⟨hp,ha,hb⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hp).2,(Finset.mem_product.mp hp).1⟩,ha.symm,hb.symm⟩,h⟩
  have hn (z) : 0 ≤ f z := mul_nonneg (mass_nonneg _) (mass_nonneg _)
  rw [he, two_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hn _)).trans ?_
  have hu := Finset.sum_union_inter (s₁ := oriented F p) (s₂ := (oriented F p).image Prod.swap) (f := f)
  rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)] at hu
  have hflip (z) : f (Prod.swap z) = f z := mul_comm _ _
  simp only [hflip] at hu
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (s := oriented F p ∩
    (oriented F p).image Prod.swap) (fun _ _ => hn _))).trans_eq hu

lemma cross_info {p : Finset (K[X] × K[X])} {m : ℕ} (hp : p ⊆ pairs R m)
    {F : K[X]} (hf : F ∣ R) {z : (K[X] × K[X]) × K[X] × K[X]}
    (hz : z ∈ oriented F p) :
    (cross z).1.Monic ∧ (cross z).2.Monic ∧ height (cross z) ≤ 2*m ∧
    (cross z).2.natDegree ≤ (cross z).1.natDegree ∧
    cross z ∈ cell F (cross z).1.natDegree (cross z).2.natDegree ∧
    mass z.1 * mass z.2 = mass (cross z) := by
  classical
  obtain ⟨hz',ho⟩ := Finset.mem_filter.mp hz
  obtain ⟨hp',he,hne⟩ := Finset.mem_filter.mp hz'
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp'
  obtain ⟨hab,hz1,ca,cb⟩ := Finset.mem_filter.mp (hp h1)
  obtain ⟨hcd,hz2,cc,cd⟩ := Finset.mem_filter.mp (hp h2)
  have a := (mem_Mon.mp (Finset.mem_product.mp hab).1).1
  have b := (mem_Mon.mp (Finset.mem_product.mp hab).2).1
  have c := (mem_Mon.mp (Finset.mem_product.mp hcd).1).1
  have d := (mem_Mon.mp (Finset.mem_product.mp hcd).2).1
  refine ⟨a.mul d,c.mul b,?_,ho,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_monicOfDegree.mpr ⟨a.mul d,rfl⟩,
    mem_monicOfDegree.mpr ⟨c.mul b,rfl⟩⟩,he⟩,
    (ca.mul_left cd).of_isCoprime_of_dvd_right hf,(cc.mul_left cb).of_isCoprime_of_dvd_right hf⟩,hne⟩,?_⟩
  · simp only [height,cross,a.natDegree_mul d,c.natDegree_mul b]
    omega
  · simp only [mass,cross,wt_mul a.ne_zero d.ne_zero,wt_mul c.ne_zero b.ne_zero]
    ring

open Classical in
lemma cross_bound {p : Finset (K[X] × K[X])} {m : ℕ} (hp : p ⊆ pairs R m)
    {F : K[X]} (hf : F ∣ R) {w : K[X] × K[X]} (hw : w.1.Monic) (hv : w.2.Monic) :
    ∑ z ∈ oriented F p with cross z = w, mass z.1 * mass z.2 ≤ mass w * (tau w.1 * tau w.2) := by
  classical
  let s := (oriented F p).filter (fun z => cross z = w)
  let i := fun z : (K[X] × K[X]) × K[X] × K[X] => (z.1.1,z.2.1)
  have hm (z) (hz : z ∈ s) : z.1.1.Monic ∧ z.2.1.Monic := by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
    have ha := (Finset.mem_filter.mp (hp (Finset.mem_product.mp h).1)).1
    have hc := (Finset.mem_filter.mp (hp (Finset.mem_product.mp h).2)).1
    exact ⟨(mem_Mon.mp (Finset.mem_product.mp ha).1).1,(mem_Mon.mp (Finset.mem_product.mp hc).1).1⟩
  have hcard : s.card ≤ (divs w.1 ×ˢ divs w.2).card := by
    refine Finset.card_le_card_of_injOn i ?_ ?_
    · intro z hz
      have he := (Finset.mem_filter.mp hz).2
      exact Finset.mem_product.mpr ⟨(mem_divs hw).mpr ⟨(hm z hz).1,⟨z.2.2,congrArg Prod.fst he.symm⟩⟩,
        (mem_divs hv).mpr ⟨(hm z hz).2,⟨z.1.2,congrArg Prod.snd he.symm⟩⟩⟩
    · intro z hz t ht e
      have ea : z.1.1 = t.1.1 := (Prod.mk.inj e).1
      have ec : z.2.1 = t.2.1 := (Prod.mk.inj e).2
      have eq := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp ht).2.symm
      simp only [cross,Prod.mk.injEq,← ea,← ec] at eq
      exact Prod.ext (Prod.ext ea (mul_left_cancel₀ (hm z hz).2.ne_zero eq.2))
        (Prod.ext ec (mul_left_cancel₀ (hm z hz).1.ne_zero eq.1))
  rw [Finset.card_product] at hcard
  have he (z) (hz : z ∈ s) : mass z.1 * mass z.2 = mass w :=
    (cross_info hp hf (Finset.mem_filter.mp hz).1).2.2.2.2.2.trans
      (congrArg mass (Finset.mem_filter.mp hz).2)
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold tau; exact_mod_cast hcard) (mass_nonneg _)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

open Classical in
lemma sum_bound_map {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (g : α → β) (f : α → ℝ) (b : β → ℝ) (h : ∀ a ∈ s, g a ∈ t)
    (hl : ∀ y ∈ t, ∑ a ∈ s with g a = y, f a ≤ b y) :
    ∑ a ∈ s, f a ≤ ∑ y ∈ t, b y := by
  rw [← Finset.sum_fiberwise_of_maps_to h]
  exact Finset.sum_le_sum hl

open Classical in
def box (m : ℕ) := ((Finset.range (2*m+1)) ×ˢ (Finset.range (2*m+1))).filter
  (fun u => u.2 ≤ u.1 ∧ u.1+u.2 ≤ 2*m)

open Classical in
def cloud (F : K[X]) (m : ℕ) := (box m).biUnion (fun u => cell F u.1 u.2)

lemma cell_data {F : K[X]} {x y : ℕ} {w : K[X] × K[X]} (hw : w ∈ cell F x y) :
    w.1.Monic ∧ w.2.Monic ∧ w.1.natDegree = x ∧ w.2.natDegree = y := by
  classical
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
  exact ⟨(mem_monicOfDegree.mp ha).1,(mem_monicOfDegree.mp hb).1,
    (mem_monicOfDegree.mp ha).2,(mem_monicOfDegree.mp hb).2⟩

def loss (n : ℕ) := 2 * ((2*n+1:ℕ):ℝ)^2 * envelope n 64

lemma short_off (hR : R.Monic) {F : K[X]} (hf : F.Monic) (hd : F ∣ R)
    {m : ℕ} (hn : 16 ≤ R.natDegree) (hm : m ≤ R.natDegree) (hm' : 15*R.natDegree ≤ 16*m) :
    unitsCount F * off (pairs R m) F ≤ (Fintype.card K : ℝ)^m * loss R.natDegree := by
  classical
  let n := R.natDegree
  let f := fun w : K[X] × K[X] => mass w * (tau w.1 * tau w.2)
  have hu : 0 ≤ unitsCount F := Nat.cast_nonneg _
  have hp : pairs R m ⊆ pairs R m := Finset.Subset.refl _
  have h1 : ∑ z ∈ oriented F (pairs R m), mass z.1 * mass z.2 ≤ ∑ w ∈ cloud F m, f w := by
    apply sum_bound_map cross
    · intro z hz
      obtain ⟨_,_,ht,ho,hc,_⟩ := cross_info hp hd hz
      unfold height at ht
      exact Finset.mem_biUnion.mpr ⟨((cross z).1.natDegree,(cross z).2.natDegree),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩,ho,ht⟩,hc⟩
    · intro w hw
      obtain ⟨_,_,hc⟩ := Finset.mem_biUnion.mp hw
      exact cross_bound hp hd (cell_data hc).1 (cell_data hc).2.1
  have h2 : ∑ w ∈ cloud F m, unitsCount F * f w ≤
      ∑ _u ∈ box m, (Fintype.card K : ℝ)^m * envelope n 64 := by
    apply sum_bound_map (fun w => (w.1.natDegree,w.2.natDegree))
    · intro w hw
      obtain ⟨u,hu',hc⟩ := Finset.mem_biUnion.mp hw
      rw [(cell_data hc).2.2.1,(cell_data hc).2.2.2]
      exact hu'
    · intro u h
      obtain ⟨_,hxy,ht⟩ := Finset.mem_filter.mp h
      rw [← Finset.mul_sum]
      refine le_trans ?_ (weighted_cell hf hn hxy (natDegree_le_of_dvd hd hR.ne_zero) hm hm' ht)
      apply mul_le_mul_of_nonneg_left _ hu
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro w hw
        obtain ⟨hw',he⟩ := Finset.mem_filter.mp hw
        obtain ⟨v,_,hc⟩ := Finset.mem_biUnion.mp hw'
        rw [(cell_data hc).2.2.1,(cell_data hc).2.2.2] at he
        rw [← he]
        exact hc
      · exact fun w _ _ => mul_nonneg (mass_nonneg _) (mul_nonneg (tau_nonneg _) (tau_nonneg _))
  rw [← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul] at h2
  have hb : ((box m).card : ℝ) ≤ ((2*n+1:ℕ):ℝ)^2 := by
    have := Finset.card_le_card (show box m ⊆ Finset.range (2*m+1) ×ˢ Finset.range (2*m+1)
      from Finset.filter_subset _ _)
    rw [Finset.card_product, Finset.card_range, ← sq] at this
    exact_mod_cast this.trans (Nat.pow_le_pow_left (by unfold n; omega : 2*m+1 ≤ 2*n+1) 2)
  refine (mul_le_mul_of_nonneg_left ((off_oriented F (pairs R m)).trans
    (mul_le_mul_of_nonneg_left h1 (by norm_num))) hu).trans ?_
  rw [mul_left_comm]
  have he : 0 ≤ envelope n 64 := by unfold envelope; positivity
  exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hb (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold loss n; ring)

lemma short_abs (hR : R.Monic) {m : ℕ} (hn : 16 ≤ R.natDegree)
    (hm : m ≤ R.natDegree) (hm' : 15*R.natDegree ≤ 16*m) :
    |offPrim R (pairs R m)| ≤ (2:ℝ)^(primeDivisors R).card *
      ((Fintype.card K : ℝ)^m * loss R.natDegree) := by
  classical
  rw [offPrim, ← Nat.cast_two (R := ℝ), ← Nat.cast_pow, ← Finset.card_powerset,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  have hs' := Finset.mem_powerset.mp hs
  have h (F : K[X]) : 0 ≤ unitsCount F * off (pairs R m) F := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => ?_)
    split_ifs
    · exact mul_nonneg (mass_nonneg _) (mass_nonneg _)
    · exact le_rfl
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (h _)]
  exact short_off hR (quo_monic hR hs') (quo_dvd hs') hn hm hm'

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

-- Fix coprime U and V. Group pairs (B,D) by H = (UD - VB) / R.
-- For a fixed H, the equation determines B modulo U and then determines D.
lemma determinant_count (hR : R.Monic) {U V : K[X]} (hu : U.Monic) (hc : IsCoprime U V)
    {b d : ℕ} (hb : U.natDegree ≤ b) (s : Finset (K[X] × K[X]))
    (hs : ∀ z ∈ s, z.1 ∈ monicOfDegree K b ∧
      (U*z.2 - V*z.1).natDegree ≤ U.natDegree + d ∧
      R ∣ U*z.2 - V*z.1 ∧ U*z.2 - V*z.1 ≠ 0) :
    s.card * Fintype.card K ^ R.natDegree ≤ Fintype.card K ^ (b+d+1) := by
  classical
  by_cases h : s.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,zero_mul]
    exact Nat.zero_le _
  let L := U.natDegree + d + 1 - R.natDegree
  let H := fun z : K[X] × K[X] => (U*z.2 - V*z.1) / R
  have he (z) (hz : z ∈ s) : R * H z = U*z.2 - V*z.1 :=
    EuclideanDomain.mul_div_cancel' hR.ne_zero (hs z hz).2.2.1
  have hl (z) (hz : z ∈ s) : R.natDegree + (H z).natDegree ≤ U.natDegree + d := by
    have hne : H z ≠ 0 := fun e => (hs z hz).2.2.2 (by rw [← he z hz,e,mul_zero])
    rw [← natDegree_mul hR.ne_zero hne,he z hz]
    exact (hs z hz).2.1
  let f := fun z => X^L + H z
  have hf (z) (hz : z ∈ s) : f z ∈ monicOfDegree K L := by
    have hd : (H z).natDegree < L := by have := hl z hz; unfold L; omega
    exact shift_monic (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
      (mem_monicOfDegree.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩)
  have ht := Finset.card_le_mul_card_image_of_maps_to hf (Fintype.card K ^ (b-U.natDegree))
  have hk : s.card ≤ Fintype.card K ^ (b-U.natDegree) * (monicOfDegree K L).card := by
    apply ht
    intro Y _
    by_cases hn : (s.filter (fun z => f z = Y)).Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨w,hw⟩ := hn
    have eq (z t) (hz : z ∈ s.filter (fun v => f v = Y)) (ht' : t ∈ s.filter (fun v => f v = Y)) :
        U*z.2 - V*z.1 = U*t.2 - V*t.1 := by
      obtain ⟨hz',ez⟩ := Finset.mem_filter.mp hz
      obtain ⟨ht'',et⟩ := Finset.mem_filter.mp ht'
      rw [← he z hz',← he t ht'',show H z = H t from add_left_cancel (ez.trans et.symm)]
    rw [← fiber_size hu hb (AdjoinRoot.mk U w.1)]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      refine Finset.mem_filter.mpr ⟨(hs z (Finset.mem_filter.mp hz).1).1,
        AdjoinRoot.mk_eq_mk.mpr (hc.dvd_of_dvd_mul_left ?_)⟩
      exact ⟨z.2-w.2,by linear_combination -eq z w hz hw⟩
    · intro z hz t ht' e
      have hh := eq z t hz ht'
      change z.1 = t.1 at e
      rw [e] at hh
      have ht2 : U*z.2 = U*t.2 := by linear_combination hh
      exact Prod.ext e (mul_left_cancel₀ hu.ne_zero ht2)
  obtain ⟨z,hz⟩ := h
  have := hl z hz
  rw [card_monicOfDegree] at hk
  refine (Nat.mul_le_mul_right _ hk).trans_eq ?_
  rw [← pow_add,← pow_add,show b-U.natDegree+L+R.natDegree = b+d+1 by unfold L; omega]

lemma linear_count (hR : R.Monic) {A C : K[X]} (ha : A.Monic) (hc : C.Monic)
    (hr : IsCoprime A R) {b d : ℕ} (hb : A.natDegree ≤ b)
    (s : Finset (K[X] × K[X]))
    (hs : ∀ z ∈ s, z.1 ∈ monicOfDegree K b ∧ z.2 ∈ monicOfDegree K d ∧
      (C*z.1).natDegree ≤ (A*z.2).natDegree ∧ R ∣ A*z.2 - C*z.1 ∧ A*z.2 ≠ C*z.1) :
    s.card * Fintype.card K ^ R.natDegree ≤ Fintype.card K ^ (b+d+1) := by
  classical
  let G := GCDMonoid.gcd A C
  have hg : G ≠ 0 := gcd_ne_zero_of_right hc.ne_zero
  have gm : G.Monic := by
    have h := monic_normalize hg
    unfold G at *
    rwa [normalize_gcd] at h
  let U := A/G
  let V := C/G
  have ea : G*U = A := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have ec : G*V = C := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have um := gm.of_mul_monic_left (ea.symm ▸ ha : (G*U).Monic)
  have ed : G.natDegree + U.natDegree = A.natDegree := by rw [← gm.natDegree_mul um,ea]
  have hcop : IsCoprime R G := hr.symm.of_isCoprime_of_dvd_right (gcd_dvd_left _ _)
  refine determinant_count hR um (show IsCoprime U V from isCoprime_div_gcd_div_gcd hc.ne_zero)
    (by omega) s (fun z hz => ?_)
  obtain ⟨hz1,hz2,hle,hd,hne⟩ := hs z hz
  have e : G*(U*z.2-V*z.1) = A*z.2-C*z.1 := by rw [mul_sub,← mul_assoc,ea,← mul_assoc,ec]
  have h0 := sub_ne_zero.mpr hne
  rw [← e] at hd h0
  have h1 : U*z.2-V*z.1 ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hz1,?_,hcop.dvd_of_dvd_mul_left hd,h1⟩
  have h := natDegree_sub_le (A*z.2) (C*z.1)
  rw [max_eq_left hle,← e,natDegree_mul hg h1,ha.natDegree_mul (mem_monicOfDegree.mp hz2).1,
    (mem_monicOfDegree.mp hz2).2] at h
  omega

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def level (z : (K[X] × K[X]) × K[X] × K[X]) :=
  (z.1.1.natDegree,z.1.2.natDegree,z.2.1.natDegree,z.2.2.natDegree)

lemma slice_count (hR : R.Monic) {p : Finset (K[X] × K[X])}
    (hp : p ⊆ pairs R (R.natDegree+1)) (hs : ∀ z ∈ p, z.1.natDegree ≤ z.2.natDegree)
    {a b c d : ℕ} (s : Finset ((K[X] × K[X]) × K[X] × K[X]))
    (ht : ∀ z ∈ s, z ∈ oriented R p ∧ level z = (a,b,c,d)) :
    s.card * Fintype.card K ^ R.natDegree ≤ Fintype.card K ^ (a+b+c+d+1) := by
  classical
  let f := fun z : (K[X] × K[X]) × K[X] × K[X] => (z.1.1,z.2.1)
  let t := monicOfDegree K a ×ˢ monicOfDegree K c
  have data (z) (hz : z ∈ s) :
      z.1.1 ∈ monicOfDegree K a ∧ z.2.1 ∈ monicOfDegree K c ∧
      z.1.2 ∈ monicOfDegree K b ∧ z.2.2 ∈ monicOfDegree K d ∧
      IsCoprime z.1.1 R ∧ z.1.1.natDegree ≤ b ∧
      (z.2.1*z.1.2).natDegree ≤ (z.1.1*z.2.2).natDegree ∧
      R ∣ z.1.1*z.2.2-z.2.1*z.1.2 ∧ z.1.1*z.2.2 ≠ z.2.1*z.1.2 := by
    obtain ⟨hu,he⟩ := ht z hz
    simp only [level,Prod.mk.injEq] at he
    obtain ⟨hu',ho⟩ := Finset.mem_filter.mp hu
    obtain ⟨hw,hm,hn⟩ := Finset.mem_filter.mp hu'
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hw
    obtain ⟨h3,_,h4,_⟩ := Finset.mem_filter.mp (hp h1)
    have h5 := (Finset.mem_filter.mp (hp h2)).1
    exact ⟨mem_monicOfDegree.mpr ⟨(mem_Mon.mp (Finset.mem_product.mp h3).1).1,he.1⟩,
      mem_monicOfDegree.mpr ⟨(mem_Mon.mp (Finset.mem_product.mp h5).1).1,he.2.2.1⟩,
      mem_monicOfDegree.mpr ⟨(mem_Mon.mp (Finset.mem_product.mp h3).2).1,he.2.1⟩,
      mem_monicOfDegree.mpr ⟨(mem_Mon.mp (Finset.mem_product.mp h5).2).1,he.2.2.2⟩,
      h4,(hs _ h1).trans_eq he.2.1,ho,AdjoinRoot.mk_eq_mk.mp hm,hn⟩
  have hmap : Set.MapsTo f ↑s ↑t := fun z hz =>
    Finset.mem_product.mpr ⟨(data z hz).1,(data z hz).2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap,Finset.sum_mul]
  have e : Fintype.card K ^ (a+b+c+d+1) = ∑ _w ∈ t, Fintype.card K ^ (b+d+1) := by
    rw [Finset.sum_const,smul_eq_mul,Finset.card_product,card_monicOfDegree,card_monicOfDegree,
      ← pow_add,← pow_add,show a+c+(b+d+1) = a+b+c+d+1 by omega]
  rw [e]
  refine Finset.sum_le_sum fun w hw => ?_
  let u := s.filter (fun z => f z = w)
  let g := fun z : (K[X] × K[X]) × K[X] × K[X] => (z.1.2,z.2.2)
  by_cases h : u.Nonempty
  case neg =>
    change u.card * _ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,zero_mul]
    exact Nat.zero_le _
  have ha (z) (hz : z ∈ u) : z.1.1 = w.1 ∧ z.2.1 = w.2 :=
    Prod.mk.inj (show (z.1.1,z.2.1) = (w.1,w.2) from (Finset.mem_filter.mp hz).2)
  have hinj : Set.InjOn g ↑u := by
    intro z hz v hv eq
    exact Prod.ext (Prod.ext ((ha z hz).1.trans (ha v hv).1.symm) (Prod.mk.inj eq).1)
      (Prod.ext ((ha z hz).2.trans (ha v hv).2.symm) (Prod.mk.inj eq).2)
  obtain ⟨z,hz⟩ := h
  have hd := data z (Finset.mem_filter.mp hz).1
  rw [(ha z hz).1,(ha z hz).2] at hd
  change u.card * _ ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  refine linear_count hR (mem_monicOfDegree.mp hd.1).1 (mem_monicOfDegree.mp hd.2.1).1
    hd.2.2.2.2.1 hd.2.2.2.2.2.1 _ (fun v hv => ?_)
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  have hl := data x (Finset.mem_filter.mp hx).1
  rw [(ha x hx).1,(ha x hx).2] at hl
  exact ⟨hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.2.2⟩

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def idx (n : ℕ) (z : (K[X] × K[X]) × K[X] × K[X]) :=
  (n - height z.1,height z.2,z.1.1.natDegree,z.2.1.natDegree)

open Classical in
lemma slice_weight (hR : R.Monic) {p : Finset (K[X] × K[X])}
    (hp : p ⊆ pairs R (R.natDegree+1)) (hs : ∀ z ∈ p, z.1.natDegree ≤ z.2.natDegree)
    (i j a c : ℕ) :
    unitsCount R * (∑ z ∈ oriented R p with idx R.natDegree z = (i,j,a,c),
      mass z.1 * mass z.2) ≤
      (rt K)⁻¹ ^ i * (Fintype.card K : ℝ)^(R.natDegree+1) := by
  let n := R.natDegree
  let b := n-i-a
  let d := j-c
  let s := (oriented R p).filter (fun z => idx R.natDegree z = (i,j,a,c))
  have hr := rt_pos (K := K)
  by_cases hh : s.Nonempty
  case neg =>
    change unitsCount R * (∑ z ∈ s, _) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty,mul_zero]
    positivity
  have data (z) (hz : z ∈ s) : z ∈ oriented R p ∧ level z = (a,b,c,d) ∧
      a+b+c+d+i ≤ 2*R.natDegree := by
    obtain ⟨ho,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
    have ht := (Finset.mem_filter.mp (hp h1)).2.1
    have hu := (Finset.mem_filter.mp (hp h2)).2.1
    refine ⟨ho,?_⟩
    simp only [idx,height,level,Prod.mk.injEq,b,d,n] at he ⊢
    omega
  have hcard := slice_count hR hp hs s (a := a) (b := b) (c := c) (d := d)
    (fun z hz => ⟨(data z hz).1,(data z hz).2.1⟩)
  let l := a+b+c+d
  let q := (Fintype.card K : ℝ)
  have hc : (s.card:ℝ) * q^R.natDegree ≤ q^(l+1) := by unfold q l; exact_mod_cast hcard
  have hw (z) (hz : z ∈ s) : mass z.1 * mass z.2 = (rt K ^ l)⁻¹ := by
    have he := (data z hz).2.1
    simp only [level,Prod.mk.injEq] at he
    simp only [mass,wt,he.1,he.2.1,he.2.2.1,he.2.2.2,l,pow_add,mul_inv,rt,mul_assoc]
  obtain ⟨z,hz⟩ := hh
  have hl : l+i ≤ 2*R.natDegree := (data z hz).2.2
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (unitsCount R)]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (card_units_le hR)
    (Nat.cast_nonneg s.card)).trans hc) (by positivity : 0 ≤ (rt K ^ l)⁻¹)).trans ?_
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  have hpow := pow_le_pow_right₀ (rt_ge (K := K)) hl
  change rt K ^ i * (q^(l+1) * (rt K ^ l)⁻¹) ≤ q^(R.natDegree+1)
  rw [pow_succ,pow_succ,show q^l = (rt K ^ l)^2 by rw [pow_right_comm,rt_sq]]
  rw [pow_mul,rt_sq,pow_add] at hpow
  calc
    _ = rt K ^ l * rt K ^ i * q := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)

lemma geom_rt (K : Type) [Field K] [Fintype K] (n : ℕ) :
    ∑ i ∈ Finset.range n, (rt K)⁻¹ ^ i ≤ 4 := by
  classical
  have hr := rt_pos (K := K)
  have hu : (rt K)⁻¹ ≤ 3/4 := by
    rw [inv_le_comm₀ hr (by norm_num)]
    norm_num
    nlinarith [rt_sq (K := K),two_le_card (K := K)]
  have ht := mul_geom_sum (rt K)⁻¹ n
  have hn : 0 ≤ ∑ i ∈ Finset.range n, (rt K)⁻¹ ^ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hu hn,show 0 ≤ (rt K)⁻¹ ^ n by positivity]

lemma half_off (hR : R.Monic) {p : Finset (K[X] × K[X])}
    (hp : p ⊆ pairs R (R.natDegree+1)) (hs : ∀ z ∈ p, z.1.natDegree ≤ z.2.natDegree) :
    unitsCount R * off p R ≤
      8 * ((R.natDegree:ℝ)+1)^3 * (Fintype.card K : ℝ)^(R.natDegree+1) := by
  classical
  let n := R.natDegree
  let t := Finset.range (n+1)
  let q := (Fintype.card K : ℝ)
  have h0 : 0 ≤ unitsCount R := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left (off_oriented R p) h0).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  have hh : ∑ z ∈ oriented R p, unitsCount R * (mass z.1 * mass z.2) ≤
      ∑ u ∈ t ×ˢ t ×ˢ t ×ˢ t, (rt K)⁻¹ ^ u.1 * q^(n+1) := by
    apply sum_bound_map (idx n)
    · intro z hz
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have ha := (Finset.mem_filter.mp (hp h1)).2.1
      have hb := (Finset.mem_filter.mp (hp h2)).2.1
      simp only [idx,height,t,n,Finset.mem_product,Finset.mem_range]
      omega
    · rintro ⟨i,j,a,c⟩ _
      rw [← Finset.mul_sum]
      exact slice_weight hR hp hs i j a c
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul,t,Finset.card_product,Finset.card_range,
    ← Finset.mul_sum,← Finset.sum_mul]
  push_cast
  have hq : 0 ≤ q := Nat.cast_nonneg _
  exact (show _ ≤ 2 * ((n:ℝ)+1) * (n+1) * (n+1) * 4 * q^(n+1) by
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_rt K (n+1))
      (by positivity : 0 ≤ 2*((n:ℝ)+1)*(n+1)*(n+1))) (pow_nonneg hq (n+1)) using 1 <;> first | rfl | ring).trans_eq
    (by unfold n q; ring)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def bandCost (R : K[X]) (m : ℕ) :=
  (PiF R * ((R.natDegree:ℝ)+1) + LamF R)^2 *
    (PiF R * ((R.natDegree:ℝ)-m+2) + 2*LamF R)^2

open Classical in
lemma whole_band (hR : R.Monic) {m : ℕ} (hm : m+2 ≤ R.natDegree) :
    energy (pairs R (R.natDegree+1) \ pairs R m) 0 ≤ bandCost R m := by
  have hr := hR.mul hR
  have hd := hR.natDegree_mul hR
  have he : primeDivisors (R*R) = primeDivisors R := by
    ext P
    rw [mem_primeDivisors_iff hr.ne_zero,mem_primeDivisors_iff hR.ne_zero]
    exact ⟨fun h => ⟨h.1,h.2.1,(h.2.1.prime.dvd_or_dvd h.2.2).elim id id⟩,
      fun h => ⟨h.1,h.2.1,dvd_mul_of_dvd_left h.2.2 _⟩⟩
  have h := band_bound hr (show R.natDegree+1 ≤ (R*R).natDegree by omega)
    (show m ≤ R.natDegree+1 by omega)
  have he' : pairs (R*R) m = pairs R m := by
    ext z
    rw [pairs_iff (by omega : m ≤ (R*R).natDegree),pairs_iff (by omega : m ≤ R.natDegree)]
    simp only [IsCoprime.mul_right_iff,and_self]
  have hsub : pairs R (R.natDegree+1) ⊆ pairs (R*R) (R.natDegree+1) := by
    intro z hz
    obtain ⟨hz',ht,h1,h2⟩ := Finset.mem_filter.mp hz
    exact (pairs_iff (by omega : R.natDegree+1 ≤ (R*R).natDegree)).mpr
      ⟨(mem_Mon.mp (Finset.mem_product.mp hz').1).1,(mem_Mon.mp (Finset.mem_product.mp hz').2).1,
        ht,h1.mul_right h1,h2.mul_right h2⟩
  rw [he'] at h
  refine (energy_mono (Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _)) _).trans (h.trans_eq ?_)
  simp only [bandCost,PiF,LamF,he,Nat.cast_add,Nat.cast_one]
  ring

open Classical in
lemma energy_flip (p : Finset (K[X] × K[X])) (R : K[X]) :
    energy (p.image Prod.swap) R = energy p R := by
  classical
  unfold energy
  rw [Finset.sum_image Prod.swap_injective.injOn]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_image Prod.swap_injective.injOn]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : R ∣ z.2*w.1-w.2*z.1 ↔ R ∣ z.1*w.2-w.1*z.2 := by
    rw [mul_comm z.2,mul_comm w.2,← neg_sub,dvd_neg]
  simp only [Prod.fst_swap,Prod.snd_swap,h,mass,mul_comm (wt K z.2) (wt K z.1),
    mul_comm (wt K w.2) (wt K w.1)]

open Classical in
lemma split_energy (hR : R.Monic) {p : Finset (K[X] × K[X])}
    (hp : p ⊆ pairs R (R.natDegree+1)) (P : K[X] × K[X] → Prop) [DecidablePred P] :
    unitsCount R * energy p R ≤
      2 * (unitsCount R * energy (p.filter P) R +
        unitsCount R * energy (p.filter (fun z => ¬ P z)) R) := by
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  rw [← mean_induced hR (dvd_refl R) hp,
    ← mean_induced hR (dvd_refl R) ((Finset.filter_subset P p).trans hp),
    ← mean_induced hR (dvd_refl R) ((Finset.filter_subset (fun z => ¬ P z) p).trans hp),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ => ?_
  have ht (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith [sq_nonneg (‖x‖-‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2]
  unfold polySum
  rw [← Finset.sum_filter_add_sum_filter_not p P]
  exact ht _ _

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def outerCost (R : K[X]) := 8 * ((R.natDegree:ℝ)+1)^3 * (Fintype.card K : ℝ)^(R.natDegree+1)

-- Split at deg A = deg B before applying the second moment bound.
-- Swapping the coordinates preserves the energy and lets us use the same
-- determinant count on both halves.
lemma tail_bound_full (hR : R.Monic) {m : ℕ} (hm : m+2 ≤ R.natDegree) :
    tailMean R m ≤ 4 * (unitsCount R * bandCost R m + outerCost R) := by
  classical
  let s := pairs R (R.natDegree+1) \ pairs R m
  let P := fun z : K[X] × K[X] => z.1.natDegree ≤ z.2.natDegree
  have hsub : s ⊆ pairs R (R.natDegree+1) := Finset.sdiff_subset
  have oneSide (p : Finset (K[X] × K[X])) (hp : p ⊆ s) (hs : ∀ z ∈ p, P z) :
      unitsCount R * energy p R ≤ unitsCount R * bandCost R m + outerCost R := by
    rw [energy_split,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left ((energy_mono hp 0).trans (whole_band hR hm))
      (Nat.cast_nonneg _)) (half_off hR (hp.trans hsub) hs)
  have swap_mem (z : K[X] × K[X]) (n : ℕ) : z.swap ∈ pairs R n ↔ z ∈ pairs R n := by
    simp only [pairs,Finset.mem_filter,Finset.mem_product,Prod.fst_swap,Prod.snd_swap,
      Nat.add_comm z.2.natDegree z.1.natDegree]
    tauto
  have h1 := oneSide (s.filter P) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)
  have h2 : unitsCount R * energy (s.filter fun z => ¬ P z) R ≤
      unitsCount R * bandCost R m + outerCost R := by
    rw [← energy_flip]
    apply oneSide
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      simp only [s,Finset.mem_sdiff,swap_mem]
      exact Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact (lt_of_not_ge (Finset.mem_filter.mp hw).2).le
  refine (split_energy hR hsub P).trans ?_
  have e (a : ℝ) : 2*(a+a) = 4*a := by ring
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (e _)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma prime_four (hR : R.Monic) : ∑ P ∈ primeDivisors R, wt K P ^ 4 ≤ 2 := by
  classical
  have hsub : primeDivisors R ⊆ Mon K (R.natDegree+1) := by
    intro P hp
    exact mem_Mon.mpr ⟨monic_of_mem_primeDivisors hp,
      Nat.lt_succ_of_le (natDegree_le_of_dvd (dvd_of_mem_primeDivisors hp) hR.ne_zero)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have hx := xi_pos (K := K)
  have h := geom_exact (K := K) (R.natDegree+1)
  have h0 : 0 ≤ ∑ A ∈ Mon K (R.natDegree+1), wt K A ^ 4 := by positivity
  nlinarith [pow_nonneg hx.le (R.natDegree+1),mul_le_mul_of_nonneg_right (xi_half (K := K)) h0]

def dens (R : K[X]) := ∏ P ∈ primeDivisors R, (1 - yP R P)
def cushion (R : K[X]) := ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2 + 10 * wt K P ^ 4)
def bigC : ℝ := Real.exp 22 * 8

lemma bigC_ge : 1 ≤ bigC := by unfold bigC; linarith [Real.add_one_le_exp 22]

lemma cushion_le (hR : R.Monic) {D : ℕ} (hd : 1 ≤ D)
    (hn : R.natDegree ≤ Fintype.card K ^ (8*D)) :
    cushion R ≤ bigC * D := by
  classical
  have h0 : (0:ℝ) < ((8*D:ℕ):ℝ) := by positivity
  have h1 := Sig0_bound hR (D := 8*D) (by exact_mod_cast hn)
  have h2 := harmonic_bound (8*D)
  have h3 : cushion R ≤ Real.exp (Sig0 R + 10 * ∑ P ∈ primeDivisors R, wt K P^4) := by
    rw [cushion,Sig0,Finset.mul_sum,← Finset.sum_add_distrib,Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun P _ => ?_
    linarith [Real.add_one_le_exp (wt K P ^ 2 + 10 * wt K P ^ 4)]
  refine h3.trans ((Real.exp_le_exp.mpr (show Sig0 R + 10 * ∑ P ∈ primeDivisors R, wt K P^4 ≤
    22 + Real.log ((8*D:ℕ):ℝ) by linarith [prime_four hR])).trans_eq ?_)
  rw [Real.exp_add,Real.exp_log h0,bigC]
  push_cast
  ring

lemma density_bounds (hR : R.Monic) (hp : 0 < phiStar R) {D : ℕ} (hd : 1 ≤ D)
    (hn : R.natDegree ≤ Fintype.card K ^ (8*D)) :
    1 ≤ dens R * (bigC * D) ∧ 1 ≤ PiF R * (bigC * D) ∧
    LamF R ≤ (9*D:ℝ) * (bigC * D) := by
  classical
  have hpos : 0 < dens R := pos_of_mul_pos_left
    (zero_lt_one.trans_le (phiStar_lower hR hp)) (zero_le_one.trans (X4_ge_one _))
  have hb := cushion_le hR hd hn
  have hpi := PiF_nonneg R
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hb hpos.le),
    le_trans ?_ (mul_le_mul_of_nonneg_left hb hpi),?_⟩
  · rw [dens,cushion,← Finset.prod_mul_distrib]
    apply Finset.one_le_prod
    intro P hP
    have hy : 0 < 1-yP R P := (one_sub_yP_nonneg hP).lt_of_ne (fun e =>
      hpos.ne' (Finset.prod_eq_zero hP e.symm))
    have hl := one_le_one_sub_yP_mul hP hy
    have hh := wt_sq_le_half (K := K) (natDegree_pos_of_mem_primes hP)
    have h0 := sq_nonneg (wt K P)
    have he : yP R P ≤ wt K P^2 + 2*wt K P^4 := by
      rw [yP]
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ wt K P ^ 4 by positivity)]
    have hy0 : 0 ≤ yP R P := by
      rw [yP]
      split_ifs
      · exact h0
      exact div_nonneg h0 (by linarith)
    have h4 : yP R P * (1+4*wt K P^2) ≤ wt K P^2+10*wt K P^4 := by
      nlinarith [mul_le_mul_of_nonneg_right he h0,
        mul_le_mul_of_nonneg_left hh (show 0 ≤ wt K P ^ 4 by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl hy0,mul_le_mul_of_nonneg_left h4 hy.le]
  · rw [PiF,cushion,← Finset.prod_mul_distrib]
    apply Finset.one_le_prod
    intro P hP
    have hh := wt_sq_le_half (K := K) (natDegree_pos_of_mem_primes hP)
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ wt K P ^ 4 by positivity),
      show 0 ≤ wt K P ^ 4 by positivity]
  · have hs : Sig1 R ≤ 9*(D:ℝ) := by
      have h := Sig1_bound hR (D := 8*D) (by exact_mod_cast hn)
      push_cast at h
      linarith [show (1:ℝ) ≤ D by exact_mod_cast hd]
    have he : plusProd R ≤ cushion R :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun _ _ => le_add_of_nonneg_right (by positivity)
    exact (LamF_le _).trans (mul_le_mul hs (he.trans hb) (by positivity)
      (by positivity))

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma scale_lower (hR : R.Monic) :
    (Fintype.card K : ℝ)^R.natDegree * PiF R * dens R * (PiF R * R.natDegree)^4 ≤
    24 * scaleMain R := by
  classical
  have hφ : (Fintype.card K : ℝ)^R.natDegree * PiF R * dens R = (phiStar R : ℝ) :=
    (phiStar_formula hR).symm
  rw [hφ, scaleMain, mul_left_comm (24:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hh,hl,_⟩ := prod_bounds R
  have hx : 1/2 ≤ 1-xi K := by linarith [xi_half (K := K)]
  have h : (PiF R * R.natDegree)^4 ≤ 24 * (sqProd R * mainTerm 2 R) := by
    rw [main_normalized,mul_pow]
    linarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ PiF R^4*(R.natDegree:ℝ)^4)]
  have ht : 0 ≤ mainTerm 2 R := nonneg_of_mul_nonneg_right
    (by linarith [show 0 ≤ (PiF R * R.natDegree)^4 by positivity]) hh
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hl) (by norm_num))

lemma units_bound (hR : R.Monic) {W : ℝ} (hw : 1 ≤ dens R * W) :
    unitsCount R ≤ (phiStar R:ℝ) * W := by
  classical
  rw [unitsCount,card_units_formula hR,phiStar_formula hR,mul_assoc _ (∏ _ ∈ _, _)]
  exact le_mul_of_one_le_right (mul_nonneg (by positivity) (PiF_nonneg _)) hw

lemma size_main (hR : R.Monic) (hp : 0 < phiStar R) {D : ℕ} (hd : 1 ≤ D)
    (hn : R.natDegree ≤ Fintype.card K ^ (8*D)) :
    (Fintype.card K : ℝ)^R.natDegree * (R.natDegree:ℝ)^4 ≤
    24 * scaleMain R * (bigC*D)^6 := by
  classical
  obtain ⟨hy,hpi,_⟩ := density_bounds hR hp hd hn
  have hc := bigC_ge
  have hu := mul_le_mul hy (one_le_pow₀ hpi (n := 5)) zero_le_one (zero_le_one.trans hy)
  rw [one_mul] at hu
  refine (le_mul_of_one_le_right (by positivity) hu).trans ?_
  refine le_trans (b := _ * (bigC*D)^6) ?_
    (mul_le_mul_of_nonneg_right (scale_lower hR) (by positivity))
  exact le_of_eq (by ring)

lemma large_band {n m P L D : ℝ} (hn : D ≤ n) (hm : m ≤ n) (hd : 1 ≤ D)
    (hp : 0 ≤ P) (hl : 0 ≤ L) (hl' : L*D ≤ P*n) (hg : (n-m)*D ≤ 4*n) :
    (P*(n+1)+L)^2 * (P*(n-m+2)+2*L)^2 * D^2 ≤ 576 * (P*n)^4 := by
  classical
  have hn1 : 1 ≤ n := hd.trans hn
  have ha : P*(n+1)+L ≤ 3*(P*n) := by nlinarith
  have hb : (P*(n-m+2)+2*L)*D ≤ 8*(P*n) := by
    nlinarith [mul_le_mul_of_nonneg_left hg hp]
  have hn2 : 0 ≤ n-m := sub_nonneg.mpr hm
  rw [mul_assoc,← mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2)
    (pow_le_pow_left₀ (by positivity) hb 2) (by positivity) (by positivity)).trans_eq (by ring)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

def extra (k : ℕ) := 24 + k + 10 * (2^k)

lemma loss_power (K : Type) [Field K] [Fintype K] {D n : ℕ} (hd : 1 ≤ D) (hn : 1 ≤ n)
    (h : n ≤ Fintype.card K ^ (8*D)) (k : ℕ) :
    2 * ((2*n+1:ℕ):ℝ)^2 * envelope n k ≤ (Fintype.card K : ℝ)^(extra k * D) := by
  classical
  let q := (Fintype.card K : ℝ)
  have hq : 2 ≤ q := two_le_card
  have hq1 : 1 ≤ q := by linarith
  have h1 : 2 ≤ q^D := hq.trans (le_self_pow₀ hq1 (by omega))
  have h2 : 4*(n:ℝ) ≤ q^(10*D) := by
    rw [show 10*D = D*2 + 8*D by omega,pow_add,pow_mul]
    exact mul_le_mul (by nlinarith) (by unfold q; exact_mod_cast h) (by positivity) (by positivity)
  have h3 : ((2*n+1:ℕ):ℝ) ≤ q^(10*D) := by
    exact le_trans (by exact_mod_cast (by omega : 2*n+1 ≤ 4*n)) h2
  have h4 : ((2*n+2:ℕ):ℝ) ≤ q^(10*D) := by
    exact le_trans (by exact_mod_cast (by omega : 2*n+2 ≤ 4*n)) h2
  have h0 : 0 ≤ q := by linarith
  unfold envelope
  refine (mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h3 2) (by positivity)
    (by positivity)) (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 k)
      (pow_le_pow_left₀ (by positivity) h4 (2^k)) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ hq1
  unfold extra
  nlinarith

lemma omega_bound (hR : R.Monic) {D : ℕ} (hd : Fintype.card K ^ (4*D) ≤ R.natDegree)
    (h4 : ∑ P ∈ primeDivisors R, wt K P ^ 4 ≤ 2) :
    (primeDivisors R).card * D ≤ 3*R.natDegree := by
  classical
  let q := (Fintype.card K : ℝ)
  have hq : 1 ≤ q := card_gt_one.le
  have h1 : (D:ℝ) ≤ q^D := by
    unfold q
    exact_mod_cast (Nat.lt_two_pow_self (n := D)).le.trans
      (Nat.pow_le_pow_left (show 2 ≤ Fintype.card K from Fintype.one_lt_card) D)
  have h2 : (D:ℝ) * (q^D)^2 ≤ R.natDegree := by
    refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_
    rw [← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ hq (show D+D*2 ≤ 4*D by omega)).trans (by unfold q; exact_mod_cast hd)
  have ht : (∑ _P ∈ primeDivisors R, (D:ℝ)) ≤
      ∑ P ∈ primeDivisors R, ((P.natDegree:ℝ) + (D:ℝ)*(q^D)^2 * wt K P^4) := by
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases h : D ≤ P.natDegree
    · exact le_add_of_le_of_nonneg (Nat.cast_le.mpr h) (by positivity)
    have hl : 1 ≤ q^D * wt K P^2 := by
      rw [wt_sq,← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_right₀ hq (by omega)
    have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2)) (Nat.cast_nonneg D)
    nlinarith [Nat.cast_nonneg (α := ℝ) P.natDegree]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hu := mul_le_mul h2 h4 (by positivity) (by positivity)
  have hf : ((primeDivisors R).card:ℝ)*D ≤ 3*R.natDegree := by linarith [sum_deg_le hR]
  exact_mod_cast hf

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma degree_parameter (q : ℕ) (hq : 2 ≤ q) (A B : ℝ) (ha : 0 < A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ D : ℕ, 64 ≤ D ∧ B ≤ D ∧
      q^(4*D) ≤ n ∧ n ≤ q^(8*D) ∧ A*(D:ℝ)^6 ≤ n := by
  classical
  obtain ⟨b,hb⟩ := exists_nat_gt B
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 6 (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨c,hc⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 A⁻¹ (by positivity))
  let d := 64+b+c
  refine ⟨q^(4*d),fun n hn => ?_⟩
  let D := Nat.log q n / 4
  have hd : d ≤ D := by
    have h := Nat.log_mono_right (b := q) hn
    rw [Nat.log_pow (show 1 < q from hq)] at h
    unfold D
    omega
  have hb' : b ≤ D := by unfold d at hd; omega
  have hc' : c ≤ D := by unfold d at hd; omega
  have h64 : 64 ≤ D := by unfold d at hd; omega
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have hlo : q^(4*D) ≤ n := (Nat.pow_le_pow_right (by omega : 0 < q)
    (show 4*D ≤ Nat.log q n by unfold D; omega)).trans (Nat.pow_log_le_self q hn0)
  have hhi : n ≤ q^(8*D) := (Nat.lt_pow_succ_log_self (show 1 < q from hq) n).le.trans
    (Nat.pow_le_pow_right (by omega) (by unfold D at *; omega))
  refine ⟨D,h64,hb.le.trans (Nat.cast_le.mpr hb'),hlo,hhi,?_⟩
  have h := hc D hc'
  rw [div_lt_iff₀ (by positivity),← div_eq_inv_mul,lt_div_iff₀ ha,mul_comm] at h
  have h2 : (2:ℝ)^D ≤ n := by
    exact_mod_cast ((Nat.pow_le_pow_left hq D).trans
      (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : D ≤ 4*D))).trans hlo
  exact h.le.trans h2

-- Reserve one degree per distinct prime for inclusion-exclusion and
-- a multiple of D for the polynomial loss. The width times D is at most 4n.
lemma short_choice (hR : R.Monic) {D : ℕ} (hd : 64 ≤ D)
    (hlo : Fintype.card K ^ (4*D) ≤ R.natDegree)
    (hhi : R.natDegree ≤ Fintype.card K ^ (8*D))
    (hg : (extra 64+2)*D^2 ≤ R.natDegree)
    (h4 : ∑ P ∈ primeDivisors R, wt K P ^ 4 ≤ 2) :
    ∃ m : ℕ, m+2 ≤ R.natDegree ∧ ((R.natDegree:ℝ)-m)*D ≤ 4*R.natDegree ∧
      |offPrim R (pairs R m)| ≤ (Fintype.card K : ℝ)^R.natDegree := by
  classical
  let n := R.natDegree
  let t := (primeDivisors R).card
  let g := t + extra 64 * D + 2
  have ht : t*D ≤ 3*n := omega_bound hR hlo h4
  have hn : 16 ≤ n := by
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact (show 16 ≤ 2^4 by decide).trans (((Nat.pow_le_pow_left hq 4).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 4*D))).trans hlo)
  have hg' : g*D ≤ 4*n := by
    change (extra 64+2)*D^2 ≤ n at hg
    unfold g
    nlinarith [show D ≤ D^2 by nlinarith]
  have hg1 : 16*g ≤ n := by nlinarith
  let m := n-g
  have he : m + g = n := by unfold m; omega
  have hm : m+2 ≤ n := by unfold g at he; omega
  refine ⟨m,hm,?_,?_⟩
  · change ((n:ℝ)-m)*D ≤ 4*n
    rw [← Nat.cast_sub (by omega : m ≤ n),show n-m = g by omega]
    exact_mod_cast hg'
  have hq : 2 ≤ (Fintype.card K:ℝ) := two_le_card
  have hl : loss n ≤ (Fintype.card K:ℝ)^(extra 64 * D) :=
    loss_power K (by omega) (by omega) hhi 64
  refine (short_abs hR hn (by unfold n at *; omega) (by unfold n at *; omega)).trans ?_
  have hn' : 0 ≤ loss n := by unfold loss envelope; positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) hq t)
    (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by linarith) (show t+(m+extra 64*D) ≤ n by unfold g at he; omega)

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

lemma absorb_outer (hR : R.Monic) (hp : 0 < phiStar R) {D : ℕ} (hd : 1 ≤ D)
    (hn : R.natDegree ≤ Fintype.card K ^ (8*D)) (hn1 : 1 ≤ R.natDegree)
    {η : ℝ} (he : 0 < η)
    (h : 13000 * (Fintype.card K:ℝ) * bigC^6 * (D:ℝ)^6 ≤ η * R.natDegree) :
    (Fintype.card K:ℝ)^R.natDegree ≤ η * scaleMain R ∧
    8 * (8 * ((R.natDegree:ℝ)+1)^3 * (Fintype.card K : ℝ)^(R.natDegree+1)) ≤
      η * scaleMain R := by
  classical
  let n := (R.natDegree:ℝ)
  let q := (Fintype.card K:ℝ)
  let r := q^R.natDegree
  have hq : 1 ≤ q := card_gt_one.le
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast hn1
  have hr : 0 ≤ r := by unfold r; positivity
  have hc := bigC_ge
  have h0 : 0 < bigC * (D:ℝ) := by positivity
  have hb : 512*n^3*q*r ≤ η * scaleMain R := by
    apply le_of_mul_le_mul_right _ (show 0 < 24*(bigC*(D:ℝ))^6 by positivity)
    have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ n^3*r by positivity)
    have hv := mul_le_mul_of_nonneg_left (size_main hR hp hd hn) he.le
    have hw : 0 ≤ n^3*r*q*bigC^6*(D:ℝ)^6 := by positivity
    change n^3*r*(13000*q*bigC^6*(D:ℝ)^6) ≤ n^3*r*(η*n) at hu
    change η*(r*n^4) ≤ _ at hv
    linarith
  constructor
  · refine le_trans ?_ hb
    have ht := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn' (n := 3)) hq
    nlinarith [mul_le_mul_of_nonneg_right ht hr]
  · refine le_trans ?_ hb
    rw [pow_succ]
    change 8*(8*(n+1)^3*(r*q)) ≤ _
    have hh := pow_le_pow_left₀ (by positivity) (show n+1 ≤ 2*n by linarith) 3
    linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ r*q)]

lemma absorb_inner (hR : R.Monic) (hp : 0 < phiStar R) {D : ℕ} (hd : 1 ≤ D)
    (hn : R.natDegree ≤ Fintype.card K ^ (8*D)) (hn1 : D ≤ R.natDegree)
    {η : ℝ} (heta : 200000 * bigC ≤ η * D)
    (h : 9 * bigC^2 * (D:ℝ)^4 ≤ R.natDegree) {m : ℕ} (hm : m ≤ R.natDegree)
    (hg : ((R.natDegree:ℝ)-m)*D ≤ 4*R.natDegree) :
    8 * (unitsCount R * bandCost R m) ≤ η * scaleMain R := by
  classical
  obtain ⟨hy,hπ,hl⟩ := density_bounds hR hp hd hn
  have hc := bigC_ge
  have hP := PiF_nonneg R
  have hL := LamF_nonneg R
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hd' : (0:ℝ) < D := by linarith
  have hlam : LamF R * D ≤ PiF R * R.natDegree := by
    apply le_of_mul_le_mul_right _ (show 0 < bigC*(D:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ D*(bigC*(D:ℝ)) by positivity),
      mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg R.natDegree)]
  have hu : bandCost R m * (D:ℝ)^2 ≤ 576 * (PiF R * R.natDegree)^4 :=
    large_band (Nat.cast_le.mpr hn1) (Nat.cast_le.mpr hm) hD hP hL hlam hg
  have ht := scale_lower hR
  rw [show (Fintype.card K : ℝ)^R.natDegree * PiF R * dens R = (phiStar R:ℝ) from
    (phiStar_formula hR).symm] at ht
  have hu' := mul_le_mul (units_bound hR hy) hu
    (by unfold bandCost; positivity) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ bigC * (D:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right heta (mul_nonneg (scale_nonneg R) hd'.le)
  have h3 := mul_nonneg (scale_nonneg R) (show 0 ≤ bigC * (D:ℝ) by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hd' 2)
  linarith

end
end OMA.AY

namespace OMA.AY
open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] {R : K[X]}

theorem estimates_all (K : Type) [Field K] [Fintype K] : Estimates K := by
  classical
  intro η he
  let q := Fintype.card K
  let a := ((extra 64+2:ℕ):ℝ)
  let b := 9 * bigC^2
  let c := 13000 * (q:ℝ) * bigC^6 / η
  have hc := bigC_ge
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc' : 0 < c := by unfold c q; positivity
  obtain ⟨N,hN⟩ := degree_parameter q Fintype.one_lt_card (a+b+c) (200000 * bigC / η)
    (by positivity)
  obtain ⟨M,hM⟩ := diagonal_uniform K η he
  refine ⟨max M N,fun R hR hn hp => ?_⟩
  obtain ⟨D,hD,ht,hlo,hhi,hg⟩ := hN R.natDegree ((le_max_right _ _).trans hn)
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have h1 : (extra 64+2)*D^2 ≤ R.natDegree := by
    have hf : a*(D:ℝ)^2 ≤ R.natDegree :=
      (mul_le_mul (by linarith : a ≤ a+b+c) (pow_le_pow_right₀ hd (by decide : 2 ≤ 6))
        (by positivity) (by positivity)).trans hg
    unfold a at hf
    exact_mod_cast hf
  have h2 : 9*bigC^2*(D:ℝ)^4 ≤ R.natDegree :=
    (mul_le_mul (by linarith : b ≤ a+b+c) (pow_le_pow_right₀ hd (by decide : 4 ≤ 6))
      (by positivity) (by positivity)).trans hg
  have h3 : 13000*(q:ℝ)*bigC^6*(D:ℝ)^6 ≤ η*R.natDegree := by
    have hh := (mul_le_mul_of_nonneg_right (by linarith : c ≤ a+b+c)
      (by positivity : 0 ≤ (D:ℝ)^6)).trans hg
    unfold c at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_comm (R.natDegree:ℝ)] at hh
    exact hh
  have h4 : 200000 * bigC ≤ η * D := by
    rw [mul_comm]
    linarith [(div_le_iff₀ he).mp ht]
  have hdn : D ≤ R.natDegree := by
    have hq : 2 ≤ q := Fintype.one_lt_card
    exact (Nat.lt_two_pow_self (n := D)).le.trans (((Nat.pow_le_pow_left hq D).trans
      (Nat.pow_le_pow_right (by omega) (by omega : D ≤ 4*D))).trans hlo)
  obtain ⟨m,hm,hdm,hoff⟩ := short_choice hR hD hlo hhi h1 (prime_four hR)
  have hgap : (R.natDegree:ℝ) - m ≤ η*R.natDegree/8 := by
    apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ) by linarith)
    have h32 : 32 ≤ η * D := by linarith
    linarith [mul_le_mul_of_nonneg_right h32 (Nat.cast_nonneg R.natDegree)]
  obtain ⟨hs,ho⟩ := absorb_outer hR hp (by omega : 1 ≤ D) hhi (by omega) he h3
  have hi := absorb_inner hR hp (by omega : 1 ≤ D) hhi hdn h4 h2 (by omega : m ≤ R.natDegree) hdm
  refine ⟨m,hm,hM R hR ((le_max_left _ _).trans hn) m (by omega) hgap,hoff.trans hs,?_⟩
  refine (tail_bound_full hR hm).trans ?_
  unfold outerCost
  linarith

end
end OMA.AY

theorem OMA.solution : OMA.R_arxiv_2107_02037_R1.H2 := by
  exact OMA.AY.fourth_of_estimates OMA.AY.estimates_all
