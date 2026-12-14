import OMAStatements.S_mo_162335

open OMA.S_mo_162335

namespace OMA.P_mo_162335

/-! ### Part 1: Induced DGLA structure on any dGBV algebra -/

private lemma d_Δ_eq_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.d (G.Δ a) = -G.Δ (G.d a) :=
  eq_neg_of_add_eq_zero_left (G.d_Δ_anticomm a)

private lemma Δ_d_eq_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.Δ (G.d a) = -G.d (G.Δ a) :=
  eq_neg_of_add_eq_zero_right (G.d_Δ_anticomm a)

private lemma Δ_ε_eq_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.Δ (G.ε a) = -G.ε (G.Δ a) := by
  have h := congrArg Neg.neg (G.ε_Δ a)
  rw [neg_neg] at h
  exact h.symm

private lemma part1_dgbv_dgla
    (R A : Type) [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A) :
    (∀ a b : A, G.d (dgbvBracket G a b) =
      dgbvBracket G (G.d a) b - dgbvBracket G (G.ε a) (G.d b)) ∧
    (∀ a ∈ LinearMap.ker G.Δ, G.d a ∈ LinearMap.ker G.Δ ∧ G.ε a ∈ LinearMap.ker G.Δ) ∧
    (∀ a ∈ LinearMap.ker G.Δ, ∀ b ∈ LinearMap.ker G.Δ,
      dgbvBracket G a b = G.Δ (G.ε a * b) ∧ dgbvBracket G a b ∈ LinearMap.ker G.Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold dgbvBracket
    rw [map_sub, map_sub, d_Δ_eq_neg G, G.d_leibniz, G.d_leibniz, G.d_leibniz,
        G.ε_invol, map_add, d_Δ_eq_neg G, d_Δ_eq_neg G]
    have hεd : G.d (G.ε a) = -G.ε (G.d a) := by
      have h := congrArg Neg.neg (G.ε_d a)
      rw [neg_neg] at h
      exact h.symm
    have hεΔ : G.ε (G.Δ (G.ε a)) = -G.Δ a := by
      rw [G.ε_Δ, G.ε_invol]
    rw [hεd, hεΔ, neg_mul, map_neg, map_neg, neg_mul, mul_neg]
    simp only [sub_eq_add_neg, neg_add, neg_mul, neg_neg, add_assoc, add_left_comm, add_comm]
  · intro a ha
    rw [LinearMap.mem_ker] at ha
    constructor
    · rw [LinearMap.mem_ker, Δ_d_eq_neg G, ha, map_zero, neg_zero]
    · rw [LinearMap.mem_ker, Δ_ε_eq_neg G, ha, map_zero, neg_zero]
  · intro a ha b hb
    rw [LinearMap.mem_ker] at ha hb
    have hεa : G.Δ (G.ε a) = 0 := by rw [Δ_ε_eq_neg G, ha, map_zero, neg_zero]
    have hbr : dgbvBracket G a b = G.Δ (G.ε a * b) := by
      unfold dgbvBracket
      rw [hεa, hb, zero_mul, mul_zero, sub_zero, sub_zero]
    exact ⟨hbr, by rw [LinearMap.mem_ker, hbr, G.Δ_sq]⟩

/-! ### Part 2: Merkulov / Barannikov-Kontsevich dΔ-lemma implies DGLA formality -/

private lemma part2_ddLambda_formality
    (R A : Type) [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A)
    (hDD : SatisfiesDDLambdaLemma G) :
    (∃ H_ι : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyD G,
      ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
        H_ι (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, x.2.1⟩) ∧
    (let q : LinearMap.ker G.Δ →ₗ[R] dgbvCohomologyΔ G :=
        Submodule.mkQ ((LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype);
      (∀ (x : LinearMap.ker G.Δ) (hx : G.d x.1 ∈ LinearMap.ker G.Δ),
        q ⟨G.d x.1, hx⟩ = 0) ∧
      (∀ (x y : LinearMap.ker G.Δ) (hxy : dgbvBracket G x.1 y.1 ∈ LinearMap.ker G.Δ),
        q ⟨dgbvBracket G x.1 y.1, hxy⟩ = 0) ∧
      ∃ H_q : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyΔ G,
        ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
          H_q (Submodule.Quotient.mk x) = q ⟨x.1, x.2.2⟩) := by
  let B_kerΔ : Submodule R ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) :=
    (LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))).comap
      (LinearMap.ker G.d ⊓ LinearMap.ker G.Δ).subtype
  let B_d : Submodule R (LinearMap.ker G.d) :=
    (LinearMap.range G.d).comap (LinearMap.ker G.d).subtype
  let B_Δ : Submodule R (LinearMap.ker G.Δ) :=
    (LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype
  have him_eq : ∀ y : A, y ∈ LinearMap.range (G.d.comp G.Δ) →
      ∃ b : A, G.d (G.Δ b) = y := by
    rintro y ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  constructor
  · -- Left quasi-isomorphism H_ι : H(ker Δ, d) ≃ H(A, d)
    let incl : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) →ₗ[R] LinearMap.ker G.d :=
      Submodule.inclusion inf_le_left
    let f_raw : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) →ₗ[R] dgbvCohomologyD G :=
      (Submodule.mkQ B_d).comp incl
    have hker_le : B_kerΔ ≤ LinearMap.ker f_raw := by
      intro x hx
      rw [LinearMap.mem_ker]
      change Submodule.mkQ B_d ⟨x.1, x.2.1⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rcases hx with ⟨y, hy⟩
      exact ⟨y.1, hy⟩
    let f_ι : dgbvKerΔCohomologyD G →ₗ[R] dgbvCohomologyD G :=
      Submodule.liftQ B_kerΔ f_raw hker_le
    have hbij : Function.Bijective f_ι := by
      constructor
      · -- Injectivity of H_ι
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        rcases Submodule.Quotient.mk_surjective B_kerΔ z with ⟨x, rfl⟩
        rw [LinearMap.mem_ker] at hz
        change Submodule.mkQ B_d ⟨x.1, x.2.1⟩ = 0 at hz
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        have hmem : x.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := ⟨hz, x.2.2⟩
        rw [hDD.1] at hmem
        rcases him_eq x.1 hmem with ⟨b, hb⟩
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨G.Δ b, ?_⟩, hb⟩
        rw [LinearMap.mem_ker, G.Δ_sq]
      · -- Surjectivity of H_ι
        intro w
        rcases Submodule.Quotient.mk_surjective B_d w with ⟨a, rfl⟩
        have hΔa_mem : G.Δ a.1 ∈ LinearMap.ker G.d ⊓ LinearMap.range G.Δ := by
          refine ⟨?_, ⟨a.1, rfl⟩⟩
          change G.d (G.Δ a.1) = 0
          rw [d_Δ_eq_neg G, LinearMap.mem_ker.mp a.2, map_zero, neg_zero]
        rw [hDD.2] at hΔa_mem
        rcases him_eq (G.Δ a.1) hΔa_mem with ⟨b, hb⟩
        let a' : A := a.1 + G.d b
        have ha'_d : a' ∈ LinearMap.ker G.d := by
          rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp a.2, G.d_sq, add_zero]
        have ha'_Δ : a' ∈ LinearMap.ker G.Δ := by
          rw [LinearMap.mem_ker, map_add, Δ_d_eq_neg G, hb, add_neg_cancel]
        refine ⟨Submodule.Quotient.mk ⟨a', ⟨ha'_d, ha'_Δ⟩⟩, ?_⟩
        change Submodule.Quotient.mk ⟨a', ha'_d⟩ = Submodule.Quotient.mk a
        rw [Submodule.Quotient.eq]
        refine ⟨b, ?_⟩
        change G.d b = a.1 + G.d b - a.1
        exact (add_sub_cancel_left a.1 (G.d b)).symm
    exact ⟨LinearEquiv.ofBijective f_ι hbij, fun _ => rfl⟩
  · -- Right strict DGLA quasi-isomorphism q : ker Δ → H(A, Δ)
    let q : LinearMap.ker G.Δ →ₗ[R] dgbvCohomologyΔ G := Submodule.mkQ B_Δ
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hmem : G.d x.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := ⟨⟨x.1, rfl⟩, hx⟩
      rw [hDD.1] at hmem
      rcases him_eq (G.d x.1) hmem with ⟨b, hb⟩
      refine ⟨-G.d b, ?_⟩
      change G.Δ (-G.d b) = G.d x.1
      rw [map_neg, Δ_d_eq_neg G, neg_neg, hb]
    · intro x y _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hbr := ((part1_dgbv_dgla R A G).2.2 x.1 x.2 y.1 y.2).1
      exact ⟨G.ε x.1 * y.1, hbr.symm⟩
    · let inclΔ : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) →ₗ[R] LinearMap.ker G.Δ :=
        Submodule.inclusion inf_le_right
      let g_raw : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) →ₗ[R] dgbvCohomologyΔ G :=
        q.comp inclΔ
      have hker_le : B_kerΔ ≤ LinearMap.ker g_raw := by
        intro x hx
        rw [LinearMap.mem_ker]
        change q ⟨x.1, x.2.2⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rcases hx with ⟨y, hy⟩
        have hmem : x.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := ⟨⟨y.1, hy⟩, x.2.2⟩
        rw [hDD.1] at hmem
        rcases him_eq x.1 hmem with ⟨b, hb⟩
        refine ⟨-G.d b, ?_⟩
        change G.Δ (-G.d b) = x.1
        rw [map_neg, Δ_d_eq_neg G, neg_neg, hb]
      let f_q : dgbvKerΔCohomologyD G →ₗ[R] dgbvCohomologyΔ G :=
        Submodule.liftQ B_kerΔ g_raw hker_le
      have hbij : Function.Bijective f_q := by
        constructor
        · -- Injectivity of H_q
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          rcases Submodule.Quotient.mk_surjective B_kerΔ z with ⟨x, rfl⟩
          rw [LinearMap.mem_ker] at hz
          change q ⟨x.1, x.2.2⟩ = 0 at hz
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
          have hmem : x.1 ∈ LinearMap.ker G.d ⊓ LinearMap.range G.Δ := ⟨x.2.1, hz⟩
          rw [hDD.2] at hmem
          rcases him_eq x.1 hmem with ⟨b, hb⟩
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨⟨G.Δ b, ?_⟩, hb⟩
          rw [LinearMap.mem_ker, G.Δ_sq]
        · -- Surjectivity of H_q
          intro w
          rcases Submodule.Quotient.mk_surjective B_Δ w with ⟨a, rfl⟩
          have hda_mem : G.d a.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := by
            refine ⟨⟨a.1, rfl⟩, ?_⟩
            change G.Δ (G.d a.1) = 0
            rw [Δ_d_eq_neg G, LinearMap.mem_ker.mp a.2, map_zero, neg_zero]
          rw [hDD.1] at hda_mem
          rcases him_eq (G.d a.1) hda_mem with ⟨b, hb⟩
          let a' : A := a.1 - G.Δ b
          have ha'_d : a' ∈ LinearMap.ker G.d := by
            rw [LinearMap.mem_ker, map_sub, hb, sub_self]
          have ha'_Δ : a' ∈ LinearMap.ker G.Δ := by
            rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp a.2, G.Δ_sq, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨a', ⟨ha'_d, ha'_Δ⟩⟩, ?_⟩
          change Submodule.Quotient.mk ⟨a', ha'_Δ⟩ = Submodule.Quotient.mk a
          rw [Submodule.Quotient.eq]
          refine ⟨-b, ?_⟩
          change G.Δ (-b) = a.1 - G.Δ b - a.1
          rw [map_neg, sub_eq_add_neg a.1, add_comm a.1 (-G.Δ b), add_sub_cancel_right]
      exact ⟨LinearEquiv.ofBijective f_q hbij, fun _ => rfl⟩

/-! ### Part 3: Kodaira-Thurston symplectic 4-manifold counterexample -/

private lemma ktDelta_explicit {K : Type*} [CommRing K] (u : Fin 16 → K) (m : Fin 16) :
    ktDelta u m =
      if m.val = 1 then -u ⟨12, by omega⟩
      else if m.val = 3 then u ⟨13, by omega⟩
      else 0 := by
  fin_cases m <;> simp [ktDelta, ktStar, ktD, maskDeg]

private lemma sum_fin16_pair {K : Type*} [AddCommMonoid K] (f : Fin 16 → K)
    (h0 : ∀ a : Fin 16, a.val ≠ 9 → a.val ≠ 6 → f a = 0) :
    (∑ a : Fin 16, f a) = f ⟨9, by omega⟩ + f ⟨6, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨9, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 16)))]
  · rw [Finset.sum_pair (by decide)]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact h0 a (fun h => ha.1 (Fin.ext h)) (fun h => ha.2 (Fin.ext h))

private lemma ktWedge_omega_omega_top {K : Type*} [CommRing K] :
    ktWedge (ktOmega K) (ktOmega K) ⟨15, by omega⟩ = (2 : K) := by
  unfold ktWedge
  rw [sum_fin16_pair]
  · rw [sum_fin16_pair, sum_fin16_pair]
    · simp [ktOmega, ktWedgeSign, one_add_one_eq_two]
    · intro b h9 h6; simp [ktOmega, h9, h6]
    · intro b h9 h6; simp [ktOmega, h9, h6]
  · intro a h9 h6
    apply Finset.sum_eq_zero
    intro b _
    simp [ktOmega, h9, h6]

private lemma ktWedge_omega_e2 {K : Type*} [CommRing K] :
    ktWedge (ktOmega K) (ktBasis K ⟨2, by omega⟩) =
      ktD (fun m => -ktBasis K ⟨12, by omega⟩ m) := by
  ext m
  unfold ktWedge
  have hinner : ∀ a : Fin 16,
      (∑ b : Fin 16, if (a.val ||| b.val) = m.val then
        (ktWedgeSign a b : K) * ktOmega K a * ktBasis K ⟨2, by omega⟩ b else 0) =
      if (a.val ||| 2) = m.val then (ktWedgeSign a ⟨2, by omega⟩ : K) * ktOmega K a else 0 := by
    intro a
    rw [Finset.sum_eq_single (2 : Fin 16)]
    · simp [ktBasis]
    · intro b _ hb
      simp [ktBasis, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [sum_fin16_pair]
  · fin_cases m <;> simp [ktD, ktBasis, ktOmega, ktWedgeSign]
  · intro a h9 h6
    simp [ktOmega, h9, h6]

private lemma part3_kodaira_thurston (K : Type) [CommRing K] (h2 : (2 : K) ≠ 0) :
    (∀ u : Fin 16 → K, ktD (ktD u) = 0 ∧ ktStar (ktStar u) = u ∧
      ktDelta (ktDelta u) = 0 ∧ ktD (ktDelta u) + ktDelta (ktD u) = 0 ∧
      ktD (ktDelta u) = 0) ∧
    (ktD (ktOmega K) = 0 ∧ ktWedge (ktOmega K) (ktOmega K) ≠ 0) ∧
    (ktD (ktBasis K ⟨2, by omega⟩) = 0 ∧
      (∀ u : Fin 16 → K, ktD u ≠ ktBasis K ⟨2, by omega⟩) ∧
      ktWedge (ktOmega K) (ktBasis K ⟨2, by omega⟩) =
        ktD (fun m => -ktBasis K ⟨12, by omega⟩ m)) ∧
    (ktBasis K ⟨3, by omega⟩ ≠ 0 ∧
      ktBasis K ⟨3, by omega⟩ = ktD (ktBasis K ⟨4, by omega⟩) ∧
      ktBasis K ⟨3, by omega⟩ = ktDelta (ktBasis K ⟨13, by omega⟩) ∧
      ktDelta (ktBasis K ⟨3, by omega⟩) = 0 ∧
      ∀ u : Fin 16 → K, ktD (ktDelta u) ≠ ktBasis K ⟨3, by omega⟩) := by
  have h10 : (1 : K) ≠ 0 := by
    intro h1
    apply h2
    rw [← one_add_one_eq_two, h1, add_zero]
  have hd_delta_zero : ∀ u : Fin 16 → K, ktD (ktDelta u) = 0 := by
    intro u; ext m
    fin_cases m <;> simp [ktD, ktDelta_explicit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨?_, ?_, ?_, ?_, hd_delta_zero u⟩
    · ext m; fin_cases m <;> simp [ktD]
    · ext m; fin_cases m <;> simp [ktStar]
    · ext m; fin_cases m <;> simp [ktDelta_explicit]
    · ext m; fin_cases m <;> simp [ktD, ktDelta_explicit]
  · refine ⟨?_, ?_⟩
    · ext m; fin_cases m <;> simp [ktD, ktOmega]
    · intro h0
      have h15 := congrArg (fun f : Fin 16 → K => f ⟨15, by omega⟩) h0
      rw [ktWedge_omega_omega_top] at h15
      exact h2 h15
  · refine ⟨?_, ?_, ktWedge_omega_e2⟩
    · ext m; fin_cases m <;> simp [ktD, ktBasis]
    · intro u hu
      have hval := congrArg (fun f : Fin 16 → K => f ⟨2, by omega⟩) hu
      simp [ktD, ktBasis] at hval
      exact h10 hval.symm
  · have he3_ne : ktBasis K ⟨3, by omega⟩ ≠ 0 := by
      intro h0
      have hval := congrArg (fun f : Fin 16 → K => f ⟨3, by omega⟩) h0
      simp [ktBasis] at hval
      exact h10 hval
    refine ⟨he3_ne, ?_, ?_, ?_, ?_⟩
    · ext m; fin_cases m <;> simp [ktD, ktBasis]
    · ext m; fin_cases m <;> simp [ktDelta_explicit, ktBasis]
    · ext m; fin_cases m <;> simp [ktDelta_explicit, ktBasis]
    · intro u hu
      rw [hd_delta_zero u] at hu
      exact he3_ne hu.symm

end OMA.P_mo_162335

theorem OMA.solution : type_of% @OMA.S_mo_162335.main :=
  ⟨fun R A _ _ _ G => OMA.P_mo_162335.part1_dgbv_dgla R A G,
   fun R A _ _ _ G hDD => OMA.P_mo_162335.part2_ddLambda_formality R A G hDD,
   fun K _ h2 => OMA.P_mo_162335.part3_kodaira_thurston K h2⟩
