import OMAStatements.S_mo_368351

namespace OMA.P_mo_368351

open OMA.S_mo_368351

/-! ## Helpers for Associated Graded Pieces -/

private theorem gr_mk_eq_zero_iff {A : Type} [CommRing A] (FA : DescFiltration A) (n : ℕ)
    (a : A) (ha : a ∈ FA.F n) :
    (QuotientAddGroup.mk (s := (FA.F (n + 1)).toAddSubgroup.comap (FA.F n).toAddSubgroup.subtype)
      ⟨a, ha⟩ : grPiece FA n) = 0 ↔ a ∈ FA.F (n + 1) := by
  exact QuotientAddGroup.eq_zero_iff _

private theorem gr_mk_eq_mk_iff {A : Type} [CommRing A] (FA : DescFiltration A) (n : ℕ)
    (a b : A) (ha : a ∈ FA.F n) (hb : b ∈ FA.F n) :
    (QuotientAddGroup.mk (s := (FA.F (n + 1)).toAddSubgroup.comap (FA.F n).toAddSubgroup.subtype)
      ⟨a, ha⟩ : grPiece FA n) =
    QuotientAddGroup.mk ⟨b, hb⟩ ↔ a - b ∈ FA.F (n + 1) := by
  rw [QuotientAddGroup.eq]
  change -a + b ∈ FA.F (n + 1) ↔ a - b ∈ FA.F (n + 1)
  have hneg : -(-a + b) = a - b := by ring
  constructor
  · intro h
    rw [← hneg]
    exact (FA.F (n + 1)).neg_mem h
  · intro h
    have h1 := (FA.F (n + 1)).neg_mem h
    have h2 : -(a - b) = -a + b := by ring
    rwa [h2] at h1

/-! ## Part 1: Strict Filtered Isomorphism Implies Associated Graded Isomorphism -/

private theorem part1_proof : part1_strict_iso_implies_gr_iso := by
  intro A B _ _ FA FB f hf hstrict hbij n
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    refine QuotientAddGroup.induction_on q ?_ hq
    rintro ⟨a, ha⟩ hqa
    change (QuotientAddGroup.mk ⟨f a, hf n a ha⟩ : grPiece FB n) = 0 at hqa
    rw [gr_mk_eq_zero_iff] at hqa
    rcases hstrict (n + 1) a hqa with ⟨a', ha', hfa⟩
    have haeq : a' = a := hbij.1 hfa
    subst haeq
    exact (gr_mk_eq_zero_iff FA n a' ha).mpr ha'
  · intro q
    refine QuotientAddGroup.induction_on q ?_
    rintro ⟨b, hb⟩
    rcases hbij.2 b with ⟨a, rfl⟩
    rcases hstrict n a hb with ⟨a', ha', hfa⟩
    refine ⟨QuotientAddGroup.mk ⟨a', ha'⟩, ?_⟩
    change (QuotientAddGroup.mk ⟨f a', hf n a' ha'⟩ : grPiece FB n) =
      QuotientAddGroup.mk ⟨f a, hb⟩
    rw [gr_mk_eq_mk_iff, hfa, sub_self]
    exact (FB.F (n + 1)).zero_mem

/-! ## Part 2: Separated + Injective gr(f) Implies f Injective and Strict -/

private theorem mem_of_map_mem_of_gr_inj {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f)
    (hgr : ∀ n : ℕ, Function.Injective (grMap FA FB f hf n)) :
    ∀ (n : ℕ) (a : A), f a ∈ FB.F n → a ∈ FA.F n := by
  intro n
  induction n with
  | zero =>
    intro a _
    rw [FA.top_zero]
    trivial
  | succ k ih =>
    intro a hfa
    have ha : a ∈ FA.F k := ih a (FB.antitone k hfa)
    have hq0 : grMap FA FB f hf k (QuotientAddGroup.mk ⟨a, ha⟩) = 0 := by
      change (QuotientAddGroup.mk ⟨f a, hf k a ha⟩ : grPiece FB k) = 0
      exact (gr_mk_eq_zero_iff FB k (f a) (hf k a ha)).mpr hfa
    have h0 : (QuotientAddGroup.mk ⟨a, ha⟩ : grPiece FA k) = 0 := by
      apply hgr k
      rw [hq0, map_zero]
    exact (gr_mk_eq_zero_iff FA k a ha).mp h0

private theorem part2_proof : part2_gr_inj_implies_inj_and_strict := by
  intro A B _ _ FA FB f hf hsep hgr
  have hmem := mem_of_map_mem_of_gr_inj FA FB f hf hgr
  refine ⟨?_, fun n a hfa => ⟨a, hmem n a hfa, rfl⟩⟩
  rw [injective_iff_map_eq_zero]
  intro a hfa
  apply hsep a
  intro n
  apply hmem n a
  rw [hfa]
  exact (FB.F n).zero_mem

/-! ## Part 3: Complete Domain + Separated Codomain + Surjective gr(f) Implies f Surjective -/

private theorem exists_lift_step {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f)
    (hgr : ∀ n : ℕ, Function.Surjective (grMap FA FB f hf n))
    (n : ℕ) (r : B) (hr : r ∈ FB.F n) :
    ∃ d : A, d ∈ FA.F n ∧ r - f d ∈ FB.F (n + 1) := by
  rcases hgr n (QuotientAddGroup.mk ⟨r, hr⟩) with ⟨q, hq⟩
  obtain ⟨⟨d, hd⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  change (QuotientAddGroup.mk ⟨f d, hf n d hd⟩ : grPiece FB n) =
    QuotientAddGroup.mk ⟨r, hr⟩ at hq
  rw [gr_mk_eq_mk_iff] at hq
  refine ⟨d, hd, ?_⟩
  have hneg := (FB.F (n + 1)).neg_mem hq
  have heq : -(f d - r) = r - f d := by ring
  rwa [heq] at hneg

private noncomputable def approxSeq {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f)
    (hgr : ∀ n : ℕ, Function.Surjective (grMap FA FB f hf n))
    (b : B) : ∀ n : ℕ, { a : A // b - f a ∈ FB.F n }
  | 0 => ⟨0, by rw [FB.top_zero]; trivial⟩
  | n + 1 =>
    let cur := approxSeq FA FB f hf hgr b n
    let hstep := exists_lift_step FA FB f hf hgr n (b - f cur.1) cur.2
    let d := Classical.choose hstep
    let hd := Classical.choose_spec hstep
    ⟨cur.1 + d, by
      have hsub : b - f (cur.1 + d) = (b - f cur.1) - f d := by
        rw [map_add]
        ring
      rw [hsub]
      exact hd.2⟩

private theorem part3_proof : part3_complete_gr_surj_implies_surj := by
  intro A B _ _ FA FB f hf hcomp hsep hgr b
  let u : ℕ → A := fun n => (approxSeq FA FB f hf hgr b n).1
  have hcauchy : ∀ n : ℕ, u (n + 1) - u n ∈ FA.F n := by
    intro n
    dsimp only [u, approxSeq]
    set cur := approxSeq FA FB f hf hgr b n
    set hstep := exists_lift_step FA FB f hf hgr n (b - f cur.1) cur.2
    have hdiff : cur.1 + Classical.choose hstep - cur.1 = Classical.choose hstep := by ring
    rw [hdiff]
    exact (Classical.choose_spec hstep).1
  rcases hcomp u hcauchy with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hzero : b - f a = 0 := by
    apply hsep
    intro n
    have h1 : b - f (u n) ∈ FB.F n := (approxSeq FA FB f hf hgr b n).2
    have h2 : f (a - u n) ∈ FB.F n := hf n (a - u n) (ha n)
    have h3 : b - f a = (b - f (u n)) - f (a - u n) := by
      rw [map_sub]
      ring
    rw [h3]
    exact (FB.F n).sub_mem h1 h2
  exact (sub_eq_zero.mp hzero).symm

/-! ## Part 4: Concrete Non-Complete Counterexample `ℤ[X] →+* ℤ⟦X⟧` -/

private theorem part4_proof : part4_polynomial_power_series_obstruction := by
  let ι : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom (R := ℤ)
  have hf : IsFilteredHom polyXAdicFiltration powerSeriesXAdicFiltration ι := by
    intro n p hp k hk
    change PowerSeries.coeff k (p : PowerSeries ℤ) = 0
    rw [Polynomial.coeff_coe]
    exact hp k hk
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply Polynomial.ext
    intro k
    exact hp (k + 1) k (Nat.lt_succ_self k)
  · intro s hs
    apply PowerSeries.ext
    intro k
    exact hs (k + 1) k (Nat.lt_succ_self k)
  · intro n
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      refine QuotientAddGroup.induction_on q ?_ hq
      rintro ⟨p, hp⟩ hqp
      change (QuotientAddGroup.mk ⟨ι p, hf n p hp⟩ : grPiece powerSeriesXAdicFiltration n) = 0 at hqp
      rw [gr_mk_eq_zero_iff] at hqp
      rw [gr_mk_eq_zero_iff]
      intro k hk
      have hck := hqp k hk
      change PowerSeries.coeff k (p : PowerSeries ℤ) = 0 at hck
      rwa [Polynomial.coeff_coe] at hck
    · intro q
      refine QuotientAddGroup.induction_on q ?_
      rintro ⟨s, hs⟩
      let p : Polynomial ℤ := Polynomial.monomial n (PowerSeries.coeff n s)
      have hp : p ∈ polyXAdicFiltration.F n := by
        intro k hk
        exact Polynomial.coeff_monomial_of_ne _ (Nat.ne_of_lt hk)
      refine ⟨QuotientAddGroup.mk ⟨p, hp⟩, ?_⟩
      change (QuotientAddGroup.mk ⟨ι p, hf n p hp⟩ : grPiece powerSeriesXAdicFiltration n) =
        QuotientAddGroup.mk ⟨s, hs⟩
      rw [gr_mk_eq_mk_iff]
      intro k hk
      change PowerSeries.coeff k ((p : PowerSeries ℤ) - s) = 0
      rw [map_sub, Polynomial.coeff_coe]
      by_cases hkn : k < n
      · rw [Polynomial.coeff_monomial_of_ne _ (Nat.ne_of_lt hkn), hs k hkn, sub_self]
      · have hkeq : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hkn)
        subst hkeq
        rw [Polynomial.coeff_monomial_same, sub_self]
  · intro hsurj
    let s : PowerSeries ℤ := PowerSeries.mk (fun _ : ℕ => (1 : ℤ))
    rcases hsurj s with ⟨p, hp⟩
    have hc := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    change PowerSeries.coeff (p.natDegree + 1) (p : PowerSeries ℤ) =
      PowerSeries.coeff (p.natDegree + 1) s at hc
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)] at hc
    omega

end OMA.P_mo_368351

theorem OMA.solution : type_of% @OMA.S_mo_368351.main :=
  ⟨OMA.P_mo_368351.part1_proof,
   OMA.P_mo_368351.part2_proof,
   OMA.P_mo_368351.part3_proof,
   OMA.P_mo_368351.part4_proof⟩
