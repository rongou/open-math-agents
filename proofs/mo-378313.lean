import OMAStatements.S_mo_378313

namespace OMA.P_mo_378313

open OMA.S_mo_378313

/-! ### Section 1: Zariski Open Sets and the Gluing Equivalence Relation -/

private theorem isZariskiOpen_univ {R : Type*} [CommRing R] :
    IsZariskiOpen (Set.univ : Set (PrimeSpec R)) := by
  intro P _
  refine ⟨1, ?_, fun _ _ => Set.mem_univ _⟩
  exact P.2.one_notMem

private theorem isZariskiOpen_distOpen {R : Type*} [CommRing R] (s : R) :
    IsZariskiOpen (distOpen s) := by
  intro P hP
  exact ⟨s, hP, fun _ h => h⟩

private theorem isZariskiOpen_inter {R : Type*} [CommRing R] {S₁ S₂ : Set (PrimeSpec R)}
    (h₁ : IsZariskiOpen S₁) (h₂ : IsZariskiOpen S₂) : IsZariskiOpen (S₁ ∩ S₂) := by
  intro P ⟨hP₁, hP₂⟩
  rcases h₁ P hP₁ with ⟨s₁, hs₁, hsub₁⟩
  rcases h₂ P hP₂ with ⟨s₂, hs₂, hsub₂⟩
  refine ⟨s₁ * s₂, ?_, ?_⟩
  · intro hmul
    rcases P.2.mem_or_mem hmul with h | h
    · exact hs₁ h
    · exact hs₂ h
  · intro Q hQ
    refine ⟨hsub₁ (fun h => hQ (Q.1.mul_mem_right s₂ h)),
            hsub₂ (fun h => hQ (Q.1.mul_mem_left s₁ h))⟩

private theorem isZariskiOpen_union {R : Type*} [CommRing R] {S₁ S₂ : Set (PrimeSpec R)}
    (h₁ : IsZariskiOpen S₁) (h₂ : IsZariskiOpen S₂) : IsZariskiOpen (S₁ ∪ S₂) := by
  intro P hP
  rcases hP with hP₁ | hP₂
  · rcases h₁ P hP₁ with ⟨s, hs, hsub⟩
    exact ⟨s, hs, fun Q hQ => Or.inl (hsub hQ)⟩
  · rcases h₂ P hP₂ with ⟨s, hs, hsub⟩
    exact ⟨s, hs, fun Q hQ => Or.inr (hsub hQ)⟩

private theorem isZariskiOpen_closed_under_gen {R : Type*} [CommRing R]
    {S : Set (PrimeSpec R)} (hS : IsZariskiOpen S) {P Q : PrimeSpec R}
    (hle : P.1 ≤ Q.1) (hQ : Q ∈ S) : P ∈ S := by
  rcases hS Q hQ with ⟨s, hs, hsub⟩
  exact hsub (fun h => hs (hle h))

private theorem specMap_mono {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {P Q : PrimeSpec S} (hle : P.1 ≤ Q.1) : (specMap φ P).1 ≤ (specMap φ Q).1 := by
  intro x hx
  exact hle hx

private theorem gluingRel_equiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) :
    Equivalence (GluingRel D O) where
  refl x := by cases x <;> rfl
  symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    · exact hxy.trans hyz
    · subst hxy; exact hyz
    · rcases hxy with ⟨r₁, _, hα₁, hβ₁⟩
      rcases hyz with ⟨r₂, _, hα₂, hβ₂⟩
      have hr : r₁ = r₂ := D.β_open.1 (hβ₁.trans hβ₂.symm)
      subst hr
      exact hα₁.symm.trans hα₂
    · rcases hxy with ⟨r₁, hr₁, hα₁, hβ₁⟩
      subst hyz
      exact ⟨r₁, hr₁, hα₁, hβ₁⟩
    · subst hyz
      exact hxy
    · rcases hxy with ⟨r₁, _, hα₁, hβ₁⟩
      rcases hyz with ⟨r₂, _, hα₂, hβ₂⟩
      have hr : r₁ = r₂ := D.α_open.1 (hα₁.trans hα₂.symm)
      subst hr
      exact hβ₁.symm.trans hβ₂
    · subst hxy; exact hyz
    · exact hxy.trans hyz

private theorem quot_mk_eq_iff {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C))
    (x y : PrimeSpec A ⊕ PrimeSpec B) :
    Quot.mk (GluingRel D O) x = Quot.mk (GluingRel D O) y ↔ GluingRel D O x y := by
  let s : Setoid (PrimeSpec A ⊕ PrimeSpec B) := ⟨GluingRel D O, gluingRel_equiv D O⟩
  constructor
  · intro h
    exact @Quotient.exact _ s x y h
  · exact Quot.sound

private theorem glueInl_eq_glueInl {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p₁ p₂ : PrimeSpec A) :
    glueInl D O p₁ = glueInl D O p₂ ↔ p₁ = p₂ :=
  quot_mk_eq_iff D O (Sum.inl p₁) (Sum.inl p₂)

private theorem glueInr_eq_glueInr {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (q₁ q₂ : PrimeSpec B) :
    glueInr D O q₁ = glueInr D O q₂ ↔ q₁ = q₂ :=
  quot_mk_eq_iff D O (Sum.inr q₁) (Sum.inr q₂)

private theorem glueInl_eq_glueInr {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p : PrimeSpec A) (q : PrimeSpec B) :
    glueInl D O p = glueInr D O q ↔ ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q :=
  quot_mk_eq_iff D O (Sum.inl p) (Sum.inr q)

/-! ### Section 2: Part 1 — General Gluing Along $W_f$ vs $W$ -/

private theorem part1_gluing {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (f : C) :
    IsGluedContinuous D (distOpen f) Set.univ (glueProj D f) ∧
    Function.Surjective (glueProj D f) ∧
    (∀ x : GluedSpace D Set.univ,
      (¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ glueInl D Set.univ (specMap D.α r) = x) →
      ∃! y : GluedSpace D (distOpen f), glueProj D f y = x) ∧
    (∀ r : PrimeSpec C, f ∈ r.1 →
      glueInl D (distOpen f) (specMap D.α r) ≠ glueInr D (distOpen f) (specMap D.β r) ∧
      ∀ y : GluedSpace D (distOpen f),
        glueProj D f y = glueInl D Set.univ (specMap D.α r) ↔
          (y = glueInl D (distOpen f) (specMap D.α r) ∨
           y = glueInr D (distOpen f) (specMap D.β r))) ∧
    (∀ P Q : PrimeSpec C, f ∈ P.1 → Q ∈ distOpen f → Q.1 ≤ P.1 →
      ∀ O₁ O₂ : Set (GluedSpace D (distOpen f)),
        IsGluedOpen D (distOpen f) O₁ →
        IsGluedOpen D (distOpen f) O₂ →
        glueInl D (distOpen f) (specMap D.α P) ∈ O₁ →
        glueInr D (distOpen f) (specMap D.β P) ∈ O₂ →
        (O₁ ∩ O₂).Nonempty) ∧
    (IsZariskiOpen { p : PrimeSpec A | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p } →
      ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
        IsGluedContinuous D Set.univ (distOpen f) s ∧
        (∀ x, glueProj D f (s x) = x) ∧
        (∀ r : PrimeSpec C, f ∈ r.1 →
          s (glueInl D Set.univ (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r))) ∧
    (IsZariskiOpen { q : PrimeSpec B | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q } →
      ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
        IsGluedContinuous D Set.univ (distOpen f) s ∧
        (∀ x, glueProj D f (s x) = x) ∧
        (∀ r : PrimeSpec C, f ∈ r.1 →
          s (glueInl D Set.univ (specMap D.α r)) = glueInl D (distOpen f) (specMap D.α r))) ∧
    (∀ r : PrimeSpec C, ∀ pU : PrimeSpec A, ∀ pV : PrimeSpec B,
      f ∈ r.1 →
      (∀ r' : PrimeSpec C, specMap D.α r' ≠ pU) →
      (∀ r' : PrimeSpec C, specMap D.β r' ≠ pV) →
      (specMap D.α r).1 ≤ pU.1 →
      (specMap D.β r).1 ≤ pV.1 →
      ¬ ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
        IsGluedContinuous D Set.univ (distOpen f) s ∧
        (∀ x, glueProj D f (s x) = x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a-i) continuity of glueProj
    intro S hS
    exact hS
  · -- (1a-ii) surjectivity of glueProj
    intro x
    refine Quot.inductionOn x (fun s => ⟨Quot.mk (GluingRel D (distOpen f)) s, rfl⟩)
  · -- (1a-iii) singleton fibers outside V_W(f)
    intro x hx
    refine Quot.inductionOn x (fun s => ?_) hx
    intro hx
    cases s with
    | inl p =>
      refine ⟨glueInl D (distOpen f) p, rfl, ?_⟩
      intro y hy
      refine Quot.inductionOn y (fun t => ?_) hy
      intro hy
      cases t with
      | inl p' =>
        have hp : p' = p := (glueInl_eq_glueInl D Set.univ p' p).mp hy
        subst hp; rfl
      | inr q' =>
        have hrel := (glueInl_eq_glueInr D Set.univ p q').mp hy.symm
        rcases hrel with ⟨r, _, hα, hβ⟩
        have hf : f ∉ r.1 := fun hf => hx ⟨r, hf, by rw [hα]; rfl⟩
        exact ((glueInl_eq_glueInr D (distOpen f) p q').mpr ⟨r, hf, hα, hβ⟩).symm
    | inr q =>
      refine ⟨glueInr D (distOpen f) q, rfl, ?_⟩
      intro y hy
      refine Quot.inductionOn y (fun t => ?_) hy
      intro hy
      cases t with
      | inl p' =>
        have hrel := (glueInl_eq_glueInr D Set.univ p' q).mp hy
        rcases hrel with ⟨r, _, hα, hβ⟩
        have hf : f ∉ r.1 := fun hf => by
          apply hx
          refine ⟨r, hf, ?_⟩
          exact (glueInl_eq_glueInr D Set.univ (specMap D.α r) q).mpr ⟨r, Set.mem_univ r, rfl, hβ⟩
        exact (glueInl_eq_glueInr D (distOpen f) p' q).mpr ⟨r, hf, hα, hβ⟩
      | inr q' =>
        have hq : q' = q := (glueInr_eq_glueInr D Set.univ q' q).mp hy
        subst hq; rfl
  · -- (1a-iv) cardinality-2 fibers on V_W(f)
    intro r hf
    constructor
    · intro heq
      rcases (glueInl_eq_glueInr D (distOpen f) (specMap D.α r) (specMap D.β r)).mp heq with
        ⟨r', hr', hα, _⟩
      have hrr : r' = r := D.α_open.1 hα
      subst hrr
      exact hr' hf
    · intro y
      constructor
      · intro hy
        refine Quot.inductionOn y (fun t => ?_) hy
        intro hy
        cases t with
        | inl p =>
          left
          have hp : p = specMap D.α r := (glueInl_eq_glueInl D Set.univ p (specMap D.α r)).mp hy
          subst hp; rfl
        | inr q =>
          right
          rcases (glueInl_eq_glueInr D Set.univ (specMap D.α r) q).mp hy.symm with
            ⟨r', _, hα, hβ⟩
          have hrr : r' = r := D.α_open.1 hα
          subst hrr; subst hβ; rfl
      · rintro (rfl | rfl)
        · rfl
        · exact ((glueInl_eq_glueInr D Set.univ (specMap D.α r) (specMap D.β r)).mpr
            ⟨r, Set.mem_univ r, rfl, rfl⟩).symm
  · -- (1b) non-separatedness
    intro P Q _ hQ hQP O₁ O₂ hO₁ hO₂ hP₁ hP₂
    have h1 : glueInl D (distOpen f) (specMap D.α Q) ∈ O₁ :=
      isZariskiOpen_closed_under_gen hO₁.1 (specMap_mono D.α hQP) hP₁
    have h2 : glueInr D (distOpen f) (specMap D.β Q) ∈ O₂ :=
      isZariskiOpen_closed_under_gen hO₂.2 (specMap_mono D.β hQP) hP₂
    have heq : glueInl D (distOpen f) (specMap D.α Q) = glueInr D (distOpen f) (specMap D.β Q) :=
      (glueInl_eq_glueInr D (distOpen f) (specMap D.α Q) (specMap D.β Q)).mpr ⟨Q, hQ, rfl, rfl⟩
    exact ⟨glueInl D (distOpen f) (specMap D.α Q), h1, heq ▸ h2⟩
  · -- (1c-i) section s_V when U^f is open in Spec(A)
    classical
    intro hUf
    let Uf : Set (PrimeSpec A) :=
      { p : PrimeSpec A | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p }
    let sRaw : PrimeSpec A ⊕ PrimeSpec B → GluedSpace D (distOpen f)
      | Sum.inl p =>
          if h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p then
            glueInr D (distOpen f) (specMap D.β (Classical.choose h))
          else
            glueInl D (distOpen f) p
      | Sum.inr q => glueInr D (distOpen f) q
    have hsRaw_eq : ∀ x y, GluingRel D Set.univ x y → sRaw x = sRaw y := by
      intro x y hxy
      rcases x with p | q <;> rcases y with p' | q'
      · subst hxy; rfl
      · rcases hxy with ⟨r, _, hα, hβ⟩
        dsimp only [sRaw]
        by_cases h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.α r' = p
        · rw [dif_pos h]
          have hr : Classical.choose h = r := D.α_open.1 ((Classical.choose_spec h).2.trans hα.symm)
          rw [hr, hβ]
        · rw [dif_neg h]
          have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hα⟩
          exact (glueInl_eq_glueInr D (distOpen f) p q').mpr ⟨r, hf, hα, hβ⟩
      · rcases hxy with ⟨r, _, hα, hβ⟩
        dsimp only [sRaw]
        by_cases h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.α r' = p'
        · rw [dif_pos h]
          have hr : Classical.choose h = r := D.α_open.1 ((Classical.choose_spec h).2.trans hα.symm)
          rw [hr, hβ]
        · rw [dif_neg h]
          have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hα⟩
          exact ((glueInl_eq_glueInr D (distOpen f) p' q).mpr ⟨r, hf, hα, hβ⟩).symm
      · subst hxy; rfl
    let s : GluedSpace D Set.univ → GluedSpace D (distOpen f) := Quot.lift sRaw hsRaw_eq
    refine ⟨s, ?_, ?_, ?_⟩
    · intro S hS
      constructor
      · have hpre : glueInl D Set.univ ⁻¹' (s ⁻¹' S) =
            ((glueInl D (distOpen f) ⁻¹' S) ∩ Uf) ∪
            (specMap D.α '' (specMap D.β ⁻¹' (glueInr D (distOpen f) ⁻¹' S))) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Uf]
          change sRaw (Sum.inl p) ∈ S ↔ _
          dsimp only [sRaw]
          by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p
          · rw [dif_pos h]
            have hspec := Classical.choose_spec h
            constructor
            · intro hmem
              right
              exact ⟨Classical.choose h, hmem, hspec.2⟩
            · rintro (⟨_, hnot⟩ | ⟨r, hr, hα⟩)
              · exact absurd h hnot
              · have hreq : Classical.choose h = r := D.α_open.1 (hspec.2.trans hα.symm)
                rw [hreq]
                exact hr
          · rw [dif_neg h]
            constructor
            · intro hmem
              left
              exact ⟨hmem, h⟩
            · rintro (⟨hmem, _⟩ | ⟨r, hr, hα⟩)
              · exact hmem
              · have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hα⟩
                have heq : glueInl D (distOpen f) p = glueInr D (distOpen f) (specMap D.β r) :=
                  (glueInl_eq_glueInr D (distOpen f) p (specMap D.β r)).mpr ⟨r, hf, hα, rfl⟩
                rw [heq]
                exact hr
        rw [hpre]
        exact isZariskiOpen_union (isZariskiOpen_inter hS.1 hUf)
          (D.α_open.2.1 _ (D.β_open.2.2 _ hS.2))
      · exact hS.2
    · intro x
      refine Quot.inductionOn x (fun t => ?_)
      cases t with
      | inl p =>
        change glueProj D f (sRaw (Sum.inl p)) = glueInl D Set.univ p
        dsimp only [sRaw]
        by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p
        · rw [dif_pos h]
          exact ((glueInl_eq_glueInr D Set.univ p (specMap D.β (Classical.choose h))).mpr
            ⟨Classical.choose h, Set.mem_univ _, (Classical.choose_spec h).2, rfl⟩).symm
        · rw [dif_neg h]; rfl
      | inr q => rfl
    · intro r hf
      change sRaw (Sum.inl (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r)
      dsimp only [sRaw]
      have h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.α r' = specMap D.α r := ⟨r, hf, rfl⟩
      rw [dif_pos h]
      have hreq : Classical.choose h = r := D.α_open.1 (Classical.choose_spec h).2
      rw [hreq]
  · -- (1c-ii) section s_U when V^f is open in Spec(B)
    classical
    intro hVf
    let Vf : Set (PrimeSpec B) :=
      { q : PrimeSpec B | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q }
    let sRaw : PrimeSpec A ⊕ PrimeSpec B → GluedSpace D (distOpen f)
      | Sum.inl p => glueInl D (distOpen f) p
      | Sum.inr q =>
          if h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q then
            glueInl D (distOpen f) (specMap D.α (Classical.choose h))
          else
            glueInr D (distOpen f) q
    have hsRaw_eq : ∀ x y, GluingRel D Set.univ x y → sRaw x = sRaw y := by
      intro x y hxy
      rcases x with p | q <;> rcases y with p' | q'
      · subst hxy; rfl
      · rcases hxy with ⟨r, _, hα, hβ⟩
        dsimp only [sRaw]
        by_cases h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.β r' = q'
        · rw [dif_pos h]
          have hr : Classical.choose h = r := D.β_open.1 ((Classical.choose_spec h).2.trans hβ.symm)
          rw [hr, hα]
        · rw [dif_neg h]
          have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hβ⟩
          exact (glueInl_eq_glueInr D (distOpen f) p q').mpr ⟨r, hf, hα, hβ⟩
      · rcases hxy with ⟨r, _, hα, hβ⟩
        dsimp only [sRaw]
        by_cases h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.β r' = q
        · rw [dif_pos h]
          have hr : Classical.choose h = r := D.β_open.1 ((Classical.choose_spec h).2.trans hβ.symm)
          rw [hr, hα]
        · rw [dif_neg h]
          have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hβ⟩
          exact ((glueInl_eq_glueInr D (distOpen f) p' q).mpr ⟨r, hf, hα, hβ⟩).symm
      · subst hxy; rfl
    let s : GluedSpace D Set.univ → GluedSpace D (distOpen f) := Quot.lift sRaw hsRaw_eq
    refine ⟨s, ?_, ?_, ?_⟩
    · intro S hS
      constructor
      · exact hS.1
      · have hpre : glueInr D Set.univ ⁻¹' (s ⁻¹' S) =
            ((glueInr D (distOpen f) ⁻¹' S) ∩ Vf) ∪
            (specMap D.β '' (specMap D.α ⁻¹' (glueInl D (distOpen f) ⁻¹' S))) := by
          ext q
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Vf]
          change sRaw (Sum.inr q) ∈ S ↔ _
          dsimp only [sRaw]
          by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q
          · rw [dif_pos h]
            have hspec := Classical.choose_spec h
            constructor
            · intro hmem
              right
              exact ⟨Classical.choose h, hmem, hspec.2⟩
            · rintro (⟨_, hnot⟩ | ⟨r, hr, hβ⟩)
              · exact absurd h hnot
              · have hreq : Classical.choose h = r := D.β_open.1 (hspec.2.trans hβ.symm)
                rw [hreq]
                exact hr
          · rw [dif_neg h]
            constructor
            · intro hmem
              left
              exact ⟨hmem, h⟩
            · rintro (⟨hmem, _⟩ | ⟨r, hr, hβ⟩)
              · exact hmem
              · have hf : f ∉ r.1 := fun hf => h ⟨r, hf, hβ⟩
                have heq : glueInr D (distOpen f) q = glueInl D (distOpen f) (specMap D.α r) :=
                  ((glueInl_eq_glueInr D (distOpen f) (specMap D.α r) q).mpr ⟨r, hf, rfl, hβ⟩).symm
                rw [heq]
                exact hr
        rw [hpre]
        exact isZariskiOpen_union (isZariskiOpen_inter hS.2 hVf)
          (D.β_open.2.1 _ (D.α_open.2.2 _ hS.1))
    · intro x
      refine Quot.inductionOn x (fun t => ?_)
      cases t with
      | inl p => rfl
      | inr q =>
        change glueProj D f (sRaw (Sum.inr q)) = glueInr D Set.univ q
        dsimp only [sRaw]
        by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q
        · rw [dif_pos h]
          exact (glueInl_eq_glueInr D Set.univ (specMap D.α (Classical.choose h)) q).mpr
            ⟨Classical.choose h, Set.mem_univ _, rfl, (Classical.choose_spec h).2⟩
        · rw [dif_neg h]; rfl
    · intro r _
      rfl
  · -- (1d) exact obstruction to any continuous section
    rintro r pU pV hf hpU hpV hleU hleV ⟨s, hcont, hsec⟩
    have hopenU : IsGluedOpen D (distOpen f) (Set.range (glueInl D (distOpen f))) := by
      constructor
      · have heq : glueInl D (distOpen f) ⁻¹' Set.range (glueInl D (distOpen f)) = Set.univ := by
          ext p; simp
        rw [heq]; exact isZariskiOpen_univ
      · have heq : glueInr D (distOpen f) ⁻¹' Set.range (glueInl D (distOpen f)) =
            specMap D.β '' (distOpen f) := by
          ext q
          simp only [Set.mem_preimage, Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨p, hp⟩
            rcases (glueInl_eq_glueInr D (distOpen f) p q).mp hp with ⟨r', hr', _, hβ⟩
            exact ⟨r', hr', hβ⟩
          · rintro ⟨r', hr', hβ⟩
            exact ⟨specMap D.α r', (glueInl_eq_glueInr D (distOpen f) (specMap D.α r') q).mpr
              ⟨r', hr', rfl, hβ⟩⟩
        rw [heq]
        exact D.β_open.2.1 _ (isZariskiOpen_distOpen f)
    have hopenV : IsGluedOpen D (distOpen f) (Set.range (glueInr D (distOpen f))) := by
      constructor
      · have heq : glueInl D (distOpen f) ⁻¹' Set.range (glueInr D (distOpen f)) =
            specMap D.α '' (distOpen f) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨q, hq⟩
            rcases (glueInl_eq_glueInr D (distOpen f) p q).mp hq.symm with ⟨r', hr', hα, _⟩
            exact ⟨r', hr', hα⟩
          · rintro ⟨r', hr', hα⟩
            exact ⟨specMap D.β r', ((glueInl_eq_glueInr D (distOpen f) p (specMap D.β r')).mpr
              ⟨r', hr', hα, rfl⟩).symm⟩
        rw [heq]
        exact D.α_open.2.1 _ (isZariskiOpen_distOpen f)
      · have heq : glueInr D (distOpen f) ⁻¹' Set.range (glueInr D (distOpen f)) = Set.univ := by
          ext q; simp
        rw [heq]; exact isZariskiOpen_univ
    have hsr_proj : glueProj D f (s (glueInl D Set.univ (specMap D.α r))) =
        glueInl D Set.univ (specMap D.α r) := hsec _
    have hsr_cases : s (glueInl D Set.univ (specMap D.α r)) = glueInl D (distOpen f) (specMap D.α r) ∨
        s (glueInl D Set.univ (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r) := by
      generalize hy : s (glueInl D Set.univ (specMap D.α r)) = y at hsr_proj ⊢
      refine Quot.inductionOn y (fun t => ?_) hsr_proj
      intro ht
      cases t with
      | inl p =>
        left
        have hp : p = specMap D.α r := (glueInl_eq_glueInl D Set.univ p (specMap D.α r)).mp ht
        subst hp; rfl
      | inr q =>
        right
        rcases (glueInl_eq_glueInr D Set.univ (specMap D.α r) q).mp ht.symm with ⟨r', _, hα, hβ⟩
        have hrr : r' = r := D.α_open.1 hα
        subst hrr; subst hβ; rfl
    rcases hsr_cases with hsrL | hsrR
    · -- s(x_r) = inl(α* r) => contradicts pV ∈ V \ W with β* r ≤ pV
      have hpV_mem : s (glueInr D Set.univ pV) ∈ Set.range (glueInr D (distOpen f)) := by
        have hprojV := hsec (glueInr D Set.univ pV)
        generalize hy : s (glueInr D Set.univ pV) = y at hprojV ⊢
        refine Quot.inductionOn y (fun t => ?_) hprojV
        intro ht
        cases t with
        | inl p =>
          rcases (glueInl_eq_glueInr D Set.univ p pV).mp ht with ⟨r', _, _, hβ⟩
          exact absurd hβ (hpV r')
        | inr q =>
          exact ⟨q, rfl⟩
      have hopen_preV := (hcont _ hopenV).2
      have hmem_r : specMap D.β r ∈ glueInr D Set.univ ⁻¹' (s ⁻¹' Set.range (glueInr D (distOpen f))) :=
        isZariskiOpen_closed_under_gen hopen_preV hleV hpV_mem
      have hxeq : glueInr D Set.univ (specMap D.β r) = glueInl D Set.univ (specMap D.α r) :=
        ((glueInl_eq_glueInr D Set.univ (specMap D.α r) (specMap D.β r)).mpr
          ⟨r, Set.mem_univ r, rfl, rfl⟩).symm
      simp only [Set.mem_preimage] at hmem_r
      rw [hxeq, hsrL] at hmem_r
      rcases hmem_r with ⟨q, hq⟩
      rcases (glueInl_eq_glueInr D (distOpen f) (specMap D.α r) q).mp hq.symm with ⟨r', hr', hα, _⟩
      have hrr : r' = r := D.α_open.1 hα
      subst hrr
      exact hr' hf
    · -- s(x_r) = inr(β* r) => contradicts pU ∈ U \ W with α* r ≤ pU
      have hpU_mem : s (glueInl D Set.univ pU) ∈ Set.range (glueInl D (distOpen f)) := by
        have hprojU := hsec (glueInl D Set.univ pU)
        generalize hy : s (glueInl D Set.univ pU) = y at hprojU ⊢
        refine Quot.inductionOn y (fun t => ?_) hprojU
        intro ht
        cases t with
        | inl p =>
          exact ⟨p, rfl⟩
        | inr q =>
          rcases (glueInl_eq_glueInr D Set.univ pU q).mp ht.symm with ⟨r', _, hα, _⟩
          exact absurd hα (hpU r')
      have hopen_preU := (hcont _ hopenU).1
      have hmem_r : specMap D.α r ∈ glueInl D Set.univ ⁻¹' (s ⁻¹' Set.range (glueInl D (distOpen f))) :=
        isZariskiOpen_closed_under_gen hopen_preU hleU hpU_mem
      simp only [Set.mem_preimage] at hmem_r
      rw [hsrR] at hmem_r
      rcases hmem_r with ⟨p, hp⟩
      rcases (glueInl_eq_glueInr D (distOpen f) p (specMap D.β r)).mp hp with ⟨r', hr', _, hβ⟩
      have hrr : r' = r := D.β_open.1 hβ
      subst hrr
      exact hr' hf

/-! ### Section 3: Part 2 — Karl Schwede's Pinching Ring Witness $R = K[y] + x K[x, y, y^{-1}]$ -/

private theorem exists_supp_of_coeff_mul_ne_zero {K : Type*} [CommRing K]
    (p q : Laurent2 K) (i j : ℤ) (h : (p * q).coeff (i, j) ≠ 0) :
    ∃ i₁ j₁ i₂ j₂ : ℤ,
      p.coeff (i₁, j₁) ≠ 0 ∧ q.coeff (i₂, j₂) ≠ 0 ∧ i₁ + i₂ = i ∧ j₁ + j₂ = j := by
  classical
  rw [AddMonoidAlgebra.coeff_mul] at h
  rw [Finsupp.sum] at h
  rcases Finset.exists_ne_zero_of_sum_ne_zero h with ⟨m₁, hm₁, hsum₁⟩
  rw [Finsupp.sum] at hsum₁
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum₁ with ⟨m₂, hm₂, hterm⟩
  have hm_eq : m₁ + m₂ = (i, j) := by
    by_contra hne
    rw [if_neg hne] at hterm
    exact hterm rfl
  refine ⟨m₁.1, m₁.2, m₂.1, m₂.2, Finsupp.mem_support_iff.mp hm₁, Finsupp.mem_support_iff.mp hm₂,
    congrArg Prod.fst hm_eq, congrArg Prod.snd hm_eq⟩

private theorem coeff_one_pair {K : Type*} [CommRing K] (i j : ℤ) :
    (1 : Laurent2 K).coeff (i, j) = if (i, j) = (0, 0) then 1 else 0 := by
  classical
  change (AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : K)).coeff (i, j) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : ((0 : ℤ), (0 : ℤ)) = (i, j)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem monom2_coeff {K : Type*} [CommRing K] (i j a b : ℤ) :
    (monom2 K i j).coeff (a, b) = if (i, j) = (a, b) then 1 else 0 := by
  classical
  dsimp only [monom2]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem monom2_mul {K : Type*} [CommRing K] (i₁ j₁ i₂ j₂ : ℤ) :
    monom2 K i₁ j₁ * monom2 K i₂ j₂ = monom2 K (i₁ + i₂) (j₁ + j₂) := by
  dsimp only [monom2]
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

private theorem monom2_pow {K : Type*} [CommRing K] (i j : ℤ) (n : ℕ) :
    (monom2 K i j) ^ n = monom2 K (n * i) (n * j) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, monom2_mul]
    push_cast
    congr 1 <;> ring

private def polySubring (K : Type*) [CommRing K] : Subring (Laurent2 K) where
  carrier := polyCarrier K
  zero_mem' := fun _ _ h => absurd (by simp : (0 : Laurent2 K).coeff _ = 0) h
  one_mem' := fun i j h => by
    rw [coeff_one_pair] at h
    by_cases hij : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst hij
      have hj : j = 0 := congrArg Prod.snd hij
      omega
    · rw [if_neg hij] at h; exact absurd rfl h
  add_mem' := fun {p q} hp hq i j h => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hp0 : p.coeff (i, j) = 0
    · rw [hp0, zero_add] at h; exact hq i j h
    · exact hp i j hp0
  neg_mem' := fun {p} hp i j h => by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
    exact hp i j (fun h0 => h (by rw [h0, neg_zero]))
  mul_mem' := fun hp hq i j h => by
    rcases exists_supp_of_coeff_mul_ne_zero _ _ i j h with ⟨i₁, j₁, i₂, j₂, h1, h2, hi, hj⟩
    have ⟨hi₁, hj₁⟩ := hp i₁ j₁ h1
    have ⟨hi₂, hj₂⟩ := hq i₂ j₂ h2
    omega

private def locXSubring (K : Type*) [CommRing K] : Subring (Laurent2 K) where
  carrier := locXCarrier K
  zero_mem' := fun _ _ h => absurd (by simp : (0 : Laurent2 K).coeff _ = 0) h
  one_mem' := fun i j h => by
    rw [coeff_one_pair] at h
    by_cases hij : (i, j) = (0, 0)
    · have hj : j = 0 := congrArg Prod.snd hij; omega
    · rw [if_neg hij] at h; exact absurd rfl h
  add_mem' := fun {p q} hp hq i j h => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hp0 : p.coeff (i, j) = 0
    · rw [hp0, zero_add] at h; exact hq i j h
    · exact hp i j hp0
  neg_mem' := fun {p} hp i j h => by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
    exact hp i j (fun h0 => h (by rw [h0, neg_zero]))
  mul_mem' := fun hp hq i j h => by
    rcases exists_supp_of_coeff_mul_ne_zero _ _ i j h with ⟨i₁, j₁, i₂, j₂, h1, h2, _, hj⟩
    have hj₁ := hp i₁ j₁ h1
    have hj₂ := hq i₂ j₂ h2
    omega

private def locYSubring (K : Type*) [CommRing K] : Subring (Laurent2 K) where
  carrier := locYCarrier K
  zero_mem' := fun _ _ h => absurd (by simp : (0 : Laurent2 K).coeff _ = 0) h
  one_mem' := fun i j h => by
    rw [coeff_one_pair] at h
    by_cases hij : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst hij; omega
    · rw [if_neg hij] at h; exact absurd rfl h
  add_mem' := fun {p q} hp hq i j h => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hp0 : p.coeff (i, j) = 0
    · rw [hp0, zero_add] at h; exact hq i j h
    · exact hp i j hp0
  neg_mem' := fun {p} hp i j h => by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
    exact hp i j (fun h0 => h (by rw [h0, neg_zero]))
  mul_mem' := fun hp hq i j h => by
    rcases exists_supp_of_coeff_mul_ne_zero _ _ i j h with ⟨i₁, j₁, i₂, j₂, h1, h2, hi, _⟩
    have hi₁ := hp i₁ j₁ h1
    have hi₂ := hq i₂ j₂ h2
    omega

private def schwedeSubring (K : Type*) [CommRing K] : Subring (Laurent2 K) where
  carrier := schwedeCarrier K
  zero_mem' := fun _ _ h => absurd (by simp : (0 : Laurent2 K).coeff _ = 0) h
  one_mem' := fun i j h => by
    rw [coeff_one_pair] at h
    by_cases hij : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst hij
      have hj : j = 0 := congrArg Prod.snd hij
      exact ⟨by omega, fun _ => by omega⟩
    · rw [if_neg hij] at h; exact absurd rfl h
  add_mem' := fun {p q} hp hq i j h => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hp0 : p.coeff (i, j) = 0
    · rw [hp0, zero_add] at h; exact hq i j h
    · exact hp i j hp0
  neg_mem' := fun {p} hp i j h => by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
    exact hp i j (fun h0 => h (by rw [h0, neg_zero]))
  mul_mem' := fun hp hq i j h => by
    rcases exists_supp_of_coeff_mul_ne_zero _ _ i j h with ⟨i₁, j₁, i₂, j₂, h1, h2, hi, hj⟩
    have ⟨hi₁, hj₁⟩ := hp i₁ j₁ h1
    have ⟨hi₂, hj₂⟩ := hq i₂ j₂ h2
    refine ⟨by omega, fun hi0 => ?_⟩
    have h10 : i₁ = 0 := by omega
    have h20 : i₂ = 0 := by omega
    have := hj₁ h10
    have := hj₂ h20
    omega

private theorem schwede_mul_coeff_zero {K : Type*} [CommRing K]
    (a b : schwedeSubring K) :
    ((a * b : schwedeSubring K) : Laurent2 K).coeff (0, 0) =
      (a : Laurent2 K).coeff (0, 0) * (b : Laurent2 K).coeff (0, 0) := by
  classical
  change ((a : Laurent2 K) * (b : Laurent2 K)).coeff (0, 0) = _
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have houter : ∀ m₁ ∈ (a : Laurent2 K).coeff.support,
      ((b : Laurent2 K).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = (0, 0) then (a : Laurent2 K).coeff m₁ * r₂ else 0) =
      if m₁ = (0, 0) then (a : Laurent2 K).coeff (0, 0) * (b : Laurent2 K).coeff (0, 0) else 0 := by
    intro m₁ hm₁
    rw [Finsupp.sum]
    have hm₁_nz : (a : Laurent2 K).coeff (m₁.1, m₁.2) ≠ 0 := Finsupp.mem_support_iff.mp hm₁
    have ⟨hi₁, hj₁⟩ := a.2 m₁.1 m₁.2 hm₁_nz
    by_cases h1 : m₁ = (0, 0)
    · rw [if_pos h1]
      have hinner : ∀ m₂ ∈ (b : Laurent2 K).coeff.support,
          (if m₁ + m₂ = (0, 0) then (a : Laurent2 K).coeff m₁ * (b : Laurent2 K).coeff m₂ else 0) =
          if m₂ = (0, 0) then (a : Laurent2 K).coeff (0, 0) * (b : Laurent2 K).coeff (0, 0) else 0 := by
        intro m₂ _
        have h0m : (0, 0) + m₂ = m₂ := Prod.ext (zero_add _) (zero_add _)
        rw [h1, h0m]
        by_cases h2 : m₂ = (0, 0)
        · rw [if_pos h2, if_pos h2, h2]
        · rw [if_neg h2, if_neg h2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      by_cases h0 : (0, 0) ∈ (b : Laurent2 K).coeff.support
      · rw [if_pos h0]
      · rw [if_neg h0, Finsupp.notMem_support_iff.mp h0, mul_zero]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero (fun m₂ hm₂ => ?_)
      have hm₂_nz : (b : Laurent2 K).coeff (m₂.1, m₂.2) ≠ 0 := Finsupp.mem_support_iff.mp hm₂
      have ⟨hi₂, hj₂⟩ := b.2 m₂.1 m₂.2 hm₂_nz
      have hne : m₁ + m₂ ≠ (0, 0) := by
        intro heq
        have hfst : m₁.1 + m₂.1 = 0 := congrArg Prod.fst heq
        have hsnd : m₁.2 + m₂.2 = 0 := congrArg Prod.snd heq
        have hi10 : m₁.1 = 0 := by omega
        have hi20 : m₂.1 = 0 := by omega
        have hj10 := hj₁ hi10
        have hj20 := hj₂ hi20
        have h1eq : m₁ = (0, 0) := Prod.ext hi10 (by omega)
        exact h1 h1eq
      rw [if_neg hne]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  by_cases h0 : (0, 0) ∈ (a : Laurent2 K).coeff.support
  · rw [if_pos h0]
  · rw [if_neg h0, Finsupp.notMem_support_iff.mp h0, zero_mul]

private theorem poly_mul_coeff_zero {K : Type*} [CommRing K]
    (a b : polySubring K) :
    ((a * b : polySubring K) : Laurent2 K).coeff (0, 0) =
      (a : Laurent2 K).coeff (0, 0) * (b : Laurent2 K).coeff (0, 0) := by
  let incl : polySubring K →+* schwedeSubring K := Subring.inclusion (fun _ hp i j h =>
    ⟨(hp i j h).1, fun _ => (hp i j h).2⟩)
  exact schwede_mul_coeff_zero (incl a) (incl b)

private theorem poly_mul_coeff_min_y0 {K : Type*} [CommRing K]
    (a b : polySubring K) (i₁ i₂ : ℤ)
    (hmin₁ : ∀ i : ℤ, (a : Laurent2 K).coeff (i, 0) ≠ 0 → i₁ ≤ i)
    (hmin₂ : ∀ i : ℤ, (b : Laurent2 K).coeff (i, 0) ≠ 0 → i₂ ≤ i) :
    ((a * b : polySubring K) : Laurent2 K).coeff (i₁ + i₂, 0) =
      (a : Laurent2 K).coeff (i₁, 0) * (b : Laurent2 K).coeff (i₂, 0) := by
  classical
  change ((a : Laurent2 K) * (b : Laurent2 K)).coeff (i₁ + i₂, 0) = _
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have houter : ∀ m₁ ∈ (a : Laurent2 K).coeff.support,
      ((b : Laurent2 K).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = (i₁ + i₂, 0) then (a : Laurent2 K).coeff m₁ * r₂ else 0) =
      if m₁ = (i₁, 0) then (a : Laurent2 K).coeff (i₁, 0) * (b : Laurent2 K).coeff (i₂, 0) else 0 := by
    intro m₁ hm₁
    rw [Finsupp.sum]
    have hm₁_nz : (a : Laurent2 K).coeff (m₁.1, m₁.2) ≠ 0 := Finsupp.mem_support_iff.mp hm₁
    have ⟨_, hj₁⟩ := a.2 m₁.1 m₁.2 hm₁_nz
    by_cases h1 : m₁ = (i₁, 0)
    · rw [if_pos h1]
      have hinner : ∀ m₂ ∈ (b : Laurent2 K).coeff.support,
          (if m₁ + m₂ = (i₁ + i₂, 0) then (a : Laurent2 K).coeff m₁ * (b : Laurent2 K).coeff m₂ else 0) =
          if m₂ = (i₂, 0) then (a : Laurent2 K).coeff (i₁, 0) * (b : Laurent2 K).coeff (i₂, 0) else 0 := by
        intro m₂ _
        rw [h1]
        by_cases h2 : m₂ = (i₂, 0)
        · rw [if_pos (by rw [h2]; rfl), if_pos h2, h2]
        · have hne : (i₁, 0) + m₂ ≠ (i₁ + i₂, 0) := by
            intro heq
            have hfst : i₁ + m₂.1 = i₁ + i₂ := congrArg Prod.fst heq
            have hsnd : 0 + m₂.2 = 0 := congrArg Prod.snd heq
            exact h2 (Prod.ext (by omega) (by omega))
          rw [if_neg hne, if_neg h2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      by_cases h0 : (i₂, 0) ∈ (b : Laurent2 K).coeff.support
      · rw [if_pos h0]
      · rw [if_neg h0, Finsupp.notMem_support_iff.mp h0, mul_zero]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero (fun m₂ hm₂ => ?_)
      have hm₂_nz : (b : Laurent2 K).coeff (m₂.1, m₂.2) ≠ 0 := Finsupp.mem_support_iff.mp hm₂
      have ⟨_, hj₂⟩ := b.2 m₂.1 m₂.2 hm₂_nz
      have hne : m₁ + m₂ ≠ (i₁ + i₂, 0) := by
        intro heq
        have hfst : m₁.1 + m₂.1 = i₁ + i₂ := congrArg Prod.fst heq
        have hsnd : m₁.2 + m₂.2 = 0 := congrArg Prod.snd heq
        have hj10 : m₁.2 = 0 := by omega
        have hj20 : m₂.2 = 0 := by omega
        have hle1 : i₁ ≤ m₁.1 := hmin₁ m₁.1 (by rw [← hj10]; exact hm₁_nz)
        have hle2 : i₂ ≤ m₂.1 := hmin₂ m₂.1 (by rw [← hj20]; exact hm₂_nz)
        exact h1 (Prod.ext (by omega) hj10)
      rw [if_neg hne]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  by_cases h0 : (i₁, 0) ∈ (a : Laurent2 K).coeff.support
  · rw [if_pos h0]
  · rw [if_neg h0, Finsupp.notMem_support_iff.mp h0, zero_mul]

private theorem exists_min_y0 {K : Type*} [CommRing K] (a : polySubring K)
    (h : ∃ i : ℤ, (a : Laurent2 K).coeff (i, 0) ≠ 0) :
    ∃ i₀ : ℤ, (a : Laurent2 K).coeff (i₀, 0) ≠ 0 ∧
      ∀ i : ℤ, (a : Laurent2 K).coeff (i, 0) ≠ 0 → i₀ ≤ i := by
  classical
  let S : Finset ℤ := ((a : Laurent2 K).coeff.support.filter (fun m => m.2 = 0)).image Prod.fst
  have hSne : S.Nonempty := by
    rcases h with ⟨i, hi⟩
    refine ⟨i, Finset.mem_image.mpr ⟨(i, 0), ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, rfl⟩
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  rcases Finset.mem_image.mp hi₀_mem with ⟨m, hm, hm_fst⟩
  rcases Finset.mem_filter.mp hm with ⟨hm_supp, hm_snd⟩
  refine ⟨i₀, ?_, ?_⟩
  · have hmeq : m = (i₀, 0) := Prod.ext hm_fst hm_snd
    rw [← hmeq]
    exact Finsupp.mem_support_iff.mp hm_supp
  · intro i hi
    have hi_mem : i ∈ S :=
      Finset.mem_image.mpr ⟨(i, 0), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, rfl⟩, rfl⟩
    exact Finset.min'_le S i hi_mem

private theorem part2_schwede (K : Type) [Field K] :
    ∃ (subA subC subAy subR : Subring (Laurent2 K)),
      (subA : Set (Laurent2 K)) = polyCarrier K ∧
      (subC : Set (Laurent2 K)) = locXCarrier K ∧
      (subAy : Set (Laurent2 K)) = locYCarrier K ∧
      (subR : Set (Laurent2 K)) = schwedeCarrier K ∧
      (∀ p : Laurent2 K, (p ∈ subR ∧ p ∈ subC) ↔ p ∈ subA) ∧
      (∀ p : Laurent2 K, ∃ n : ℕ, monom2 K (n : ℤ) 0 * p ∈ subR) ∧
      (∃ incl : subA →+* subR,
        (∀ a : subA, (incl a : Laurent2 K) = (a : Laurent2 K)) ∧
        (∃ qy mxy : PrimeSpec subA,
          qy.1 ≤ mxy.1 ∧
          (¬ ∃ P : PrimeSpec subR, specMap incl P = qy) ∧
          (∃ M : PrimeSpec subR, specMap incl M = mxy) ∧
          ¬ IsZariskiOpen (Set.range (specMap incl))) ∧
        (∃ xA yA : subA,
          (xA : Laurent2 K) = monom2 K 1 0 ∧
          (yA : Laurent2 K) = monom2 K 0 1 ∧
          (∀ n : ℕ, ∃ r : subR, (incl yA) ^ n * r = incl xA) ∧
          (∀ p q : subA, (q : Laurent2 K).coeff (0, 0) ≠ 0 → xA * q ≠ yA * p))) ∧
      (∃ f_seq : ℕ → subR,
        (∀ n : ℕ, (f_seq n : Laurent2 K) = monom2 K 1 (-(n : ℤ))) ∧
        (∀ n : ℕ, f_seq (n + 1) ∉ Ideal.span { r : subR | ∃ k ≤ n, r = f_seq k })) := by
  let subA := polySubring K
  let subC := locXSubring K
  let subAy := locYSubring K
  let subR := schwedeSubring K
  refine ⟨subA, subC, subAy, subR, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- (2a) R ∩ C = A
    intro p
    constructor
    · rintro ⟨hR, hC⟩ i j h
      exact ⟨(hR i j h).1, hC i j h⟩
    · intro hA
      exact ⟨fun i j h => ⟨(hA i j h).1, fun _ => (hA i j h).2⟩, fun i j h => (hA i j h).2⟩
  · -- (2b) R_x = L = C_f
    intro p
    let n : ℕ := 1 + p.coeff.support.sup (fun m => (-m.1).toNat)
    refine ⟨n, fun i j h => ?_⟩
    rcases exists_supp_of_coeff_mul_ne_zero _ _ i j h with ⟨i₁, j₁, i₂, j₂, h1, h2, hi, _⟩
    rw [monom2_coeff] at h1
    have hm1 : ((n : ℤ), (0 : ℤ)) = (i₁, j₁) := by
      by_contra hne
      rw [if_neg hne] at h1
      exact h1 rfl
    have hi1 : i₁ = (n : ℤ) := (congrArg Prod.fst hm1).symm
    have hle : (-i₂).toNat ≤ p.coeff.support.sup (fun m => (-m.1).toNat) :=
      Finset.le_sup (f := fun m : ℤ × ℤ => (-m.1).toNat) (Finsupp.mem_support_iff.mpr h2)
    have hpos : (1 : ℤ) ≤ i := by omega
    exact ⟨by omega, fun hi0 => by omega⟩
  · -- (2c) & (2d)
    let incl : subA →+* subR := Subring.inclusion (fun _ hp i j h =>
      ⟨(hp i j h).1, fun _ => (hp i j h).2⟩)
    refine ⟨incl, fun _ => rfl, ?_, ?_⟩
    · -- (2c) qy, mxy, M and non-openness
      let qyI : Ideal subA :=
        { carrier := { a : subA | ∀ i : ℤ, (a : Laurent2 K).coeff (i, 0) = 0 }
          zero_mem' := fun _ => by simp
          add_mem' := fun {a b} ha hb i => by
            change ((a : Laurent2 K) + (b : Laurent2 K)).coeff (i, 0) = 0
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha i, hb i, add_zero]
          smul_mem' := fun c a ha i => by
            by_contra hne
            rcases exists_supp_of_coeff_mul_ne_zero (c : Laurent2 K) (a : Laurent2 K) i 0 hne with
              ⟨i₁, j₁, i₂, j₂, h1, h2, _, hj⟩
            have hj₁ := (c.2 i₁ j₁ h1).2
            have hj₂ := (a.2 i₂ j₂ h2).2
            have hj20 : j₂ = 0 := by omega
            subst hj20
            exact h2 (ha i₂) }
      have hqy_prime : qyI.IsPrime := by
        refine ⟨?_, ?_⟩
        · intro htop
          have h1 : (1 : subA) ∈ qyI := htop ▸ Submodule.mem_top
          have h0 : (1 : Laurent2 K).coeff (0, 0) = 0 := h1 0
          rw [coeff_one_pair] at h0
          simp at h0
        · intro a b hab
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨ha, hb⟩
          have ha' : ∃ i : ℤ, (a : Laurent2 K).coeff (i, 0) ≠ 0 := by
            by_contra hall; push Not at hall; exact ha hall
          have hb' : ∃ i : ℤ, (b : Laurent2 K).coeff (i, 0) ≠ 0 := by
            by_contra hall; push Not at hall; exact hb hall
          rcases exists_min_y0 a ha' with ⟨i₁, hi₁, hmin₁⟩
          rcases exists_min_y0 b hb' with ⟨i₂, hi₂, hmin₂⟩
          have hmul : ((a * b : subA) : Laurent2 K).coeff (i₁ + i₂, 0) = 0 := hab (i₁ + i₂)
          rw [poly_mul_coeff_min_y0 a b i₁ i₂ hmin₁ hmin₂] at hmul
          exact mul_ne_zero hi₁ hi₂ hmul
      let mxyI : Ideal subA :=
        { carrier := { a : subA | (a : Laurent2 K).coeff (0, 0) = 0 }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ((a : Laurent2 K) + (b : Laurent2 K)).coeff (0, 0) = 0
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]
          smul_mem' := fun c a ha => by
            change ((c * a : subA) : Laurent2 K).coeff (0, 0) = 0
            rw [poly_mul_coeff_zero c a, ha, mul_zero] }
      have hmxy_prime : mxyI.IsPrime := by
        refine ⟨?_, ?_⟩
        · intro htop
          have h1 : (1 : subA) ∈ mxyI := htop ▸ Submodule.mem_top
          change (1 : Laurent2 K).coeff (0, 0) = 0 at h1
          rw [coeff_one_pair] at h1
          simp at h1
        · intro a b hab
          change ((a * b : subA) : Laurent2 K).coeff (0, 0) = 0 at hab
          rw [poly_mul_coeff_zero a b] at hab
          exact mul_eq_zero.mp hab
      let MI : Ideal subR :=
        { carrier := { r : subR | (r : Laurent2 K).coeff (0, 0) = 0 }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ((a : Laurent2 K) + (b : Laurent2 K)).coeff (0, 0) = 0
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]
          smul_mem' := fun c a ha => by
            change ((c * a : subR) : Laurent2 K).coeff (0, 0) = 0
            rw [schwede_mul_coeff_zero c a, ha, mul_zero] }
      have hM_prime : MI.IsPrime := by
        refine ⟨?_, ?_⟩
        · intro htop
          have h1 : (1 : subR) ∈ MI := htop ▸ Submodule.mem_top
          change (1 : Laurent2 K).coeff (0, 0) = 0 at h1
          rw [coeff_one_pair] at h1
          simp at h1
        · intro a b hab
          change ((a * b : subR) : Laurent2 K).coeff (0, 0) = 0 at hab
          rw [schwede_mul_coeff_zero a b] at hab
          exact mul_eq_zero.mp hab
      let qy : PrimeSpec subA := ⟨qyI, hqy_prime⟩
      let mxy : PrimeSpec subA := ⟨mxyI, hmxy_prime⟩
      let M : PrimeSpec subR := ⟨MI, hM_prime⟩
      have hle : qy.1 ≤ mxy.1 := fun a ha => ha 0
      have hnot_in_range : ¬ ∃ P : PrimeSpec subR, specMap incl P = qy := by
        rintro ⟨P, hP⟩
        have hx_mem : monom2 K 1 0 ∈ subA := fun i j h => by
          rw [monom2_coeff] at h
          by_cases hij : ((1 : ℤ), (0 : ℤ)) = (i, j)
          · have hi : i = 1 := (congrArg Prod.fst hij).symm
            have hj : j = 0 := (congrArg Prod.snd hij).symm
            omega
          · rw [if_neg hij] at h; exact absurd rfl h
        have hy_mem : monom2 K 0 1 ∈ subA := fun i j h => by
          rw [monom2_coeff] at h
          by_cases hij : ((0 : ℤ), (1 : ℤ)) = (i, j)
          · have hi : i = 0 := (congrArg Prod.fst hij).symm
            have hj : j = 1 := (congrArg Prod.snd hij).symm
            omega
          · rw [if_neg hij] at h; exact absurd rfl h
        have hxyinv_mem : monom2 K 1 (-1) ∈ subR := fun i j h => by
          rw [monom2_coeff] at h
          by_cases hij : ((1 : ℤ), (-1 : ℤ)) = (i, j)
          · have hi : i = 1 := (congrArg Prod.fst hij).symm
            exact ⟨by omega, fun hi0 => by omega⟩
          · rw [if_neg hij] at h; exact absurd rfl h
        let xA : subA := ⟨monom2 K 1 0, hx_mem⟩
        let yA : subA := ⟨monom2 K 0 1, hy_mem⟩
        let r0 : subR := ⟨monom2 K 1 (-1), hxyinv_mem⟩
        have hy_in_qy : yA ∈ qy.1 := by
          intro i
          change (monom2 K 0 1).coeff (i, 0) = 0
          rw [monom2_coeff]
          have hne : ((0 : ℤ), (1 : ℤ)) ≠ (i, 0) := fun h => by
            have := congrArg Prod.snd h; omega
          rw [if_neg hne]
        have hy_in_P : incl yA ∈ P.1 := by
          have : yA ∈ (specMap incl P).1 := hP ▸ hy_in_qy
          exact this
        have hmul_eq : incl yA * r0 = incl xA := by
          apply Subtype.ext
          change monom2 K 0 1 * monom2 K 1 (-1) = monom2 K 1 0
          rw [monom2_mul]
          norm_num
        have hx_in_P : incl xA ∈ P.1 := hmul_eq ▸ P.1.mul_mem_right r0 hy_in_P
        have hx_in_qy : xA ∈ qy.1 := by
          have : xA ∈ (specMap incl P).1 := hx_in_P
          rwa [hP] at this
        have h10 : (monom2 K 1 0).coeff (1, 0) = 0 := hx_in_qy 1
        rw [monom2_coeff] at h10
        simp at h10
      have hM_eq : specMap incl M = mxy := by
        apply Subtype.ext
        ext a
        rfl
      refine ⟨qy, mxy, hle, hnot_in_range, ⟨M, hM_eq⟩, ?_⟩
      intro hopen
      have hqy_in : qy ∈ Set.range (specMap incl) :=
        isZariskiOpen_closed_under_gen hopen hle ⟨M, hM_eq⟩
      exact hnot_in_range hqy_in
    · -- (2d) stalk non-isomorphism
      have hx_mem : monom2 K 1 0 ∈ subA := fun i j h => by
        rw [monom2_coeff] at h
        by_cases hij : ((1 : ℤ), (0 : ℤ)) = (i, j)
        · have hi : i = 1 := (congrArg Prod.fst hij).symm
          have hj : j = 0 := (congrArg Prod.snd hij).symm
          omega
        · rw [if_neg hij] at h; exact absurd rfl h
      have hy_mem : monom2 K 0 1 ∈ subA := fun i j h => by
        rw [monom2_coeff] at h
        by_cases hij : ((0 : ℤ), (1 : ℤ)) = (i, j)
        · have hi : i = 0 := (congrArg Prod.fst hij).symm
          have hj : j = 1 := (congrArg Prod.snd hij).symm
          omega
        · rw [if_neg hij] at h; exact absurd rfl h
      let xA : subA := ⟨monom2 K 1 0, hx_mem⟩
      let yA : subA := ⟨monom2 K 0 1, hy_mem⟩
      refine ⟨xA, yA, rfl, rfl, ?_, ?_⟩
      · intro n
        have hr_mem : monom2 K 1 (-(n : ℤ)) ∈ subR := fun i j h => by
          rw [monom2_coeff] at h
          by_cases hij : ((1 : ℤ), (-(n : ℤ))) = (i, j)
          · have hi : i = 1 := (congrArg Prod.fst hij).symm
            exact ⟨by omega, fun hi0 => by omega⟩
          · rw [if_neg hij] at h; exact absurd rfl h
        refine ⟨⟨monom2 K 1 (-(n : ℤ)), hr_mem⟩, ?_⟩
        apply Subtype.ext
        change (monom2 K 0 1) ^ n * monom2 K 1 (-(n : ℤ)) = monom2 K 1 0
        rw [monom2_pow, monom2_mul]
        have h1 : (n : ℤ) * 0 + 1 = 1 := by ring
        have h2 : (n : ℤ) * 1 + -(n : ℤ) = 0 := by ring
        rw [h1, h2]
      · intro p q hq0 heq
        have hcoeff := congrArg (fun a : subA => (a : Laurent2 K).coeff (1, 0)) heq
        change (monom2 K 1 0 * (q : Laurent2 K)).coeff (1, 0) =
            (monom2 K 0 1 * (p : Laurent2 K)).coeff (1, 0) at hcoeff
        have hlhs : (monom2 K 1 0 * (q : Laurent2 K)).coeff (1, 0) = (q : Laurent2 K).coeff (0, 0) := by
          classical
          rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
          have hsupp : (monom2 K 1 0).coeff.support = {(1, 0)} := by
            ext m
            simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
            rw [monom2_coeff]
            by_cases hm : ((1 : ℤ), (0 : ℤ)) = m
            · subst hm; simp
            · rw [if_neg hm]; simp [Ne.symm hm]
          rw [hsupp, Finset.sum_singleton, monom2_coeff, if_pos rfl, Finsupp.sum]
          have hinner : ∀ m₂ ∈ (q : Laurent2 K).coeff.support,
              (if ((1 : ℤ), (0 : ℤ)) + m₂ = (1, 0) then 1 * (q : Laurent2 K).coeff m₂ else 0) =
              if m₂ = (0, 0) then (q : Laurent2 K).coeff (0, 0) else 0 := by
            intro m₂ _
            by_cases h2 : m₂ = (0, 0)
            · rw [if_pos (by rw [h2]; rfl), if_pos h2, h2, one_mul]
            · have hne : ((1 : ℤ), (0 : ℤ)) + m₂ ≠ (1, 0) := by
                intro h
                have hfst : (1 : ℤ) + m₂.1 = 1 := congrArg Prod.fst h
                have hsnd : (0 : ℤ) + m₂.2 = 0 := congrArg Prod.snd h
                exact h2 (Prod.ext (by omega) (by omega))
              rw [if_neg hne, if_neg h2]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
          by_cases h0 : (0, 0) ∈ (q : Laurent2 K).coeff.support
          · rw [if_pos h0]
          · rw [if_neg h0, Finsupp.notMem_support_iff.mp h0]
        have hrhs : (monom2 K 0 1 * (p : Laurent2 K)).coeff (1, 0) = 0 := by
          by_contra hne
          rcases exists_supp_of_coeff_mul_ne_zero (monom2 K 0 1) (p : Laurent2 K) 1 0 hne with
            ⟨i₁, j₁, i₂, j₂, h1, h2, _, hj⟩
          rw [monom2_coeff] at h1
          have hm1 : ((0 : ℤ), (1 : ℤ)) = (i₁, j₁) := by
            by_contra hne1; rw [if_neg hne1] at h1; exact h1 rfl
          have hj1 : j₁ = 1 := (congrArg Prod.snd hm1).symm
          have hj2 := (p.2 i₂ j₂ h2).2
          omega
        rw [hlhs, hrhs] at hcoeff
        exact hq0 hcoeff
  · -- (2e) R is not Noetherian
    have hf_mem : ∀ n : ℕ, monom2 K 1 (-(n : ℤ)) ∈ subR := fun n i j h => by
      rw [monom2_coeff] at h
      by_cases hij : ((1 : ℤ), (-(n : ℤ))) = (i, j)
      · have hi : i = 1 := (congrArg Prod.fst hij).symm
        exact ⟨by omega, fun hi0 => by omega⟩
      · rw [if_neg hij] at h; exact absurd rfl h
    let f_seq : ℕ → subR := fun n => ⟨monom2 K 1 (-(n : ℤ)), hf_mem n⟩
    refine ⟨f_seq, fun _ => rfl, ?_⟩
    intro n hmem
    let J : Ideal subR :=
      { carrier := { r : subR |
          (∀ j : ℤ, (r : Laurent2 K).coeff (0, j) = 0) ∧
          (∀ j : ℤ, j < -(n : ℤ) → (r : Laurent2 K).coeff (1, j) = 0) }
        zero_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
        add_mem' := fun {a b} ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ =>
          ⟨fun j => by
             change ((a : Laurent2 K) + (b : Laurent2 K)).coeff (0, j) = 0
             rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha0 j, hb0 j, add_zero],
           fun j hj => by
             change ((a : Laurent2 K) + (b : Laurent2 K)).coeff (1, j) = 0
             rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha1 j hj, hb1 j hj, add_zero]⟩
        smul_mem' := fun c a ⟨ha0, ha1⟩ => by
          constructor
          · intro j
            by_contra hne
            rcases exists_supp_of_coeff_mul_ne_zero (c : Laurent2 K) (a : Laurent2 K) 0 j hne with
              ⟨i₁, j₁, i₂, j₂, h1, h2, hi, _⟩
            have hi₁ := (c.2 i₁ j₁ h1).1
            have hi₂ := (a.2 i₂ j₂ h2).1
            have hi20 : i₂ = 0 := by omega
            subst hi20
            exact h2 (ha0 j₂)
          · intro j hj
            by_contra hne
            rcases exists_supp_of_coeff_mul_ne_zero (c : Laurent2 K) (a : Laurent2 K) 1 j hne with
              ⟨i₁, j₁, i₂, j₂, h1, h2, hi, hj_eq⟩
            have ⟨hi₁, hj₁⟩ := c.2 i₁ j₁ h1
            have hi₂ := (a.2 i₂ j₂ h2).1
            have hcases : i₂ = 0 ∨ (i₁ = 0 ∧ i₂ = 1) := by omega
            rcases hcases with rfl | ⟨rfl, rfl⟩
            · exact h2 (ha0 j₂)
            · have hj1_nn : 0 ≤ j₁ := hj₁ rfl
              exact h2 (ha1 j₂ (by omega)) }
    have hle : Ideal.span { r : subR | ∃ k ≤ n, r = f_seq k } ≤ J := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      constructor
      · intro j
        change (monom2 K 1 (-(k : ℤ))).coeff (0, j) = 0
        rw [monom2_coeff]
        have hne : ((1 : ℤ), (-(k : ℤ))) ≠ (0, j) := fun h => by
          have := congrArg Prod.fst h; omega
        rw [if_neg hne]
      · intro j hj
        change (monom2 K 1 (-(k : ℤ))).coeff (1, j) = 0
        rw [monom2_coeff]
        have hne : ((1 : ℤ), (-(k : ℤ))) ≠ (1, j) := fun h => by
          have := congrArg Prod.snd h; omega
        rw [if_neg hne]
    have hcontra := (hle hmem).2 (-((n + 1 : ℕ) : ℤ)) (by omega)
    change (monom2 K 1 (-((n + 1 : ℕ) : ℤ))).coeff (1, -((n + 1 : ℕ) : ℤ)) = 0 at hcontra
    rw [monom2_coeff, if_pos rfl] at hcontra
    exact one_ne_zero hcontra

end OMA.P_mo_378313

open OMA.S_mo_378313 in
theorem OMA.solution : type_of% @OMA.S_mo_378313.main := by
  exact ⟨fun D f => OMA.P_mo_378313.part1_gluing D f, OMA.P_mo_378313.part2_schwede⟩
