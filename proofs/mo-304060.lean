import OMAStatements.S_mo_304060
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_304060

theorem ss_quot_aux {K M : Type} [Ring K] [AddCommGroup M] [Module K M] [Subsingleton M]
    (N : Submodule K M) (P : Submodule K N) : Subsingleton (N ⧸ P) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
  induction b using Submodule.Quotient.induction_on with
  | H y => rw [Subsingleton.elim x y]

theorem nontriv_page_aux {K A B C : Type} [Ring K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] C) (g : B →ₗ[K] A) (hf : ∀ x, f x = 0) [Subsingleton B] [Nontrivial A] :
    Nontrivial (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  refine ⟨⟨Submodule.Quotient.mk ⟨x, hf x⟩, 0, ?_⟩⟩
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨y, hy⟩ := h
  apply hx
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact hy.symm

theorem gstep_top_aux {K H : Type} [Ring K] [AddCommGroup H] [Module K H]
    (A B : Submodule K H) (hB : B = ⊤) (hs : Subsingleton (B ⧸ A.comap B.subtype)) : A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hxB : x ∈ B := by rw [hB]; trivial
  have h : (Submodule.Quotient.mk ⟨x, hxB⟩ : B ⧸ A.comap B.subtype) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h
  exact h

theorem gstep_ss_aux {K H : Type} [Ring K] [AddCommGroup H] [Module K H]
    (A B : Submodule K H) (hA : A = ⊤) : Subsingleton (B ⧸ A.comap B.subtype) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
  induction b using Submodule.Quotient.induction_on with
  | H y =>
    rw [Submodule.Quotient.eq]
    simp [hA]

theorem vb_part {K : Type} [Ring K]
       (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
       (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
       (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
       (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
       (edgeInc : ∀ k : ℕ, E (k + 2) k 0 →ₗ[K] H k)
       (G : ∀ k : ℕ, ℕ → Submodule K (H k))
       (hvan : ∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q))
       (hpage : ∀ r p q, 2 ≤ r →
          Nonempty (E (r + 1) p q ≃ₗ[K]
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
              (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
                (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
       (hedge : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k) ∧
          LinearMap.ker (edgeStep r k) =
            LinearMap.range (d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega)))
       (hinj : ∀ k, Function.Injective (edgeInc k))
       (hG1 : ∀ k, G k 1 = LinearMap.range (edgeInc k))
       (hGtop : ∀ k, G k (k + 1) = ⊤)
       (hGmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
       (hGq : ∀ k j, j ≤ k →
          Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
            E (k + 2) ((k : ℤ) - j) j))
       (hserre : ∀ q : ℤ, 1 ≤ q → Subsingleton (E 2 0 q) → ∀ p : ℤ, Subsingleton (E 2 p q))
       (n : ℕ) :
         (∀ q : ℕ, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q)) ↔
         ((∀ k : ℕ, k ≤ n → Function.Bijective ((edgeInc k).comp (edgeComp K E edgeStep k k))) ∧
          Function.Injective ((edgeInc (n + 1)).comp (edgeComp K E edgeStep (n + 1) (n + 1)))) := by
  -- propagation of vanishing along pages
  have P1 : ∀ r p q, 2 ≤ r → Subsingleton (E r p q) → Subsingleton (E (r + 1) p q) := by
    intro r p q hr hs
    obtain ⟨e⟩ := hpage r p q hr
    have := ss_quot_aux (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl))
      ((LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
                (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype)
    exact e.toEquiv.subsingleton
  have P2 : ∀ p q, Subsingleton (E 2 p q) → ∀ r, 2 ≤ r → Subsingleton (E r p q) := by
    intro p q hs r hr
    induction r, hr using Nat.le_induction with
    | base => exact hs
    | succ r hr ih => exact P1 r p q hr ih
  -- edgeComp facts
  have Psurj : ∀ k m, Function.Surjective (edgeComp K E edgeStep k m) := by
    intro k m
    induction m with
    | zero => exact Function.surjective_id
    | succ m ih2 =>
      have hc2 : edgeComp K E edgeStep k (m + 1) =
        (edgeStep (m + 2) k).comp (edgeComp K E edgeStep k m) := rfl
      rw [hc2, LinearMap.coe_comp]
      exact (hedge (m + 2) k (by omega)).1.comp ih2
  have P3 : ∀ k m, Function.Injective (edgeComp K E edgeStep k m) →
      ∀ r, 2 ≤ r → r ≤ m + 1 → Function.Injective (edgeStep r k) := by
    intro k m
    induction m with
    | zero => intro _ r h1 h2; omega
    | succ m ih =>
      intro hi r h1 h2
      have hc : edgeComp K E edgeStep k (m + 1) =
          (edgeStep (m + 2) k).comp (edgeComp K E edgeStep k m) := rfl
      rw [hc, LinearMap.coe_comp] at hi
      rcases Nat.lt_or_ge r (m + 2) with h | h
      · exact ih (Function.Injective.of_comp hi) r h1 (by omega)
      · have hr : r = m + 2 := by omega
        subst hr
        have hs := Psurj k m
        intro a b hab
        obtain ⟨a', rfl⟩ := hs a
        obtain ⟨b', rfl⟩ := hs b
        exact congrArg _ (hi hab)
  have P4 : ∀ k m, (∀ r, 2 ≤ r → r ≤ m + 1 → Function.Injective (edgeStep r k)) →
      Function.Injective (edgeComp K E edgeStep k m) := by
    intro k m
    induction m with
    | zero => intro _; exact Function.injective_id
    | succ m ih =>
      intro h
      have hc : edgeComp K E edgeStep k (m + 1) =
          (edgeStep (m + 2) k).comp (edgeComp K E edgeStep k m) := rfl
      rw [hc, LinearMap.coe_comp]
      exact (h (m + 2) (by omega) (by omega)).comp (ih (fun r h1 h2 => h r h1 (by omega)))
  -- edge step injectivity vs differential
  have P5a : ∀ (r k : ℕ), 2 ≤ r → Subsingleton (E r ((k : ℤ) - r) (r - 1)) →
      Function.Injective (edgeStep r k) := by
    intro r k hr hs
    rw [← LinearMap.ker_eq_bot, (hedge r k hr).2, LinearMap.range_eq_bot]
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  have P5b : ∀ (r k : ℕ) (hr : 2 ≤ r), Function.Injective (edgeStep r k) →
      ∀ x, d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega) x = 0 := by
    intro r k hr hi x
    have h := (hedge r k hr).2
    rw [LinearMap.ker_eq_bot.mpr hi] at h
    have hx : d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega) x ∈ (⊥ : Submodule K _) := by
      rw [h]; exact ⟨x, rfl⟩
    simpa using hx
  have T : ∀ (r : ℕ) (p q p' q' : ℤ) (h1 : p' = p + r) (h2 : q' = q - r + 1)
      (p2 q2 p2' q2' : ℤ) (h1' : p2' = p2 + r) (h2' : q2' = q2 - r + 1),
      p = p2 → q = q2 → p' = p2' → q' = q2' →
      (∀ x, d r p q p' q' h1 h2 x = 0) → ∀ x, d r p2 q2 p2' q2' h1' h2' x = 0 := by
    intro r p q p' q' h1 h2 p2 q2 p2' q2' h1' h2' e1 e2 e3 e4 h
    subst e1 e2 e3 e4
    exact h
  constructor
  · -- forward
    intro hrow
    have Z : ∀ r, 2 ≤ r → ∀ p q : ℤ, (p < 0 ∨ q < 0 ∨ (1 ≤ q ∧ q ≤ n)) →
        Subsingleton (E r p q) := by
      intro r hr p q hpq
      apply P2 p q _ r hr
      rcases hpq with h | h | ⟨h1, h2⟩
      · exact hvan 2 p q (Or.inl h)
      · exact hvan 2 p q (Or.inr h)
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ q by omega)
        exact hserre m h1 (hrow m (by omega) (by omega)) p
    have Inj : ∀ k, k ≤ n + 1 → Function.Injective (edgeComp K E edgeStep k k) := by
      intro k hk
      apply P4
      intro r h1 h2
      apply P5a r k h1
      apply Z r h1
      omega
    refine ⟨?_, ?_⟩
    · intro k hk
      refine ⟨(hinj k).comp (Inj k (by omega)), ?_⟩
      rw [LinearMap.coe_comp]
      refine Function.Surjective.comp ?_ (Psurj k k)
      -- G k 1 = ⊤
      have hall : ∀ i, i ≤ k → G k (k + 1 - i) = ⊤ := by
        intro i
        induction i with
        | zero => intro _; simpa using hGtop k
        | succ i ih =>
          intro hi
          have hj : k + 1 - (i + 1) + 1 = k + 1 - i := by omega
          have htop := ih (by omega)
          rw [← hj] at htop
          obtain ⟨e⟩ := hGq k (k + 1 - (i + 1)) (by omega)
          have : Subsingleton (E (k + 2) ((k : ℤ) - ((k + 1 - (i + 1) : ℕ) : ℤ))
              ((k + 1 - (i + 1) : ℕ) : ℤ)) := Z (k + 2) (by omega) _ _ (by omega)
          exact gstep_top_aux _ _ htop e.toEquiv.subsingleton
      have h1 := hall k le_rfl
      rw [show k + 1 - k = 1 by omega, hG1, LinearMap.range_eq_top] at h1
      exact h1
    · rw [LinearMap.coe_comp]
      exact (hinj _).comp (Inj (n + 1) le_rfl)
  · -- converse
    rintro ⟨hbij, hinjn⟩
    by_contra hcon
    push Not at hcon
    have hex : ∃ q, 1 ≤ q ∧ q ≤ n ∧ ¬ Subsingleton (E 2 0 (q : ℤ)) := by
      obtain ⟨q, h1, h2, h3⟩ := hcon
      exact ⟨q, h1, h2, not_subsingleton_iff_nontrivial.mpr h3⟩
    classical
    let q := Nat.find hex
    have hq : 1 ≤ q ∧ q ≤ n ∧ ¬ Subsingleton (E 2 0 (q : ℤ)) := Nat.find_spec hex
    have hmin : ∀ q', 1 ≤ q' → q' < q → Subsingleton (E 2 0 (q' : ℤ)) := by
      intro q' h1 h2
      by_contra h
      exact Nat.find_min hex h2 ⟨h1, by omega, h⟩
    have Z : ∀ r, 2 ≤ r → ∀ p q' : ℤ, (p < 0 ∨ q' < 0 ∨ (1 ≤ q' ∧ q' < q)) →
        Subsingleton (E r p q') := by
      intro r hr p q' hpq
      apply P2 p q' _ r hr
      rcases hpq with h | h | ⟨h1, h2⟩
      · exact hvan 2 p q' (Or.inl h)
      · exact hvan 2 p q' (Or.inr h)
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ q' by omega)
        exact hserre m h1 (hmin m (by omega) (by omega)) p
    have Nstep : ∀ r, 2 ≤ r → Nontrivial (E r 0 q) →
        (∀ x, d r 0 q (0 + r) (q - r + 1) rfl rfl x = 0) → Nontrivial (E (r + 1) 0 q) := by
      intro r hr hnt hd
      obtain ⟨e⟩ := hpage r 0 q hr
      have : Subsingleton (E r (0 - r) (q + r - 1)) := Z r hr _ _ (by omega)
      have := nontriv_page_aux (d r 0 q (0 + r) (q - r + 1) rfl rfl)
        (d r (0 - r) (q + r - 1) 0 q (by omega) (by omega)) hd
      exact e.toEquiv.nontrivial
    have hnt2 : Nontrivial (E 2 0 q) := not_subsingleton_iff_nontrivial.mp hq.2.2
    have hntq : ∀ r, 2 ≤ r → r ≤ q + 1 → Nontrivial (E r 0 q) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => intro _; exact hnt2
      | succ r hr ih =>
        intro hrq
        apply Nstep r hr (ih (by omega))
        intro x
        have : Subsingleton (E r (0 + r) (q - r + 1)) := Z r hr _ _ (by omega)
        exact Subsingleton.elim _ _
    -- the edge step at k = q + 1 is injective
    have hinjq : Function.Injective (edgeComp K E edgeStep (q + 1) (q + 1)) := by
      rcases Nat.lt_or_ge q n with h | h
      · have := (hbij (q + 1) (by omega)).1
        rw [LinearMap.coe_comp] at this
        exact Function.Injective.of_comp this
      · have hqn : q = n := by omega
        have := hinjn
        rw [LinearMap.coe_comp] at this
        rw [hqn]
        exact Function.Injective.of_comp this
    have hstep := P3 _ _ hinjq (q + 1) (by omega) (by omega)
    have hd0 := P5b (q + 1) (q + 1) (by omega) hstep
    have hd0' : ∀ x, d (q + 1) 0 q (0 + ((q + 1 : ℕ) : ℤ)) (q - ((q + 1 : ℕ) : ℤ) + 1) rfl rfl x
        = 0 := T _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hd0
    have hntq2 : Nontrivial (E (q + 2) 0 q) :=
      Nstep (q + 1) (by omega) (hntq (q + 1) (by omega) le_rfl) hd0'
    -- G q q = ⊤
    have hsurj : Function.Surjective (edgeInc q) := by
      have := (hbij q hq.2.1).2
      rw [LinearMap.coe_comp] at this
      exact Function.Surjective.of_comp this
    have hG1top : G q 1 = ⊤ := by rw [hG1, LinearMap.range_eq_top]; exact hsurj
    have hchain : ∀ j, 1 ≤ j → j ≤ q → G q 1 ≤ G q j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hj ih => intro hjq; exact (ih (by omega)).trans (hGmono q j (by omega))
    have hGqq : G q q = ⊤ := by
      rw [eq_top_iff, ← hG1top]; exact hchain q hq.1 le_rfl
    have := gstep_ss_aux (G q q) (G q (q + 1)) hGqq
    obtain ⟨e⟩ := hGq q q le_rfl
    have hnt3 : Nontrivial (E (q + 2) ((q : ℤ) - (q : ℤ)) (q : ℤ)) := by
      rw [sub_self]; exact hntq2
    have : Subsingleton (E (q + 2) ((q : ℤ) - (q : ℤ)) (q : ℤ)) := e.symm.toEquiv.subsingleton
    exact not_nontrivial _ hnt3
theorem hopf_part :
    (Function.Bijective (hopfDiff 2 0 1 2 0) ∧
     (∀ r p q, (hopfDiff r (p + r) (q - r + 1) (p + r + r) (q - r + 1 - r + 1)).comp
        (hopfDiff r p q (p + r) (q - r + 1)) = 0) ∧
     (∀ k : ℕ, k ≤ 1 → Function.Bijective (hopfEdge k)) ∧
     ¬ Function.Injective (hopfEdge 2) ∧
     ¬ Subsingleton (Fin (hopfDim 2 0 1) → ℤ)) := by
  have h201 : hopfDim 2 0 1 = 1 := by decide
  have h220 : hopfDim 2 2 0 = 1 := by decide
  have h200 : hopfDim 2 0 0 = 1 := by decide
  have h210 : hopfDim 2 1 0 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : ∀ v, hopfDiff 2 0 1 2 0 v = fun _ => v ⟨0, by rw [h201]; omega⟩ := by
      intro v
      unfold hopfDiff
      rw [dif_pos (by decide)]
      rfl
    constructor
    · intro v w h
      rw [hd, hd] at h
      funext i
      have hi : i = ⟨0, by rw [h201]; omega⟩ := by
        apply Fin.ext; have := i.isLt; simp; omega
      subst hi
      exact congrFun h ⟨0, by rw [h220]; omega⟩
    · intro w
      refine ⟨fun _ => w ⟨0, by rw [h220]; omega⟩, ?_⟩
      rw [hd]
      funext i
      have hi : i = ⟨0, by rw [h220]; omega⟩ := by
        apply Fin.ext; have := i.isLt; simp; omega
      rw [hi]
  · intro r p q
    by_cases hc : r = 2 ∧ p = 0 ∧ q = 1 ∧ p + r = 2 ∧ q - r + 1 = 0
    · have h2 : hopfDiff r (p + r) (q - r + 1) (p + r + r) (q - r + 1 - r + 1) = 0 := by
        unfold hopfDiff
        rw [dif_neg]
        rintro ⟨_, h, _⟩
        omega
      rw [h2, LinearMap.zero_comp]
    · have h1 : hopfDiff r p q (p + r) (q - r + 1) = 0 := by
        unfold hopfDiff
        rw [dif_neg]
        exact hc
      rw [h1, LinearMap.comp_zero]
  · intro k hk
    interval_cases k
    · have hd : ∀ v, hopfEdge 0 v = fun _ => v ⟨0, by simp [h200]⟩ := by
        intro v
        unfold hopfEdge
        rw [dif_pos rfl]
        rfl
      have ht : hopfTotalDim 0 = 1 := by decide
      have h00 : hopfDim 2 ((0 : ℕ) : ℤ) 0 = 1 := by decide
      constructor
      · intro v w h
        rw [hd, hd] at h
        funext i
        have hi : i = ⟨0, by simp [h200]⟩ := by
          apply Fin.ext; have := i.isLt; simp; omega
        subst hi
        exact congrFun h ⟨0, by rw [ht]; omega⟩
      · intro w
        refine ⟨fun _ => w ⟨0, by rw [ht]; omega⟩, ?_⟩
        rw [hd]
        funext i
        have hi : i = ⟨0, by rw [ht]; omega⟩ := by
          apply Fin.ext; have := i.isLt; simp; omega
        rw [hi]
    · have ht : hopfTotalDim 1 = 0 := by decide
      have h1 : hopfDim 2 ((1 : ℕ) : ℤ) 0 = 0 := by decide
      constructor
      · intro v w _
        funext i
        exact absurd i.isLt (by omega)
      · intro w
        refine ⟨0, ?_⟩
        funext i
        exact absurd i.isLt (by omega)
  · intro hinj
    have hz : hopfEdge 2 = 0 := by
      unfold hopfEdge
      rw [dif_neg (by norm_num)]
    have h2 : hopfDim 2 ((2 : ℕ) : ℤ) 0 = 1 := by decide
    have := @hinj (fun _ => 1) 0 (by rw [hz]; rfl)
    have := congrFun this ⟨0, by rw [h2]; omega⟩
    simp at this
  · intro hs
    have := hs.elim (fun _ => 1) 0
    have := congrFun this ⟨0, by rw [h201]; omega⟩
    simp at this

end OMA.S_mo_304060

theorem OMA.solution : type_of% @OMA.S_mo_304060.main :=
  ⟨fun {_} _ E _ _ d edgeStep H _ _ edgeInc G h1 h2 h3 h4 h5 h6 h7 h8 h9 n =>
    OMA.S_mo_304060.vb_part E d edgeStep H edgeInc G h1 h2 h3 h4 h5 h6 h7 h8 h9 n,
   OMA.S_mo_304060.hopf_part⟩
