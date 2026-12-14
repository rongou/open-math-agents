import OMAStatements.S_arxiv_2107_09272

open OMA.S_arxiv_2107_09272

namespace OMA.P_arxiv_2107_09272

noncomputable def ext {D : Type*} (j : D → ℝ) (s : D → D) (x : ℝ) : ℝ :=
  sSup ((fun d => j (s d)) '' {d | j d ≤ x})

lemma uniq {D : Type*} (j : D → ℝ) (hd : ∀ a b : ℝ, a < b → ∃ d, a < j d ∧ j d < b)
    (s : D → D) (hs : Function.Surjective s) (F1 F2 : ℝ → ℝ) (h1 : Monotone F1)
    (h2 : Monotone F2) (e1 : ∀ d, F1 (j d) = j (s d)) (e2 : ∀ d, F2 (j d) = j (s d)) :
    F1 = F2 := by
  have key : ∀ (A B : ℝ → ℝ), Monotone A → Monotone B → (∀ d, A (j d) = j (s d)) →
      (∀ d, B (j d) = j (s d)) → ∀ x, ¬ A x < B x := by
    intro A B hA hB eA eB x hx
    obtain ⟨d, hd1, hd2⟩ := hd _ _ hx
    obtain ⟨c, rfl⟩ := hs d
    rcases le_total (j c) x with hc | hc
    · have := hA hc
      rw [eA] at this
      linarith
    · have := hB hc
      rw [eB] at this
      linarith
  funext x
  rcases lt_trichotomy (F1 x) (F2 x) with h | h | h
  · exact absurd h (key F1 F2 h1 h2 e1 e2 x)
  · exact h
  · exact absurd h (key F2 F1 h2 h1 e2 e1 x)

section
variable {D : Type*} [LinearOrder D] (j : D → ℝ) (hj : StrictMono j)
  (hd : ∀ a b : ℝ, a < b → ∃ d, a < j d ∧ j d < b) (s : D → D) (hs : Monotone s)
include hj hd hs

lemma bdd (x : ℝ) : BddAbove ((fun d => j (s d)) '' {d | j d ≤ x}) := by
  obtain ⟨d', h1, _⟩ := hd x (x + 1) (by linarith)
  refine ⟨j (s d'), ?_⟩
  rintro _ ⟨d, hdx, rfl⟩
  have : d ≤ d' := hj.le_iff_le.mp (le_trans hdx h1.le)
  exact hj.monotone (hs this)

lemma nonem (x : ℝ) : ((fun d => j (s d)) '' {d | j d ≤ x}).Nonempty := by
  obtain ⟨d', _, h2⟩ := hd (x - 1) x (by linarith)
  exact ⟨_, d', h2.le, rfl⟩

lemma ext_mono : Monotone (ext j s) := by
  intro x y hxy
  apply csSup_le_csSup (bdd j hj hd s hs y) (nonem j hj hd s hs x)
  apply Set.image_mono
  intro d hdx
  exact le_trans hdx hxy

lemma ext_apply (d : D) : ext j s (j d) = j (s d) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨d, show j d ≤ j d from le_refl _, rfl⟩, ?_⟩
  rintro _ ⟨d', hd', rfl⟩
  exact hj.monotone (hs (hj.le_iff_le.mp hd'))
end

end OMA.P_arxiv_2107_09272

open OMA.P_arxiv_2107_09272 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09272.main := by
  intro G _ _ _ hG
  haveI : Countable (G ×ₗ ℚ) := inferInstanceAs (Countable (G × ℚ))
  haveI : Nonempty (G ×ₗ ℚ) := ⟨toLex (1, 0)⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (G ×ₗ ℚ) ℚ
  let j : G ×ₗ ℚ → ℝ := fun p => ((e p : ℚ) : ℝ)
  have hj : StrictMono j := fun a b h => Rat.cast_strictMono (e.strictMono h)
  have hd : ∀ a b : ℝ, a < b → ∃ d, a < j d ∧ j d < b := by
    intro a b hab
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨e.symm q, by simpa [j] using h1, by simpa [j] using h2⟩
  let σ : G → G ×ₗ ℚ → G ×ₗ ℚ := fun g p => toLex (g * (ofLex p).1, (ofLex p).2)
  have σmono : ∀ g, StrictMono (σ g) := by
    intro g a b hab
    simp only [σ]
    rw [Prod.Lex.toLex_lt_toLex]
    have hab' : toLex (ofLex a) < toLex (ofLex b) := hab
    rw [Prod.Lex.toLex_lt_toLex] at hab'
    rcases hab' with h | ⟨h1, h2⟩
    · exact Or.inl ((hG g) h)
    · exact Or.inr ⟨by rw [h1], h2⟩
  have σmul : ∀ g h p, σ (g * h) p = σ g (σ h p) := by
    intro g h p
    simp [σ, mul_assoc]
  have σone : ∀ p, σ 1 p = p := by
    intro p
    simp [σ]
  have σsurj : ∀ g, Function.Surjective (σ g) := by
    intro g p
    refine ⟨σ g⁻¹ p, ?_⟩
    rw [← σmul, mul_inv_cancel, σone]
  have hm : ∀ g, Monotone (ext j (σ g)) := fun g => ext_mono j hj hd (σ g) (σmono g).monotone
  have ha : ∀ g d, ext j (σ g) (j d) = j (σ g d) :=
    fun g d => ext_apply j hj hd (σ g) (σmono g).monotone d
  have hcomp : ∀ g h, ext j (σ (g * h)) = ext j (σ g) ∘ ext j (σ h) := by
    intro g h
    apply uniq j hd (σ (g * h)) (σsurj _) _ _ (hm _) ((hm g).comp (hm h))
    · intro d; exact ha _ d
    · intro d; simp only [Function.comp_apply]; rw [ha, ha, σmul]
  have hone : ext j (σ 1) = id := by
    apply uniq j hd id Function.surjective_id _ _ (hm 1) monotone_id
    · intro d; rw [ha, σone]; rfl
    · intro d; rfl
  have hinv : ∀ g, ext j (σ g⁻¹) ∘ ext j (σ g) = id := by
    intro g
    rw [← hcomp, inv_mul_cancel, hone]
  have hinv' : ∀ g, ext j (σ g) ∘ ext j (σ g⁻¹) = id := by
    intro g
    rw [← hcomp, mul_inv_cancel, hone]
  let ρ : G → ℝ ≃o ℝ := fun g =>
    Equiv.toOrderIso
      { toFun := ext j (σ g)
        invFun := ext j (σ g⁻¹)
        left_inv := fun x => congrFun (hinv g) x
        right_inv := fun x => congrFun (hinv' g) x } (hm g) (hm g⁻¹)
  have hρ : ∀ g x, ρ g x = ext j (σ g) x := fun _ _ => rfl
  let N : ℝ := j (toLex (1, 0))
  have hN : ∀ g, ρ g N = j (toLex (g, 0)) := by
    intro g
    rw [hρ, ha]
    simp [σ]
  have horb : ∀ g h, ρ g N < ρ h N ↔ g < h := by
    intro g h
    rw [hN, hN, hj.lt_iff_lt, Prod.Lex.toLex_lt_toLex]
    simp
  refine ⟨ρ, N, ?_, ?_, ?_, horb⟩
  · intro g h hgh
    have hE : ρ g N = ρ h N := by rw [hgh]
    rcases lt_trichotomy g h with H | H | H
    · exact absurd hE (ne_of_lt ((horb g h).mpr H))
    · exact H
    · exact absurd hE (ne_of_gt ((horb h g).mpr H))
  · intro x
    rw [hρ, hone]; rfl
  · intro g h x
    rw [hρ, hρ, hρ, hcomp]; rfl
