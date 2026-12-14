import OMAStatements.S_mo_326134

namespace OMA.Mo326134Helper

private lemma quot_gluing {α : Type} (U : α → Prop) :
    let Rel : Bool × α → Bool × α → Prop := fun a b => a = b ∨ (a.2 = b.2 ∧ U a.2)
    let chart1 : α → Quot Rel := fun P => Quot.mk Rel (false, P)
    let chart2 : α → Quot Rel := fun P => Quot.mk Rel (true, P)
    let V₂ : Quot Rel → Prop := fun y => ∃ P : α, chart2 P = y
    (∀ P Q, chart1 P = chart1 Q → P = Q) ∧
    (∀ P : α, V₂ (chart1 P) ↔ U P) := by
  intro Rel chart1 chart2 V₂
  constructor
  · intro P Q hPQ
    let f : Quot Rel → α := Quot.lift Prod.snd (fun a b h => by
      rcases h with rfl | ⟨h, _⟩
      · rfl
      · exact h)
    exact congrArg f hPQ
  · intro P
    constructor
    · rintro ⟨Q, hQ⟩
      let g : Quot Rel → Prop := Quot.lift (fun x => x.1 = true ∨ U x.2) (fun a b h => by
        rcases h with rfl | ⟨h, ha⟩
        · rfl
        · have hb : U b.2 := h ▸ ha
          exact propext ⟨fun _ => Or.inr hb, fun _ => Or.inr ha⟩)
      have h1 : g (chart2 Q) := Or.inl rfl
      have h2 : g (chart1 P) := hQ ▸ h1
      rcases h2 with hft | hU
      · exact Bool.noConfusion hft
      · exact hU
    · intro hUP
      exact ⟨P, Quot.sound (Or.inr ⟨rfl, hUP⟩)⟩

private lemma list_le_foldr_max (L : List Nat) : ∀ n ∈ L, n ≤ L.foldr max 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih n ht) (Nat.le_max_right _ _)

end OMA.Mo326134Helper

open OMA.Mo326134Helper

theorem OMA.solution : type_of% @OMA.S_mo_326134.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X Y AffX AffY f hAff V hV
    exact ⟨fun x => V (f x), hAff V hV, fun _ hx => hx⟩
  · intro X Y Z AffX AffY AffZ f g hf hg W hW
    rcases hg W hW with ⟨V, hV, hWV⟩
    rcases hf V hV with ⟨U, hU, hVU⟩
    exact ⟨U, hU, fun x hx => hVU x (hWV (f x) hx)⟩
  · intro X Y AffX AffY f hExt hAffY
    constructor
    · intro hP
      rcases hP (fun _ => True) hAffY with ⟨U, hU, hTU⟩
      exact hExt U (fun _ => True) (fun x => ⟨fun _ => trivial, fun _ => hTU x trivial⟩) hU
    · intro hAffX V _
      exact ⟨fun _ => True, hAffX, fun _ _ => trivial⟩
  · intro X Y OpenX AffX OpenY AffY f hAffOpen hPreOpen IsQC hP hQC V hV
    rcases hP V hV with ⟨U, hU, hVU⟩
    exact ⟨U, hU, hPreOpen V (hAffOpen V hV), hVU, hQC V hV⟩
  · intro K zeroK oneK addK mulK hAddZero hMulZeroL hMulZeroR hOneNeZero hDomain
    intro Poly2 FinPoly zeroP oneP xPoly yPoly addP mulP IsPrimeP SpecA2 U_punct
    intro LocX LocY LocXY FinLocX FinLocY toLocX toLocY locXtoXY locYtoXY
    have hm0 : ∃ m0 : SpecA2, ¬ U_punct m0 := by
      let origin : Poly2 → Prop := fun p => p (0, 0) = zeroK
      have hprime : IsPrimeP origin := by
        refine ⟨rfl, hOneNeZero, ?_, ?_⟩
        · intro p q hp hq
          change addK (p (0, 0)) (q (0, 0)) = zeroK
          rw [hp, hq, hAddZero]
        · intro p q
          change addK zeroK (addK zeroK (mulK (p (0, 0)) (q (0, 0)))) = zeroK ↔
            p (0, 0) = zeroK ∨ q (0, 0) = zeroK
          rw [hAddZero, hAddZero]
          refine ⟨hDomain _ _, ?_⟩
          rintro (hp | hq)
          · rw [hp, hMulZeroL]
          · rw [hq, hMulZeroR]
      refine ⟨⟨origin, hprime⟩, ?_⟩
      rintro (hx | hy)
      · exact hx rfl
      · exact hy rfl
    constructor
    · refine ⟨?_, ?_, hm0⟩
      · intro p
        funext ⟨i, j⟩
        by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j <;>
          simp [locXtoXY, locYtoXY, toLocX, toLocY, hi, hj]
      · intro s t hst
        let p : Poly2 := fun ij => s ((ij.1 : Int), ij.2)
        refine ⟨p, ?_, ?_, ?_, ?_⟩
        · funext ⟨i, j⟩
          by_cases hi : 0 ≤ i
          · simp [toLocX, p, hi, Int.toNat_of_nonneg hi]
          · have h := congrFun hst (i, (j : Int))
            simpa [locXtoXY, locYtoXY, toLocX, hi] using h.symm
        · funext ⟨i, j⟩
          have h := congrFun hst ((i : Int), j)
          simpa [locXtoXY, locYtoXY, toLocY, p] using h
        · intro q hqx _
          funext ⟨i, j⟩
          have h := congrFun hqx ((i : Int), j)
          simpa [toLocX, p] using h
        · rintro ⟨N, hN⟩ _
          exact ⟨N, fun i j hij => hN (i : Int) j (by simpa using hij)⟩
    · have hgl := quot_gluing U_punct
      rcases hm0 with ⟨m0, hm0⟩
      exact ⟨hgl.1, hgl.2, m0, fun h => hm0 ((hgl.2 m0).mp h)⟩
  · intro R zeroR oneR addR mulR IsPrimeR SpecR D idem pt W
    have hpoints : ∀ n : Nat, ∃ pn : SpecR, pn.1 = pt n ∧
        ∀ P : SpecR, D (idem n) P ↔ P = pn := by
      intro n
      have hprime : IsPrimeR (pt n) := by
        refine ⟨rfl, Bool.noConfusion, ?_, ?_⟩
        · intro a b ha hb
          change xor (a n) (b n) = false
          rw [ha, hb]
          rfl
        · intro a b
          change (a n && b n) = false ↔ a n = false ∨ b n = false
          cases a n <;> cases b n <;> decide
      let pn : SpecR := ⟨pt n, hprime⟩
      refine ⟨pn, rfl, fun P => ?_⟩
      constructor
      · intro hD
        apply Subtype.ext
        funext s
        apply propext
        constructor
        · intro hPs
          cases hsn : s n with
          | false => exact hsn
          | true =>
            have hmul : mulR s (idem n) = idem n := by
              funext k
              dsimp [mulR, idem]
              by_cases hk : k = n
              · subst hk
                simp [hsn]
              · simp [hk]
            have hPmul := (P.2.2.2.2 s (idem n)).mpr (Or.inl hPs)
            rw [hmul] at hPmul
            exact False.elim (hD hPmul)
        · intro hsn
          change s n = false at hsn
          have hmul : mulR s (idem n) = zeroR := by
            funext k
            dsimp [mulR, idem, zeroR]
            by_cases hk : k = n
            · subst hk
              simp [hsn]
            · simp [hk]
          have hPmul : P.1 (mulR s (idem n)) := by
            rw [hmul]
            exact P.2.1
          rcases (P.2.2.2.2 s (idem n)).mp hPmul with hPs | hPi
          · exact hPs
          · exact False.elim (hD hPi)
      · rintro rfl
        change ¬ (decide (n = n) = false)
        simp
    have hcover : ∀ L : List Nat, ∃ P : SpecR, W P ∧ ∀ n ∈ L, ¬ D (idem n) P := by
      intro L
      let m := L.foldr max 0 + 1
      rcases hpoints m with ⟨pm, hpm1, hpm2⟩
      refine ⟨pm, ⟨m, (hpm2 pm).mpr rfl⟩, fun n hn hD => ?_⟩
      have hne : m ≠ n := by
        have hle := list_le_foldr_max L n hn
        omega
      apply hD
      rw [hpm1]
      change decide (m = n) = false
      simp [hne]
    have hgl := quot_gluing W
    refine ⟨hpoints, hcover, hgl.1, hgl.2, fun L => ?_⟩
    rcases hcover L with ⟨P, hWP, hnot⟩
    exact ⟨P, (hgl.2 P).mpr hWP, hnot⟩
  · intro X Y OpenY AffX AffY f hInter hAffOpen hP Sec res hResId hResComp y V₀ hAffV₀ hV₀y
    have hOpenV₀ : OpenY V₀ := hAffOpen V₀ hAffV₀
    rcases hP V₀ hAffV₀ with ⟨U₀, hAffU₀, hV₀U₀⟩
    refine ⟨U₀, hAffU₀, hV₀U₀, ?_⟩
    intro FullPair FullEq ChartPair ChartEq
    let shrink : FullPair → ChartPair := fun p =>
      ⟨⟨fun z => p.1.1 z ∧ V₀ z, hInter p.1.1 V₀ p.1.2.1 hOpenV₀,
        ⟨p.1.2.2, hV₀y⟩, fun _ h => h.2⟩, res (fun _ h => h.1) p.2⟩
    let forget : ChartPair → FullPair := fun p => ⟨⟨p.1.1, p.1.2.1, p.1.2.2.1⟩, p.2⟩
    let toChart : Quot FullEq → Quot ChartEq :=
      Quot.lift (fun p => Quot.mk ChartEq (shrink p)) (fun p q h => by
        rcases h with ⟨W, hWo, hWy, hW1, hW2, hEq⟩
        apply Quot.sound
        refine ⟨fun z => W z ∧ V₀ z, hInter W V₀ hWo hOpenV₀, ⟨hWy, hV₀y⟩,
          fun z hz => ⟨hW1 z hz.1, hz.2⟩, fun z hz => ⟨hW2 z hz.1, hz.2⟩, ?_⟩
        have h := congrArg (res (U₂ := fun x => W (f x) ∧ V₀ (f x)) (fun _ hx => hx.1)) hEq
        rw [hResComp, hResComp] at h
        dsimp [shrink]
        rw [hResComp, hResComp]
        exact h)
    let ofChart : Quot ChartEq → Quot FullEq :=
      Quot.lift (fun p => Quot.mk FullEq (forget p)) (fun p q h => by
        rcases h with ⟨W, hWo, hWy, hW1, hW2, hEq⟩
        exact Quot.sound ⟨W, hWo, hWy, hW1, hW2, hEq⟩)
    refine ⟨toChart, ofChart, ?_, ?_⟩
    · intro g
      refine Quot.ind (β := fun g => ofChart (toChart g) = g) (fun p => ?_) g
      change Quot.mk FullEq (forget (shrink p)) = Quot.mk FullEq p
      apply Quot.sound
      refine ⟨fun z => p.1.1 z ∧ V₀ z, hInter p.1.1 V₀ p.1.2.1 hOpenV₀, ⟨p.1.2.2, hV₀y⟩,
        fun _ h => h, fun _ h => h.1, ?_⟩
      exact hResId _ _
    · intro g
      refine Quot.ind (β := fun g => toChart (ofChart g) = g) (fun p => ?_) g
      change Quot.mk ChartEq (shrink (forget p)) = Quot.mk ChartEq p
      apply Quot.sound
      refine ⟨fun z => p.1.1 z ∧ V₀ z, hInter p.1.1 V₀ p.1.2.1 hOpenV₀, ⟨p.1.2.2.1, hV₀y⟩,
        fun _ h => h, fun _ h => h.1, ?_⟩
      exact hResId _ _
