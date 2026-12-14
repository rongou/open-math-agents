import OMAStatements.S_mo_415783
import Mathlib
-- Credit: @pankajarm
-- Part 1 follows Deligne's argument (letter of Nov 30, 2011, appended to Deligne-Milne).

namespace OMA.S_mo_415783.Pf

theorem dir_min (X : NoethT1Space) (F : (X.Carrier → Prop) → Prop) (hne : ∃ S, F S)
    (hcl : ∀ S, F S → X.IsClosed S)
    (hdir : ∀ S1 S2, F S1 → F S2 → ∃ S3, F S3 ∧ (∀ x, S3 x → S1 x) ∧ (∀ x, S3 x → S2 x)) :
    ∃ M, F M ∧ ∀ S, F S → ∀ x, M x → S x := by
  obtain ⟨M, hM, hmin⟩ := X.noetherian F hne hcl
  refine ⟨M, hM, fun S hS x hx => ?_⟩
  obtain ⟨S3, h3, h3M, h3S⟩ := hdir M S hM hS
  exact h3S x (hmin S3 h3 h3M x hx)

theorem closed_inter (X : NoethT1Space) (P Q : X.Carrier → Prop) (hP : X.IsClosed P)
    (hQ : X.IsClosed Q) : X.IsClosed (fun x => P x ∧ Q x) := by
  have h := X.closed_sInter (fun T => T = P ∨ T = Q) (by
    rintro T (rfl | rfl)
    · exact hP
    · exact hQ)
  convert h using 1
  funext x
  apply propext
  constructor
  · rintro ⟨h1, h2⟩ T (rfl | rfl)
    · exact h1
    · exact h2
  · intro h
    exact ⟨h P (Or.inl rfl), h Q (Or.inr rfl)⟩

structure GoodFam {I : DirectedPreorder} (S : ClosedContInvSystem I) where
  A : ∀ i : I.Idx, (S.space i).Carrier → Prop
  closed : ∀ i, (S.space i).IsClosed (A i)
  nonempty : ∀ i, ∃ x, A i x
  compat : ∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier), A j x → A i (S.map hij x)

instance goodFamPreorder {I : DirectedPreorder} (S : ClosedContInvSystem I) :
    Preorder (GoodFam S) where
  le A B := ∀ i x, B.A i x → A.A i x
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 i x h := h1 i x (h2 i x h)

theorem le_def {I : DirectedPreorder} {S : ClosedContInvSystem I} (A B : GoodFam S) :
    A ≤ B ↔ ∀ i x, B.A i x → A.A i x := Iff.rfl

theorem exists_max {I : DirectedPreorder} (S : ClosedContInvSystem I) :
    ∃ m : GoodFam S, IsMax m := by
  apply zorn_le
  intro c hc
  by_cases hce : c = ∅
  · subst hce
    refine ⟨⟨fun _ _ => True, fun i => (S.space i).closed_univ, fun i => ?_, fun _ _ _ => trivial⟩,
      fun z hz => absurd hz (Set.notMem_empty z)⟩
    obtain ⟨x⟩ := (S.space i).nonempty
    exact ⟨x, trivial⟩
  obtain ⟨G0, hG0⟩ := Set.nonempty_iff_ne_empty.mpr hce
  let B : ∀ i : I.Idx, (S.space i).Carrier → Prop :=
    fun i x => ∀ T, (∃ G ∈ c, G.A i = T) → T x
  have hB : ∀ i, ∃ x, B i x := by
    intro i
    obtain ⟨M, ⟨G, hG, rfl⟩, hM⟩ := dir_min (S.space i) (fun T => ∃ G ∈ c, G.A i = T)
      ⟨_, G0, hG0, rfl⟩ (by rintro T ⟨G, _, rfl⟩; exact G.closed i) (by
        rintro T1 T2 ⟨G1, h1, rfl⟩ ⟨G2, h2, rfl⟩
        rcases hc.total h1 h2 with h | h
        · exact ⟨G2.A i, ⟨G2, h2, rfl⟩, fun x hx => h i x hx, fun x hx => hx⟩
        · exact ⟨G1.A i, ⟨G1, h1, rfl⟩, fun x hx => hx, fun x hx => h i x hx⟩)
    obtain ⟨x, hx⟩ := G.nonempty i
    exact ⟨x, fun T hT => hM T hT x hx⟩
  refine ⟨⟨B, fun i => (S.space i).closed_sInter _ (by rintro T ⟨G, _, rfl⟩; exact G.closed i),
    hB, ?_⟩, ?_⟩
  · rintro i j hij x hx T ⟨G, hG, rfl⟩
    exact G.compat hij x (hx _ ⟨G, hG, rfl⟩)
  · intro G hG i x hx
    exact hx _ ⟨G, hG, rfl⟩

theorem surj_of_max {I : DirectedPreorder} {S : ClosedContInvSystem I} (m : GoodFam S)
    (hm : IsMax m) {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier) (hy : m.A i y) :
    ∃ x, m.A j x ∧ S.map hij x = y := by
  let A' : ∀ i : I.Idx, (S.space i).Carrier → Prop := fun i y =>
    ∀ T, (∃ j, ∃ h : I.le i j, T = fun y => ∃ x, m.A j x ∧ S.map h x = y) → T y
  have hcl : ∀ i, (S.space i).IsClosed (A' i) := fun i =>
    (S.space i).closed_sInter _ (by
      rintro T ⟨j, h, rfl⟩
      exact S.map_closed h _ (m.closed j))
  have hne : ∀ i, ∃ x, A' i x := by
    intro i
    obtain ⟨M, ⟨j, h, rfl⟩, hM⟩ := dir_min (S.space i)
      (fun T => ∃ j, ∃ h : I.le i j, T = fun y => ∃ x, m.A j x ∧ S.map h x = y)
      ⟨_, i, I.le_refl i, rfl⟩
      (by rintro T ⟨j, h, rfl⟩; exact S.map_closed h _ (m.closed j))
      (by
        rintro T1 T2 ⟨j1, h1, rfl⟩ ⟨j2, h2, rfl⟩
        obtain ⟨k, hk1, hk2⟩ := I.directed j1 j2
        refine ⟨_, ⟨k, I.le_trans h1 hk1, rfl⟩, ?_, ?_⟩
        · rintro y ⟨x, hx, rfl⟩
          refine ⟨S.map hk1 x, m.compat hk1 x hx, ?_⟩
          rw [S.map_comp]
        · rintro y ⟨x, hx, rfl⟩
          refine ⟨S.map hk2 x, m.compat hk2 x hx, ?_⟩
          rw [S.map_comp])
    obtain ⟨x, hx⟩ := m.nonempty j
    exact ⟨S.map h x, fun T hT => hM T hT _ ⟨x, hx, rfl⟩⟩
  have hcomp : ∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
      A' j x → A' i (S.map hij x) := by
    rintro i j hij x hx T ⟨k, hk, rfl⟩
    obtain ⟨n, hjn, hkn⟩ := I.directed j k
    obtain ⟨z, hz, rfl⟩ := hx _ ⟨n, hjn, rfl⟩
    refine ⟨S.map hkn z, m.compat hkn z hz, ?_⟩
    rw [S.map_comp, S.map_comp]
  let b : GoodFam S := ⟨A', hcl, hne, hcomp⟩
  have hmb : m ≤ b := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy _ ⟨i, I.le_refl i, rfl⟩
    rw [S.map_refl]
    exact hx
  exact hm hmb i y hy _ ⟨j, hij, rfl⟩

theorem single_of_max {I : DirectedPreorder} {S : ClosedContInvSystem I} (m : GoodFam S)
    (hm : IsMax m) (i0 : I.Idx) (x0 y : (S.space i0).Carrier) (hx0 : m.A i0 x0)
    (hy : m.A i0 y) : y = x0 := by
  let Tf : ∀ (k j : I.Idx) (hk : I.le k j) (h0 : I.le i0 j), (S.space k).Carrier → Prop :=
    fun k j hk h0 y => ∃ z, (m.A j z ∧ S.map h0 z = x0) ∧ S.map hk z = y
  have hTcl : ∀ k j hk h0, (S.space k).IsClosed (Tf k j hk h0) := by
    intro k j hk h0
    apply S.map_closed hk
    apply closed_inter _ _ _ (m.closed j)
    exact S.map_continuous h0 (fun y => y = x0) ((S.space i0).closed_singleton x0)
  let A'' : ∀ k : I.Idx, (S.space k).Carrier → Prop := fun k y =>
    ∀ T, (∃ j, ∃ hk : I.le k j, ∃ h0 : I.le i0 j, T = Tf k j hk h0) → T y
  have hcl : ∀ k, (S.space k).IsClosed (A'' k) := fun k =>
    (S.space k).closed_sInter _ (by
      rintro T ⟨j, hk, h0, rfl⟩
      exact hTcl k j hk h0)
  have hne : ∀ k, ∃ x, A'' k x := by
    intro k
    obtain ⟨j0, hkj0, hij0⟩ := I.directed k i0
    obtain ⟨M, ⟨j, hk, h0, rfl⟩, hM⟩ := dir_min (S.space k)
      (fun T => ∃ j, ∃ hk : I.le k j, ∃ h0 : I.le i0 j, T = Tf k j hk h0)
      ⟨_, j0, hkj0, hij0, rfl⟩
      (by rintro T ⟨j, hk, h0, rfl⟩; exact hTcl k j hk h0)
      (by
        rintro T1 T2 ⟨j1, hk1, h01, rfl⟩ ⟨j2, hk2, h02, rfl⟩
        obtain ⟨n, hn1, hn2⟩ := I.directed j1 j2
        refine ⟨_, ⟨n, I.le_trans hk1 hn1, I.le_trans h01 hn1, rfl⟩, ?_, ?_⟩
        · rintro y ⟨z, ⟨hz, hz0⟩, rfl⟩
          refine ⟨S.map hn1 z, ⟨m.compat hn1 z hz, ?_⟩, ?_⟩
          · rw [S.map_comp]; exact hz0
          · rw [S.map_comp]
        · rintro y ⟨z, ⟨hz, hz0⟩, rfl⟩
          refine ⟨S.map hn2 z, ⟨m.compat hn2 z hz, ?_⟩, ?_⟩
          · rw [S.map_comp]; exact hz0
          · rw [S.map_comp])
    obtain ⟨z, hz, hz0⟩ := surj_of_max m hm h0 x0 hx0
    exact ⟨S.map hk z, fun T hT => hM T hT _ ⟨z, ⟨hz, hz0⟩, rfl⟩⟩
  have hcomp : ∀ {k k' : I.Idx} (hkk : I.le k' k) (x : (S.space k).Carrier),
      A'' k x → A'' k' (S.map hkk x) := by
    rintro k k' hkk x hx T ⟨j, hk, h0, rfl⟩
    obtain ⟨n, hjn, hkn⟩ := I.directed j k
    obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hx _ ⟨n, hkn, I.le_trans h0 hjn, rfl⟩
    refine ⟨S.map hjn z, ⟨m.compat hjn z hz, ?_⟩, ?_⟩
    · rw [S.map_comp]; exact hz0
    · rw [S.map_comp, S.map_comp]
  let b : GoodFam S := ⟨A'', hcl, hne, hcomp⟩
  have hmb : m ≤ b := by
    intro k y hy
    obtain ⟨j, hk, h0⟩ := I.directed k i0
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hy _ ⟨j, hk, h0, rfl⟩
    exact m.compat hk z hz
  obtain ⟨z, ⟨_, hz0⟩, hzy⟩ := hm hmb i0 y hy _ ⟨i0, I.le_refl i0, I.le_refl i0, rfl⟩
  rw [S.map_refl] at hz0 hzy
  rw [← hzy, hz0]

theorem part1 (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    (∃ A : ∀ i : I.Idx, (S.space i).Carrier → Prop,
        (∀ i, (S.space i).IsClosed (A i)) ∧
        (∀ i, ∃ x, A i x) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
          A j x → A i (S.map hij x)) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
          A i y → ∃ x, A j x ∧ S.map hij x = y) ∧
        (∀ i x y, A i x → A i y → x = y)) ∧
      (∃ x : ∀ i : I.Idx, (S.space i).Carrier, IsCompatibleSection S x) := by
  obtain ⟨m, hm⟩ := exists_max S
  refine ⟨⟨m.A, m.closed, m.nonempty, fun hij x hx => m.compat hij x hx,
    fun hij y hy => surj_of_max m hm hij y hy,
    fun i x y hx hy => (single_of_max m hm i y x hy hx)⟩, ?_⟩
  choose x hx using m.nonempty
  refine ⟨x, fun {i j} hij => ?_⟩
  exact single_of_max m hm i (x i) _ (hx i) (m.compat hij _ (hx j))

theorem part2 (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) (X : T.Obj) :
    ∃ ω' : T.Fib (T.adjoin α X) (T.adjoin_subcat α X hα),
      T.res hα (T.adjoin_subcat α X hα) (T.le_adjoin α X) ω' = ω := by
  obtain ⟨_, x, hx⟩ := part1 _ (T.ext_system α hα ω X)
  exact T.ext_glue α hα ω X x hx

structure Ext (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) where
  β : T.Obj → Prop
  hβ : T.IsTannSubcat β
  hαβ : ∀ x, α x → β x
  ωβ : T.Fib β hβ
  hres : T.res hα hβ hαβ ωβ = ω

instance extPreorder (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) : Preorder (Ext T α hα ω) where
  le E F := ∃ h : ∀ x, E.β x → F.β x, T.res E.hβ F.hβ h F.ωβ = E.ωβ
  le_refl E := ⟨fun _ hx => hx, T.res_refl E.hβ E.ωβ⟩
  le_trans E F G := by
    rintro ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨fun x hx => h2 x (h1 x hx), ?_⟩
    rw [← T.res_comp E.hβ F.hβ G.hβ h1 h2, e2, e1]

theorem part3a (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
    (ω : T.Fib α hα) :
    ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
      T.res hα T.univ_subcat (fun _ _ => trivial) ω_top = ω := by
  have hz : ∃ m : Ext T α hα ω, IsMax m := by
    apply zorn_le
    intro c hc
    by_cases hce : c = ∅
    · subst hce
      exact ⟨⟨α, hα, fun _ hx => hx, ω, T.res_refl hα ω⟩,
        fun z hz => absurd hz (Set.notMem_empty z)⟩
    obtain ⟨E0, hE0⟩ := Set.nonempty_iff_ne_empty.mpr hce
    obtain ⟨hU, ωU, hglue⟩ := T.chain_glue c ⟨⟨E0, hE0⟩⟩ (fun j => j.1.β) (fun j => j.1.hβ)
      (fun j => j.1.ωβ)
      (by
        intro j1 j2
        rcases hc.total j1.2 j2.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h)
      (by
        intro j1 j2 h
        rcases hc.total j1.2 j2.2 with ⟨h', e⟩ | ⟨h', e⟩
        · exact e
        · rw [← e, T.res_comp, T.res_refl])
    refine ⟨⟨fun x => ∃ j : c, j.1.β x, hU, fun x hx => ⟨⟨E0, hE0⟩, E0.hαβ x hx⟩, ωU, ?_⟩, ?_⟩
    · have := hglue ⟨E0, hE0⟩
      rw [← T.res_comp hα E0.hβ hU E0.hαβ (fun x hx => ⟨⟨E0, hE0⟩, hx⟩) ωU, this]
      exact E0.hres
    · intro z hz
      exact ⟨fun x hx => ⟨⟨z, hz⟩, hx⟩, hglue ⟨z, hz⟩⟩
  obtain ⟨m, hm⟩ := hz
  have hall : ∀ X, m.β X := by
    intro X
    obtain ⟨ω', hω'⟩ := part2 T m.β m.hβ m.ωβ X
    let F : Ext T α hα ω := ⟨T.adjoin m.β X, T.adjoin_subcat m.β X m.hβ,
      fun x hx => T.le_adjoin m.β X x (m.hαβ x hx), ω', by
        rw [← T.res_comp hα m.hβ _ m.hαβ (T.le_adjoin m.β X), hω']
        exact m.hres⟩
    obtain ⟨h, _⟩ := hm (show m ≤ F from ⟨T.le_adjoin m.β X, hω'⟩)
    exact h X (T.mem_adjoin m.β X)
  refine ⟨T.res T.univ_subcat m.hβ (fun x _ => hall x) m.ωβ, ?_⟩
  rw [T.res_comp]
  exact m.hres

end OMA.S_mo_415783.Pf

open OMA.S_mo_415783 in
theorem OMA.solution : type_of% @OMA.S_mo_415783.main := by
  refine ⟨fun I S => OMA.S_mo_415783.Pf.part1 I S, fun T α hα ω X => OMA.S_mo_415783.Pf.part2 T α hα ω X,
    fun T => ⟨fun α hα ω => OMA.S_mo_415783.Pf.part3a T α hα ω, ?_⟩, ?_⟩
  · obtain ⟨ω0⟩ := T.fingen_neutral T.base T.base_fingen
    obtain ⟨ωt, _⟩ := OMA.S_mo_415783.Pf.part3a T _ _ ω0
    exact ⟨ωt⟩
  · rintro ⟨x, h1, h2⟩
    have a := h2 (Nat.zero_le (x 0 + 1))
    have b := h1 (x 0 + 1)
    omega
