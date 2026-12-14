import OMAStatements.S_mo_336924

namespace OMA.P_mo_336924

open OMA.S_mo_336924

/-! ### Part 0: Basic σ-algebra, measurable map, and finite-cardinality helpers -/

private noncomputable def propToBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem propToBool_eq_true (P : Prop) : propToBool P = true ↔ P := by
  unfold propToBool
  by_cases h : P
  · simp [h]
  · simp [h]

private theorem meas_ext {X : MeasSpace} {S T : X.Elem → Prop}
    (h : ∀ x, S x ↔ T x) (hS : X.Meas S) : X.Meas T := by
  have hEq : S = T := funext (fun x => propext (h x))
  exact hEq ▸ hS

private theorem meas_univ (X : MeasSpace) : X.Meas (fun _ => True) :=
  meas_ext (fun _ => ⟨fun _ => trivial, fun _ h => h⟩) (X.meas_compl X.meas_empty)

private theorem meas_inter {X : MeasSpace} {S T : X.Elem → Prop}
    (hS : X.Meas S) (hT : X.Meas T) : X.Meas (fun x => S x ∧ T x) := by
  let f : Nat → X.Elem → Prop := fun n =>
    if n = 0 then (fun x => ¬ S x) else (fun x => ¬ T x)
  have hf : ∀ n, X.Meas (f n) := by
    intro n
    by_cases hn : n = 0
    · simp only [f, hn, ↓reduceIte]; exact X.meas_compl hS
    · simp only [f, hn, ↓reduceIte]; exact X.meas_compl hT
  refine meas_ext (fun x => ?_) (X.meas_compl (X.meas_iUnion hf))
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun hns => h ⟨0, by simp [f, hns]⟩)
    · exact Classical.byContradiction (fun hnt => h ⟨1, by simp [f, hnt]⟩)
  · rintro ⟨hs, ht⟩ ⟨n, hn⟩
    by_cases h0 : n = 0
    · simp only [f, h0, ↓reduceIte] at hn; exact hn hs
    · simp only [f, h0, ↓reduceIte] at hn; exact hn ht

private theorem meas_fin_inter {X : MeasSpace} :
    ∀ (n : Nat) (f : Fin n → X.Elem → Prop),
      (∀ i, X.Meas (f i)) → X.Meas (fun x => ∀ i, f i x)
  | 0, _, _ =>
      meas_ext (fun _ => ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩) (meas_univ X)
  | n + 1, f, hf => by
      have hLast : X.Meas (f ⟨n, Nat.lt_succ_self n⟩) := hf ⟨n, Nat.lt_succ_self n⟩
      have hInit : X.Meas (fun x => ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x) :=
        meas_fin_inter n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      refine meas_ext (fun x => ?_) (meas_inter hInit hLast)
      constructor
      · rintro ⟨hI, hL⟩ ⟨k, hk⟩
        by_cases hkn : k < n
        · exact hI ⟨k, hkn⟩
        · have heq : k = n := by omega
          subst heq
          exact hL
      · intro hall
        exact ⟨fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hall ⟨n, Nat.lt_succ_self n⟩⟩

private theorem meas_fin_union {X : MeasSpace} {n : Nat}
    (f : Fin n → X.Elem → Prop) (hf : ∀ i, X.Meas (f i)) :
    X.Meas (fun x => ∃ i, f i x) := by
  let g : Nat → X.Elem → Prop := fun k =>
    if h : k < n then f ⟨k, h⟩ else fun _ => False
  have hg : ∀ k, X.Meas (g k) := by
    intro k
    by_cases h : k < n
    · simp only [g, h, ↓reduceDIte]; exact hf ⟨k, h⟩
    · simp only [g, h, ↓reduceDIte]; exact X.meas_empty
  refine meas_ext (fun x => ?_) (X.meas_iUnion hg)
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k < n
    · simp only [g, h, ↓reduceDIte] at hk; exact ⟨⟨k, h⟩, hk⟩
    · simp only [g, h, ↓reduceDIte] at hk
  · rintro ⟨⟨k, h⟩, hk⟩
    exact ⟨k, by simp only [g, h, ↓reduceDIte]; exact hk⟩

private theorem meas_of_sigmaGen {X : MeasSpace} {β : Type} {G : (β → Prop) → Prop}
    (f : X.Elem → β) (hf : ∀ S, G S → X.Meas (fun x => S (f x)))
    {S : β → Prop} (hS : SigmaGen G S) : X.Meas (fun x => S (f x)) := by
  induction hS with
  | base hG => exact hf _ hG
  | empty => exact X.meas_empty
  | compl _ ih => exact X.meas_compl ih
  | iUnion _ ih => exact X.meas_iUnion ih

private theorem meas_bool_comp {X : MeasSpace} (f : X.Elem → Bool)
    (hf : X.Meas (fun x => f x = true)) (S : Bool → Prop) :
    X.Meas (fun x => S (f x)) := by
  by_cases ht : S true <;> by_cases hf0 : S false
  · refine meas_ext (fun x => ?_) (meas_univ X)
    cases hfx : f x <;> simp [ht, hf0]
  · refine meas_ext (fun x => ?_) hf
    cases hfx : f x <;> simp [ht, hf0]
  · refine meas_ext (fun x => ?_) (X.meas_compl hf)
    cases hfx : f x <;> simp [ht, hf0]
  · refine meas_ext (fun x => ?_) X.meas_empty
    cases hfx : f x <;> simp [ht, hf0]

private theorem homExt {X Y : MeasSpace} {f g : MeasHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [MeasHom.mk.injEq]
  exact funext h

private def homId (X : MeasSpace) : MeasHom X X where
  toFun := fun x => x
  measurable hS := hS

private def homComp {X Y Z : MeasSpace} (g : MeasHom Y Z) (f : MeasHom X Y) :
    MeasHom X Z where
  toFun := fun x => g.toFun (f.toFun x)
  measurable hS := f.measurable (g.measurable hS)

private def homFst (X Y : MeasSpace) : MeasHom (prodSpace X Y) X where
  toFun := Prod.fst
  measurable hS := by
    refine SigmaGen.base ⟨_, fun _ => True, hS, meas_univ Y, ?_⟩
    funext p; exact propext ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

private def homSnd (X Y : MeasSpace) : MeasHom (prodSpace X Y) Y where
  toFun := Prod.snd
  measurable hS := by
    refine SigmaGen.base ⟨fun _ => True, _, meas_univ X, hS, ?_⟩
    funext p; exact propext ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

private def homProdMk {Z X Y : MeasSpace} (f : MeasHom Z X) (g : MeasHom Z Y) :
    MeasHom Z (prodSpace X Y) where
  toFun := fun z => (f.toFun z, g.toFun z)
  measurable hS := by
    refine meas_of_sigmaGen (fun z => (f.toFun z, g.toFun z)) ?_ hS
    rintro R ⟨U, V, hU, hV, rfl⟩
    exact meas_inter (f.measurable hU) (g.measurable hV)

private def homProdMap {X₁ X₂ Y₁ Y₂ : MeasSpace}
    (f : MeasHom X₁ Y₁) (g : MeasHom X₂ Y₂) :
    MeasHom (prodSpace X₁ X₂) (prodSpace Y₁ Y₂) :=
  homProdMk (homComp f (homFst X₁ X₂)) (homComp g (homSnd X₁ X₂))

private theorem meas_section_left {Z X : MeasSpace} {A : Z.Elem × X.Elem → Prop}
    (hA : (prodSpace Z X).Meas A) (x : X.Elem) : Z.Meas (fun z => A (z, x)) := by
  induction hA with
  | base hR =>
      rcases hR with ⟨U, V, hU, _, rfl⟩
      by_cases hx : V x
      · exact meas_ext (fun z => ⟨fun hu => ⟨hu, hx⟩, fun h => h.1⟩) hU
      · exact meas_ext (fun z => ⟨False.elim, fun h => hx h.2⟩) Z.meas_empty
  | empty => exact Z.meas_empty
  | compl _ ih => exact Z.meas_compl ih
  | iUnion _ ih => exact Z.meas_iUnion ih

private def prodEquiv {α β γ δ : Type} (e₁ : α ≃ γ) (e₂ : β ≃ δ) : (α × β) ≃ (γ × δ) where
  toFun := fun p => (e₁ p.1, e₂ p.2)
  invFun := fun q => (e₁.symm q.1, e₂.symm q.2)
  left_inv := fun ⟨a, b⟩ => Prod.ext (e₁.left_inv a) (e₂.left_inv b)
  right_inv := fun ⟨c, d⟩ => Prod.ext (e₁.right_inv c) (e₂.right_inv d)

/-! ### Part 1: Countable rectangle factorization & Aumann's Theorem -/

private def pair : Nat → Nat → Nat
  | 0, n => 2 * n
  | k + 1, n => 2 * pair k n + 1

private def unpair (m : Nat) : Nat × Nat :=
  if h : m % 2 = 0 then (0, m / 2)
  else
    have : m / 2 < m := by omega
    let p := unpair (m / 2)
    (p.1 + 1, p.2)

private theorem unpair_pair : ∀ k n : Nat, unpair (pair k n) = (k, n)
  | 0, n => by
      unfold pair unpair
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp [h1, h2]
  | k + 1, n => by
      unfold pair
      rw [unpair]
      have h1 : ¬ ((2 * pair k n + 1) % 2 = 0) := by omega
      have h2 : (2 * pair k n + 1) / 2 = pair k n := by omega
      simp only [h1, ↓reduceDIte, h2]
      rw [unpair_pair k n]

private def cantorProj (k : Nat) : MeasHom cantorSpace cantorSpace where
  toFun := fun (x : Nat → Bool) (n : Nat) => x (pair k n)
  measurable hS := by
    refine meas_of_sigmaGen (X := cantorSpace) (fun (x : Nat → Bool) (n : Nat) => x (pair k n)) ?_ hS
    rintro _ ⟨n, rfl⟩
    exact SigmaGen.base ⟨pair k n, rfl⟩

private theorem sigmaGen_prod_countable (X Y : MeasSpace)
    {A : X.Elem × Y.Elem → Prop} (hA : (prodSpace X Y).Meas A) :
    ∃ (U : Nat → X.Elem → Prop) (V : Nat → Y.Elem → Prop)
      (B : (Nat → Bool) × (Nat → Bool) → Prop),
      (∀ n, X.Meas (U n)) ∧
      (∀ n, Y.Meas (V n)) ∧
      (prodSpace cantorSpace cantorSpace).Meas B ∧
      (∀ x y, A (x, y) ↔
        B (fun n => propToBool (U n x), fun n => propToBool (V n y))) := by
  induction hA with
  | base hR =>
      rcases hR with ⟨U0, V0, hU0, hV0, rfl⟩
      refine ⟨fun _ => U0, fun _ => V0,
        fun p => p.1 0 = true ∧ p.2 0 = true,
        fun _ => hU0, fun _ => hV0, ?_, ?_⟩
      · exact SigmaGen.base ⟨fun x => x 0 = true, fun y => y 0 = true,
          SigmaGen.base ⟨0, rfl⟩, SigmaGen.base ⟨0, rfl⟩, rfl⟩
      · intro x y
        simp [propToBool_eq_true]
  | empty =>
      refine ⟨fun _ _ => False, fun _ _ => False, fun _ => False,
        fun _ => X.meas_empty, fun _ => Y.meas_empty, SigmaGen.empty, ?_⟩
      intro _ _; exact Iff.rfl
  | compl _ ih =>
      rcases ih with ⟨U, V, B, hU, hV, hB, hiff⟩
      refine ⟨U, V, fun p => ¬ B p, hU, hV, SigmaGen.compl hB, ?_⟩
      intro x y
      exact not_congr (hiff x y)
  | iUnion _ ih =>
      let witness := fun k => Classical.choose (ih k)
      have hspec := fun k => Classical.choose_spec (ih k)
      let Vfam := fun k => Classical.choose (hspec k)
      have hspec2 := fun k => Classical.choose_spec (hspec k)
      let Bfam := fun k => Classical.choose (hspec2 k)
      have hspec3 := fun k => Classical.choose_spec (hspec2 k)
      let U : Nat → X.Elem → Prop := fun m => witness (unpair m).1 (unpair m).2
      let V : Nat → Y.Elem → Prop := fun m => Vfam (unpair m).1 (unpair m).2
      let B : (Nat → Bool) × (Nat → Bool) → Prop :=
        fun p => ∃ k, Bfam k ((cantorProj k).toFun p.1, (cantorProj k).toFun p.2)
      refine ⟨U, V, B, ?_, ?_, ?_, ?_⟩
      · intro m; exact (hspec3 (unpair m).1).1 (unpair m).2
      · intro m; exact (hspec3 (unpair m).1).2.1 (unpair m).2
      · refine SigmaGen.iUnion (fun k => ?_)
        have hk := (homProdMap (cantorProj k) (cantorProj k)).measurable (hspec3 k).2.2.1
        exact meas_ext (X := prodSpace cantorSpace cantorSpace) (fun _ => Iff.rfl) hk
      · intro x y
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hkx := ((hspec3 k).2.2.2 x y).mp hk
          have h1 : (cantorProj k).toFun (fun m => propToBool (U m x)) =
              fun n => propToBool (witness k n x) := by
            funext n; simp [cantorProj, U, unpair_pair]
          have h2 : (cantorProj k).toFun (fun m => propToBool (V m y)) =
              fun n => propToBool (Vfam k n y) := by
            funext n; simp [cantorProj, V, unpair_pair]
          rw [h1, h2]; exact hkx
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have h1 : (cantorProj k).toFun (fun m => propToBool (U m x)) =
              fun n => propToBool (witness k n x) := by
            funext n; simp [cantorProj, U, unpair_pair]
          have h2 : (cantorProj k).toFun (fun m => propToBool (V m y)) =
              fun n => propToBool (Vfam k n y) := by
            funext n; simp [cantorProj, V, unpair_pair]
          rw [h1, h2] at hk
          exact ((hspec3 k).2.2.2 x y).mpr hk

/-- **Aumann's Theorem (1961)**: `boolSpace ^ cantorSpace` does not exist in `Meas`. -/
private theorem not_hasExp_cantor_bool : ¬ HasExpInMeas cantorSpace boolSpace := by
  rintro ⟨E, ev, hUniv⟩
  have hEvTrue : (prodSpace E cantorSpace).Meas (fun p => ev.toFun p = true) :=
    ev.measurable (S := fun (b : Bool) => b = true) trivial
  rcases sigmaGen_prod_countable E cantorSpace hEvTrue with ⟨U, V, B, _, hV, hB, hiff⟩
  let ψ : E.Elem → (Nat → Bool) := fun e n => propToBool (U n e)
  let θ : MeasHom cantorSpace cantorSpace :=
    { toFun := fun x n => propToBool (V n x)
      measurable := fun hS => by
        refine meas_of_sigmaGen (fun x n => propToBool (V n x)) ?_ hS
        rintro _ ⟨n, rfl⟩
        exact meas_ext (fun x => (propToBool_eq_true (V n x)).symm) (hV n) }
  let diag : MeasHom cantorSpace (prodSpace cantorSpace cantorSpace) :=
    homProdMk (homId cantorSpace) θ
  have hBdiag : cantorSpace.Meas (fun x => B (x, θ.toFun x)) := diag.measurable hB
  let gFun : (Nat → Bool) → Bool := fun x => !(propToBool (B (x, θ.toFun x)))
  let g : MeasHom cantorSpace boolSpace :=
    { toFun := gFun
      measurable := fun {S} _ => by
        refine meas_bool_comp (X := cantorSpace) gFun ?_ S
        refine meas_ext (fun x => ?_) (cantorSpace.meas_compl hBdiag)
        simp only [gFun, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, propToBool_eq_true] }
  rcases hUniv unitSpace (homComp g (homSnd unitSpace cantorSpace)) with ⟨eHom, hev, _⟩
  let e0 : E.Elem := eHom.toFun ()
  let x0 : Nat → Bool := ψ e0
  have h1 : ev.toFun (e0, x0) = gFun x0 := hev () x0
  have h2 : ev.toFun (e0, x0) = true ↔ B (x0, θ.toFun x0) := hiff e0 x0
  rw [h1] at h2
  have h3 : gFun x0 = true ↔ ¬ B (x0, θ.toFun x0) := by
    simp only [gFun, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, propToBool_eq_true]
  by_cases hb : B (x0, θ.toFun x0)
  · exact (h3.mp (h2.mpr hb)) hb
  · exact hb (h2.mp (h3.mpr hb))

/-! ### Part 2: `boolSpace ^ natSpace ≅ cantorSpace` & Retract Obstruction for `natSpace` -/

private theorem isExp_nat_bool_cantor : IsExpInMeas natSpace boolSpace cantorSpace := by
  let ev : MeasHom (prodSpace cantorSpace natSpace) boolSpace :=
    { toFun := fun (p : (Nat → Bool) × Nat) => p.1 p.2
      measurable := fun {S} _ => by
        refine meas_ext (X := prodSpace cantorSpace natSpace)
          (S := fun (p : (Nat → Bool) × Nat) => ∃ n : Nat, S (p.1 n) ∧ p.2 = n)
          (fun ⟨f, k⟩ => ⟨fun ⟨n, h, hn⟩ => hn ▸ h, fun h => ⟨k, h, rfl⟩⟩) ?_
        refine SigmaGen.iUnion (fun n => SigmaGen.base ?_)
        refine ⟨fun (f : Nat → Bool) => S (f n), fun (k : Nat) => k = n, ?_, trivial, rfl⟩
        exact meas_bool_comp (X := cantorSpace) (fun (f : Nat → Bool) => f n)
          (SigmaGen.base ⟨n, rfl⟩) S }
  refine ⟨ev, fun Z f => ?_⟩
  let g : MeasHom Z cantorSpace :=
    { toFun := fun z (n : Nat) => f.toFun (z, n)
      measurable := fun hS => by
        refine meas_of_sigmaGen (fun z (n : Nat) => f.toFun (z, n)) ?_ hS
        rintro _ ⟨n, rfl⟩
        exact meas_section_left (f.measurable (S := fun (b : Bool) => b = true) trivial) n }
  refine ⟨g, fun _ _ => rfl, fun g' hg' => ?_⟩
  refine homExt (fun z => funext (fun n => hg' z n))

/-- Subspace measurable structure on a subtype `P : X.Elem → Prop`. -/
private def subspaceMeas (X : MeasSpace) (P : X.Elem → Prop) : MeasSpace where
  Elem := { x : X.Elem // P x }
  Meas := fun U => ∃ W : X.Elem → Prop, X.Meas W ∧ U = fun x => W x.val
  meas_empty := ⟨fun _ => False, X.meas_empty, rfl⟩
  meas_compl := fun ⟨W, hW, hU⟩ => ⟨fun x => ¬ W x, X.meas_compl hW, by rw [hU]⟩
  meas_iUnion := fun {f} hf => by
    let W := fun n => Classical.choose (hf n)
    have hW := fun n => Classical.choose_spec (hf n)
    refine ⟨fun x => ∃ n, W n x, X.meas_iUnion (fun n => (hW n).1), ?_⟩
    funext ⟨x, hx⟩
    exact propext ⟨fun ⟨n, hn⟩ => ⟨n, by rw [(hW n).2] at hn; exact hn⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [(hW n).2]; exact hn⟩⟩

private theorem hasExp_of_retract {X X' Y Y' : MeasSpace}
    (i : MeasHom X X') (r : MeasHom X' X) (hri : ∀ x, r.toFun (i.toFun x) = x)
    (j : MeasHom Y Y') (s : MeasHom Y' Y) (hsj : ∀ y, s.toFun (j.toFun y) = y)
    (hExp : HasExpInMeas X' Y') : HasExpInMeas X Y := by
  rcases hExp with ⟨E', ev', hUniv'⟩
  let fPhi : MeasHom (prodSpace E' X') Y' :=
    homComp j (homComp s (homComp ev' (homProdMap (homId E') (homComp i r))))
  rcases hUniv' E' fPhi with ⟨φ, hφ_ev, _⟩
  let E : MeasSpace := subspaceMeas E' (fun e => φ.toFun e = e)
  let incl : MeasHom E E' :=
    { toFun := Subtype.val
      measurable := fun {W} hW => ⟨W, hW, rfl⟩ }
  let ev : MeasHom (prodSpace E X) Y :=
    homComp s (homComp ev' (homProdMap incl i))
  refine ⟨E, ev, fun Z f => ?_⟩
  let f' : MeasHom (prodSpace Z X') Y' :=
    homComp j (homComp f (homProdMap (homId Z) r))
  rcases hUniv' Z f' with ⟨g', hg'_ev, hg'_uniq⟩
  have hφg' : homComp φ g' = g' := by
    apply hg'_uniq
    intro z x'
    change ev'.toFun (φ.toFun (g'.toFun z), x') = j.toFun (f.toFun (z, r.toFun x'))
    rw [hφ_ev]
    change j.toFun (s.toFun (ev'.toFun (g'.toFun z, i.toFun (r.toFun x')))) = _
    rw [hg'_ev]
    change j.toFun (s.toFun (j.toFun (f.toFun (z, r.toFun (i.toFun (r.toFun x')))))) = _
    rw [hsj, hri]
  have hmem : ∀ z, φ.toFun (g'.toFun z) = g'.toFun z :=
    fun z => congrArg (fun h : MeasHom Z E' => h.toFun z) hφg'
  let g : MeasHom Z E :=
    { toFun := fun z => ⟨g'.toFun z, hmem z⟩
      measurable := fun ⟨W, hW, hU⟩ => by rw [hU]; exact g'.measurable hW }
  refine ⟨g, fun z x => ?_, fun g1 hg1 => ?_⟩
  · change s.toFun (ev'.toFun (g'.toFun z, i.toFun x)) = f.toFun (z, x)
    rw [hg'_ev]
    change s.toFun (j.toFun (f.toFun (z, r.toFun (i.toFun x)))) = f.toFun (z, x)
    rw [hsj, hri]
  · have hg1' : homComp incl g1 = g' := by
      apply hg'_uniq
      intro z x'
      change ev'.toFun ((g1.toFun z).val, x') = j.toFun (f.toFun (z, r.toFun x'))
      have hfix : φ.toFun (g1.toFun z).val = (g1.toFun z).val := (g1.toFun z).property
      rw [← hfix, hφ_ev]
      change j.toFun (ev.toFun (g1.toFun z, r.toFun x')) = _
      rw [hg1]
    refine homExt (fun z => Subtype.ext ?_)
    exact congrArg (fun h : MeasHom Z E' => h.toFun z) hg1'

private theorem no_ccc_contains_nat (P : MeasSpace → Prop)
    (hCCC : IsProdPreservingCCC P) : ¬ P natSpace := by
  intro hNat
  rcases hCCC.2.2 natSpace natSpace hNat hNat with ⟨E1, hPE1, ev1, hUniv1⟩
  rcases hCCC.2.2 E1 natSpace hPE1 hNat with ⟨E2, _, hExp2⟩
  let iB : MeasHom boolSpace natSpace :=
    { toFun := fun (b : Bool) => if b then (1 : Nat) else (0 : Nat)
      measurable := fun _ => trivial }
  let rB : MeasHom natSpace boolSpace :=
    { toFun := fun (n : Nat) => match n with | 0 => false | _ + 1 => true
      measurable := fun _ => trivial }
  have hriB : ∀ b : Bool, rB.toFun (iB.toFun b) = b := by
    intro b; cases b <;> rfl
  let fLift : MeasHom (prodSpace cantorSpace natSpace) natSpace :=
    { toFun := fun (p : (Nat → Bool) × Nat) => iB.toFun (p.1 p.2)
      measurable := fun {S} _ => by
        refine meas_ext (X := prodSpace cantorSpace natSpace)
          (S := fun (p : (Nat → Bool) × Nat) => ∃ n : Nat, S (iB.toFun (p.1 n)) ∧ p.2 = n)
          (fun ⟨f, k⟩ => ⟨fun ⟨n, h, hn⟩ => hn ▸ h, fun h => ⟨k, h, rfl⟩⟩) ?_
        refine SigmaGen.iUnion (fun n => SigmaGen.base ?_)
        refine ⟨fun (f : Nat → Bool) => S (iB.toFun (f n)), fun (k : Nat) => k = n, ?_, trivial, rfl⟩
        exact meas_bool_comp (X := cantorSpace) (fun (f : Nat → Bool) => f n)
          (SigmaGen.base ⟨n, rfl⟩) (fun b => S (iB.toFun b)) }
  rcases hUniv1 cantorSpace fLift with ⟨iC, hiC_ev, _⟩
  let rC : MeasHom E1 cantorSpace :=
    { toFun := fun e (n : Nat) => rB.toFun (ev1.toFun (e, n))
      measurable := fun hS => by
        refine meas_of_sigmaGen (fun e (n : Nat) => rB.toFun (ev1.toFun (e, n))) ?_ hS
        rintro _ ⟨n, rfl⟩
        exact meas_section_left
          ((homComp rB ev1).measurable (S := fun (b : Bool) => b = true) trivial) n }
  have hriC : ∀ x : cantorSpace.Elem, rC.toFun (iC.toFun x) = x := by
    intro x
    funext n
    have h1 : ev1.toFun (iC.toFun x, (n : natSpace.Elem)) = fLift.toFun (x, (n : natSpace.Elem)) :=
      hiC_ev x n
    exact (congrArg rB.toFun h1).trans (hriB (x n))
  exact not_hasExp_cantor_bool (hasExp_of_retract iC rC hriC iB rB hriB ⟨E2, hExp2⟩)

/-! ### Part 3: Finite Measurable Spaces Form a Product-Preserving CCC -/

private def finProdEquiv (n m : Nat) : (Fin n × Fin m) ≃ Fin (n * m) :=
  match m with
  | 0 =>
      { toFun := fun p => Fin.elim0 p.2
        invFun := fun k => by rw [Nat.mul_zero] at k; exact Fin.elim0 k
        left_inv := fun p => Fin.elim0 p.2
        right_inv := fun k => by rw [Nat.mul_zero] at k; exact Fin.elim0 k }
  | m + 1 =>
      { toFun := fun p =>
          ⟨p.1.val * (m + 1) + p.2.val, by
            have h1 : p.1.val + 1 ≤ n := p.1.isLt
            have h2 : p.2.val < m + 1 := p.2.isLt
            have h3 : (p.1.val + 1) * (m + 1) ≤ n * (m + 1) :=
              Nat.mul_le_mul_right (m + 1) h1
            have h4 : p.1.val * (m + 1) + (m + 1) = (p.1.val + 1) * (m + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega⟩
        invFun := fun k =>
          (⟨k.val / (m + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm n (m + 1) ▸ k.isLt)⟩,
           ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
        left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · simp only
            have h1 : (a * (m + 1) + b) / (m + 1) = a + b / (m + 1) := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m)]
            rw [h1, Nat.div_eq_of_lt hb, Nat.add_zero]
          · simp only
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        right_inv := fun ⟨k, hk⟩ => by
          apply Fin.ext
          simp only
          rw [Nat.mul_comm, Nat.div_add_mod] }

private def finFunEquiv : ∀ (n m : Nat), (Fin n → Fin m) ≃ Fin (m ^ n)
  | 0, m =>
      { toFun := fun _ => ⟨0, by rw [Nat.pow_zero]; exact Nat.zero_lt_one⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext (fun i => Fin.elim0 i)
        right_inv := fun ⟨k, hk⟩ => by
          apply Fin.ext
          simp only
          rw [Nat.pow_zero] at hk
          omega }
  | n + 1, m =>
      let eHead : (Fin (n + 1) → Fin m) ≃ ((Fin n → Fin m) × Fin m) :=
        { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨n, Nat.lt_succ_self n⟩)
          invFun := fun p i =>
            if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2
          left_inv := fun f => by
            funext ⟨k, hk⟩
            by_cases hkn : k < n
            · simp [hkn]
            · have heq : k = n := by omega
              subst heq; simp
          right_inv := fun ⟨g, x⟩ => by
            apply Prod.ext
            · funext ⟨k, hk⟩; simp [hk]
            · simp }
      let eRec : ((Fin n → Fin m) × Fin m) ≃ (Fin (m ^ n) × Fin m) :=
        prodEquiv (finFunEquiv n m) (Equiv.refl (Fin m))
      let eProd : (Fin (m ^ n) × Fin m) ≃ Fin (m ^ n * m) := finProdEquiv (m ^ n) m
      (eHead.trans eRec).trans eProd

private theorem fin_subtype_finite :
    ∀ (k : Nat) (Q : Fin k → Prop), ∃ r : Nat, Nonempty ({ x : Fin k // Q x } ≃ Fin r)
  | 0, _ =>
      ⟨0, ⟨{ toFun := fun x => Fin.elim0 x.val
             invFun := fun i => Fin.elim0 i
             left_inv := fun x => Fin.elim0 x.val
             right_inv := fun i => Fin.elim0 i }⟩⟩
  | k + 1, Q => by
      let Q' : Fin k → Prop := fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      rcases fin_subtype_finite k Q' with ⟨r, ⟨e⟩⟩
      by_cases hLast : Q ⟨k, Nat.lt_succ_self k⟩
      · refine ⟨r + 1, ⟨{
          toFun := fun x =>
            if h : x.val.val < k then
              let j := e ⟨⟨x.val.val, h⟩, x.property⟩
              ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
            else ⟨r, Nat.lt_succ_self r⟩
          invFun := fun i =>
            if h : i.val < r then
              let y := e.symm ⟨i.val, h⟩
              ⟨⟨y.val.val, Nat.lt_succ_of_lt y.val.isLt⟩, y.property⟩
            else ⟨⟨k, Nat.lt_succ_self k⟩, hLast⟩
          left_inv := fun ⟨⟨a, ha⟩, hQa⟩ => by
            apply Subtype.ext; apply Fin.ext
            by_cases hak : a < k
            · simp only [hak, ↓reduceDIte]
              have hlt : (e ⟨⟨a, hak⟩, hQa⟩).val < r := (e ⟨⟨a, hak⟩, hQa⟩).isLt
              simp only [hlt, ↓reduceDIte]
              have hinv : e.symm (e ⟨⟨a, hak⟩, hQa⟩) = ⟨⟨a, hak⟩, hQa⟩ :=
                e.left_inv ⟨⟨a, hak⟩, hQa⟩
              exact congrArg (fun z : { x : Fin k // Q' x } => z.val.val) hinv
            · have heq : a = k := by omega
              subst heq
              simp [Nat.lt_irrefl]
          right_inv := fun ⟨i, hi⟩ => by
            apply Fin.ext
            by_cases hir : i < r
            · simp only [hir, ↓reduceDIte]
              have hlt : (e.symm ⟨i, hir⟩).val.val < k := (e.symm ⟨i, hir⟩).val.isLt
              simp only [hlt, ↓reduceDIte]
              have hinv : e (e.symm ⟨i, hir⟩) = ⟨i, hir⟩ := e.right_inv ⟨i, hir⟩
              exact congrArg Fin.val hinv
            · have heq : i = r := by omega
              subst heq
              simp [Nat.lt_irrefl] }⟩⟩
      · refine ⟨r, ⟨{
          toFun := fun x =>
            have hlt : x.val.val < k := by
              by_cases h : x.val.val < k
              · exact h
              · have heq : x.val.val = k := by omega
                have hx : x.val = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
                exact False.elim (hLast (hx ▸ x.property))
            e ⟨⟨x.val.val, hlt⟩, x.property⟩
          invFun := fun i =>
            let y := e.symm i
            ⟨⟨y.val.val, Nat.lt_succ_of_lt y.val.isLt⟩, y.property⟩
          left_inv := fun ⟨⟨a, ha⟩, hQa⟩ => by
            apply Subtype.ext; apply Fin.ext
            have hak : a < k := by
              by_cases h : a < k
              · exact h
              · have heq : a = k := by omega
                subst heq; exact False.elim (hLast hQa)
            have hinv := e.left_inv ⟨⟨a, hak⟩, hQa⟩
            exact congrArg (fun z : { x : Fin k // Q' x } => z.val.val) hinv
          right_inv := fun i => e.right_inv i }⟩⟩

private theorem isFinite_ccc : IsProdPreservingCCC IsFiniteSpace := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨1, ⟨{
      toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, hk⟩ => Fin.ext (by omega) }⟩⟩
  · rintro X Y ⟨n, ⟨eX⟩⟩ ⟨m, ⟨eY⟩⟩
    exact ⟨n * m, ⟨(prodEquiv eX eY).trans (finProdEquiv n m)⟩⟩
  · rintro X Y ⟨n, ⟨eX⟩⟩ ⟨m, ⟨eY⟩⟩
    let EvGen : (MeasHom X Y → Prop) → Prop :=
      fun U => ∃ (x : X.Elem) (S : Y.Elem → Prop), Y.Meas S ∧ U = fun f => S (f.toFun x)
    let E : MeasSpace :=
      { Elem := MeasHom X Y
        Meas := SigmaGen EvGen
        meas_empty := SigmaGen.empty
        meas_compl := SigmaGen.compl
        meas_iUnion := SigmaGen.iUnion }
    have hEfin : IsFiniteSpace E := by
      let enc : (X.Elem → Y.Elem) ≃ Fin (m ^ n) :=
        { toFun := fun f => finFunEquiv n m (fun i => eY (f (eX.symm i)))
          invFun := fun k x => eY.symm ((finFunEquiv n m).symm k (eX x))
          left_inv := fun f => by
            funext x
            simp only [Equiv.symm_apply_apply]
          right_inv := fun k => by
            dsimp only
            have h : (fun i : Fin n => eY (eY.symm ((finFunEquiv n m).symm k (eX (eX.symm i))))) =
                (finFunEquiv n m).symm k := by
              funext i; simp only [Equiv.apply_symm_apply]
            rw [h]; exact (finFunEquiv n m).apply_symm_apply k }
      let Q : Fin (m ^ n) → Prop := fun k =>
        ∀ {S : Y.Elem → Prop}, Y.Meas S → X.Meas (fun x => S (enc.symm k x))
      rcases fin_subtype_finite (m ^ n) Q with ⟨r, ⟨eSub⟩⟩
      let eHom : MeasHom X Y ≃ { k : Fin (m ^ n) // Q k } :=
        { toFun := fun f =>
            ⟨enc f.toFun, fun hS => by
              have heq : enc.symm (enc f.toFun) = f.toFun := enc.left_inv f.toFun
              rw [heq]; exact f.measurable hS⟩
          invFun := fun k => ⟨enc.symm k.val, k.property⟩
          left_inv := fun f => homExt (fun x => congrFun (enc.left_inv f.toFun) x)
          right_inv := fun k => Subtype.ext (enc.right_inv k.val) }
      exact ⟨r, ⟨eHom.trans eSub⟩⟩
    have hAtom : ∀ i : Fin n, ∃ A : X.Elem → Prop,
        X.Meas A ∧ A (eX.symm i) ∧
        ∀ x, A x → ∀ {T : X.Elem → Prop}, X.Meas T → (T x ↔ T (eX.symm i)) := by
      intro i
      let sep : Fin n → (X.Elem → Prop) := fun j =>
        @dite _ (∃ T : X.Elem → Prop, X.Meas T ∧ T (eX.symm i) ∧ ¬ T (eX.symm j))
          (Classical.propDecidable _)
          (fun h => Classical.choose h)
          (fun _ => fun _ => True)
      have hsep_meas : ∀ j, X.Meas (sep j) := by
        intro j
        by_cases h : ∃ T : X.Elem → Prop, X.Meas T ∧ T (eX.symm i) ∧ ¬ T (eX.symm j)
        · simp only [sep, dif_pos h]; exact (Classical.choose_spec h).1
        · simp only [sep, dif_neg h]; exact meas_univ X
      have hsep_i : ∀ j, sep j (eX.symm i) := by
        intro j
        by_cases h : ∃ T : X.Elem → Prop, X.Meas T ∧ T (eX.symm i) ∧ ¬ T (eX.symm j)
        · simp only [sep, dif_pos h]; exact (Classical.choose_spec h).2.1
        · simp only [sep, dif_neg h]
      refine ⟨fun x => ∀ j : Fin n, sep j x, meas_fin_inter n sep hsep_meas, hsep_i, ?_⟩
      intro x hx T hT
      have himp : ∀ {U : X.Elem → Prop}, X.Meas U → U (eX.symm i) → U x := by
        intro U hU hUi
        exact Classical.byContradiction (fun hUx => by
          have hex : ∃ W : X.Elem → Prop, X.Meas W ∧ W (eX.symm i) ∧ ¬ W (eX.symm (eX x)) :=
            ⟨U, hU, hUi, by rw [eX.symm_apply_apply]; exact hUx⟩
          have hnot : ¬ sep (eX x) (eX.symm (eX x)) := by
            simp only [sep, dif_pos hex]
            exact (Classical.choose_spec hex).2.2
          rw [eX.symm_apply_apply] at hnot
          exact hnot (hx (eX x)))
      exact ⟨fun hTx => Classical.byContradiction (fun hTi =>
          himp (X.meas_compl hT) hTi hTx),
        fun hTi => himp hT hTi⟩
    let atom : Fin n → X.Elem → Prop := fun i => Classical.choose (hAtom i)
    have hatom_spec := fun i => Classical.choose_spec (hAtom i)
    let ev : MeasHom (prodSpace E X) Y :=
      { toFun := fun (p : MeasHom X Y × X.Elem) => p.1.toFun p.2
        measurable := fun {S} hS => by
          refine meas_ext (X := prodSpace E X)
            (S := fun (p : MeasHom X Y × X.Elem) => ∃ i : Fin n, S (p.1.toFun (eX.symm i)) ∧ atom i p.2)
            (fun ⟨f, x⟩ => ?_) ?_
          · constructor
            · rintro ⟨i, hfi, hax⟩
              exact ((hatom_spec i).2.2 x hax (f.measurable hS)).mpr hfi
            · intro hfx
              refine ⟨eX x, ?_, ?_⟩
              · rw [eX.symm_apply_apply]; exact hfx
              · have h1 : atom (eX x) (eX.symm (eX x)) := (hatom_spec (eX x)).2.1
                exact Eq.mp (congrArg (atom (eX x)) (eX.symm_apply_apply x)) h1
          · refine meas_fin_union (X := prodSpace E X)
              (fun i (p : MeasHom X Y × X.Elem) => S (p.1.toFun (eX.symm i)) ∧ atom i p.2)
              (fun i => ?_)
            exact SigmaGen.base ⟨fun f => S (f.toFun (eX.symm i)), atom i,
              SigmaGen.base ⟨eX.symm i, S, hS, rfl⟩, (hatom_spec i).1, rfl⟩ }
    refine ⟨E, hEfin, ev, fun Z f => ?_⟩
    let g : MeasHom Z E :=
      { toFun := fun z =>
          { toFun := fun x => f.toFun (z, x)
            measurable := fun hS => by
              let hSwap : MeasHom X (prodSpace Z X) :=
                homProdMk
                  { toFun := fun _ => z
                    measurable := fun {W} _ => by
                      by_cases hz : W z
                      · exact meas_ext (fun _ => ⟨fun _ => hz, fun _ => trivial⟩) (meas_univ X)
                      · exact meas_ext (fun _ => ⟨False.elim, fun h => hz h⟩) X.meas_empty }
                  (homId X)
              exact (homComp f hSwap).measurable hS }
        measurable := fun hU => by
          refine meas_of_sigmaGen (fun z => _) ?_ hU
          rintro _ ⟨x, S, hS, rfl⟩
          exact meas_section_left (f.measurable hS) x }
    refine ⟨g, fun _ _ => rfl, fun g' hg' => ?_⟩
    exact homExt (fun z => homExt (fun x => hg' z x))

private theorem fin_not_inj_succ :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), (∀ i j, f i = f j → i = j) → False
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f, hinj => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if h : y.val < n then ⟨y.val, h⟩
        else
          have hlt : (f last).val < n := by
            have hne : f last ≠ y := by
              intro heq
              have hidx := hinj last ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ heq
              have hval := congrArg Fin.val hidx
              simp only [last] at hval
              omega
            have hy : y.val = n := by omega
            have hfl : (f last).val < n + 1 := (f last).isLt
            have hflne : (f last).val ≠ n := by
              intro heq
              exact hne (Fin.ext (by omega))
            omega
          ⟨(f last).val, hlt⟩
      refine fin_not_inj_succ n g (fun i j hfg => ?_)
      have hval := congrArg Fin.val hfg
      simp only [g] at hval
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n <;>
        by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < n
      · simp only [hi, hj, ↓reduceDIte] at hval
        have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          (Fin.ext hval)
        exact Fin.ext (congrArg (Fin.val (n := n + 2)) heq)
      · simp only [hi, hj, ↓reduceDIte] at hval
        have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext hval)
        have hbad := congrArg (Fin.val (n := n + 2)) heq
        simp only [last] at hbad; omega
      · simp only [hi, hj, ↓reduceDIte] at hval
        have heq := hinj last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hval)
        have hbad := congrArg (Fin.val (n := n + 2)) heq
        simp only [last] at hbad; omega
      · have hyeq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
          apply Fin.ext
          have h1 := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
          have h2 := (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt
          omega
        have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hyeq
        exact Fin.ext (congrArg (Fin.val (n := n + 2)) heq)

private theorem boolSpace_finite : IsFiniteSpace boolSpace :=
  ⟨2, ⟨{
    toFun := fun (b : Bool) => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    invFun := fun i => if i.val = 0 then false else true
    left_inv := fun (b : Bool) => by cases b <;> rfl
    right_inv := fun ⟨k, hk⟩ => by
      apply Fin.ext
      by_cases h0 : k = 0
      · subst h0; rfl
      · have h1 : k = 1 := by omega
        subst h1; rfl }⟩⟩

private theorem indiscreteNat_not_finite : ¬ IsFiniteSpace (indiscreteSpace Nat) := by
  rintro ⟨n, ⟨e⟩⟩
  refine fin_not_inj_succ n (fun i => e i.val) (fun i j hij => ?_)
  have hval : i.val = j.val := by
    have h1 : e.symm (e (i.val : (indiscreteSpace Nat).Elem)) = i.val := e.symm_apply_apply i.val
    have h2 : e.symm (e (j.val : (indiscreteSpace Nat).Elem)) = j.val := e.symm_apply_apply j.val
    exact h1.symm.trans ((congrArg e.symm hij).trans h2)
  exact Fin.ext hval

/-! ### Part 4: Indiscrete Measurable Spaces Form an Unbounded Product-Preserving CCC -/

private theorem isIndiscrete_ccc : IsProdPreservingCCC IsIndiscrete := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _
    by_cases h : S ()
    · exact Or.inr (fun _ => h)
    · exact Or.inl (fun _ => h)
  · intro X Y hX hY S hS
    induction hS with
    | base hR =>
        rcases hR with ⟨U, V, hU, hV, rfl⟩
        cases hX U hU with
        | inl hU0 => exact Or.inl (fun p hp => hU0 p.1 hp.1)
        | inr hU1 =>
            cases hY V hV with
            | inl hV0 => exact Or.inl (fun p hp => hV0 p.2 hp.2)
            | inr hV1 => exact Or.inr (fun p => ⟨hU1 p.1, hV1 p.2⟩)
    | empty => exact Or.inl (fun _ h => h)
    | compl _ ih =>
        cases ih with
        | inl h0 => exact Or.inr h0
        | inr h1 => exact Or.inl (fun p hp => hp (h1 p))
    | @iUnion f _ ih =>
        by_cases hex : ∃ n p, f n p
        · rcases hex with ⟨n, p, hnp⟩
          refine Or.inr (fun q => ⟨n, ?_⟩)
          cases ih n with
          | inl h0 => exact False.elim (h0 p hnp)
          | inr h1 => exact h1 q
        · refine Or.inl (fun p hp => ?_)
          rcases hp with ⟨n, hnp⟩
          exact hex ⟨n, p, hnp⟩
  · intro X Y _ hY
    let E : MeasSpace := indiscreteSpace (MeasHom X Y)
    have hEind : IsIndiscrete E := fun _ h => h
    let ev : MeasHom (prodSpace E X) Y :=
      { toFun := fun (p : MeasHom X Y × X.Elem) => p.1.toFun p.2
        measurable := fun {S} hS => by
          cases hY S hS with
          | inl h0 =>
              exact meas_ext (X := prodSpace E X)
                (fun (p : MeasHom X Y × X.Elem) => ⟨False.elim, h0 (p.1.toFun p.2)⟩)
                SigmaGen.empty
          | inr h1 =>
              exact meas_ext (X := prodSpace E X)
                (fun (p : MeasHom X Y × X.Elem) => ⟨fun _ => h1 (p.1.toFun p.2), fun _ => trivial⟩)
                (meas_univ (prodSpace E X)) }
    refine ⟨E, hEind, ev, fun Z f => ?_⟩
    let g : MeasHom Z E :=
      { toFun := fun z =>
          { toFun := fun x => f.toFun (z, x)
            measurable := fun {S} hS => by
              cases hY S hS with
              | inl h0 =>
                  exact meas_ext (fun x => ⟨False.elim, h0 (f.toFun (z, x))⟩) X.meas_empty
              | inr h1 =>
                  exact meas_ext (fun x => ⟨fun _ => h1 (f.toFun (z, x)), fun _ => trivial⟩)
                    (meas_univ X) }
        measurable := fun {U} hU => by
          cases hU with
          | inl h0 => exact meas_ext (fun z => ⟨False.elim, h0 _⟩) Z.meas_empty
          | inr h1 => exact meas_ext (fun z => ⟨fun _ => h1 _, fun _ => trivial⟩) (meas_univ Z) }
    refine ⟨g, fun _ _ => rfl, fun g' hg' => ?_⟩
    exact homExt (fun z => homExt (fun x => hg' z x))

private theorem boolSpace_not_indiscrete : ¬ IsIndiscrete boolSpace := by
  intro h
  cases h (fun (b : Bool) => b = true) trivial with
  | inl h0 => exact h0 true rfl
  | inr h1 => exact Bool.noConfusion (h1 false)

/-! ### Part 5: Nedoma's Pathology for `discreteSpace` -/

private theorem not_inj_powerset {α : Type} (φ : (α → Prop) → α) :
    (∀ S T, φ S = φ T → S = T) → False := by
  intro hinj
  let D : α → Prop := fun a => ∃ S : α → Prop, φ S = a ∧ ¬ S a
  have hnotD : ¬ D (φ D) := by
    rintro ⟨S, hφ, hnS⟩
    have hSD : S = D := hinj S D hφ
    rw [hSD] at hφ hnS
    exact hnS ⟨D, hφ, hnS⟩
  exact hnotD ⟨D, rfl, hnotD⟩

private theorem nedoma_diag_not_meas :
    ¬ (prodSpace (discreteSpace nedomaCarrier) (discreteSpace nedomaCarrier)).Meas
      (fun p => p.1 = p.2) := by
  intro hDiag
  rcases sigmaGen_prod_countable (discreteSpace nedomaCarrier) (discreteSpace nedomaCarrier)
    hDiag with ⟨U, V, B, _, _, _, hiff⟩
  let φ : nedomaCarrier → (Nat → Prop) := fun x n => propToBool (U n x) = true
  refine not_inj_powerset φ (fun x y hxy => ?_)
  have hψ : (fun n => propToBool (U n x)) = (fun n => propToBool (U n y)) := by
    funext n
    have hn : (propToBool (U n x) = true) = (propToBool (U n y) = true) := congrFun hxy n
    cases hx : propToBool (U n x) <;> cases hy : propToBool (U n y)
    · rfl
    · rw [hx, hy] at hn; exact False.elim (Bool.noConfusion (hn.mpr rfl))
    · rw [hx, hy] at hn; exact False.elim (Bool.noConfusion (hn.mp rfl))
    · rfl
  have h1 := (hiff y y).mp rfl
  rw [← hψ] at h1
  exact (hiff x y).mpr h1

end OMA.P_mo_336924

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_336924.main :=
  ⟨OMA.P_mo_336924.not_hasExp_cantor_bool,
   ⟨OMA.P_mo_336924.isExp_nat_bool_cantor, OMA.P_mo_336924.no_ccc_contains_nat⟩,
   ⟨OMA.P_mo_336924.isFinite_ccc, OMA.P_mo_336924.boolSpace_finite,
    OMA.P_mo_336924.indiscreteNat_not_finite⟩,
   ⟨OMA.P_mo_336924.isIndiscrete_ccc, fun _ h => h,
    OMA.P_mo_336924.boolSpace_not_indiscrete⟩,
   OMA.P_mo_336924.nedoma_diag_not_meas⟩
