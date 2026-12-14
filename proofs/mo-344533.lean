import OMAStatements.S_mo_344533

namespace OMA.S_mo_344533

/-!
# Proof for MathOverflow 344533: A notion of fibration on bisimplicial sets

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`).
-/

section Basics

private lemma SimplexHom.ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk tf mf =>
    cases g with
    | mk tg mg =>
      have hf : tf = tg := funext h
      subst hf
      rfl

private lemma SSetHom.ext {K L : SSet} {f g : SSetHom K L}
    (h : ∀ (n : Nat) (x : K.obj n), f.app n x = g.app n x) : f = g := by
  cases f with
  | mk af nf =>
    cases g with
    | mk ag ng =>
      have ha : af = ag := funext fun n => funext fun x => h n x
      subst ha
      rfl

/-- Constant monotone map `[m] → [n]` with value `v`. -/
private def constHom (m n : Nat) (v : Fin (n + 1)) : SimplexHom m n where
  toFun _ := v
  mono _ _ _ := Nat.le_refl v.val

/-- Coface map `d^k : [n] → [n + 1]` skipping `k : Fin (n + 2)`. -/
private def faceHom (n : Nat) (k : Fin (n + 2)) : SimplexHom n (n + 1) where
  toFun i :=
    if h : i.val < k.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  mono i j hij := by
    split
    · split
      · exact hij
      · exact Nat.le_trans hij (Nat.le_succ _)
    · next hi =>
      split
      · next hj =>
        exfalso
        exact hi (Nat.lt_of_le_of_lt hij hj)
      · exact Nat.succ_le_succ hij

private lemma faceHom_ne (n : Nat) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    (faceHom n k).toFun i ≠ k := by
  dsimp only [faceHom]
  split
  · next h =>
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  · next h =>
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega

/-- Factor a monotone map `f : [p] → [n + 1]` missing `k` through `faceHom n k`. -/
private def factorFace {p n : Nat} (f : SimplexHom p (n + 1)) (k : Fin (n + 2))
    (hf : ∀ i : Fin (p + 1), f.toFun i ≠ k) : SimplexHom p n where
  toFun i :=
    if h : (f.toFun i).val < k.val then
      ⟨(f.toFun i).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k.isLt)⟩
    else
      ⟨(f.toFun i).val - 1, by
        have hlt := (f.toFun i).isLt
        have hne : (f.toFun i).val ≠ k.val := fun he => hf i (Fin.ext he)
        omega⟩
  mono i j hij := by
    have hfm := f.mono i j hij
    have hnei : (f.toFun i).val ≠ k.val := fun he => hf i (Fin.ext he)
    have hnej : (f.toFun j).val ≠ k.val := fun he => hf j (Fin.ext he)
    split <;> split <;> dsimp only <;> omega

private lemma faceHom_comp_factorFace {p n : Nat} (f : SimplexHom p (n + 1)) (k : Fin (n + 2))
    (hf : ∀ i : Fin (p + 1), f.toFun i ≠ k) :
    SimplexHom.comp (faceHom n k) (factorFace f k hf) = f := by
  apply SimplexHom.ext
  intro i
  apply Fin.ext
  dsimp only [SimplexHom.comp, faceHom, factorFace]
  have hne : (f.toFun i).val ≠ k.val := fun he => hf i (Fin.ext he)
  rcases Decidable.em ((f.toFun i).val < k.val) with h | h
  · rw [dif_pos h]; dsimp only; rw [dif_pos h]
  · rw [dif_neg h]; dsimp only
    have hge : ¬ ((f.toFun i).val - 1 < k.val) := by omega
    rw [dif_neg hge]; dsimp only; omega

private lemma factorFace_comp {p₁ p₂ n : Nat} (f : SimplexHom p₂ (n + 1)) (u : SimplexHom p₁ p₂)
    (k : Fin (n + 2)) (hf : ∀ i : Fin (p₂ + 1), f.toFun i ≠ k) :
    factorFace (SimplexHom.comp f u) k (fun i => hf (u.toFun i)) =
      SimplexHom.comp (factorFace f k hf) u := by
  apply SimplexHom.ext
  intro i
  rfl

/-- Constructive universal quantifier over `Fin n`. -/
private def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && finAll n (fun i => p i.succ)

private lemma finAll_eq_true_iff :
    ∀ (n : Nat) (p : Fin n → Bool), finAll n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    constructor
    · intro h i
      dsimp only [finAll] at h
      cases h0 : p 0
      · rw [h0] at h; cases h
      · rw [h0] at h
        have hrest : finAll n (fun j => p j.succ) = true := by simpa using h
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact (finAll_eq_true_iff n (fun j => p j.succ)).mp hrest j
    · intro hall
      dsimp only [finAll]
      rw [hall 0]
      have hrest : finAll n (fun j => p j.succ) = true :=
        (finAll_eq_true_iff n (fun j => p j.succ)).mpr (fun j => hall j.succ)
      rw [hrest]
      rfl

/-- Constructive existential quantifier over `Fin n`. -/
private def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p 0 || finAny n (fun i => p i.succ)

private lemma finAny_eq_true_iff :
    ∀ (n : Nat) (p : Fin n → Bool), finAny n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => ⟨(fun h => by cases h), (fun ⟨i, _⟩ => Fin.elim0 i)⟩
  | n + 1, p => by
    constructor
    · intro h
      dsimp only [finAny] at h
      cases h0 : p 0
      · rw [h0] at h
        have hrest : finAny n (fun j => p j.succ) = true := by simpa using h
        rcases (finAny_eq_true_iff n (fun j => p j.succ)).mp hrest with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
      · exact ⟨0, h0⟩
    · rintro ⟨i, hi⟩
      dsimp only [finAny]
      cases i using Fin.cases with
      | zero =>
        rw [hi]
        rfl
      | succ j =>
        have hrest : finAny n (fun j => p j.succ) = true :=
          (finAny_eq_true_iff n (fun j => p j.succ)).mpr ⟨j, hi⟩
        rw [hrest]
        cases p 0 <;> rfl

/-- Boolean test for whether `f : SimplexHom p n` misses vertex `j`. -/
private def missesBool {p n : Nat} (f : SimplexHom p n) (j : Fin (n + 1)) : Bool :=
  finAll (p + 1) (fun i => decide (f.toFun i ≠ j))

private lemma missesBool_eq_true_iff {p n : Nat} (f : SimplexHom p n) (j : Fin (n + 1)) :
    missesBool f j = true ↔ ∀ i : Fin (p + 1), f.toFun i ≠ j := by
  unfold missesBool
  rw [finAll_eq_true_iff]
  constructor
  · intro h i
    exact of_decide_eq_true (h i)
  · intro h i
    exact decide_eq_true (h i)

/-- Boolean test for membership of `f : SimplexHom p n` in `horn n k`. -/
private def inHornBool {p : Nat} (n : Nat) (k : Fin (n + 1)) (f : SimplexHom p n) : Bool :=
  finAny (n + 1) (fun j => decide (j ≠ k) && missesBool f j)

private lemma inHornBool_eq_true_iff {p : Nat} (n : Nat) (k : Fin (n + 1)) (f : SimplexHom p n) :
    inHornBool n k f = true ↔
      ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j := by
  unfold inHornBool
  rw [finAny_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    cases h1 : decide (j ≠ k)
    · rw [h1] at hj; cases hj
    · rw [h1] at hj
      have h2 : missesBool f j = true := by simpa using hj
      exact ⟨j, of_decide_eq_true h1, (missesBool_eq_true_iff f j).mp h2⟩
  · rintro ⟨j, hjk, hmiss⟩
    refine ⟨j, ?_⟩
    rw [decide_eq_true hjk, (missesBool_eq_true_iff f j).mpr hmiss]
    rfl

end Basics

section AdjunctionAndSymmetry

/-- Part (1a): `IsBiFibrant X ↔ HasBiHornRLP X` via the pushout-product adjunction. -/
private theorem isBiFibrant_iff_hasBiHornRLP (X : BiSSet) :
    IsBiFibrant X ↔ HasBiHornRLP X := by
  constructor
  · intro hFib n m hn hm k l α
    -- Restrict `α` to `top : Λ^m_l → Map_h(Δ^n, X)` and `bot : Δ^m → Map_h(Λ^n_k, X)`.
    let top : SSetHom (horn m l) (mapH (stdSimplex n) X) :=
      { app := fun q y =>
          { app := fun p f => α.app p q ⟨(f, y.val), Or.inr y.property⟩
            natural := fun {p₁ p₂} u f => by
              dsimp only [horizSlice, stdSimplex]
              have hnat := α.natural u (SimplexHom.id q) ⟨(f, y.val), Or.inr y.property⟩
              exact hnat }
        natural := fun {q₁ q₂} v y => by
          apply SSetHom.ext
          intro p f
          dsimp only [mapH, horn]
          have hnat := α.natural (SimplexHom.id p) v ⟨(f, y.val), Or.inr y.property⟩
          exact hnat }
    let bot : SSetHom (stdSimplex m) (mapH (horn n k) X) :=
      { app := fun q g =>
          { app := fun p x => α.app p q ⟨(x.val, g), Or.inl x.property⟩
            natural := fun {p₁ p₂} u x => by
              dsimp only [horizSlice, horn]
              exact α.natural u (SimplexHom.id q) ⟨(x.val, g), Or.inl x.property⟩ }
        natural := fun {q₁ q₂} v g => by
          apply SSetHom.ext
          intro p x
          dsimp only [mapH, stdSimplex]
          exact α.natural (SimplexHom.id p) v ⟨(x.val, g), Or.inl x.property⟩ }
    have hcomm : ∀ (q : Nat) (y : (horn m l).obj q),
        (mapHRes (hornIncl n k) X).app q (top.app q y) =
          bot.app q ((hornIncl m l).app q y) := by
      intro q y
      apply SSetHom.ext
      intro p x
      rfl
    rcases hFib n hn k m hm l top bot hcomm with ⟨lift, htop, hbot⟩
    refine ⟨{
      app := fun p q fg => (lift.app q fg.2).app p fg.1
      natural := fun {p₁ p₂ q₁ q₂} u v fg => by
        dsimp only [extProd, stdSimplex]
        have h1' : (lift.app q₁ (SimplexHom.comp fg.2 v)).app p₁ (SimplexHom.comp fg.1 u) =
            X.map (SimplexHom.id p₁) v ((lift.app q₂ fg.2).app p₁ (SimplexHom.comp fg.1 u)) :=
          congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice X q₁)) =>
            γ.app p₁ (SimplexHom.comp fg.1 u)) (lift.natural v fg.2)
        have h2 : (lift.app q₂ fg.2).app p₁ (SimplexHom.comp fg.1 u) =
            X.map u (SimplexHom.id q₂) ((lift.app q₂ fg.2).app p₂ fg.1) :=
          (lift.app q₂ fg.2).natural u fg.1
        have h3 := (X.map_comp u (SimplexHom.id p₁) (SimplexHom.id q₂) v
          ((lift.app q₂ fg.2).app p₂ fg.1)).symm
        exact h1'.trans ((congrArg (X.map (SimplexHom.id p₁) v) h2).trans h3)
    }, ?_⟩
    intro p q x
    dsimp only [biHornIncl]
    rcases x with ⟨⟨f, g⟩, hx⟩
    rcases hx with hf | hg
    · have hb := congrArg (fun (γ : SSetHom (horn n k) (horizSlice X q)) =>
        γ.app p ⟨f, hf⟩) (hbot q g)
      exact hb
    · have ht := congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice X q)) =>
        γ.app p f) (htop q ⟨g, hg⟩)
      exact ht
  · intro hRLP n hn k m hm l top bot hcomm
    -- Assemble `α : Λ^{n, m}_{k, l} → X` from `top` and `bot` using decidable horn membership.
    let αApp : (p q : Nat) → (biHorn n m k l).obj p q → X.obj p q := fun p q x =>
      if h : inHornBool n k x.val.1 = true then
        (bot.app q x.val.2).app p ⟨x.val.1, (inHornBool_eq_true_iff n k x.val.1).mp h⟩
      else
        have hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), x.val.2.toFun i ≠ j := by
          rcases x.property with hf | hg
          · exfalso
            exact h ((inHornBool_eq_true_iff n k x.val.1).mpr hf)
          · exact hg
        (top.app q ⟨x.val.2, hg⟩).app p x.val.1
    have hα_inl : ∀ (p q : Nat) (f : SimplexHom p n) (g : SimplexHom q m)
        (hf : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j)
        (hx : (∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j) ∨
              (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j)),
        αApp p q ⟨(f, g), hx⟩ = (bot.app q g).app p ⟨f, hf⟩ := by
      intro p q f g hf hx
      exact dif_pos ((inHornBool_eq_true_iff n k f).mpr hf)
    have hα_inr : ∀ (p q : Nat) (f : SimplexHom p n) (g : SimplexHom q m)
        (hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j)
        (hx : (∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j) ∨
              (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j)),
        αApp p q ⟨(f, g), hx⟩ = (top.app q ⟨g, hg⟩).app p f := by
      intro p q f g hg hx
      rcases Decidable.em (inHornBool n k f = true) with h | h
      · refine (dif_pos h).trans ?_
        have hf := (inHornBool_eq_true_iff n k f).mp h
        have hc := congrArg (fun (γ : SSetHom (horn n k) (horizSlice X q)) =>
          γ.app p ⟨f, hf⟩) (hcomm q ⟨g, hg⟩)
        exact hc.symm
      · exact dif_neg h
    let α : BiSSetHom (biHorn n m k l) X :=
      { app := αApp
        natural := fun {p₁ p₂ q₁ q₂} u v x => by
          rcases x with ⟨⟨f, g⟩, hx⟩
          rcases hx with hf | hg
          · have hf' : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p₁ + 1), (SimplexHom.comp f u).toFun i ≠ j := by
              rcases hf with ⟨j, hjk, hmiss⟩
              exact ⟨j, hjk, fun i => hmiss (u.toFun i)⟩
            have hL : αApp p₁ q₁ ((biHorn n m k l).map u v ⟨(f, g), Or.inl hf⟩) =
                (bot.app q₁ (SimplexHom.comp g v)).app p₁ ⟨SimplexHom.comp f u, hf'⟩ :=
              hα_inl p₁ q₁ (SimplexHom.comp f u) (SimplexHom.comp g v) hf' _
            have hR : αApp p₂ q₂ ⟨(f, g), Or.inl hf⟩ = (bot.app q₂ g).app p₂ ⟨f, hf⟩ :=
              hα_inl p₂ q₂ f g hf _
            rw [hL, hR]
            have h1 := congrArg (fun (γ : SSetHom (horn n k) (horizSlice X q₁)) =>
              γ.app p₁ ⟨SimplexHom.comp f u, hf'⟩) (bot.natural v g)
            dsimp only [mapH, stdSimplex] at h1
            rw [h1]
            have h2 := (bot.app q₂ g).natural u ⟨f, hf⟩
            dsimp only [horizSlice, horn] at h2
            rw [h2, ← X.map_comp]
            rfl
          · have hg' : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q₁ + 1), (SimplexHom.comp g v).toFun i ≠ j := by
              rcases hg with ⟨j, hjl, hmiss⟩
              exact ⟨j, hjl, fun i => hmiss (v.toFun i)⟩
            have hL : αApp p₁ q₁ ((biHorn n m k l).map u v ⟨(f, g), Or.inr hg⟩) =
                (top.app q₁ ⟨SimplexHom.comp g v, hg'⟩).app p₁ (SimplexHom.comp f u) :=
              hα_inr p₁ q₁ (SimplexHom.comp f u) (SimplexHom.comp g v) hg' _
            have hR : αApp p₂ q₂ ⟨(f, g), Or.inr hg⟩ = (top.app q₂ ⟨g, hg⟩).app p₂ f :=
              hα_inr p₂ q₂ f g hg _
            rw [hL, hR]
            have h1 := congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice X q₁)) =>
              γ.app p₁ (SimplexHom.comp f u)) (top.natural v ⟨g, hg⟩)
            dsimp only [mapH, horn] at h1
            rw [h1]
            have h2 := (top.app q₂ ⟨g, hg⟩).natural u f
            dsimp only [horizSlice, stdSimplex] at h2
            rw [h2, ← X.map_comp]
            rfl }
    rcases hRLP n m hn hm k l α with ⟨β, hβ⟩
    refine ⟨{
      app := fun q g =>
        { app := fun p f => β.app p q (f, g)
          natural := fun {p₁ p₂} u f => by
            dsimp only [horizSlice, stdSimplex]
            exact β.natural u (SimplexHom.id q) (f, g) }
      natural := fun {q₁ q₂} v g => by
        apply SSetHom.ext
        intro p f
        dsimp only [mapH, stdSimplex]
        exact β.natural (SimplexHom.id p) v (f, g)
    }, ?_, ?_⟩
    · intro q y
      apply SSetHom.ext
      intro p f
      have h1 := hβ p q ⟨(f, y.val), Or.inr y.property⟩
      exact h1.trans (hα_inr p q f y.val y.property (Or.inr y.property))
    · intro q g
      apply SSetHom.ext
      intro p x
      have h1 := hβ p q ⟨(x.val, g), Or.inl x.property⟩
      exact h1.trans (hα_inl p q x.val g x.property (Or.inl x.property))

/-- Helper: `HasBiHornRLP` is preserved under `transposeBiSSet`. -/
private lemma hasBiHornRLP_transpose {X : BiSSet} (h : HasBiHornRLP X) :
    HasBiHornRLP (transposeBiSSet X) := by
  intro n m hn hm k l α
  let αT : BiSSetHom (biHorn m n l k) X :=
    { app := fun p q x => α.app q p ⟨(x.val.2, x.val.1), x.property.symm⟩
      natural := fun {p₁ p₂ q₁ q₂} u v x => α.natural v u ⟨(x.val.2, x.val.1), x.property.symm⟩ }
  rcases h m n hm hn l k αT with ⟨βT, hβT⟩
  refine ⟨{
    app := fun p q fg => βT.app q p (fg.2, fg.1)
    natural := fun {p₁ p₂ q₁ q₂} u v fg => βT.natural v u (fg.2, fg.1)
  }, ?_⟩
  intro p q x
  exact hβT q p ⟨(x.val.2, x.val.1), x.property.symm⟩

/-- Part (1b): `IsBiFibrant` is symmetric under transposition of simplicial directions. -/
private theorem isBiFibrant_iff_transpose (X : BiSSet) :
    IsBiFibrant X ↔ IsBiFibrant (transposeBiSSet X) := by
  rw [isBiFibrant_iff_hasBiHornRLP X, isBiFibrant_iff_hasBiHornRLP (transposeBiSSet X)]
  constructor
  · exact hasBiHornRLP_transpose
  · intro h
    exact hasBiHornRLP_transpose h

end AdjunctionAndSymmetry

section ReedyImpliesBiFibrant

/-- Part (2a): Every Reedy fibrant bisimplicial set is bi-fibrant via the 2-step cellular
factorization `Λ^{r+1}_k ↪ ∂Δ^{r+1} ↪ Δ^{r+1}`. -/
private theorem isReedyFibrant_implies_isBiFibrant {X : BiSSet} (hReedy : IsReedyFibrant X) :
    IsBiFibrant X := by
  intro n hn k m hm l top bot hcomm
  cases n with
  | zero => cases hn
  | succ r =>
    -- Step 1: lift along `bdryIncl r` pulled back via `faceHom r k`.
    let faceMap : SSetHom (stdSimplex r) (stdSimplex (r + 1)) :=
      { app := fun _ u => SimplexHom.comp (faceHom r k) u
        natural := fun _ _ => rfl }
    let faceBdryMap : SSetHom (bdrySimplex r) (horn (r + 1) k) :=
      { app := fun _ u =>
          ⟨SimplexHom.comp (faceHom r k) u.val, by
            rcases u.property with ⟨j, hj⟩
            refine ⟨(faceHom r k).toFun j, faceHom_ne r k j, fun i heq => ?_⟩
            have hinj : u.val.toFun i = j := by
              apply Fin.ext
              have hv := congrArg Fin.val heq
              dsimp only [SimplexHom.comp, faceHom] at hv
              split at hv <;> split at hv <;> dsimp only at hv <;> omega
            exact hj i hinj⟩
        natural := fun _ _ => rfl }
    let top₁ : SSetHom (horn m l) (mapH (stdSimplex r) X) :=
      { app := fun q y => ((mapHRes faceMap X).app q) (top.app q y)
        natural := fun v y => by
          have := top.natural v y
          rw [this]
          rfl }
    let bot₁ : SSetHom (stdSimplex m) (mapH (bdrySimplex r) X) :=
      { app := fun q g => ((mapHRes faceBdryMap X).app q) (bot.app q g)
        natural := fun v g => by
          have := bot.natural v g
          rw [this]
          rfl }
    have hcomm₁ : ∀ (q : Nat) (y : (horn m l).obj q),
        (mapHRes (bdryIncl r) X).app q (top₁.app q y) =
          bot₁.app q ((hornIncl m l).app q y) := by
      intro q y
      apply SSetHom.ext
      intro p u
      have hc := congrArg (fun (γ : SSetHom (horn (r + 1) k) (horizSlice X q)) =>
        γ.app p (faceBdryMap.app p u)) (hcomm q y)
      exact hc
    rcases hReedy r m hm l top₁ bot₁ hcomm₁ with ⟨lift₁, htop₁, hbot₁⟩
    -- Step 2: glue `bot` and `lift₁` into `bot₂ : Δ^m → Map_h(∂Δ^{r+1}, X)`.
    let bot₂App : (q p : Nat) → SimplexHom q m → (bdrySimplex (r + 1)).obj p → X.obj p q :=
      fun q p g x =>
        if h : inHornBool (r + 1) k x.val = true then
          (bot.app q g).app p ⟨x.val, (inHornBool_eq_true_iff (r + 1) k x.val).mp h⟩
        else
          have hmissk : ∀ i : Fin (p + 1), x.val.toFun i ≠ k := by
            rcases x.property with ⟨j, hj⟩
            rcases Decidable.em (j = k) with hjk | hjk
            · subst hjk; exact hj
            · exfalso
              exact h ((inHornBool_eq_true_iff (r + 1) k x.val).mpr ⟨j, hjk, hj⟩)
          (lift₁.app q g).app p (factorFace x.val k hmissk)
    have hbot₂_horn : ∀ (q p : Nat) (g : SimplexHom q m) (f : SimplexHom p (r + 1))
        (hf : ∃ j : Fin (r + 2), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j)
        (hb : ∃ j : Fin (r + 2), ∀ i : Fin (p + 1), f.toFun i ≠ j),
        bot₂App q p g ⟨f, hb⟩ = (bot.app q g).app p ⟨f, hf⟩ := by
      intro q p g f hf hb
      exact dif_pos ((inHornBool_eq_true_iff (r + 1) k f).mpr hf)
    have hbot₂_face : ∀ (q p : Nat) (g : SimplexHom q m) (f : SimplexHom p (r + 1))
        (hmissk : ∀ i : Fin (p + 1), f.toFun i ≠ k)
        (hb : ∃ j : Fin (r + 2), ∀ i : Fin (p + 1), f.toFun i ≠ j),
        bot₂App q p g ⟨f, hb⟩ = (lift₁.app q g).app p (factorFace f k hmissk) := by
      intro q p g f hmissk hb
      rcases Decidable.em (inHornBool (r + 1) k f = true) with h | h
      · refine (dif_pos h).trans ?_
        have hf := (inHornBool_eq_true_iff (r + 1) k f).mp h
        rcases hf with ⟨j, hjk, hmissj⟩
        -- Since `f` misses both `k` and `j ≠ k`, `factorFace f k hmissk` is in `bdrySimplex r`.
        have hu_bdry : ∃ j' : Fin (r + 1), ∀ i : Fin (p + 1),
            (factorFace f k hmissk).toFun i ≠ j' := by
          let j' : Fin (r + 1) :=
            if hj : j.val < k.val then
              ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ k.isLt)⟩
            else
              ⟨j.val - 1, by
                have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
                have hlt := j.isLt
                omega⟩
          refine ⟨j', fun i heq => ?_⟩
          have hfj : (faceHom r k).toFun ((factorFace f k hmissk).toFun i) =
              (faceHom r k).toFun j' := congrArg (faceHom r k).toFun heq
          have hleft : (faceHom r k).toFun ((factorFace f k hmissk).toFun i) = f.toFun i :=
            congrArg (fun h => h.toFun i) (faceHom_comp_factorFace f k hmissk)
          have hright : (faceHom r k).toFun j' = j := by
            apply Fin.ext
            dsimp only [faceHom, j']
            have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
            rcases Decidable.em (j.val < k.val) with hj | hj
            · rw [dif_pos hj]; dsimp only; rw [dif_pos hj]
            · rw [dif_neg hj]; dsimp only
              have hge : ¬ (j.val - 1 < k.val) := by omega
              rw [dif_neg hge]; dsimp only; omega
          rw [hleft, hright] at hfj
          exact hmissj i hfj
        have hb1 := congrArg (fun (γ : SSetHom (bdrySimplex r) (horizSlice X q)) =>
          γ.app p ⟨factorFace f k hmissk, hu_bdry⟩) (hbot₁ q g)
        dsimp only [mapHRes, bdryIncl, bot₁, faceBdryMap] at hb1
        rw [hb1]
        have hcomp : SimplexHom.comp (faceHom r k) (factorFace f k hmissk) = f :=
          faceHom_comp_factorFace f k hmissk
        have hsub : (⟨SimplexHom.comp (faceHom r k) (factorFace f k hmissk),
            (faceBdryMap.app p ⟨factorFace f k hmissk, hu_bdry⟩).property⟩ :
            (horn (r + 1) k).obj p) = ⟨f, ⟨j, hjk, hmissj⟩⟩ := by
          apply Subtype.ext
          exact hcomp
        exact congrArg (fun z => (bot.app q g).app p z) hsub.symm
      · exact dif_neg h
    let bot₂ : SSetHom (stdSimplex m) (mapH (bdrySimplex (r + 1)) X) :=
      { app := fun q g =>
          { app := fun p x => bot₂App q p g x
            natural := fun {p₁ p₂} u x => by
              dsimp only [horizSlice, bdrySimplex]
              rcases x with ⟨f, ⟨j, hmissj⟩⟩
              rcases Decidable.em (j = k) with hjk | hjk
              · subst hjk
                rw [hbot₂_face q p₁ g (SimplexHom.comp f u) (fun i => hmissj (u.toFun i)),
                    hbot₂_face q p₂ g f hmissj]
                rw [factorFace_comp f u j hmissj]
                exact (lift₁.app q g).natural u (factorFace f j hmissj)
              · rw [hbot₂_horn q p₁ g (SimplexHom.comp f u) ⟨j, hjk, fun i => hmissj (u.toFun i)⟩,
                    hbot₂_horn q p₂ g f ⟨j, hjk, hmissj⟩]
                exact (bot.app q g).natural u ⟨f, ⟨j, hjk, hmissj⟩⟩ }
        natural := fun {q₁ q₂} v g => by
          apply SSetHom.ext
          intro p x
          dsimp only [mapH, stdSimplex]
          rcases x with ⟨f, ⟨j, hmissj⟩⟩
          rcases Decidable.em (j = k) with hjk | hjk
          · subst hjk
            rw [hbot₂_face q₁ p (SimplexHom.comp g v) f hmissj,
                hbot₂_face q₂ p g f hmissj]
            exact congrArg (fun (γ : SSetHom (stdSimplex r) (horizSlice X q₁)) =>
              γ.app p (factorFace f j hmissj)) (lift₁.natural v g)
          · rw [hbot₂_horn q₁ p (SimplexHom.comp g v) f ⟨j, hjk, hmissj⟩,
                hbot₂_horn q₂ p g f ⟨j, hjk, hmissj⟩]
            exact congrArg (fun (γ : SSetHom (horn (r + 1) k) (horizSlice X q₁)) =>
              γ.app p ⟨f, ⟨j, hjk, hmissj⟩⟩) (bot.natural v g) }
    have hcomm₂ : ∀ (q : Nat) (y : (horn m l).obj q),
        (mapHRes (bdryIncl (r + 1)) X).app q (top.app q y) =
          bot₂.app q ((hornIncl m l).app q y) := by
      intro q y
      apply SSetHom.ext
      intro p x
      rcases x with ⟨f, ⟨j, hmissj⟩⟩
      dsimp only [mapHRes, bdryIncl, bot₂, hornIncl]
      rcases Decidable.em (j = k) with hjk | hjk
      · subst hjk
        rw [hbot₂_face q p y.val f hmissj]
        have ht1 := congrArg (fun (γ : SSetHom (stdSimplex r) (horizSlice X q)) =>
          γ.app p (factorFace f j hmissj)) (htop₁ q y)
        dsimp only [hornIncl, top₁, mapHRes, faceMap] at ht1
        rw [ht1, faceHom_comp_factorFace f j hmissj]
      · rw [hbot₂_horn q p y.val f ⟨j, hjk, hmissj⟩]
        exact congrArg (fun (γ : SSetHom (horn (r + 1) k) (horizSlice X q)) =>
          γ.app p ⟨f, ⟨j, hjk, hmissj⟩⟩) (hcomm q y)
    rcases hReedy (r + 1) m hm l top bot₂ hcomm₂ with ⟨lift, htop, hbot₂⟩
    refine ⟨lift, htop, ?_⟩
    intro q g
    apply SSetHom.ext
    intro p x
    rcases x with ⟨f, ⟨j, hjk, hmissj⟩⟩
    have hb2 := congrArg (fun (γ : SSetHom (bdrySimplex (r + 1)) (horizSlice X q)) =>
      γ.app p ⟨f, ⟨j, hmissj⟩⟩) (hbot₂ q g)
    dsimp only [mapHRes, bdryIncl, bot₂, hornIncl] at hb2 ⊢
    rw [hb2]
    exact hbot₂_horn q p g f ⟨j, hjk, hmissj⟩ ⟨j, hmissj⟩

end ReedyImpliesBiFibrant

section ReedyImpliesVertKan

/-!
Finite skeletal filtration of `Δ^p` indexed by `rank S = popcount S * 2^(p+1) + mask S`
for subsets `S : Fin (p + 1) → Bool`. Every step attaches at most one non-degenerate simplex
along its boundary `∂Δ^d ↪ Δ^d`, proving `IsKanComplex (mapH (stdSimplex p) X)` constructively.
-/

/-- Popcount of a subset `S : Fin n → Bool`. -/
private def popcount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (cond (S 0) 1 0) + popcount n (fun i => S i.succ)

/-- Binary bitmask encoding of a subset `S : Fin n → Bool`. -/
private def bitmask : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (cond (S 0) 1 0) + 2 * bitmask n (fun i => S i.succ)

private lemma bitmask_lt : ∀ (n : Nat) (S : Fin n → Bool), bitmask n S < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, S => by
    have ih := bitmask_lt n (fun i => S i.succ)
    dsimp only [bitmask]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    cases S 0 <;> dsimp only [cond] <;> omega

private lemma bitmask_inj :
    ∀ (n : Nat) (S T : Fin n → Bool), bitmask n S = bitmask n T → ∀ i : Fin n, S i = T i
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, S, T, h, i => by
    dsimp only [bitmask] at h
    have h0 : S 0 = T 0 := by
      cases hs : S 0 <;> cases ht : T 0
      · rfl
      · rw [hs, ht] at h; dsimp only [cond] at h; omega
      · rw [hs, ht] at h; dsimp only [cond] at h; omega
      · rfl
    have hrest : bitmask n (fun j => S j.succ) = bitmask n (fun j => T j.succ) := by
      rw [h0] at h
      cases T 0 <;> dsimp only [cond] at h <;> omega
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact bitmask_inj n (fun j => S j.succ) (fun j => T j.succ) hrest j

/-- Decode a natural number back into a subset `Fin n → Bool`. -/
private def decodeMask : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, m => fun i =>
      Fin.cases (decide (m % 2 = 1)) (fun j => decodeMask n (m / 2) j) i

private lemma decodeMask_bitmask :
    ∀ (n : Nat) (S : Fin n → Bool) (i : Fin n), decodeMask n (bitmask n S) i = S i
  | 0, _, i => Fin.elim0 i
  | n + 1, S, i => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [decodeMask, bitmask]
      cases hs : S 0 <;> dsimp only [cond]
      · rw [Fin.cases_zero]; exact decide_eq_false (by omega)
      · rw [Fin.cases_zero]; exact decide_eq_true (by omega)
    | succ j =>
      dsimp only [decodeMask, bitmask]
      rw [Fin.cases_succ]
      have hdiv : (cond (S 0) 1 0 + 2 * bitmask n (fun k => S k.succ)) / 2 =
          bitmask n (fun k => S k.succ) := by
        cases S 0 <;> dsimp only [cond] <;> omega
      rw [hdiv]
      exact decodeMask_bitmask n (fun k => S k.succ) j

private lemma popcount_le_of_subset :
    ∀ (n : Nat) (S T : Fin n → Bool),
      (∀ i : Fin n, S i = true → T i = true) → popcount n S ≤ popcount n T
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, S, T, hsub => by
    have ih := popcount_le_of_subset n (fun j => S j.succ) (fun j => T j.succ)
      (fun j hj => hsub j.succ hj)
    dsimp only [popcount]
    cases hs : S 0
    · cases T 0 <;> dsimp only [cond] <;> omega
    · have ht := hsub 0 hs
      rw [ht]; dsimp only [cond]; omega

private lemma popcount_lt_of_strict_subset :
    ∀ (n : Nat) (S T : Fin n → Bool),
      (∀ i : Fin n, S i = true → T i = true) →
      (∃ i : Fin n, S i = false ∧ T i = true) →
      popcount n S < popcount n T
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, S, T, hsub, ⟨i, hsi, hti⟩ => by
    dsimp only [popcount]
    cases i using Fin.cases with
    | zero =>
      rw [hsi, hti]
      dsimp only [cond]
      have ih := popcount_le_of_subset n (fun j => S j.succ) (fun j => T j.succ)
        (fun j hj => hsub j.succ hj)
      omega
    | succ j =>
      have ih := popcount_lt_of_strict_subset n (fun k => S k.succ) (fun k => T k.succ)
        (fun k hk => hsub k.succ hk) ⟨j, hsi, hti⟩
      cases hs : S 0
      · cases T 0 <;> dsimp only [cond] <;> omega
      · have ht := hsub 0 hs
        rw [ht]; dsimp only [cond]; omega

private lemma popcount_le_n : ∀ (n : Nat) (S : Fin n → Bool), popcount n S ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, S => by
    have ih := popcount_le_n n (fun j => S j.succ)
    dsimp only [popcount]
    cases S 0 <;> dsimp only [cond] <;> omega

private lemma popcount_pos_of_mem :
    ∀ (n : Nat) (S : Fin n → Bool) (i : Fin n), S i = true → 0 < popcount n S
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, S, i, hi => by
    dsimp only [popcount]
    cases i using Fin.cases with
    | zero =>
      rw [hi]; dsimp only [cond]; omega
    | succ j =>
      have ih := popcount_pos_of_mem n (fun k => S k.succ) j hi
      cases S 0 <;> dsimp only [cond] <;> omega

/-- Total ordering rank of a subset `S : Fin n → Bool`. -/
private def subsetRank (n : Nat) (S : Fin n → Bool) : Nat :=
  popcount n S * 2 ^ n + bitmask n S

private lemma subsetRank_lt_of_strict_subset {n : Nat} {S T : Fin n → Bool}
    (hsub : ∀ i : Fin n, S i = true → T i = true)
    (hstrict : ∃ i : Fin n, S i = false ∧ T i = true) :
    subsetRank n S < subsetRank n T := by
  unfold subsetRank
  have hpc := popcount_lt_of_strict_subset n S T hsub hstrict
  have hbm := bitmask_lt n S
  have hmul : (popcount n S + 1) * 2 ^ n ≤ popcount n T * 2 ^ n :=
    Nat.mul_le_mul_right (2 ^ n) hpc
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma subsetRank_le_of_subset {n : Nat} {S T : Fin n → Bool}
    (hsub : ∀ i : Fin n, S i = true → T i = true) :
    subsetRank n S ≤ subsetRank n T := by
  cases hex : finAny n (fun i => decide (S i ≠ T i))
  · have heq : S = T := by
      funext i
      exact Decidable.byContradiction fun hne => by
        have ht : finAny n (fun j => decide (S j ≠ T j)) = true :=
          (finAny_eq_true_iff n _).mpr ⟨i, decide_eq_true hne⟩
        rw [hex] at ht; cases ht
    subst heq
    exact Nat.le_refl _
  · rcases (finAny_eq_true_iff n _).mp hex with ⟨i, hi⟩
    have hne : S i ≠ T i := of_decide_eq_true hi
    have hst : S i = false ∧ T i = true := by
      cases hs : S i <;> cases ht : T i
      · exact absurd (hs.trans ht.symm) hne
      · exact ⟨rfl, rfl⟩
      · have := hsub i hs; rw [ht] at this; cases this
      · exact absurd (hs.trans ht.symm) hne
    exact Nat.le_of_lt (subsetRank_lt_of_strict_subset hsub ⟨i, hst⟩)

private lemma subsetRank_inj {n : Nat} {S T : Fin n → Bool}
    (h : subsetRank n S = subsetRank n T) : S = T := by
  unfold subsetRank at h
  have hS := bitmask_lt n S
  have hT := bitmask_lt n T
  have hmod : bitmask n S = bitmask n T := by
    have h1 := congrArg (fun x => x % 2 ^ n) h
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hT] at h1
    exact h1
  exact funext (bitmask_inj n S T hmod)

/-- Image subset of a monotone map `f : SimplexHom r p`. -/
private def imgOf {r p : Nat} (f : SimplexHom r p) : Fin (p + 1) → Bool :=
  fun j => finAny (r + 1) (fun i => decide (f.toFun i = j))

private lemma imgOf_eq_true_iff {r p : Nat} (f : SimplexHom r p) (j : Fin (p + 1)) :
    imgOf f j = true ↔ ∃ i : Fin (r + 1), f.toFun i = j := by
  unfold imgOf
  rw [finAny_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, of_decide_eq_true hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, decide_eq_true hi⟩

private lemma imgOf_comp_subset {r₁ r₂ p : Nat} (f : SimplexHom r₂ p) (u : SimplexHom r₁ r₂)
    (j : Fin (p + 1)) : imgOf (SimplexHom.comp f u) j = true → imgOf f j = true := by
  rw [imgOf_eq_true_iff, imgOf_eq_true_iff]
  rintro ⟨i, hi⟩
  exact ⟨u.toFun i, hi⟩

/-- The `N`-th skeletal subcomplex of `Δ^p`: simplices `f` with `subsetRank (p+1) (imgOf f) < N`. -/
private def filtSSet (p N : Nat) : SSet where
  obj r := { f : SimplexHom r p // subsetRank (p + 1) (imgOf f) < N }
  map u f := ⟨SimplexHom.comp f.val u,
    Nat.lt_of_le_of_lt (subsetRank_le_of_subset (imgOf_comp_subset f.val u)) f.property⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Count elements strictly below `i` in `S : Fin n → Bool`. -/
private def countBelow : (n : Nat) → (Fin n → Bool) → Fin n → Nat
  | 0, _, i => Fin.elim0 i
  | n + 1, S, i =>
      Fin.cases 0 (fun j => cond (S 0) 1 0 + countBelow n (fun k => S k.succ) j) i

private lemma countBelow_lt_popcount :
    ∀ (n : Nat) (S : Fin n → Bool) (i : Fin n),
      S i = true → countBelow n S i < popcount n S
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, S, i, hi => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [countBelow, popcount]
      rw [Fin.cases_zero, hi]; dsimp only [cond]; omega
    | succ j =>
      dsimp only [countBelow, popcount]
      rw [Fin.cases_succ]
      have ih := countBelow_lt_popcount n (fun k => S k.succ) j hi
      omega

private lemma countBelow_mono :
    ∀ (n : Nat) (S : Fin n → Bool) (i j : Fin n),
      i.val ≤ j.val → countBelow n S i ≤ countBelow n S j
  | 0, _, i, _, _ => Fin.elim0 i
  | n + 1, S, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [countBelow]
      rw [Fin.cases_zero]
      exact Nat.zero_le _
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        exact Nat.not_succ_le_zero i'.val hij
      | succ j' =>
        dsimp only [countBelow]
        rw [Fin.cases_succ, Fin.cases_succ]
        have ih := countBelow_mono n (fun k => S k.succ) i' j' (Nat.le_of_succ_le_succ hij)
        omega

/-- Find the `a`-th true index in `S : Fin n → Bool` (given `a < popcount n S`). -/
private def nthTrue : (n : Nat) → (S : Fin n → Bool) → (a : Nat) → a < popcount n S → Fin n
  | 0, _, _, ha => absurd ha (Nat.not_lt_zero _)
  | n + 1, S, a, ha =>
      if h0 : S 0 = true then
        match a, ha with
        | 0, _ => 0
        | a' + 1, ha' =>
            (nthTrue n (fun k => S k.succ) a' (by
              dsimp only [popcount] at ha'; rw [h0] at ha'; dsimp only [cond] at ha'; omega)).succ
      else
        (nthTrue n (fun k => S k.succ) a (by
          dsimp only [popcount] at ha
          have hf : S 0 = false := by
            cases h : S 0
            · rfl
            · exact absurd h h0
          rw [hf] at ha; dsimp only [cond] at ha; omega)).succ

private lemma nthTrue_mem :
    ∀ (n : Nat) (S : Fin n → Bool) (a : Nat) (ha : a < popcount n S),
      S (nthTrue n S a ha) = true
  | 0, _, _, ha => absurd ha (Nat.not_lt_zero _)
  | n + 1, S, a, ha => by
    unfold nthTrue
    split
    · next h0 =>
      cases a with
      | zero => exact h0
      | succ a' => exact nthTrue_mem n (fun k => S k.succ) a' _
    · exact nthTrue_mem n (fun k => S k.succ) a _

private lemma nthTrue_mono :
    ∀ (n : Nat) (S : Fin n → Bool) (a b : Nat) (ha : a < popcount n S) (hb : b < popcount n S),
      a ≤ b → (nthTrue n S a ha).val ≤ (nthTrue n S b hb).val
  | 0, _, _, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | n + 1, S, a, b, ha, hb, hab => by
    unfold nthTrue
    split
    · cases a with
      | zero => exact Nat.zero_le _
      | succ a' =>
        cases b with
        | zero => exact absurd hab (Nat.not_succ_le_zero _)
        | succ b' =>
          exact Nat.succ_le_succ (nthTrue_mono n (fun k => S k.succ) a' b' _ _ (Nat.le_of_succ_le_succ hab))
    · exact Nat.succ_le_succ (nthTrue_mono n (fun k => S k.succ) a b _ _ hab)

private lemma nthTrue_congr {n : Nat} {S : Fin n → Bool} {a b : Nat}
    (ha : a < popcount n S) (hb : b < popcount n S) (h : a = b) :
    nthTrue n S a ha = nthTrue n S b hb := by
  subst h; rfl

private lemma nthTrue_countBelow :
    ∀ (n : Nat) (S : Fin n → Bool) (i : Fin n) (hi : S i = true),
      nthTrue n S (countBelow n S i) (countBelow_lt_popcount n S i hi) = i
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, S, i, hi => by
    cases i using Fin.cases with
    | zero =>
      have h0 : countBelow (n + 1) S 0 = 0 := by dsimp only [countBelow]; rw [Fin.cases_zero]
      rw [nthTrue_congr _ (by dsimp only [popcount]; rw [hi]; dsimp only [cond]; omega) h0]
      unfold nthTrue
      rw [dif_pos hi]
    | succ j =>
      have ih := nthTrue_countBelow n (fun k => S k.succ) j hi
      rcases Decidable.em (S 0 = true) with h0 | h0
      · have hstep : countBelow (n + 1) S j.succ = countBelow n (fun k => S k.succ) j + 1 := by
          dsimp only [countBelow]; rw [Fin.cases_succ, h0]; dsimp only [cond]; omega
        have hlt : countBelow n (fun k => S k.succ) j + 1 < popcount (n + 1) S :=
          hstep ▸ countBelow_lt_popcount (n + 1) S j.succ hi
        rw [nthTrue_congr _ hlt hstep]
        unfold nthTrue
        rw [dif_pos h0]
        exact congrArg Fin.succ ih
      · have hf : S 0 = false := by
          cases h : S 0
          · rfl
          · exact absurd h h0
        have hstep : countBelow (n + 1) S j.succ = countBelow n (fun k => S k.succ) j := by
          dsimp only [countBelow]; rw [Fin.cases_succ, hf]; dsimp only [cond]; omega
        have hlt : countBelow n (fun k => S k.succ) j < popcount (n + 1) S :=
          hstep ▸ countBelow_lt_popcount (n + 1) S j.succ hi
        rw [nthTrue_congr _ hlt hstep]
        unfold nthTrue
        rw [dif_neg h0]
        exact congrArg Fin.succ ih

private lemma countBelow_nthTrue :
    ∀ (n : Nat) (S : Fin n → Bool) (a : Nat) (ha : a < popcount n S),
      countBelow n S (nthTrue n S a ha) = a
  | 0, _, _, ha => absurd ha (Nat.not_lt_zero _)
  | n + 1, S, a, ha => by
    unfold nthTrue
    split
    · next h0 =>
      cases a with
      | zero => rfl
      | succ a' =>
        dsimp only [countBelow]
        rw [Fin.cases_succ, h0]; dsimp only [cond]
        rw [countBelow_nthTrue n (fun k => S k.succ) a' _]
        omega
    · next h0 =>
      have hf : S 0 = false := by
        cases h : S 0
        · rfl
        · exact absurd h h0
      dsimp only [countBelow]
      rw [Fin.cases_succ, hf]; dsimp only [cond]
      rw [countBelow_nthTrue n (fun k => S k.succ) a _]
      omega

/-- Strictly increasing map `ι_S : [d] → [p]` enumerating `S : Fin (p+1) → Bool` with `popcount = d + 1`. -/
private def subsetIncl {p d : Nat} (S : Fin (p + 1) → Bool) (hpc : popcount (p + 1) S = d + 1) :
    SimplexHom d p where
  toFun a := nthTrue (p + 1) S a.val (Nat.lt_of_lt_of_eq a.isLt hpc.symm)
  mono a b hab := nthTrue_mono (p + 1) S a.val b.val _ _ hab

/-- Factor `f : [r] → [p]` whose image lies in `S` through `subsetIncl S hpc`. -/
private def factorSubset {r p d : Nat} (S : Fin (p + 1) → Bool) (hpc : popcount (p + 1) S = d + 1)
    (f : SimplexHom r p) (hf : ∀ i : Fin (r + 1), S (f.toFun i) = true) : SimplexHom r d where
  toFun i := ⟨countBelow (p + 1) S (f.toFun i),
    Nat.lt_of_lt_of_eq (countBelow_lt_popcount (p + 1) S (f.toFun i) (hf i)) hpc⟩
  mono i j hij := countBelow_mono (p + 1) S (f.toFun i) (f.toFun j) (f.mono i j hij)

private lemma subsetIncl_comp_factorSubset {r p d : Nat} (S : Fin (p + 1) → Bool)
    (hpc : popcount (p + 1) S = d + 1) (f : SimplexHom r p)
    (hf : ∀ i : Fin (r + 1), S (f.toFun i) = true) :
    SimplexHom.comp (subsetIncl S hpc) (factorSubset S hpc f hf) = f := by
  apply SimplexHom.ext
  intro i
  exact nthTrue_countBelow (p + 1) S (f.toFun i) (hf i)

private lemma factorSubset_comp {r₁ r₂ p d : Nat} (S : Fin (p + 1) → Bool)
    (hpc : popcount (p + 1) S = d + 1) (f : SimplexHom r₂ p) (u : SimplexHom r₁ r₂)
    (hf : ∀ i : Fin (r₂ + 1), S (f.toFun i) = true) :
    factorSubset S hpc (SimplexHom.comp f u) (fun i => hf (u.toFun i)) =
      SimplexHom.comp (factorSubset S hpc f hf) u := by
  apply SimplexHom.ext
  intro i
  rfl

/-- Inductive step: `IsKanComplex (mapH (filtSSet p N) X) → IsKanComplex (mapH (filtSSet p (N+1)) X)`. -/
private lemma filtSSet_kan_step {X : BiSSet} (hReedy : IsReedyFibrant X) (p N : Nat)
    (ih : IsKanComplex (mapH (filtSSet p N) X)) :
    IsKanComplex (mapH (filtSSet p (N + 1)) X) := by
  intro m hm l top
  -- Restrict `top` to `filtSSet p N` and lift via `ih`.
  let incl : SSetHom (filtSSet p N) (filtSSet p (N + 1)) :=
    { app := fun _ f => ⟨f.val, Nat.lt_succ_of_lt f.property⟩
      natural := fun _ _ => rfl }
  let topN : SSetHom (horn m l) (mapH (filtSSet p N) X) :=
    { app := fun q y => (mapHRes incl X).app q (top.app q y)
      natural := fun v y => by
        have := top.natural v y
        rw [this]; rfl }
  rcases ih m hm l topN with ⟨liftN, hliftN⟩
  -- Candidate subset `S` that could have `subsetRank (p + 1) S = N`.
  let S : Fin (p + 1) → Bool := decodeMask (p + 1) (N % 2 ^ (p + 1))
  rcases Decidable.em (subsetRank (p + 1) S = N ∧ 0 < popcount (p + 1) S) with hhit | hhit
  · rcases hhit with ⟨hrank, hpos⟩
    -- Write `popcount (p + 1) S = d + 1`.
    cases hpc : popcount (p + 1) S with
    | zero => omega
    | succ d =>
      -- Map `stdSimplex d → filtSSet p (N + 1)` and `bdrySimplex d → filtSSet p N` via `subsetIncl S hpc`.
      let subMap : SSetHom (stdSimplex d) (filtSSet p (N + 1)) :=
        { app := fun _ u =>
            ⟨SimplexHom.comp (subsetIncl S hpc) u, by
              have hsub : ∀ j : Fin (p + 1),
                  imgOf (SimplexHom.comp (subsetIncl S hpc) u) j = true → S j = true := by
                intro j hj
                rcases (imgOf_eq_true_iff _ j).mp hj with ⟨i, hi⟩
                rw [← hi]
                exact nthTrue_mem (p + 1) S _ _
              have hle := subsetRank_le_of_subset hsub
              rw [hrank] at hle
              exact Nat.lt_succ_of_le hle⟩
          natural := fun _ _ => rfl }
      let bdryMap : SSetHom (bdrySimplex d) (filtSSet p N) :=
        { app := fun _ u =>
            ⟨SimplexHom.comp (subsetIncl S hpc) u.val, by
              have hsub : ∀ j : Fin (p + 1),
                  imgOf (SimplexHom.comp (subsetIncl S hpc) u.val) j = true → S j = true := by
                intro j hj
                rcases (imgOf_eq_true_iff _ j).mp hj with ⟨i, hi⟩
                rw [← hi]
                exact nthTrue_mem (p + 1) S _ _
              rcases u.property with ⟨a, ha⟩
              let j₀ : Fin (p + 1) := (subsetIncl S hpc).toFun a
              have hstrict : ∃ j : Fin (p + 1),
                  imgOf (SimplexHom.comp (subsetIncl S hpc) u.val) j = false ∧ S j = true := by
                refine ⟨j₀, ?_, nthTrue_mem (p + 1) S _ _⟩
                cases himg : imgOf (SimplexHom.comp (subsetIncl S hpc) u.val) j₀
                · rfl
                · exfalso
                  rcases (imgOf_eq_true_iff _ j₀).mp himg with ⟨i, hi⟩
                  have hcb := congrArg (countBelow (p + 1) S) hi
                  dsimp only [SimplexHom.comp, subsetIncl, j₀] at hcb
                  rw [countBelow_nthTrue, countBelow_nthTrue] at hcb
                  exact ha i (Fin.ext hcb)
              have hlt := subsetRank_lt_of_strict_subset hsub hstrict
              rw [hrank] at hlt
              exact hlt⟩
          natural := fun _ _ => rfl }
      let topD : SSetHom (horn m l) (mapH (stdSimplex d) X) :=
        { app := fun q y => (mapHRes subMap X).app q (top.app q y)
          natural := fun v y => by rw [top.natural]; rfl }
      let botD : SSetHom (stdSimplex m) (mapH (bdrySimplex d) X) :=
        { app := fun q g => (mapHRes bdryMap X).app q (liftN.app q g)
          natural := fun v g => by rw [liftN.natural]; rfl }
      have hcommD : ∀ (q : Nat) (y : (horn m l).obj q),
          (mapHRes (bdryIncl d) X).app q (topD.app q y) =
            botD.app q ((hornIncl m l).app q y) := by
        intro q y
        apply SSetHom.ext
        intro r u
        have hl := congrArg (fun (γ : SSetHom (filtSSet p N) (horizSlice X q)) =>
          γ.app r (bdryMap.app r u)) (hliftN q y)
        exact hl.symm
      rcases hReedy d m hm l topD botD hcommD with ⟨liftD, htopD, hbotD⟩
      -- Glue `liftN` (on `rank < N`) and `liftD` (on `rank = N`, i.e., `imgOf f = S`).
      let liftApp : (q r : Nat) → (stdSimplex m).obj q → (filtSSet p (N + 1)).obj r → X.obj r q :=
        fun q r g x =>
          if hlt : subsetRank (p + 1) (imgOf x.val) < N then
            (liftN.app q g).app r ⟨x.val, hlt⟩
          else
            have heqN : subsetRank (p + 1) (imgOf x.val) = N := by
              have hx := x.property; omega
            have himgS : imgOf x.val = S := subsetRank_inj (heqN.trans hrank.symm)
            have hfS : ∀ i : Fin (r + 1), S (x.val.toFun i) = true := fun i => by
              rw [← himgS]
              exact (imgOf_eq_true_iff x.val (x.val.toFun i)).mpr ⟨i, rfl⟩
            (liftD.app q g).app r (factorSubset S hpc x.val hfS)
      have hliftApp_lt : ∀ (q r : Nat) (g : (stdSimplex m).obj q) (f : SimplexHom r p)
          (hlt : subsetRank (p + 1) (imgOf f) < N)
          (hlt' : subsetRank (p + 1) (imgOf f) < N + 1),
          liftApp q r g ⟨f, hlt'⟩ = (liftN.app q g).app r ⟨f, hlt⟩ := by
        intro q r g f hlt hlt'
        exact dif_pos hlt
      have hliftApp_sub : ∀ (q r : Nat) (g : (stdSimplex m).obj q) (f : SimplexHom r p)
          (hfS : ∀ i : Fin (r + 1), S (f.toFun i) = true)
          (hlt' : subsetRank (p + 1) (imgOf f) < N + 1),
          liftApp q r g ⟨f, hlt'⟩ = (liftD.app q g).app r (factorSubset S hpc f hfS) := by
        intro q r g f hfS hlt'
        rcases Decidable.em (subsetRank (p + 1) (imgOf f) < N) with hlt | hlt
        · refine (dif_pos hlt).trans ?_
          -- Here `imgOf f ⊆ S` AND `subsetRank (imgOf f) < N = subsetRank S`, so `imgOf f ⊊ S`,
          -- hence `factorSubset S hpc f hfS` is in `bdrySimplex d`!
          have hu_bdry : ∃ a : Fin (d + 1), ∀ i : Fin (r + 1),
              (factorSubset S hpc f hfS).toFun i ≠ a := by
            have hne : imgOf f ≠ S := fun heq => by rw [heq, hrank] at hlt; omega
            have hex : finAny (p + 1) (fun j => decide (imgOf f j ≠ S j)) = true := by
              cases hfa : finAny (p + 1) (fun j => decide (imgOf f j ≠ S j))
              · exfalso
                apply hne
                funext j
                exact Decidable.byContradiction fun hnj => by
                  have ht : finAny (p + 1) (fun j => decide (imgOf f j ≠ S j)) = true :=
                    (finAny_eq_true_iff (p + 1) _).mpr ⟨j, decide_eq_true hnj⟩
                  rw [hfa] at ht; cases ht
              · rfl
            rcases (finAny_eq_true_iff (p + 1) _).mp hex with ⟨j, hj⟩
            have hnj : imgOf f j ≠ S j := of_decide_eq_true hj
            have hSj : S j = true := by
              cases hsj : S j
              · exfalso
                cases himgj : imgOf f j
                · exact hnj (himgj.trans hsj.symm)
                · rcases (imgOf_eq_true_iff f j).mp himgj with ⟨i, hi⟩
                  have := hfS i; rw [hi, hsj] at this; cases this
              · rfl
            have himgj : imgOf f j = false := by
              cases h : imgOf f j
              · rfl
              · exact absurd (h.trans hSj.symm) hnj
            refine ⟨⟨countBelow (p + 1) S j, Nat.lt_of_lt_of_eq (countBelow_lt_popcount (p + 1) S j hSj) hpc⟩,
              fun i heq => ?_⟩
            have h1 := congrArg (fun a : Fin (d + 1) => (subsetIncl S hpc).toFun a) heq
            have h2 := congrArg (fun h => h.toFun i) (subsetIncl_comp_factorSubset S hpc f hfS)
            dsimp only [SimplexHom.comp] at h2
            rw [h2] at h1
            dsimp only [subsetIncl] at h1
            rw [nthTrue_countBelow (p + 1) S j hSj] at h1
            have ht := (imgOf_eq_true_iff f j).mpr ⟨i, h1⟩
            rw [himgj] at ht; cases ht
          have hbD := congrArg (fun (γ : SSetHom (bdrySimplex d) (horizSlice X q)) =>
            γ.app r ⟨factorSubset S hpc f hfS, hu_bdry⟩) (hbotD q g)
          dsimp only [mapHRes, bdryIncl, botD, bdryMap] at hbD
          rw [hbD]
          have hsub : (⟨SimplexHom.comp (subsetIncl S hpc) (factorSubset S hpc f hfS),
              (bdryMap.app r ⟨factorSubset S hpc f hfS, hu_bdry⟩).property⟩ :
              (filtSSet p N).obj r) = ⟨f, hlt⟩ := by
            apply Subtype.ext
            exact subsetIncl_comp_factorSubset S hpc f hfS
          exact congrArg (fun z => (liftN.app q g).app r z) hsub.symm
        · exact dif_neg hlt
      refine ⟨{
        app := fun q g =>
          { app := fun r x => liftApp q r g x
            natural := fun {r₁ r₂} u x => by
              dsimp only [horizSlice, filtSSet]
              rcases Decidable.em (subsetRank (p + 1) (imgOf x.val) < N) with hlt | hlt
              · have hlt' : subsetRank (p + 1) (imgOf (SimplexHom.comp x.val u)) < N :=
                  Nat.lt_of_le_of_lt (subsetRank_le_of_subset (imgOf_comp_subset x.val u)) hlt
                rw [hliftApp_lt q r₁ g (SimplexHom.comp x.val u) hlt' (Nat.lt_succ_of_lt hlt'),
                    hliftApp_lt q r₂ g x.val hlt x.property]
                exact (liftN.app q g).natural u ⟨x.val, hlt⟩
              · have heqN : subsetRank (p + 1) (imgOf x.val) = N := by
                  have hx := x.property; omega
                have himgS : imgOf x.val = S := subsetRank_inj (heqN.trans hrank.symm)
                have hfS : ∀ i : Fin (r₂ + 1), S (x.val.toFun i) = true := fun i => by
                  rw [← himgS]; exact (imgOf_eq_true_iff x.val (x.val.toFun i)).mpr ⟨i, rfl⟩
                rw [hliftApp_sub q r₁ g (SimplexHom.comp x.val u) (fun i => hfS (u.toFun i))
                      ((filtSSet p (N + 1)).map u x).property,
                    hliftApp_sub q r₂ g x.val hfS x.property]
                rw [factorSubset_comp S hpc x.val u hfS]
                exact (liftD.app q g).natural u (factorSubset S hpc x.val hfS) }
        natural := fun {q₁ q₂} v g => by
          apply SSetHom.ext
          intro r x
          dsimp only [mapH, stdSimplex]
          rcases Decidable.em (subsetRank (p + 1) (imgOf x.val) < N) with hlt | hlt
          · rw [hliftApp_lt q₁ r (SimplexHom.comp g v) x.val hlt x.property,
                hliftApp_lt q₂ r g x.val hlt x.property]
            exact congrArg (fun (γ : SSetHom (filtSSet p N) (horizSlice X q₁)) =>
              γ.app r ⟨x.val, hlt⟩) (liftN.natural v g)
          · have heqN : subsetRank (p + 1) (imgOf x.val) = N := by
              have hx := x.property; omega
            have himgS : imgOf x.val = S := subsetRank_inj (heqN.trans hrank.symm)
            have hfS : ∀ i : Fin (r + 1), S (x.val.toFun i) = true := fun i => by
              rw [← himgS]; exact (imgOf_eq_true_iff x.val (x.val.toFun i)).mpr ⟨i, rfl⟩
            rw [hliftApp_sub q₁ r (SimplexHom.comp g v) x.val hfS x.property,
                hliftApp_sub q₂ r g x.val hfS x.property]
            exact congrArg (fun (γ : SSetHom (stdSimplex d) (horizSlice X q₁)) =>
              γ.app r (factorSubset S hpc x.val hfS)) (liftD.natural v g)
      }, ?_⟩
      intro q y
      apply SSetHom.ext
      intro r x
      dsimp only [hornIncl]
      rcases Decidable.em (subsetRank (p + 1) (imgOf x.val) < N) with hlt | hlt
      · rw [hliftApp_lt q r y.val x.val hlt x.property]
        exact congrArg (fun (γ : SSetHom (filtSSet p N) (horizSlice X q)) =>
          γ.app r ⟨x.val, hlt⟩) (hliftN q y)
      · have heqN : subsetRank (p + 1) (imgOf x.val) = N := by
          have hx := x.property; omega
        have himgS : imgOf x.val = S := subsetRank_inj (heqN.trans hrank.symm)
        have hfS : ∀ i : Fin (r + 1), S (x.val.toFun i) = true := fun i => by
          rw [← himgS]; exact (imgOf_eq_true_iff x.val (x.val.toFun i)).mpr ⟨i, rfl⟩
        rw [hliftApp_sub q r y.val x.val hfS x.property]
        have htD := congrArg (fun (γ : SSetHom (stdSimplex d) (horizSlice X q)) =>
          γ.app r (factorSubset S hpc x.val hfS)) (htopD q y)
        dsimp only [hornIncl, topD, mapHRes, subMap] at htD
        rw [htD]
        have hsub : (⟨SimplexHom.comp (subsetIncl S hpc) (factorSubset S hpc x.val hfS),
            (subMap.app r (factorSubset S hpc x.val hfS)).property⟩ :
            (filtSSet p (N + 1)).obj r) = x := by
          apply Subtype.ext
          exact subsetIncl_comp_factorSubset S hpc x.val hfS
        exact congrArg (fun z => (top.app q y).app r z) hsub
  · -- No valid non-empty subset has rank `N`: `filtSSet p (N + 1)` has the exact same simplices as `filtSSet p N`.
    have hlt_all : ∀ {r : Nat} (x : (filtSSet p (N + 1)).obj r),
        subsetRank (p + 1) (imgOf x.val) < N := by
      intro r x
      refine Decidable.byContradiction fun hge => ?_
      have heqN : subsetRank (p + 1) (imgOf x.val) = N := by
        have hx := x.property; omega
      have hbm : bitmask (p + 1) (imgOf x.val) = N % 2 ^ (p + 1) := by
        have h1 := congrArg (fun z => z % 2 ^ (p + 1)) heqN
        unfold subsetRank at h1
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (bitmask_lt (p + 1) (imgOf x.val))] at h1
        exact h1
      have himgS : imgOf x.val = S := by
        funext j
        dsimp only [S]
        rw [← hbm]
        exact (decodeMask_bitmask (p + 1) (imgOf x.val) j).symm
      have hpos : 0 < popcount (p + 1) S := by
        rw [← himgS]
        exact popcount_pos_of_mem (p + 1) (imgOf x.val) (x.val.toFun ⟨0, Nat.zero_lt_succ r⟩)
          ((imgOf_eq_true_iff x.val _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩)
      exact hhit ⟨himgS ▸ heqN, hpos⟩
    refine ⟨{
      app := fun q g =>
        { app := fun r x => (liftN.app q g).app r ⟨x.val, hlt_all x⟩
          natural := fun u x => (liftN.app q g).natural u ⟨x.val, hlt_all x⟩ }
      natural := fun v g => by
        apply SSetHom.ext
        intro r x
        exact congrArg (fun (γ : SSetHom (filtSSet p N) (horizSlice X _)) =>
          γ.app r ⟨x.val, hlt_all x⟩) (liftN.natural v g)
    }, ?_⟩
    intro q y
    apply SSetHom.ext
    intro r x
    exact congrArg (fun (γ : SSetHom (filtSSet p N) (horizSlice X q)) =>
      γ.app r ⟨x.val, hlt_all x⟩) (hliftN q y)

/-- Part (2b): Every Reedy fibrant bisimplicial set has Kan vertical slices `vertSlice X p`. -/
private theorem isReedyFibrant_implies_vertKan {X : BiSSet} (hReedy : IsReedyFibrant X) :
    ∀ p : Nat, IsKanComplex (vertSlice X p) := by
  intro p
  -- First prove `∀ N, IsKanComplex (mapH (filtSSet p N) X)` by induction on `N`.
  have hfilt : ∀ N : Nat, IsKanComplex (mapH (filtSSet p N) X) := by
    intro N
    induction N with
    | zero =>
      intro m _ l _
      refine ⟨{
        app := fun _ _ =>
          { app := fun _ x => absurd x.property (Nat.not_lt_zero _)
            natural := fun _ x => absurd x.property (Nat.not_lt_zero _) }
        natural := fun _ _ => by
          apply SSetHom.ext
          intro _ x
          exact absurd x.property (Nat.not_lt_zero _)
      }, ?_⟩
      intro _ _
      apply SSetHom.ext
      intro _ x
      exact absurd x.property (Nat.not_lt_zero _)
    | succ N ih => exact filtSSet_kan_step hReedy p N ih
  -- For `Nmax = (p + 2) * 2^(p + 1)`, every simplex of `Δ^p` belongs to `filtSSet p Nmax`.
  let Nmax : Nat := (p + 2) * 2 ^ (p + 1)
  have hall : ∀ {r : Nat} (f : SimplexHom r p), subsetRank (p + 1) (imgOf f) < Nmax := by
    intro r f
    unfold subsetRank Nmax
    have hpc := popcount_le_n (p + 1) (imgOf f)
    have hbm := bitmask_lt (p + 1) (imgOf f)
    have hmul : popcount (p + 1) (imgOf f) * 2 ^ (p + 1) ≤ (p + 1) * 2 ^ (p + 1) :=
      Nat.mul_le_mul_right (2 ^ (p + 1)) hpc
    have hstep : (p + 1) * 2 ^ (p + 1) + 2 ^ (p + 1) = (p + 2) * 2 ^ (p + 1) := by
      rw [Nat.succ_mul (p + 1)]
    omega
  -- Transport `IsKanComplex` from `mapH (filtSSet p Nmax) X` to `vertSlice X p` via Yoneda.
  intro m hm l top
  let topM : SSetHom (horn m l) (mapH (filtSSet p Nmax) X) :=
    { app := fun q y =>
        { app := fun r x => X.map x.val (SimplexHom.id q) (top.app q y)
          natural := fun {r₁ r₂} u x =>
            X.map_comp x.val u (SimplexHom.id q) (SimplexHom.id q) (top.app q y) }
      natural := fun {q₁ q₂} v y => by
        apply SSetHom.ext
        intro r x
        dsimp only [mapH]
        have hnat := top.natural v y
        dsimp only [vertSlice] at hnat
        rw [hnat, ← X.map_comp (SimplexHom.id p) x.val v (SimplexHom.id q₁)]
        exact X.map_comp x.val (SimplexHom.id r) (SimplexHom.id q₂) v (top.app q₂ y) }
  rcases hfilt Nmax m hm l topM with ⟨liftM, hliftM⟩
  refine ⟨{
    app := fun q g => (liftM.app q g).app p ⟨SimplexHom.id p, hall (SimplexHom.id p)⟩
    natural := fun {q₁ q₂} v g => by
      dsimp only [vertSlice, stdSimplex]
      exact congrArg (fun (γ : SSetHom (filtSSet p Nmax) (horizSlice X q₁)) =>
        γ.app p ⟨SimplexHom.id p, hall (SimplexHom.id p)⟩) (liftM.natural v g)
  }, ?_⟩
  intro q y
  have h1 := congrArg (fun (γ : SSetHom (filtSSet p Nmax) (horizSlice X q)) =>
    γ.app p ⟨SimplexHom.id p, hall (SimplexHom.id p)⟩) (hliftM q y)
  exact h1.trans (X.map_id p q (top.app q y))

/-- Part (2c): Reedy fibrancy in both directions implies `IsBiLevelwiseKan`. -/
private theorem biReedy_implies_biLevelwiseKan {X : BiSSet}
    (h1 : IsReedyFibrant X) (h2 : IsReedyFibrant (transposeBiSSet X)) :
    IsBiLevelwiseKan X :=
  ⟨isReedyFibrant_implies_vertKan h2, isReedyFibrant_implies_vertKan h1⟩

end ReedyImpliesVertKan

section Witnesses

/-!
### Connectedness of horns `Λ^n_k` (`n ≥ 1`)
Every morphism `α : Λ^n_k → K` into a discrete simplicial set `K` (whose `map` is the identity)
is constant across all simplices.
-/

private lemma horn_vertex_k {n : Nat} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    ∃ j : Fin (n + 1), j ≠ k ∧ ∀ _ : Fin 1, (constHom 0 n k).toFun ⟨0, Nat.zero_lt_one⟩ ≠ j := by
  rcases Decidable.em (k.val = 0) with hk0 | hk0
  · refine ⟨⟨1, by omega⟩, ?_, fun _ heq => ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · have := congrArg Fin.val heq; dsimp only [constHom] at this; omega
  · refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_, fun _ heq => ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · have := congrArg Fin.val heq; dsimp only [constHom] at this; omega

/-- Any invariant map from `horn n k` (`n ≥ 1`) to a fixed type `A` is constant. -/
private lemma horn_hom_const {n : Nat} (hn : 1 ≤ n) (k : Fin (n + 1)) {A : Type}
    (α : (p : Nat) → (horn n k).obj p → A)
    (hnat : ∀ {p₁ p₂ : Nat} (u : SimplexHom p₁ p₂) (x : (horn n k).obj p₂),
      α p₁ ((horn n k).map u x) = α p₂ x) :
    ∀ (p : Nat) (x : (horn n k).obj p),
      α p x = α 0 ⟨constHom 0 n k, by
        rcases horn_vertex_k hn k with ⟨j, hjk, hj⟩
        exact ⟨j, hjk, fun i => by
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩⟩ := by
  have hk_mem : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1, (constHom 0 n k).toFun i ≠ j := by
    rcases horn_vertex_k hn k with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, fun i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩
  intro p x
  let v : Fin (n + 1) := x.val.toFun ⟨0, Nat.zero_lt_succ p⟩
  have hv_mem : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1, (constHom 0 n v).toFun i ≠ j := by
    rcases x.property with ⟨j, hjk, hmiss⟩
    exact ⟨j, hjk, fun _ => hmiss ⟨0, Nat.zero_lt_succ p⟩⟩
  have h1 : α p x = α 0 ⟨constHom 0 n v, hv_mem⟩ := by
    have hn0 := hnat (constHom 0 p ⟨0, Nat.zero_lt_succ p⟩) x
    have heq : (horn n k).map (constHom 0 p ⟨0, Nat.zero_lt_succ p⟩) x = ⟨constHom 0 n v, hv_mem⟩ := by
      apply Subtype.ext; apply SimplexHom.ext; intro _; rfl
    rw [heq] at hn0
    exact hn0.symm
  rw [h1]
  rcases Decidable.em (v = k) with hvk | hvk
  · have heq : (⟨constHom 0 n v, hv_mem⟩ : (horn n k).obj 0) = ⟨constHom 0 n k, hk_mem⟩ := by
      apply Subtype.ext; dsimp only; rw [hvk]
    exact congrArg (α 0) heq
  · rcases hv_mem with ⟨j, hjk, hmiss⟩
    have hjv : j ≠ v := fun heq => hmiss ⟨0, Nat.zero_lt_one⟩ heq.symm
    let e : SimplexHom 1 n :=
      if hle : v.val ≤ k.val then
        { toFun := fun i => if i.val = 0 then v else k
          mono := fun a b hab => by
            split
            · split
              · exact Nat.le_refl _
              · exact hle
            · split
              · next ha hb => omega
              · exact Nat.le_refl _ }
      else
        { toFun := fun i => if i.val = 0 then k else v
          mono := fun a b hab => by
            split
            · split
              · exact Nat.le_refl _
              · omega
            · split
              · next ha hb => omega
              · exact Nat.le_refl _ }
    have he_mem : ∃ j' : Fin (n + 1), j' ≠ k ∧ ∀ i : Fin 2, e.toFun i ≠ j' := by
      refine ⟨j, hjk, fun i => ?_⟩
      dsimp only [e]
      split
      · dsimp only
        split
        · exact fun heq => hjv heq.symm
        · exact fun heq => hjk heq.symm
      · dsimp only
        split
        · exact fun heq => hjk heq.symm
        · exact fun heq => hjv heq.symm
    have h0 := hnat (constHom 0 1 ⟨0, by omega⟩) ⟨e, he_mem⟩
    have h2 := hnat (constHom 0 1 ⟨1, by omega⟩) ⟨e, he_mem⟩
    rcases Decidable.em (v.val ≤ k.val) with hle | hle
    · have he0 : (horn n k).map (constHom 0 1 ⟨0, by omega⟩) ⟨e, he_mem⟩ =
          ⟨constHom 0 n v, ⟨j, hjk, hmiss⟩⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro i
        dsimp only [horn, SimplexHom.comp, constHom, e]
        rw [dif_pos hle]; rfl
      have he1 : (horn n k).map (constHom 0 1 ⟨1, by omega⟩) ⟨e, he_mem⟩ =
          ⟨constHom 0 n k, hk_mem⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro i
        dsimp only [horn, SimplexHom.comp, constHom, e]
        rw [dif_pos hle]; rfl
      rw [he0] at h0; rw [he1] at h2
      exact h0.trans h2.symm
    · have he0 : (horn n k).map (constHom 0 1 ⟨0, by omega⟩) ⟨e, he_mem⟩ =
          ⟨constHom 0 n k, hk_mem⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro i
        dsimp only [horn, SimplexHom.comp, constHom, e]
        rw [dif_neg hle]; rfl
      have he1 : (horn n k).map (constHom 0 1 ⟨1, by omega⟩) ⟨e, he_mem⟩ =
          ⟨constHom 0 n v, ⟨j, hjk, hmiss⟩⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro i
        dsimp only [horn, SimplexHom.comp, constHom, e]
        rw [dif_neg hle]; rfl
      rw [he0] at h0; rw [he1] at h2
      exact h2.trans h0.symm

/-- Every `horizConst K` is bi-fibrant. -/
private theorem horizConst_isBiFibrant (K : SSet) : IsBiFibrant (horizConst K) := by
  intro n hn k m _ l top bot hcomm
  have hk_mem : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1, (constHom 0 n k).toFun i ≠ j := by
    rcases horn_vertex_k hn k with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, fun i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩
  refine ⟨{
    app := fun q g =>
      { app := fun _ _ => (bot.app q g).app 0 ⟨constHom 0 n k, hk_mem⟩
        natural := fun _ _ => (K.map_id q _).symm }
    natural := fun {q₁ q₂} v g => by
      apply SSetHom.ext
      intro _ _
      exact congrArg (fun (γ : SSetHom (horn n k) (horizSlice (horizConst K) q₁)) =>
        γ.app 0 ⟨constHom 0 n k, hk_mem⟩) (bot.natural v g)
  }, ?_, ?_⟩
  · intro q y
    apply SSetHom.ext
    intro p f
    dsimp only [hornIncl]
    have hc := congrArg (fun (γ : SSetHom (horn n k) (horizSlice (horizConst K) q)) =>
      γ.app 0 ⟨constHom 0 n k, hk_mem⟩) (hcomm q y)
    dsimp only [mapHRes, hornIncl] at hc
    rw [← hc]
    -- `top.app q y : stdSimplex n → horizSlice (horizConst K) q` is constant since `horizSlice` is discrete.
    have h1 := (top.app q y).natural (constHom 0 n k) (SimplexHom.id n)
    have h2 := (top.app q y).natural f (SimplexHom.id n)
    dsimp only [horizSlice, horizConst, stdSimplex] at h1 h2
    have hid : SimplexHom.comp (SimplexHom.id n) f = f := by apply SimplexHom.ext; intro _; rfl
    have hidk : SimplexHom.comp (SimplexHom.id n) (constHom 0 n k) = constHom 0 n k := by
      apply SimplexHom.ext; intro _; rfl
    rw [hid] at h2; rw [hidk] at h1
    rw [h1, h2]
  · intro q g
    apply SSetHom.ext
    intro p x
    dsimp only [mapHRes, hornIncl]
    exact (horn_hom_const hn k (bot.app q g).app
      (fun u z => ((bot.app q g).natural u z).trans (K.map_id q _)) p x).symm

/-- `chaoticSimplex` is a Kan complex. -/
private lemma chaoticSimplex_isKan : IsKanComplex chaoticSimplex := by
  intro m hm l top
  let Φ : Fin (m + 1) → Bool := fun j =>
    if h : inHornBool m l (constHom 0 m j) = true then
      (top.app 0 ⟨constHom 0 m j, (inHornBool_eq_true_iff m l (constHom 0 m j)).mp h⟩)
        ⟨0, Nat.zero_lt_one⟩
    else false
  refine ⟨{
    app := fun _ g => fun i => Φ (g.toFun i)
    natural := fun _ _ => rfl
  }, ?_⟩
  intro q x
  funext i
  dsimp only [hornIncl, Φ]
  have hv : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ a : Fin 1, (constHom 0 m (x.val.toFun i)).toFun a ≠ j := by
    rcases x.property with ⟨j, hjl, hmiss⟩
    exact ⟨j, hjl, fun _ => hmiss i⟩
  rw [dif_pos ((inHornBool_eq_true_iff m l (constHom 0 m (x.val.toFun i))).mpr hv)]
  have hnat := top.natural (constHom 0 q i) x
  have hval := congrArg (fun (u : Fin 1 → Bool) => u ⟨0, Nat.zero_lt_one⟩) hnat
  exact hval

/-- Part (3a): `chaoticBiSimplex` is Reedy fibrant (in both directions), bi-fibrant, and bi-levelwise Kan. -/
private lemma chaoticBiSimplex_isReedy : IsReedyFibrant chaoticBiSimplex := by
  intro n m hm l top bot hcomm
  cases n with
  | zero =>
    let Φ : Fin 1 → Fin (m + 1) → Bool := fun _ j =>
      if h : inHornBool m l (constHom 0 m j) = true then
        ((top.app 0 ⟨constHom 0 m j, (inHornBool_eq_true_iff m l (constHom 0 m j)).mp h⟩).app
          0 (SimplexHom.id 0)) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      else false
    refine ⟨{
      app := fun q g =>
        { app := fun p f => fun a b => Φ (f.toFun a) (g.toFun b)
          natural := fun _ _ => rfl }
      natural := fun _ _ => rfl
    }, ?_, ?_⟩
    · intro q y
      apply SSetHom.ext
      intro p f
      funext a b
      dsimp only [hornIncl, Φ]
      have hv : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ c : Fin 1, (constHom 0 m (y.val.toFun b)).toFun c ≠ j := by
        rcases y.property with ⟨j, hjl, hmiss⟩
        exact ⟨j, hjl, fun _ => hmiss b⟩
      rw [dif_pos ((inHornBool_eq_true_iff m l (constHom 0 m (y.val.toFun b))).mpr hv)]
      have h1 := top.natural (constHom 0 q b) y
      have hy0 : (horn m l).map (constHom 0 q b) y = ⟨constHom 0 m (y.val.toFun b), hv⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro _; rfl
      rw [hy0] at h1
      have h1' : (top.app 0 ⟨constHom 0 m (y.val.toFun b), hv⟩).app 0 (SimplexHom.id 0)
          ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          (top.app q y).app 0 (SimplexHom.id 0) ⟨0, Nat.zero_lt_one⟩ b :=
        congrArg (fun (γ : SSetHom (stdSimplex 0) (horizSlice chaoticBiSimplex 0)) =>
          γ.app 0 (SimplexHom.id 0) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) h1
      have h2 := (top.app q y).natural (constHom 0 p a) f
      have hf0 : (stdSimplex 0).map (constHom 0 p a) f = SimplexHom.id 0 := by
        apply SimplexHom.ext; intro c; apply Fin.ext
        have := (f.toFun a).isLt; have := c.isLt; omega
      rw [hf0] at h2
      have h2' : (top.app q y).app 0 (SimplexHom.id 0) ⟨0, Nat.zero_lt_one⟩ b =
          (top.app q y).app p f a b :=
        congrArg (fun (u : Fin 1 → Fin (q + 1) → Bool) => u ⟨0, Nat.zero_lt_one⟩ b) h2
      exact h1'.trans h2'
    · intro q g
      apply SSetHom.ext
      intro p x
      rcases x.property with ⟨j, hmiss⟩
      exfalso
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      have hf : x.val.toFun ⟨0, Nat.zero_lt_succ p⟩ = ⟨0, Nat.zero_lt_one⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (x.val.toFun ⟨0, Nat.zero_lt_succ p⟩).isLt)
      exact hmiss ⟨0, Nat.zero_lt_succ p⟩ (hf.trans hj.symm)
  | succ r =>
    have vBdry : ∀ i : Fin (r + 2), ∃ j : Fin (r + 2), ∀ a : Fin 1, (constHom 0 (r + 1) i).toFun a ≠ j := by
      intro i
      rcases Decidable.em (i.val = 0) with hi | hi
      · refine ⟨⟨1, by omega⟩, fun _ heq => ?_⟩
        have := congrArg Fin.val heq; dsimp only [constHom] at this; omega
      · refine ⟨⟨0, Nat.zero_lt_succ (r + 1)⟩, fun _ heq => ?_⟩
        have := congrArg Fin.val heq; dsimp only [constHom] at this; omega
    let Φ : Fin (r + 2) → Fin (m + 1) → Bool := fun i j =>
      ((bot.app 0 (constHom 0 m j)).app 0 ⟨constHom 0 (r + 1) i, vBdry i⟩)
        ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    refine ⟨{
      app := fun q g =>
        { app := fun p f => fun a b => Φ (f.toFun a) (g.toFun b)
          natural := fun _ _ => rfl }
      natural := fun _ _ => rfl
    }, ?_, ?_⟩
    · intro q y
      apply SSetHom.ext
      intro p f
      funext a b
      dsimp only [hornIncl, Φ]
      have h1 := bot.natural (constHom 0 q b) y.val
      have hy0 : (stdSimplex m).map (constHom 0 q b) y.val = constHom 0 m (y.val.toFun b) := by
        apply SimplexHom.ext; intro _; rfl
      rw [hy0] at h1
      have h1' : (bot.app 0 (constHom 0 m (y.val.toFun b))).app 0
          ⟨constHom 0 (r + 1) (f.toFun a), vBdry (f.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          (bot.app q y.val).app 0 ⟨constHom 0 (r + 1) (f.toFun a), vBdry (f.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ b :=
        congrArg (fun (γ : SSetHom (bdrySimplex (r + 1)) (horizSlice chaoticBiSimplex 0)) =>
          γ.app 0 ⟨constHom 0 (r + 1) (f.toFun a), vBdry (f.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) h1
      have hc : (top.app q y).app 0 (constHom 0 (r + 1) (f.toFun a)) ⟨0, Nat.zero_lt_one⟩ b =
          (bot.app q y.val).app 0 ⟨constHom 0 (r + 1) (f.toFun a), vBdry (f.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ b :=
        congrArg (fun (γ : SSetHom (bdrySimplex (r + 1)) (horizSlice chaoticBiSimplex q)) =>
          γ.app 0 ⟨constHom 0 (r + 1) (f.toFun a), vBdry (f.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ b) (hcomm q y)
      have h2 := (top.app q y).natural (constHom 0 p a) f
      have hf0 : (stdSimplex (r + 1)).map (constHom 0 p a) f = constHom 0 (r + 1) (f.toFun a) := by
        apply SimplexHom.ext; intro _; rfl
      rw [hf0] at h2
      have h2' : (top.app q y).app 0 (constHom 0 (r + 1) (f.toFun a)) ⟨0, Nat.zero_lt_one⟩ b =
          (top.app q y).app p f a b :=
        congrArg (fun (u : Fin 1 → Fin (q + 1) → Bool) => u ⟨0, Nat.zero_lt_one⟩ b) h2
      exact h1'.trans (hc.symm.trans h2')
    · intro q g
      apply SSetHom.ext
      intro p x
      funext a b
      dsimp only [mapHRes, bdryIncl, Φ]
      have h1 := bot.natural (constHom 0 q b) g
      have hg0 : (stdSimplex m).map (constHom 0 q b) g = constHom 0 m (g.toFun b) := by
        apply SimplexHom.ext; intro _; rfl
      rw [hg0] at h1
      have h1' : (bot.app 0 (constHom 0 m (g.toFun b))).app 0
          ⟨constHom 0 (r + 1) (x.val.toFun a), vBdry (x.val.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          (bot.app q g).app 0 ⟨constHom 0 (r + 1) (x.val.toFun a), vBdry (x.val.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ b :=
        congrArg (fun (γ : SSetHom (bdrySimplex (r + 1)) (horizSlice chaoticBiSimplex 0)) =>
          γ.app 0 ⟨constHom 0 (r + 1) (x.val.toFun a), vBdry (x.val.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) h1
      have h2 := (bot.app q g).natural (constHom 0 p a) x
      have hx0 : (bdrySimplex (r + 1)).map (constHom 0 p a) x =
          ⟨constHom 0 (r + 1) (x.val.toFun a), vBdry (x.val.toFun a)⟩ := by
        apply Subtype.ext; apply SimplexHom.ext; intro _; rfl
      rw [hx0] at h2
      have h2' : (bot.app q g).app 0 ⟨constHom 0 (r + 1) (x.val.toFun a), vBdry (x.val.toFun a)⟩ ⟨0, Nat.zero_lt_one⟩ b =
          (bot.app q g).app p x a b :=
        congrArg (fun (u : Fin 1 → Fin (q + 1) → Bool) => u ⟨0, Nat.zero_lt_one⟩ b) h2
      exact h1'.trans h2'

private lemma chaoticBiSimplex_transpose_isReedy :
    IsReedyFibrant (transposeBiSSet chaoticBiSimplex) := by
  intro n m hm l top bot hcomm
  -- Transfer via the isomorphism `transposeBiSSet chaoticBiSimplex ≅ chaoticBiSimplex` (`fun x a b => x b a`).
  let flipH : (q : Nat) → SSetHom (horizSlice (transposeBiSSet chaoticBiSimplex) q)
      (horizSlice chaoticBiSimplex q) := fun _ =>
    { app := fun _ x => fun a b => x b a
      natural := fun _ _ => rfl }
  let unflipH : (q : Nat) → SSetHom (horizSlice chaoticBiSimplex q)
      (horizSlice (transposeBiSSet chaoticBiSimplex) q) := fun _ =>
    { app := fun _ x => fun a b => x b a
      natural := fun _ _ => rfl }
  let top' : SSetHom (horn m l) (mapH (stdSimplex n) chaoticBiSimplex) :=
    { app := fun q y =>
        { app := fun p f => (flipH q).app p ((top.app q y).app p f)
          natural := fun u f => congrArg ((flipH q).app _) ((top.app q y).natural u f) }
      natural := fun v y => by
        apply SSetHom.ext; intro p f
        exact congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice (transposeBiSSet chaoticBiSimplex) _)) =>
          (flipH _).app p (γ.app p f)) (top.natural v y) }
  let bot' : SSetHom (stdSimplex m) (mapH (bdrySimplex n) chaoticBiSimplex) :=
    { app := fun q g =>
        { app := fun p x => (flipH q).app p ((bot.app q g).app p x)
          natural := fun u x => congrArg ((flipH q).app _) ((bot.app q g).natural u x) }
      natural := fun v g => by
        apply SSetHom.ext; intro p x
        exact congrArg (fun (γ : SSetHom (bdrySimplex n) (horizSlice (transposeBiSSet chaoticBiSimplex) _)) =>
          (flipH _).app p (γ.app p x)) (bot.natural v g) }
  have hcomm' : ∀ (q : Nat) (y : (horn m l).obj q),
      (mapHRes (bdryIncl n) chaoticBiSimplex).app q (top'.app q y) =
        bot'.app q ((hornIncl m l).app q y) := by
    intro q y
    apply SSetHom.ext; intro p x
    exact congrArg (fun (γ : SSetHom (bdrySimplex n) (horizSlice (transposeBiSSet chaoticBiSimplex) q)) =>
      (flipH q).app p (γ.app p x)) (hcomm q y)
  rcases chaoticBiSimplex_isReedy n m hm l top' bot' hcomm' with ⟨lift', htop', hbot'⟩
  refine ⟨{
    app := fun q g =>
      { app := fun p f => (unflipH q).app p ((lift'.app q g).app p f)
        natural := fun u f => congrArg ((unflipH q).app _) ((lift'.app q g).natural u f) }
    natural := fun v g => by
      apply SSetHom.ext; intro p f
      exact congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice chaoticBiSimplex _)) =>
        (unflipH _).app p (γ.app p f)) (lift'.natural v g)
  }, ?_, ?_⟩
  · intro q y
    apply SSetHom.ext; intro p f
    have ht := congrArg (fun (γ : SSetHom (stdSimplex n) (horizSlice chaoticBiSimplex q)) =>
      (unflipH q).app p (γ.app p f)) (htop' q y)
    exact ht
  · intro q g
    apply SSetHom.ext; intro p x
    have hb := congrArg (fun (γ : SSetHom (bdrySimplex n) (horizSlice chaoticBiSimplex q)) =>
      (unflipH q).app p (γ.app p x)) (hbot' q g)
    exact hb

/-- Part (3b): `stdSimplex 1` is NOT a Kan complex (outer horn `Λ^2_0` fails to fill). -/
private lemma not_stdSimplex1_isKan : ¬ IsKanComplex (stdSimplex 1) := by
  intro hKan
  let top : SSetHom (horn 2 ⟨0, by omega⟩) (stdSimplex 1) :=
    { app := fun q x =>
        { toFun := fun i => if (x.val.toFun i).val = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          mono := fun a b hab => by
            split
            · next ha =>
              split
              · exact Nat.le_refl 1
              · next hb =>
                -- `x.val a = 1`, `x.val b ≠ 1`, and `a ≤ b`, so `x.val b = 2`, contradicting `x ∈ Λ^2_0`.
                have hle := x.val.mono a b hab
                have hxb2 : (x.val.toFun b).val = 2 := by
                  have hlt := (x.val.toFun b).isLt; omega
                rcases x.property with ⟨j, hj0, hmiss⟩
                have hj12 : j.val = 1 ∨ j.val = 2 := by
                  have hlt := j.isLt
                  have hne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                  omega
                rcases hj12 with hj1 | hj2
                · exact absurd (Fin.ext (ha.trans hj1.symm)) (hmiss a)
                · exact absurd (Fin.ext (hxb2.trans hj2.symm)) (hmiss b)
            · exact Nat.zero_le _ }
      natural := fun _ _ => rfl }
  rcases hKan 2 (by omega) ⟨0, by omega⟩ top with ⟨lift, hlift⟩
  let h : SimplexHom 2 1 := lift.app 2 (SimplexHom.id 2)
  -- Vertex `1` in `Λ^2_0` maps to `1`.
  have hv1 : ∃ j : Fin 3, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 1, (constHom 0 2 ⟨1, by omega⟩).toFun i ≠ j :=
    ⟨⟨2, by omega⟩, (fun heq => by cases heq), (fun _ heq => by cases heq)⟩
  have h1 : h.toFun ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    have hnat := lift.natural (constHom 0 2 ⟨1, by omega⟩) (SimplexHom.id 2)
    have hl := hlift 0 ⟨constHom 0 2 ⟨1, by omega⟩, hv1⟩
    dsimp only [stdSimplex, hornIncl] at hnat hl
    have hc : SimplexHom.comp (SimplexHom.id 2) (constHom 0 2 ⟨1, by omega⟩) =
        constHom 0 2 ⟨1, by omega⟩ := by apply SimplexHom.ext; intro _; rfl
    rw [hc, hl] at hnat
    exact (congrArg (fun (u : SimplexHom 0 1) => u.toFun ⟨0, Nat.zero_lt_one⟩) hnat).symm
  -- Vertex `2` in `Λ^2_0` maps to `0`.
  have hv2 : ∃ j : Fin 3, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 1, (constHom 0 2 ⟨2, by omega⟩).toFun i ≠ j :=
    ⟨⟨1, by omega⟩, (fun heq => by cases heq), (fun _ heq => by cases heq)⟩
  have h2 : h.toFun ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    have hnat := lift.natural (constHom 0 2 ⟨2, by omega⟩) (SimplexHom.id 2)
    have hl := hlift 0 ⟨constHom 0 2 ⟨2, by omega⟩, hv2⟩
    dsimp only [stdSimplex, hornIncl] at hnat hl
    have hc : SimplexHom.comp (SimplexHom.id 2) (constHom 0 2 ⟨2, by omega⟩) =
        constHom 0 2 ⟨2, by omega⟩ := by apply SimplexHom.ext; intro _; rfl
    rw [hc, hl] at hnat
    exact (congrArg (fun (u : SimplexHom 0 1) => u.toFun ⟨0, Nat.zero_lt_one⟩) hnat).symm
  have hmono : (h.toFun ⟨1, by omega⟩).val ≤ (h.toFun ⟨2, by omega⟩).val :=
    h.mono ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)
  rw [h1, h2] at hmono
  exact Nat.not_succ_le_zero 0 hmono

/-- Part (3c): `axesUnion` is bi-levelwise Kan. -/
private lemma axesUnion_horizKan (q : Nat) : IsKanComplex (horizSlice axesUnion q) := by
  intro m hm l top
  have hl_mem : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (constHom 0 m l).toFun i ≠ j := by
    rcases horn_vertex_k hm l with ⟨j, hjl, hj⟩
    exact ⟨j, hjl, fun i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩
  -- The second coordinate of `top` is constant across `Λ^m_l`.
  let discS : SSet :=
    { obj := fun _ => Fin (q + 1) → Bool
      map := fun _ x => x
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  let proj2 : SSetHom (horn m l) discS :=
    { app := fun r x => (top.app r x).val.2
      natural := fun u x => congrArg (fun z => z.val.2) (top.natural u x) }
  let v₀ : Fin (q + 1) → Bool := (top.app 0 ⟨constHom 0 m l, hl_mem⟩).val.2
  have hv_const : ∀ (r : Nat) (x : (horn m l).obj r), (top.app r x).val.2 = v₀ :=
    fun r x => horn_hom_const hm l proj2.app (fun u z => proj2.natural u z) r x
  rcases Decidable.em (finAll (q + 1) (fun j => decide (v₀ j = false)) = true) with hv0 | hv0
  · have hv0_false : ∀ j : Fin (q + 1), v₀ j = false := fun j =>
      of_decide_eq_true ((finAll_eq_true_iff (q + 1) _).mp hv0 j)
    let top1 : SSetHom (horn m l) chaoticSimplex :=
      { app := fun r x => (top.app r x).val.1
        natural := fun u x => congrArg (fun z => z.val.1) (top.natural u x) }
    rcases chaoticSimplex_isKan m hm l top1 with ⟨lift1, hlift1⟩
    refine ⟨{
      app := fun r g => ⟨(lift1.app r g, v₀), Or.inr hv0_false⟩
      natural := fun u g => by
        apply Subtype.ext
        exact Prod.ext (lift1.natural u g) rfl
    }, ?_⟩
    intro r x
    apply Subtype.ext
    exact Prod.ext (hlift1 r x) (hv_const r x).symm
  · -- Some coordinate of `v₀` is `true`, so every simplex of `top` must have first coordinate identically `false`.
    have hu_false : ∀ (r : Nat) (x : (horn m l).obj r) (i : Fin (r + 1)),
        (top.app r x).val.1 i = false := by
      intro r x
      rcases (top.app r x).property with h1 | h2
      · exact h1
      · exfalso
        apply hv0
        rw [finAll_eq_true_iff]
        intro j
        rw [← hv_const r x]
        exact decide_eq_true (h2 j)
    refine ⟨{
      app := fun r _ => ⟨(fun _ => false, v₀), Or.inl (fun _ => rfl)⟩
      natural := fun _ _ => rfl
    }, ?_⟩
    intro r x
    apply Subtype.ext
    exact Prod.ext (funext fun i => (hu_false r x i).symm) (hv_const r x).symm

private lemma axesUnion_vertKan (p : Nat) : IsKanComplex (vertSlice axesUnion p) := by
  intro m hm l top
  have hl_mem : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (constHom 0 m l).toFun i ≠ j := by
    rcases horn_vertex_k hm l with ⟨j, hjl, hj⟩
    exact ⟨j, hjl, fun i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩
  let discS : SSet :=
    { obj := fun _ => Fin (p + 1) → Bool
      map := fun _ x => x
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  let proj1 : SSetHom (horn m l) discS :=
    { app := fun r x => (top.app r x).val.1
      natural := fun u x => congrArg (fun z => z.val.1) (top.natural u x) }
  let u₀ : Fin (p + 1) → Bool := (top.app 0 ⟨constHom 0 m l, hl_mem⟩).val.1
  have hu_const : ∀ (r : Nat) (x : (horn m l).obj r), (top.app r x).val.1 = u₀ :=
    fun r x => horn_hom_const hm l proj1.app (fun u z => proj1.natural u z) r x
  rcases Decidable.em (finAll (p + 1) (fun i => decide (u₀ i = false)) = true) with hu0 | hu0
  · have hu0_false : ∀ i : Fin (p + 1), u₀ i = false := fun i =>
      of_decide_eq_true ((finAll_eq_true_iff (p + 1) _).mp hu0 i)
    let top2 : SSetHom (horn m l) chaoticSimplex :=
      { app := fun r x => (top.app r x).val.2
        natural := fun u x => congrArg (fun z => z.val.2) (top.natural u x) }
    rcases chaoticSimplex_isKan m hm l top2 with ⟨lift2, hlift2⟩
    refine ⟨{
      app := fun r g => ⟨(u₀, lift2.app r g), Or.inl hu0_false⟩
      natural := fun u g => by
        apply Subtype.ext
        exact Prod.ext rfl (lift2.natural u g)
    }, ?_⟩
    intro r x
    apply Subtype.ext
    exact Prod.ext (hu_const r x).symm (hlift2 r x)
  · have hv_false : ∀ (r : Nat) (x : (horn m l).obj r) (j : Fin (r + 1)),
        (top.app r x).val.2 j = false := by
      intro r x
      rcases (top.app r x).property with h1 | h2
      · exfalso
        apply hu0
        rw [finAll_eq_true_iff]
        intro i
        rw [← hu_const r x]
        exact decide_eq_true (h1 i)
      · exact h2
    refine ⟨{
      app := fun r _ => ⟨(u₀, fun _ => false), Or.inr (fun _ => rfl)⟩
      natural := fun _ _ => rfl
    }, ?_⟩
    intro r x
    apply Subtype.ext
    exact Prod.ext (hu_const r x).symm (funext fun j => (hv_false r x j).symm)

/-- Part (3c): `axesUnion` is NOT bi-fibrant (fails `HasBiHornRLP` at `Λ^{1,1}_{0,0}`). -/
private lemma not_axesUnion_isBiFibrant : ¬ IsBiFibrant axesUnion := by
  rw [isBiFibrant_iff_hasBiHornRLP]
  intro hRLP
  let α : BiSSetHom (biHorn 1 1 ⟨0, by omega⟩ ⟨0, by omega⟩) axesUnion :=
    { app := fun p q x =>
        ⟨(fun i => decide ((x.val.1.toFun i).val = 1),
          fun j => decide ((x.val.2.toFun j).val = 1)), by
          rcases x.property with ⟨j, hj0, hmiss⟩ | ⟨j, hj0, hmiss⟩
          · refine Or.inl (fun i => ?_)
            have hj1 : j = ⟨1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              have hlt : j.val < 2 := j.isLt
              have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
              omega
            subst hj1
            have hne1 : (x.val.1.toFun i).val ≠ 1 := fun h => hmiss i (Fin.ext h)
            exact decide_eq_false hne1
          · refine Or.inr (fun j' => ?_)
            have hj1 : j = ⟨1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              have hlt : j.val < 2 := j.isLt
              have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
              omega
            subst hj1
            have hne1 : (x.val.2.toFun j').val ≠ 1 := fun h => hmiss j' (Fin.ext h)
            exact decide_eq_false hne1⟩
      natural := fun _ _ _ => rfl }
  rcases hRLP 1 1 (by omega) (by omega) ⟨0, by omega⟩ ⟨0, by omega⟩ α with ⟨β, hβ⟩
  let z := β.app 1 1 (SimplexHom.id 1, SimplexHom.id 1)
  -- Restrict to `(id_1, const_0) ∈ biHorn`: shows `z.val.1 1 = true`.
  have h1 : z.val.1 ⟨1, by omega⟩ = true := by
    have hnat := β.natural (SimplexHom.id 1) (constHom 0 1 ⟨0, by omega⟩) (SimplexHom.id 1, SimplexHom.id 1)
    have hmem : (∃ j : Fin 2, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 2, (SimplexHom.id 1).toFun i ≠ j) ∨
        (∃ j : Fin 2, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 1, (constHom 0 1 ⟨0, by omega⟩).toFun i ≠ j) :=
      Or.inr ⟨⟨1, by omega⟩, ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩
    have hb := hβ 1 0 ⟨(SimplexHom.id 1, constHom 0 1 ⟨0, by omega⟩), hmem⟩
    dsimp only [biHornIncl] at hb
    have hpair : (extProd (stdSimplex 1) (stdSimplex 1)).map (SimplexHom.id 1)
        (constHom 0 1 ⟨0, by omega⟩) (SimplexHom.id 1, SimplexHom.id 1) =
        (SimplexHom.id 1, constHom 0 1 ⟨0, by omega⟩) := by
      apply Prod.ext <;> apply SimplexHom.ext <;> intro _ <;> rfl
    rw [hpair, hb] at hnat
    exact (congrArg (fun w => w.val.1 ⟨1, by omega⟩) hnat).symm
  -- Restrict to `(const_0, id_1) ∈ biHorn`: shows `z.val.2 1 = true`.
  have h2 : z.val.2 ⟨1, by omega⟩ = true := by
    have hnat := β.natural (constHom 0 1 ⟨0, by omega⟩) (SimplexHom.id 1) (SimplexHom.id 1, SimplexHom.id 1)
    have hmem : (∃ j : Fin 2, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 1, (constHom 0 1 ⟨0, by omega⟩).toFun i ≠ j) ∨
        (∃ j : Fin 2, j ≠ ⟨0, by omega⟩ ∧ ∀ i : Fin 2, (SimplexHom.id 1).toFun i ≠ j) :=
      Or.inl ⟨⟨1, by omega⟩, ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩
    have hb := hβ 0 1 ⟨(constHom 0 1 ⟨0, by omega⟩, SimplexHom.id 1), hmem⟩
    dsimp only [biHornIncl] at hb
    have hpair : (extProd (stdSimplex 1) (stdSimplex 1)).map (constHom 0 1 ⟨0, by omega⟩)
        (SimplexHom.id 1) (SimplexHom.id 1, SimplexHom.id 1) =
        (constHom 0 1 ⟨0, by omega⟩, SimplexHom.id 1) := by
      apply Prod.ext <;> apply SimplexHom.ext <;> intro _ <;> rfl
    rw [hpair, hb] at hnat
    exact (congrArg (fun w => w.val.2 ⟨1, by omega⟩) hnat).symm
  rcases z.property with hu | hv
  · have := hu ⟨1, by omega⟩; rw [h1] at this; cases this
  · have := hv ⟨1, by omega⟩; rw [h2] at this; cases this

/-- Part (3d): `horizConst chaoticSimplex` is bi-levelwise Kan, yet NOT Reedy fibrant. -/
private lemma horizConst_chaotic_isBiLevelwiseKan :
    IsBiLevelwiseKan (horizConst chaoticSimplex) := by
  constructor
  · intro q m hm l top
    have hl_mem : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (constHom 0 m l).toFun i ≠ j := by
      rcases horn_vertex_k hm l with ⟨j, hjl, hj⟩
      exact ⟨j, hjl, fun i => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi; exact hj ⟨0, Nat.zero_lt_one⟩⟩
    refine ⟨{
      app := fun _ _ => top.app 0 ⟨constHom 0 m l, hl_mem⟩
      natural := fun _ _ => rfl
    }, ?_⟩
    intro r x
    exact (horn_hom_const hm l top.app (fun u z => top.natural u z) r x).symm
  · intro _
    exact chaoticSimplex_isKan

private lemma not_horizConst_chaotic_isReedy :
    ¬ IsReedyFibrant (horizConst chaoticSimplex) := by
  intro hReedy
  -- At `n = 1`, `m = 1, l = 0`: `top` is constantly `false`, `bot` sends `0 ↦ (false, false)`
  -- and `1 ↦ (false, true)` on `∂Δ^1 = {0} ⊔ {1}`.
  let top : SSetHom (horn 1 ⟨0, by omega⟩) (mapH (stdSimplex 1) (horizConst chaoticSimplex)) :=
    { app := fun _ _ =>
        { app := fun _ _ => fun _ => false
          natural := fun _ _ => rfl }
      natural := fun _ _ => rfl }
  let bot : SSetHom (stdSimplex 1) (mapH (bdrySimplex 1) (horizConst chaoticSimplex)) :=
    { app := fun q g =>
        { app := fun p x =>
            fun j => decide ((x.val.toFun ⟨0, Nat.zero_lt_succ p⟩).val = 1) &&
              decide ((g.toFun j).val = 1)
          natural := fun {p₁ p₂} u x => by
            -- Since `x ∈ ∂Δ^1`, `x.val` is constant, so `x.val (u 0) = x.val 0`.
            funext j
            have hconst : x.val.toFun (u.toFun ⟨0, Nat.zero_lt_succ p₁⟩) =
                x.val.toFun ⟨0, Nat.zero_lt_succ p₂⟩ := by
              rcases x.property with ⟨v, hv⟩
              apply Fin.ext
              have h1 := (x.val.toFun (u.toFun ⟨0, Nat.zero_lt_succ p₁⟩)).isLt
              have h2 := (x.val.toFun ⟨0, Nat.zero_lt_succ p₂⟩).isLt
              have hvlt := v.isLt
              have hne1 : (x.val.toFun (u.toFun ⟨0, Nat.zero_lt_succ p₁⟩)).val ≠ v.val :=
                fun h => hv _ (Fin.ext h)
              have hne2 : (x.val.toFun ⟨0, Nat.zero_lt_succ p₂⟩).val ≠ v.val :=
                fun h => hv _ (Fin.ext h)
              omega
            change (decide ((x.val.toFun (u.toFun ⟨0, Nat.zero_lt_succ p₁⟩)).val = 1) &&
                decide ((g.toFun j).val = 1)) =
              (decide ((x.val.toFun ⟨0, Nat.zero_lt_succ p₂⟩).val = 1) &&
                decide ((g.toFun j).val = 1))
            rw [hconst] }
      natural := fun _ _ => rfl }
  have hcomm : ∀ (q : Nat) (y : (horn 1 ⟨0, by omega⟩).obj q),
      (mapHRes (bdryIncl 1) (horizConst chaoticSimplex)).app q (top.app q y) =
        bot.app q ((hornIncl 1 ⟨0, by omega⟩).app q y) := by
    intro q y
    apply SSetHom.ext
    intro p x
    funext j
    rcases y.property with ⟨v, hv0, hmiss⟩
    have hv1 : v = ⟨1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      have hlt : v.val < 2 := v.isLt
      have hne : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
      omega
    subst hv1
    have hne1 : (y.val.toFun j).val ≠ 1 := fun h => hmiss j (Fin.ext h)
    change false = (decide ((x.val.toFun ⟨0, Nat.zero_lt_succ p⟩).val = 1) &&
      decide ((y.val.toFun j).val = 1))
    rw [decide_eq_false hne1]
    cases decide ((x.val.toFun ⟨0, Nat.zero_lt_succ p⟩).val = 1) <;> rfl
  rcases hReedy 1 1 (by omega) ⟨0, by omega⟩ top bot hcomm with ⟨lift, _, hbot⟩
  -- Evaluate `lift` at `g = constHom 0 1 1` on vertices `0` and `1` of `∂Δ^1`.
  have hv0 : ∃ j : Fin 2, ∀ i : Fin 1, (constHom 0 1 ⟨0, by omega⟩).toFun i ≠ j :=
    ⟨⟨1, by omega⟩, fun _ h => by cases h⟩
  have hv1 : ∃ j : Fin 2, ∀ i : Fin 1, (constHom 0 1 ⟨1, by omega⟩).toFun i ≠ j :=
    ⟨⟨0, by omega⟩, fun _ h => by cases h⟩
  let g1 : SimplexHom 0 1 := constHom 0 1 ⟨1, by omega⟩
  have hb0 : (lift.app 0 g1).app 0 (constHom 0 1 ⟨0, by omega⟩) ⟨0, Nat.zero_lt_one⟩ = false := by
    have h := congrArg (fun (γ : SSetHom (bdrySimplex 1) (horizSlice (horizConst chaoticSimplex) 0)) =>
      γ.app 0 ⟨constHom 0 1 ⟨0, by omega⟩, hv0⟩ ⟨0, Nat.zero_lt_one⟩) (hbot 0 g1)
    exact h
  have hb1 : (lift.app 0 g1).app 0 (constHom 0 1 ⟨1, by omega⟩) ⟨0, Nat.zero_lt_one⟩ = true := by
    have h := congrArg (fun (γ : SSetHom (bdrySimplex 1) (horizSlice (horizConst chaoticSimplex) 0)) =>
      γ.app 0 ⟨constHom 0 1 ⟨1, by omega⟩, hv1⟩ ⟨0, Nat.zero_lt_one⟩) (hbot 0 g1)
    exact h
  -- Both `(lift.app 0 g1).app 0 (constHom 0 1 0)` and `(lift.app 0 g1).app 0 (constHom 0 1 1)`
  -- equal `(lift.app 0 g1).app 1 (SimplexHom.id 1)` by naturality!
  have hn0 := (lift.app 0 g1).natural (constHom 0 1 ⟨0, by omega⟩) (SimplexHom.id 1)
  have hn1 := (lift.app 0 g1).natural (constHom 0 1 ⟨1, by omega⟩) (SimplexHom.id 1)
  dsimp only [horizSlice, horizConst, stdSimplex] at hn0 hn1
  have hc0 : SimplexHom.comp (SimplexHom.id 1) (constHom 0 1 ⟨0, by omega⟩) =
      constHom 0 1 ⟨0, by omega⟩ := by apply SimplexHom.ext; intro _; rfl
  have hc1 : SimplexHom.comp (SimplexHom.id 1) (constHom 0 1 ⟨1, by omega⟩) =
      constHom 0 1 ⟨1, by omega⟩ := by apply SimplexHom.ext; intro _; rfl
  rw [hc0] at hn0; rw [hc1] at hn1
  have heq : (lift.app 0 g1).app 0 (constHom 0 1 ⟨0, by omega⟩) ⟨0, Nat.zero_lt_one⟩ =
      (lift.app 0 g1).app 0 (constHom 0 1 ⟨1, by omega⟩) ⟨0, Nat.zero_lt_one⟩ :=
    congrArg (fun u => u ⟨0, Nat.zero_lt_one⟩) (hn0.trans hn1.symm)
  rw [hb0, hb1] at heq
  cases heq

end Witnesses

end OMA.S_mo_344533

open OMA.S_mo_344533 in
theorem OMA.solution : type_of% @OMA.S_mo_344533.main := by
  refine ⟨isBiFibrant_iff_hasBiHornRLP, isBiFibrant_iff_transpose,
    fun X hR => ⟨isReedyFibrant_implies_isBiFibrant hR, isReedyFibrant_implies_vertKan hR⟩,
    fun _ h1 h2 => biReedy_implies_biLevelwiseKan h1 h2,
    ?_, ?_, ?_, ?_⟩
  · -- (3a) chaoticBiSimplex
    exact ⟨chaoticBiSimplex_isReedy,
      isReedyFibrant_implies_isBiFibrant chaoticBiSimplex_isReedy,
      biReedy_implies_biLevelwiseKan chaoticBiSimplex_isReedy chaoticBiSimplex_transpose_isReedy⟩
  · -- (3b) horizConst (stdSimplex 1)
    refine ⟨horizConst_isBiFibrant (stdSimplex 1), ?_, ?_⟩
    · intro hKan
      exact not_stdSimplex1_isKan (hKan.2 0)
    · intro hReedy
      exact not_stdSimplex1_isKan (isReedyFibrant_implies_vertKan hReedy 0)
  · -- (3c) axesUnion
    refine ⟨⟨axesUnion_horizKan, axesUnion_vertKan⟩, not_axesUnion_isBiFibrant, ?_⟩
    intro hReedy
    exact not_axesUnion_isBiFibrant (isReedyFibrant_implies_isBiFibrant hReedy)
  · -- (3d) horizConst chaoticSimplex
    exact ⟨horizConst_isBiFibrant chaoticSimplex,
      horizConst_chaotic_isBiLevelwiseKan,
      not_horizConst_chaotic_isReedy⟩

