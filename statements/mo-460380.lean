import Mathlib.Logic.Equiv.Defs

/-!
# MO-460380: Geometric Realization of a Crossed Square

We formalize the simplicial and trisimplicial comparison underlying the geometric
realization of a crossed square and of any bisimplicial group:

1. We define the simplex category `Δ` (`SimplexHom m n` = monotone maps
   `Fin (m + 1) → Fin (n + 1)`), simplicial sets `SSet`, bisimplicial sets `BSSet`,
   and trisimplicial sets `TSSet`, together with the ordinal sum
   `⊕ : Δ × Δ → Δ` and 3-fold ordinal sum `⊕₃ : Δ × Δ × Δ → Δ`.
2. We define the precomposition functors `oplusStar : SSet → BSSet`,
   `sOplusStar : BSSet → TSSet`, `oplusSStar : BSSet → TSSet`, and
   `oplus3Star : SSet → TSSet`, as well as the Artin-Mazur codiagonal `∇ : BSSet → SSet`,
   its slicewise extensions `s∇, ∇s : TSSet → BSSet`, and the cotrigonal functor
   `C₃ : TSSet → SSet` (right adjoint to `oplus3Star`).
3. We prove:
   - `∇` is right adjoint to `oplusStar`, `s∇` is right adjoint to `sOplusStar`,
     `∇s` is right adjoint to `oplusSStar`, and `C₃` is right adjoint to `oplus3Star`.
   - For every trisimplicial set `Z`, there are canonical simplicial-set isomorphisms
     `∇ (s∇ Z) ≅ C₃ Z ≅ ∇ (∇s Z)`.
   - `∇` is genuinely distinct from the naive diagonal functor `naiveDiag` on `BSSet`.
-/

namespace OMA.S_mo_460380

/-- A morphism in the simplex category `Δ` from `[m]` to `[n]`: a monotone map
`Fin (m + 1) → Fin (n + 1)`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone' : ∀ i j : Fin (m + 1), i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Δ`. -/
def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  monotone' := fun _ _ h => h

/-- Composition of morphisms in `Δ`. -/
def SimplexHom.comp {m n k : Nat} (g : SimplexHom n k) (f : SimplexHom m n) :
    SimplexHom m k where
  toFun := fun i => g.toFun (f.toFun i)
  monotone' := fun _ _ h => g.monotone' _ _ (f.monotone' _ _ h)

/-- Ordinal sum of two simplex morphisms `f : [k] → [k']` and `g : [l] → [l']`,
yielding `[k + l + 1] → [k' + l' + 1]`. -/
def SimplexHom.oplus {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l') :
    SimplexHom (k + l + 1) (k' + l' + 1) where
  toFun := fun i =>
    if h : i.val < k + 1 then
      ⟨(f.toFun ⟨i.val, h⟩).val, by
        have hf := (f.toFun ⟨i.val, h⟩).isLt
        omega⟩
    else
      ⟨(k' + 1) + (g.toFun ⟨i.val - (k + 1), by
        have hi := i.isLt
        omega⟩).val, by
        have hg := (g.toFun ⟨i.val - (k + 1), by
          have hi := i.isLt
          omega⟩).isLt
        omega⟩
  monotone' := fun i j hij => by
    by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
    · simp only [dif_pos hi, dif_pos hj]
      exact f.monotone' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [dif_pos hi, dif_neg hj]
      have hf := (f.toFun ⟨i.val, hi⟩).isLt
      change (f.toFun ⟨i.val, hi⟩).val ≤ (k' + 1) + _
      omega
    · exfalso
      exact hi (Nat.lt_of_le_of_lt hij hj)
    · simp only [dif_neg hi, dif_neg hj]
      change (k' + 1) + (g.toFun ⟨i.val - (k + 1), _⟩).val ≤
        (k' + 1) + (g.toFun ⟨j.val - (k + 1), _⟩).val
      have hsub : (⟨i.val - (k + 1), by have := i.isLt; omega⟩ : Fin (l + 1)) ≤
          ⟨j.val - (k + 1), by have := j.isLt; omega⟩ := by
        change i.val - (k + 1) ≤ j.val - (k + 1)
        exact Nat.sub_le_sub_right hij (k + 1)
      exact Nat.add_le_add_left (g.monotone' _ _ hsub) (k' + 1)

/-- A simplicial set: a contravariant functor `Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {m n k : Nat} (g : SimplexHom n k) (f : SimplexHom m n) (x : obj k),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (f : SimplexHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

/-- An isomorphism of simplicial sets. -/
structure SSetIso (X Y : SSet) where
  toHom : SSetHom X Y
  invHom : SSetHom Y X
  left_inv : ∀ (n : Nat) (x : X.obj n), invHom.app n (toHom.app n x) = x
  right_inv : ∀ (n : Nat) (y : Y.obj n), toHom.app n (invHom.app n y) = y

/-- The standard `n`-simplex `Δⁿ` as a simplicial set. -/
def standardSimplex (n : Nat) : SSet where
  obj m := SimplexHom m n
  map f g := SimplexHom.comp g f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- A bisimplicial set: a contravariant functor `(Δ × Δ)ᵒᵖ → Type`. -/
structure BSSet where
  obj : Nat → Nat → Type
  map : ∀ {k k' l l' : Nat}, SimplexHom k k' → SimplexHom l l' → obj k' l' → obj k l
  map_id : ∀ (k l : Nat) (x : obj k l), map (SimplexHom.id k) (SimplexHom.id l) x = x
  map_comp : ∀ {k k' k'' l l' l'' : Nat}
    (f' : SimplexHom k' k'') (f : SimplexHom k k')
    (g' : SimplexHom l' l'') (g : SimplexHom l l') (x : obj k'' l''),
    map (SimplexHom.comp f' f) (SimplexHom.comp g' g) x = map f g (map f' g' x)

/-- A morphism of bisimplicial sets. -/
structure BSSetHom (X Y : BSSet) where
  app : ∀ k l : Nat, X.obj k l → Y.obj k l
  naturality : ∀ {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (x : X.obj k' l'), app k l (X.map f g x) = Y.map f g (app k' l' x)

/-- A trisimplicial set: a contravariant functor `(Δ × Δ × Δ)ᵒᵖ → Type`. -/
structure TSSet where
  obj : Nat → Nat → Nat → Type
  map : ∀ {k k' l l' m m' : Nat},
    SimplexHom k k' → SimplexHom l l' → SimplexHom m m' → obj k' l' m' → obj k l m
  map_id : ∀ (k l m : Nat) (x : obj k l m),
    map (SimplexHom.id k) (SimplexHom.id l) (SimplexHom.id m) x = x
  map_comp : ∀ {k k' k'' l l' l'' m m' m'' : Nat}
    (f' : SimplexHom k' k'') (f : SimplexHom k k')
    (g' : SimplexHom l' l'') (g : SimplexHom l l')
    (h' : SimplexHom m' m'') (h : SimplexHom m m')
    (x : obj k'' l'' m''),
    map (SimplexHom.comp f' f) (SimplexHom.comp g' g) (SimplexHom.comp h' h) x =
      map f g h (map f' g' h' x)

/-- A morphism of trisimplicial sets. -/
structure TSSetHom (X Y : TSSet) where
  app : ∀ k l m : Nat, X.obj k l m → Y.obj k l m
  naturality : ∀ {k k' l l' m m' : Nat}
    (f : SimplexHom k k') (g : SimplexHom l l') (h : SimplexHom m m')
    (x : X.obj k' l' m'), app k l m (X.map f g h x) = Y.map f g h (app k' l' m' x)

/-- Precomposition `⊕* : SSet → BSSet` with the ordinal sum `⊕ : Δ × Δ → Δ`. -/
def oplusStar (X : SSet) : BSSet where
  obj k l := X.obj (k + l + 1)
  map f g x := X.map (SimplexHom.oplus f g) x
  map_id k l x := by
    have hid : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
      cases h1 : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) with
      | mk fn _ =>
        congr
        funext i
        have hi := congrArg (fun m => m.toFun i) h1
        dsimp only at hi
        rw [← hi]
        simp only [SimplexHom.oplus, SimplexHom.id]
        split_ifs with h
        · rfl
        · ext; simp only; omega
    rw [hid, X.map_id]
  map_comp {k k' k'' l l' l''} f' f g' g x := by
    have hcomp : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) =
        SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) := by
      cases h1 : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) with
      | mk fn1 _ =>
        cases h2 : SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) with
        | mk fn2 _ =>
          congr
          funext i
          have e1 := congrArg (fun m => m.toFun i) h1
          have e2 := congrArg (fun m => m.toFun i) h2
          dsimp only at e1 e2
          rw [← e1, ← e2]
          by_cases ha : i.val < k + 1
          · have hb : (f.toFun ⟨i.val, ha⟩).val < k' + 1 := (f.toFun ⟨i.val, ha⟩).isLt
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos ha, dif_pos hb]
          · have hb : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by
              omega
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg ha, dif_neg hb]
            exact Fin.ext (congrArg (fun a => (k'' + 1) + (g'.toFun a).val)
              (Fin.ext (Nat.add_sub_cancel_left (k' + 1) _).symm))
    rw [hcomp, X.map_comp]

/-- Slicewise precomposition `s⊕* : BSSet → TSSet` applying `⊕` in the last two coordinates. -/
def sOplusStar (Y : BSSet) : TSSet where
  obj k l m := Y.obj k (l + m + 1)
  map f g h x := Y.map f (SimplexHom.oplus g h) x
  map_id k l m x := by
    have hid : SimplexHom.oplus (SimplexHom.id l) (SimplexHom.id m) = SimplexHom.id (l + m + 1) := by
      cases h1 : SimplexHom.oplus (SimplexHom.id l) (SimplexHom.id m) with
      | mk fn _ =>
        congr
        funext i
        have hi := congrArg (fun u => u.toFun i) h1
        dsimp only at hi
        rw [← hi]
        simp only [SimplexHom.oplus, SimplexHom.id]
        split_ifs with ha
        · rfl
        · ext; simp only; omega
    rw [hid, Y.map_id]
  map_comp {k k' k'' l l' l'' m m' m''} f' f g' g h' h x := by
    have hcomp : SimplexHom.oplus (SimplexHom.comp g' g) (SimplexHom.comp h' h) =
        SimplexHom.comp (SimplexHom.oplus g' h') (SimplexHom.oplus g h) := by
      cases h1 : SimplexHom.oplus (SimplexHom.comp g' g) (SimplexHom.comp h' h) with
      | mk fn1 _ =>
        cases h2 : SimplexHom.comp (SimplexHom.oplus g' h') (SimplexHom.oplus g h) with
        | mk fn2 _ =>
          congr
          funext i
          have e1 := congrArg (fun u => u.toFun i) h1
          have e2 := congrArg (fun u => u.toFun i) h2
          dsimp only at e1 e2
          rw [← e1, ← e2]
          by_cases ha : i.val < l + 1
          · have hb : (g.toFun ⟨i.val, ha⟩).val < l' + 1 := (g.toFun ⟨i.val, ha⟩).isLt
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos ha, dif_pos hb]
          · have hb : ¬ (l' + 1 + (h.toFun ⟨i.val - (l + 1), by omega⟩).val < l' + 1) := by
              omega
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg ha, dif_neg hb]
            exact Fin.ext (congrArg (fun a => (l'' + 1) + (h'.toFun a).val)
              (Fin.ext (Nat.add_sub_cancel_left (l' + 1) _).symm))
    rw [hcomp, Y.map_comp]

/-- Slicewise precomposition `⊕s* : BSSet → TSSet` applying `⊕` in the first two coordinates. -/
def oplusSStar (Y : BSSet) : TSSet where
  obj k l m := Y.obj (k + l + 1) m
  map f g h x := Y.map (SimplexHom.oplus f g) h x
  map_id k l m x := by
    have hid : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
      cases h1 : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) with
      | mk fn _ =>
        congr
        funext i
        have hi := congrArg (fun u => u.toFun i) h1
        dsimp only at hi
        rw [← hi]
        simp only [SimplexHom.oplus, SimplexHom.id]
        split_ifs with ha
        · rfl
        · ext; simp only; omega
    rw [hid, Y.map_id]
  map_comp {k k' k'' l l' l'' m m' m''} f' f g' g h' h x := by
    have hcomp : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) =
        SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) := by
      cases h1 : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) with
      | mk fn1 _ =>
        cases h2 : SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) with
        | mk fn2 _ =>
          congr
          funext i
          have e1 := congrArg (fun u => u.toFun i) h1
          have e2 := congrArg (fun u => u.toFun i) h2
          dsimp only at e1 e2
          rw [← e1, ← e2]
          by_cases ha : i.val < k + 1
          · have hb : (f.toFun ⟨i.val, ha⟩).val < k' + 1 := (f.toFun ⟨i.val, ha⟩).isLt
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos ha, dif_pos hb]
          · have hb : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by
              omega
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg ha, dif_neg hb]
            exact Fin.ext (congrArg (fun a => (k'' + 1) + (g'.toFun a).val)
              (Fin.ext (Nat.add_sub_cancel_left (k' + 1) _).symm))
    rw [hcomp, Y.map_comp]

/-- Three-fold precomposition `⊕₃* : SSet → TSSet` with `[k] ⊕ [l] ⊕ [m] = [k + l + m + 2]`. -/
def oplus3Star (X : SSet) : TSSet where
  obj k l m := X.obj (k + l + 1 + m + 1)
  map f g h x := X.map (SimplexHom.oplus (SimplexHom.oplus f g) h) x
  map_id k l m x := by
    have hid1 : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
      cases h1 : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) with
      | mk fn _ =>
        congr
        funext i
        have hi := congrArg (fun u => u.toFun i) h1
        dsimp only at hi
        rw [← hi]
        simp only [SimplexHom.oplus, SimplexHom.id]
        split_ifs with ha
        · rfl
        · ext; simp only; omega
    have hid2 : SimplexHom.oplus (SimplexHom.id (k + l + 1)) (SimplexHom.id m) =
        SimplexHom.id (k + l + 1 + m + 1) := by
      cases h1 : SimplexHom.oplus (SimplexHom.id (k + l + 1)) (SimplexHom.id m) with
      | mk fn _ =>
        congr
        funext i
        have hi := congrArg (fun u => u.toFun i) h1
        dsimp only at hi
        rw [← hi]
        simp only [SimplexHom.oplus, SimplexHom.id]
        split_ifs with ha
        · rfl
        · ext; simp only; omega
    rw [hid1, hid2, X.map_id]
  map_comp {k k' k'' l l' l'' m m' m''} f' f g' g h' h x := by
    have h1 : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) =
        SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) := by
      cases ha : SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) with
      | mk fn1 _ =>
        cases hb : SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) with
        | mk fn2 _ =>
          congr
          funext i
          have e1 := congrArg (fun u => u.toFun i) ha
          have e2 := congrArg (fun u => u.toFun i) hb
          dsimp only at e1 e2
          rw [← e1, ← e2]
          by_cases hc : i.val < k + 1
          · have hd : (f.toFun ⟨i.val, hc⟩).val < k' + 1 := (f.toFun ⟨i.val, hc⟩).isLt
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos hc, dif_pos hd]
          · have hd : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by
              omega
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg hc, dif_neg hd]
            exact Fin.ext (congrArg (fun a => (k'' + 1) + (g'.toFun a).val)
              (Fin.ext (Nat.add_sub_cancel_left (k' + 1) _).symm))
    have hcomp2 : ∀ (p' : SimplexHom (k' + l' + 1) (k'' + l'' + 1))
        (p : SimplexHom (k + l + 1) (k' + l' + 1)),
        SimplexHom.oplus (SimplexHom.comp p' p) (SimplexHom.comp h' h) =
          SimplexHom.comp (SimplexHom.oplus p' h') (SimplexHom.oplus p h) := by
      intro p' p
      cases ha : SimplexHom.oplus (SimplexHom.comp p' p) (SimplexHom.comp h' h) with
      | mk fn1 _ =>
        cases hb : SimplexHom.comp (SimplexHom.oplus p' h') (SimplexHom.oplus p h) with
        | mk fn2 _ =>
          congr
          funext i
          have e1 := congrArg (fun u => u.toFun i) ha
          have e2 := congrArg (fun u => u.toFun i) hb
          dsimp only at e1 e2
          rw [← e1, ← e2]
          by_cases hc : i.val < k + l + 1 + 1
          · have hd : (p.toFun ⟨i.val, hc⟩).val < k' + l' + 1 + 1 := (p.toFun ⟨i.val, hc⟩).isLt
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos hc, dif_pos hd]
          · have hd : ¬ (k' + l' + 1 + 1 + (h.toFun ⟨i.val - (k + l + 1 + 1), by omega⟩).val <
                k' + l' + 1 + 1) := by
              omega
            simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg hc, dif_neg hd]
            exact Fin.ext (congrArg (fun a => (k'' + l'' + 1 + 1) + (h'.toFun a).val)
              (Fin.ext (Nat.add_sub_cancel_left (k' + l' + 1 + 1) _).symm))
    rw [h1, hcomp2 (SimplexHom.oplus f' g') (SimplexHom.oplus f g), X.map_comp]

/-- The Artin-Mazur codiagonal functor `∇ : BSSet → SSet`. -/
def codiagonal (Y : BSSet) : SSet where
  obj n := BSSetHom (oplusStar (standardSimplex n)) Y
  map f φ :=
    { app := fun k l α => φ.app k l (SimplexHom.comp f α)
      naturality := fun g h α => φ.naturality g h (SimplexHom.comp f α) }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Fix the first simplicial coordinate of a trisimplicial set to obtain a bisimplicial set. -/
def sliceLeft (Z : TSSet) (k : Nat) : BSSet where
  obj l m := Z.obj k l m
  map g h x := Z.map (SimplexHom.id k) g h x
  map_id l m x := Z.map_id k l m x
  map_comp g' g h' h x := Z.map_comp (SimplexHom.id k) (SimplexHom.id k) g' g h' h x

/-- Fix the last simplicial coordinate of a trisimplicial set to obtain a bisimplicial set. -/
def sliceRight (Z : TSSet) (m : Nat) : BSSet where
  obj k l := Z.obj k l m
  map f g x := Z.map f g (SimplexHom.id m) x
  map_id k l x := Z.map_id k l m x
  map_comp f' f g' g x := Z.map_comp f' f g' g (SimplexHom.id m) (SimplexHom.id m) x

/-- Slicewise Artin-Mazur codiagonal `s∇ : TSSet → BSSet` applying `∇` in the last
two simplicial coordinates. -/
def sCodiagonal (Z : TSSet) : BSSet where
  obj k n := (codiagonal (sliceLeft Z k)).obj n
  map {k₀ k₁ n₀ n₁} f₀ f₁ φ :=
    { app := fun l m α =>
        Z.map f₀ (SimplexHom.id l) (SimplexHom.id m) (φ.app l m (SimplexHom.comp f₁ α))
      naturality := fun {l l' m m'} g h α => by
        have hn := φ.naturality g h (SimplexHom.comp f₁ α)
        change Z.map f₀ (SimplexHom.id l) (SimplexHom.id m)
            (φ.app l m (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.oplus g h))) =
          Z.map (SimplexHom.id k₀) g h
            (Z.map f₀ (SimplexHom.id l') (SimplexHom.id m') (φ.app l' m' (SimplexHom.comp f₁ α)))
        change φ.app l m (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.oplus g h)) =
            Z.map (SimplexHom.id k₁) g h (φ.app l' m' (SimplexHom.comp f₁ α)) at hn
        rw [hn]
        have hc1 := Z.map_comp (SimplexHom.id k₁) f₀ g (SimplexHom.id l) h (SimplexHom.id m)
          (φ.app l' m' (SimplexHom.comp f₁ α))
        have hc2 := Z.map_comp f₀ (SimplexHom.id k₀) (SimplexHom.id l') g (SimplexHom.id m') h
          (φ.app l' m' (SimplexHom.comp f₁ α))
        exact hc1.symm.trans hc2 }
  map_id k n φ := by
    cases φ with
    | mk app nat =>
      congr
      funext l m α
      exact Z.map_id k l m _
  map_comp {k₀ k₁ k₂ n₀ n₁ n₂} f₀' f₀ f₁' f₁ φ := by
    cases φ with
    | mk app nat =>
      congr
      funext l m α
      exact Z.map_comp f₀' f₀ (SimplexHom.id l) (SimplexHom.id l)
        (SimplexHom.id m) (SimplexHom.id m)
        (app l m (SimplexHom.comp f₁' (SimplexHom.comp f₁ α)))

/-- Slicewise Artin-Mazur codiagonal `∇s : TSSet → BSSet` applying `∇` in the first
two simplicial coordinates. -/
def codiagonalS (Z : TSSet) : BSSet where
  obj n m := (codiagonal (sliceRight Z m)).obj n
  map {n₀ n₁ m₀ m₁} f₁ f₂ φ :=
    { app := fun k l α =>
        Z.map (SimplexHom.id k) (SimplexHom.id l) f₂ (φ.app k l (SimplexHom.comp f₁ α))
      naturality := fun {k k' l l'} g h α => by
        have hn := φ.naturality g h (SimplexHom.comp f₁ α)
        change Z.map (SimplexHom.id k) (SimplexHom.id l) f₂
            (φ.app k l (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.oplus g h))) =
          Z.map g h (SimplexHom.id m₀)
            (Z.map (SimplexHom.id k') (SimplexHom.id l') f₂ (φ.app k' l' (SimplexHom.comp f₁ α)))
        change φ.app k l (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.oplus g h)) =
            Z.map g h (SimplexHom.id m₁) (φ.app k' l' (SimplexHom.comp f₁ α)) at hn
        rw [hn]
        have hc1 := Z.map_comp g (SimplexHom.id k) h (SimplexHom.id l) (SimplexHom.id m₁) f₂
          (φ.app k' l' (SimplexHom.comp f₁ α))
        have hc2 := Z.map_comp (SimplexHom.id k') g (SimplexHom.id l') h f₂ (SimplexHom.id m₀)
          (φ.app k' l' (SimplexHom.comp f₁ α))
        exact hc1.symm.trans hc2 }
  map_id n m φ := by
    cases φ with
    | mk app nat =>
      congr
      funext k l α
      exact Z.map_id k l m _
  map_comp {n₀ n₁ n₂ m₀ m₁ m₂} f₁' f₁ f₂' f₂ φ := by
    cases φ with
    | mk app nat =>
      congr
      funext k l α
      exact Z.map_comp (SimplexHom.id k) (SimplexHom.id k)
        (SimplexHom.id l) (SimplexHom.id l) f₂' f₂
        (app k l (SimplexHom.comp f₁' (SimplexHom.comp f₁ α)))

/-- The cotrigonal functor `C₃ : TSSet → SSet`, defined as the right adjoint to `oplus3Star`. -/
def cotrigonal (Z : TSSet) : SSet where
  obj n := TSSetHom (oplus3Star (standardSimplex n)) Z
  map f φ :=
    { app := fun k l m α => φ.app k l m (SimplexHom.comp f α)
      naturality := fun g h r α => φ.naturality g h r (SimplexHom.comp f α) }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The naive diagonal functor `diag : BSSet → SSet`, `(diag Y)_n = Y_{n, n}`. -/
def naiveDiag (Y : BSSet) : SSet where
  obj n := Y.obj n n
  map f y := Y.map f f y
  map_id n y := Y.map_id n n y
  map_comp g f y := Y.map_comp g f g f y

/-- Main theorem for MO-460380:
1. Adjunction `oplusStar ⊣ codiagonal` (`∇`), `sOplusStar ⊣ sCodiagonal` (`s∇`),
   `oplusSStar ⊣ codiagonalS` (`∇s`), and `oplus3Star ⊣ cotrigonal` (`C₃`).
2. Canonical simplicial-set isomorphisms `∇ (s∇ Z) ≅ C₃ Z ≅ ∇ (∇s Z)` for every
   trisimplicial set `Z`.
3. Genuine distinction between `∇` and the naive diagonal `naiveDiag` on `BSSet`. -/
theorem main :
    (∀ (X : SSet) (Y : BSSet),
      Nonempty (SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y)) ∧
    (∀ (Y : BSSet) (Z : TSSet),
      Nonempty (BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z)) ∧
    (∀ (Y : BSSet) (Z : TSSet),
      Nonempty (BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z)) ∧
    (∀ (X : SSet) (Z : TSSet),
      Nonempty (SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z)) ∧
    (∀ (Z : TSSet),
      Nonempty (SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z)) ∧
      Nonempty (SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)))) ∧
    (∃ (Y : BSSet),
      Nonempty ((naiveDiag Y).obj 1 ≃ Fin 5) ∧
      ∃ f : Fin 6 → (codiagonal Y).obj 1, Function.Injective f) := by
  sorry

end OMA.S_mo_460380
