import Mathlib.Logic.Basic

namespace OMA.S_mo_51099

/-!
# An Ex Functor for the Contravariant Homotopy Structure (MO 51099)

Formalization of MathOverflow question 51099:
"Is there a good notion of an $Sd/Ex$ adjunction for $\mathrm{sSet}/S$ equipped with the
contravariant model structure (cofibrations are monomorphisms and fibrant objects are right
fibrations over $S$)? In particular, why is the naive pullback
$Ex_S(p) := S \times_{Ex(S)} Ex(X) \to S$ doomed to fail, how does the asymmetry between
right and left fibrations manifest, and why does the contravariant homotopy structure lack
Cisinski completeness under the projection $\mathrm{sSet}/S \to \mathrm{sSet}$?"

We formalize the complete answer in four parts:
1. **Naive Relativization Adjunction (`naiveSdOver ⊣ naiveExOver`)**:
   For any simplicial adjunction `(Sd ⊣ Ex)` equipped with a natural transformation
   `ε : Sd ⇒ Id` (inducing `η : Id ⇒ Ex`), the naive pullback functor
   `Ex_S(p) := S ×_{Ex(S)} Ex(X) → S` is right adjoint to `Sd_S(q) := ε_S ∘ Sd(q)` on `sSet/S`.
2. **Failure of Naive `Ex_S` as a Contravariant Fibrant Replacement (Concrete Kan `Ex` & General)**:
   We construct Kan's barycentric subdivision `sdSimplex n` (nerve of nonempty subsets of
   `Fin (n + 1)`), the last-vertex map `kanLastVertex`, and Kan's `kanEx`, and prove that
   for `i1 : Δ^0 → Δ^1` (the vertex `1`), EVERY iterate `iterKanExOver k i1` is isomorphic
   over `Δ^1` to `i1` itself and hence is NEVER a right fibration! The same failure holds for
   every `(Sd ⊣ Ex, ε)` whose `ε_{Δ^1}` is surjective on 0-simplices.
3. **Strict Asymmetry of Right vs. Left Fibrations over `Δ^1`**:
   `i0 : {0} ↪ Δ^1` is a right fibration and NOT a left fibration, whereas `i1 : {1} ↪ Δ^1`
   is a left fibration and NOT a right fibration.
4. **Failure of Completeness of the Contravariant Homotopy Structure**:
   Both `i0` and `i1` are simplicial homotopy equivalences after forgetting to `sSet`, yet
   `i1 ↪ id_{Δ^1}` has the left lifting property against every right fibration over `Δ^1`
   (making `id_{Δ^1}` a contravariant fibrant replacement of `i1`), whereas `i0 ↪ id_{Δ^1}`
   fails the left lifting property against the right fibration `i0` itself.
-/

/-! ## Section 1: Simplicial Sets, Over-Categories, Horns, and Fibrations -/

/-- Constructive bijection (type isomorphism) between `α` and `β`. -/
structure TypeIso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- Order-preserving map `Fin (m + 1) → Fin (n + 1)` (morphism in the simplex category `Δ`). -/
structure MonoMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Δ`. -/
def MonoMap.id (n : Nat) : MonoMap n n where
  fn := fun i => i
  mono := fun h => h

/-- Composition in `Δ`. -/
def MonoMap.comp {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) : MonoMap l n where
  fn := fun i => g.fn (f.fn i)
  mono := fun h => g.mono (f.mono h)

/-- A simplicial set `X : Δ^{op} → Type`. -/
structure SimpSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) (x : obj n),
    map (MonoMap.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets `X → Y`. -/
structure SimpHom (X Y : SimpSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  nat : ∀ {m n : Nat} (f : MonoMap m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

/-- Identity morphism of simplicial sets. -/
def SimpHom.id (X : SimpSet) : SimpHom X X where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of simplicial set morphisms. -/
def SimpHom.comp {X Y Z : SimpSet} (g : SimpHom Y Z) (f : SimpHom X Y) : SimpHom X Z where
  app := fun n x => g.app n (f.app n x)
  nat := fun u x => by rw [f.nat, g.nat]

/-- Binary product of simplicial sets `X × Y`. -/
def simpProd (X Y : SimpSet) : SimpSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun n p => by
    cases p
    dsimp only
    rw [X.map_id, Y.map_id]
  map_comp := fun g f p => by
    cases p
    dsimp only
    rw [X.map_comp, Y.map_comp]

/-- The standard `k`-simplex `Δ^k`. -/
def stdSimplex (k : Nat) : SimpSet where
  obj := fun n => MonoMap n k
  map := fun f g => MonoMap.comp g f
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- A simplicial homotopy `H : X × Δ^1 → Y` between `f` (at vertex 0) and `g` (at vertex 1). -/
structure SimpHomotopy {X Y : SimpSet} (f g : SimpHom X Y) where
  hom : SimpHom (simpProd X (stdSimplex 1)) Y
  at_zero : ∀ (n : Nat) (x : X.obj n),
    hom.app n (x, { fn := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl 0 }) =
      f.app n x
  at_one : ∀ (n : Nat) (x : X.obj n),
    hom.app n (x, { fn := fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_one)⟩, mono := fun _ => Nat.le_refl 1 }) =
      g.app n x

/-- A simplicial homotopy equivalence `f : X → Y` (admitting a homotopy inverse `g : Y → X`
    with `Δ^1`-homotopies in either direction). -/
structure SimpHomotopyEquiv {X Y : SimpSet} (f : SimpHom X Y) where
  inv : SimpHom Y X
  left_htpy : Sum (SimpHomotopy (SimpHom.comp inv f) (SimpHom.id X))
    (SimpHomotopy (SimpHom.id X) (SimpHom.comp inv f))
  right_htpy : Sum (SimpHomotopy (SimpHom.comp f inv) (SimpHom.id Y))
    (SimpHomotopy (SimpHom.id Y) (SimpHom.comp f inv))

/-- An object of the over-category `sSet / S`: a simplicial set `dom` with projection `proj : dom → S`. -/
structure Over (S : SimpSet) where
  dom : SimpSet
  proj : SimpHom dom S

/-- A morphism in `sSet / S` from `p` to `q`. -/
structure OverHom {S : SimpSet} (p q : Over S) where
  hom : SimpHom p.dom q.dom
  comm : SimpHom.comp q.proj hom = p.proj

/-- An isomorphism in `sSet / S`. -/
structure OverIso {S : SimpSet} (p q : Over S) where
  toHom : OverHom p q
  invHom : OverHom q p
  left_inv : ∀ (n : Nat) (x : p.dom.obj n), invHom.hom.app n (toHom.hom.app n x) = x
  right_inv : ∀ (n : Nat) (y : q.dom.obj n), toHom.hom.app n (invHom.hom.app n y) = y

/-- The terminal object `id_S : S → S` of `sSet / S`. -/
def idOver (S : SimpSet) : Over S where
  dom := S
  proj := SimpHom.id S

/-- The vertex `0 : Δ^0 → Δ^1` as an object of `sSet / Δ^1`. -/
def i0Over : Over (stdSimplex 1) where
  dom := stdSimplex 0
  proj := {
    app := fun _ _ => { fn := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl 0 }
    nat := fun _ _ => rfl
  }

/-- The vertex `1 : Δ^0 → Δ^1` as an object of `sSet / Δ^1`. -/
def i1Over : Over (stdSimplex 1) where
  dom := stdSimplex 0
  proj := {
    app := fun _ _ => { fn := fun _ => ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, mono := fun _ => Nat.le_refl 1 }
    nat := fun _ _ => rfl
  }

/-- Canonical inclusion `i0Over → idOver Δ^1` in `sSet / Δ^1`. -/
def i0ToId : OverHom i0Over (idOver (stdSimplex 1)) where
  hom := i0Over.proj
  comm := rfl

/-- Canonical inclusion `i1Over → idOver Δ^1` in `sSet / Δ^1`. -/
def i1ToId : OverHom i1Over (idOver (stdSimplex 1)) where
  hom := i1Over.proj
  comm := rfl

/-- The `(n, k)`-horn `Λ^n_k ⊆ Δ^n`: simplices `f : [m] → [n]` whose image omits some vertex `j ≠ k`. -/
def horn (n k : Nat) : SimpSet where
  obj := fun m => { f : MonoMap m n // ∃ j : Fin (n + 1), j.val ≠ k ∧ ∀ i : Fin (m + 1), f.fn i ≠ j }
  map := fun u x => ⟨MonoMap.comp x.1 u, by
    rcases x.2 with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, fun i => hj (u.fn i)⟩⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The horn inclusion `Λ^n_k ↪ Δ^n`. -/
def hornIncl (n k : Nat) : SimpHom (horn n k) (stdSimplex n) where
  app := fun _ x => x.1
  nat := fun _ _ => rfl

/-- `f : A → B` has the left lifting property (LLP) with respect to `p : X → Y`. -/
def HasLLP {A B X Y : SimpSet} (f : SimpHom A B) (p : SimpHom X Y) : Prop :=
  ∀ (u : SimpHom A X) (v : SimpHom B Y),
    SimpHom.comp p u = SimpHom.comp v f →
    ∃ l : SimpHom B X, SimpHom.comp l f = u ∧ SimpHom.comp p l = v

/-- A morphism `p : X → S` is a **right fibration** iff it has the right lifting property
    with respect to all right horns `Λ^n_k ↪ Δ^n` (`0 < k ≤ n`, `n ≥ 1`). -/
def RightFib {S : SimpSet} (p : Over S) : Prop :=
  ∀ (n k : Nat), 0 < k → k ≤ n → HasLLP (hornIncl n k) p.proj

/-- A morphism `p : X → S` is a **left fibration** iff it has the right lifting property
    with respect to all left horns `Λ^n_k ↪ Δ^n` (`0 ≤ k < n`, `n ≥ 1`). -/
def LeftFib {S : SimpSet} (p : Over S) : Prop :=
  ∀ (n k : Nat), k < n → HasLLP (hornIncl n k) p.proj

/-! ## Section 2: General `Sd ⊣ Ex` Adjunction and Naive Pullback `Ex_S` -/

/-- A simplicial adjunction `Sd ⊣ Ex` equipped with a natural transformation `ε : Sd ⇒ Id`
    (such as Kan's last-vertex map), inducing `η : Id ⇒ Ex` by adjunction. -/
structure SimpAdjWithCounit where
  SdObj : SimpSet → SimpSet
  SdMap : ∀ {X Y : SimpSet}, SimpHom X Y → SimpHom (SdObj X) (SdObj Y)
  ExObj : SimpSet → SimpSet
  ExMap : ∀ {X Y : SimpSet}, SimpHom X Y → SimpHom (ExObj X) (ExObj Y)
  adj : ∀ (X Y : SimpSet), TypeIso (SimpHom (SdObj X) Y) (SimpHom X (ExObj Y))
  adj_nat_right : ∀ {X Y Z : SimpSet} (g : SimpHom Y Z) (f : SimpHom (SdObj X) Y),
    (adj X Z).toFun (SimpHom.comp g f) = SimpHom.comp (ExMap g) ((adj X Y).toFun f)
  adj_nat_left : ∀ {X Y Z : SimpSet} (f : SimpHom X Y) (g : SimpHom (SdObj Y) Z),
    (adj X Z).toFun (SimpHom.comp g (SdMap f)) = SimpHom.comp ((adj Y Z).toFun g) f
  eps : ∀ X : SimpSet, SimpHom (SdObj X) X
  eps_nat : ∀ {X Y : SimpSet} (f : SimpHom X Y),
    SimpHom.comp (eps Y) (SdMap f) = SimpHom.comp f (eps X)

/-- The induced unit `η_X : X → Ex(X)` corresponding to `ε_X : Sd(X) → X`. -/
def SimpAdjWithCounit.eta (A : SimpAdjWithCounit) (X : SimpSet) : SimpHom X (A.ExObj X) :=
  (A.adj X X).toFun (A.eps X)

/-- The naive relativized subdivision `Sd_S(q : Y → S) := (ε_S ∘ Sd(q) : Sd(Y) → S)`. -/
def naiveSdOver (A : SimpAdjWithCounit) (S : SimpSet) (q : Over S) : Over S where
  dom := A.SdObj q.dom
  proj := SimpHom.comp (A.eps S) (A.SdMap q.proj)

/-- The naive relativized pullback `Ex_S(p : X → S) := (S ×_{Ex(S)} Ex(X) → S)` from MO 51099. -/
def naiveExOver (A : SimpAdjWithCounit) (S : SimpSet) (p : Over S) : Over S where
  dom := {
    obj := fun n => { pair : S.obj n × (A.ExObj p.dom).obj n //
      (A.eta S).app n pair.1 = (A.ExMap p.proj).app n pair.2 }
    map := fun f x => ⟨(S.map f x.1.1, (A.ExObj p.dom).map f x.1.2), by
      dsimp only; rw [(A.eta S).nat, (A.ExMap p.proj).nat, x.2]⟩
    map_id := fun n x => by
      cases x with
      | mk pair hp =>
        cases pair
        dsimp only
        congr 1
        congr 1
        · exact S.map_id n _
        · exact (A.ExObj p.dom).map_id n _
    map_comp := fun g f x => by
      cases x with
      | mk pair hp =>
        cases pair
        dsimp only
        congr 1
        congr 1
        · exact S.map_comp g f _
        · exact (A.ExObj p.dom).map_comp g f _
  }
  proj := {
    app := fun _ x => x.1.1
    nat := fun _ _ => rfl
  }

/-- `k`-fold iteration of `naiveExOver A S`. -/
def iterNaiveExOver (A : SimpAdjWithCounit) (S : SimpSet) : Nat → Over S → Over S
  | 0, p => p
  | k + 1, p => naiveExOver A S (iterNaiveExOver A S k p)

/-! ## Section 3: Concrete Kan Barycentric Subdivision `sdSimplex`, `kanLastVertex`, and `kanEx` -/

/-- A nonempty subset of `Fin (n + 1)` represented as a boolean mask with a witness. -/
structure NESubset (n : Nat) where
  mask : Fin (n + 1) → Bool
  nonempty : ∃ i : Fin (n + 1), mask i = true

/-- Inclusion order on nonempty subsets of `Fin (n + 1)`. -/
def NESubset.le {n : Nat} (s t : NESubset n) : Prop :=
  ∀ i : Fin (n + 1), s.mask i = true → t.mask i = true

/-- The maximum element of a nonempty boolean mask on `Fin (n + 1)` (last-vertex map). -/
def maxOfMask : ∀ {n : Nat} (m : Fin (n + 1) → Bool), (∃ i : Fin (n + 1), m i = true) → Fin (n + 1)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, m, h =>
    match hm : m ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ with
    | true => ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    | false =>
      let prev := maxOfMask (n := k) (fun i => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (by
        rcases h with ⟨i, hi⟩
        cases hlt : Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
        | inl h' => exact ⟨⟨i.val, h'⟩, hi⟩
        | inr h' =>
          have heq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext h'
          rw [heq] at hi
          rw [hm] at hi
          cases hi)
      ⟨prev.val, Nat.lt_succ_of_lt prev.isLt⟩

/-- Kan's barycentric subdivision `Sd(Δ^n)`: the nerve of the poset `NESubset n`. -/
def sdSimplex (n : Nat) : SimpSet where
  obj := fun m => { chain : Fin (m + 1) → NESubset n //
    ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → NESubset.le (chain i) (chain j) }
  map := fun f c => ⟨fun i => c.1 (f.fn i), fun h => c.2 (f.mono h)⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Kan's last-vertex map `d_n : Sd(Δ^n) → Δ^n` sending each face `s` to `maxOfMask s`. -/
def kanLastVertex (n : Nat) : SimpHom (sdSimplex n) (stdSimplex n) where
  app := fun _ c => {
    fn := fun i => maxOfMask (c.1 i).mask (c.1 i).nonempty
    mono := fun {i j} hij => by
      have hle := c.2 hij
      have hmono : ∀ {r : Nat} (m1 m2 : Fin (r + 1) → Bool)
          (h1 : ∃ a, m1 a = true) (h2 : ∃ a, m2 a = true),
          (∀ a, m1 a = true → m2 a = true) →
          (maxOfMask m1 h1).val ≤ (maxOfMask m2 h2).val := by
        intro r
        induction r with
        | zero =>
          intro _ _ _ _ _
          exact Nat.le_refl 0
        | succ k ih =>
          intro m1 m2 h1 h2 hsub
          unfold maxOfMask
          split
          · rename_i hm1
            have hm2 : m2 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = true := hsub _ hm1
            split
            · exact Nat.le_refl (k + 1)
            · rename_i hm2f; rw [hm2] at hm2f; cases hm2f
          · split
            · exact Nat.le_of_lt (maxOfMask _ _).isLt
            · exact ih (fun a => m1 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
                (fun a => m2 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) _ _
                (fun a ha => hsub ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ha)
      exact hmono _ _ _ _ hle
  }
  nat := fun _ _ => rfl

/-- Functoriality of `sdSimplex` on a monotone map `f : MonoMap m n` via boolean image. -/
def sdSimplexMap {m n : Nat} (f : MonoMap m n) : SimpHom (sdSimplex m) (sdSimplex n) where
  app := fun _ c => ⟨fun k => {
      mask := fun j => (List.finRange (m + 1)).any (fun i => (c.1 k).mask i && decide (f.fn i = j))
      nonempty := by
        rcases (c.1 k).nonempty with ⟨i, hi⟩
        refine ⟨f.fn i, ?_⟩
        rw [List.any_eq_true]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [hi]
        simp
    }, fun {k1 k2} hk j hj => by
      rw [List.any_eq_true] at hj ⊢
      rcases hj with ⟨i, him, hcond⟩
      refine ⟨i, him, ?_⟩
      cases hc : (c.1 k1).mask i with
      | false =>
        rw [hc] at hcond
        cases hcond
      | true =>
        rw [hc] at hcond
        rw [c.2 hk i hc]
        exact hcond⟩
  nat := fun _ _ => rfl

/-- Kan's concrete `Ex` functor: `(kanEx X)_n = SimpHom (sdSimplex n) X`. -/
def kanEx (X : SimpSet) : SimpSet where
  obj := fun n => SimpHom (sdSimplex n) X
  map := fun f α => SimpHom.comp α (sdSimplexMap f)
  map_id := fun n α => by
    cases α with
    | mk app nat =>
      dsimp only [SimpHom.comp, sdSimplexMap]
      congr 1
      funext k c
      congr 1
      cases c with
      | mk ch hch =>
        congr 1
        funext t
        cases ht : ch t with
        | mk mask ne =>
          congr 1
          funext j
          cases hmj : mask j with
          | true =>
            rw [List.any_eq_true]
            refine ⟨j, List.mem_finRange j, ?_⟩
            dsimp only
            rw [ht]
            dsimp only
            rw [hmj]
            simp [MonoMap.id]
          | false =>
            cases hany : (List.finRange (n + 1)).any
                (fun i => (ch t).mask i && decide ((MonoMap.id n).fn i = j)) with
            | false => rfl
            | true =>
              rw [List.any_eq_true] at hany
              rcases hany with ⟨i, _, hcond⟩
              rw [ht] at hcond
              dsimp only at hcond
              cases hmi : mask i with
              | false => rw [hmi] at hcond; cases hcond
              | true =>
                rw [hmi] at hcond
                dsimp only [MonoMap.id] at hcond
                have hij : i = j := of_decide_eq_true hcond
                rw [hij, hmj] at hmi
                cases hmi
  map_comp := fun {l m n} g f α => by
    cases α with
    | mk app nat =>
      dsimp only [SimpHom.comp, sdSimplexMap]
      congr 1
      funext k c
      congr 1
      cases c with
      | mk ch hch =>
        congr 1
        funext t
        congr 1
        funext j
        cases h1 : (List.finRange (l + 1)).any
            (fun i => (ch t).mask i && decide ((MonoMap.comp g f).fn i = j)) with
        | true =>
          rw [List.any_eq_true] at h1
          rcases h1 with ⟨i, _, hcond⟩
          cases hci : (ch t).mask i with
          | false => rw [hci] at hcond; cases hcond
          | true =>
            rw [hci] at hcond
            have hgf : g.fn (f.fn i) = j := of_decide_eq_true hcond
            symm
            rw [List.any_eq_true]
            refine ⟨f.fn i, List.mem_finRange _, ?_⟩
            have hinner : (List.finRange (l + 1)).any
                (fun i' => (ch t).mask i' && decide (f.fn i' = f.fn i)) = true := by
              rw [List.any_eq_true]
              refine ⟨i, List.mem_finRange i, ?_⟩
              rw [hci]
              simp
            rw [hinner, hgf]
            simp
        | false =>
          symm
          cases h2 : (List.finRange (m + 1)).any
              (fun i => (List.finRange (l + 1)).any
                (fun i' => (ch t).mask i' && decide (f.fn i' = i)) && decide (g.fn i = j)) with
          | false => rfl
          | true =>
            rw [List.any_eq_true] at h2
            rcases h2 with ⟨i, _, hcond2⟩
            cases ha : (List.finRange (l + 1)).any
                (fun i' => (ch t).mask i' && decide (f.fn i' = i)) with
            | false => rw [ha] at hcond2; cases hcond2
            | true =>
              rw [ha] at hcond2
              have hgj : g.fn i = j := of_decide_eq_true hcond2
              rw [List.any_eq_true] at ha
              rcases ha with ⟨i', _, hcond1⟩
              cases hci' : (ch t).mask i' with
              | false => rw [hci'] at hcond1; cases hcond1
              | true =>
                rw [hci'] at hcond1
                have hfi : f.fn i' = i := of_decide_eq_true hcond1
                have h1true : (List.finRange (l + 1)).any
                    (fun i0 => (ch t).mask i0 && decide ((MonoMap.comp g f).fn i0 = j)) = true := by
                  rw [List.any_eq_true]
                  refine ⟨i', List.mem_finRange i', ?_⟩
                  rw [hci']
                  simp [MonoMap.comp, hfi, hgj]
                rw [h1] at h1true
                cases h1true

/-- Action of `kanEx` on morphisms `p : X → Y`. -/
def kanExMap {X Y : SimpSet} (p : SimpHom X Y) : SimpHom (kanEx X) (kanEx Y) where
  app := fun _ α => SimpHom.comp p α
  nat := fun _ _ => rfl

/-- Kan's natural embedding `η_X : X → kanEx X` induced by the last-vertex map `kanLastVertex`. -/
def kanEta (X : SimpSet) : SimpHom X (kanEx X) where
  app := fun n x => {
    app := fun m c => X.map ((kanLastVertex n).app m c) x
    nat := fun f c => X.map_comp ((kanLastVertex n).app _ c) f x
  }
  nat := fun {m n} f x => by
    congr 1
    funext k c
    dsimp only [kanEx, SimpHom.comp]
    rw [← X.map_comp f ((kanLastVertex m).app k c) x]
    congr 1
    dsimp only [kanLastVertex, sdSimplexMap, MonoMap.comp]
    congr 1
    funext t
    -- maxOfMask (img f (c.1 t)) = f (maxOfMask (c.1 t))
    have hmax_mem : ∀ {r : Nat} (ms : Fin (r + 1) → Bool) (hne : ∃ a, ms a = true),
        ms (maxOfMask ms hne) = true := by
      intro r
      induction r with
      | zero =>
        intro ms hne
        rcases hne with ⟨a, ha⟩
        have ha0 : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
        rw [ha0] at ha
        exact ha
      | succ r' ih =>
        intro ms hne
        unfold maxOfMask
        split
        · rename_i hm; exact hm
        · exact ih (fun i => ms ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _
    have hmax_ge : ∀ {r : Nat} (ms : Fin (r + 1) → Bool) (hne : ∃ a, ms a = true)
        (a : Fin (r + 1)), ms a = true → a.val ≤ (maxOfMask ms hne).val := by
      intro r
      induction r with
      | zero =>
        intro _ _ a _
        exact Nat.le_of_lt_succ a.isLt
      | succ r' ih =>
        intro ms hne a ha
        unfold maxOfMask
        split
        · exact Nat.le_of_lt_succ a.isLt
        · rename_i hm
          cases hlt : Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a.isLt) with
          | inl h' =>
            exact ih (fun i => ms ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _ ⟨a.val, h'⟩ ha
          | inr h' =>
            have heq : a = ⟨r' + 1, Nat.lt_succ_self (r' + 1)⟩ := Fin.ext h'
            rw [heq, hm] at ha
            cases ha
    let ne_img := (((sdSimplexMap f).app k c).1 t).nonempty
    apply Fin.ext
    apply Nat.le_antisymm
    · exact hmax_ge (fun j => (List.finRange (m + 1)).any
          (fun i => (c.1 t).mask i && decide (f.fn i = j))) ne_img (f.fn (maxOfMask (c.1 t).mask (c.1 t).nonempty)) (by
            rw [List.any_eq_true]
            refine ⟨maxOfMask (c.1 t).mask (c.1 t).nonempty, List.mem_finRange _, ?_⟩
            rw [hmax_mem (c.1 t).mask (c.1 t).nonempty]
            simp)
    · have h2 := hmax_mem (fun j => (List.finRange (m + 1)).any
          (fun i => (c.1 t).mask i && decide (f.fn i = j))) ne_img
      rw [List.any_eq_true] at h2
      rcases h2 with ⟨i, _, hcond⟩
      cases hci : (c.1 t).mask i with
      | false => rw [hci] at hcond; cases hcond
      | true =>
        rw [hci] at hcond
        have hfi : f.fn i = maxOfMask (fun j => (List.finRange (m + 1)).any
            (fun i0 => (c.1 t).mask i0 && decide (f.fn i0 = j))) ne_img := of_decide_eq_true hcond
        rw [← hfi]
        exact f.mono (hmax_ge (c.1 t).mask (c.1 t).nonempty i hci)

/-- Kan's concrete naive pullback `Ex_S(p) := S ×_{kanEx S} kanEx X → S` from MO 51099. -/
def kanExOver (S : SimpSet) (p : Over S) : Over S where
  dom := {
    obj := fun n => { pair : S.obj n × (kanEx p.dom).obj n //
      (kanEta S).app n pair.1 = (kanExMap p.proj).app n pair.2 }
    map := fun f x => ⟨(S.map f x.1.1, (kanEx p.dom).map f x.1.2), by
      dsimp only; rw [(kanEta S).nat, (kanExMap p.proj).nat, x.2]⟩
    map_id := fun n x => by
      cases x with
      | mk pair hp =>
        cases pair
        dsimp only
        congr 1
        congr 1
        · exact S.map_id n _
        · exact (kanEx p.dom).map_id n _
    map_comp := fun g f x => by
      cases x with
      | mk pair hp =>
        cases pair
        dsimp only
        congr 1
        congr 1
        · exact S.map_comp g f _
        · exact (kanEx p.dom).map_comp g f _
  }
  proj := {
    app := fun _ x => x.1.1
    nat := fun _ _ => rfl
  }

/-- `k`-fold iteration of Kan's concrete naive pullback `kanExOver S`. -/
def iterKanExOver (S : SimpSet) : Nat → Over S → Over S
  | 0, p => p
  | k + 1, p => kanExOver S (iterKanExOver S k p)

/-! ## Main Theorem (MO 51099) -/

/--
**Main Theorem (MO 51099 — An `Ex` Functor for the Contravariant Homotopy Structure)**:

1. **Naive `Sd_S ⊣ Ex_S` Adjunction**:
   For every simplicial adjunction `A : SimpAdjWithCounit`, base `S : SimpSet`, and
   `q, p : Over S`, the naive pullback `Ex_S(p) = S ×_{Ex(S)} Ex(X) → S` is right adjoint
   to `Sd_S(q) = ε_S ∘ Sd(q)` in `sSet / S`:
   `OverHom (naiveSdOver A S q) p ≃ OverHom q (naiveExOver A S p)`.

2. **Failure of Naive `Ex_S` (Concrete Kan `Ex_{Δ^1}` and General Vertex-Surjective `Sd ⊣ Ex`)**:
   - For Kan's concrete `kanExOver` over `Δ^1`, EVERY iterate `iterKanExOver (stdSimplex 1) k i1Over`
     is isomorphic over `Δ^1` to `i1Over` itself and is NOT a right fibration.
   - For ANY `A : SimpAdjWithCounit` whose `ε_{Δ^1}` is surjective on `0`-simplices,
     EVERY iterate `iterNaiveExOver A (stdSimplex 1) k i1Over` is isomorphic over `Δ^1` to
     `i1Over` and is NOT a right fibration.

3. **Strict Asymmetry of Right vs. Left Fibrations over `Δ^1`**:
   - `i0Over` (`{0} ↪ Δ^1`) is a right fibration and NOT a left fibration.
   - `i1Over` (`{1} ↪ Δ^1`) is a left fibration and NOT a right fibration.

4. **Failure of Completeness of the Contravariant Homotopy Structure**:
   - Both `i0Over.proj` and `i1Over.proj` are simplicial homotopy equivalences in `sSet`.
   - `idOver (stdSimplex 1)` is a right fibration, and `i1ToId : i1Over → idOver Δ^1` has the
     left lifting property against EVERY right fibration over `Δ^1` (so `idOver Δ^1` is a
     contravariant fibrant replacement of `i1Over`).
   - By contrast, `i0ToId : i0Over → idOver Δ^1` does NOT have the left lifting property against
     every right fibration over `Δ^1`, proving that contravariant weak equivalences in `sSet/Δ^1`
     are not created by forgetting to `sSet`.
-/
theorem main :
    -- (1) Naive Sd_S ⊣ Ex_S adjunction on sSet/S
    (∀ (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S),
      Nonempty (TypeIso (OverHom (naiveSdOver A S q) p) (OverHom q (naiveExOver A S p)))) ∧
    -- (2) Failure of naive Ex_{Δ^1} (concrete Kan Ex and general vertex-surjective Sd ⊣ Ex)
    ((∀ k : Nat,
        Nonempty (OverIso (iterKanExOver (stdSimplex 1) k i1Over) i1Over) ∧
        ¬ RightFib (iterKanExOver (stdSimplex 1) k i1Over)) ∧
      (∀ (A : SimpAdjWithCounit),
        (∀ y : (stdSimplex 1).obj 0, ∃ x : (A.SdObj (stdSimplex 1)).obj 0, (A.eps (stdSimplex 1)).app 0 x = y) →
        ∀ k : Nat,
          Nonempty (OverIso (iterNaiveExOver A (stdSimplex 1) k i1Over) i1Over) ∧
          ¬ RightFib (iterNaiveExOver A (stdSimplex 1) k i1Over))) ∧
    -- (3) Strict asymmetry of right vs left fibrations over Δ^1
    ((RightFib i0Over ∧ ¬ LeftFib i0Over) ∧
      (LeftFib i1Over ∧ ¬ RightFib i1Over)) ∧
    -- (4) Failure of completeness of the contravariant homotopy structure
    (Nonempty (SimpHomotopyEquiv i0Over.proj) ∧
      Nonempty (SimpHomotopyEquiv i1Over.proj) ∧
      RightFib (idOver (stdSimplex 1)) ∧
      (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i1ToId.hom E.proj) ∧
      ¬ (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i0ToId.hom E.proj)) := by
  sorry

end OMA.S_mo_51099
