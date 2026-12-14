import Mathlib.Algebra.Ring.Nat

/-!
# Actions of Rings and Semirings on Additive and Krull–Schmidt Categories (`mo-404256`)

MathOverflow 404256 asks whether an abelian (or Krull–Schmidt) category $\mathcal{C}$ can be
equipped with an action of a ring $R$ (or semiring $S$) via exact additive endofunctors
$\{r \cdot - : \mathcal{C} \to \mathcal{C} \mid r \in R\}$ satisfying the $R$-module-like axioms:
- (a) $r \cdot (X \oplus Y) \cong (r \cdot X) \oplus (r \cdot Y)$,
- (b) $(r + s) \cdot X \cong (r \cdot X) \oplus (s \cdot X)$,
- (c) $(r s) \cdot X \cong r \cdot (s \cdot X)$,
- (d) $1_R \cdot X \cong X$,
- (e) $0_R \cdot X \cong 0$,
- (f)–(g) induced additive maps on $\mathrm{Hom}$ and $\mathrm{Ext}^1$.

As noted in the problem's edit (attributed to `@dhy`), a **nontrivial** Krull–Schmidt (or even any
nontrivial additive) category cannot admit such a ring action, whereas **semiring** actions
(such as $\mathbb{N}$ acting by $n \cdot X = X^{\oplus n}$) do exist.

We formalize the complete resolution in three parts:
1. **Universal collapse for ring actions**: For every ring $R$ and every additive category
   $\mathcal{C}$ admitting an $R$-action satisfying (a)–(e), every object $X \in \mathcal{C}$
   is isomorphic to $0$ (in particular $\mathrm{id}_X = 0$). Hence no nontrivial additive
   category (witnessed by finitely generated free modules over any nontrivial ring) admits
   a ring action.
2. **Exact semiring boundary and $\mathbb{N}$-action witness**: If a semiring $S$ acts on a
   nontrivial additive category $\mathcal{C}$, then $1_S$ has no additive inverse in $S$
   ($\forall s \in S,\ 1 + s \neq 0$). Conversely, for $S = \mathbb{N}$, every additive category
   $\mathcal{C}$ admits a canonical exact $\mathbb{N}$-action $n \cdot X = X^{\oplus n}$
   satisfying all axioms (a)–(e) and preserving all short exact sequences (hence inducing
   additive maps on $\mathrm{Hom}$ and $\mathrm{Ext}^1$).
3. **Decategorification ($S$-semimodule on $\mathrm{Iso}(\mathcal{C})$)**: Any $S$-action on
   $\mathcal{C}$ decategorifies to an $S$-semimodule structure on isomorphism classes
   $\mathrm{Iso}(\mathcal{C})$ under $\oplus$, which is always zero-sum-free
   ($[X] + [Y] = [0] \implies [X] = [0] \land [Y] = [0]$), explaining both why `abelian group`
   cannot be replaced by `abelian category` for rings and why `rig-module category` works for
   zero-sum-free semirings.
-/

namespace OMA.S_mo_404256

universe u w

/-! ## 1. Additive Categories with Finite Biproducts -/

/-- An additive category with a zero object and binary biproducts. -/
structure AddCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  [homGrp : ∀ X Y, AddCommGroup (Hom X Y)]
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  comp_add : ∀ {X Y Z} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂
  add_comp : ∀ {X Y Z} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g
  zeroObj : Obj
  zero_from : ∀ X (f : Hom zeroObj X), f = 0
  zero_to : ∀ X (f : Hom X zeroObj), f = 0
  biprodObj : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprodObj X Y)
  inr : ∀ X Y, Hom Y (biprodObj X Y)
  fst : ∀ X Y, Hom (biprodObj X Y) X
  snd : ∀ X Y, Hom (biprodObj X Y) Y
  fst_inl : ∀ X Y, comp (inl X Y) (fst X Y) = id X
  fst_inr : ∀ X Y, comp (inr X Y) (fst X Y) = 0
  snd_inl : ∀ X Y, comp (inl X Y) (snd X Y) = 0
  snd_inr : ∀ X Y, comp (inr X Y) (snd X Y) = id Y
  biprod_total : ∀ X Y, comp (fst X Y) (inl X Y) + comp (snd X Y) (inr X Y) = id (biprodObj X Y)

instance (C : AddCat.{u}) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) :=
  C.homGrp X Y

/-- An isomorphism between two objects in an additive category. -/
structure CatIso (C : AddCat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A category is nontrivial if some object has a nonzero identity morphism. -/
def IsNontrivialCat (C : AddCat.{u}) : Prop :=
  ∃ X : C.Obj, C.id X ≠ 0

/-! ## 2. Additive Functors and Short Exact Sequences -/

/-- An additive endofunctor on an additive category. -/
structure AddEndo (C : AddCat.{u}) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  map_add : ∀ {X Y} (f g : C.Hom X Y), map (f + g) = map f + map g

/-- A short exact sequence `0 → Y → E → X → 0` in an additive category, characterized by
kernel/cokernel universal properties. -/
structure ShortExactSeq (C : AddCat.{u}) (Y E X : C.Obj) where
  i : C.Hom Y E
  p : C.Hom E X
  exact : C.comp i p = 0
  mono_i : ∀ {Z} (f : C.Hom Z E), C.comp f p = 0 →
    ∃ g : C.Hom Z Y, C.comp g i = f ∧ ∀ g', C.comp g' i = f → g' = g
  epi_p : ∀ {Z} (f : C.Hom E Z), C.comp i f = 0 →
    ∃ g : C.Hom X Z, C.comp p g = f ∧ ∀ g', C.comp p g' = f → g' = g

/-- An additive endofunctor is exact if it preserves short exact sequences. -/
def AddEndo.IsExact {C : AddCat.{u}} (F : AddEndo C) : Prop :=
  ∀ {Y E X : C.Obj} (s : ShortExactSeq C Y E X),
    ∃ s' : ShortExactSeq C (F.obj Y) (F.obj E) (F.obj X),
      s'.i = F.map s.i ∧ s'.p = F.map s.p

/-! ## 3. Semiring Actions on Additive Categories -/

/-- An action of a semiring $S$ on an additive category $\mathcal{C}$ via exact additive
endofunctors satisfying the $R$-module-like axioms (a)–(g) from MathOverflow 404256. -/
structure SemiringCatAction (S : Type w) [Semiring S] (C : AddCat.{u}) where
  act : S → AddEndo C
  act_exact : ∀ r : S, (act r).IsExact
  act_biprod : ∀ (r : S) (X Y : C.Obj),
    Nonempty (CatIso C ((act r).obj (C.biprodObj X Y))
      (C.biprodObj ((act r).obj X) ((act r).obj Y)))
  add_act : ∀ (r s : S) (X : C.Obj),
    Nonempty (CatIso C ((act (r + s)).obj X)
      (C.biprodObj ((act r).obj X) ((act s).obj X)))
  mul_act : ∀ (r s : S) (X : C.Obj),
    Nonempty (CatIso C ((act (r * s)).obj X) ((act r).obj ((act s).obj X)))
  one_act : ∀ (X : C.Obj), Nonempty (CatIso C ((act 1).obj X) X)
  zero_act : ∀ (X : C.Obj), Nonempty (CatIso C ((act 0).obj X) C.zeroObj)

/-! ## 4. Concrete Nontrivial Witness: Finitely Generated Free Modules -/

private abbrev matGrp (R : Type u) [Ring R] (m n : Nat) :
    AddCommGroup (Fin m → Fin n → R) where
  zero _ _ := 0
  add f g i j := f i j + g i j
  neg f i j := -f i j
  sub f g i j := f i j - g i j
  add_assoc _ _ _ := funext fun _ => funext fun _ => add_assoc _ _ _
  zero_add _ := funext fun _ => funext fun _ => zero_add _
  add_zero _ := funext fun _ => funext fun _ => add_zero _
  add_comm _ _ := funext fun _ => funext fun _ => add_comm _ _
  neg_add_cancel _ := funext fun _ => funext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => funext fun _ => sub_eq_add_neg _ _
  nsmul n f i j := n • f i j
  nsmul_zero _ := funext fun _ => funext fun _ => zero_nsmul _
  nsmul_succ _ _ := funext fun _ => funext fun _ => succ_nsmul _ _
  zsmul z f i j := z • f i j
  zsmul_zero' _ := funext fun _ => funext fun _ => zero_zsmul _
  zsmul_succ' n f := funext fun i => funext fun j => SubNegMonoid.zsmul_succ' n (f i j)
  zsmul_neg' n f := funext fun i => funext fun j => SubNegMonoid.zsmul_neg' n (f i j)

private def finSum {R : Type u} [Ring R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

/-- The additive category of finitely generated free $R$-modules $R^n$ ($n \in \mathbb{N}$),
with $m \times n$ matrices over $R$ as morphisms $R^m \to R^n$. Over any nontrivial ring
(and in particular any field, where it is Krull–Schmidt), this category is nontrivial. -/
def finFreeCat (R : Type u) [Ring R] : AddCat.{u} :=
  let finSum_zero : (n : Nat) → finSum n (fun _ => (0 : R)) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((0 : R) + ·) ih).trans (add_zero 0)
  let finSum_eq_zero : (n : Nat) → (f : Fin n → R) → (∀ i, f i = 0) → finSum n f = 0 :=
    fun n f hf => by
      have heq : f = fun _ => (0 : R) := funext hf
      rw [heq, finSum_zero n]
  let finSum_add : (n : Nat) → (f g : Fin n → R) →
      finSum n (fun i => f i + g i) = finSum n f + finSum n g := fun n => by
    induction n with
    | zero => intro _ _; exact (add_zero 0).symm
    | succ n ih =>
      intro f g
      change (f 0 + g 0) + finSum n (fun i => f i.succ + g i.succ) = _
      rw [ih]
      rw [add_assoc (f 0) (g 0), ← add_assoc (g 0), add_comm (g 0) (finSum n fun i => f i.succ), add_assoc, ← add_assoc]; rfl
  let finSum_mul_left : (c : R) → (n : Nat) → (f : Fin n → R) →
      finSum n (fun i => c * f i) = c * finSum n f := fun c n => by
    induction n with
    | zero => intro _; exact (mul_zero c).symm
    | succ n ih =>
      intro f
      change c * f 0 + finSum n (fun i => c * f i.succ) = c * (f 0 + finSum n (fun i => f i.succ))
      rw [ih, mul_add]
  let finSum_mul_right : (c : R) → (n : Nat) → (f : Fin n → R) →
      finSum n (fun i => f i * c) = finSum n f * c := fun c n => by
    induction n with
    | zero => intro _; exact (zero_mul c).symm
    | succ n ih =>
      intro f
      change f 0 * c + finSum n (fun i => f i.succ * c) = (f 0 + finSum n (fun i => f i.succ)) * c
      rw [ih, add_mul]
  let finSum_comm : (m n : Nat) → (f : Fin m → Fin n → R) →
      finSum m (fun i => finSum n (fun j => f i j)) =
        finSum n (fun j => finSum m (fun i => f i j)) := fun m => by
    induction m with
    | zero => intro n _; exact (finSum_zero n).symm
    | succ m ih =>
      intro n f
      change finSum n (fun j => f 0 j) + finSum m (fun i => finSum n (fun j => f i.succ j)) = _
      rw [ih n (fun i j => f i.succ j), ← finSum_add n]
      rfl
  let finSum_ite_left : (n : Nat) → (i : Fin n) → (g : Fin n → R) →
      finSum n (fun j => (if i = j then (1 : R) else 0) * g j) = g i := fun n => by
    induction n with
    | zero => intro i _; exact Fin.elim0 i
    | succ n ih =>
      intro i g
      rcases i with ⟨iv, hik⟩
      cases iv with
      | zero =>
        change (if (⟨0, hik⟩ : Fin (n + 1)) = 0 then (1 : R) else 0) * g 0 +
          finSum n (fun j => (if (⟨0, hik⟩ : Fin (n + 1)) = j.succ then (1 : R) else 0) * g j.succ) =
          g ⟨0, hik⟩
        have h0 : finSum n (fun j : Fin n =>
            (if (⟨0, hik⟩ : Fin (n + 1)) = j.succ then (1 : R) else 0) * g j.succ) = 0 :=
          finSum_eq_zero n _ fun j => by
            have hne : (⟨0, hik⟩ : Fin (n + 1)) ≠ j.succ :=
              fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero j.val).symm
            rw [if_neg hne, zero_mul]
        have hself : (⟨0, hik⟩ : Fin (n + 1)) = 0 := rfl
        rw [if_pos hself, one_mul, h0, add_zero]
        rfl
      | succ k =>
        change (if (⟨k + 1, hik⟩ : Fin (n + 1)) = 0 then (1 : R) else 0) * g 0 +
          finSum n (fun j => (if (⟨k + 1, hik⟩ : Fin (n + 1)) = j.succ then (1 : R) else 0) * g j.succ) =
          g ⟨k + 1, hik⟩
        have hne : (⟨k + 1, hik⟩ : Fin (n + 1)) ≠ 0 :=
          fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero k)
        rw [if_neg hne, zero_mul, zero_add]
        have hih := ih ⟨k, Nat.lt_of_succ_lt_succ hik⟩ (fun j => g j.succ)
        refine Eq.trans ?_ hih
        congr 1; funext j
        by_cases h : (⟨k, Nat.lt_of_succ_lt_succ hik⟩ : Fin n) = j
        · have h' : (⟨k + 1, hik⟩ : Fin (n + 1)) = j.succ :=
            Fin.ext (congrArg Nat.succ (congrArg Fin.val h))
          rw [if_pos h', if_pos h]
        · have h' : (⟨k + 1, hik⟩ : Fin (n + 1)) ≠ j.succ :=
            fun he => h (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
          rw [if_neg h', if_neg h]
  let finSum_ite_right : (n : Nat) → (k : Fin n) → (f : Fin n → R) →
      finSum n (fun j => f j * (if j = k then (1 : R) else 0)) = f k := fun n => by
    induction n with
    | zero => intro k _; exact Fin.elim0 k
    | succ n ih =>
      intro k f
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        change f 0 * (if (0 : Fin (n + 1)) = ⟨0, hkv⟩ then (1 : R) else 0) +
          finSum n (fun j => f j.succ * (if j.succ = ⟨0, hkv⟩ then (1 : R) else 0)) = f ⟨0, hkv⟩
        have h0 : finSum n (fun j : Fin n =>
            f j.succ * (if j.succ = (⟨0, hkv⟩ : Fin (n + 1)) then (1 : R) else 0)) = 0 :=
          finSum_eq_zero n _ fun j => by
            have hne : j.succ ≠ (⟨0, hkv⟩ : Fin (n + 1)) :=
              fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero j.val)
            rw [if_neg hne, mul_zero]
        have hself : (0 : Fin (n + 1)) = ⟨0, hkv⟩ := rfl
        rw [if_pos hself, mul_one, h0, add_zero]
        rfl
      | succ k =>
        change f 0 * (if (0 : Fin (n + 1)) = ⟨k + 1, hkv⟩ then (1 : R) else 0) +
          finSum n (fun j => f j.succ * (if j.succ = ⟨k + 1, hkv⟩ then (1 : R) else 0)) =
          f ⟨k + 1, hkv⟩
        have hne : (0 : Fin (n + 1)) ≠ ⟨k + 1, hkv⟩ :=
          fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero k).symm
        rw [if_neg hne, mul_zero, zero_add]
        have hih := ih ⟨k, Nat.lt_of_succ_lt_succ hkv⟩ (fun j => f j.succ)
        refine Eq.trans ?_ hih
        congr 1; funext j
        by_cases h : j = ⟨k, Nat.lt_of_succ_lt_succ hkv⟩
        · have h' : j.succ = (⟨k + 1, hkv⟩ : Fin (n + 1)) :=
            Fin.ext (congrArg Nat.succ (congrArg Fin.val h))
          rw [if_pos h', if_pos h]
        · have h' : j.succ ≠ (⟨k + 1, hkv⟩ : Fin (n + 1)) :=
            fun he => h (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
          rw [if_neg h', if_neg h]
  let finSum_add_split_gen : (m n k : Nat) → (hk : m + n = k) → (f : Fin k → R) →
      finSum k f =
        finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk ▸ Nat.le_add_right m n)⟩) +
        finSum n (fun j => f ⟨m + j.val, hk ▸ Nat.add_lt_add_left j.isLt m⟩) := fun m => by
    induction m with
    | zero =>
      intro n k hk f
      have hnk : n = k := (Nat.zero_add n).symm.trans hk
      subst hnk
      have h0 : finSum 0 (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk ▸ Nat.le_add_right 0 n)⟩) = 0 := rfl
      rw [h0, zero_add]
      congr 1; funext j; exact congrArg f (Fin.ext (Nat.zero_add j.val).symm)
    | succ m ih =>
      intro n k hk f
      have hk' : m + n + 1 = k := (Nat.succ_add m n).symm.trans hk
      subst hk'
      have hsplit := ih n (m + n) rfl (fun t => f t.succ)
      change f 0 + finSum (m + n) (fun t => f t.succ) =
        (f 0 + finSum m (fun i => f ⟨i.val + 1, _⟩)) +
        finSum n (fun j => f ⟨m + 1 + j.val, _⟩)
      refine Eq.trans (congrArg (f 0 + ·) hsplit) ?_
      rw [← add_assoc]
      congr 1
      · congr 1; funext j; exact congrArg f (Fin.ext (Nat.succ_add m j.val).symm)
  let finSum_add_split : (m n : Nat) → (f : Fin (m + n) → R) →
      finSum (m + n) f =
        finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
        finSum n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) :=
    fun m n f => finSum_add_split_gen m n (m + n) rfl f
  { Obj := ULift.{u} Nat
    Hom m n := Fin m.down → Fin n.down → R
    homGrp m n := matGrp R m.down n.down
    id n i j := if i = j then 1 else 0
    comp {m n p} f g i k := finSum n.down (fun j => f i j * g j k)
    id_comp {m n} f := funext fun i => funext fun k => finSum_ite_left m.down i (fun j => f j k)
    comp_id {m n} f := funext fun i => funext fun k => finSum_ite_right n.down k (fun j => f i j)
    comp_assoc {w x y z} f g h := funext fun i => funext fun l => by
      have step1 : finSum y.down (fun k => finSum x.down (fun j => f i j * g j k) * h k l) =
          finSum y.down (fun k => finSum x.down (fun j => (f i j * g j k) * h k l)) := by
        congr 1; funext k; exact (finSum_mul_right (h k l) x.down _).symm
      have step2 : finSum x.down (fun j => f i j * finSum y.down (fun k => g j k * h k l)) =
          finSum x.down (fun j => finSum y.down (fun k => f i j * (g j k * h k l))) := by
        congr 1; funext j; exact (finSum_mul_left (f i j) y.down _).symm
      rw [step1, step2, finSum_comm y.down x.down]
      congr 1; funext j; congr 1; funext k; exact mul_assoc _ _ _
    comp_add {m n p} f g₁ g₂ := funext fun i => funext fun k => by
      change finSum n.down (fun j => f i j * (g₁ j k + g₂ j k)) =
        finSum n.down (fun j => f i j * g₁ j k) + finSum n.down (fun j => f i j * g₂ j k)
      rw [← finSum_add n.down]
      congr 1; funext j; exact mul_add _ _ _
    add_comp {m n p} f₁ f₂ g := funext fun i => funext fun k => by
      change finSum n.down (fun j => (f₁ i j + f₂ i j) * g j k) =
        finSum n.down (fun j => f₁ i j * g j k) + finSum n.down (fun j => f₂ i j * g j k)
      rw [← finSum_add n.down]
      congr 1; funext j; exact add_mul _ _ _
    zeroObj := ⟨0⟩
    zero_from _ _ := funext fun i => Fin.elim0 i
    zero_to _ _ := funext fun _ => funext fun j => Fin.elim0 j
    biprodObj m n := ⟨m.down + n.down⟩
    inl m n i j := if (i : Nat) = (j : Nat) then 1 else 0
    inr m n i j := if m.down + (i : Nat) = (j : Nat) then 1 else 0
    fst m n i j := if (i : Nat) = (j : Nat) then 1 else 0
    snd m n i j := if (i : Nat) = m.down + (j : Nat) then 1 else 0
    fst_inl m n := funext fun i => funext fun k => by
      change finSum (m.down + n.down) (fun j =>
          (if (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = (k : Nat) then (1 : R) else 0)) =
        if i = k then (1 : R) else 0
      rw [finSum_add_split m.down n.down]
      have h2 : finSum n.down (fun j : Fin n.down =>
          (if (i : Nat) = m.down + j.val then (1 : R) else 0) *
            (if m.down + j.val = (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero n.down _ fun j => by
        have hne : (i : Nat) ≠ m.down + j.val :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m.down j.val))
        rw [if_neg hne, zero_mul]
      rw [h2, add_zero]
      have h1 : finSum m.down (fun j : Fin m.down =>
          (if (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = (k : Nat) then (1 : R) else 0)) =
          finSum m.down (fun j : Fin m.down =>
            (if i = j then (1 : R) else 0) * (if j = k then (1 : R) else 0)) := by
        congr 1; funext j; simp only [Fin.ext_iff]
      rw [h1, finSum_ite_left m.down i (fun j => if j = k then (1 : R) else 0)]
    fst_inr m n := funext fun i => funext fun k => by
      change finSum (m.down + n.down) (fun j =>
          (if m.down + (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = (k : Nat) then (1 : R) else 0)) = (0 : R)
      rw [finSum_add_split m.down n.down]
      have h1 : finSum m.down (fun j : Fin m.down =>
          (if m.down + (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero m.down _ fun j => by
        have hne : m.down + (i : Nat) ≠ j.val :=
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m.down i.val))).symm
        rw [if_neg hne, zero_mul]
      have h2 : finSum n.down (fun j : Fin n.down =>
          (if m.down + (i : Nat) = m.down + j.val then (1 : R) else 0) *
            (if m.down + j.val = (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero n.down _ fun j => by
        have hne : m.down + j.val ≠ (k : Nat) :=
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m.down j.val))).symm
        rw [if_neg hne, mul_zero]
      rw [h1, h2, add_zero]
    snd_inl m n := funext fun i => funext fun k => by
      change finSum (m.down + n.down) (fun j =>
          (if (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = m.down + (k : Nat) then (1 : R) else 0)) = (0 : R)
      rw [finSum_add_split m.down n.down]
      have h1 : finSum m.down (fun j : Fin m.down =>
          (if (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = m.down + (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero m.down _ fun j => by
        have hne : j.val ≠ m.down + (k : Nat) :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m.down k.val))
        rw [if_neg hne, mul_zero]
      have h2 : finSum n.down (fun j : Fin n.down =>
          (if (i : Nat) = m.down + j.val then (1 : R) else 0) *
            (if m.down + j.val = m.down + (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero n.down _ fun j => by
        have hne : (i : Nat) ≠ m.down + j.val :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m.down j.val))
        rw [if_neg hne, zero_mul]
      rw [h1, h2, add_zero]
    snd_inr m n := funext fun i => funext fun k => by
      change finSum (m.down + n.down) (fun j =>
          (if m.down + (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = m.down + (k : Nat) then (1 : R) else 0)) =
        if i = k then (1 : R) else 0
      rw [finSum_add_split m.down n.down]
      have h1 : finSum m.down (fun j : Fin m.down =>
          (if m.down + (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = m.down + (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero m.down _ fun j => by
        have hne : m.down + (i : Nat) ≠ j.val :=
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m.down i.val))).symm
        rw [if_neg hne, zero_mul]
      rw [h1, zero_add]
      have h2 : finSum n.down (fun j : Fin n.down =>
          (if m.down + (i : Nat) = m.down + j.val then (1 : R) else 0) *
            (if m.down + j.val = m.down + (k : Nat) then (1 : R) else 0)) =
          finSum n.down (fun j : Fin n.down =>
            (if i = j then (1 : R) else 0) * (if j = k then (1 : R) else 0)) := by
        congr 1; funext j
        have eq1 : (m.down + (i : Nat) = m.down + j.val) ↔ i = j :=
          ⟨fun h => Fin.ext (Nat.add_left_cancel h), fun h => by rw [h]⟩
        have eq2 : (m.down + j.val = m.down + (k : Nat)) ↔ j = k :=
          ⟨fun h => Fin.ext (Nat.add_left_cancel h), fun h => by rw [h]⟩
        simp only [eq1, eq2]
      rw [h2, finSum_ite_left n.down i (fun j => if j = k then (1 : R) else 0)]
    biprod_total m n := funext fun i => funext fun k => by
      change finSum m.down (fun j =>
          (if (i : Nat) = j.val then (1 : R) else 0) *
            (if j.val = (k : Nat) then (1 : R) else 0)) +
        finSum n.down (fun j =>
          (if (i : Nat) = m.down + j.val then (1 : R) else 0) *
            (if m.down + j.val = (k : Nat) then (1 : R) else 0)) =
        if i = k then (1 : R) else 0
      by_cases him : (i : Nat) < m.down
      · have h2 : finSum n.down (fun j : Fin n.down =>
            (if (i : Nat) = m.down + j.val then (1 : R) else 0) *
              (if m.down + j.val = (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero n.down _ fun j => by
          have hne : (i : Nat) ≠ m.down + j.val :=
            Nat.ne_of_lt (Nat.lt_of_lt_of_le him (Nat.le_add_right m.down j.val))
          rw [if_neg hne, zero_mul]
        rw [h2, add_zero]
        have h1 : finSum m.down (fun j : Fin m.down =>
            (if (i : Nat) = j.val then (1 : R) else 0) *
              (if j.val = (k : Nat) then (1 : R) else 0)) =
            finSum m.down (fun j : Fin m.down =>
              (if (⟨i.val, him⟩ : Fin m.down) = j then (1 : R) else 0) *
                (if j.val = (k : Nat) then (1 : R) else 0)) := by
          congr 1; funext j; simp only [Fin.ext_iff]
        rw [h1, finSum_ite_left m.down ⟨i.val, him⟩ (fun j => if j.val = (k : Nat) then (1 : R) else 0)]
        simp only [Fin.ext_iff]
      · have him' : m.down ≤ (i : Nat) := Nat.le_of_not_lt him
        have h1 : finSum m.down (fun j : Fin m.down =>
            (if (i : Nat) = j.val then (1 : R) else 0) *
              (if j.val = (k : Nat) then (1 : R) else 0)) = 0 := finSum_eq_zero m.down _ fun j => by
          have hne : (i : Nat) ≠ j.val :=
            (Nat.ne_of_lt (Nat.lt_of_lt_of_le j.isLt him')).symm
          rw [if_neg hne, zero_mul]
        rw [h1, zero_add]
        have hsub : i.val - m.down < n.down := Nat.sub_lt_left_of_lt_add him' i.isLt
        have h2 : finSum n.down (fun j : Fin n.down =>
            (if (i : Nat) = m.down + j.val then (1 : R) else 0) *
              (if m.down + j.val = (k : Nat) then (1 : R) else 0)) =
            finSum n.down (fun j : Fin n.down =>
              (if (⟨i.val - m.down, hsub⟩ : Fin n.down) = j then (1 : R) else 0) *
                (if m.down + j.val = (k : Nat) then (1 : R) else 0)) := by
          congr 1; funext j
          have eq1 : ((i : Nat) = m.down + j.val) ↔ (⟨i.val - m.down, hsub⟩ : Fin n.down) = j :=
            ⟨fun h => Fin.ext (by change i.val - m.down = j.val; rw [h, Nat.add_sub_cancel_left]),
             fun h => by rw [← h]; exact (Nat.add_sub_cancel' him').symm⟩
          simp only [eq1]
        rw [h2, finSum_ite_left n.down ⟨i.val - m.down, hsub⟩ (fun j => if m.down + j.val = (k : Nat) then (1 : R) else 0)]
        rw [Nat.add_sub_cancel' him']
        simp only [Fin.ext_iff] }

/-! ## 5. Decategorification: Isomorphism Classes as an $S$-Semimodule -/

/-- Isomorphism equivalence relation on objects of `C`. -/
def IsoRel (C : AddCat.{u}) (X Y : C.Obj) : Prop :=
  Nonempty (CatIso C X Y)

/-- The set of isomorphism classes $\mathrm{Iso}(\mathcal{C})$ of an additive category. -/
def IsoClass (C : AddCat.{u}) : Type u :=
  Quot (IsoRel C)

/-- An $S$-semimodule structure on a type $M$ with addition, zero, and scalar action. -/
structure SemimoduleData (S : Type w) [Semiring S] (M : Type u) where
  zero : M
  add : M → M → M
  smul : S → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero
  zero_sum_free : ∀ x y, add x y = zero → x = zero ∧ y = zero

/-! ## 6. Main Theorem -/

/-- Complete resolution of MathOverflow 404256:
1. **Universal collapse for ring actions**: For any ring $R$ and any additive category
   $\mathcal{C}$ with a `SemiringCatAction R C`, every object $X \in \mathcal{C}$ satisfies
   $\mathrm{id}_X = 0$ and $X \cong 0$. In particular, no nontrivial additive category (such as
   `finFreeCat R'` for any nontrivial ring $R'$) admits a ring action.
2. **Exact semiring boundary and $\mathbb{N}$-action**: If a semiring $S$ acts on a nontrivial
   additive category $\mathcal{C}$, then $1_S$ has no additive inverse ($\forall s \in S,\ 1 + s \neq 0$).
   Conversely, for $S = \mathbb{N}$, every additive category $\mathcal{C}$ admits a
   `SemiringCatAction ℕ C` (and for any nontrivial ring $R'$, `finFreeCat R'` is nontrivial
   and admits this $\mathbb{N}$-action).
3. **Decategorification**: Every `SemiringCatAction S C` induces a zero-sum-free
   `SemimoduleData S (IsoClass C)` with zero `[C.zeroObj]`, addition `[X ⊕ Y]`, and scalar
   action `[r · X]`. -/
theorem main :
    (∀ (R : Type w) [Ring R] (C : AddCat.{u}),
      SemiringCatAction R C →
      ∀ X : C.Obj, C.id X = 0 ∧ Nonempty (CatIso C X C.zeroObj)) ∧
    (∀ (R : Type w) [Ring R] (R' : Type u) [Ring R'] [Nontrivial R'],
      SemiringCatAction R (finFreeCat R') → False) ∧
    (∀ (S : Type w) [Semiring S] (C : AddCat.{u}),
      IsNontrivialCat C → SemiringCatAction S C → ∀ s : S, (1 : S) + s ≠ 0) ∧
    (∀ (C : AddCat.{u}), Nonempty (SemiringCatAction Nat C)) ∧
    (∀ (R' : Type u) [Ring R'] [Nontrivial R'],
      IsNontrivialCat (finFreeCat R') ∧ Nonempty (SemiringCatAction Nat (finFreeCat R'))) ∧
    (∀ (S : Type w) [Semiring S] (C : AddCat.{u}) (hact : SemiringCatAction S C),
      ∃ M : SemimoduleData S (IsoClass C),
        M.zero = Quot.mk (IsoRel C) C.zeroObj ∧
        (∀ X Y : C.Obj,
          M.add (Quot.mk (IsoRel C) X) (Quot.mk (IsoRel C) Y) =
            Quot.mk (IsoRel C) (C.biprodObj X Y)) ∧
        (∀ (r : S) (X : C.Obj),
          M.smul r (Quot.mk (IsoRel C) X) = Quot.mk (IsoRel C) ((hact.act r).obj X))) := by
  sorry

end OMA.S_mo_404256
