import OMAStatements.S_mo_295674

namespace OMA.P295674
open OMA.S_mo_295674

/-! ### Parts 2 and 3: counits and comonads on coends -/

theorem coend_ind {L : FinArityFamily} {X : Type} {p : CoendObj L X → Prop}
    (h : ∀ r : CoendRaw L X, p (Quot.mk _ r)) : ∀ x, p x := Quot.ind h

theorem coendCounit_ext {L : FinArityFamily} (a b : CoendCounit L)
    (h : ∀ (X : Type) (x : CoendObj L X), a.app x = b.app x) : a = b := by
  rcases a with ⟨fa, na⟩
  rcases b with ⟨fb, nb⟩
  have : @fa = @fb := by
    funext X x
    exact h X x
  subst this
  rfl

theorem lawvereCounit_ext {L : FinArityFamily} (a b : LawvereCounit L)
    (h : ∀ (n : Nat) (α : L.op n), a.sel α = b.sel α) : a = b := by
  rcases a with ⟨fa, na⟩
  rcases b with ⟨fb, nb⟩
  have : @fa = @fb := by
    funext n α
    exact h n α
  subst this
  rfl

def toLaw (L : FinArityFamily) (c : CoendCounit L) : LawvereCounit L where
  sel {n} α := c.app (X := Fin n) (Quot.mk _ ⟨n, α, id⟩)
  sel_nat {m n} σ α := by
    have h : Quot.mk (CoendRel L (Fin n)) ⟨n, L.ren σ α, id⟩ =
        coendMap L σ (Quot.mk (CoendRel L (Fin m)) ⟨m, α, id⟩) :=
      Quot.sound (CoendRel.step σ α id)
    show c.app _ = σ (c.app _)
    rw [h]
    exact c.nat σ _

def toCoend (L : FinArityFamily) (e : LawvereCounit L) : CoendCounit L where
  app {X} := Quot.lift (fun r : CoendRaw L X => r.args (e.sel r.oper)) (by
    rintro _ _ ⟨σ, α, v⟩
    show v (e.sel (L.ren σ α)) = v (σ (e.sel α))
    rw [e.sel_nat])
  nat f x := by
    revert x
    apply coend_ind
    intro r
    rfl

def counitEquiv (L : FinArityFamily) : CoendCounit L ≃ LawvereCounit L where
  toFun := toLaw L
  invFun := toCoend L
  left_inv c := by
    apply coendCounit_ext
    intro X x
    revert x
    apply coend_ind
    intro r
    obtain ⟨n, α, v⟩ := r
    exact (c.nat v (Quot.mk (CoendRel L (Fin n)) ⟨n, α, id⟩ : CoendObj L (Fin n))).symm
  right_inv e := by
    apply lawvereCounit_ext
    intro n α
    rfl

def theoryComonad (L : FinArityFamily) (T : LawvereComonadTheory L) :
    SetComonad (coendFunctor L) where
  eps := (toCoend L T.toLawvereCounit).app
  delta {X} := Quot.lift (fun r : CoendRaw L X =>
      (Quot.mk (CoendRel L (CoendObj L X)) ⟨T.coArity r.oper, T.coOuter r.oper,
        fun i => Quot.mk (CoendRel L X) ⟨r.arity, T.coInner r.oper i, r.args⟩⟩ :
          CoendObj L (CoendObj L X)))
    (by
      rintro _ _ ⟨σ, α, v⟩
      exact congrArg (coendMap L (coendMap L v)) (T.coSubst_nat σ α))
  eps_nat f x := by
    revert x
    apply coend_ind
    intro r
    rfl
  delta_nat f x := by
    revert x
    apply coend_ind
    intro r
    rfl
  left_counit x := by
    revert x
    apply coend_ind
    intro r
    obtain ⟨n, α, v⟩ := r
    exact congrArg (coendMap L v) (T.left_counit_law α)
  right_counit x := by
    revert x
    apply coend_ind
    intro r
    obtain ⟨n, α, v⟩ := r
    exact congrArg (coendMap L v) (T.right_counit_law α)
  coassoc x := by
    revert x
    apply coend_ind
    intro r
    obtain ⟨n, α, v⟩ := r
    exact congrArg (coendMap L (coendMap L (coendMap L v))) (T.coassoc_law α)

/-! ### Part 4: nonempty lists -/

theorem NE_map_map {A B C : Type} (f : A → B) (g : B → C) (xs : NEList A) :
    NEList.map g (NEList.map f xs) = NEList.map (g ∘ f) xs := by
  cases xs
  simp [NEList.map, List.map_map]

theorem NE_map_id {A : Type} (xs : NEList A) : NEList.map id xs = xs := by
  cases xs
  simp [NEList.map]

theorem NE_map_id' {A : Type} (xs : NEList A) : NEList.map (fun x => x) xs = xs := by
  cases xs
  simp [NEList.map]

theorem NE_map_inj {A B : Type} {f : A → B} (hf : Function.Injective f) {xs ys : NEList A}
    (h : NEList.map f xs = NEList.map f ys) : xs = ys := by
  rcases xs with ⟨a, s⟩
  rcases ys with ⟨b, t⟩
  simp only [NEList.map, NEList.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : s = t := by
    clear h1
    induction s generalizing t with
    | nil => cases t with
      | nil => rfl
      | cons _ _ => simp at h2
    | cons x s ih => cases t with
      | nil => simp at h2
      | cons y t =>
        simp only [List.map_cons, List.cons.injEq] at h2
        rw [hf h2.1, ih t h2.2]
  rw [hf h1, h3]

/-- The `k`-th suffix of a nonempty list (stays at the last element). -/
def suffix {β : Type} : NEList β → Nat → NEList β
  | xs, 0 => xs
  | ⟨h, []⟩, _ + 1 => ⟨h, []⟩
  | ⟨_, a :: t⟩, k + 1 => suffix ⟨a, t⟩ k

theorem suffix_single {β : Type} (h : β) : ∀ k, suffix (⟨h, []⟩ : NEList β) k = ⟨h, []⟩
  | 0 => rfl
  | _ + 1 => rfl

theorem suffix_map {A B : Type} (f : A → B) :
    ∀ (xs : NEList A) (k : Nat), suffix (NEList.map f xs) k = NEList.map f (suffix xs k)
  | _, 0 => rfl
  | ⟨_, []⟩, _ + 1 => rfl
  | ⟨_, a :: t⟩, k + 1 => suffix_map f ⟨a, t⟩ k

theorem suffix_suffix {Y : Type} :
    ∀ (xs : NEList Y) (a b : Nat), suffix (suffix xs a) b = suffix xs (a + b)
  | xs, 0, b => by rw [Nat.zero_add]; rfl
  | ⟨h, []⟩, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      show suffix ⟨h, []⟩ b = suffix ⟨h, []⟩ ((a + b) + 1)
      rw [suffix_single, suffix_single]
  | ⟨h, x :: t⟩, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      exact suffix_suffix ⟨x, t⟩ a b

theorem length_suffix {Y : Type} :
    ∀ (xs : NEList Y) (k : Nat), (suffix xs k).tail.length = xs.tail.length - k
  | _, 0 => rfl
  | ⟨h, []⟩, k + 1 => by
      show 0 = 0 - (k + 1)
      omega
  | ⟨h, x :: t⟩, k + 1 => by
      show (suffix ⟨x, t⟩ k).tail.length = (t.length + 1) - (k + 1)
      rw [length_suffix ⟨x, t⟩ k]
      show t.length - k = (t.length + 1) - (k + 1)
      omega

/-- The canonical operation `x₀ x₁ ⋯ x_L`. -/
def canon (L : Nat) : NEList (Fin (L + 1)) := ⟨⟨0, Nat.succ_pos L⟩, (List.finRange L).map Fin.succ⟩

theorem finRange_range {Z : Type} :
    ∀ (L : Nat) (g : Nat → Z), (List.finRange L).map (fun i => g i.val) = (List.range L).map g
  | 0, g => by simp
  | L + 1, g => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map,
      List.map_map]
    refine congrArg₂ List.cons (by simp) ?_
    exact finRange_range L (fun k => g (k + 1))

theorem canonMap {Z : Type} (L : Nat) (g : Nat → Z) :
    NEList.map (fun i : Fin (L + 1) => g i.val) (canon L) =
      ⟨g 0, (List.range L).map (fun k => g (k + 1))⟩ := by
  show (⟨g 0, ((List.finRange L).map Fin.succ).map (fun i : Fin (L + 1) => g i.val)⟩ : NEList Z)
    = _
  rw [List.map_map]
  exact congrArg (NEList.mk (g 0)) (finRange_range L (fun k => g (k + 1)))

theorem canonEq {Z : Type} (g : Nat → Z) (L L' : Nat) (e : L = L') :
    NEList.map (fun i : Fin (L + 1) => g i.val) (canon L) =
      NEList.map (fun i : Fin (L' + 1) => g i.val) (canon L') := by
  subst e
  rfl

theorem tail_suffix_heads {Y : Type} : ∀ (t : List Y) (h : Y),
    (List.range t.length).map (fun k => (suffix (⟨h, t⟩ : NEList Y) (k + 1)).head) = t
  | [], h => by simp
  | a :: t, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl ?_
      exact tail_suffix_heads t a

theorem map_suffix_canon {Y : Type} (xs : NEList Y) :
    NEList.map (fun i : Fin (xs.tail.length + 1) => (suffix xs i.val).head)
      (canon xs.tail.length) = xs := by
  refine (canonMap _ (fun k => (suffix xs k).head)).trans ?_
  rcases xs with ⟨h, t⟩
  exact congrArg (NEList.mk h) (tail_suffix_heads t h)

/-- Arithmetic progressions `a, a+1, …, a+L` as nonempty lists. -/
def iv (a L : Nat) : NEList Nat := ⟨a, (List.range L).map (fun i => a + 1 + i)⟩

theorem suffix_iv : ∀ (k a L : Nat), k ≤ L → suffix (iv a L) k = iv (a + k) (L - k)
  | 0, a, L, _ => rfl
  | k + 1, a, L, hk => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have e : iv a (L' + 1) = ⟨a, (a + 1) :: (iv (a + 1) L').tail⟩ := by
      simp only [iv, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (NEList.mk a) (congrArg₂ List.cons (by omega) ?_)
      apply List.map_congr_left
      intro i _
      show a + 1 + (i + 1) = a + 1 + 1 + i
      omega
    rw [e]
    show suffix (⟨a + 1, (iv (a + 1) L').tail⟩ : NEList Nat) k = _
    have h2 : (⟨a + 1, (iv (a + 1) L').tail⟩ : NEList Nat) = iv (a + 1) L' := rfl
    rw [h2, suffix_iv k (a + 1) L' (by omega)]
    rw [show a + 1 + k = a + (k + 1) by omega, show L' - k = L' + 1 - (k + 1) by omega]

theorem val_canon (L : Nat) : NEList.map Fin.val (canon L) = iv 0 L := by
  refine (canonMap L (fun k => k)).trans ?_
  refine congrArg (NEList.mk 0) ?_
  apply List.map_congr_left
  intro i _
  show i + 1 = 0 + 1 + i
  omega

/-- From coend elements to nonempty lists. -/
def toNE {Y : Type} : CoendObj semigroupFamily Y → NEList Y :=
  Quot.lift (fun r => NEList.map r.args r.oper) (by
    rintro _ _ ⟨σ, α, v⟩
    exact NE_map_map σ v α)

def ofNE {Y : Type} (xs : NEList Y) : CoendObj semigroupFamily Y :=
  Quot.mk _ ⟨xs.tail.length + 1, canon xs.tail.length,
    fun i : Fin (xs.tail.length + 1) => (suffix xs i.val).head⟩

theorem castArity {Y : Type} (L L' : Nat) (e : L = L') (w : Fin (L' + 1) → Y) :
    (Quot.mk (CoendRel semigroupFamily Y) ⟨L' + 1, canon L', w⟩ : CoendObj semigroupFamily Y) =
      Quot.mk _ ⟨L + 1, canon L, fun i => w (Fin.cast (by omega) i)⟩ := by
  subst e
  rfl

def neEquiv (Y : Type) : CoendObj semigroupFamily Y ≃ NEList Y where
  toFun := toNE
  invFun := ofNE
  left_inv x := by
    revert x
    apply coend_ind
    intro r
    rcases r with ⟨n, (α : NEList (Fin n)), v⟩
    let σ : Fin (α.tail.length + 1) → Fin n := fun i => (suffix α i.val).head
    have hs := Quot.sound (CoendRel.step (L := semigroupFamily) (X := Y) σ
      (canon α.tail.length) v)
    have e : semigroupFamily.ren σ (canon α.tail.length) = α := map_suffix_canon α
    rw [e] at hs
    have hl : α.tail.length = (NEList.map v α).tail.length := by
      show α.tail.length = (α.tail.map v).length
      simp
    refine (castArity _ _ hl _).trans ?_
    refine Eq.trans ?_ hs.symm
    have hf : (fun i : Fin (α.tail.length + 1) =>
        (suffix (NEList.map v α) (Fin.cast (congrArg (· + 1) hl) i).val).head) = v ∘ σ := by
      funext i
      show (suffix (NEList.map v α) i.val).head = v (suffix α i.val).head
      rw [suffix_map]
      rfl
    exact congrArg (fun w => (Quot.mk _ ⟨α.tail.length + 1, canon α.tail.length, w⟩ :
      CoendObj semigroupFamily Y)) hf
  right_inv xs := map_suffix_canon xs

theorem toNE_inj {Y : Type} : Function.Injective (toNE : CoendObj semigroupFamily Y → NEList Y) :=
  (neEquiv Y).injective

theorem toNE_mk' {Y : Type} (k : Nat) (w : NEList (Fin k)) (F : Fin k → Y) :
    toNE (Quot.mk (CoendRel semigroupFamily Y) ⟨k, w, F⟩) = NEList.map F w := rfl

theorem toNE_mk {Y : Type} (k : Nat) (w : semigroupFamily.op k) (F : Fin k → Y) :
    toNE (Quot.mk (CoendRel semigroupFamily Y) ⟨k, w, F⟩) = NEList.map F w := rfl

theorem phi2_mk {Y : Type} (k : Nat) (w : semigroupFamily.op k) (F : Fin k → CoendObj semigroupFamily Y) :
    NEList.map toNE (toNE (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily Y))
      ⟨k, w, F⟩)) = NEList.map (fun i => toNE (F i)) w :=
  NE_map_map F toNE w

theorem phi3_mk {Y : Type} (k : Nat) (w : semigroupFamily.op k)
    (F : Fin k → CoendObj semigroupFamily (CoendObj semigroupFamily Y)) :
    NEList.map (NEList.map toNE) (NEList.map toNE (toNE (Quot.mk (CoendRel semigroupFamily
      (CoendObj semigroupFamily (CoendObj semigroupFamily Y))) ⟨k, w, F⟩))) =
      NEList.map (fun i => NEList.map toNE (toNE (F i))) w :=
  (congrArg (NEList.map (NEList.map toNE)) (NE_map_map F toNE w)).trans (NE_map_map _ _ w)

theorem phi2_mk' {Y : Type} (k : Nat) (w : NEList (Fin k)) (F : Fin k → CoendObj semigroupFamily Y) :
    NEList.map toNE (toNE (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily Y))
      ⟨k, w, F⟩)) = NEList.map (fun i => toNE (F i)) w :=
  NE_map_map F toNE w

theorem phi3_mk' {Y : Type} (k : Nat) (w : NEList (Fin k))
    (F : Fin k → CoendObj semigroupFamily (CoendObj semigroupFamily Y)) :
    NEList.map (NEList.map toNE) (NEList.map toNE (toNE (Quot.mk (CoendRel semigroupFamily
      (CoendObj semigroupFamily (CoendObj semigroupFamily Y))) ⟨k, w, F⟩))) =
      NEList.map (fun i => NEList.map toNE (toNE (F i))) w :=
  (congrArg (NEList.map (NEList.map toNE)) (NE_map_map F toNE w)).trans (NE_map_map _ _ w)

theorem phi3_mk2 {Y : Type} (k : Nat) (w : NEList (Fin k)) (k' : Fin k → Nat)
    (w' : (i : Fin k) → NEList (Fin (k' i)))
    (G : (i : Fin k) → Fin (k' i) → CoendObj semigroupFamily Y) :
    NEList.map (NEList.map toNE) (NEList.map toNE (toNE (Quot.mk (CoendRel semigroupFamily
      (CoendObj semigroupFamily (CoendObj semigroupFamily Y)))
        ⟨k, w, fun i => Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily Y))
          ⟨k' i, w' i, G i⟩⟩))) =
      NEList.map (fun i => NEList.map (fun j => toNE (G i j)) (w' i)) w :=
  (phi3_mk' k w _).trans
    (congrArg (fun f => NEList.map f w) (funext fun i => phi2_mk' (k' i) (w' i) (G i)))

theorem inj2 {Y : Type} (x y : CoendObj semigroupFamily (CoendObj semigroupFamily Y))
    (h : NEList.map toNE (toNE x) = NEList.map toNE (toNE y)) : x = y :=
  toNE_inj (NE_map_inj toNE_inj h)

theorem inj3 {Y : Type}
    (x y : CoendObj semigroupFamily (CoendObj semigroupFamily (CoendObj semigroupFamily Y)))
    (h : NEList.map (NEList.map toNE) (NEList.map toNE (toNE x)) =
      NEList.map (NEList.map toNE) (NEList.map toNE (toNE y))) : x = y :=
  inj2 x y (NE_map_inj (fun _ _ hab => NE_map_inj toNE_inj hab) h)

theorem ren_eq {m n : Nat} (σ : Fin m → Fin n) (w : NEList (Fin m)) :
    semigroupFamily.ren σ w = NEList.map σ w := rfl

def semigroupTheory : LawvereComonadTheory semigroupFamily where
  sel {n} (w : NEList (Fin n)) := w.head
  sel_nat _ _ := rfl
  coArity {n} (α : NEList (Fin n)) := α.tail.length + 1
  coOuter {n} (α : NEList (Fin n)) := canon α.tail.length
  coInner {n} (α : NEList (Fin n)) i := suffix α i.val
  coSubst_nat {m n} σ (α : NEList (Fin m)) := by
    apply inj2
    refine (phi2_mk' _ _ _).trans (Eq.trans ?_ (phi2_mk' _ _ _).symm)
    show NEList.map (fun i : Fin ((NEList.map σ α).tail.length + 1) =>
        NEList.map id (suffix (NEList.map σ α) i.val)) (canon (NEList.map σ α).tail.length) =
      NEList.map (fun i : Fin (α.tail.length + 1) => NEList.map σ (suffix α i.val))
        (canon α.tail.length)
    have hfun : (fun i : Fin ((NEList.map σ α).tail.length + 1) =>
        NEList.map id (suffix (NEList.map σ α) i.val)) =
        fun i => NEList.map σ (suffix α i.val) := by
      funext i
      rw [NE_map_id, suffix_map]
    rw [hfun]
    exact canonEq (fun k => NEList.map σ (suffix α k)) _ _
      (by show (α.tail.map σ).length = α.tail.length; simp)
  left_counit_law _ := rfl
  right_counit_law {n} (α : NEList (Fin n)) := by
    apply toNE_inj
    show NEList.map _ (canon α.tail.length) = NEList.map id α
    rw [NE_map_id]
    exact map_suffix_canon α
  coassoc_law {n} (α : NEList (Fin n)) := by
    apply inj3
    refine (phi3_mk2 _ _ _ _ _).trans (Eq.trans ?_ (phi3_mk2 _ _ _ _ _).symm)
    have hLc : (canon α.tail.length).tail.length = α.tail.length := by
      simp [canon]
    have hg : ∀ k ≤ α.tail.length,
        NEList.map (fun j : Fin (α.tail.length + 1) => NEList.map id (suffix α j.val))
            (suffix (canon α.tail.length) k) =
          NEList.map (fun j : Fin ((suffix α k).tail.length + 1) =>
            NEList.map id (suffix (suffix α k) j.val))
            (canon (suffix α k).tail.length) := by
      intro k hk
      simp only [NE_map_id]
      have r2 : NEList.map (fun j : Fin ((suffix α k).tail.length + 1) =>
            suffix (suffix α k) j.val) (canon (suffix α k).tail.length) =
          ⟨suffix α k, (List.range (α.tail.length - k)).map (fun j => suffix α (k + (j + 1)))⟩ := by
        refine (canonMap _ (fun j => suffix (suffix α k) j)).trans ?_
        rw [length_suffix]
        simp only [suffix_suffix, Nat.add_zero]
      have r1 : NEList.map (fun j : Fin (α.tail.length + 1) => suffix α j.val)
            (suffix (canon α.tail.length) k) =
          ⟨suffix α k, (List.range (α.tail.length - k)).map (fun i => suffix α (k + 1 + i))⟩ := by
        have : NEList.map (fun j : Fin (α.tail.length + 1) => suffix α j.val)
            (suffix (canon α.tail.length) k) =
            NEList.map (suffix α) (suffix (NEList.map Fin.val (canon α.tail.length)) k) := by
          rw [suffix_map, NE_map_map]
          rfl
        rw [this, val_canon, suffix_iv k 0 _ hk, Nat.zero_add]
        simp only [iv, NEList.map, List.map_map]
        rfl
      rw [r1, r2]
      refine congrArg (NEList.mk (suffix α k)) ?_
      apply List.map_congr_left
      intro i _
      rw [show k + 1 + i = k + (i + 1) by omega]
    refine ((canonMap _ (fun k => NEList.map (fun j : Fin (α.tail.length + 1) =>
            NEList.map id (suffix α j.val))
            (suffix (canon α.tail.length) k))).trans ?_).trans
      (canonMap _ (fun k => NEList.map (fun j : Fin ((suffix α k).tail.length + 1) =>
            NEList.map id (suffix (suffix α k) j.val)) (canon (suffix α k).tail.length))).symm
    rw [hLc]
    refine congrArg₂ NEList.mk (hg 0 (Nat.zero_le _)) ?_
    apply List.map_congr_left
    intro k hk
    exact hg (k + 1) (by rw [List.mem_range] at hk; omega)

/-- Head/tail view of a nonempty list. -/
def tl {A : Type} (xs : NEList A) : List A := xs.head :: xs.tail

theorem tl_inj {A : Type} {xs ys : NEList A} (h : tl xs = tl ys) : xs = ys := by
  rcases xs with ⟨a, s⟩
  rcases ys with ⟨b, t⟩
  simp only [tl, List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem tl_map {A B : Type} (f : A → B) (xs : NEList A) : tl (NEList.map f xs) = (tl xs).map f :=
  rfl

theorem tl_join {A : Type} (xss : NEList (NEList A)) : tl (NEList.join xss) = (tl xss).flatMap tl := by
  rcases xss with ⟨⟨h, t⟩, r⟩
  show h :: (t ++ r.flatMap (fun xs => xs.head :: xs.tail)) = (⟨h, t⟩ :: r).flatMap tl
  rw [List.flatMap_cons]
  rfl

theorem flatMap_single {A : Type} (l : List A) : l.flatMap (fun a => [a]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

def neMonad : SetMonad neListFunctor where
  eta := NEList.singleton
  mu := NEList.join
  eta_nat _ _ := rfl
  mu_nat {X Y} f (xss : NEList (NEList X)) := by
    apply tl_inj
    show tl (NEList.map f (NEList.join xss)) = tl (NEList.join (NEList.map (NEList.map f) xss))
    rw [tl_map, tl_join, tl_join, tl_map, List.map_flatMap, List.flatMap_map]
    rfl
  left_unit {X} (x : NEList X) := by
    apply tl_inj
    show tl (NEList.join (NEList.singleton x)) = tl x
    rw [tl_join]
    show [x].flatMap tl = tl x
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  right_unit {X} (x : NEList X) := by
    apply tl_inj
    show tl (NEList.join (NEList.map NEList.singleton x)) = tl x
    rw [tl_join, tl_map, List.flatMap_map]
    exact flatMap_single _
  assoc {X} (xxx : NEList (NEList (NEList X))) := by
    apply tl_inj
    show tl (NEList.join (NEList.join xxx)) = tl (NEList.join (NEList.map NEList.join xxx))
    rw [tl_join, tl_join, tl_join, tl_map, List.flatMap_assoc, List.flatMap_map]
    congr 1

theorem tails_nil {A : Type} (h : A) : NEList.tails (⟨h, []⟩ : NEList A) = ⟨⟨h, []⟩, []⟩ := by
  simp [NEList.tails]

theorem tails_cons {A : Type} (h a : A) (t : List A) :
    NEList.tails (⟨h, a :: t⟩ : NEList A) =
      ⟨⟨h, a :: t⟩, (NEList.tails ⟨a, t⟩).head :: (NEList.tails ⟨a, t⟩).tail⟩ := by
  simp [NEList.tails]

theorem tails_map {A B : Type} (f : A → B) : ∀ (t : List A) (h : A),
    NEList.tails (NEList.map f ⟨h, t⟩) = NEList.map (NEList.map f) (NEList.tails ⟨h, t⟩)
  | [], h => by
      show NEList.tails ⟨f h, []⟩ = _
      rw [tails_nil, tails_nil]
      rfl
  | a :: t, h => by
      have ih : NEList.tails ⟨f a, t.map f⟩ = NEList.map (NEList.map f) (NEList.tails ⟨a, t⟩) :=
        tails_map f t a
      show NEList.tails ⟨f h, f a :: t.map f⟩ = NEList.map (NEList.map f) (NEList.tails ⟨h, a :: t⟩)
      rw [tails_cons, tails_cons, ih]
      rfl

theorem map_head_tails {A : Type} : ∀ (t : List A) (h : A),
    NEList.map NEList.head (NEList.tails ⟨h, t⟩) = ⟨h, t⟩
  | [], h => by rw [tails_nil]; rfl
  | a :: t, h => by
      rw [tails_cons]
      have ih := map_head_tails t a
      show (⟨h, (NEList.map NEList.head (NEList.tails ⟨a, t⟩)).head ::
        (NEList.map NEList.head (NEList.tails ⟨a, t⟩)).tail⟩ : NEList A) = ⟨h, a :: t⟩
      rw [ih]

theorem head_tails {A : Type} (x : NEList A) : (NEList.tails x).head = x := by
  rcases x with ⟨h, t⟩
  cases t with
  | nil => rw [tails_nil]
  | cons a t => rw [tails_cons]

theorem tails_tails {A : Type} : ∀ (t : List A) (h : A),
    NEList.tails (NEList.tails ⟨h, t⟩) = NEList.map NEList.tails (NEList.tails ⟨h, t⟩)
  | [], h => by
      rw [tails_nil, tails_nil]
      show _ = (⟨NEList.tails ⟨h, []⟩, []⟩ : NEList _)
      rw [tails_nil]
  | a :: t, h => by
      have ih := tails_tails t a
      calc NEList.tails (NEList.tails ⟨h, a :: t⟩)
          = NEList.tails ⟨⟨h, a :: t⟩, (NEList.tails ⟨a, t⟩).head :: (NEList.tails ⟨a, t⟩).tail⟩ := by
            rw [tails_cons]
        _ = ⟨⟨⟨h, a :: t⟩, (NEList.tails ⟨a, t⟩).head :: (NEList.tails ⟨a, t⟩).tail⟩,
              (NEList.tails (NEList.tails ⟨a, t⟩)).head ::
                (NEList.tails (NEList.tails ⟨a, t⟩)).tail⟩ := by
            rw [tails_cons]
        _ = ⟨NEList.tails ⟨h, a :: t⟩,
              (NEList.map NEList.tails (NEList.tails ⟨a, t⟩)).head ::
                (NEList.map NEList.tails (NEList.tails ⟨a, t⟩)).tail⟩ := by
            rw [ih, tails_cons]
        _ = NEList.map NEList.tails
              ⟨⟨h, a :: t⟩, (NEList.tails ⟨a, t⟩).head :: (NEList.tails ⟨a, t⟩).tail⟩ := rfl
        _ = NEList.map NEList.tails (NEList.tails ⟨h, a :: t⟩) := by rw [tails_cons]

def neComonad : SetComonad neListFunctor where
  eps := NEList.head
  delta := NEList.tails
  eps_nat _ _ := rfl
  delta_nat {X Y} f (x : NEList X) := by
    rcases x with ⟨h, t⟩
    exact tails_map f t h
  left_counit {X} (x : NEList X) := head_tails x
  right_counit {X} (x : NEList X) := by
    rcases x with ⟨h, t⟩
    exact map_head_tails t h
  coassoc {X} (x : NEList X) := by
    rcases x with ⟨h, t⟩
    exact tails_tails t h

theorem tails_append {A : Type} (ys : NEList A) : ∀ (t : List A) (h : A),
    NEList.tails (NEList.append ⟨h, t⟩ ys) =
      NEList.append (NEList.map (fun u => NEList.append u ys) (NEList.tails ⟨h, t⟩))
        (NEList.tails ys)
  | [], h => by
      rcases ys with ⟨y, yt⟩
      calc NEList.tails (NEList.append ⟨h, []⟩ ⟨y, yt⟩) = NEList.tails ⟨h, y :: yt⟩ := rfl
        _ = ⟨⟨h, y :: yt⟩, (NEList.tails ⟨y, yt⟩).head :: (NEList.tails ⟨y, yt⟩).tail⟩ :=
            tails_cons _ _ _
        _ = _ := by rw [tails_nil]; rfl
  | a :: t, h => by
      have ih := tails_append ys t a
      calc NEList.tails (NEList.append ⟨h, a :: t⟩ ys)
          = NEList.tails ⟨h, a :: (t ++ ys.head :: ys.tail)⟩ := rfl
        _ = ⟨⟨h, a :: (t ++ ys.head :: ys.tail)⟩,
              (NEList.tails ⟨a, t ++ ys.head :: ys.tail⟩).head ::
                (NEList.tails ⟨a, t ++ ys.head :: ys.tail⟩).tail⟩ := tails_cons _ _ _
        _ = ⟨⟨h, a :: (t ++ ys.head :: ys.tail)⟩,
              (NEList.append (NEList.map (fun u => NEList.append u ys) (NEList.tails ⟨a, t⟩))
                (NEList.tails ys)).head ::
              (NEList.append (NEList.map (fun u => NEList.append u ys) (NEList.tails ⟨a, t⟩))
                (NEList.tails ys)).tail⟩ := by
            rw [← ih]
            rfl
        _ = _ := by rw [tails_cons]; rfl

end OMA.P295674

open OMA.S_mo_295674 OMA.P295674 in
/-- Every part is constructed explicitly: comonads on `Set` force `T ∅ = ∅`; counits of a coend
correspond to natural index selections; a Lawvere comonad theory induces a comonad on the coend
by transporting its laws along `coendMap`; and the head/tails theory on `NEList (Fin n)` is
verified by identifying the coend with `NEList` and computing with suffixes. -/
theorem OMA.solution : type_of% @OMA.S_mo_295674.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro F ⟨C⟩
    exact ⟨fun x => PEmpty.elim (C.eps x)⟩
  · exact ⟨fun C => PEmpty.elim (C.eps (X := PEmpty) ([] : List PEmpty))⟩
  · intro L
    refine ⟨⟨counitEquiv L⟩, ?_⟩
    rintro ⟨c⟩
    exact ⟨fun α => PEmpty.elim (c.app (X := PEmpty) (Quot.mk _ ⟨0, α, Fin.elim0⟩))⟩
  · intro L T
    exact ⟨theoryComonad L T⟩
  · refine ⟨⟨semigroupTheory⟩, fun X => ⟨neEquiv X⟩, ⟨neMonad⟩, ⟨neComonad⟩,
      fun _ => rfl, ?_, fun _ => rfl, ?_⟩
    · intro X x
      exact tails_nil x
    · intro X xs ys
      rcases xs with ⟨h, t⟩
      exact tails_append ys t h
