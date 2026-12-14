import OMAStatements.S_mo_313465
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring

namespace OMA.S_mo_313465

noncomputable section

abbrev q0 {G : Type} (S : Finset G) (w : List G) :=
  ∀ t ∈ w, t ∈ S

theorem q1 {G : Type} {S : Finset G} {u v : List G}
    (hu : q0 S u) (hv : q0 S v) : q0 S (u ++ v) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hu t) (hv t)

def q2 {G : Type} [Group G] (S : Finset G)
    (hS : ∀ {g}, g ∈ S → g⁻¹ ∈ S) : Subgroup G where
  carrier := { g | ∃ w, q0 S w ∧ w.prod = g }
  one_mem' := ⟨[], by simp [q0], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, q1 hu hv, List.prod_append⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(u.map Inv.inv).reverse, ?_, ?_⟩
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact hS (hu v hv)
    · exact (List.prod_inv_reverse u).symm

theorem q3 {G : Type} [Group G] (S : Finset G)
    (hS : ∀ {g}, g ∈ S → g⁻¹ ∈ S) {g : G} (hg : g ∈ S) :
    g ∈ q2 S hS :=
  ⟨[g], by simpa [q0], by simp⟩

theorem q4 {G : MarkedGroup} {r s : ℕ} {x y : G.carrier}
    (hrs : r ≤ s) (h : G.near r x y) : G.near s x y := by
  obtain ⟨w, hw, hr, he⟩ := h
  exact ⟨w, hw, hr.trans hrs, he⟩

theorem q5 (G : MarkedGroup) (x : G.carrier) : G.near 0 x x :=
  ⟨[], by simp, by simp, by simp⟩

theorem q6 {G : MarkedGroup} {r s : ℕ} {x y z : G.carrier}
    (h : G.near r x y) (k : G.near s y z) : G.near (r + s) x z := by
  obtain ⟨u, hu, hr, rfl⟩ := h
  obtain ⟨v, hv, hs, he⟩ := k
  exact ⟨u ++ v, q1 hu hv, by simpa using Nat.add_le_add hr hs,
    by simpa [List.prod_append, mul_assoc] using he⟩

theorem q7 {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : G.near r y x := by
  obtain ⟨w, hw, hr, rfl⟩ := h
  refine ⟨(w.map Inv.inv).reverse, ?_, by simpa using hr, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact G.symmetric (hw v hv)
  · rw [← List.prod_inv_reverse]
    simp

theorem q8 {G : MarkedGroup} (x : G.carrier) {s : G.carrier}
    (hs : s ∈ G.generators) : G.near 1 x (x * s) :=
  ⟨[s], by simpa [q0], by simp, by simp⟩

theorem q9 {G H : MarkedGroup} (f : G.carrier → H.carrier) (k : ℕ)
    (step : ∀ x s, s ∈ G.generators → H.near k (f x) (f (x * s)))
    {r x y} (h : G.near r x y) : H.near (k * r) (f x) (f y) := by
  obtain ⟨w, hw, hr, rfl⟩ := h
  apply q4 (Nat.mul_le_mul_left k hr)
  clear hr r
  induction w generalizing x with
  | nil => simpa using q5 H (f x)
  | cons s w ih =>
    have hs := step x s (hw s (by simp))
    have ht := ih (x := x * s) (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    simpa [List.prod_cons, mul_assoc, Nat.mul_succ, Nat.add_comm] using q6 hs ht

def q10 (A : Type) [AddCommGroup A] :
    Multiplicative ℤ →* MulAut (Multiplicative (ℤ →₀ A)) where
  toFun z :=
    { toFun := fun a => Multiplicative.ofAdd (Finsupp.domCongr (Equiv.addLeft z.toAdd) a.toAdd)
      invFun := fun a =>
        Multiplicative.ofAdd ((Finsupp.domCongr (Equiv.addLeft z.toAdd)).symm a.toAdd)
      left_inv := fun a => (Finsupp.domCongr (Equiv.addLeft z.toAdd)).left_inv a.toAdd
      right_inv := fun a => (Finsupp.domCongr (Equiv.addLeft z.toAdd)).right_inv a.toAdd
      map_mul' := fun a b =>
        (Finsupp.domCongr (Equiv.addLeft z.toAdd)).map_add a.toAdd b.toAdd }
  map_one' := by
    ext a i
    simp [Finsupp.domCongr, Finsupp.equivMapDomain_apply, Equiv.addLeft]
  map_mul' z t := by
    ext a i
    simp [Finsupp.domCongr, Finsupp.equivMapDomain_apply, Equiv.addLeft,
      add_assoc, add_comm]

abbrev q11 (A : Type) [AddCommGroup A] :=
  SemidirectProduct (Multiplicative (ℤ →₀ A)) (Multiplicative ℤ) (q10 A)

def q12 {A : Type} [AddCommGroup A] (x : q11 A) : ℤ := x.right.toAdd

def q13 {A : Type} [AddCommGroup A] (x : q11 A) : ℤ →₀ A := x.left.toAdd

def q14 {A : Type} [AddCommGroup A] (i : ℤ) : q11 A :=
  SemidirectProduct.inr (Multiplicative.ofAdd i)

def q15 {A : Type} [AddCommGroup A] (i : ℤ) (a : A) : q11 A :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i a))

theorem q16 {A : Type} [AddCommGroup A] (z i : ℤ) (a : A) :
    q10 A (Multiplicative.ofAdd z) (Multiplicative.ofAdd (Finsupp.single i a)) =
      Multiplicative.ofAdd (Finsupp.single (z + i) a) := by
  exact Finsupp.equivMapDomain_single _ _ _

theorem q17 {A : Type} [AddCommGroup A] (i : ℤ) :
    (q14 i : q11 A)⁻¹ = q14 (-i) :=
  ((SemidirectProduct.inr : Multiplicative ℤ →* q11 A).map_inv
    (Multiplicative.ofAdd i)).symm

theorem q18 {A : Type} [AddCommGroup A] (x : q11 A) (i : ℤ) :
    q12 (x * q14 i) = q12 x + i := rfl

theorem q19 {A : Type} [AddCommGroup A] (x : q11 A) (i : ℤ) :
    q13 (x * q14 i) = q13 x := by
  change q13 x + Multiplicative.toAdd (q10 A x.right 1) = q13 x
  rw [map_one]
  exact add_zero _

theorem q20 {A : Type} [AddCommGroup A] (x : q11 A) (a : A) :
    q12 (x * q15 0 a) = q12 x := add_zero _

theorem q21 {A : Type} [AddCommGroup A] (x : q11 A) (a : A) :
    q13 (x * q15 0 a) = q13 x + Finsupp.single (q12 x) a := by
  change q13 x + Multiplicative.toAdd (q10 A x.right
    (Multiplicative.ofAdd (Finsupp.single 0 a))) = _
  rw [show x.right = Multiplicative.ofAdd (q12 x) from rfl, q16, add_zero]
  rfl

theorem q22 {A : Type} [AddCommGroup A] (i : ℤ) (a : A) :
    (q15 i a)⁻¹ = q15 i (-a) := by
  unfold q15
  rw [← map_inv]
  congr 1
  change -Finsupp.single i a = Finsupp.single i (-a)
  simp

theorem q23 {A : Type} [AddCommGroup A] (i : ℤ) (a : A) :
    q15 i a = q14 i * q15 0 a * (q14 i)⁻¹ := by
  unfold q14 q15
  rw [← map_inv, ← SemidirectProduct.inl_aut, q16, add_zero]

theorem q24 {A : Type} [AddCommGroup A] {x y : q11 A}
    (hl : q13 x = q13 y) (hc : q12 x = q12 y) : x = y :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd hl) (congrArg Multiplicative.ofAdd hc)

def q25 {A : Type} [AddCommGroup A] (B : Finset A) : Finset (q11 A) := by
  classical
  exact {q14 1, q14 (-1)} ∪ B.image (q15 0)

theorem q26 {A : Type} [AddCommGroup A] {B : Finset A}
    {s : q11 A} (h : s ∈ q25 B) :
    s = q14 1 ∨ s = q14 (-1) ∨ ∃ a ∈ B, s = q15 0 a := by
  simpa [q25, eq_comm, or_assoc] using h

theorem q27 {A : Type} [AddCommGroup A] (B : Finset A) :
    q14 1 ∈ q25 B := by simp [q25]

theorem q28 {A : Type} [AddCommGroup A] (B : Finset A) :
    q14 (-1) ∈ q25 B := by simp [q25]

theorem q29 {A : Type} [AddCommGroup A] {B : Finset A} {a : A}
    (h : a ∈ B) : q15 0 a ∈ q25 B := by
  classical
  unfold q25
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem q30 {A : Type} [AddCommGroup A] {B : Finset A}
    (hB : ∀ a ∈ B, -a ∈ B) {s : q11 A} (hs : s ∈ q25 B) :
    s⁻¹ ∈ q25 B := by
  rcases q26 hs with rfl | rfl | ⟨a, ha, rfl⟩
  · rw [q17]
    exact q28 B
  · rw [q17, neg_neg]
    exact q27 B
  · rw [q22]
    exact q29 (hB a ha)

theorem q31 {A : Type} [AddCommGroup A]
    (K : Subgroup (q11 A)) (h : q14 1 ∈ K) (i : ℤ) : q14 i ∈ K := by
  have e : (q14 i : q11 A) = q14 1 ^ i := by
    simpa [q14, ← map_zpow] using
      congrArg (SemidirectProduct.inr : Multiplicative ℤ →* q11 A)
        (show Multiplicative.ofAdd i = (Multiplicative.ofAdd (1 : ℤ)) ^ i by
          change i = i * 1
          simp)
  rw [e]
  exact K.zpow_mem h i

theorem q32 {A : Type} [AddCommGroup A]
    (K : Subgroup (q11 A)) (ht : q14 1 ∈ K)
    (hl : ∀ a, q15 0 a ∈ K) (x : q11 A) : x ∈ K := by
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  apply K.mul_mem _ (q31 K ht (q12 x))
  change SemidirectProduct.inl (Multiplicative.ofAdd (q13 x)) ∈ K
  induction q13 x using Finsupp.induction with
  | zero => simp
  | single_add i a f _ _ ih =>
    change SemidirectProduct.inl
      (Multiplicative.ofAdd (Finsupp.single i a) * Multiplicative.ofAdd f) ∈ K
    rw [map_mul]
    apply K.mul_mem _ ih
    change q15 i a ∈ K
    rw [q23]
    exact K.mul_mem (K.mul_mem (q31 K ht i) (hl a))
      (K.inv_mem (q31 K ht i))

abbrev q33 {A : Type} [AddCommGroup A] (B : Finset A)
    (hB : ∀ a ∈ B, -a ∈ B)
    (hgen : ∀ K : Subgroup (q11 A), (∀ a ∈ B, q15 0 a ∈ K) → ∀ a, q15 0 a ∈ K) :
    MarkedGroup where
  carrier := q11 A
  group := inferInstance
  generators := q25 B
  symmetric := q30 hB
  generates x :=
    q32 (q2 _ (q30 hB))
      (q3 _ _ (q27 B))
      (hgen _ (fun _ ha => q3 _ _ (q29 ha))) x

abbrev q34 (p : ℕ) [NeZero p] : MarkedGroup :=
  q33 (A := ZMod p) Finset.univ (by simp) (fun _ h a => h a (Finset.mem_univ _))

abbrev q35 : MarkedGroup :=
  q33 (A := ℤ) {1, -1} (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp)
    (by
      intro K h a
      have e : (q15 0 a : q11 ℤ) = q15 0 1 ^ a := by
        rw [q15, q15, ← map_zpow]
        congr 1
        change Finsupp.single 0 a = a • Finsupp.single (M := ℤ) 0 1
        simp [Finsupp.smul_single]
      rw [e]
      exact K.zpow_mem (h 1 (by simp)) a)

def q36 (G H : MarkedGroup) : Finset (G.carrier × H.carrier) := by
  classical
  exact G.generators.image (fun g => (g, 1)) ∪ H.generators.image (fun h => (1, h))

theorem q37 (G H : MarkedGroup) {g : G.carrier}
    (hg : g ∈ G.generators) : (g, 1) ∈ q36 G H := by
  simp [q36, hg]

theorem q38 (G H : MarkedGroup) {h : H.carrier}
    (hh : h ∈ H.generators) : (1, h) ∈ q36 G H := by
  simp [q36, hh]

theorem q39 {G H : MarkedGroup} {s : G.carrier × H.carrier}
    (hs : s ∈ q36 G H) :
    (∃ g ∈ G.generators, (g, 1) = s) ∨ (∃ h ∈ H.generators, (1, h) = s) := by
  classical
  simpa [q36] using hs

abbrev q40 (G H : MarkedGroup) : MarkedGroup where
  carrier := G.carrier × H.carrier
  group := inferInstance
  generators := q36 G H
  symmetric := by
    intro s hs
    rcases q39 hs with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
    · simpa using q37 G H (G.symmetric hg)
    · simpa using q38 G H (H.symmetric hh)
  generates := by
    rintro ⟨g, h⟩
    obtain ⟨u, hu, rfl⟩ := G.generates g
    obtain ⟨v, hv, rfl⟩ := H.generates h
    let L := (MonoidHom.inl G.carrier H.carrier)
    let R := (MonoidHom.inr G.carrier H.carrier)
    refine ⟨u.map L ++ v.map R, q1 ?_ ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact q37 G H (hu t ht)
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact q38 G H (hv t ht)
    · rw [List.prod_append, ← L.map_list_prod, ← R.map_list_prod]
      simp [L, R]

theorem q41 (G H : MarkedGroup) {r x y} (h : G.near r x y)
    (z : H.carrier) : (q40 G H).near r (x, z) (y, z) := by
  obtain ⟨w, hw, hl, he⟩ := h
  let L := MonoidHom.inl G.carrier H.carrier
  refine ⟨w.map L, ?_, by simpa only [List.length_map] using hl, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact q37 G H (hw t ht)
  · change (x, z) * (List.map L w).prod = (y, z)
    rw [← L.map_list_prod]
    simp [L, he]

def q42 (a : Bool × Bool) : FreeGroup Bool := FreeGroup.mk [a]

def q43 : Finset (FreeGroup Bool) :=
  Finset.univ.image q42

theorem q44 (a : Bool × Bool) : q42 a ∈ q43 := by
  classical
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

theorem q45 (a : Bool × Bool) :
    (q42 a)⁻¹ = q42 (a.1, !a.2) := by
  rcases a with ⟨i, s⟩
  simp [q42, FreeGroup.inv_mk, FreeGroup.invRev]

abbrev q46 : MarkedGroup where
  carrier := FreeGroup Bool
  group := inferInstance
  generators := q43
  symmetric := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    rw [q45]
    exact q44 _
  generates := by
    rintro ⟨w⟩
    refine ⟨w.map q42, ?_, ?_⟩
    · intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
      exact q44 a
    · change (List.map q42 w).prod = FreeGroup.mk w
      induction w with
      | nil => rfl
      | cons a w ih => simp [q42, ih, FreeGroup.mul_mk]

abbrev q47 : MarkedGroup := q40 q35 q46

def q48 (w : List (Bool × Bool)) : Bool :=
  match w with
  | [] => false
  | a :: _ => !a.1

theorem q49 {w : List (Bool × Bool)} (hw : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced ((q48 w, true) :: w) := by
  cases w with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons a w =>
    rw [FreeGroup.isReduced_cons_cons]
    exact ⟨by simp [q48], hw⟩

def q50 (b : Bool) (x : FreeGroup Bool) : FreeGroup Bool :=
  (FreeGroup.mk ((b, true) :: (q48 x⁻¹.toWord, true) :: x⁻¹.toWord))⁻¹

theorem q51 :
    Function.Injective (fun a : Bool × FreeGroup Bool => q50 a.1 a.2) := by
  rintro ⟨b, x⟩ ⟨c, y⟩ h
  have decode (d : Bool) (z : FreeGroup Bool) :
      (q50 d z)⁻¹.toWord = (d, true) :: (q48 z⁻¹.toWord, true) :: z⁻¹.toWord := by
    rw [q50, inv_inv, FreeGroup.toWord_mk]
    apply FreeGroup.IsReduced.reduce_eq
    exact FreeGroup.isReduced_cons_cons.2
      ⟨fun _ => rfl, q49 FreeGroup.isReduced_toWord⟩
  have h' := congrArg (fun z : FreeGroup Bool => z⁻¹.toWord) h
  simp only [decode, List.cons.injEq, Prod.mk.injEq] at h'
  exact Prod.ext h'.1.1 (inv_injective (FreeGroup.toWord_injective h'.2.2))

theorem q52 (b : Bool) (x : FreeGroup Bool) :
    q50 b x =
      x * (q42 (q48 x⁻¹.toWord, true))⁻¹ * (q42 (b, true))⁻¹ := by
  unfold q50 q42
  rw [show (b, true) :: (q48 x⁻¹.toWord, true) :: x⁻¹.toWord =
    [(b, true)] ++ ([(q48 x⁻¹.toWord, true)] ++ x⁻¹.toWord) from rfl]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_inv_rev, mul_inv_rev, inv_inv]

def q53 (b : Bool) (x : q47.carrier) : q47.carrier :=
  (x.1, q50 b x.2)

theorem q54 :
    Function.Injective (fun a : Bool × q47.carrier => q53 a.1 a.2) := by
  rintro ⟨b, x, u⟩ ⟨c, y, v⟩ h
  have h' : (b, u) = (c, v) := q51 (congrArg Prod.snd h)
  have hb : b = c := congrArg Prod.fst h'
  have hv : u = v := congrArg Prod.snd h'
  have hx : x = y := congrArg Prod.fst h
  exact Prod.ext hb (Prod.ext hx hv)

theorem q55 (b : Bool) (x : q47.carrier) : q47.near 2 x (q53 b x) := by
  let s₁ : q47.carrier := (1, (q42 (q48 x.2⁻¹.toWord, true))⁻¹)
  let s₂ : q47.carrier := (1, (q42 (b, true))⁻¹)
  have hs₁ : s₁ ∈ q47.generators :=
    q38 _ _ (q46.symmetric (q44 _))
  have hs₂ : s₂ ∈ q47.generators :=
    q38 _ _ (q46.symmetric (q44 _))
  have h := q6 (q8 x hs₁) (q8 (x * s₁) hs₂)
  have he : x * s₁ * s₂ = q53 b x := by
    apply Prod.ext
    · change x.1 * 1 * 1 = x.1
      simp
    · exact (q52 b x.2).symm
  exact he ▸ h

def q56 : (n : ℕ) → (Fin n → Bool) → q47.carrier → q47.carrier
  | 0, _, x => x
  | n + 1, word, x => q53 (word 0) (q56 n (Fin.tail word) x)

theorem q57 (n : ℕ) :
    Function.Injective (fun a : (Fin n → Bool) × q47.carrier => q56 n a.1 a.2) := by
  induction n with
  | zero =>
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) h
  | succ n ih =>
    intro a b h
    have e : (a.1 0, q56 n (Fin.tail a.1) a.2) =
        (b.1 0, q56 n (Fin.tail b.1) b.2) := q54 h
    have e' : (Fin.tail a.1, a.2) = (Fin.tail b.1, b.2) := ih (congrArg Prod.snd e)
    have he : a.2 = b.2 := congrArg (fun q : (Fin n → Bool) × q47.carrier => q.2) e'
    refine Prod.ext (funext fun i => ?_) he
    exact Fin.cases (congrArg Prod.fst e)
      (fun j => congrFun (congrArg Prod.fst e') j) i

theorem q58 (n : ℕ) (w : Fin n → Bool) (x : q47.carrier) :
    q47.near (2 * n) x (q56 n w x) := by
  induction n with
  | zero => exact q5 q47 x
  | succ n ih =>
    simpa [q56, Nat.mul_succ] using
      q6 (ih (Fin.tail w)) (q55 (w 0) (q56 n (Fin.tail w) x))

def q59 {A : Type} [AddCommGroup A] (a : ℤ →₀ A) (i : ℤ) : q11 A :=
  ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd i⟩

theorem q60 {G : MarkedGroup} {s : G.carrier} (hs : s ∈ G.generators)
    (n : ℕ) (x : G.carrier) : G.near n x (x * s ^ n) := by
  refine ⟨List.replicate n s, ?_, by simp, by simp⟩
  intro t ht
  obtain rfl := (List.mem_replicate.mp ht).2
  exact hs

theorem q61 {G : MarkedGroup} {s : G.carrier} (hs : s ∈ G.generators)
    (n : ℤ) (x : G.carrier) : G.near n.natAbs x (x * s ^ n) := by
  cases n with
  | ofNat n => simpa using q60 hs n x
  | negSucc n => simpa [zpow_negSucc, inv_pow] using q60 (G.symmetric hs) (n + 1) x

theorem q62 (a : ℤ) :
    q15 0 (1 : ℤ) ^ a = q15 0 a := by
  rw [q15, q15, ← map_zpow]
  congr 1
  change a • Finsupp.single (M := ℤ) 0 1 = Finsupp.single 0 a
  simp [Finsupp.smul_single]

def q63 (p : ℕ) (a : ℤ →₀ ZMod p) : ℤ →₀ ℤ :=
  a.mapRange (fun t => (t.val : ℤ)) (by simp)

def q64 (p : ℕ) (a : ℤ →₀ ℤ) : ℤ →₀ ZMod p :=
  a.mapRange (fun t : ℤ => (t : ZMod p)) (by simp)

def q65 (p : ℕ) (x : q11 (ZMod p)) : q11 ℤ :=
  q59 (q63 p (q13 x)) (q12 x)

def q66 (p : ℕ) (x : q11 ℤ) : q11 (ZMod p) :=
  q59 (q64 p (q13 x)) (q12 x)

theorem q67 (p : ℕ) [NeZero p] (x : q11 (ZMod p)) :
    q66 p (q65 p x) = x := by
  refine q24 ?_ (show q12 (q66 p (q65 p x)) = q12 x from rfl)
  ext i
  change (q64 p (q63 p (q13 x))) i = q13 x i
  simp [q64, q63]

theorem q68 (p : ℕ) (x : q11 (ZMod p)) (d : ℤ) :
    q65 p (x * q14 d) = q65 p x * q14 d := by
  apply q24
  · rw [q19]
    change q63 p (q13 (x * q14 d)) = q63 p (q13 x)
    rw [q19]
  · exact q18 x d

theorem q69 (p : ℕ) [NeZero p] (x : q11 (ZMod p)) (a : ZMod p) :
    ∃ d : ℤ, d.natAbs ≤ p ∧ q65 p (x * q15 0 a) = q65 p x * q15 0 d := by
  let d : ℤ := ↑((q13 x (q12 x) + a).val) - ↑((q13 x (q12 x)).val)
  refine ⟨d, ?_, q24 ?_ ?_⟩
  · have h₁ := ZMod.val_lt (q13 x (q12 x) + a)
    have h₂ := ZMod.val_lt (q13 x (q12 x))
    dsimp [d]
    omega
  · rw [q21]
    change q63 p (q13 (x * q15 0 a)) =
      q63 p (q13 x) + Finsupp.single (q12 x) d
    rw [q21]
    ext i
    by_cases h : i = q12 x
    · subst i
      simp [q63, d]
    · simp [q63, Finsupp.single_eq_of_ne h]
  · rw [q20]
    exact q20 x a

theorem q70 (p : ℕ) (x : q11 ℤ) (d : ℤ) :
    q66 p (x * q14 d) = q66 p x * q14 d := by
  apply q24
  · rw [q19]
    change q64 p (q13 (x * q14 d)) = q64 p (q13 x)
    rw [q19]
  · exact q18 x d

theorem q71 (p : ℕ) (x : q11 ℤ) (a : ℤ) :
    q66 p (x * q15 0 a) = q66 p x * q15 0 (a : ZMod p) := by
  apply q24
  · rw [q21]
    change q64 p (q13 (x * q15 0 a)) =
      q64 p (q13 x) + Finsupp.single (q12 x) (a : ZMod p)
    rw [q21]
    ext i
    by_cases h : i = q12 x
    · subst i
      simp [q64, Int.cast_add]
    · simp [q64, Finsupp.single_eq_of_ne h]
  · rw [q20]
    exact q20 x a

theorem q72 (p : ℕ) [NeZero p] (x s : q11 (ZMod p))
    (hs : s ∈ (q34 p).generators) :
    q35.near p (q65 p x) (q65 p (x * s)) := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  rcases q26 hs with rfl | rfl | ⟨a, _, rfl⟩
  · rw [q68]
    exact q4 hp (q8 _ (q27 _))
  · rw [q68]
    exact q4 hp (q8 _ (q28 _))
  · obtain ⟨d, hd, he⟩ := q69 p x a
    rw [he, ← q62]
    exact q4 hd (q61 (G := q35) (q29 (by simp)) d _)

theorem q73 (p : ℕ) [NeZero p] (x s : q11 ℤ)
    (hs : s ∈ q35.generators) :
    (q34 p).near 1 (q66 p x) (q66 p (x * s)) := by
  rcases q26 hs with rfl | rfl | ⟨a, _, rfl⟩
  · rw [q70]
    exact q8 _ (q27 _)
  · rw [q70]
    exact q8 _ (q28 _)
  · rw [q71]
    exact q8 _ (q29 (Finset.mem_univ _))

theorem q74 (p : ℕ) [NeZero p] :
    ∃ f : (q34 p).carrier → q47.carrier,
      QuasiEmbedding (q34 p).near q47.near f := by
  let f : (q34 p).carrier → q47.carrier := fun x => (q65 p x, 1)
  let g : q47.carrier → (q34 p).carrier := fun x => q66 p x.1
  refine ⟨f, ⟨p, 0, ?_⟩, 1, 0, ?_⟩
  · intro r x y h
    simpa only [Nat.add_zero, q47, f] using
      q41 q35 q46
        (q9 (G := q34 p) (H := q35)
          (q65 p) p (q72 p) h) 1
  · intro r x y h
    have step (z s : q47.carrier) (hs : s ∈ q47.generators) :
        (q34 p).near 1 (g z) (g (z * s)) := by
      rcases q39 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact q73 p _ _ ht
      · have he : g (z * (1, t)) = g z := by
          change q66 p (z.1 * 1) = q66 p z.1
          rw [mul_one]
        rw [he]
        exact q4 (Nat.zero_le _) (q5 (q34 p) (g z))
    have ex : g (f x) = x := q67 p x
    have ey : g (f y) = y := q67 p y
    have hr := q9 g 1 step h
    rw [ex, ey, Nat.one_mul] at hr
    simpa only [Nat.one_mul, Nat.add_zero] using hr

abbrev q75 (G : MarkedGroup) (r : ℕ) := {x : G.carrier // G.near r 1 x}

def q76 {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : q75 G r := by
  refine ⟨x⁻¹ * y, ?_⟩
  obtain ⟨w, hw, hr, rfl⟩ := h
  exact ⟨w, hw, hr, by simp⟩

theorem q77 {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : x * (q76 h).val = y := by
  simp [q76]

instance q78 (G : MarkedGroup) (r : ℕ) : Finite (q75 G r) := by
  let W := {w : List (↥G.generators) // w.length ≤ r}
  have : Finite W := (List.finite_length_le (↥G.generators) r).to_subtype
  let value : W → q75 G r := fun w =>
    ⟨(w.val.map Subtype.val).prod, ⟨w.val.map Subtype.val, by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      exact u.property, by simpa using w.property, by simp⟩⟩
  refine Finite.of_surjective value ?_
  intro x
  obtain ⟨w, hw, hr, he⟩ := x.property
  let u := w.attach.map (fun t : {g // g ∈ w} => ⟨t.val, hw t.val t.property⟩ :
    {g // g ∈ w} → ↥G.generators)
  have hmap : u.map Subtype.val = w := by simp [u, List.map_map]
  refine ⟨⟨u, by simpa [← hmap] using hr⟩, Subtype.ext ?_⟩
  simpa [value, hmap] using he

abbrev q79 (n : ℕ) := ↥(Finset.Icc (-(n : ℤ)) (n : ℤ))

theorem q80 (n : ℕ) : Nat.card (q79 n) = 2 * n + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  omega

abbrev q81 (n : ℕ) (i : ℤ) : Prop := i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem q82 (n : ℕ) (i : ℤ) : q81 n i ↔ -(n : ℤ) ≤ i ∧ i ≤ n := by
  simp [q81]

abbrev q83 (A : Type) (m k : ℕ) := (q79 m → A) × q79 k

def q84 {A : Type} [AddCommGroup A] {m : ℕ} (f : q79 m → A) : ℤ →₀ A :=
  Finsupp.onFinset (Finset.Icc (-(m : ℤ)) (m : ℤ))
    (fun i => if hi : q81 m i then f ⟨i, hi⟩ else 0)
    (fun i hi => by
      by_contra he
      exact hi (dif_neg he))

def q85 {A : Type} [AddCommGroup A] {m k : ℕ} (x : q83 A m k) : q11 A :=
  q59 (q84 x.1) x.2.val

theorem q86 {A : Type} [AddCommGroup A] {m k : ℕ} :
    Function.Injective (q85 : q83 A m k → q11 A) := by
  intro x y h
  apply Prod.ext
  · ext i
    have he := congrArg (fun z : q11 A => q13 z i.val) h
    change q84 x.1 i.val = q84 y.1 i.val at he
    simp only [q84, Finsupp.onFinset_apply, dif_pos i.property] at he
    exact he
  · exact Subtype.ext (congrArg q12 h)

def q87 {A : Type} [AddCommGroup A] {m k : ℕ} (x : q11 A)
    (hc : q81 k (q12 x)) : q83 A m k :=
  (fun i => q13 x i.val, ⟨q12 x, hc⟩)

theorem q88 {A : Type} [AddCommGroup A] {m k : ℕ} (x : q11 A)
    (hc : q81 k (q12 x)) (hl : ∀ i, ¬ q81 m i → q13 x i = 0) :
    q85 (q87 x hc : q83 A m k) = x := by
  refine q24 ?_ (show q12 (q85 (q87 x hc : q83 A m k)) = q12 x from rfl)
  ext i
  change q84 (fun j : q79 m => q13 x j.val) i = q13 x i
  by_cases hi : q81 m i
  · simp only [q84, Finsupp.onFinset_apply, dif_pos hi]
  · simp only [q84, Finsupp.onFinset_apply, dif_neg hi, hl i hi]

theorem q89 {A : Type} [AddCommGroup A] {m k : ℕ} (x : q83 A m k)
    (i : ℤ) (hi : ¬ q81 m i) : q13 (q85 x) i = 0 := by
  change q84 x.1 i = 0
  simp only [q84, Finsupp.onFinset_apply, dif_neg hi]

theorem q90 {A : Type} [AddCommGroup A] {B : Finset A} {m k : ℕ}
    (x s : q11 A) (hs : s ∈ q25 B)
    (hc : q81 k (q12 x)) (hk : k ≤ m)
    (hl : ∀ i, ¬ q81 m i → q13 x i = 0) :
    q81 (k + 1) (q12 (x * s)) ∧
      ∀ i, ¬ q81 m i → q13 (x * s) i = 0 := by
  have hc' := (q82 _ _).1 hc
  rcases q26 hs with rfl | rfl | ⟨a, _, rfl⟩
  · refine ⟨(q82 _ _).2 ?_, by simpa only [q19] using hl⟩
    rw [q18]
    omega
  · refine ⟨(q82 _ _).2 ?_, by simpa only [q19] using hl⟩
    rw [q18]
    omega
  · refine ⟨(q82 _ _).2 ?_, ?_⟩
    · rw [q20]
      omega
    · intro i hi
      have hcm : q81 m (q12 x) := (q82 _ _).2 (by omega)
      have hn : i ≠ q12 x := fun he => hi (he ▸ hcm)
      simp [q21, hl i hi, Finsupp.single_eq_of_ne hn]

theorem q91 {A : Type} [AddCommGroup A] {B : Finset A} {m : ℕ}
    (w : List (q11 A)) (hw : q0 (q25 B) w) (x : q11 A) (k : ℕ)
    (hk : k + w.length ≤ m) (hc : q81 k (q12 x))
    (hl : ∀ i, ¬ q81 m i → q13 x i = 0) :
    q81 (k + w.length) (q12 (x * w.prod)) ∧
      ∀ i, ¬ q81 m i → q13 (x * w.prod) i = 0 := by
  induction w generalizing x k with
  | nil => simpa using And.intro hc hl
  | cons s w ih =>
    obtain ⟨hc', hl'⟩ := q90 x s (hw s (by simp)) hc (by simpa using
      (show k ≤ m by have : (s :: w).length ≥ 0 := Nat.zero_le _; omega)) hl
    have h := ih (x := x * s) (fun t ht => hw t (List.mem_cons_of_mem _ ht)) (k + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk) hc' hl'
    simpa [List.prod_cons, mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem q92 {p : ℕ} [NeZero p] {r k m : ℕ} (hkm : k + r ≤ m)
    (x : q83 (ZMod p) m k) (y : q11 (ZMod p))
    (h : (q34 p).near r (q85 x) y) :
    ∃ z : q83 (ZMod p) m (k + r), q85 z = y := by
  change ∃ w : List (q11 (ZMod p)), q0 (q25 Finset.univ) w ∧
    w.length ≤ r ∧ q85 x * w.prod = y at h
  obtain ⟨w, hw, hr, rfl⟩ := h
  have hword := q91 w hw (q85 x) k ((Nat.add_le_add_left hr k).trans hkm)
    x.2.property (q89 x)
  have hc := (q82 _ _).1 hword.1
  have hb : q81 (k + r) (q12 (q85 x * w.prod)) := (q82 _ _).2 (by omega)
  exact ⟨q87 _ hb, q88 _ hb hword.2⟩

theorem q93 (A : Type) [Finite A] (m k : ℕ) :
    Nat.card (q83 A m k) = Nat.card (q79 m → A) * (2 * k + 1) := by
  rw [Nat.card_prod, q80]

/-- A large box in the finite lamplighter stays inside a box with at most
twice as many points after any prescribed thickening. The free factor of
the q47 instead doubles the number of points at each expansion step. -/
theorem q94 (p : ℕ) [NeZero p] :
    ¬ QuasiEquivalent (q34 p).near q47.near := by
  rintro ⟨f, g, c, _, ⟨a, b, hg⟩, hgf, hfg⟩
  let G := q34 p
  let D := Nat.card (q75 q47 c) * Nat.card (q75 G c)
  let n := 2 * D + 1
  let r := c + (a * (2 * n) + b)
  let m := r + r
  let Inner := q83 (ZMod p) m r
  let Outer := q83 (ZMod p) m (r + r)
  let y (w : Fin n → Bool) (x : Inner) := q56 n w (f (q85 x))
  have hOut (w : Fin n → Bool) (x : Inner) :
      ∃ z : Outer, q85 z = g (y w x) := by
    have h := q6 (q7 (hgf (q85 x))) (hg _ _ _ (q58 n w (f (q85 x))))
    exact q92 (show r + r ≤ m by rfl) x _ h
  let encode : (Fin n → Bool) × Inner → Outer × (q75 q47 c × q75 G c) := fun (w, x) =>
    ⟨(hOut w x).choose, q76 (hfg (y w x)), q76 (hgf (q85 x))⟩
  have henc : Function.Injective encode := by
    rintro ⟨w, x⟩ ⟨v, z⟩ he
    have h₁ := congrArg (fun t => q85 t.1) he
    change q85 (hOut w x).choose = q85 (hOut v z).choose at h₁
    rw [(hOut w x).choose_spec, (hOut v z).choose_spec] at h₁
    have h₂ : (q76 (hfg (y w x))).val = (q76 (hfg (y v z))).val :=
      congrArg (fun t => t.2.1.val) he
    have hy : y w x = y v z := calc
      y w x = f (g (y w x)) * (q76 (hfg (y w x))).val :=
        (q77 (hfg (y w x))).symm
      _ = f (g (y v z)) * (q76 (hfg (y v z))).val :=
        congrArg₂ (· * ·) (congrArg f h₁) h₂
      _ = y v z := q77 (hfg (y v z))
    have h₃ : (w, f (q85 x)) = (v, f (q85 z)) := q57 n hy
    have hw : w = v := congrArg Prod.fst h₃
    have hf : f (q85 x) = f (q85 z) := congrArg Prod.snd h₃
    have hd : (q76 (hgf (q85 x))).val = (q76 (hgf (q85 z))).val :=
      congrArg (fun t => t.2.2.val) he
    have hxz : q85 x = q85 z := calc
      q85 x = g (f (q85 x)) * (q76 (hgf (q85 x))).val :=
        (q77 (hgf (q85 x))).symm
      _ = g (f (q85 z)) * (q76 (hgf (q85 z))).val :=
        congrArg₂ (· * ·) (congrArg g hf) hd
      _ = q85 z := q77 (hgf (q85 z))
    exact Prod.ext hw (q86 hxz)
  have : Finite (q75 q47 c) := q78 q47 c
  have : Finite (q75 G c) := q78 G c
  have : Finite Outer := by dsimp only [Outer]; infer_instance
  have hcount := Nat.card_le_card_of_injective encode henc
  have hpow : Nat.card (Fin n → Bool) = 2 ^ n := by
    simp [Nat.card_eq_fintype_card]
  have hcount' : 2 ^ n * Nat.card Inner ≤ Nat.card Outer * D := by
    simpa only [Nat.card_prod, hpow, D] using hcount
  have hboxes : Nat.card Outer ≤ 2 * Nat.card Inner := by
    change Nat.card (q83 (ZMod p) m (r + r)) ≤ 2 * Nat.card (q83 (ZMod p) m r)
    rw [q93, q93, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have : Nonempty Inner := ⟨fun _ => 0, ⟨0, (q82 _ _).2 (by omega)⟩⟩
  have hi : 0 < Nat.card Inner := Nat.card_pos
  have hc : 2 ^ n ≤ 2 * D := by
    refine Nat.le_of_mul_le_mul_right ?_ hi
    calc
      2 ^ n * Nat.card Inner ≤ Nat.card Outer * D := hcount'
      _ ≤ (2 * Nat.card Inner) * D := Nat.mul_le_mul_right _ hboxes
      _ = (2 * D) * Nat.card Inner := by ac_rfl
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

theorem q95 (A : Type) [AddCommGroup A] (a : ℤ) :
    (q14 1 : q11 A) ^ a = q14 a := by
  rw [q14, q14, ← map_zpow]
  congr 1
  change a * 1 = a
  simp

def q96 (p : ℕ) {n : ℕ} (i j : Fin n) : q11 (ZMod p) :=
  q15 (i.val : ℤ) 1 * q14 (j.val : ℤ)

theorem q97 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (fun a : Fin n × Fin n => q96 p a.1 a.2) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hj := congrArg q12 h
  change q12 (q15 (i.val : ℤ) (1 : ZMod p) * q14 (j.val : ℤ)) =
    q12 (q15 (k.val : ℤ) (1 : ZMod p) * q14 (l.val : ℤ)) at hj
  rw [q18, q18] at hj
  change (0 : ℤ) + j.val = 0 + l.val at hj
  have hj' : (j.val : ℤ) = l.val := by simpa only [zero_add] using hj
  have hi : i = k := by
    by_contra hn
    have hn' : (i.val : ℤ) ≠ k.val := by exact_mod_cast (fun e => hn (Fin.ext e))
    have he := congrArg (fun x : q11 (ZMod p) => q13 x i.val) h
    change q13 (q15 (i.val : ℤ) (1 : ZMod p) * q14 (j.val : ℤ)) i.val =
      q13 (q15 (k.val : ℤ) (1 : ZMod p) * q14 (l.val : ℤ)) i.val at he
    rw [q19, q19] at he
    change Finsupp.single (i.val : ℤ) (1 : ZMod p) i.val =
      Finsupp.single (k.val : ℤ) (1 : ZMod p) i.val at he
    simp [Finsupp.single_eq_of_ne hn'] at he
  exact Prod.ext hi (Fin.ext (by exact_mod_cast hj'))

theorem q98 (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) :
    (q34 p).near (3 * n) 1 (q96 p i j) := by
  let G := q34 p
  have h₁ (z : q11 (ZMod p)) (a : ℤ) : G.near a.natAbs z (z * q14 a) := by
    rw [← q95 (ZMod p)]
    exact q61 (G := G) (q27 _) a z
  have h₂ : G.near 1 (q14 (i.val : ℤ)) (q14 (i.val : ℤ) * q15 0 1) :=
    q8 _ (q29 (Finset.mem_univ _))
  have hx : G.near i.val 1 (q14 (i.val : ℤ)) := by
    simpa only [one_mul, Int.natAbs_natCast] using h₁ 1 (i.val : ℤ)
  have h₃ := q6 hx h₂
  have h₄ := q6 h₃ (h₁ (q14 (i.val : ℤ) * q15 0 1) (-(i.val : ℤ)))
  have h₅ : G.near (i.val + 1 + i.val) 1 (q15 (i.val : ℤ) 1) := by
    rw [q23, q17]
    simpa only [Int.natAbs_natCast, Int.natAbs_neg] using h₄
  have h₆ := q6 h₅ (h₁ (q15 (i.val : ℤ) 1) (j.val : ℤ))
  apply q4 _ h₆
  have hi := i.isLt
  have hj := j.isLt
  simp only [Int.natAbs_natCast]
  omega

theorem q99 (p : ℕ) [Fact p.Prime] [NeZero p] :
    ¬ QuasiEquivalent (q34 p).near integerNear := by
  rintro ⟨f, g, c, ⟨a, b, hf⟩, _, hgf, _⟩
  let G := q34 p
  let C := Nat.card (q75 G c)
  let n := (6 * a + 2 * b + 1) * C + 1
  let r := a * (3 * n) + b
  let I := ↥(Finset.Icc (f 1 - (r : ℤ)) (f 1 + (r : ℤ)))
  let point (t : Fin n × Fin n) : G.carrier := q96 p t.1 t.2
  have fg (t : Fin n × Fin n) :
      f (point t) ∈ Finset.Icc (f 1 - (r : ℤ)) (f 1 + (r : ℤ)) := by
    have h := hf (3 * n) 1 (point t) (q98 p t.1 t.2)
    change (f (point t) - f 1).natAbs ≤ r at h
    rw [Finset.mem_Icc]
    omega
  let encode (t : Fin n × Fin n) : I × q75 G c :=
    (⟨f (point t), fg t⟩, q76 (hgf (point t)))
  have he : Function.Injective encode := by
    intro x y h
    have h₁ : f (point x) = f (point y) := congrArg (fun t => t.1.val) h
    have h₂ : (q76 (hgf (point x))).val = (q76 (hgf (point y))).val :=
      congrArg (fun t => t.2.val) h
    apply q97 p n
    change point x = point y
    calc
      point x = g (f (point x)) * (q76 (hgf (point x))).val :=
        (q77 (hgf (point x))).symm
      _ = g (f (point y)) * (q76 (hgf (point y))).val :=
        congrArg₂ (· * ·) (congrArg g h₁) h₂
      _ = point y := q77 (hgf (point y))
  have hcardI : Nat.card I = 2 * r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have : Finite (q75 G c) := q78 G c
  have : Finite I := by dsimp only [I]; infer_instance
  have hcount : n * n ≤ (2 * r + 1) * C := by
    simpa only [Nat.card_prod, Nat.card_fin, hcardI] using Nat.card_le_card_of_injective encode he
  have hr : 2 * r + 1 ≤ (6 * a + 2 * b + 1) * n := by
    have hn : 1 ≤ n := by simp [n]
    dsimp [r]
    calc
      2 * (a * (3 * n) + b) + 1 = (6 * a) * n + (2 * b + 1) := by ring
      _ ≤ (6 * a) * n + (2 * b + 1) * n := by
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (2 * b + 1) hn) _
      _ = (6 * a + 2 * b + 1) * n := by ring
  have ht := hcount.trans (Nat.mul_le_mul_right C hr)
  have heq : ((6 * a + 2 * b + 1) * n) * C = ((6 * a + 2 * b + 1) * C) * n := by ac_rfl
  rw [heq] at ht
  have hc := Nat.le_of_mul_le_mul_right ht (show 0 < n by simp [n])
  omega

theorem q100 {A : Type} [AddCommGroup A] {n : ℕ}
    (hn : n ≠ 0) (x : q11 A) (hx : x ^ n = 1) :
    q12 x = 0 ∧ ∀ i, n • q13 x i = 0 := by
  let R : q11 A →* Multiplicative ℤ := SemidirectProduct.rightHom
  have hr : R x ^ n = 1 := by
    simpa only [map_pow, map_one] using congrArg R hx
  have hc : n • q12 x = 0 := congrArg Multiplicative.toAdd hr
  have hc' : q12 x = 0 := by
    rw [nsmul_eq_mul, mul_eq_zero] at hc
    exact hc.resolve_left (by exact_mod_cast hn)
  have he : x = (SemidirectProduct.inl (Multiplicative.ofAdd (q13 x)) : q11 A) :=
    q24 rfl hc'
  refine ⟨hc', fun i => ?_⟩
  have hp := hx
  rw [he, ← map_pow] at hp
  have hp' : (n • q13 x : ℤ →₀ A) = 0 :=
    congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective (hp.trans (map_one _).symm))
  simpa [Finsupp.smul_apply] using DFunLike.congr_fun hp' i

theorem q101 {p : ℕ} (hp : p ≠ 0) (x : q47.carrier)
    (h : x ^ p = 1) : x = 1 := by
  have hl : x.1 ^ p = 1 := congrArg Prod.fst h
  have hr : x.2 ^ p = 1 := congrArg Prod.snd h
  obtain ⟨hc, ha⟩ := q100 hp x.1 hl
  apply Prod.ext _ ((pow_eq_one_iff_left hp).1 hr)
  refine q24 (Finsupp.ext fun i => ?_) hc
  have hi := ha i
  rw [nsmul_eq_mul, mul_eq_zero] at hi
  exact hi.resolve_left (by exact_mod_cast hp)

theorem q102 {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (hn : p ≠ q) [Fact q.Prime] (x : q11 (ZMod q)) (h : x ^ p = 1) : x = 1 := by
  obtain ⟨hc, ha⟩ := q100 pp.ne_zero x h
  refine q24 (Finsupp.ext fun i => ?_) hc
  have hi := ha i
  rw [nsmul_eq_mul, mul_eq_zero] at hi
  exact hi.resolve_left (fun hzero => hn ((Nat.prime_dvd_prime_iff_eq qp pp).1
    ((ZMod.natCast_eq_zero_iff p q).1 hzero)).symm)

theorem q103 (p : ℕ) [Fact p.Prime]
    (K : Subgroup (q11 (ZMod p))) [K.FiniteIndex] :
    ∃ x : K, x ≠ 1 ∧ x ^ p = 1 := by
  let position (i : ℤ) : q11 (ZMod p) ⧸ K := (q15 i 1 : q11 (ZMod p))
  have hni : ¬ Function.Injective position := by
    intro h
    have := Finite.of_injective position h
    exact not_finite ℤ
  obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hni
  have hm : (q15 i (1 : ZMod p))⁻¹ * q15 j 1 ∈ K := QuotientGroup.eq.mp hij
  let x : K := ⟨_, hm⟩
  refine ⟨x, ?_, ?_⟩
  · intro he
    have hval : (q15 i (1 : ZMod p))⁻¹ * q15 j 1 = 1 := congrArg Subtype.val he
    have hlight : q15 i (1 : ZMod p) = q15 j 1 := by
      have e := congrArg (fun z => q15 i (1 : ZMod p) * z) hval
      simpa [mul_assoc] using e.symm
    have heval := congrArg (fun z => q13 z i) hlight
    simp [q13, q15, Finsupp.single_eq_of_ne hn] at heval
  · apply Subtype.ext
    change ((q15 i (1 : ZMod p))⁻¹ * q15 j 1) ^ p = 1
    unfold q15
    rw [← map_inv, ← map_mul, ← map_pow]
    have e : ((Multiplicative.ofAdd (Finsupp.single i (1 : ZMod p)))⁻¹ *
        Multiplicative.ofAdd (Finsupp.single j (1 : ZMod p))) ^ p = 1 := by
      change p • (- Finsupp.single i (1 : ZMod p) + Finsupp.single j 1) = 0
      ext k
      simp [nsmul_eq_mul]
    rw [e, map_one]

theorem q104 (p : ℕ) [Fact p.Prime] [NeZero p]
    (G : MarkedGroup) (hG : ∀ x : G.carrier, x ^ p = 1 → x = 1) :
    ¬ HasCommensurableSubgroup G (q34 p) := by
  rintro ⟨K, hK, f, hf⟩
  obtain ⟨x, hn, he⟩ := @q103 p ‹Fact p.Prime› K hK
  have hpow : f x ^ p = 1 := by rw [← map_pow, he, map_one]
  have hone : f x = 1 := hG (f x) hpow
  exact hn (hf (hone.trans (f.map_one).symm))

def q105 (p : {p : ℕ // p.Prime}) : MarkedGroup :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  q34 p.val

end
end OMA.S_mo_313465

open OMA.S_mo_313465 in
theorem OMA.solution : type_of% @OMA.S_mo_313465.main := by
  refine ⟨q47, q105, ?_, ?_⟩
  · intro p
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨q74 p.val, q104 p.val q47
      (q101 p.property.ne_zero), q94 p.val, q99 p.val⟩
  · intro p q hpq
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    let : Fact q.val.Prime := ⟨q.property⟩
    exact q104 p.val (q105 q)
      (q102 p.property q.property (fun h => hpq (Subtype.ext h)))
