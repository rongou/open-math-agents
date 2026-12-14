import OMAStatements.S_mo_108191
import Mathlib

/- Crux: ∀ (P : DecPoset) (x y : P.carrier) (p : Nat)
    (f : IntervalCochain P x y p) (c : StrictChain P x y (p + 2)),
    intervalDiff (p + 1) (intervalDiff p f) c = 0. -/

open OMA.S_mo_108191
open scoped BigOperators

private theorem chain_ext {P : DecPoset} {x y : P.carrier} {p : Nat}
    {c d : StrictChain P x y p} (h : ∀ j, c.vert j = d.vert j) : c = d := by
  cases c
  cases d
  congr
  exact funext h

private theorem drop_drop {P : DecPoset} {x y : P.carrier} {p : Nat}
    (c : StrictChain P x y (p + 2)) (i : Fin (p + 1)) (j : Fin p)
    (h : i.val ≤ j.val) :
    dropInterior (dropInterior c i) j =
      dropInterior (dropInterior c ⟨j.val + 1, by omega⟩) ⟨i.val, by omega⟩ := by
  apply chain_ext
  intro k
  by_cases hki : k.val ≤ i.val
  · have hkj : k.val ≤ j.val := by omega
    have hkj' : k.val ≤ j.val + 1 := by omega
    simp only [dropInterior, hki, hkj, hkj', if_true]
  · by_cases hkj : k.val ≤ j.val
    · have hki' : ¬ (k.val + 1 ≤ i.val) := by omega
      have hkj' : k.val + 1 ≤ j.val + 1 := by omega
      simp only [dropInterior, hki, hkj, hki', hkj', if_true, if_false]
    · have hki' : ¬ (k.val + 1 ≤ i.val) := by omega
      have hkj' : ¬ (k.val + 1 ≤ j.val + 1) := by omega
      simp only [dropInterior, hki, hkj, hki', hkj', if_true, if_false]

private def swapDrops {p : Nat} (a : Fin (p + 1) × Fin p) : Fin (p + 1) × Fin p :=
  if h : a.1.val ≤ a.2.val then
    (⟨a.2.val + 1, by have := a.2.isLt; omega⟩, ⟨a.1.val, by have := a.2.isLt; omega⟩)
  else
    (⟨a.2.val, by have := a.2.isLt; omega⟩, ⟨a.1.val - 1, by have := a.1.isLt; omega⟩)

private theorem swapDrops_involutive (p : Nat) : Function.Involutive (@swapDrops p) := by
  rintro ⟨i, j⟩
  by_cases h : i.val ≤ j.val
  · have h' : ¬ (j.val + 1 ≤ i.val) := by omega
    simp [swapDrops, h, h']
  · have h' : j.val ≤ i.val - 1 := by omega
    have h'' : i.val - 1 + 1 = i.val := by omega
    simp [swapDrops, h, h', h'']

private theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h, h']

private theorem sumFin_eq_sum (n : Nat) (f : Fin n → Int) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

private theorem diff_squared (P : DecPoset) (x y : P.carrier) (p : Nat)
    (f : IntervalCochain P x y p) (c : StrictChain P x y (p + 2)) :
    intervalDiff (p + 1) (intervalDiff p f) c = 0 := by
  let term (a : Fin (p + 1) × Fin p) : Int :=
    altSign a.1.val * altSign a.2.val * f (dropInterior (dropInterior c a.1) a.2)
  have pair_of_le (i : Fin (p + 1)) (j : Fin p) (h : i.val ≤ j.val) :
      term (swapDrops (i, j)) = -term (i, j) := by
    simp only [term, swapDrops, h, dite_true]
    rw [← drop_drop c i j h, altSign_succ]
    ring
  have pair (a : Fin (p + 1) × Fin p) : term (swapDrops a) = -term a := by
    obtain ⟨i, j⟩ := a
    by_cases h : i.val ≤ j.val
    · exact pair_of_le i j h
    · have hj : j.val ≤ i.val - 1 := by omega
      have he := pair_of_le ⟨j.val, by have := j.isLt; omega⟩
        ⟨i.val - 1, by have := i.isLt; omega⟩ hj
      have he' : term (swapDrops (swapDrops (i, j))) = -term (swapDrops (i, j)) := by
        simpa only [swapDrops, show ¬ i.val ≤ j.val from h, dite_false, Prod.fst, Prod.snd,
          hj, dite_true] using he
      rw [swapDrops_involutive p (i, j)] at he'
      omega
  have hsum : (∑ a, term a) = 0 := by
    have he := Equiv.sum_comp ((swapDrops_involutive p).toPerm _) term
    change (∑ a, term (swapDrops a)) = ∑ a, term a at he
    simp only [pair, Finset.sum_neg_distrib] at he
    omega
  simpa only [intervalDiff, sumFin_eq_sum, Finset.mul_sum, ← mul_assoc,
    Fintype.sum_prod_type, term] using hsum

private theorem zmodHom_ext {A B : ZModObj} {f g : ZModHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem repHom_ext {P : DecPoset} {F G : PosetRep P} {f g : RepHom F G}
    (h : ∀ w a, (f.app w).toFun a = (g.app w).toFun a) : f = g := by
  cases f
  cases g
  congr
  exact funext (fun w => zmodHom_ext (h w))

private def compHom {A B C : ZModObj} (g : ZModHom B C) (f : ZModHom A B) :
    ZModHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]
  map_neg a := by rw [f.map_neg, g.map_neg]

private def zeroHom (A B : ZModObj) : ZModHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := by
    have h := B.neg_add_cancel B.zero
    rw [B.add_comm, B.zero_add] at h
    exact h.symm

private theorem decToBool_true {q : Prop} (d : Decidable q) (h : q) :
    decToBool d = true := by
  cases d with
  | isTrue => rfl
  | isFalse hn => exact (hn h).elim

private theorem decToBool_false {q : Prop} (d : Decidable q) (h : ¬ q) :
    decToBool d = false := by
  cases d with
  | isTrue ht => exact (h ht).elim
  | isFalse => rfl

private theorem bool_into_support (b c : Bool) (hb : b = true) (a : Int) :
    (boolZModHom b c).toFun ((boolZModHom true b).toFun a) =
      (boolZModHom true c).toFun a := by
  subst b
  rfl

private theorem bool_out_of_support (b c : Bool) (hc : c = true)
    (a : (boolZMod b).carrier) :
    (boolZModHom c true).toFun ((boolZModHom b c).toFun a) =
      (boolZModHom b true).toFun a := by
  subst c
  rfl

private theorem bool_roundtrip (b : Bool) (a : (boolZMod b).carrier) :
    (boolZModHom true b).toFun ((boolZModHom b true).toFun a) = a := by
  cases b
  · cases a
    rfl
  · rfl

private theorem bool_proj_embed (b : Bool) (hb : b = true) (a : Int) :
    (boolZModHom b true).toFun ((boolZModHom true b).toFun a) = a := by
  subst b
  rfl

private theorem bool_out_zero (b c : Bool) (hc : c = false)
    (a : (boolZMod b).carrier) :
    (boolZModHom b c).toFun a = (boolZMod c).zero := by
  subst c
  cases b <;> rfl

private theorem bool_is_zero (b : Bool) (hb : b = false)
    (a : (boolZMod b).carrier) : a = (boolZMod b).zero := by
  subst b
  cases a
  rfl

private def evalStd {P : DecPoset} {F : PosetRep P} {y : P.carrier}
    (η : RepHom F (stdInjective P y)) : ZModHom (F.obj y) intZMod :=
  compHom (boolZModHom (decToBool (P.decLe y y)) true) (η.app y)

private def mkStd {P : DecPoset} {F : PosetRep P} {y : P.carrier}
    (g : ZModHom (F.obj y) intZMod) : RepHom F (stdInjective P y) where
  app w := by
    letI : DecidableRel P.le := P.decLe
    exact if hw : P.le w y then
      compHom (boolZModHom true (decToBool (P.decLe w y))) (compHom g (F.map hw))
    else
      zeroHom (F.obj w) ((stdInjective P y).obj w)
  naturality := by
    intro u v huv a
    letI : DecidableRel P.le := P.decLe
    by_cases hv : P.le v y
    · have hu := P.le_trans huv hv
      simp only [dif_pos hv, dif_pos hu, compHom]
      change (boolZModHom true (decToBool (P.decLe v y))).toFun
          (g.toFun ((F.map hv).toFun ((F.map huv).toFun a))) =
        (boolZModHom (decToBool (P.decLe u y)) (decToBool (P.decLe v y))).toFun
          ((boolZModHom true (decToBool (P.decLe u y))).toFun (g.toFun ((F.map hu).toFun a)))
      exact (congrArg (fun z => (boolZModHom true (decToBool (P.decLe v y))).toFun
        (g.toFun z)) (F.map_comp huv hv a)).symm.trans
          (bool_into_support _ _ (decToBool_true _ hu) _).symm
    · simp only [dif_neg hv, zeroHom]
      exact (bool_out_zero _ _ (decToBool_false _ hv) _).symm

private theorem evalStd_formula {P : DecPoset} {F : PosetRep P} {y w : P.carrier}
    (η : RepHom F (stdInjective P y)) (hw : P.le w y) (a : (F.obj w).carrier) :
    (boolZModHom true (decToBool (P.decLe w y))).toFun
      ((evalStd η).toFun ((F.map hw).toFun a)) = (η.app w).toFun a := by
  have hn := congrArg ((boolZModHom (decToBool (P.decLe y y)) true).toFun)
    (η.naturality hw a)
  change (evalStd η).toFun ((F.map hw).toFun a) =
    (boolZModHom (decToBool (P.decLe y y)) true).toFun
      ((boolZModHom (decToBool (P.decLe w y)) (decToBool (P.decLe y y))).toFun
        ((η.app w).toFun a)) at hn
  have he := hn.trans (bool_out_of_support _ _ (decToBool_true _ (P.le_refl y))
    ((η.app w).toFun a))
  exact (congrArg (boolZModHom true (decToBool (P.decLe w y))).toFun he).trans
    (bool_roundtrip _ _)

private def evalStdEquiv (P : DecPoset) (F : PosetRep P) (y : P.carrier) :
    RepHom F (stdInjective P y) ≃ ZModHom (F.obj y) intZMod where
  toFun := evalStd
  invFun := mkStd
  left_inv η := by
    apply repHom_ext
    intro w a
    letI : DecidableRel P.le := P.decLe
    by_cases hw : P.le w y
    · simp only [mkStd, dif_pos hw, compHom]
      exact evalStd_formula η hw a
    · simp only [mkStd, dif_neg hw, zeroHom]
      exact (bool_is_zero _ (decToBool_false _ hw) _).symm
  right_inv g := by
    apply zmodHom_ext
    intro a
    simp only [evalStd, mkStd, dif_pos (P.le_refl y), compHom, F.map_id]
    exact bool_proj_embed _ (decToBool_true _ (P.le_refl y)) _

private theorem toStd_vanishes {P : DecPoset} {F : PosetRep P} {y : P.carrier}
    (hy : ∀ a : (F.obj y).carrier, a = (F.obj y).zero)
    (η : RepHom F (stdInjective P y)) (w : P.carrier) (a : (F.obj w).carrier) :
    (η.app w).toFun a = ((stdInjective P y).obj w).zero := by
  letI : DecidableRel P.le := P.decLe
  by_cases hw : P.le w y
  · let embed := boolZModHom true (decToBool (P.decLe w y))
    exact (evalStd_formula η hw a).symm.trans
      ((congrArg (fun z => embed.toFun ((evalStd η).toFun z)) (hy _)).trans
        ((congrArg embed.toFun (evalStd η).map_zero).trans embed.map_zero))
  · exact bool_is_zero _ (decToBool_false _ hw) _

private def intScale (k : Int) : ZModHom intZMod intZMod where
  toFun := fun (a : Int) => a * k
  map_zero := zero_mul k
  map_add := fun (a b : Int) => add_mul a b k
  map_neg := fun (a : Int) => neg_mul a k

private def intHomEquiv : ZModHom intZMod intZMod ≃ Int where
  toFun g := g.toFun (1 : Int)
  invFun := intScale
  left_inv g := by
    apply zmodHom_ext
    intro a
    change Int at a
    let e : Int → Int := g.toFun
    change a * e 1 = e a
    have ez : e 0 = 0 := g.map_zero
    have ea (u v : Int) : e (u + v) = e u + e v := g.map_add u v
    have en (u : Int) : e (-u) = -e u := g.map_neg u
    have hnat (n : Nat) : e (n : Int) = (n : Int) * e 1 := by
      induction n with
      | zero => simpa only [Int.natCast_zero, zero_mul] using ez
      | succ n ih =>
        change e ((n : Int) + 1) = ((n : Int) + 1) * e 1
        rw [ea, ih, add_mul, one_mul]
    symm
    cases a with
    | ofNat n => exact hnat n
    | negSucc n =>
      change e (-((n + 1 : Nat) : Int)) = -((n + 1 : Nat) : Int) * e 1
      rw [en, hnat, neg_mul]
  right_inv k := one_mul k

private def boolHomEquiv (b : Bool) (hb : b = true) :
    ZModHom (boolZMod b) intZMod ≃ Int := by
  subst b
  exact intHomEquiv

private theorem injective_hom (P : DecPoset) (x y : P.carrier) :
    (P.le y x → Nonempty (RepHom (stdInjective P x) (stdInjective P y) ≃ Int)) ∧
    (¬ P.le y x → ∀ (η : RepHom (stdInjective P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · intro h
    exact ⟨(evalStdEquiv P (stdInjective P x) y).trans
      (boolHomEquiv _ (decToBool_true _ h))⟩
  · intro h
    exact toStd_vanishes (bool_is_zero _ (decToBool_false _ h))

private theorem skyscraper_hom (P : DecPoset) (x y : P.carrier) :
    (x = y → Nonempty (RepHom (skyscraper P x) (stdInjective P y) ≃ Int)) ∧
    (x ≠ y → ∀ (η : RepHom (skyscraper P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · intro h
    exact ⟨(evalStdEquiv P (skyscraper P x) y).trans
      (boolHomEquiv _ (decToBool_true _ h.symm))⟩
  · intro h
    exact toStd_vanishes (bool_is_zero _ (decToBool_false _ (Ne.symm h)))

private def chainZero (P : DecPoset) (x : P.carrier) : StrictChain P x x 0 where
  vert _ := x
  start_eq := rfl
  end_eq := rfl
  strict_desc i := Fin.elim0 i

private def chainOne {P : DecPoset} {x y : P.carrier} (h : P.lt x y) :
    StrictChain P x y 1 where
  vert := ![y, x]
  start_eq := rfl
  end_eq := rfl
  strict_desc i := by
    fin_cases i
    exact h

private def chainTwo {P : DecPoset} {x m y : P.carrier}
    (h₁ : P.lt x m) (h₂ : P.lt m y) : StrictChain P x y 2 where
  vert := ![y, m, x]
  start_eq := rfl
  end_eq := rfl
  strict_desc i := by
    fin_cases i
    · exact h₂
    · exact h₁

private theorem chain_zero_endpoints {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 0) : x = y :=
  c.end_eq.symm.trans c.start_eq

private theorem chain_zero_unique {P : DecPoset} {x y : P.carrier}
    (c d : StrictChain P x y 0) : c = d := by
  apply chain_ext
  intro i
  fin_cases i
  exact c.start_eq.trans d.start_eq.symm

private theorem chain_one_unique {P : DecPoset} {x y : P.carrier}
    (c d : StrictChain P x y 1) : c = d := by
  apply chain_ext
  intro i
  fin_cases i
  · exact c.start_eq.trans d.start_eq.symm
  · exact c.end_eq.trans d.end_eq.symm

private theorem chain_two_middle {P : DecPoset} {x y : P.carrier}
    {c d : StrictChain P x y 2} (h : c.vert 1 = d.vert 1) : c = d := by
  apply chain_ext
  intro i
  fin_cases i
  · exact c.start_eq.trans d.start_eq.symm
  · exact h
  · exact c.end_eq.trans d.end_eq.symm

private theorem chain_two_steps {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 2) : P.lt x (c.vert 1) ∧ P.lt (c.vert 1) y := by
  have h₀ : P.lt (c.vert 1) (c.vert 0) := c.strict_desc 0
  have h₁ : P.lt (c.vert 2) (c.vert 1) := c.strict_desc 1
  rw [show c.vert 0 = y from c.start_eq] at h₀
  rw [show c.vert 2 = x from c.end_eq] at h₁
  exact ⟨h₁, h₀⟩

private theorem chain_rank_bound {P : DecPoset} (rank : P.carrier → Nat)
    (h : ∀ a b, P.lt a b → rank a < rank b)
    {x y : P.carrier} {p : Nat} (c : StrictChain P x y p) :
    p ≤ rank y - rank x := by
  have aux (i : Nat) (hi : i ≤ p) :
      rank (c.vert ⟨i, by omega⟩) + i ≤ rank y := by
    induction i with
    | zero =>
      rw [c.start_eq]
      omega
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := h _ _ (c.strict_desc ⟨i, by omega⟩)
      change rank (c.vert ⟨i + 1, by omega⟩) < rank (c.vert ⟨i, by omega⟩) at h₂
      omega
  have he := aux p (Nat.le_refl p)
  rw [c.end_eq] at he
  omega

private theorem empty_degree_exact {P : DecPoset} {x y : P.carrier} {p : Nat}
    (h : StrictChain P x y p → False) (f : IntervalCochain P x y p) :
    IsIntervalCoboundary P x y p f := by
  cases p with
  | zero => exact fun c => (h c).elim
  | succ p => exact ⟨fun _ => 0, fun c => (h c).elim⟩

private theorem zero_degree_boundary {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 0) (f : IntervalCochain P x y 0) :
    IsIntervalCoboundary P x y 0 f ↔ f c = 0 := by
  exact ⟨fun h => h c, fun h d => (congrArg f (chain_zero_unique d c)).trans h⟩

private theorem one_degree_boundary {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 1) (f : IntervalCochain P x y 1) :
    IsIntervalCoboundary P x y 1 f ↔ f c = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    exact (hg c).symm
  · intro h
    exact ⟨fun _ => 0, fun d => (congrArg f (chain_one_unique d c)).trans h |>.symm⟩

private theorem diff_one_apply {P : DecPoset} {x y : P.carrier}
    (g : IntervalCochain P x y 1) (c : StrictChain P x y 2) (d : StrictChain P x y 1) :
    intervalDiff 1 g c = g d := by
  change 0 + 1 * g (dropInterior c ⟨0, by decide⟩) = g d
  rw [chain_one_unique (dropInterior c ⟨0, by decide⟩) d, one_mul, zero_add]

private theorem one_degree_exact_of_two {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 2) (f : IntervalCocycle P x y 1) :
    IsIntervalCoboundary P x y 1 f.val := by
  refine ⟨fun _ => 0, ?_⟩
  intro d
  exact ((diff_one_apply f.val c d).symm.trans (f.property c)).symm

private theorem two_degree_boundary {P : DecPoset} {x y : P.carrier}
    (c : StrictChain P x y 2) (f : IntervalCochain P x y 2) :
    IsIntervalCoboundary P x y 2 f ↔ ∀ d, f d = f c := by
  let d₁ := dropInterior c ⟨0, by decide⟩
  constructor
  · rintro ⟨g, hg⟩ d
    exact (hg d).symm.trans ((diff_one_apply g d d₁).trans
      ((diff_one_apply g c d₁).symm.trans (hg c)))
  · intro h
    exact ⟨fun _ => f c, fun d => (diff_one_apply (fun _ => f c) d d₁).trans (h d).symm⟩

private def quotIntEquiv {A : Type} {r : A → A → Prop}
    (eval : A → Int) (represent : Int → A)
    (he : ∀ a b, r a b ↔ eval a = eval b)
    (hr : ∀ n, eval (represent n) = n) : Quot r ≃ Int where
  toFun := Quot.lift eval (fun a b hab => (he a b).mp hab)
  invFun n := Quot.mk r (represent n)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a => exact Quot.sound ((he _ _).mpr (hr _))
  right_inv := hr

private def single_chain_cohom {P : DecPoset} {x y : P.carrier} {p : Nat}
    (c : StrictChain P x y p) (hnext : StrictChain P x y (p + 1) → False)
    (hb : ∀ f, IsIntervalCoboundary P x y p f ↔ f c = 0) :
    IntervalCohomology P x y p ≃ Int :=
  quotIntEquiv (fun f : IntervalCocycle P x y p => f.val c)
    (fun n => ⟨fun _ => n, fun d => (hnext d).elim⟩)
    (fun f g => (hb (fun d => f.val d - g.val d)).trans sub_eq_zero)
    (fun _ => rfl)

private theorem diagonal_cohom {P : DecPoset} {x : P.carrier}
    (hb : ∀ p (c : StrictChain P x x p), p ≤ 0) :
    Nonempty (IntervalCohomology P x x 0 ≃ Int) ∧
      ∀ p, p ≠ 0 → ∀ f : IntervalCocycle P x x p, IsIntervalCoboundary P x x p f.val := by
  refine ⟨⟨single_chain_cohom (chainZero P x) (fun c => by have := hb 1 c; omega)
    (zero_degree_boundary _)⟩, ?_⟩
  intro p hp f
  exact empty_degree_exact (fun c => by have := hb p c; omega) f.val

private theorem cover_cohom {P : DecPoset} {x y : P.carrier} (h : P.lt x y)
    (hb : ∀ p (c : StrictChain P x y p), p ≤ 1) :
    Nonempty (IntervalCohomology P x y 1 ≃ Int) ∧
      ∀ p, p ≠ 1 → ∀ f : IntervalCocycle P x y p, IsIntervalCoboundary P x y p f.val := by
  refine ⟨⟨single_chain_cohom (chainOne h) (fun c => by have := hb 2 c; omega)
    (one_degree_boundary _)⟩, ?_⟩
  intro p hp f
  cases p with
  | zero => exact empty_degree_exact (fun c => h.2 (chain_zero_endpoints c)) f.val
  | succ p => exact empty_degree_exact (fun c => by have := hb (p + 1) c; omega) f.val


private theorem diamond_rank_increases (a b : DiamondElem) (h : diamondPoset.lt a b) :
    diamondRank a < diamondRank b := by
  cases a <;> cases b <;> simp_all [DecPoset.lt, diamondPoset, diamondLe, diamondRank]

private theorem diamond_bound {x y : DiamondElem} {p : Nat}
    (c : StrictChain diamondPoset x y p) : p ≤ diamondRank y - diamondRank x :=
  chain_rank_bound diamondRank diamond_rank_increases c

private def diamondLeftChain : StrictChain diamondPoset .bot .top 2 :=
  chainTwo (P := diamondPoset) (m := DiamondElem.left)
    ⟨trivial, by change DiamondElem.bot ≠ DiamondElem.left; decide⟩
    ⟨trivial, by change DiamondElem.left ≠ DiamondElem.top; decide⟩

private def diamondRightChain : StrictChain diamondPoset .bot .top 2 :=
  chainTwo (P := diamondPoset) (m := DiamondElem.right)
    ⟨trivial, by change DiamondElem.bot ≠ DiamondElem.right; decide⟩
    ⟨trivial, by change DiamondElem.right ≠ DiamondElem.top; decide⟩

private theorem diamond_two_choices (c : StrictChain diamondPoset .bot .top 2) :
    c = diamondLeftChain ∨ c = diamondRightChain := by
  obtain ⟨h₁, h₂⟩ := chain_two_steps c
  generalize hm : c.vert 1 = m at h₁ h₂
  cases m with
  | bot => exact (h₁.2 rfl).elim
  | left => exact Or.inl (chain_two_middle hm)
  | right => exact Or.inr (chain_two_middle hm)
  | top => exact (h₂.2 rfl).elim

private def diamond_two_cohom : IntervalCohomology diamondPoset .bot .top 2 ≃ Int := by
  let a := diamondLeftChain
  let b := diamondRightChain
  let eval (f : IntervalCocycle diamondPoset .bot .top 2) : Int := f.val a - f.val b
  let represent (n : Int) : IntervalCocycle diamondPoset .bot .top 2 :=
    ⟨fun c => if (show DiamondElem from c.vert 1) = .left then n else 0,
      fun c => by have h : 3 ≤ 2 := diamond_bound c; omega⟩
  refine quotIntEquiv eval represent (fun f g => (two_degree_boundary a _).trans ?_) ?_
  · change (∀ d, f.val d - g.val d = f.val a - g.val a) ↔
      f.val a - f.val b = g.val a - g.val b
    constructor
    · intro h
      have he := h b
      omega
    · intro h d
      rcases diamond_two_choices d with hd | hd
      · rw [hd]
      · rw [hd]
        change f.val b - g.val b = f.val a - g.val a
        omega
  · intro n
    change (if DiamondElem.left = .left then n else 0) -
      (if DiamondElem.right = .left then n else 0) = n
    simp

private theorem diamond_long_cohom :
    Nonempty (IntervalCohomology diamondPoset .bot .top 2 ≃ Int) ∧
      ∀ p, p ≠ 2 → ∀ f : IntervalCocycle diamondPoset .bot .top p,
        IsIntervalCoboundary diamondPoset .bot .top p f.val := by
  refine ⟨⟨diamond_two_cohom⟩, ?_⟩
  intro p hp f
  cases p with
  | zero =>
    exact empty_degree_exact (fun c => by have h := chain_zero_endpoints c; cases h) f.val
  | succ p =>
    cases p with
    | zero => exact one_degree_exact_of_two diamondLeftChain f
    | succ p =>
      exact empty_degree_exact (fun c => by
        have h : p + 1 + 1 ≤ 2 := diamond_bound c
        omega) f.val

private theorem diamond_cohom (x y : DiamondElem) (h : diamondPoset.le x y) :
    Nonempty (IntervalCohomology diamondPoset x y (diamondRank y - diamondRank x) ≃ Int) ∧
    ∀ (p : Nat), p ≠ diamondRank y - diamondRank x →
      ∀ (f : IntervalCocycle diamondPoset x y p),
        IsIntervalCoboundary diamondPoset x y p f.val := by
  cases x <;> cases y
  all_goals
    first
    | exact diagonal_cohom (fun _ c => diamond_bound c)
    | exact diamond_long_cohom
    | exact cover_cohom ⟨h, by intro e; cases e⟩ (fun _ c => diamond_bound c)
    | exact False.elim h

private def chain3Reflection : Fin 3 → Fin 3 :=
  fun a => ⟨2 - a.val, by omega⟩

private theorem chain3_reverse : Nonempty (PosetIso chain3Poset chain3Poset.op) := by
  let inv : Function.Involutive chain3Reflection := by
    intro a
    apply Fin.ext
    change 2 - (2 - a.val) = a.val
    have := a.isLt
    omega
  refine ⟨⟨inv.toPerm _, ?_⟩⟩
  intro a b
  change (2 - (b : Fin 3).val ≤ 2 - (a : Fin 3).val) ↔ (a : Fin 3).val ≤ (b : Fin 3).val
  have ha := (a : Fin 3).isLt
  have hb := (b : Fin 3).isLt
  omega

private def chain3Full : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2 :=
  chainTwo (P := chain3Poset) (m := (1 : Fin 3))
    ⟨by change 0 ≤ 1; decide, by change (0 : Fin 3) ≠ 1; decide⟩
    ⟨by change 1 ≤ 2; decide, by change (1 : Fin 3) ≠ 2; decide⟩

private theorem chain3_full_unique
    (c : StrictChain chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ 2) : c = chain3Full := by
  obtain ⟨h₁, h₂⟩ := chain_two_steps c
  let m : Fin 3 := c.vert 1
  have hm : m.val ≤ 2 := h₂.1
  have hn₀ : m.val ≠ 0 := fun e => h₁.2 (Fin.ext e.symm)
  have hn₂ : m.val ≠ 2 := fun e => h₂.2 (Fin.ext e)
  exact chain_two_middle (Fin.ext (show m.val = 1 by omega))

private theorem chain3_full_exact (p : Nat)
    (f : IntervalCocycle chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p) :
    IsIntervalCoboundary chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p f.val := by
  match p with
  | 0 => exact empty_degree_exact (fun c => by
      have h : (0 : Fin 3) = 2 := chain_zero_endpoints c
      contradiction) f.val
  | 1 => exact one_degree_exact_of_two chain3Full f
  | 2 =>
    exact (two_degree_boundary chain3Full f.val).mpr
      (fun d => congrArg f.val (chain3_full_unique d))
  | p + 3 =>
    apply empty_degree_exact _ f.val
    intro c
    have hr (a b : Fin 3) (h : chain3Poset.lt a b) : a.val < b.val := by
      have hle : a.val ≤ b.val := h.1
      have hne : a.val ≠ b.val := fun he => h.2 (Fin.ext he)
      omega
    have h : p + 3 ≤ 2 := chain_rank_bound Fin.val hr c
    omega

theorem OMA.solution : type_of% @OMA.S_mo_108191.main := by
  exact ⟨injective_hom, skyscraper_hom, diff_squared, diamond_cohom,
    chain3_reverse,
    (injective_hom chain3Poset.op ⟨0, by decide⟩ ⟨2, by decide⟩).1
      (show 0 ≤ 2 by decide),
    chain3_full_exact⟩
