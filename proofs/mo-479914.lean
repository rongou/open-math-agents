import OMAStatements.S_mo_479914
import Mathlib

-- Problem: mo-479914
-- Upstream: https://mathoverflow.net/questions/479914
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.X479914
open OMA.S_mo_479914

theorem inv_one' (G : FinGroup) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rwa [G.one_mul] at h

theorem inv_inv' (G : FinGroup) (a : G.carrier) : G.inv (G.inv a) = a := by
  calc G.inv (G.inv a) = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = a := by rw [G.inv_mul, G.one_mul]

theorem inv_mul' (G : FinGroup) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.inv_mul, G.one_mul, G.inv_mul]
  calc G.inv (G.mul a b) = G.mul G.one (G.inv (G.mul a b)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h1]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) :=
        G.mul_assoc _ _ _
    _ = _ := by rw [G.mul_inv, G.mul_one]

theorem actCongr {G : FinGroup} {H : OMA.S_mo_479914.Subgroup G} {T : Type} (B : SubgroupAction G H T)
    {a b : G.carrier} (e : a = b) (p : H.mem a) (q : H.mem b) (t : T) :
    B.act a p t = B.act b q t := by
  subst e; rfl

theorem GMap.ext' {G : FinGroup} {X Y : Type} {A : GAction G X} {B : GAction G Y}
    (φ ψ : GMap A B) (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

theorem HMap.ext' {G : FinGroup} {H : OMA.S_mo_479914.Subgroup G} {X Y : Type}
    {A : SubgroupAction G H X} {B : SubgroupAction G H Y}
    (φ ψ : HMap A B) (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

def coindAct (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) {T : Type} (B : SubgroupAction G H T) :
    GAction G (CoindH G H B) where
  act g f := ⟨fun x => f.val (G.mul (G.inv g) x), fun x h hh => by
    show f.val (G.mul (G.inv g) (G.mul x h)) = _
    rw [← G.mul_assoc]; exact f.property _ h hh⟩
  one_act f := Subtype.ext (funext fun x => by
    show f.val (G.mul (G.inv G.one) x) = f.val x
    rw [inv_one', G.one_mul])
  mul_act g1 g2 f := Subtype.ext (funext fun x => by
    show f.val (G.mul (G.inv (G.mul g1 g2)) x) = f.val (G.mul (G.inv g2) (G.mul (G.inv g1) x))
    rw [inv_mul', G.mul_assoc])

def cosetAct (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) : GAction G (LeftCoset G H) where
  act g := Quot.lift (fun x => mkCoset G H (G.mul g x)) (fun a b (r : LeftCosetRel G H a b) =>
    Quot.sound (show H.mem (G.mul (G.inv (G.mul g b)) (G.mul g a)) by
      rw [inv_mul', G.mul_assoc, ← G.mul_assoc (G.inv g) g a, G.inv_mul, G.one_mul]; exact r))
  one_act q := Quot.inductionOn q (fun x => by
    show mkCoset G H (G.mul G.one x) = mkCoset G H x
    rw [G.one_mul])
  mul_act g1 g2 q := Quot.inductionOn q (fun x => by
    show mkCoset G H (G.mul (G.mul g1 g2) x) = mkCoset G H (G.mul g1 (G.mul g2 x))
    rw [G.mul_assoc])

def expAct (G : FinGroup) {Emb : Type} (actE : GAction G Emb) (I : Type) :
    GAction G (Emb → I) where
  act g f σ := f (actE.act (G.inv g) σ)
  one_act f := funext fun σ => by
    show f (actE.act (G.inv G.one) σ) = f σ
    rw [inv_one', actE.one_act]
  mul_act g1 g2 f := funext fun σ => by
    show f (actE.act (G.inv (G.mul g1 g2)) σ) = f (actE.act (G.inv g2) (actE.act (G.inv g1) σ))
    rw [inv_mul', actE.mul_act]

def toHmap (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (S T : Type) (A : GAction G S)
    (B : SubgroupAction G H T) (φ : GMap A (coindAct G H B)) : HMap (resHAction G H A) B where
  toFun s := (φ.toFun s).val G.one
  map_act {h} hh s := by
    show (φ.toFun (A.act h s)).val G.one = B.act h hh ((φ.toFun s).val G.one)
    rw [φ.map_act]
    show (φ.toFun s).val (G.mul (G.inv h) G.one) = _
    rw [G.mul_one, ← G.one_mul (G.inv h), (φ.toFun s).property G.one (G.inv h) (H.inv_mem hh)]
    exact actCongr B (inv_inv' G h) _ _ _

def ofHmap (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (S T : Type) (A : GAction G S)
    (B : SubgroupAction G H T) (ψ : HMap (resHAction G H A) B) : GMap A (coindAct G H B) where
  toFun s := ⟨fun x => ψ.toFun (A.act (G.inv x) s), fun x h hh => by
    show ψ.toFun (A.act (G.inv (G.mul x h)) s) =
      B.act (G.inv h) (H.inv_mem hh) (ψ.toFun (A.act (G.inv x) s))
    rw [inv_mul', A.mul_act]
    exact ψ.map_act (H.inv_mem hh) _⟩
  map_act g s := Subtype.ext (funext fun x => by
    show ψ.toFun (A.act (G.inv x) (A.act g s)) = ψ.toFun (A.act (G.inv (G.mul (G.inv g) x)) s)
    rw [inv_mul', inv_inv', A.mul_act])

theorem ofTo (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (S T : Type) (A : GAction G S)
    (B : SubgroupAction G H T) (φ : GMap A (coindAct G H B)) :
    ofHmap G H S T A B (toHmap G H S T A B φ) = φ := by
  apply GMap.ext'
  funext s
  apply Subtype.ext
  funext x
  show (φ.toFun (A.act (G.inv x) s)).val G.one = (φ.toFun s).val x
  rw [φ.map_act]
  show (φ.toFun s).val (G.mul (G.inv (G.inv x)) G.one) = _
  rw [G.mul_one, inv_inv']

theorem toOf (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (S T : Type) (A : GAction G S)
    (B : SubgroupAction G H T) (ψ : HMap (resHAction G H A) B) :
    toHmap G H S T A B (ofHmap G H S T A B ψ) = ψ := by
  apply HMap.ext'
  funext s
  show ψ.toFun (A.act (G.inv G.one) s) = ψ.toFun s
  rw [inv_one', A.one_act]

def coindToExp (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (I : Type) :
    GMap (coindAct G H (trivHAction G H I)) (expAct G (cosetAct G H) I) where
  toFun f := Quot.lift f.val (fun a b (r : LeftCosetRel G H a b) => by
    have h := f.property b (G.mul (G.inv b) a) r
    rw [← G.mul_assoc, G.mul_inv, G.one_mul] at h
    exact h)
  map_act g f := funext fun σ => Quot.inductionOn σ fun x => rfl

def expToCoind (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (I : Type) :
    GMap (expAct G (cosetAct G H) I) (coindAct G H (trivHAction G H I)) where
  toFun F := ⟨fun x => F (mkCoset G H x), fun x h hh => by
    show F (mkCoset G H (G.mul x h)) = F (mkCoset G H x)
    exact congrArg F (Quot.sound (show H.mem (G.mul (G.inv x) (G.mul x h)) by
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]; exact hh))⟩
  map_act g F := Subtype.ext (funext fun x => rfl)

def coindEquiv (G : FinGroup) (H : OMA.S_mo_479914.Subgroup G) (I : Type) :
    GEquiv (coindAct G H (trivHAction G H I)) (expAct G (cosetAct G H) I) where
  toMap := coindToExp G H I
  invMap := expToCoind G H I
  left_inv f := Subtype.ext (funext fun x => rfl)
  right_inv F := funext fun σ => Quot.inductionOn σ fun x => rfl

def stabSub (G : FinGroup) {X : Type} (A : GAction G X) (x : X) : OMA.S_mo_479914.Subgroup G where
  mem g := A.act g x = x
  one_mem := A.one_act x
  mul_mem {a b} ha hb := by
    have ha' : A.act a x = x := ha
    have hb' : A.act b x = x := hb
    show A.act (G.mul a b) x = x
    rw [A.mul_act, hb', ha']
  inv_mem {a} ha := by
    have ha' : A.act a x = x := ha
    show A.act (G.inv a) x = x
    calc A.act (G.inv a) x = A.act (G.inv a) (A.act a x) := by rw [ha']
      _ = A.act (G.mul (G.inv a) a) x := (A.mul_act _ _ _).symm
      _ = x := by rw [G.inv_mul, A.one_act]

def orbitAct (G : FinGroup) {X : Type} (A : GAction G X) (x : X) :
    GAction G (OrbitSub A x) where
  act g y := ⟨A.act g y.val, by
    have hy : ∃ g', A.act g' x = y.val := y.property
    obtain ⟨g', hg'⟩ := hy
    show ∃ g'', A.act g'' x = A.act g y.val
    exact ⟨G.mul g g', by rw [A.mul_act, hg']⟩⟩
  one_act y := Subtype.ext (A.one_act y.val)
  mul_act g1 g2 y := Subtype.ext (A.mul_act g1 g2 y.val)

def orbMap (G : FinGroup) {X : Type} (A : GAction G X) (x : X) :
    GMap (cosetAct G (stabSub G A x)) (orbitAct G A x) where
  toFun := Quot.lift (fun g => (⟨A.act g x, Exists.intro g rfl⟩ : OrbitSub A x))
    (fun a b r => Subtype.ext (by
      have r' : A.act (G.mul (G.inv b) a) x = x := r
      show A.act a x = A.act b x
      calc A.act a x = A.act (G.mul b (G.mul (G.inv b) a)) x := by
            rw [← G.mul_assoc, G.mul_inv, G.one_mul]
        _ = A.act b x := by rw [A.mul_act, r']))
  map_act g u := Quot.inductionOn u fun a => Subtype.ext (A.mul_act g a x)

theorem orbInj (G : FinGroup) {X : Type} (A : GAction G X) (x : X) :
    ∀ u v, (orbMap G A x).toFun u = (orbMap G A x).toFun v → u = v := by
  intro u v
  refine Quot.inductionOn u fun a => Quot.inductionOn v fun b => ?_
  intro h
  have h' : A.act a x = A.act b x := congrArg Subtype.val h
  apply Quot.sound
  show A.act (G.mul (G.inv b) a) x = x
  rw [A.mul_act, h', ← A.mul_act, G.inv_mul, A.one_act]

theorem orbSurj (G : FinGroup) {X : Type} (A : GAction G X) (x : X) :
    ∀ y, ∃ u, (orbMap G A x).toFun u = y := by
  intro y
  obtain ⟨v, hv⟩ := y
  have hv' : ∃ g, A.act g x = v := hv
  obtain ⟨g, hg⟩ := hv'
  exact ⟨mkCoset G _ g, Subtype.ext hg⟩

def s3G : FinGroup where
  carrier := Fin 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def s3Act3 : GAction s3G (Fin 3) where
  act := s3Apply
  one_act := by
    show ∀ x : Fin 3, s3Apply ⟨0, by decide⟩ x = x
    decide +kernel
  mul_act := by
    show ∀ (g1 g2 : Fin 6) (x : Fin 3), s3Apply (s3Mul g1 g2) x = s3Apply g1 (s3Apply g2 x)
    decide +kernel

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem s3Cover : ∀ a b c : Fin 3, ∃ k : Fin 10, ∃ g : Fin 6,
    s3OrbitRep k (s3Apply (s3Inv g) ⟨0, by decide⟩) = a ∧
    s3OrbitRep k (s3Apply (s3Inv g) ⟨1, by decide⟩) = b ∧
    s3OrbitRep k (s3Apply (s3Inv g) ⟨2, by decide⟩) = c := by decide +kernel

theorem s3Sep : ∀ k1 k2 : Fin 10, ∀ g : Fin 6,
    s3OrbitRep k1 (s3Apply (s3Inv g) ⟨0, by decide⟩) = s3OrbitRep k2 ⟨0, by decide⟩ →
    s3OrbitRep k1 (s3Apply (s3Inv g) ⟨1, by decide⟩) = s3OrbitRep k2 ⟨1, by decide⟩ →
    s3OrbitRep k1 (s3Apply (s3Inv g) ⟨2, by decide⟩) = s3OrbitRep k2 ⟨2, by decide⟩ →
    k1 = k2 := by decide +kernel

theorem c2Cover : ∀ a b : Fin 2, ∃ k : Fin 3, ∃ g : Bool,
    c2OrbitRep k (xor g false) = a ∧ c2OrbitRep k (xor g true) = b := by decide +kernel

theorem c2Sep : ∀ k1 k2 : Fin 3, ∀ g : Bool,
    c2OrbitRep k1 (xor g false) = c2OrbitRep k2 false →
    c2OrbitRep k1 (xor g true) = c2OrbitRep k2 true → k1 = k2 := by decide +kernel

def toFlat' (n d : Nat) (B : Type) (v : Fin d → Fin n → B) (idx : Fin (n * d)) : B :=
  have h2 : idx.val < n * d := idx.isLt
  have h3 : n * d = d * n := Nat.mul_comm n d
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by
    have h4 : n * d = 0 := by rw [h, Nat.zero_mul]
    omega)
  v ⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).2 (by omega)⟩
    ⟨idx.val % n, Nat.mod_lt _ hn⟩

def ofFlat' (n d : Nat) (B : Type) (w : Fin (n * d) → B) (j : Fin d) (i : Fin n) : B :=
  w ⟨j.val * n + i.val, by
    have h := Nat.mul_le_mul_right n (show j.val + 1 ≤ d from j.isLt)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d n] at h
    have := i.isLt
    omega⟩

theorem ofTo' (n d : Nat) (B : Type) (v : Fin d → Fin n → B) :
    ofFlat' n d B (toFlat' n d B v) = v := by
  funext j i
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h1 : (j.val * n + i.val) / n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have h2 : (j.val * n + i.val) % n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  show v ⟨(j.val * n + i.val) / n, _⟩ ⟨(j.val * n + i.val) % n, _⟩ = v j i
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem toOf' (n d : Nat) (B : Type) (w : Fin (n * d) → B) :
    toFlat' n d B (ofFlat' n d B w) = w := by
  funext idx
  show w ⟨idx.val / n * n + idx.val % n, _⟩ = w idx
  congr 1
  apply Fin.ext
  show idx.val / n * n + idx.val % n = idx.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        + (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
      (sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
      (sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih]
    omega

theorem sumFin_zero (m : Nat) : sumFin m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => show sumFin m (fun _ => 0) + 0 = 0; rw [ih]

theorem sumFin_swap (n m : Nat) (F : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (F i)) = sumFin m (fun j => sumFin n (fun i => F i j)) := by
  induction n with
  | zero => exact (sumFin_zero m).symm
  | succ n ih =>
    show sumFin n (fun i => sumFin m (F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
        sumFin m (F ⟨n, Nat.lt_succ_self n⟩) =
      sumFin m (fun j => sumFin n (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
        F ⟨n, Nat.lt_succ_self n⟩ j)
    rw [sumFin_add, ih (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem sumFin_single (n a c : Nat) :
    sumFin n (fun i => if i.val = a then c else 0) = if a < n then c else 0 := by
  induction n with
  | zero => exact (if_neg (Nat.not_lt_zero a)).symm
  | succ n ih =>
    show sumFin n (fun i => if i.val = a then c else 0) + (if n = a then c else 0) = _
    rw [ih]
    by_cases h1 : a < n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), Nat.add_zero]
    · rw [if_neg h1]
      by_cases h2 : n = a
      · rw [if_pos h2, if_pos (by omega), Nat.zero_add]
      · rw [if_neg h2, if_neg (by omega)]

theorem sumFin_single' (n : Nat) (a : Fin n) (c : Nat) :
    sumFin n (fun i => if i.val = a.val then c else 0) = c := by
  rw [sumFin_single, if_pos a.isLt]

theorem sumFin_perm (n : Nat) (σ τ : Fin n → Fin n) (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) (h : Fin n → Nat) :
    sumFin n (fun i => h (σ i)) = sumFin n h := by
  calc sumFin n (fun i => h (σ i))
      = sumFin n (fun i => sumFin n (fun j => if j.val = (σ i).val then h (σ i) else 0)) := by
        congr 1; funext i; rw [sumFin_single']
    _ = sumFin n (fun j => sumFin n (fun i => if j.val = (σ i).val then h (σ i) else 0)) :=
        sumFin_swap n n _
    _ = sumFin n (fun j => sumFin n (fun i => if i.val = (τ j).val then h j else 0)) := by
        congr 1; funext j; congr 1; funext i
        by_cases hj : j = σ i
        · subst hj; rw [h1, if_pos rfl, if_pos rfl]
        · rw [if_neg (fun e => hj (Fin.ext e)), if_neg (fun e => hj (by
            have e' : i = τ j := Fin.ext e
            subst e'
            rw [h2]))]
    _ = sumFin n h := by
        congr 1; funext j; rw [sumFin_single']

theorem mainProof : type_of% @OMA.S_mo_479914.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G H S T A B
    exact ⟨coindAct G H B, toHmap G H S T A B, ofHmap G H S T A B, fun _ _ _ => rfl,
      ofTo G H S T A B, toOf G H S T A B⟩
  · intro G H I
    exact ⟨coindAct G H _, cosetAct G H, expAct G (cosetAct G H) I, coindEquiv G H I,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G X A x
    exact ⟨stabSub G A x, cosetAct G _, orbitAct G A x, orbMap G A x, fun _ => Iff.rfl,
      fun _ _ => rfl, fun _ _ => rfl, orbInj G A x, orbSurj G A x, fun _ => rfl⟩
  · refine ⟨expAct c2Group c2RegAction (Fin 2), fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨k, g, h1, h2⟩ := c2Cover (f false) (f true)
      refine ⟨k, g, funext fun σ => ?_⟩
      cases σ
      · exact h1
      · exact h2
    · intro k1 k2 hk
      obtain ⟨g, h⟩ := hk
      exact c2Sep k1 k2 g (congrFun h false) (congrFun h true)
    · intro g; funext σ; cases g <;> cases σ <;> rfl
    · intro g; funext σ; cases g <;> cases σ <;> rfl
    · intro g
      cases g
      · exact iff_of_true (funext fun σ => by cases σ <;> rfl) rfl
      · refine iff_of_false (fun h => ?_) (by decide)
        have := congrFun h false
        revert this
        decide
  · refine ⟨s3G, s3Act3, expAct s3G s3Act3 (Fin 3), rfl, ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, by decide +kernel⟩
    · intro f
      obtain ⟨k, g, h0, h1, h2⟩ := s3Cover (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩)
      exact ⟨k, g, funext (fin3_cases h0 h1 h2)⟩
    · intro k1 k2 hk
      obtain ⟨g, h⟩ := hk
      exact s3Sep k1 k2 g (congrFun h _) (congrFun h _) (congrFun h _)
    · decide +kernel
  · intro n d
    exact ⟨toFlat' n d, ofFlat' n d, ofTo' n d, toOf' n d, fun _ _ _ _ => rfl⟩
  · intro G n r actE d f g
    refine sumFin_perm n (fun i => actE.act (G.inv g) i) (actE.act g) ?_ ?_ (fun i => d (f i))
    · intro i
      show actE.act g (actE.act (G.inv g) i) = i
      rw [← actE.mul_act, G.mul_inv, actE.one_act]
    · intro i
      show actE.act (G.inv g) (actE.act g i) = i
      rw [← actE.mul_act, G.inv_mul, actE.one_act]
  · intro d
    refine ⟨?_, ?_, ?_⟩
    · show 0 + d ⟨0, by decide⟩ + d ⟨0, by decide⟩ + d ⟨0, by decide⟩ = 3 * d ⟨0, by decide⟩
      omega
    · show 0 + d ⟨0, by decide⟩ + d ⟨0, by decide⟩ + d ⟨1, by decide⟩ =
        2 * d ⟨0, by decide⟩ + d ⟨1, by decide⟩
      omega
    · show 0 + d ⟨0, by decide⟩ + d ⟨1, by decide⟩ + d ⟨2, by decide⟩ = _
      omega

end OMA.X479914

theorem OMA.solution : type_of% @OMA.S_mo_479914.main := OMA.X479914.mainProof
