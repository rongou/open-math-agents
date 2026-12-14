import OMAStatements.S_mo_481032
-- Crux: ∀ (B : GaloisBase) (A : EtaleAlg B) (φ : FAlgHom A.alg B.ΩAlg),
--   ∃ i : Fin A.dim, A.pts i = φ.
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.Quotient

namespace OMA.S_mo_481032.Work
open Matrix

local instance fieldRing (K : FieldData) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

lemma cancelK {K : FieldData} {x y z : K.Carrier} (hx : x ≠ 0) (h : x * y = x * z) :
    y = z := by
  have hi : K.inv x * x = 1 := (K.mul_comm _ _).trans (K.mul_inv_cancel x hx)
  have e := congrArg (fun t => K.inv x * t) h
  simpa only [← mul_assoc, hi, one_mul] using e

lemma fs {R : Type} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    finSum 0 (· + ·) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]

lemma fsk {K : FieldData} {n : Nat} (f : Fin n → K.Carrier) :
    finSum K.zero K.add f = ∑ i, f i := fs f

lemma fext {F : FieldData} {A C : FAlg F} {φ ψ : FAlgHom A C}
    (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact funext h

lemma gext {G : FinGroup} {S T : GSet G} {f k : GSetHom S T}
    (h : ∀ x, f.toFun x = k.toFun x) : f = k := by
  cases f
  cases k
  congr 1
  exact funext h

variable {B : GaloisBase}

lemma mapZero {C : FAlg B.F} (φ : FAlgHom C B.ΩAlg) : φ.toFun C.zero = B.Ω.zero := by
  have h : φ.toFun C.zero = φ.toFun C.zero + φ.toFun C.zero := by
    exact (congrArg φ.toFun (C.zero_add _)).symm.trans (φ.map_add _ _)
  exact add_left_cancel ((add_zero _).trans h).symm

lemma evalSum {C : FAlg B.F} (φ : FAlgHom C B.ΩAlg) {n : Nat}
    (b : Fin n → C.Carrier) (c : Fin n → B.F.Carrier) :
    φ.toFun (finSum C.zero C.add (fun j => C.smul (c j) (b j))) =
      ∑ j, φ.toFun (b j) * B.incl (c j) := by
  induction n with
  | zero => rw [← fsk, finSum, finSum, mapZero]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, φ.map_add, φ.map_smul,
      ih (fun i => b i.castSucc) (fun i => c i.castSucc)]
    exact congrArg (B.Ω.add _) (B.Ω.mul_comm _ _)

def ev (A : EtaleAlg B) : Matrix (Fin A.dim) (Fin A.dim) B.Ω.Carrier :=
  Matrix.of fun i j => (A.pts i).toFun (A.basis j)

lemma rightInv (A : EtaleAlg B) : ev A * Matrix.of A.invMat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (fsk _).symm.trans (A.eval_inv_right i j)

lemma leftInv (A : EtaleAlg B) : Matrix.of A.invMat * ev A = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (fsk _).symm.trans (A.eval_inv_left i j)

def values (A : EtaleAlg B) (a : A.alg.Carrier) (i : Fin A.dim) :=
  (A.pts i).toFun a

lemma expand (A : EtaleAlg B) (φ : FAlgHom A.alg B.ΩAlg) (a : A.alg.Carrier) :
    (fun j => φ.toFun (A.basis j)) ⬝ᵥ (fun j => B.incl (A.coord a j)) = φ.toFun a :=
  (evalSum φ A.basis (A.coord a)).symm.trans (congrArg φ.toFun (A.coord_expand a))

lemma valExpand (A : EtaleAlg B) (a : A.alg.Carrier) :
    (ev A) *ᵥ (fun j => B.incl (A.coord a j)) = values A a :=
  funext fun i => expand A (A.pts i) a

-- The inverse matrix expands any point as a unique weighted sum of the given points.
lemma weights (A : EtaleAlg B) (φ : FAlgHom A.alg B.ΩAlg) :
    ∃ w : Fin A.dim → B.Ω.Carrier, ∀ a, w ⬝ᵥ values A a = φ.toFun a := by
  let v := fun j => φ.toFun (A.basis j)
  refine ⟨v ᵥ* Matrix.of A.invMat, fun a => ?_⟩
  rw [← valExpand, dotProduct_mulVec, vecMul_vecMul, leftInv, vecMul_one]
  exact expand A φ a

lemma weight_unique (A : EtaleAlg B) {w v : Fin A.dim → B.Ω.Carrier}
    (h : ∀ a, w ⬝ᵥ values A a = v ⬝ᵥ values A a) : w = v := by
  have e : w ᵥ* ev A = v ᵥ* ev A := funext fun j => h (A.basis j)
  have f := congrArg (fun t => t ᵥ* Matrix.of A.invMat) e
  simpa only [vecMul_vecMul, rightInv, vecMul_one] using f

lemma ptsSurj (A : EtaleAlg B) : Function.Surjective A.pts := by
  intro φ
  obtain ⟨w, hw⟩ := weights A φ
  have hn : ∃ i, w i ≠ 0 := by
    by_contra! h
    have he := hw A.alg.one
    rw [φ.map_one] at he
    have hz : w ⬝ᵥ values A A.alg.one = 0 := by simp [dotProduct, h]
    exact B.Ω.zero_ne_one (hz.symm.trans he)
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, fext fun a => cancelK hi ?_⟩
  -- Multiplication by a scales each nonzero weight by the same value as φ.
  have he : (fun k => w k * values A a k) = (fun k => w k * φ.toFun a) := by
    apply weight_unique A
    intro b
    calc
      _ = w ⬝ᵥ values A (A.alg.mul a b) := by
        unfold dotProduct
        apply Finset.sum_congr rfl
        intro k _
        exact (mul_assoc _ _ _).trans (congrArg (B.Ω.mul (w k)) ((A.pts k).map_mul a b).symm)
      _ = φ.toFun a * (w ⬝ᵥ values A b) := by rw [hw, hw]; exact φ.map_mul a b
      _ = _ := by
        rw [dotProduct, Finset.mul_sum, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        rw [← mul_assoc, mul_comm (φ.toFun a)]
  exact congrFun he i

lemma ptsInj (A : EtaleAlg B) : Function.Injective A.pts := by
  intro i k he
  by_contra h
  have e := A.eval_inv_right i i
  rw [if_pos rfl, he] at e
  have d := A.eval_inv_right k i
  rw [if_neg (Ne.symm h)] at d
  exact B.Ω.zero_ne_one (d.symm.trans e)

local instance groupOf (G : FinGroup) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  letI : One G.Carrier := ⟨G.one⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

lemma undo {G : FinGroup} (S : GSet G) (g : G.Carrier) (x : S.Carrier) :
    S.act g⁻¹ (S.act g x) = x := by
  rw [← S.act_mul]
  change S.act (g⁻¹ * g) x = x
  rw [inv_mul_cancel]
  exact S.act_one x

lemma redo {G : FinGroup} (S : GSet G) (g : G.Carrier) (x : S.Carrier) :
    S.act g (S.act g⁻¹ x) = x := by
  rw [← S.act_mul]
  change S.act (g * g⁻¹) x = x
  rw [mul_inv_cancel]
  exact S.act_one x

lemma incInj (B : GaloisBase) : Function.Injective B.incl := by
  let f : B.F.Carrier →+ B.Ω.Carrier := AddMonoidHom.mk' B.incl B.incl_add
  intro x y h
  apply sub_eq_zero.mp
  by_contra ne
  have hs : B.incl (x - y) = 0 := by
    change f (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have e := B.incl_mul (x - y) (B.F.inv (x - y))
  rw [B.F.mul_inv_cancel _ ne, B.incl_one, hs] at e
  exact B.Ω.zero_ne_one (e.trans (zero_mul _)).symm

lemma mvInj {n : Nat} {K : FieldData} {M N : Matrix (Fin n) (Fin n) K.Carrier}
    (hl : N * M = 1) : Function.Injective M.mulVec := by
  intro v w h
  have e := congrArg (fun t => N *ᵥ t) h
  simpa only [mulVec_mulVec, hl, one_mulVec] using e

-- Translating the expansion by g gives a second solution of the same system.
-- Uniqueness fixes each coefficient under G, so it comes from the base field.
lemma descend {n : Nat} {S : GSet B.G} (q : Fin n → S.Carrier)
    (hq : Function.Surjective q) (b : Fin n → GSetHom S B.ΩGSet)
    {M N : Matrix (Fin n) (Fin n) B.Ω.Carrier}
    (hm : ∀ i j, M i j = (b j).toFun (q i)) (hr : M * N = 1) (hl : N * M = 1)
    (f : GSetHom S B.ΩGSet) :
    ∃ c : Fin n → B.F.Carrier, M *ᵥ (fun j => B.incl (c j)) = fun i => f.toFun (q i) := by
  let v := fun i => f.toFun (q i)
  let u := N *ᵥ v
  have hu : M *ᵥ u = v := by rw [show u = N *ᵥ v from rfl, mulVec_mulVec, hr, one_mulVec]
  have hall (s : S.Carrier) : (∑ j, (b j).toFun s * u j) = f.toFun s := by
    obtain ⟨i, rfl⟩ := hq s
    simpa only [mulVec, dotProduct, hm, v] using congrFun hu i
  have fixed (g : B.G.Carrier) : (fun j => B.act g (u j)) = u := by
    apply mvInj hl
    rw [hu]
    funext i
    let s := S.act g⁻¹ (q i)
    have eq : S.act g s = q i := redo S g _
    let a : B.Ω.Carrier →+ B.Ω.Carrier := AddMonoidHom.mk' (B.act g) (B.act_add g)
    have e := congrArg a (hall s)
    rw [map_sum] at e
    change (∑ j, B.act g (B.Ω.mul ((b j).toFun s) (u j))) = B.act g (f.toFun s) at e
    have map (k : GSetHom S B.ΩGSet) : B.act g (k.toFun s) = k.toFun (q i) :=
      (k.map_act g s).symm.trans (congrArg k.toFun eq)
    simp only [B.act_mul_ring, map] at e
    simp only [mulVec, dotProduct, hm, v]
    exact e
  have hc (j : Fin n) := (B.fixed_eq_F (u j)).mp (fun g => congrFun (fixed g) j)
  choose c h using hc
  exact ⟨c, (congrArg M.mulVec (funext h)).trans hu⟩

lemma etaBij (A : EtaleAlg B) : Function.Bijective (eta B A.alg).toFun := by
  constructor
  · intro a b h
    have e : values A a = values A b :=
      funext fun i => congrArg (fun f : GSetHom (FObj B A.alg) B.ΩGSet => f.toFun (A.pts i)) h
    rw [← valExpand, ← valExpand] at e
    have hc : A.coord a = A.coord b := funext fun j =>
      incInj B (congrFun (mvInj (leftInv A) e) j)
    exact (A.coord_expand a).symm.trans (by rw [hc, A.coord_expand])
  · intro f
    obtain ⟨c, hc⟩ := descend (S := FObj B A.alg) A.pts (ptsSurj A)
      (fun j => (eta B A.alg).toFun (A.basis j)) (fun _ _ => rfl) (rightInv A) (leftInv A) f
    refine ⟨finSum A.alg.zero A.alg.add (fun j => A.alg.smul (c j) (A.basis j)), gext ?_⟩
    intro φ
    obtain ⟨i, rfl⟩ := ptsSurj A φ
    exact (evalSum (A.pts i) A.basis c).trans (congrFun hc i)

lemma finiteAlg (B : GaloisBase) (S : FinGSet B.G) :
    (∃ E : EtaleAlg B, E.alg = AObj B S.toGSet ∧ E.dim = S.card) ∧
    Function.Bijective (eps B S.toGSet).toFun := by
  obtain ⟨b, d, hb, hr, hl⟩ := B.descent S
  let M : Matrix (Fin S.card) (Fin S.card) B.Ω.Carrier := Matrix.of fun i j => b j i
  let N := Matrix.of d
  have hR : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (fsk _).symm.trans (hr i j)
  have hL : N * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (fsk _).symm.trans (hl i j)
  let C := AObj B S.toGSet
  let bs : Fin S.card → GSetHom S.toGSet B.ΩGSet := fun j => ⟨b j, hb j⟩
  have ex (f : GSetHom S.toGSet B.ΩGSet) :=
    descend (B := B) (S := S.toGSet) (fun i : Fin S.card => i) (fun x => ⟨x, rfl⟩)
      bs (fun _ _ => rfl) hR hL f
  choose coord hc using ex
  let comb (c : Fin S.card → B.F.Carrier) : GSetHom S.toGSet B.ΩGSet :=
    finSum C.zero C.add (fun j => C.smul (c j) (bs j))
  have eq (c : Fin S.card → B.F.Carrier) :
      (comb c).toFun = M *ᵥ (fun j => B.incl (c j)) :=
    funext fun i => evalSum (C := C) ((eps B S.toGSet).toFun i) bs c
  have exp (a : C.Carrier) : comb (coord a) = a := gext fun i =>
    congrFun ((eq (coord a)).trans (hc a)) i
  have uniq (c : Fin S.card → B.F.Carrier) (j : Fin S.card) : coord (comb c) j = c j :=
    incInj B (congrFun (mvInj hL ((hc (comb c)).trans (eq c))) j)
  let E : EtaleAlg B := ⟨C, S.card, bs, coord, exp, uniq,
    (eps B S.toGSet).toFun, d, hr, hl⟩
  exact ⟨⟨E, rfl, rfl⟩, ptsInj E, ptsSurj E⟩

lemma actZero (B : GaloisBase) (g : B.G.Carrier) : B.act g B.Ω.zero = B.Ω.zero := by
  rw [← B.incl_zero, B.act_incl]

lemma actOne (B : GaloisBase) (g : B.G.Carrier) : B.act g B.Ω.one = B.Ω.one := by
  rw [← B.incl_one, B.act_incl]

lemma idemK {K : FieldData} {x : K.Carrier} (h : K.mul x x = x) :
    x = K.zero ∨ x = K.one := by
  by_cases hz : x = K.zero
  · exact Or.inl hz
  · exact Or.inr (cancelK hz (h.trans (mul_one x).symm))

-- Orbit indicators detect exactly when there is a nonconstant idempotent.
lemma connFun (B : GaloisBase) (S : GSet B.G) :
    IsConnectedFAlg (AObj B S) ↔ IsTransitiveGSet S := by
  classical
  constructor
  · rintro ⟨hne, hid⟩
    constructor
    · by_contra h
      exact hne (gext fun s => (h ⟨s⟩).elim)
    intro x y
    let P (t : S.Carrier) := ∃ g : B.G.Carrier, S.act g x = t
    have stable (g : B.G.Carrier) (t : S.Carrier) : P (S.act g t) ↔ P t := by
      constructor
      · rintro ⟨h, e⟩
        exact ⟨B.G.mul g⁻¹ h, by rw [S.act_mul, e, undo]⟩
      · rintro ⟨h, rfl⟩
        exact ⟨B.G.mul g h, S.act_mul _ _ _⟩
    let f : GSetHom S B.ΩGSet :=
      { toFun := fun t => if P t then B.Ω.one else B.Ω.zero
        map_act := by
          intro g t
          change (if P (S.act g t) then B.Ω.one else B.Ω.zero) =
            B.act g (if P t then B.Ω.one else B.Ω.zero)
          rw [stable]
          split
          · exact (actOne B g).symm
          · exact (actZero B g).symm }
    have hf : (AObj B S).mul f f = f := by
      apply gext
      intro t
      change B.Ω.mul (f.toFun t) (f.toFun t) = f.toFun t
      dsimp only [f]
      split
      · exact B.Ω.one_mul _
      · exact zero_mul (0 : B.Ω.Carrier)
    rcases hid f hf with h | h
    · have eq := congrArg (fun k : GSetHom S B.ΩGSet => k.toFun x) h
      have px : P x := ⟨B.G.one, S.act_one _⟩
      change (if P x then B.Ω.one else B.Ω.zero) = B.Ω.zero at eq
      rw [if_pos px] at eq
      exact (B.Ω.zero_ne_one eq.symm).elim
    · have eq := congrArg (fun k : GSetHom S B.ΩGSet => k.toFun y) h
      change (if P y then B.Ω.one else B.Ω.zero) = B.Ω.one at eq
      change P y
      by_contra hn
      rw [if_neg hn] at eq
      exact B.Ω.zero_ne_one eq
  · rintro ⟨⟨x⟩, tr⟩
    refine ⟨fun h => B.Ω.zero_ne_one (congrArg (fun k : GSetHom S B.ΩGSet => k.toFun x) h), ?_⟩
    intro f hf
    have hi : B.Ω.mul (f.toFun x) (f.toFun x) = f.toFun x :=
      congrArg (fun k : GSetHom S B.ΩGSet => k.toFun x) hf
    rcases idemK hi with h | h
    · left
      apply gext
      intro t
      obtain ⟨g, rfl⟩ := tr x t
      exact (f.map_act g x).trans ((congrArg (B.act g) h).trans (actZero B g))
    · right
      apply gext
      intro t
      obtain ⟨g, rfl⟩ := tr x t
      exact (f.map_act g x).trans ((congrArg (B.act g) h).trans (actOne B g))

lemma connIso {F : FieldData} {A C : FAlg F} (u : FAlgHom A C)
    (hu : Function.Bijective u.toFun) (hz : u.toFun A.zero = C.zero) :
    IsConnectedFAlg A ↔ IsConnectedFAlg C := by
  constructor
  · rintro ⟨hne, hid⟩
    refine ⟨fun e => hne (hu.1 (hz.trans (e.trans u.map_one.symm))), ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hu.2 y
    rcases hid x (hu.1 ((u.map_mul x x).trans hy)) with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr u.map_one
  · rintro ⟨hne, hid⟩
    refine ⟨fun e => hne (hz.symm.trans ((congrArg u.toFun e).trans u.map_one)), ?_⟩
    intro x hx
    rcases hid (u.toFun x) ((u.map_mul x x).symm.trans (congrArg u.toFun hx)) with h | h
    · exact Or.inl (hu.1 (h.trans hz.symm))
    · exact Or.inr (hu.1 (h.trans u.map_one.symm))

lemma connPts (A : EtaleAlg B) :
    IsConnectedFAlg A.alg ↔ IsTransitiveGSet (FObj B A.alg) :=
  (connIso (eta B A.alg) (etaBij A) (gext fun φ => mapZero φ)).trans (connFun B _)

lemma stabCard {G : FinGroup} (H : Subgroup G) [Fintype G.Carrier] :
    subgroupCard H = Fintype.card {g // H.mem g = true} := by
  calc
    subgroupCard H = ∑ i : Fin G.order, if H.mem (G.toFin.symm i) = true then 1 else 0 :=
      fs (R := Nat) _
    _ = ∑ g : G.Carrier, if H.mem g = true then 1 else 0 :=
      Fintype.sum_equiv G.toFin.symm _ _ (fun _ => rfl)
    _ = _ := by rw [Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]

-- Count the orbit by its point list and the stabilizer by its membership function.
lemma degree {G : FinGroup} (S : GSet G) (tr : IsTransitiveGSet S)
    {n : Nat} (q : Fin n → S.Carrier) (hq : Function.Bijective q)
    (x : S.Carrier) (H : Subgroup G) (hs : ∀ g, H.mem g = true ↔ S.act g x = x) :
    n * subgroupCard H = G.order := by
  let : Fintype G.Carrier := Fintype.ofEquiv _ G.toFin.symm
  let : MulAction G.Carrier S.Carrier :=
    { smul := S.act
      one_smul := S.act_one
      mul_smul := S.act_mul }
  let u : Fin n → MulAction.orbit G.Carrier x :=
    fun i => ⟨q i, MulAction.mem_orbit_iff.mpr (tr.2 x (q i))⟩
  have hu : Function.Bijective u := by
    refine ⟨fun i j e => hq.1 (congrArg Subtype.val e), fun y => ?_⟩
    obtain ⟨i, hi⟩ := hq.2 y.val
    exact ⟨i, Subtype.ext hi⟩
  let v : {g // H.mem g = true} ≃ ↥(MulAction.stabilizer G.Carrier x) :=
    Equiv.subtypeEquivRight fun g => hs g
  let e := ((Equiv.ofBijective u hu).prodCongr v).trans
    ((MulAction.orbitProdStabilizerEquivGroup G.Carrier x).trans G.toFin)
  have he := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at he
  rw [stabCard]
  exact he

lemma stabEmb (E : IntermSubalg B) (g : B.G.Carrier) :
    FixesSubalg E g ↔ (FObj B E.etale.alg).act g E.emb = E.emb := by
  constructor
  · exact fun h => fext h
  · exact fun h a => congrArg (fun φ : FAlgHom E.etale.alg B.ΩAlg => φ.toFun a) h

-- An element fixed by the stabilizer defines a function on the orbit.
lemma extendFixed (S : GSet B.G) (tr : IsTransitiveGSet S) (x : S.Carrier)
    (z : B.Ω.Carrier) (hz : ∀ g, S.act g x = x → B.act g z = z) :
    ∃ f : GSetHom S B.ΩGSet, f.toFun x = z := by
  choose rep hrep using tr.2 x
  have agree (g h : B.G.Carrier) (e : S.act g x = S.act h x) : B.act g z = B.act h z := by
    have he : S.act (B.G.mul h⁻¹ g) x = x := by rw [S.act_mul, e, undo]
    have eq := hz _ he
    rw [B.act_mul] at eq
    exact (redo B.ΩGSet h (B.act g z)).symm.trans (congrArg (B.act h) eq)
  refine ⟨⟨fun y => B.act (rep y) z, ?_⟩, hz _ (hrep x)⟩
  intro g y
  exact (agree (rep (S.act g y)) (B.G.mul g (rep y))
    (by rw [hrep, S.act_mul, hrep])).trans (B.act_mul _ _ _)

lemma fixedImage (E : IntermSubalg B) (H : Subgroup B.G)
    (hm : ∀ g, H.mem g = true ↔ FixesSubalg E g) (z : B.Ω.Carrier) :
    FixedBy H z ↔ E.inImage z := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := extendFixed (B := B) _ ((connPts E.etale).mp E.conn) E.emb z
      (fun g hg => hz g ((hm g).mpr ((stabEmb E g).mpr hg)))
    obtain ⟨a, rfl⟩ := (etaBij E.etale).2 f
    exact ⟨a, hf⟩
  · rintro ⟨a, rfl⟩ g hg
    exact (hm g).mp hg a

lemma embDegree (E : IntermSubalg B) (H : Subgroup B.G)
    (hm : ∀ g, H.mem g = true ↔ FixesSubalg E g) :
    E.etale.dim * subgroupCard H = B.G.order :=
  degree _ ((connPts E.etale).mp E.conn) E.etale.pts
    ⟨ptsInj _, ptsSurj _⟩ E.emb H (fun g => (hm g).trans (stabEmb E g))

lemma normalStable (E : IntermSubalg B) (H : Subgroup B.G)
    (hm : ∀ g, H.mem g = true ↔ FixesSubalg E g) :
    IsGStable E ↔ IsNormalSubgroup H := by
  constructor
  · intro st g h hh
    apply (hm _).mpr
    intro a
    have hfix := (fixedImage E H hm _).mpr (st g⁻¹ _ ⟨a, rfl⟩) h hh
    rw [B.act_mul, B.act_mul]
    change B.act g (B.act h (B.act g⁻¹ (E.emb.toFun a))) = _
    rw [hfix]
    exact redo B.ΩGSet g _
  · intro norm g x hx
    apply (fixedImage E H hm _).mp
    intro h hh
    have hc : H.mem (g⁻¹ * h * g) = true := by
      have e : H.mem (g⁻¹ * h * (g⁻¹)⁻¹) = true := norm g⁻¹ h hh
      rwa [inv_inv] at e
    have e : B.act (B.G.mul (B.G.mul g⁻¹ h) g) x = x :=
      (fixedImage E H hm x).mpr hx _ hc
    rw [B.act_mul, B.act_mul] at e
    exact (redo B.ΩGSet g (B.act h (B.act g x))).symm.trans (congrArg (B.act g) e)

lemma getStab (E : IntermSubalg B) :
    ∃ H : Subgroup B.G, ∀ g, H.mem g = true ↔ FixesSubalg E g := by
  classical
  let m (g : B.G.Carrier) := if FixesSubalg E g then true else false
  have hm (g : B.G.Carrier) : m g = true ↔ FixesSubalg E g := by simp [m]
  refine ⟨⟨m, (hm _).mpr (fun _ => B.act_one _), ?_, ?_⟩, hm⟩
  · intro g h hg hh
    apply (hm _).mpr
    intro a
    rw [B.act_mul, (hm h).mp hh a, (hm g).mp hg a]
  · intro g hg
    apply (hm _).mpr
    intro a
    exact (congrArg (B.act g⁻¹) ((hm g).mp hg a).symm).trans (undo B.ΩGSet g _)

lemma cosets {G : FinGroup} (H : Subgroup G) :
    ∃ (S : FinGSet G) (x : Fin S.card), IsTransitiveGSet S.toGSet ∧
      ∀ g, S.act g x = x ↔ H.mem g = true := by
  classical
  let K : _root_.Subgroup G.Carrier :=
    { carrier := {g | H.mem g = true}
      one_mem' := H.mem_one
      mul_mem' := H.mem_mul _ _
      inv_mem' := H.mem_inv _ }
  let : Fintype G.Carrier := Fintype.ofEquiv _ G.toFin.symm
  let : Fintype (G.Carrier ⧸ K) := Fintype.ofSurjective
    (QuotientGroup.mk (s := K)) QuotientGroup.mk_surjective
  let e := Fintype.equivFin (G.Carrier ⧸ K)
  let S : FinGSet G :=
    { card := Fintype.card (G.Carrier ⧸ K)
      act := fun g i => e (g • e.symm i)
      act_one := by
        intro i
        change e ((1 : G.Carrier) • e.symm i) = i
        rw [one_smul, e.apply_symm_apply]
      act_mul := by
        intro g h i
        change e ((g * h) • e.symm i) = e (g • e.symm (e (h • e.symm i)))
        rw [e.symm_apply_apply, mul_smul] }
  let x := e (QuotientGroup.mk 1)
  refine ⟨S, x, ⟨⟨x⟩, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨g, h⟩ := MulAction.exists_smul_eq G.Carrier (e.symm i) (e.symm j)
    exact ⟨g, (congrArg e h).trans (e.apply_symm_apply j)⟩
  · intro g
    change e (g • e.symm (e (QuotientGroup.mk 1))) = e (QuotientGroup.mk 1) ↔ _
    rw [e.symm_apply_apply, e.injective.eq_iff, eq_comm]
    change QuotientGroup.mk (s := K) 1 = QuotientGroup.mk (g * 1) ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
    rfl

lemma atPoint (B : GaloisBase) (S : FinGSet B.G) (x : Fin S.card)
    (tr : IsTransitiveGSet S.toGSet) :
    ∃ E : IntermSubalg B, E.etale.dim = S.card ∧
      ∀ g, FixesSubalg E g ↔ S.act g x = x := by
  obtain ⟨⟨A, ha, hd⟩, hinj, _⟩ := finiteAlg B S
  cases A with
  | mk C n b c exp uniq p inv r l =>
    change C = _ at ha
    subst C
    let A : EtaleAlg B := ⟨_, n, b, c, exp, uniq, p, inv, r, l⟩
    let evx := eps B S.toGSet
    let E : IntermSubalg B := ⟨A, (connFun B _).mpr tr, evx.toFun x⟩
    refine ⟨E, hd, fun g => ?_⟩
    rw [stabEmb]
    change (FObj B (AObj B S.toGSet)).act g (evx.toFun x) = evx.toFun x ↔ _
    rw [← evx.map_act]
    exact hinj.eq_iff

lemma fromSubgroup (B : GaloisBase) (H : Subgroup B.G) :
    ∃ E : IntermSubalg B, ∀ g, H.mem g = true ↔ FixesSubalg E g := by
  obtain ⟨S, x, tr, hs⟩ := cosets H
  obtain ⟨E, _, he⟩ := atPoint B S x tr
  exact ⟨E, fun g => ((he g).trans (hs g)).symm⟩

lemma fullDim (B : GaloisBase) : ∃ E : IntermSubalg B, E.etale.dim = B.G.order := by
  let e := B.G.toFin
  let S : FinGSet B.G :=
    { card := B.G.order
      act := fun g i => e (g * e.symm i)
      act_one := by
        intro i
        change e (1 * e.symm i) = i
        rw [one_mul, e.apply_symm_apply]
      act_mul := by
        intro g h i
        change e (g * h * e.symm i) = e (g * e.symm (e (h * e.symm i)))
        rw [e.symm_apply_apply, mul_assoc] }
  have tr : IsTransitiveGSet S.toGSet := by
    refine ⟨⟨e 1⟩, fun x y => ⟨e.symm y * (e.symm x)⁻¹, ?_⟩⟩
    change e (e.symm y * (e.symm x)⁻¹ * e.symm x) = y
    rw [mul_assoc, inv_mul_cancel, mul_one, e.apply_symm_apply]
  obtain ⟨E, h, _⟩ := atPoint B S (e 1) tr
  exact ⟨E, h⟩

-- The extension of order four is written in the basis 1, t with t² = t + 1.
def two : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  inv := id
  zero_ne_one := Bool.false_ne_true
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  add_left_neg := Bool.xor_self
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_comm := Bool.and_comm
  left_distrib := by rintro (_|_) (_|_) (_|_) <;> rfl
  mul_inv_cancel := by rintro (_|_) h; exact (h rfl).elim; rfl

def plusPair (x y : Bool × Bool) : Bool × Bool :=
  (x.1 ^^ y.1, x.2 ^^ y.2)

def timesFour (x y : Bool × Bool) : Bool × Bool :=
  ((x.1 && y.1) ^^ (x.2 && y.2),
    (x.1 && y.2) ^^ (x.2 && y.1) ^^ (x.2 && y.2))

def barFour (x : Bool × Bool) : Bool × Bool := (x.1 ^^ x.2, x.2)

def four : FieldData where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := plusPair
  neg := id
  mul := timesFour
  inv := barFour
  zero_ne_one := fun h => Bool.false_ne_true (congrArg Prod.fst h)
  add_assoc := fun _ _ _ => Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  zero_add := fun _ => Prod.ext (Bool.false_xor _) (Bool.false_xor _)
  add_comm := fun _ _ => Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
  add_left_neg := fun _ => Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  mul_assoc := by
    rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  one_mul := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_comm := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  left_distrib := by
    rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  mul_inv_cancel := by
    rintro ⟨_|_, _|_⟩ h
    · exact (h rfl).elim
    all_goals rfl

def flips : FinGroup where
  Carrier := Bool
  order := 2
  toFin := finTwoEquiv.symm
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := Bool.xor_assoc
  one_mul := Bool.false_xor
  mul_left_inv := Bool.xor_self

def flipAct (g : Bool) (x : Bool × Bool) : Bool × Bool :=
  if g then barFour x else x

-- For an involution σ the matrix a I + b Pσ squares to the identity
-- when a² + b² = 1 and ab + ba = 0. This includes the fixed points of σ.
def mix {R : Type} [CommRing R] {n : Nat} (a b : R) (σ : Fin n → Fin n)
    (i j : Fin n) : R :=
  (if i = j then a else 0) + (if σ i = j then b else 0)

lemma mixApply {R : Type} [CommRing R] {n : Nat} (a b : R) (σ : Fin n → Fin n)
    (i : Fin n) (f : Fin n → R) :
    (∑ j, mix a b σ i j * f j) = a * f i + b * f (σ i) := by
  simp only [mix, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]

lemma mixSq {R : Type} [CommRing R] {n : Nat} (a b : R) (σ : Fin n → Fin n)
    (hσ : ∀ i, σ (σ i) = i) (hs : a * a + b * b = 1)
    (hp : a * b + b * a = 0) (i k : Fin n) :
    (∑ j, mix a b σ i j * mix a b σ j k) = if i = k then 1 else 0 := by
  rw [mixApply a b σ i (fun j => mix a b σ j k)]
  simp only [mix, hσ, mul_add]
  rw [add_comm (b * _) (b * _), add_add_add_comm]
  split_ifs <;> simp only [mul_zero, hs, hp, add_zero]

def quad : GaloisBase where
  F := two
  Ω := four
  G := flips
  incl := fun c => (c, false)
  incl_zero := rfl
  incl_one := rfl
  incl_add := by rintro (_|_) (_|_) <;> rfl
  incl_mul := by rintro (_|_) (_|_) <;> rfl
  act := flipAct
  act_one := fun _ => rfl
  act_mul := by rintro (_|_) (_|_) ⟨_|_, _|_⟩ <;> rfl
  act_add := by rintro (_|_) ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  act_mul_ring := by rintro (_|_) ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  act_incl := by rintro (_|_) (_|_) <;> rfl
  fixed_eq_F := by
    intro x
    constructor
    · intro h
      have he := h true
      rcases x with ⟨c, _|_⟩
      · exact ⟨c, rfl⟩
      · cases c
        · exact (Bool.false_ne_true (congrArg Prod.fst he).symm).elim
        · exact (Bool.false_ne_true (congrArg Prod.fst he)).elim
    · rintro ⟨c, rfl⟩ g
      cases c <;> cases g <;> rfl
  descent := by
    intro S
    let σ := S.act true
    have hσ (i : Fin S.card) : σ (σ i) = i :=
      (S.act_mul true true i).symm.trans (S.act_one i)
    let a : four.Carrier := (false, true)
    let b : four.Carrier := (true, true)
    let M := mix a b σ
    have sq (i k : Fin S.card) :
        finSum four.zero four.add (fun j => four.mul (M i j) (M j k)) =
          if i = k then four.one else four.zero :=
      (fsk _).trans (mixSq a b σ hσ rfl rfl i k)
    refine ⟨fun j i => M i j, M, ?_, sq, sq⟩
    intro j g i
    cases g
    · change M (S.act flips.one i) j = M i j
      rw [S.act_one]
    · change mix a b σ (σ i) j = flipAct true (mix (R := four.Carrier) a b σ i j)
      unfold mix
      rw [hσ]
      split_ifs <;> rfl

-- The dual numbers over the two-element field.
def dual : FAlg quad.F where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := plusPair
  neg := id
  mul := fun x y => (x.1 && y.1, (x.1 && y.2) ^^ (x.2 && y.1))
  smul := fun c x => (c && x.1, c && x.2)
  add_assoc := four.add_assoc
  zero_add := four.zero_add
  add_comm := four.add_comm
  add_left_neg := four.add_left_neg
  mul_assoc := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  one_mul := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_comm := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  left_distrib := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  one_smul := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_smul := by rintro (_|_) (_|_) ⟨_|_, _|_⟩ <;> rfl
  smul_add := by rintro (_|_) ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  add_smul := by rintro (_|_) (_|_) ⟨_|_, _|_⟩ <;> rfl
  smul_mul_assoc := by rintro (_|_) ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl

def residue : FAlgHom dual quad.ΩAlg where
  toFun x := (x.1, false)
  map_one := rfl
  map_add := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  map_mul := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  map_smul := by rintro (_|_) ⟨_|_, _|_⟩ <;> rfl

def infinitesimal : dual.Carrier := (false, true)

lemma infNonzero : infinitesimal ≠ dual.zero :=
  fun h => Bool.false_ne_true (congrArg Prod.snd h).symm

lemma infSq : dual.mul infinitesimal infinitesimal = dual.zero := rfl

lemma nilKernel {A : FAlg B.F} (φ : FAlgHom A B.ΩAlg) (x : A.Carrier)
    (hx : A.mul x x = A.zero) : φ.toFun x = B.Ω.zero := by
  by_contra h
  apply h
  apply cancelK h
  exact (φ.map_mul x x).symm.trans ((congrArg φ.toFun hx).trans
    ((mapZero φ).trans (mul_zero (φ.toFun x)).symm))

lemma onlyResidue (φ : FAlgHom dual quad.ΩAlg) : φ = residue := by
  apply fext
  rintro ⟨c, d⟩
  have e : (c, d) = dual.add (dual.smul c dual.one) (dual.smul d infinitesimal) := by
    cases c <;> cases d <;> rfl
  have eq (u v : quad.F.Carrier) :
      φ.toFun (dual.add (dual.smul u dual.one) (dual.smul v infinitesimal)) =
      residue.toFun (dual.add (dual.smul u dual.one) (dual.smul v infinitesimal)) := by
    rw [φ.map_add, φ.map_smul, φ.map_smul, φ.map_one, nilKernel φ _ infSq,
      residue.map_add, residue.map_smul, residue.map_smul, residue.map_one,
      nilKernel residue _ infSq]
  exact (congrArg φ.toFun e).trans ((eq c d).trans (congrArg residue.toFun e).symm)

lemma nilObstruction {A : FAlg B.F} (x : A.Carrier) (hne : x ≠ A.zero)
    (hx : A.mul x x = A.zero) : ¬ Function.Injective (eta B A).toFun := by
  intro hinj
  exact hne (hinj (gext fun φ => (nilKernel φ x hx).trans (mapZero φ).symm))

end OMA.S_mo_481032.Work

open OMA.S_mo_481032 OMA.S_mo_481032.Work

theorem OMA.solution : type_of% @OMA.S_mo_481032.main := by
  refine ⟨fun B => ⟨fun A => ⟨⟨ptsInj A, ptsSurj A⟩, etaBij A⟩,
    finiteAlg B, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, ?_⟩
  · intro B
    refine ⟨connPts, fun E => ?_, fun H => ?_⟩
    · obtain ⟨H, hm⟩ := getStab E
      exact ⟨H, hm, fixedImage E H hm, embDegree E H hm, normalStable E H hm⟩
    · obtain ⟨E, hm⟩ := fromSubgroup B H
      exact ⟨E, fun z => (fixedImage E H hm z).symm, fun g => (hm g).symm, embDegree E H hm⟩
  · exact ⟨quad, rfl, fullDim quad, dual, ⟨infinitesimal, infNonzero, infSq⟩,
      ⟨residue, onlyResidue⟩, nilObstruction (B := quad) infinitesimal infNonzero infSq⟩
