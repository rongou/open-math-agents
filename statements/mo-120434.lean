import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_120434

/-! ### 1. Discrete `ℤ̂`-Modules (Frobenius Actions), Coinvariants, and Continuous `H^1` -/

/-- A discrete `Gal(k̄/k) ≅ ℤ̂`-module: an abelian group equipped with a Frobenius
    automorphism `frob` such that every element has finite orbit (`frob^[n] x = x` for some `n ≥ 1`). -/
structure FrobMod.{u} where
  carrier : Type u
  instAddCommGroup : AddCommGroup carrier
  frob : carrier →+ carrier
  frobInv : carrier →+ carrier
  left_inv : ∀ x, frobInv (frob x) = x
  right_inv : ∀ x, frob (frobInv x) = x
  discrete : ∀ x, ∃ n : ℕ, 0 < n ∧ (frob^[n]) x = x

instance frobModAddCommGroup (M : FrobMod) : AddCommGroup M.carrier := M.instAddCommGroup

/-- A `Gal(k̄/k)`-equivariant homomorphism of discrete `ℤ̂`-modules. -/
structure FrobHom (M N : FrobMod) where
  toAddHom : M.carrier →+ N.carrier
  comm_frob : ∀ x, toAddHom (M.frob x) = N.frob (toAddHom x)

/-- Frobenius invariants `H^0(k, M) = M^{frob} = ker(frob - id)`. -/
def FrobH0 (M : FrobMod) : Type _ :=
  { x : M.carrier // M.frob x = x }

/-- The endomorphism `frob - id : M → M`. -/
def frobSubId (M : FrobMod) (x : M.carrier) : M.carrier :=
  M.frob x - x

/-- Equivalence relation defining Frobenius coinvariants `M_{frob} = M / (frob - id)M`. -/
def coinvarSetoid (M : FrobMod) : Setoid M.carrier where
  r x y := ∃ z : M.carrier, x - y = frobSubId M z
  iseqv :=
    { refl := fun x => ⟨0, by unfold frobSubId; rw [map_zero, sub_self, sub_zero]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨-z, by
        unfold frobSubId at *
        rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub (M.frob z) z, ← hz, neg_sub]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by
        unfold frobSubId at *
        rw [map_add, add_sub_add_comm, ← hu, ← hv, sub_add_sub_cancel]⟩ }

/-- Frobenius coinvariants `M_{frob} = M / (frob - id)M` as an abelian group. -/
def Coinvar (M : FrobMod) : Type _ := Quotient (coinvarSetoid M)

instance coinvarAddCommGroup (M : FrobMod) : AddCommGroup (Coinvar M) :=
  letI : Zero (Coinvar M) := ⟨Quotient.mk (coinvarSetoid M) 0⟩
  letI : Add (Coinvar M) :=
    ⟨Quotient.lift₂ (fun x y => Quotient.mk (coinvarSetoid M) (x + y)) (by
      intro x₁ y₁ x₂ y₂ ⟨u, hu⟩ ⟨v, hv⟩
      apply Quotient.sound
      refine ⟨u + v, ?_⟩
      unfold frobSubId at *
      rw [add_sub_add_comm, hu, hv, map_add, add_sub_add_comm])⟩
  letI : Neg (Coinvar M) :=
    ⟨Quotient.lift (fun x => Quotient.mk (coinvarSetoid M) (-x)) (by
      intro x₁ x₂ ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨-u, ?_⟩
      unfold frobSubId at *
      have h2 : ∀ a b : M.carrier, -a - -b = -(a - b) := fun a b => by
        rw [neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      rw [map_neg, h2, h2, hu])⟩
  { zero := 0
    add := (· + ·)
    nsmul := nsmulRec
    neg := Neg.neg
    zsmul := zsmulRec
    add_assoc := fun a b c => by
      induction a using Quotient.ind with | _ x =>
      induction b using Quotient.ind with | _ y =>
      induction c using Quotient.ind with | _ z =>
      exact congrArg (Quotient.mk (coinvarSetoid M)) (add_assoc x y z)
    zero_add := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk (coinvarSetoid M)) (zero_add x)
    add_zero := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk (coinvarSetoid M)) (add_zero x)
    neg_add_cancel := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk (coinvarSetoid M)) (neg_add_cancel x)
    add_comm := fun a b => by
      induction a using Quotient.ind with | _ x =>
      induction b using Quotient.ind with | _ y =>
      exact congrArg (Quotient.mk (coinvarSetoid M)) (add_comm x y) }

/-- Torsion subgroup of an abelian group `G`: `{ g : G // ∃ n : ℕ, 0 < n ∧ n • g = 0 }`. -/
def TorsSub (G : Type*) [AddCommGroup G] : Type _ :=
  { g : G // ∃ n : ℕ, 0 < n ∧ n • g = 0 }

/-- A discrete `ℤ̂`-module has torsion coinvariants if every element of `Coinvar M` is torsion. -/
def IsTorsionCoinvar (M : FrobMod) : Prop :=
  ∀ c : Coinvar M, ∃ n : ℕ, 0 < n ∧ n • c = 0

/-- Iterated Frobenius norm `N_k(x) = ∑_{j=0}^{k-1} frob^[j](x)`. -/
def frobNorm (M : FrobMod) : ℕ → M.carrier → M.carrier
  | 0, _ => 0
  | k + 1, x => frobNorm M k x + (M.frob^[k]) x

/-- Continuous 1-cocycles `Z^1_cont(ℤ̂, M)` represented by their value `x = c(Frob) ∈ M`
    at the topological generator `Frob ∈ ℤ̂`: `c` extends continuously to `ℤ̂` iff it factors
    through `ℤ/Nℤ` for some `N ≥ 1`, i.e., `frob^[N](x) = x` and `N_N(x) = 0`. -/
def ContZ1 (M : FrobMod) : Type _ :=
  { x : M.carrier // ∃ N : ℕ, 0 < N ∧ (M.frob^[N]) x = x ∧ frobNorm M N x = 0 }

/-- Equivalence relation on continuous 1-cocycles modulo 1-coboundaries `(frob - id) M`. -/
def contH1Setoid (M : FrobMod) : Setoid (ContZ1 M) where
  r x y := ∃ z : M.carrier, x.1 - y.1 = frobSubId M z
  iseqv :=
    { refl := fun x => ⟨0, by unfold frobSubId; rw [map_zero, sub_self, sub_zero]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨-z, by
        unfold frobSubId at *
        rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub (M.frob z) z, ← hz, neg_sub]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by
        unfold frobSubId at *
        rw [map_add, add_sub_add_comm, ← hu, ← hv, sub_add_sub_cancel]⟩ }

/-- Continuous first Galois cohomology `H^1_cont(k, M) = Z^1_cont(ℤ̂, M) / B^1(ℤ̂, M)`. -/
def ContH1 (M : FrobMod) : Type _ := Quotient (contH1Setoid M)

/-- Canonical map `H^1_cont(k, M) → (M_{frob})_tors` sending `[c]` to `[c(Frob)]`. -/
def contH1ToCoinvarTors (M : FrobMod) : ContH1 M → TorsSub (Coinvar M) :=
  Quotient.lift
    (fun x => ⟨Quotient.mk (coinvarSetoid M) x.1, by
      rcases x.2 with ⟨N, hN, _, hnorm⟩
      refine ⟨N, hN, ?_⟩
      have haux : ∀ k : ℕ, ∃ z : M.carrier, frobNorm M k x.1 - k • x.1 = frobSubId M z := by
        intro k
        induction k with
        | zero =>
          refine ⟨0, ?_⟩
          unfold frobNorm frobSubId
          rw [zero_nsmul, sub_self, map_zero, sub_self]
        | succ k ih =>
          rcases ih with ⟨z, hz⟩
          have hpow : ∀ m : ℕ, ∃ w : M.carrier, (M.frob^[m]) x.1 - x.1 = frobSubId M w := by
            intro m
            induction m with
            | zero => exact ⟨0, by unfold frobSubId; rw [Function.iterate_zero, id_eq, sub_self, map_zero, sub_self]⟩
            | succ m ihm =>
              rcases ihm with ⟨w, hw⟩
              refine ⟨w + (M.frob^[m]) x.1, ?_⟩
              unfold frobSubId at *
              rw [Function.iterate_succ_apply', map_add, add_sub_add_comm, ← hw, add_comm]
              exact (sub_add_sub_cancel _ _ _).symm
          rcases hpow k with ⟨w, hw⟩
          refine ⟨z + w, ?_⟩
          change (frobNorm M k x.1 + (M.frob^[k]) x.1) - (k + 1) • x.1 = frobSubId M (z + w)
          unfold frobSubId at hz hw ⊢
          rw [succ_nsmul, add_sub_add_comm, hz, hw, map_add, add_sub_add_comm]
      rcases haux N with ⟨z, hz⟩
      rw [hnorm, zero_sub] at hz
      let q : M.carrier → Coinvar M := Quotient.mk (coinvarSetoid M)
      have h0 : ∀ m : ℕ, q (m • x.1) = m • q x.1 := by
        intro m
        induction m with
        | zero => rw [zero_nsmul, zero_nsmul]; rfl
        | succ m ihm =>
          rw [succ_nsmul, succ_nsmul, ← ihm]
          rfl
      change N • q x.1 = q 0
      rw [← h0 N]
      apply Quotient.sound
      refine ⟨-z, ?_⟩
      unfold frobSubId at hz ⊢
      rw [sub_zero, map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub (M.frob z) z,
        ← hz, neg_neg]⟩)
    (by
      intro x y hxy
      apply Subtype.ext
      exact Quotient.sound hxy)

/-- Induced map on continuous `H^1` for a `FrobHom`. -/
def contH1Map {M N : FrobMod} (f : FrobHom M N) : ContH1 M → ContH1 N :=
  Quotient.lift
    (fun x => Quotient.mk (contH1Setoid N) ⟨f.toAddHom x.1, by
      rcases x.2 with ⟨K, hK, hfix, hnorm⟩
      have hiter : ∀ k : ℕ, f.toAddHom ((M.frob^[k]) x.1) = (N.frob^[k]) (f.toAddHom x.1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f.comm_frob, ih]
      have hnorm_map : ∀ k : ℕ, f.toAddHom (frobNorm M k x.1) = frobNorm N k (f.toAddHom x.1) := by
        intro k
        induction k with
        | zero => exact map_zero f.toAddHom
        | succ k ih =>
          unfold frobNorm
          rw [map_add, ih, hiter k]
      refine ⟨K, hK, ?_, ?_⟩
      · rw [← hiter K, hfix]
      · rw [← hnorm_map K, hnorm, map_zero]⟩)
    (by
      intro x y ⟨z, hz⟩
      apply Quotient.sound
      refine ⟨f.toAddHom z, ?_⟩
      unfold frobSubId at *
      rw [← map_sub, hz, map_sub, f.comm_frob])

/-- The zero class in `ContH1 M`. -/
def contH1Zero (M : FrobMod) : ContH1 M :=
  Quotient.mk (contH1Setoid M) ⟨0, ⟨1, Nat.one_pos, map_zero M.frob, by
    change 0 + (M.frob^[0]) 0 = 0; rw [Function.iterate_zero, id_eq, add_zero]⟩⟩

/-- Induced map on `H^0` for a `FrobHom`. -/
def frobH0Map {M N : FrobMod} (f : FrobHom M N) (x : FrobH0 M) : FrobH0 N :=
  ⟨f.toAddHom x.1, by rw [← f.comm_frob, x.2]⟩

/-- Short exact sequence `0 → A →[ι] B →[π] C → 0` of discrete `ℤ̂`-modules
    (modeling `0 → J(F_{k̄}) → J(𝔸_{k̄}) → J(𝔸_{k̄})/J(F_{k̄}) → 0`). -/
structure ShortExactFrob {A B C : FrobMod} (ι : FrobHom A B) (π : FrobHom B C) : Prop where
  inj : Function.Injective ι.toAddHom
  exact : ∀ y : B.carrier, π.toAddHom y = 0 ↔ ∃ x : A.carrier, ι.toAddHom x = y
  surj : Function.Surjective π.toAddHom

/-! ### 2. Restricted Product `J(𝔸_{k̄}) = ∏'_v (J(F_v ⊗ k̄), J(O_v ⊗ k̄))` -/

/-- A `frob`-stable integral submodule `U_v ≤ M_v` at a place `v`. -/
structure IntegralSub (M : FrobMod) where
  mem : M.carrier → Prop
  zero_mem : mem 0
  add_mem : ∀ {x y}, mem x → mem y → mem (x + y)
  neg_mem : ∀ {x}, mem x → mem (-x)
  frob_mem : ∀ {x}, mem x → mem (M.frob x)
  frobInv_mem : ∀ {x}, mem x → mem (M.frobInv x)

/-- Lang's surjectivity condition on an integral submodule `U_v`: `frob - id : U_v → U_v` is surjective. -/
def HasLangSurj {M : FrobMod} (U : IntegralSub M) : Prop :=
  ∀ x : M.carrier, U.mem x → ∃ y : M.carrier, U.mem y ∧ frobSubId M y = x

/-- Carrier of the restricted product `∏'_{v ∈ I} (M_v, U_v)`: families with finite
    support outside `U_v` and uniformly bounded Frobenius period. -/
def RestrictedProdCarrier {I : Type*} (M : I → FrobMod) (U : ∀ v : I, IntegralSub (M v)) : Type _ :=
  { x : ∀ v : I, (M v).carrier //
    (∃ S : List I, ∀ v : I, v ∉ S → (U v).mem (x v)) ∧
    (∃ n : ℕ, 0 < n ∧ ∀ v : I, ((M v).frob^[n]) (x v) = x v) }

instance restrictedProdAddCommGroup {I : Type*} (M : I → FrobMod)
    (U : ∀ v : I, IntegralSub (M v)) : AddCommGroup (RestrictedProdCarrier M U) :=
  letI : Zero (RestrictedProdCarrier M U) :=
    ⟨⟨fun _ => 0, ⟨[], fun v _ => (U v).zero_mem⟩, ⟨1, Nat.one_pos, fun v => map_zero (M v).frob⟩⟩⟩
  letI : Add (RestrictedProdCarrier M U) :=
    ⟨fun x y => ⟨fun v => x.1 v + y.1 v,
      by
        rcases x.2.1 with ⟨Sx, hSx⟩
        rcases y.2.1 with ⟨Sy, hSy⟩
        refine ⟨Sx ++ Sy, fun v hv => (U v).add_mem
          (hSx v (fun h => hv (List.mem_append_left Sy h)))
          (hSy v (fun h => hv (List.mem_append_right Sx h)))⟩,
      by
        rcases x.2.2 with ⟨nx, hnx, hfx⟩
        rcases y.2.2 with ⟨ny, hny, hfy⟩
        refine ⟨nx * ny, Nat.mul_pos hnx hny, fun v => ?_⟩
        have hiter_add : ∀ k : ℕ, ∀ a b : (M v).carrier,
            ((M v).frob^[k]) (a + b) = ((M v).frob^[k]) a + ((M v).frob^[k]) b := by
          intro k a b
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
        have hiter_mul : ∀ p q : ℕ, ∀ a : (M v).carrier,
            ((M v).frob^[p]) a = a → ((M v).frob^[p * q]) a = a := by
          intro p q a ha
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, ha, ih]
        rw [hiter_add, hiter_mul nx ny (x.1 v) (hfx v),
          Nat.mul_comm nx ny, hiter_mul ny nx (y.1 v) (hfy v)]⟩⟩
  letI : Neg (RestrictedProdCarrier M U) :=
    ⟨fun x => ⟨fun v => -x.1 v,
      by
        rcases x.2.1 with ⟨S, hS⟩
        exact ⟨S, fun v hv => (U v).neg_mem (hS v hv)⟩,
      by
        rcases x.2.2 with ⟨n, hn, hf⟩
        refine ⟨n, hn, fun v => ?_⟩
        have hiter_neg : ∀ k : ℕ, ∀ a : (M v).carrier,
            ((M v).frob^[k]) (-a) = -((M v).frob^[k]) a := by
          intro k a
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
        rw [hiter_neg, hf v]⟩⟩
  { zero := 0
    add := (· + ·)
    nsmul := nsmulRec
    neg := Neg.neg
    zsmul := zsmulRec
    add_assoc := fun x y z => Subtype.ext (funext fun v => add_assoc (x.1 v) (y.1 v) (z.1 v))
    zero_add := fun x => Subtype.ext (funext fun v => zero_add (x.1 v))
    add_zero := fun x => Subtype.ext (funext fun v => add_zero (x.1 v))
    neg_add_cancel := fun x => Subtype.ext (funext fun v => neg_add_cancel (x.1 v))
    add_comm := fun x y => Subtype.ext (funext fun v => add_comm (x.1 v) (y.1 v)) }

/-- Restricted product `∏'_{v ∈ I} (M_v, U_v)` as a discrete `ℤ̂`-module. -/
def RestrictedProd {I : Type*} (M : I → FrobMod) (U : ∀ v : I, IntegralSub (M v)) : FrobMod where
  carrier := RestrictedProdCarrier M U
  instAddCommGroup := inferInstance
  frob :=
    { toFun := fun x => ⟨fun v => (M v).frob (x.1 v),
        by
          rcases x.2.1 with ⟨S, hS⟩
          exact ⟨S, fun v hv => (U v).frob_mem (hS v hv)⟩,
        by
          rcases x.2.2 with ⟨n, hn, hf⟩
          refine ⟨n, hn, fun v => ?_⟩
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hf v]⟩
      map_zero' := Subtype.ext (funext fun v => map_zero (M v).frob)
      map_add' := fun x y => Subtype.ext (funext fun v => map_add (M v).frob (x.1 v) (y.1 v)) }
  frobInv :=
    { toFun := fun x => ⟨fun v => (M v).frobInv (x.1 v),
        by
          rcases x.2.1 with ⟨S, hS⟩
          exact ⟨S, fun v hv => (U v).frobInv_mem (hS v hv)⟩,
        by
          rcases x.2.2 with ⟨n, hn, hf⟩
          refine ⟨n, hn, fun v => ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
          rw [Function.iterate_succ_apply, (M v).right_inv]
          have h1 := congrArg (M v).frobInv (hf v)
          rw [Function.iterate_succ_apply', (M v).left_inv] at h1
          exact h1⟩
      map_zero' := Subtype.ext (funext fun v => map_zero (M v).frobInv)
      map_add' := fun x y => Subtype.ext (funext fun v => map_add (M v).frobInv (x.1 v) (y.1 v)) }
  left_inv x := Subtype.ext (funext fun v => (M v).left_inv (x.1 v))
  right_inv x := Subtype.ext (funext fun v => (M v).right_inv (x.1 v))
  discrete x := by
    rcases x.2.2 with ⟨n, hn, hf⟩
    refine ⟨n, hn, ?_⟩
    have hiter : ∀ (f : RestrictedProdCarrier M U → RestrictedProdCarrier M U),
        (∀ y v, (f y).1 v = (M v).frob (y.1 v)) →
        ∀ k : ℕ, ∀ y : RestrictedProdCarrier M U, ∀ v : I,
          ((f^[k]) y).1 v = ((M v).frob^[k]) (y.1 v) := by
      intro f hfv k
      induction k with
      | zero => intro y v; rfl
      | succ k ih =>
        intro y v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfv, ih]
    apply Subtype.ext
    funext v
    rw [hiter _ (fun _ _ => rfl) n x v]
    exact hf v

/-- Direct sum `⨁_{v ∈ I} Coinvar (M v)` of local coinvariant groups. -/
def DirectSumCoinvar {I : Type*} (M : I → FrobMod) : Type _ :=
  { f : ∀ v : I, Coinvar (M v) // ∃ S : List I, ∀ v : I, v ∉ S → f v = 0 }

/-- Canonical projection `(∏'_v (M_v, U_v))_{frob} → ⨁_v (M_v)_{frob}` under Lang's surjectivity. -/
def restrictedCoinvarProj {I : Type*} (M : I → FrobMod) (U : ∀ v : I, IntegralSub (M v))
    (hLang : ∀ v : I, HasLangSurj (U v)) :
    Coinvar (RestrictedProd M U) → DirectSumCoinvar M :=
  Quotient.lift
    (fun x => ⟨fun v => Quotient.mk (coinvarSetoid (M v)) (x.1 v), by
      rcases x.2.1 with ⟨S, hS⟩
      refine ⟨S, fun v hv => ?_⟩
      rcases hLang v (x.1 v) (hS v hv) with ⟨y, _, hy⟩
      apply Quotient.sound
      refine ⟨y, ?_⟩
      rw [sub_zero, hy]⟩)
    (by
      intro x y ⟨z, hz⟩
      apply Subtype.ext
      funext v
      apply Quotient.sound
      refine ⟨z.1 v, ?_⟩
      unfold frobSubId at hz ⊢
      rw [sub_eq_add_neg, sub_eq_add_neg] at hz ⊢
      exact congrFun (congrArg Subtype.val hz) v)

/-! ### 3. Disconnected Constant Group Scheme Counterexample (`ℤ/mℤ` on Two Places) -/

/-- Constant `ℤ/mℤ` with trivial Frobenius action (`frob = id`). -/
def constZModFrob (m : ℕ) : FrobMod where
  carrier := ZMod m
  instAddCommGroup := inferInstance
  frob := AddMonoidHom.id (ZMod m)
  frobInv := AddMonoidHom.id (ZMod m)
  left_inv _ := rfl
  right_inv _ := rfl
  discrete _ := ⟨1, Nat.one_pos, rfl⟩

/-- Two-place product `ℤ/mℤ × ℤ/mℤ` with trivial Frobenius action. -/
def constZModProdFrob (m : ℕ) : FrobMod where
  carrier := ZMod m × ZMod m
  instAddCommGroup := inferInstance
  frob := AddMonoidHom.id (ZMod m × ZMod m)
  frobInv := AddMonoidHom.id (ZMod m × ZMod m)
  left_inv _ := rfl
  right_inv _ := rfl
  discrete _ := ⟨1, Nat.one_pos, rfl⟩

/-- Diagonal embedding `Δ : ℤ/mℤ → ℤ/mℤ × ℤ/mℤ`. -/
def diagZModHom (m : ℕ) : FrobHom (constZModFrob m) (constZModProdFrob m) where
  toAddHom :=
    { toFun := fun x => (x, x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm_frob _ := rfl

/-- Difference quotient `(x, y) ↦ y - x : ℤ/mℤ × ℤ/mℤ → ℤ/mℤ`. -/
def diffZModHom (m : ℕ) : FrobHom (constZModProdFrob m) (constZModFrob m) where
  toAddHom :=
    { toFun := fun p => p.2 - p.1
      map_zero' := sub_self 0
      map_add' := fun p q => add_sub_add_comm p.2 q.2 p.1 q.1 }
  comm_frob _ := rfl

/-! ### 4. Main Theorem -/

/-- Complete formula for `H^1(k, J(𝔸)/J(F))` over a finite field `k` (`Gal(k̄/k) ≅ ℤ̂`):
    1. (Continuous `H^1` Formula) For every discrete `ℤ̂`-module `M`, the canonical evaluation
       map `contH1ToCoinvarTors M : H^1_cont(k, M) → (M_{frob})_tors` is bijective.
    2. (6-Term Exact Sequence & Cokernel Formula) For any short exact sequence
       `0 → A →[ι] B →[π] C → 0` of discrete `ℤ̂`-modules (modeling
       `0 → J(F_{k̄}) → J(𝔸_{k̄}) → J(𝔸_{k̄})/J(F_{k̄}) → 0`), there is a connecting map
       `δ : H^0(k, C) → H^1_cont(k, A)` making
       `0 → H^0(k, A) → H^0(k, B) → H^0(k, C) →[δ] H^1_cont(k, A) → H^1_cont(k, B) → H^1_cont(k, C)`
       exact at every term; moreover, whenever `A_{frob}` is torsion, `H^1_cont(k, B) → H^1_cont(k, C)`
       is surjective, yielding `H^1_cont(k, C) ≅ H^1_cont(k, B) / im(H^1_cont(k, A))`.
    3. (Adelic Restricted-Product Decomposition under Lang's Surjectivity) Whenever every
       integral submodule `U_v ≤ M_v` satisfies Lang's surjectivity `(frob - id)(U_v) = U_v`,
       the canonical projection `restrictedCoinvarProj M U hLang` is a bijection
       `(∏'_v (M_v, U_v))_{frob} ≃ ⨁_v (M_v)_{frob}`, and when all local `H^1_cont(k, M_v)`
       vanish (with `A_{frob}` torsion), `H^1_cont(k, C)` vanishes.
    4. (Non-Vanishing Witness for Disconnected `J = ℤ/mℤ`, `m ≥ 2`) The 2-place sequence
       `0 → ℤ/mℤ →[Δ] ℤ/mℤ × ℤ/mℤ →[diff] ℤ/mℤ → 0` is short exact, yet `H^1_cont(k, C)`
       is nontrivial (contains a nonzero element). -/
theorem main :
    (∀ M : FrobMod, Function.Bijective (contH1ToCoinvarTors M)) ∧
    (∀ (A B C : FrobMod) (ι : FrobHom A B) (π : FrobHom B C),
      ShortExactFrob ι π →
      ∃ δ : FrobH0 C → ContH1 A,
        Function.Injective (frobH0Map ι) ∧
        (∀ y : FrobH0 B, (frobH0Map π y).1 = 0 ↔ ∃ x : FrobH0 A, frobH0Map ι x = y) ∧
        (∀ z : FrobH0 C, δ z = contH1Zero A ↔ ∃ y : FrobH0 B, frobH0Map π y = z) ∧
        (∀ a : ContH1 A, contH1Map ι a = contH1Zero B ↔ ∃ z : FrobH0 C, δ z = a) ∧
        (∀ b : ContH1 B, contH1Map π b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map ι a = b) ∧
        (IsTorsionCoinvar A → Function.Surjective (contH1Map π))) ∧
    (∀ (I : Type*) (M : I → FrobMod) (U : ∀ v : I, IntegralSub (M v))
      (hLang : ∀ v : I, HasLangSurj (U v)),
      (∃ E : ℕ, 0 < E ∧ ∀ v : I, ∀ w : (M v).carrier,
        (U v).mem w → (M v).frob w = w → E • w = 0) →
      Function.Bijective (restrictedCoinvarProj M U hLang) ∧
      (∀ (A C : FrobMod) (ι : FrobHom A (RestrictedProd M U))
        (π : FrobHom (RestrictedProd M U) C),
        ShortExactFrob ι π →
        IsTorsionCoinvar A →
        (∀ v : I, ∀ c : ContH1 (M v), c = contH1Zero (M v)) →
        ∀ c : ContH1 C, c = contH1Zero C)) ∧
    (∀ m : ℕ, 2 ≤ m →
      ShortExactFrob (diagZModHom m) (diffZModHom m) ∧
      ∃ c : ContH1 (constZModFrob m), c ≠ contH1Zero (constZModFrob m)) := by
  sorry

end OMA.S_mo_120434
