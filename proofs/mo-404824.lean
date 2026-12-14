import OMAStatements.S_mo_404824
import Mathlib
-- Credit: @pankajarm

namespace OMA.X177W3C
open OMA.S_mo_404824

instance instCR (R : CRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

instance instACG {R : CRing} (M : RMod R) : AddCommGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  @AddCommGroup.mk _ (AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg) M.add_comm

instance instMod {R : CRing} (M : RMod R) : Module R.carrier M.carrier :=
  letI : SMul R.carrier M.carrier := ⟨M.smul⟩
  Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul

theorem r_add (R : CRing) (a b : R.carrier) : R.add a b = a + b := rfl
theorem r_mul (R : CRing) (a b : R.carrier) : R.mul a b = a * b := rfl
theorem r_neg (R : CRing) (a : R.carrier) : R.neg a = -a := rfl
theorem r_one (R : CRing) : R.one = 1 := rfl
theorem r_zero (R : CRing) : R.zero = 0 := rfl
theorem m_add {R : CRing} (M : RMod R) (a b : M.carrier) : M.add a b = a + b := rfl
theorem m_smul {R : CRing} (M : RMod R) (c : R.carrier) (a : M.carrier) :
    M.smul c a = c • a := rfl
theorem m_zero {R : CRing} (M : RMod R) : M.zero = 0 := rfl

theorem natCast_eq (R : CRing) : ∀ n : ℕ, natCast R n = (n : R.carrier)
  | 0 => by rw [Nat.cast_zero]; rfl
  | n + 1 => by
    rw [Nat.cast_succ, ← natCast_eq R n]
    rfl

theorem powR_eq (R : CRing) (a : R.carrier) : ∀ n : ℕ, powR R a n = a ^ n
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
    rw [pow_succ, ← powR_eq R a n]
    rfl

section G
variable {R : CRing} {r : ℕ} {hr : 0 < r}

theorem act_fadd (E : CyclicGMod R r hr) (a b : Fin r) (x : E.mod.carrier) :
    E.act (a + b) x = E.act a (E.act b x) := by
  rw [← E.add_act a b x]
  congr 1

def actHom (E : CyclicGMod R r hr) (a : Fin r) : E.mod.carrier →+ E.mod.carrier :=
  AddMonoidHom.mk' (E.act a) (E.act_add a)

def homAdd {M N : RMod R} (f : RModHom M N) : M.carrier →+ N.carrier :=
  AddMonoidHom.mk' f.fn f.map_add

/-- Reynolds operator -/
def rey (E : CyclicGMod R r hr) (invR : R.carrier) (x : E.mod.carrier) : E.mod.carrier :=
  invR • ∑ a : Fin r, E.act a x

theorem rey_inv (E : CyclicGMod R r hr) (invR : R.carrier) (x : E.mod.carrier) (b : Fin r) :
    E.act b (rey E invR x) = rey E invR x := by
  haveI : NeZero r := ⟨hr.ne'⟩
  unfold rey
  rw [← m_smul, E.act_smul, m_smul]
  congr 1
  have h1 : E.act b (∑ a : Fin r, E.act a x) = ∑ a : Fin r, E.act b (E.act a x) :=
    map_sum (actHom E b) _ _
  rw [h1]
  simp_rw [← act_fadd]
  exact Equiv.sum_comp (Equiv.addLeft b) (fun a => E.act a x)

theorem rey_fix (E : CyclicGMod R r hr) (invR : R.carrier) (hinv : invR * (r : R.carrier) = 1)
    (x : E.mod.carrier) (hx : ∀ a, E.act a x = x) : rey E invR x = x := by
  unfold rey
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R.carrier,
    smul_smul, hinv, one_smul]

theorem rey_comm {E1 E2 : CyclicGMod R r hr} (g : GModHom E1 E2) (invR : R.carrier)
    (y : E1.mod.carrier) : g.toHom.fn (rey E1 invR y) = rey E2 invR (g.toHom.fn y) := by
  unfold rey
  rw [← m_smul, g.toHom.map_smul, m_smul]
  congr 1
  have : g.toHom.fn (∑ a : Fin r, E1.act a y) = ∑ a : Fin r, g.toHom.fn (E1.act a y) :=
    map_sum (homAdd g.toHom) _ _
  rw [this]
  simp_rw [g.equiv]

theorem exact_inv (invR : R.carrier) (hinv : invR * (r : R.carrier) = 1)
    {E1 E2 E3 : CyclicGMod R r hr} (f : GModHom E1 E2) (g : GModHom E2 E3)
    (h : IsGShortExact f g) : IsShortExact (invMap f) (invMap g) := by
  obtain ⟨hinj, hsurj, hmid⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hinj _ _ (congrArg Subtype.val hxy))
  · intro z
    obtain ⟨y, hy⟩ := hsurj z.val
    refine ⟨⟨rey E2 invR y, rey_inv E2 invR y⟩, Subtype.ext ?_⟩
    show g.toHom.fn (rey E2 invR y) = z.val
    rw [rey_comm, hy, rey_fix E3 invR hinv _ z.property]
  · intro y
    constructor
    · intro h0
      have h0' : g.toHom.fn y.val = E3.mod.zero := congrArg Subtype.val h0
      obtain ⟨x, hx⟩ := (hmid y.val).mp h0'
      have hxi : ∀ a, E1.act a x = x := by
        intro a
        apply hinj
        rw [f.equiv, hx, y.property a]
      exact ⟨⟨x, hxi⟩, Subtype.ext hx⟩
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      show g.toHom.fn y.val = E3.mod.zero
      rw [← hx]
      exact (hmid _).mpr ⟨x.val, rfl⟩

def isoInv {E1 E2 : CyclicGMod R r hr} (e : GModIso E1 E2) :
    RModIso (invSubmod E1) (invSubmod E2) where
  toHom := invMap e.toHom
  invHom := invMap e.invHom
  left_inv := fun x => Subtype.ext (e.left_inv x.val)
  right_inv := fun y => Subtype.ext (e.right_inv y.val)

def mapP (p : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) :
    List (RMod R) × List (RMod R) :=
  (p.1.map invSubmod, p.2.map invSubmod)

theorem rel_map (invR : R.carrier) (hinv : invR * (r : R.carrier) = 1)
    {x y : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)}
    (h : K0GModRel R r hr x y) : K0ModRel R (mapP x) (mapP y) := by
  induction h with
  | refl x => exact K0ModRel.refl _
  | symm _ ih => exact K0ModRel.symm ih
  | trans _ _ ih1 ih2 => exact K0ModRel.trans ih1 ih2
  | add_congr _ _ ih1 ih2 =>
    simp only [mapP, List.map_append]
    exact K0ModRel.add_congr ih1 ih2
  | swap_pos E1 E2 => exact K0ModRel.swap_pos _ _
  | cancel E => exact K0ModRel.cancel _
  | iso e => exact K0ModRel.iso (isoInv e)
  | exact f g hfg => exact K0ModRel.exact _ _ (exact_inv invR hinv f g hfg)

def piPush (invR : R.carrier) (hinv : invR * (r : R.carrier) = 1) :
    K0GMod R r hr → K0Mod R :=
  Quot.lift (fun p => Quot.mk (K0ModRel R) (mapP p))
    (fun _ _ h => Quot.sound (rel_map invR hinv h))

end G

theorem zero_class {R : CRing} (M : RMod R) (hM : ∀ x y : M.carrier, x = y) :
    k0ModClass M = k0ModZero R := by
  let f : RModHom M M := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  have hex : IsShortExact f f :=
    ⟨fun x y h => h, fun z => ⟨z, rfl⟩, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => hM _ _⟩⟩
  have h1 : K0ModRel R ([M], []) ([M, M], []) := K0ModRel.exact f f hex
  have h2 : K0ModRel R ([M] ++ [], [] ++ [M]) ([M, M] ++ [], [] ++ [M]) :=
    K0ModRel.add_congr h1 (K0ModRel.refl _)
  have h3 : K0ModRel R ([M] ++ [M], [] ++ [M]) ([M] ++ [], [] ++ []) :=
    K0ModRel.add_congr (K0ModRel.refl _) (K0ModRel.cancel M)
  have h4 : K0ModRel R ([M], [M]) ([], []) := K0ModRel.cancel M
  apply Quot.sound
  exact K0ModRel.trans (K0ModRel.trans (K0ModRel.symm h3) (K0ModRel.symm h2)) h4


section S
variable {R : CRing} {r : ℕ} {hr : 0 < r}

def trivIso (M : RMod R) : RModIso (invSubmod (trivGMod r hr M)) M where
  toHom := ⟨fun x => x.val, fun _ _ => rfl, fun _ _ => rfl⟩
  invHom := ⟨fun y => ⟨y, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem reg_const (x : (invSubmod (regGMod R r hr)).carrier) (i : Fin r) :
    x.val i = x.val ⟨0, hr⟩ := by
  have h := congrFun (x.property i) ⟨0, hr⟩
  have he : (⟨(0 + i.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := by
    apply Fin.ext
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt i.isLt
  have h' : x.val ⟨(0 + i.val) % r, Nat.mod_lt _ hr⟩ = x.val ⟨0, hr⟩ := h
  rw [he] at h'
  exact h'

def regIso : RModIso (invSubmod (regGMod R r hr)) (baseRMod R) where
  toHom := ⟨fun x => x.val ⟨0, hr⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  invHom := ⟨fun c => ⟨fun _ => c, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  left_inv := fun x => Subtype.ext (funext (fun i => (reg_const x i).symm))
  right_inv := fun _ => rfl

theorem tw_zero (ζ u : R.carrier) (hζ : powR R ζ r = R.one)
    (hu : R.mul u (R.add R.one (R.neg ζ)) = R.one)
    (x : (invSubmod (twistedLine R r hr ζ hζ)).carrier) : @Eq R.carrier x.val R.zero := by
  have hu' : u * (1 + -ζ) = 1 := hu
  suffices key : ∀ y : R.carrier, (∀ a : Fin r, R.mul (powR R ζ a.val) y = y) → y = 0 from
    key x.val x.property
  intro y hy
  have h1 : ζ * y = y := by
    by_cases h1r : r = 1
    · subst h1r
      have : ζ = 1 := by
        have := hζ
        rw [powR_eq, pow_one] at this
        exact this
      rw [this, one_mul]
    · have h2 : 1 < r := by omega
      have h3 := hy ⟨1, h2⟩
      rw [r_mul, powR_eq, pow_one] at h3
      exact h3
  calc y = u * (1 + -ζ) * y := by rw [hu', one_mul]
    _ = u * (y - ζ * y) := by ring
    _ = 0 := by rw [h1, sub_self, mul_zero]

end S

def add3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def neg3 (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def mul3 (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem f3key1 : ∀ a b c d : Fin 3,
    add3 (add3 a c) (neg3 (add3 b d)) = add3 (add3 a (neg3 b)) (add3 c (neg3 d)) := by decide

theorem f3key2 : ∀ k a b : Fin 3,
    add3 (mul3 k a) (neg3 (mul3 k b)) = mul3 k (add3 a (neg3 b)) := by decide

theorem f3key3a : ∀ v : Fin 2 → Fin 3,
    add3 (v 0) (neg3 (v 1)) = mul3 1 (add3 (v 0) (neg3 (v 1))) := by decide

theorem f3key3b : ∀ v : Fin 2 → Fin 3,
    add3 (v 1) (neg3 (v 0)) = mul3 2 (add3 (v 0) (neg3 (v 1))) := by decide

theorem f3key4 : ∀ z : Fin 3, ∃ v : Fin 2 → Fin 3, add3 (v 0) (neg3 (v 1)) = z := by decide

theorem f3key5 : ∀ v : Fin 2 → Fin 3,
    (add3 (v 0) (neg3 (v 1)) = 0 ↔ ∃ x : Fin 3, (fun _ : Fin 2 => x) = v) := by decide

theorem f3hz : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one := rfl

def fH : GModHom (trivGMod 2 (by decide) (baseRMod f3Ring)) (regGMod f3Ring 2 (by decide)) where
  toHom := ⟨fun c _ => c, fun _ _ => rfl, fun _ _ => rfl⟩
  equiv := fun _ _ => rfl

def gH : GModHom (regGMod f3Ring 2 (by decide))
    (twistedLine f3Ring 2 (by decide) ⟨2, by decide⟩ f3hz) where
  toHom := ⟨fun v => f3Ring.add (v 0) (f3Ring.neg (v 1)),
    fun x y => f3key1 (x 0) (x 1) (y 0) (y 1), fun k x => f3key2 k (x 0) (x 1)⟩
  equiv := fun a v => by
    fin_cases a
    · exact f3key3a v
    · exact f3key3b v

theorem f3exact : IsGShortExact fH gH :=
  ⟨fun x y h => congrFun h 0, fun z => f3key4 z, fun v => f3key5 v⟩

theorem part4 : ∃ (h2 : 0 < 2) (hζ : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one),
    k0GClass (regGMod f3Ring 2 h2) =
      k0GAdd (k0GClass (trivGMod 2 h2 (baseRMod f3Ring)))
        (k0GClass (twistedLine f3Ring 2 h2 ⟨2, by decide⟩ hζ)) :=
  ⟨by decide, f3hz, Quot.sound (K0GModRel.exact fH gH f3exact)⟩

theorem all : type_of% @OMA.S_mo_404824.main := by
  refine ⟨?_, part4⟩
  intro R r hr invR hinv0
  have hinv : invR * (r : R.carrier) = 1 := by
    rw [← natCast_eq]; exact hinv0
  refine ⟨fun f g h => exact_inv invR hinv f g h, piPush invR hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    show Quot.mk _ _ = Quot.mk _ _
    simp only [mapP, List.map_append]
  · intro E; rfl
  · intro M
    exact Quot.sound (K0ModRel.iso (trivIso M))
  · exact Quot.sound (K0ModRel.iso (trivIso _))
  · exact Quot.sound (K0ModRel.iso regIso)
  · exact Quot.sound (K0ModRel.iso (trivIso _))
  · intro ζ u hζ hu
    show k0ModClass (invSubmod (twistedLine R r hr ζ hζ)) = k0ModZero R
    apply zero_class
    intro x y
    apply Subtype.ext
    rw [tw_zero ζ u hζ hu x, tw_zero ζ u hζ hu y]

end OMA.X177W3C

theorem OMA.solution : type_of% @OMA.S_mo_404824.main := OMA.X177W3C.all
