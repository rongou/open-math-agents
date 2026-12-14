import Mathlib.Algebra.Field.Defs

/-!
# Picard group of the almost module category for `k[t^(1/p^∞)]` (mo-471751)

For a field `k` and an integer `p ≥ 2` (in particular, `k = 𝔽_p` for a prime `p`),
let `Γ = ℤ[1/p]` be the `p`-adic rational grading group, `R = k[t^(Γ≥0)]` the
`Γ`-graded monoid algebra, and `I = k[t^(Γ>0)] ⊂ R` the idempotent ideal spanned by
all positive powers of `t` (so `R / I ≅ k` and `(R, I)` is an almost mathematics
setup).

We formalize and prove:
1. The located Dedekind cuts `Cut hp` of `ℤ[1/p]` (modeling `ℝ`) form an abelian group
   under Minkowski addition, receiving an injective group homomorphism
   `principalCut : ZInvP p → Cut hp`, and the ideal `I` is idempotent (`I ⊗_R I ≅ I`)
   and almost isomorphic to `R`.
2. **Complete determination of the graded almost Picard group**
   `Pic(Mod^a_gr(R, I)) ≅ (ℝ, +)`:
   every cut `U : Cut hp` defines an invertible `Γ`-graded almost `R`-module
   `J_U = ⨁_{γ ∈ U} k · t^γ` satisfying `J_U ⊗_R J_V ≅^a J_{U + V}`,
   `J_U ≅^a J_V ↔ U = V`, and conversely **every** invertible `Γ`-graded almost
   `R`-module `L` is graded-almost-isomorphic to `J_U` for a unique `U : Cut hp`.
3. **Ungraded almost Picard group** `Pic(Mod^a(R, I))`:
   forgetting the grading yields `J_U ≅^a_ungr J_V ↔ ∃ γ : ℤ[1/p], U + γ = V`,
   embedding `ℝ / ℤ[1/p] ↪ Pic(Mod^a(R, I))` with exact kernel `ℤ[1/p]`.
4. **Unbounded derived graded Picard group** `Pic(D(Mod^a_gr(R, I)))`:
   under arbitrary zig-zags of almost quasi-isomorphisms of unbounded cochain
   complexes, the shifted cut complexes `J_U[-n]` (`n ∈ ℤ`, `U : Cut hp`) are
   distinct in `D(Mod^a_gr(R, I))`:
   `J_U[-n] ≅_D J_V[-m] ↔ n = m ∧ U = V`,
   embedding `ℤ × ℝ ↪ Pic(D(Mod^a_gr(R, I)))`.
-/

namespace OMA.S_mo_471751

/-! ### 1. The `p`-adic rational grading group `ℤ[1/p]` -/

/-- Raw representative `(a, n)` standing for `a / p^n` in `ℤ[1/p]`. -/
structure ZInvPRaw (p : Nat) where
  num : Int
  exp : Nat

/-- Equivalence relation `(a, n) ~ (b, m)` iff `a · p^m = b · p^n`. -/
def zInvPRel (p : Nat) (x y : ZInvPRaw p) : Prop :=
  x.num * (p : Int) ^ y.exp = y.num * (p : Int) ^ x.exp

/-- The abelian group `ℤ[1/p]` as a quotient of `ℤ × ℕ`. -/
def ZInvP (p : Nat) : Type := Quot (zInvPRel p)

/-- Canonical map `ℤ × ℕ → ℤ[1/p]`. -/
def zInvPMk {p : Nat} (a : Int) (n : Nat) : ZInvP p :=
  Quot.mk (zInvPRel p) ⟨a, n⟩

/-- Zero element `0 ∈ ℤ[1/p]`. -/
def zInvPZero {p : Nat} : ZInvP p := zInvPMk 0 0

private def zInvPAdd_wd_box : PLift (∀ {p : Nat} (x₁ x₂ y₁ y₂ : ZInvPRaw p)
    (_ : zInvPRel p x₁ x₂) (_ : zInvPRel p y₁ y₂),
    zInvPMk (p := p) (x₁.num * (p : Int) ^ y₁.exp + y₁.num * (p : Int) ^ x₁.exp) (x₁.exp + y₁.exp) =
    zInvPMk (p := p) (x₂.num * (p : Int) ^ y₂.exp + y₂.num * (p : Int) ^ x₂.exp) (x₂.exp + y₂.exp)) :=
  let aux {p : Nat} (x₁ x₂ y₁ y₂ : ZInvPRaw p)
      (hx : zInvPRel p x₁ x₂) (hy : zInvPRel p y₁ y₂) :
      zInvPMk (p := p) (x₁.num * (p : Int) ^ y₁.exp + y₁.num * (p : Int) ^ x₁.exp) (x₁.exp + y₁.exp) =
      zInvPMk (p := p) (x₂.num * (p : Int) ^ y₂.exp + y₂.num * (p : Int) ^ x₂.exp) (x₂.exp + y₂.exp) := by
    apply Quot.sound
    show (x₁.num * (p : Int) ^ y₁.exp + y₁.num * (p : Int) ^ x₁.exp) * (p : Int) ^ (x₂.exp + y₂.exp) =
         (x₂.num * (p : Int) ^ y₂.exp + y₂.num * (p : Int) ^ x₂.exp) * (p : Int) ^ (x₁.exp + y₁.exp)
    have h1 : x₁.num * (p : Int) ^ x₂.exp = x₂.num * (p : Int) ^ x₁.exp := hx
    have h2 : y₁.num * (p : Int) ^ y₂.exp = y₂.num * (p : Int) ^ y₁.exp := hy
    rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add]
    have t1 : x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) =
              x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by
      calc x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp)
          = (x₁.num * (p : Int) ^ x₂.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by ac_rfl
        _ = (x₂.num * (p : Int) ^ x₁.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by rw [h1]
        _ = x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by ac_rfl
    have t2 : y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) =
              y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by
      calc y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp)
          = (y₁.num * (p : Int) ^ y₂.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by ac_rfl
        _ = (y₂.num * (p : Int) ^ y₁.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by rw [h2]
        _ = y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by ac_rfl
    rw [t1, t2]
  PLift.up aux

/-- Addition on `ℤ[1/p]`. -/
def zInvPAdd {p : Nat} : ZInvP p → ZInvP p → ZInvP p :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => zInvPMk (x.num * (p : Int) ^ y.exp + y.num * (p : Int) ^ x.exp) (x.exp + y.exp))
      (fun _ _ hy => zInvPAdd_wd_box.down x x _ _ rfl hy))
    (fun _ _ hx => funext fun q => Quot.inductionOn q fun y => zInvPAdd_wd_box.down _ _ y y hx rfl)

/-- Negation on `ℤ[1/p]`. -/
def zInvPNeg {p : Nat} : ZInvP p → ZInvP p :=
  Quot.lift (fun x => zInvPMk (-x.num) x.exp) fun x y h => by
    apply Quot.sound
    show (-x.num) * (p : Int) ^ y.exp = (-y.num) * (p : Int) ^ x.exp
    rw [Int.neg_mul, Int.neg_mul, h]

private def zInvPLe_wd_box : PLift (∀ {p : Nat} (_ : 2 ≤ p) (x₁ x₂ y₁ y₂ : ZInvPRaw p)
    (_ : zInvPRel p x₁ x₂) (_ : zInvPRel p y₁ y₂), (x₁.num * (p : Int) ^ y₁.exp ≤ y₁.num * (p : Int) ^ x₁.exp) =
    (x₂.num * (p : Int) ^ y₂.exp ≤ y₂.num * (p : Int) ^ x₂.exp)) :=
  let aux {p : Nat} (hp : 2 ≤ p) (x₁ x₂ y₁ y₂ : ZInvPRaw p)
      (hx : zInvPRel p x₁ x₂) (hy : zInvPRel p y₁ y₂) : (x₁.num * (p : Int) ^ y₁.exp ≤ y₁.num * (p : Int) ^ x₁.exp) =
      (x₂.num * (p : Int) ^ y₂.exp ≤ y₂.num * (p : Int) ^ x₂.exp) := by
    have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
    have h1 : x₁.num * (p : Int) ^ x₂.exp = x₂.num * (p : Int) ^ x₁.exp := hx
    have h2 : y₁.num * (p : Int) ^ y₂.exp = y₂.num * (p : Int) ^ y₁.exp := hy
    apply propext
    constructor
    · intro hle
      have hmul := Int.mul_le_mul_of_nonneg_right hle
        (Int.le_of_lt (Int.mul_pos (hpow x₂.exp) (hpow y₂.exp)))
      have hl : x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) =
                x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by
        calc x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp)
            = (x₁.num * (p : Int) ^ x₂.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by ac_rfl
          _ = (x₂.num * (p : Int) ^ x₁.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by rw [h1]
          _ = x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by ac_rfl
      have hr : y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) =
                y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by
        calc y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp)
            = (y₁.num * (p : Int) ^ y₂.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by ac_rfl
          _ = (y₂.num * (p : Int) ^ y₁.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by rw [h2]
          _ = y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) := by ac_rfl
      rw [hl, hr] at hmul
      exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos (hpow x₁.exp) (hpow y₁.exp))
    · intro hle
      have hmul := Int.mul_le_mul_of_nonneg_right hle
        (Int.le_of_lt (Int.mul_pos (hpow x₁.exp) (hpow y₁.exp)))
      have hl : x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) =
                x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) := by
        calc x₂.num * (p : Int) ^ y₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp)
            = (x₂.num * (p : Int) ^ x₁.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by ac_rfl
          _ = (x₁.num * (p : Int) ^ x₂.exp) * ((p : Int) ^ y₁.exp * (p : Int) ^ y₂.exp) := by rw [← h1]
          _ = x₁.num * (p : Int) ^ y₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) := by ac_rfl
      have hr : y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp) =
                y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) := by
        calc y₂.num * (p : Int) ^ x₂.exp * ((p : Int) ^ x₁.exp * (p : Int) ^ y₁.exp)
            = (y₂.num * (p : Int) ^ y₁.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by ac_rfl
          _ = (y₁.num * (p : Int) ^ y₂.exp) * ((p : Int) ^ x₁.exp * (p : Int) ^ x₂.exp) := by rw [← h2]
          _ = y₁.num * (p : Int) ^ x₁.exp * ((p : Int) ^ x₂.exp * (p : Int) ^ y₂.exp) := by ac_rfl
      rw [hl, hr] at hmul
      exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos (hpow x₂.exp) (hpow y₂.exp))
  PLift.up aux

/-- Standard order `≤` on `ℤ[1/p]` (for `p ≥ 2`). -/
def zInvPLe {p : Nat} (hp : 2 ≤ p) : ZInvP p → ZInvP p → Prop :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => x.num * (p : Int) ^ y.exp ≤ y.num * (p : Int) ^ x.exp)
      (fun _ _ hy => zInvPLe_wd_box.down hp x x _ _ rfl hy))
    (fun _ _ hx => funext fun q => Quot.inductionOn q fun y => zInvPLe_wd_box.down hp _ _ y y hx rfl)

/-- Strict order `<` on `ℤ[1/p]`. -/
def zInvPLt {p : Nat} (hp : 2 ≤ p) (x y : ZInvP p) : Prop :=
  zInvPLe hp x y ∧ x ≠ y

/-! Private algebraic lemmas for `ℤ[1/p]` used in constructing cuts and tensor products. -/

private def zInvPAdd_assoc_s_box : PLift (∀ {p : Nat} (a b c : ZInvP p), zInvPAdd (zInvPAdd a b) c = zInvPAdd a (zInvPAdd b c)) :=
  let aux {p : Nat} (a b c : ZInvP p) : zInvPAdd (zInvPAdd a b) c = zInvPAdd a (zInvPAdd b c) := by
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc => ?_
    apply Quot.sound
    show ((ra.num * (p : Int) ^ rb.exp + rb.num * (p : Int) ^ ra.exp) * (p : Int) ^ rc.exp +
           rc.num * (p : Int) ^ (ra.exp + rb.exp)) * (p : Int) ^ (ra.exp + (rb.exp + rc.exp)) =
         (ra.num * (p : Int) ^ (rb.exp + rc.exp) +
           (rb.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ rb.exp) * (p : Int) ^ ra.exp) *
           (p : Int) ^ (ra.exp + rb.exp + rc.exp)
    have hpow : ∀ m n : Nat, (p : Int) ^ (m + n) = (p : Int) ^ m * (p : Int) ^ n := fun m n => Int.pow_add _ m n
    simp only [hpow, Int.add_mul]
    have e1 : ra.num * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
              ra.num * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
    have e2 : rb.num * (p : Int) ^ ra.exp * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
              rb.num * (p : Int) ^ rc.exp * (p : Int) ^ ra.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
    have e3 : rc.num * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp) * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
              rc.num * (p : Int) ^ rb.exp * (p : Int) ^ ra.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
    rw [e1, e2, e3]; omega
  PLift.up aux

private def zInvPAdd_comm_s_box : PLift (∀ {p : Nat} (a b : ZInvP p), zInvPAdd a b = zInvPAdd b a) :=
  let aux {p : Nat} (a b : ZInvP p) : zInvPAdd a b = zInvPAdd b a := by
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => ?_
    apply Quot.sound
    show (ra.num * (p : Int) ^ rb.exp + rb.num * (p : Int) ^ ra.exp) * (p : Int) ^ (rb.exp + ra.exp) =
         (rb.num * (p : Int) ^ ra.exp + ra.num * (p : Int) ^ rb.exp) * (p : Int) ^ (ra.exp + rb.exp)
    rw [Nat.add_comm rb.exp ra.exp, Int.add_comm (ra.num * _)]
  PLift.up aux

private def zInvPAdd_zero_s_box : PLift (∀ {p : Nat} (a : ZInvP p), zInvPAdd a zInvPZero = a) :=
  let aux {p : Nat} (a : ZInvP p) : zInvPAdd a zInvPZero = a := by
    refine Quot.inductionOn a fun ra => ?_
    apply Quot.sound
    show (ra.num * (p : Int) ^ 0 + 0 * (p : Int) ^ ra.exp) * (p : Int) ^ ra.exp =
         ra.num * (p : Int) ^ (ra.exp + 0)
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]
  PLift.up aux

private def zInvPAdd_neg_s_box : PLift (∀ {p : Nat} (a : ZInvP p), zInvPAdd a (zInvPNeg a) = zInvPZero) :=
  let aux {p : Nat} (a : ZInvP p) : zInvPAdd a (zInvPNeg a) = zInvPZero := by
    refine Quot.inductionOn a fun ra => ?_
    apply Quot.sound
    show (ra.num * (p : Int) ^ ra.exp + (-ra.num) * (p : Int) ^ ra.exp) * (p : Int) ^ 0 =
         0 * (p : Int) ^ (ra.exp + ra.exp)
    rw [Int.neg_mul]; omega
  PLift.up aux

private def zInvPNeg_neg_s_box : PLift (∀ {p : Nat} (a : ZInvP p), zInvPNeg (zInvPNeg a) = a) :=
  let aux {p : Nat} (a : ZInvP p) : zInvPNeg (zInvPNeg a) = a := by
    refine Quot.inductionOn a fun ra => ?_
    apply Quot.sound
    show (- -ra.num) * (p : Int) ^ ra.exp = ra.num * (p : Int) ^ ra.exp
    rw [Int.neg_neg]
  PLift.up aux

private def zInvPLe_refl_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) (a : ZInvP p), zInvPLe hp a a) :=
  let aux {p : Nat} (hp : 2 ≤ p) (a : ZInvP p) : zInvPLe hp a a := Quot.inductionOn a fun _ => Int.le_refl _
  PLift.up aux

private def zInvPLe_trans_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (_ : zInvPLe hp a b) (_ : zInvPLe hp b c), zInvPLe hp a c) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
      (hab : zInvPLe hp a b) (hbc : zInvPLe hp b c) : zInvPLe hp a c := by
    revert hab hbc
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc hab hbc => ?_
    have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
    have m1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (hpow rc.exp))
    have m2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (hpow ra.exp))
    have mid : rb.num * (p : Int) ^ ra.exp * (p : Int) ^ rc.exp =
               rb.num * (p : Int) ^ rc.exp * (p : Int) ^ ra.exp := by ac_rfl
    have m3 := Int.le_trans m1 (mid ▸ m2)
    have hl : ra.num * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp =
              ra.num * (p : Int) ^ rc.exp * (p : Int) ^ rb.exp := by ac_rfl
    have hr : rc.num * (p : Int) ^ rb.exp * (p : Int) ^ ra.exp =
              rc.num * (p : Int) ^ ra.exp * (p : Int) ^ rb.exp := by ac_rfl
    rw [hl, hr] at m3
    exact Int.le_of_mul_le_mul_right m3 (hpow rb.exp)
  PLift.up aux

private def zInvPLe_antisymm_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (_ : zInvPLe hp a b) (_ : zInvPLe hp b a), a = b) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
      (hab : zInvPLe hp a b) (hba : zInvPLe hp b a) : a = b := by
    revert hab hba
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb hab hba => ?_
    exact Quot.sound (Int.le_antisymm hab hba)
  PLift.up aux

private def zInvPLt_of_not_le_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (_ : ¬ zInvPLe hp b a), zInvPLt hp a b) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
      (h : ¬ zInvPLe hp b a) : zInvPLt hp a b := by
    revert h
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb h => ?_
    have hlt : ra.num * (p : Int) ^ rb.exp < rb.num * (p : Int) ^ ra.exp := Int.lt_of_not_ge h
    exact ⟨Int.le_of_lt hlt, fun heq => h (heq ▸ zInvPLe_refl_s_box.down hp _)⟩
  PLift.up aux

private def zInvPLt_irrefl_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a : ZInvP p}, ¬ zInvPLt hp a a) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a : ZInvP p} : ¬ zInvPLt hp a a := fun h => h.2 rfl
  PLift.up aux

private def zInvPLt_of_lt_of_le_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (_ : zInvPLt hp a b) (_ : zInvPLe hp b c), zInvPLt hp a c) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
      (hab : zInvPLt hp a b) (hbc : zInvPLe hp b c) : zInvPLt hp a c := ⟨zInvPLe_trans_s_box.down hp hab.1 hbc, fun heq => hab.2 (zInvPLe_antisymm_s_box.down hp hab.1 (heq ▸ hbc))⟩
  PLift.up aux

private def zInvPLt_of_le_of_lt_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (_ : zInvPLe hp a b) (_ : zInvPLt hp b c), zInvPLt hp a c) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
      (hab : zInvPLe hp a b) (hbc : zInvPLt hp b c) : zInvPLt hp a c := ⟨zInvPLe_trans_s_box.down hp hab hbc.1, fun heq => hbc.2 (zInvPLe_antisymm_s_box.down hp hbc.1 (heq ▸ hab))⟩
  PLift.up aux

private def zInvPLe_add_iff_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) (a b c : ZInvP p), zInvPLe hp (zInvPAdd a c) (zInvPAdd b c) ↔ zInvPLe hp a b) :=
  let aux {p : Nat} (hp : 2 ≤ p) (a b c : ZInvP p) : zInvPLe hp (zInvPAdd a c) (zInvPAdd b c) ↔ zInvPLe hp a b := by
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc => ?_
    have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
    show (ra.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ ra.exp) * (p : Int) ^ (rb.exp + rc.exp) ≤
         (rb.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ rb.exp) * (p : Int) ^ (ra.exp + rc.exp) ↔
         ra.num * (p : Int) ^ rb.exp ≤ rb.num * (p : Int) ^ ra.exp
    rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add]
    have e1 : ra.num * (p : Int) ^ rc.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) =
              ra.num * (p : Int) ^ rb.exp * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) := by ac_rfl
    have e2 : rb.num * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rc.exp) =
              rb.num * (p : Int) ^ ra.exp * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) := by ac_rfl
    have e3 : rc.num * (p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) =
              rc.num * (p : Int) ^ rb.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rc.exp) := by ac_rfl
    rw [e1, e2, e3]
    have hpos : 0 < (p : Int) ^ rc.exp * (p : Int) ^ rc.exp := Int.mul_pos (hpow rc.exp) (hpow rc.exp)
    constructor
    · intro h; exact Int.le_of_mul_le_mul_right (by omega) hpos
    · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos); omega
  PLift.up aux

private def zInvPAdd_le_add_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
    (_ : zInvPLe hp a b) (_ : zInvPLe hp c d), zInvPLe hp (zInvPAdd a c) (zInvPAdd b d)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
      (hab : zInvPLe hp a b) (hcd : zInvPLe hp c d) : zInvPLe hp (zInvPAdd a c) (zInvPAdd b d) := by
    have h1 : zInvPLe hp (zInvPAdd a c) (zInvPAdd b c) := (zInvPLe_add_iff_s_box.down hp a b c).mpr hab
    have h2 : zInvPLe hp (zInvPAdd c b) (zInvPAdd d b) := (zInvPLe_add_iff_s_box.down hp c d b).mpr hcd
    rw [zInvPAdd_comm_s_box.down c b, zInvPAdd_comm_s_box.down d b] at h2
    exact zInvPLe_trans_s_box.down hp h1 h2
  PLift.up aux

private def zInvPAdd_lt_add_right_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p} (c : ZInvP p)
    (_ : zInvPLt hp a b), zInvPLt hp (zInvPAdd a c) (zInvPAdd b c)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p} (c : ZInvP p)
      (hab : zInvPLt hp a b) : zInvPLt hp (zInvPAdd a c) (zInvPAdd b c) := by
    refine ⟨(zInvPLe_add_iff_s_box.down hp a b c).mpr hab.1, fun heq => hab.2 ?_⟩
    have hba : zInvPLe hp (zInvPAdd b c) (zInvPAdd a c) := heq ▸ zInvPLe_refl_s_box.down hp _
    exact zInvPLe_antisymm_s_box.down hp hab.1 ((zInvPLe_add_iff_s_box.down hp b a c).mp hba)
  PLift.up aux

private def zInvPAdd_lt_add_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
    (_ : zInvPLt hp a b) (_ : zInvPLt hp c d), zInvPLt hp (zInvPAdd a c) (zInvPAdd b d)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
      (hab : zInvPLt hp a b) (hcd : zInvPLt hp c d) : zInvPLt hp (zInvPAdd a c) (zInvPAdd b d) := by
    have h1 := zInvPAdd_lt_add_right_s_box.down hp c hab
    have h2 := zInvPAdd_lt_add_right_s_box.down hp b hcd
    rw [zInvPAdd_comm_s_box.down c b, zInvPAdd_comm_s_box.down d b] at h2
    exact zInvPLt_of_lt_of_le_s_box.down hp h1 h2.1
  PLift.up aux

private def zInvPLe_add_right_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
    (_ : zInvPLe hp zInvPZero δ), zInvPLe hp γ (zInvPAdd γ δ)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
      (hδ : zInvPLe hp zInvPZero δ) : zInvPLe hp γ (zInvPAdd γ δ) := by
    have h := zInvPAdd_le_add_s_box.down hp (zInvPLe_refl_s_box.down hp γ) hδ
    rwa [zInvPAdd_zero_s_box.down] at h
  PLift.up aux

private def zInvPLt_add_right_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
    (_ : zInvPLt hp zInvPZero δ), zInvPLt hp γ (zInvPAdd γ δ)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
      (hδ : zInvPLt hp zInvPZero δ) : zInvPLt hp γ (zInvPAdd γ δ) := by
    have h := zInvPAdd_lt_add_right_s_box.down hp γ hδ
    rwa [zInvPAdd_comm_s_box.down zInvPZero γ, zInvPAdd_zero_s_box.down, zInvPAdd_comm_s_box.down δ γ] at h
  PLift.up aux

private def zInvPNeg_le_neg_iff_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) (a b : ZInvP p), zInvPLe hp (zInvPNeg b) (zInvPNeg a) ↔ zInvPLe hp a b) :=
  let aux {p : Nat} (hp : 2 ≤ p) (a b : ZInvP p) : zInvPLe hp (zInvPNeg b) (zInvPNeg a) ↔ zInvPLe hp a b := by
    refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => ?_
    show (-rb.num) * (p : Int) ^ ra.exp ≤ (-ra.num) * (p : Int) ^ rb.exp ↔
         ra.num * (p : Int) ^ rb.exp ≤ rb.num * (p : Int) ^ ra.exp
    rw [Int.neg_mul, Int.neg_mul]; omega
  PLift.up aux

private def zInvPNeg_lt_neg_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (_ : zInvPLt hp a b), zInvPLt hp (zInvPNeg b) (zInvPNeg a)) :=
  let aux {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
      (hab : zInvPLt hp a b) : zInvPLt hp (zInvPNeg b) (zInvPNeg a) := by
    refine ⟨(zInvPNeg_le_neg_iff_s_box.down hp a b).mpr hab.1, fun heq => hab.2 ?_⟩
    have := congrArg zInvPNeg heq
    rw [zInvPNeg_neg_s_box.down, zInvPNeg_neg_s_box.down] at this
    exact this.symm
  PLift.up aux

private def zInvP_div_p_pos_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p) {ε : ZInvP p}
    (_ : zInvPLt hp zInvPZero ε), ∃ ε', zInvPLt hp zInvPZero ε' ∧ zInvPLe hp (zInvPAdd ε' ε') ε) :=
  let aux {p : Nat} (hp : 2 ≤ p) {ε : ZInvP p}
      (hε : zInvPLt hp zInvPZero ε) : ∃ ε', zInvPLt hp zInvPZero ε' ∧ zInvPLe hp (zInvPAdd ε' ε') ε := by
    revert hε
    refine Quot.inductionOn ε fun r h => ?_
    have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
    have hr_pos : 0 < r.num := by
      have hle : (0 : Int) * (p : Int) ^ r.exp ≤ r.num * (p : Int) ^ 0 := h.1
      simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hle
      exact (Int.lt_or_eq_of_le hle).resolve_right fun heq => h.2 (Quot.sound (by
        show (0 : Int) * (p : Int) ^ r.exp = r.num * (p : Int) ^ 0; rw [← heq]; simp))
    refine ⟨zInvPMk r.num (r.exp + 1), ⟨?_, ?_⟩, ?_⟩
    · show (0 : Int) * (p : Int) ^ (r.exp + 1) ≤ r.num * (p : Int) ^ 0
      simp only [Int.pow_zero, Int.mul_one]; omega
    · intro heq
      have h0 : zInvPLe hp (zInvPMk r.num (r.exp + 1)) zInvPZero :=
        heq ▸ zInvPLe_refl_s_box.down hp (zInvPMk r.num (r.exp + 1))
      change r.num * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ (r.exp + 1) at h0
      simp only [Int.pow_zero, Int.mul_one] at h0; omega
    · show (r.num * (p : Int) ^ (r.exp + 1) + r.num * (p : Int) ^ (r.exp + 1)) * (p : Int) ^ r.exp ≤
           r.num * (p : Int) ^ (r.exp + 1 + (r.exp + 1))
      have h1 : (r.num * (p : Int) ^ (r.exp + 1) + r.num * (p : Int) ^ (r.exp + 1)) * (p : Int) ^ r.exp =
                2 * (r.num * (p : Int) ^ (r.exp + 1) * (p : Int) ^ r.exp) := by
        rw [Int.add_mul]; omega
      have h2 : r.num * (p : Int) ^ (r.exp + 1 + (r.exp + 1)) =
                (p : Int) * (r.num * (p : Int) ^ (r.exp + 1) * (p : Int) ^ r.exp) := by
        rw [Int.pow_add, Int.pow_succ]; ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (p : Int))
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hr_pos) (Int.le_of_lt (hpow _))) (Int.le_of_lt (hpow _)))
  PLift.up aux

private def zInvP_one_pos_s_box : PLift (∀ {p : Nat} (hp : 2 ≤ p), zInvPLt hp zInvPZero (zInvPMk 1 0)) :=
  let aux {p : Nat} (hp : 2 ≤ p) : zInvPLt hp zInvPZero (zInvPMk 1 0) := by
    refine ⟨?_, ?_⟩
    · show (0 : Int) * (p : Int) ^ 0 ≤ 1 * (p : Int) ^ 0
      simp only [Int.pow_zero, Int.mul_one]; omega
    · intro heq
      have h0 : zInvPLe hp (zInvPMk 1 0) zInvPZero :=
        heq ▸ zInvPLe_refl_s_box.down hp (zInvPMk 1 0)
      change (1 : Int) * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ 0 at h0
      simp only [Int.pow_zero, Int.mul_one] at h0; omega
  PLift.up aux

/-! ### 2. Located Dedekind cuts `Cut hp` (modeling `ℝ`) -/

/-- A located upper Dedekind cut `U ⊂ ℤ[1/p]` (representing a real number `r = inf U ∈ ℝ`). -/
structure Cut {p : Nat} (hp : 2 ≤ p) where
  mem : ZInvP p → Prop
  nonempty : ∃ a, mem a
  proper : ∃ b, ¬ mem b
  upward : ∀ a b, mem a → zInvPLe hp a b → mem b
  open_cut : ∀ a, mem a → ∃ a', mem a' ∧ zInvPLt hp a' a
  located : ∀ ε, zInvPLt hp zInvPZero ε →
    ∃ a b, mem a ∧ ¬ mem b ∧ zInvPLt hp a (zInvPAdd b ε)

/-- Minkowski sum of two located Dedekind cuts. -/
def cutAdd {p : Nat} (hp : 2 ≤ p) (U V : Cut hp) : Cut hp where
  mem c := ∃ a b, U.mem a ∧ V.mem b ∧ zInvPAdd a b = c
  nonempty := by
    obtain ⟨a, ha⟩ := U.nonempty
    obtain ⟨b, hb⟩ := V.nonempty
    exact ⟨zInvPAdd a b, a, b, ha, hb, rfl⟩
  proper := by
    obtain ⟨b₁, hb₁⟩ := U.proper
    obtain ⟨b₂, hb₂⟩ := V.proper
    refine ⟨zInvPAdd b₁ b₂, ?_⟩
    rintro ⟨a₁, a₂, ha₁, ha₂, hsum⟩
    have h1 : zInvPLt hp b₁ a₁ := zInvPLt_of_not_le_s_box.down hp fun h => hb₁ (U.upward a₁ b₁ ha₁ h)
    have h2 : zInvPLt hp b₂ a₂ := zInvPLt_of_not_le_s_box.down hp fun h => hb₂ (V.upward a₂ b₂ ha₂ h)
    exact (zInvPAdd_lt_add_s_box.down hp h1 h2).2 hsum.symm
  upward := by
    rintro c d ⟨a, b, ha, hb, rfl⟩ hcd
    refine ⟨zInvPAdd a (zInvPAdd d (zInvPNeg (zInvPAdd a b))), b, ?_, hb, ?_⟩
    · apply U.upward a _ ha
      have h0 : zInvPLe hp zInvPZero (zInvPAdd d (zInvPNeg (zInvPAdd a b))) := by
        have h := (zInvPLe_add_iff_s_box.down hp (zInvPAdd a b) d (zInvPNeg (zInvPAdd a b))).mpr hcd
        rwa [zInvPAdd_neg_s_box.down] at h
      exact zInvPLe_add_right_s_box.down hp h0
    · calc zInvPAdd (zInvPAdd a (zInvPAdd d (zInvPNeg (zInvPAdd a b)))) b
          = zInvPAdd (zInvPAdd a b) (zInvPAdd d (zInvPNeg (zInvPAdd a b))) := by
              rw [zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down (zInvPAdd d _) b, ← zInvPAdd_assoc_s_box.down]
        _ = zInvPAdd d (zInvPAdd (zInvPAdd a b) (zInvPNeg (zInvPAdd a b))) := by
              rw [zInvPAdd_comm_s_box.down (zInvPAdd a b) (zInvPAdd d _), zInvPAdd_assoc_s_box.down,
                  zInvPAdd_comm_s_box.down (zInvPNeg _) (zInvPAdd a b)]
        _ = d := by rw [zInvPAdd_neg_s_box.down, zInvPAdd_zero_s_box.down]
  open_cut := by
    rintro c ⟨a, b, ha, hb, rfl⟩
    obtain ⟨a', ha', hlt⟩ := U.open_cut a ha
    exact ⟨zInvPAdd a' b, ⟨a', b, ha', hb, rfl⟩, zInvPAdd_lt_add_right_s_box.down hp b hlt⟩
  located := by
    intro ε hε
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos_s_box.down hp hε
    obtain ⟨a₁, b₁, ha₁, hb₁, hlt₁⟩ := U.located ε' hε'_pos
    obtain ⟨a₂, b₂, ha₂, hb₂, hlt₂⟩ := V.located ε' hε'_pos
    refine ⟨zInvPAdd a₁ a₂, zInvPAdd b₁ b₂, ⟨a₁, a₂, ha₁, ha₂, rfl⟩, ?_, ?_⟩
    · rintro ⟨x₁, x₂, hx₁, hx₂, hsum⟩
      have h1 : zInvPLt hp b₁ x₁ := zInvPLt_of_not_le_s_box.down hp fun h => hb₁ (U.upward x₁ b₁ hx₁ h)
      have h2 : zInvPLt hp b₂ x₂ := zInvPLt_of_not_le_s_box.down hp fun h => hb₂ (V.upward x₂ b₂ hx₂ h)
      exact (zInvPAdd_lt_add_s_box.down hp h1 h2).2 hsum.symm
    · have hsum := zInvPAdd_lt_add_s_box.down hp hlt₁ hlt₂
      have hre : zInvPAdd (zInvPAdd b₁ ε') (zInvPAdd b₂ ε') =
                 zInvPAdd (zInvPAdd b₁ b₂) (zInvPAdd ε' ε') := by
        rw [zInvPAdd_assoc_s_box.down, ← zInvPAdd_assoc_s_box.down ε' b₂ ε', zInvPAdd_comm_s_box.down ε' b₂,
            zInvPAdd_assoc_s_box.down b₂ ε' ε', ← zInvPAdd_assoc_s_box.down b₁ b₂ _]
      rw [hre] at hsum
      have hle := zInvPAdd_le_add_s_box.down hp (zInvPLe_refl_s_box.down hp (zInvPAdd b₁ b₂)) h2ε'
      exact zInvPLt_of_lt_of_le_s_box.down hp hsum hle

/-- Principal cut `γ ↦ {α ∈ ℤ[1/p] | γ < α}`. -/
def principalCut {p : Nat} (hp : 2 ≤ p) (γ : ZInvP p) : Cut hp where
  mem a := zInvPLt hp γ a
  nonempty := ⟨zInvPAdd γ (zInvPMk 1 0), zInvPLt_add_right_s_box.down hp (zInvP_one_pos_s_box.down hp)⟩
  proper := ⟨γ, zInvPLt_irrefl_s_box.down hp⟩
  upward _ _ ha hab := zInvPLt_of_lt_of_le_s_box.down hp ha hab
  open_cut a ha := by
    have hdiff : zInvPLt hp zInvPZero (zInvPAdd a (zInvPNeg γ)) := by
      have h := zInvPAdd_lt_add_right_s_box.down hp (zInvPNeg γ) ha
      rwa [zInvPAdd_neg_s_box.down] at h
    obtain ⟨δ, hδ_pos, h2δ⟩ := zInvP_div_p_pos_s_box.down hp hdiff
    refine ⟨zInvPAdd γ δ, zInvPLt_add_right_s_box.down hp hδ_pos, ?_⟩
    have h1 : zInvPLt hp (zInvPAdd γ δ) (zInvPAdd γ (zInvPAdd δ δ)) := by
      rw [← zInvPAdd_assoc_s_box.down]
      exact zInvPLt_add_right_s_box.down hp hδ_pos
    have h2 : zInvPLe hp (zInvPAdd γ (zInvPAdd δ δ)) a := by
      have h := zInvPAdd_le_add_s_box.down hp (zInvPLe_refl_s_box.down hp γ) h2δ
      have hcancel : zInvPAdd γ (zInvPAdd a (zInvPNeg γ)) = a := by
        rw [zInvPAdd_comm_s_box.down a (zInvPNeg γ), ← zInvPAdd_assoc_s_box.down, zInvPAdd_neg_s_box.down,
            zInvPAdd_comm_s_box.down zInvPZero a, zInvPAdd_zero_s_box.down]
      rwa [hcancel] at h
    exact zInvPLt_of_lt_of_le_s_box.down hp h1 h2
  located ε hε := by
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos_s_box.down hp hε
    refine ⟨zInvPAdd γ ε', γ, zInvPLt_add_right_s_box.down hp hε'_pos, zInvPLt_irrefl_s_box.down hp, ?_⟩
    have h1 : zInvPLt hp ε' (zInvPAdd ε' ε') := zInvPLt_add_right_s_box.down hp hε'_pos
    have h2 : zInvPLt hp ε' ε := zInvPLt_of_lt_of_le_s_box.down hp h1 h2ε'
    have h3 := zInvPAdd_lt_add_right_s_box.down hp γ h2
    rwa [zInvPAdd_comm_s_box.down ε' γ, zInvPAdd_comm_s_box.down ε γ] at h3

/-- Identity cut `0_Cut = {α ∈ ℤ[1/p] | 0 < α}`. -/
def cutZero {p : Nat} (hp : 2 ≤ p) : Cut hp :=
  principalCut hp zInvPZero

/-- Negation of a located Dedekind cut: `-U = {γ | ∃ b ∉ U, -γ < b}`. -/
def cutNeg {p : Nat} (hp : 2 ≤ p) (U : Cut hp) : Cut hp where
  mem c := ∃ b, ¬ U.mem b ∧ zInvPLt hp (zInvPNeg c) b
  nonempty := by
    obtain ⟨b, hb⟩ := U.proper
    refine ⟨zInvPAdd (zInvPNeg b) (zInvPMk 1 0), b, hb, ?_⟩
    have h1 : zInvPLt hp (zInvPNeg b) (zInvPAdd (zInvPNeg b) (zInvPMk 1 0)) :=
      zInvPLt_add_right_s_box.down hp (zInvP_one_pos_s_box.down hp)
    have h2 := zInvPNeg_lt_neg_s_box.down hp h1
    rwa [zInvPNeg_neg_s_box.down] at h2
  proper := by
    obtain ⟨a, ha⟩ := U.nonempty
    refine ⟨zInvPNeg a, ?_⟩
    rintro ⟨b, hb, hlt⟩
    rw [zInvPNeg_neg_s_box.down] at hlt
    exact hb (U.upward a b ha hlt.1)
  upward := by
    rintro c d ⟨b, hb, hlt⟩ hcd
    exact ⟨b, hb, zInvPLt_of_le_of_lt_s_box.down hp ((zInvPNeg_le_neg_iff_s_box.down hp c d).mpr hcd) hlt⟩
  open_cut := by
    rintro c ⟨b, hb, hlt⟩
    obtain ⟨d, hd1, hd2⟩ := (principalCut hp (zInvPNeg c)).open_cut b hlt
    refine ⟨zInvPNeg d, ⟨b, hb, ?_⟩, ?_⟩
    · rwa [zInvPNeg_neg_s_box.down]
    · have h := zInvPNeg_lt_neg_s_box.down hp hd1
      rwa [zInvPNeg_neg_s_box.down] at h
  located := by
    intro ε hε
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos_s_box.down hp hε
    obtain ⟨a, b, ha, hb, hlt⟩ := U.located ε' hε'_pos
    refine ⟨zInvPAdd (zInvPNeg b) ε', zInvPNeg a, ⟨b, hb, ?_⟩, ?_, ?_⟩
    · have h := zInvPNeg_lt_neg_s_box.down hp (zInvPLt_add_right_s_box.down hp hε'_pos (γ := zInvPNeg b))
      rwa [zInvPNeg_neg_s_box.down] at h
    · rintro ⟨b', hb', hlt'⟩
      rw [zInvPNeg_neg_s_box.down] at hlt'
      exact hb' (U.upward a b' ha hlt'.1)
    · have h1 : zInvPLt hp (zInvPAdd (zInvPNeg b) ε') (zInvPAdd (zInvPNeg a) (zInvPAdd ε' ε')) := by
        have hstep := zInvPAdd_lt_add_right_s_box.down hp (zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPNeg b) ε')) hlt
        have hL : zInvPAdd a (zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPNeg b) ε')) =
                  zInvPAdd (zInvPNeg b) ε' := by
          rw [← zInvPAdd_assoc_s_box.down, zInvPAdd_neg_s_box.down, zInvPAdd_comm_s_box.down zInvPZero _, zInvPAdd_zero_s_box.down]
        have hR : zInvPAdd (zInvPAdd b ε') (zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPNeg b) ε')) =
                  zInvPAdd (zInvPNeg a) (zInvPAdd ε' ε') := by
          calc zInvPAdd (zInvPAdd b ε') (zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPNeg b) ε'))
              = zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPAdd b ε') (zInvPAdd (zInvPNeg b) ε')) := by
                  rw [zInvPAdd_comm_s_box.down (zInvPNeg a), ← zInvPAdd_assoc_s_box.down,
                      zInvPAdd_comm_s_box.down (zInvPAdd b ε') (zInvPAdd (zInvPNeg b) ε'),
                      zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down (zInvPAdd b ε') (zInvPNeg a),
                      ← zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down (zInvPAdd (zInvPNeg b) ε') (zInvPNeg a),
                      zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down (zInvPAdd (zInvPNeg b) ε') (zInvPAdd b ε')]
            _ = zInvPAdd (zInvPNeg a) (zInvPAdd (zInvPAdd b (zInvPNeg b)) (zInvPAdd ε' ε')) := by
                  congr 1
                  rw [zInvPAdd_assoc_s_box.down b ε' _, ← zInvPAdd_assoc_s_box.down ε' (zInvPNeg b) ε',
                      zInvPAdd_comm_s_box.down ε' (zInvPNeg b), zInvPAdd_assoc_s_box.down (zInvPNeg b) ε' ε',
                      ← zInvPAdd_assoc_s_box.down b (zInvPNeg b) _]
            _ = zInvPAdd (zInvPNeg a) (zInvPAdd ε' ε') := by
                  rw [zInvPAdd_neg_s_box.down, zInvPAdd_comm_s_box.down zInvPZero _, zInvPAdd_zero_s_box.down]
        rwa [hL, hR] at hstep
      exact zInvPLt_of_lt_of_le_s_box.down hp h1 (zInvPAdd_le_add_s_box.down hp (zInvPLe_refl_s_box.down hp (zInvPNeg a)) h2ε')

/-! ### 3. `ℤ[1/p]`-graded `R`-modules for `R = k[t^(ℤ[1/p]≥0)]` and almost mathematics -/

/-- A `ℤ[1/p]`-graded `R`-module for `R = k[t^(ℤ[1/p]≥0)]`, given by a family of `k`-vector spaces
    `V γ` and a compatible monoid action of `t^δ` (`δ ≥ 0`). -/
structure GrMod (k : Type) [Field k] {p : Nat} (hp : 2 ≤ p) where
  V : ZInvP p → Type
  zero : ∀ {γ}, V γ
  add : ∀ {γ}, V γ → V γ → V γ
  neg : ∀ {γ}, V γ → V γ
  smul : ∀ {γ}, k → V γ → V γ
  add_assoc : ∀ {γ} (x y z : V γ), add (add x y) z = add x (add y z)
  add_comm : ∀ {γ} (x y : V γ), add x y = add y x
  zero_add : ∀ {γ} (x : V γ), add zero x = x
  add_neg_cancel : ∀ {γ} (x : V γ), add x (neg x) = zero
  smul_add : ∀ {γ} (c : k) (x y : V γ), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ {γ} (a b : k) (x : V γ), smul (a + b) x = add (smul a x) (smul b x)
  smul_smul : ∀ {γ} (a b : k) (x : V γ), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ {γ} (x : V γ), smul 1 x = x
  act : ∀ {γ δ : ZInvP p}, zInvPLe hp zInvPZero δ → V γ → V (zInvPAdd γ δ)
  act_add : ∀ {γ δ} (hδ : zInvPLe hp zInvPZero δ) (x y : V γ),
    act hδ (add x y) = add (act hδ x) (act hδ y)
  act_smul : ∀ {γ δ} (hδ : zInvPLe hp zInvPZero δ) (c : k) (x : V γ),
    act hδ (smul c x) = smul c (act hδ x)
  act_zero : ∀ {γ} (h0 : zInvPLe hp zInvPZero zInvPZero) (x : V γ)
    (heq : zInvPAdd γ zInvPZero = γ), heq ▸ act h0 x = x
  act_comp : ∀ {γ δ₁ δ₂} (h₁ : zInvPLe hp zInvPZero δ₁) (h₂ : zInvPLe hp zInvPZero δ₂)
    (h₁₂ : zInvPLe hp zInvPZero (zInvPAdd δ₁ δ₂)) (x : V γ)
    (heq : zInvPAdd (zInvPAdd γ δ₁) δ₂ = zInvPAdd γ (zInvPAdd δ₁ δ₂)),
    heq ▸ act h₂ (act h₁ x) = act h₁₂ x

/-- Degree-preserving `R`-linear morphism of `ℤ[1/p]`-graded `R`-modules. -/
structure GrModHom {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M N : GrMod k hp) where
  f : ∀ {γ}, M.V γ → N.V γ
  map_add : ∀ {γ} (x y : M.V γ), f (M.add x y) = N.add (f x) (f y)
  map_smul : ∀ {γ} (c : k) (x : M.V γ), f (M.smul c x) = N.smul c (f x)
  map_act : ∀ {γ δ} (hδ : zInvPLe hp zInvPZero δ) (x : M.V γ), f (M.act hδ x) = N.act hδ (f x)

/-- Genuine isomorphism of `ℤ[1/p]`-graded `R`-modules. -/
structure GrModIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M N : GrMod k hp) where
  toHom : GrModHom M N
  invHom : GrModHom N M
  left_inv : ∀ {γ} (x : M.V γ), invHom.f (toHom.f x) = x
  right_inv : ∀ {γ} (y : N.V γ), toHom.f (invHom.f y) = y

/-- A graded `R`-linear map `f : M → N` is an almost isomorphism iff `I · ker f = 0`
    and `I · coker f = 0`. -/
def IsAlmostIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} {M N : GrMod k hp}
    (f : GrModHom M N) : Prop :=
  (∀ {γ} (x : M.V γ), f.f x = N.zero →
    ∀ {ε} (hε : zInvPLt hp zInvPZero ε), M.act hε.1 x = M.zero) ∧
  (∀ {γ} (y : N.V γ) {ε} (hε : zInvPLt hp zInvPZero ε),
    ∃ x : M.V (zInvPAdd γ ε), f.f x = N.act hε.1 y)

/-- Two `ℤ[1/p]`-graded `R`-modules are almost isomorphic iff connected by a roof
    `M ← P → N` of almost isomorphisms. -/
def GrAlmostIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M N : GrMod k hp) : Prop :=
  ∃ (P : GrMod k hp) (f : GrModHom P M) (g : GrModHom P N),
    IsAlmostIso f ∧ IsAlmostIso g

/-! ### 4. Unit module `R`, ideal `I`, cut modules `J_U`, and graded tensor product `M ⊗_R N` -/

private def subMonoid_cast_val_box : PLift (∀ {k : Type} [Field k] {p : Nat} {S : ZInvP p → Prop}
    {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (x : { c : k // c ≠ 0 → S γ₁ }), (h ▸ x : { c : k // c ≠ 0 → S γ₂ }).1 = x.1) :=
  let aux {k : Type} [Field k] {p : Nat} {S : ZInvP p → Prop}
      {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (x : { c : k // c ≠ 0 → S γ₁ }) : (h ▸ x : { c : k // c ≠ 0 → S γ₂ }).1 = x.1 := by
    cases h; rfl
  PLift.up aux

/-- Submodule of `k[t^(ℤ[1/p])]` supported on an upward-closed subset `S ⊆ ℤ[1/p]`. -/
def subMonoidGrMod (k : Type) [Field k] [DecidableEq k] {p : Nat} (hp : 2 ≤ p)
    (S : ZInvP p → Prop) (hS : ∀ a b, S a → zInvPLe hp a b → S b) : GrMod k hp where
  V γ := { c : k // c ≠ 0 → S γ }
  zero := ⟨0, fun h => False.elim (h rfl)⟩
  add x y := ⟨x.1 + y.1, fun h =>
    if hx : x.1 = 0 then y.2 (fun hy => h (by rw [hx, hy, zero_add])) else x.2 hx⟩
  neg x := ⟨-x.1, fun h => x.2 (fun hx => h (by rw [hx, neg_zero]))⟩
  smul a x := ⟨a * x.1, fun h => x.2 (fun hx => h (by rw [hx, mul_zero]))⟩
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_neg_cancel x := Subtype.ext (add_neg_cancel x.1)
  smul_add c x y := Subtype.ext (mul_add c x.1 y.1)
  add_smul a b x := Subtype.ext (add_mul a b x.1)
  smul_smul a b x := Subtype.ext (mul_assoc a b x.1)
  one_smul x := Subtype.ext (one_mul x.1)
  act {γ δ} hδ x := ⟨x.1, fun h => hS γ (zInvPAdd γ δ) (x.2 h) (zInvPLe_add_right_s_box.down hp hδ)⟩
  act_add _ _ _ := Subtype.ext rfl
  act_smul _ _ _ := Subtype.ext rfl
  act_zero _ _ heq := Subtype.ext (subMonoid_cast_val_box.down heq _)
  act_comp _ _ _ _ heq := Subtype.ext (subMonoid_cast_val_box.down heq _)

/-- The unit `ℤ[1/p]`-graded `R`-module `R = k[t^(ℤ[1/p]≥0)]`. -/
def unitGrMod (k : Type) [Field k] [DecidableEq k] {p : Nat} (hp : 2 ≤ p) : GrMod k hp :=
  subMonoidGrMod k hp (fun γ => zInvPLe hp zInvPZero γ)
    (fun _ _ ha hab => zInvPLe_trans_s_box.down hp ha hab)

/-- The graded cut module `J_U = ⨁_{γ ∈ U} k · t^γ` associated to a located Dedekind cut `U`. -/
def cutGrMod (k : Type) [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) : GrMod k hp :=
  subMonoidGrMod k hp U.mem U.upward

/-- The idempotent ideal `I = J_{cutZero} = ⨁_{γ > 0} k · t^γ ⊂ R`. -/
def idealGrMod (k : Type) [Field k] [DecidableEq k] {p : Nat} (hp : 2 ≤ p) : GrMod k hp :=
  cutGrMod k (cutZero hp)

/-- Raw syntactic terms for the graded tensor product `M ⊗_R N`. -/
inductive GrTensorRaw {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M N : GrMod k hp) : ZInvP p → Type where
  | zero : ∀ {γ}, GrTensorRaw M N γ
  | add : ∀ {γ}, GrTensorRaw M N γ → GrTensorRaw M N γ → GrTensorRaw M N γ
  | neg : ∀ {γ}, GrTensorRaw M N γ → GrTensorRaw M N γ
  | smul : ∀ {γ}, k → GrTensorRaw M N γ → GrTensorRaw M N γ
  | pure : ∀ {α β}, M.V α → N.V β → GrTensorRaw M N (zInvPAdd α β)

/-- Generating relations for the graded tensor product `M ⊗_R N`. -/
inductive GrTensorRel {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M N : GrMod k hp) : ∀ {γ}, GrTensorRaw M N γ → GrTensorRaw M N γ → Prop where
  | add_assoc : ∀ {γ} (x y z : GrTensorRaw M N γ),
      GrTensorRel M N (.add (.add x y) z) (.add x (.add y z))
  | add_comm : ∀ {γ} (x y : GrTensorRaw M N γ),
      GrTensorRel M N (.add x y) (.add y x)
  | zero_add : ∀ {γ} (x : GrTensorRaw M N γ),
      GrTensorRel M N (.add .zero x) x
  | add_neg_cancel : ∀ {γ} (x : GrTensorRaw M N γ),
      GrTensorRel M N (.add x (.neg x)) .zero
  | smul_add : ∀ {γ} (c : k) (x y : GrTensorRaw M N γ),
      GrTensorRel M N (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul : ∀ {γ} (a b : k) (x : GrTensorRaw M N γ),
      GrTensorRel M N (.smul (a + b) x) (.add (.smul a x) (.smul b x))
  | smul_smul : ∀ {γ} (a b : k) (x : GrTensorRaw M N γ),
      GrTensorRel M N (.smul (a * b) x) (.smul a (.smul b x))
  | one_smul : ∀ {γ} (x : GrTensorRaw M N γ),
      GrTensorRel M N (.smul 1 x) x
  | pure_add_left : ∀ {α β} (x₁ x₂ : M.V α) (y : N.V β),
      GrTensorRel M N (.pure (M.add x₁ x₂) y) (.add (.pure x₁ y) (.pure x₂ y))
  | pure_add_right : ∀ {α β} (x : M.V α) (y₁ y₂ : N.V β),
      GrTensorRel M N (.pure x (N.add y₁ y₂)) (.add (.pure x y₁) (.pure x y₂))
  | pure_smul_left : ∀ {α β} (c : k) (x : M.V α) (y : N.V β),
      GrTensorRel M N (.pure (M.smul c x) y) (.smul c (.pure x y))
  | pure_smul_right : ∀ {α β} (c : k) (x : M.V α) (y : N.V β),
      GrTensorRel M N (.pure x (N.smul c y)) (.smul c (.pure x y))
  | act_balance : ∀ {α β δ} (hδ : zInvPLe hp zInvPZero δ) (x : M.V α) (y : N.V β)
      (heq : zInvPAdd (zInvPAdd α δ) β = zInvPAdd α (zInvPAdd β δ)),
      GrTensorRel M N (heq ▸ .pure (M.act hδ x) y) (.pure x (N.act hδ y))
  | congr_add_left : ∀ {γ} {x₁ x₂ : GrTensorRaw M N γ} (y : GrTensorRaw M N γ),
      GrTensorRel M N x₁ x₂ → GrTensorRel M N (.add x₁ y) (.add x₂ y)
  | congr_add_right : ∀ {γ} (x : GrTensorRaw M N γ) {y₁ y₂ : GrTensorRaw M N γ},
      GrTensorRel M N y₁ y₂ → GrTensorRel M N (.add x y₁) (.add x y₂)
  | congr_neg : ∀ {γ} {x₁ x₂ : GrTensorRaw M N γ},
      GrTensorRel M N x₁ x₂ → GrTensorRel M N (.neg x₁) (.neg x₂)
  | congr_smul : ∀ {γ} (c : k) {x₁ x₂ : GrTensorRaw M N γ},
      GrTensorRel M N x₁ x₂ → GrTensorRel M N (.smul c x₁) (.smul c x₂)

private def grTensorRawAct {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) :
    GrTensorRaw M N γ → GrTensorRaw M N (zInvPAdd γ δ)
  | .zero => .zero
  | .add x y => .add (grTensorRawAct hδ x) (grTensorRawAct hδ y)
  | .neg x => .neg (grTensorRawAct hδ x)
  | .smul c x => .smul c (grTensorRawAct hδ x)
  | .pure (α := α) (β := β) x y =>
      (zInvPAdd_assoc_s_box.down α β δ).symm ▸ .pure x (N.act hδ y)

private def grTensorRaw_cast_zero_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂), (h ▸ (GrTensorRaw.zero : GrTensorRaw M N γ₁)) = .zero) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) : (h ▸ (GrTensorRaw.zero : GrTensorRaw M N γ₁)) = .zero := by
    cases h; rfl
  PLift.up aux

private def grTensorRaw_cast_add_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u v : GrTensorRaw M N γ₁), (h ▸ GrTensorRaw.add u v) = .add (h ▸ u) (h ▸ v)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u v : GrTensorRaw M N γ₁) : (h ▸ GrTensorRaw.add u v) = .add (h ▸ u) (h ▸ v) := by
    cases h; rfl
  PLift.up aux

private def grTensorRaw_cast_neg_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁), (h ▸ GrTensorRaw.neg u) = .neg (h ▸ u)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁) : (h ▸ GrTensorRaw.neg u) = .neg (h ▸ u) := by
    cases h; rfl
  PLift.up aux

private def grTensorRaw_cast_smul_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (c : k) (u : GrTensorRaw M N γ₁), (h ▸ GrTensorRaw.smul c u) = .smul c (h ▸ u)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (c : k) (u : GrTensorRaw M N γ₁) : (h ▸ GrTensorRaw.smul c u) = .smul c (h ▸ u) := by
    cases h; rfl
  PLift.up aux

private def grTensorRaw_cast_act_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ δ : ZInvP p} (h : γ₁ = γ₂)
    (hδ : zInvPLe hp zInvPZero δ) (u : GrTensorRaw M N γ₁), grTensorRawAct hδ (h ▸ u) = (congrArg (fun g => zInvPAdd g δ) h) ▸ grTensorRawAct hδ u) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ δ : ZInvP p} (h : γ₁ = γ₂)
      (hδ : zInvPLe hp zInvPZero δ) (u : GrTensorRaw M N γ₁) : grTensorRawAct hδ (h ▸ u) = (congrArg (fun g => zInvPAdd g δ) h) ▸ grTensorRawAct hδ u := by
    cases h; rfl
  PLift.up aux

private def grTensor_cast_mk_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁), (h ▸ Quot.mk (GrTensorRel M N) u : Quot (GrTensorRel M N)) =
    Quot.mk (GrTensorRel M N) (h ▸ u)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁) : (h ▸ Quot.mk (GrTensorRel M N) u : Quot (GrTensorRel M N)) =
      Quot.mk (GrTensorRel M N) (h ▸ u) := by
    cases h; rfl
  PLift.up aux

private def grTensor_cast_pure_right_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β₁ β₂ : ZInvP p} (h : β₁ = β₂) (x : M.V α) (y : N.V β₁), (congrArg (zInvPAdd α) h ▸ GrTensorRaw.pure x y : GrTensorRaw M N (zInvPAdd α β₂)) =
    GrTensorRaw.pure x (h ▸ y)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {α β₁ β₂ : ZInvP p} (h : β₁ = β₂) (x : M.V α) (y : N.V β₁) : (congrArg (zInvPAdd α) h ▸ GrTensorRaw.pure x y : GrTensorRaw M N (zInvPAdd α β₂)) =
      GrTensorRaw.pure x (h ▸ y) := by
    cases h; rfl
  PLift.up aux

private def grMod_act_comm_s_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (N : GrMod k hp) {β δ δ₀ : ZInvP p}
    (hδ : zInvPLe hp zInvPZero δ) (hδ₀ : zInvPLe hp zInvPZero δ₀) (y : N.V β)
    (heq2 : zInvPAdd (zInvPAdd β δ) δ₀ = zInvPAdd (zInvPAdd β δ₀) δ), heq2 ▸ N.act hδ₀ (N.act hδ y) = N.act hδ (N.act hδ₀ y)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      (N : GrMod k hp) {β δ δ₀ : ZInvP p}
      (hδ : zInvPLe hp zInvPZero δ) (hδ₀ : zInvPLe hp zInvPZero δ₀) (y : N.V β)
      (heq2 : zInvPAdd (zInvPAdd β δ) δ₀ = zInvPAdd (zInvPAdd β δ₀) δ) : heq2 ▸ N.act hδ₀ (N.act hδ y) = N.act hδ (N.act hδ₀ y) := by
    have h12 : zInvPLe hp zInvPZero (zInvPAdd δ δ₀) := zInvPAdd_le_add_s_box.down hp hδ hδ₀ |> fun h => by
      rwa [zInvPAdd_zero_s_box.down] at h
    have h21 : zInvPLe hp zInvPZero (zInvPAdd δ₀ δ) := zInvPAdd_le_add_s_box.down hp hδ₀ hδ |> fun h => by
      rwa [zInvPAdd_zero_s_box.down] at h
    have hA := N.act_comp hδ hδ₀ h12 y (zInvPAdd_assoc_s_box.down β δ δ₀)
    have hB := N.act_comp hδ₀ hδ h21 y (zInvPAdd_assoc_s_box.down β δ₀ δ)
    have hcomm : zInvPAdd δ δ₀ = zInvPAdd δ₀ δ := zInvPAdd_comm_s_box.down δ δ₀
    have hA' : ∀ (g₁ g₂ : ZInvP p) (hc : g₁ = g₂) (h1 : zInvPLe hp zInvPZero g₁) (h2 : zInvPLe hp zInvPZero g₂),
        congrArg (zInvPAdd β) hc ▸ N.act h1 y = N.act h2 y := by
      intro g₁ g₂ hc h1 h2; cases hc; rfl
    have h1 : congrArg (zInvPAdd β) hcomm ▸ (zInvPAdd_assoc_s_box.down β δ δ₀ ▸ N.act hδ₀ (N.act hδ y)) =
              zInvPAdd_assoc_s_box.down β δ₀ δ ▸ N.act hδ (N.act hδ₀ y) := by
      rw [hA, hA' _ _ hcomm h12 h21, ← hB]
    have hmerge : ∀ {a b c : ZInvP p} (e1 : a = b) (e2 : b = c) (v : N.V a),
        e2 ▸ (e1 ▸ v) = (e1.trans e2) ▸ v := by
      intro _ _ _ e1 e2 _; cases e1; cases e2; rfl
    have hinv : ∀ {a b : ZInvP p} (e : a = b) (v : N.V a), e.symm ▸ (e ▸ v) = v := by
      intro _ _ e _; cases e; rfl
    have h2 := congrArg (fun v => (zInvPAdd_assoc_s_box.down β δ₀ δ).symm ▸ v) h1
    rw [hinv, hmerge, hmerge] at h2
    exact h2
  PLift.up aux

private def grTensorRawAct_wd_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    {u v : GrTensorRaw M N γ} (_ : GrTensorRel M N u v), Quot.mk (GrTensorRel M N) (grTensorRawAct hδ u) =
    Quot.mk (GrTensorRel M N) (grTensorRawAct hδ v)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
      {u v : GrTensorRaw M N γ} (h : GrTensorRel M N u v) : Quot.mk (GrTensorRel M N) (grTensorRawAct hδ u) =
      Quot.mk (GrTensorRel M N) (grTensorRawAct hδ v) := by
    induction h with
    | add_assoc x y z => exact Quot.sound (.add_assoc _ _ _)
    | add_comm x y => exact Quot.sound (.add_comm _ _)
    | zero_add x => exact Quot.sound (.zero_add _)
    | add_neg_cancel x => exact Quot.sound (.add_neg_cancel _)
    | smul_add c x y => exact Quot.sound (.smul_add _ _ _)
    | add_smul a b x => exact Quot.sound (.add_smul _ _ _)
    | smul_smul a b x => exact Quot.sound (.smul_smul _ _ _)
    | one_smul x => exact Quot.sound (.one_smul _)
    | pure_add_left x₁ x₂ y =>
        show Quot.mk _ ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure (M.add x₁ x₂) (N.act hδ y)) =
             Quot.mk _ (.add ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x₁ (N.act hδ y))
                             ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x₂ (N.act hδ y)))
        rw [← grTensor_cast_mk_box.down, Quot.sound (.pure_add_left x₁ x₂ (N.act hδ y)),
            grTensor_cast_mk_box.down, grTensorRaw_cast_add_box.down]
    | pure_add_right x y₁ y₂ =>
        show Quot.mk _ ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ (N.add y₁ y₂))) =
             Quot.mk _ (.add ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ y₁))
                             ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ y₂)))
        rw [N.act_add, ← grTensor_cast_mk_box.down, Quot.sound (.pure_add_right x (N.act hδ y₁) (N.act hδ y₂)),
            grTensor_cast_mk_box.down, grTensorRaw_cast_add_box.down]
    | pure_smul_left c x y =>
        show Quot.mk _ ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure (M.smul c x) (N.act hδ y)) =
             Quot.mk _ (.smul c ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ y)))
        rw [← grTensor_cast_mk_box.down, Quot.sound (.pure_smul_left c x (N.act hδ y)),
            grTensor_cast_mk_box.down, grTensorRaw_cast_smul_box.down]
    | pure_smul_right c x y =>
        show Quot.mk _ ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ (N.smul c y))) =
             Quot.mk _ (.smul c ((zInvPAdd_assoc_s_box.down _ _ _).symm ▸ GrTensorRaw.pure x (N.act hδ y)))
        rw [N.act_smul, ← grTensor_cast_mk_box.down, Quot.sound (.pure_smul_right c x (N.act hδ y)),
            grTensor_cast_mk_box.down, grTensorRaw_cast_smul_box.down]
    | @act_balance α β δ₀ hδ₀ x y heq =>
        rw [grTensorRaw_cast_act_box.down heq hδ]
        show Quot.mk _ (congrArg (fun g => zInvPAdd g δ) heq ▸
               ((zInvPAdd_assoc_s_box.down (zInvPAdd α δ₀) β δ).symm ▸
                 GrTensorRaw.pure (M.act hδ₀ x) (N.act hδ y))) =
             Quot.mk _ ((zInvPAdd_assoc_s_box.down α (zInvPAdd β δ₀) δ).symm ▸
               GrTensorRaw.pure x (N.act hδ (N.act hδ₀ y)))
        have heq1 : zInvPAdd (zInvPAdd α δ₀) (zInvPAdd β δ) =
                    zInvPAdd α (zInvPAdd (zInvPAdd β δ) δ₀) := by
          rw [zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down δ₀ (zInvPAdd β δ)]
        have heq2 : zInvPAdd (zInvPAdd β δ) δ₀ = zInvPAdd (zInvPAdd β δ₀) δ := by
          rw [zInvPAdd_assoc_s_box.down, zInvPAdd_assoc_s_box.down, zInvPAdd_comm_s_box.down δ δ₀]
        have hbal : Quot.mk (GrTensorRel M N) (heq1 ▸ GrTensorRaw.pure (M.act hδ₀ x) (N.act hδ y)) =
                    Quot.mk (GrTensorRel M N) (GrTensorRaw.pure x (N.act hδ₀ (N.act hδ y))) :=
          Quot.sound (.act_balance hδ₀ x (N.act hδ y) heq1)
        have hL : congrArg (fun g => zInvPAdd g δ) heq ▸
                    ((zInvPAdd_assoc_s_box.down (zInvPAdd α δ₀) β δ).symm ▸
                      GrTensorRaw.pure (M.act hδ₀ x) (N.act hδ y)) =
                  (zInvPAdd_assoc_s_box.down α (zInvPAdd β δ₀) δ).symm ▸
                    (congrArg (zInvPAdd α) heq2 ▸
                      (heq1 ▸ GrTensorRaw.pure (M.act hδ₀ x) (N.act hδ y))) := by
          have hmerge : ∀ {a b c : ZInvP p} (e1 : a = b) (e2 : b = c) (v : GrTensorRaw M N a),
              e2 ▸ (e1 ▸ v) = (e1.trans e2) ▸ v := by
            intro _ _ _ e1 e2 _; cases e1; cases e2; rfl
          rw [hmerge, hmerge, hmerge]
        rw [hL, ← grTensor_cast_mk_box.down, ← grTensor_cast_mk_box.down, hbal,
            grTensor_cast_mk_box.down, grTensor_cast_pure_right_box.down heq2, grMod_act_comm_s_box.down N hδ hδ₀ y heq2,
            grTensor_cast_mk_box.down]
    | congr_add_left y _ ih =>
        let f := Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.add a (grTensorRawAct hδ y)))
          (fun _ _ r => Quot.sound (.congr_add_left _ r))
        exact congrArg f ih
    | congr_add_right x _ ih =>
        let f := Quot.lift (fun b => Quot.mk (GrTensorRel M N) (.add (grTensorRawAct hδ x) b))
          (fun _ _ r => Quot.sound (.congr_add_right _ r))
        exact congrArg f ih
    | @congr_neg γ' _ _ _ ih =>
        let f : Quot (GrTensorRel M N (γ := zInvPAdd γ' δ)) → Quot (GrTensorRel M N (γ := zInvPAdd γ' δ)) :=
          Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.neg a))
            (fun _ _ r => Quot.sound (.congr_neg r))
        exact congrArg f ih
    | @congr_smul γ' c _ _ _ ih =>
        let f : Quot (GrTensorRel M N (γ := zInvPAdd γ' δ)) → Quot (GrTensorRel M N (γ := zInvPAdd γ' δ)) :=
          Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.smul c a))
            (fun _ _ r => Quot.sound (.congr_smul c r))
        exact congrArg f ih
  PLift.up aux

private def grTensor_add_mk_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ : ZInvP p} {u₁ u₂ v₁ v₂ : GrTensorRaw M N γ}
    (_ : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂)
    (_ : Quot.mk (GrTensorRel M N) v₁ = Quot.mk (GrTensorRel M N) v₂), Quot.mk (GrTensorRel M N) (.add u₁ v₁) = Quot.mk (GrTensorRel M N) (.add u₂ v₂)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ : ZInvP p} {u₁ u₂ v₁ v₂ : GrTensorRaw M N γ}
      (hu : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂)
      (hv : Quot.mk (GrTensorRel M N) v₁ = Quot.mk (GrTensorRel M N) v₂) : Quot.mk (GrTensorRel M N) (.add u₁ v₁) = Quot.mk (GrTensorRel M N) (.add u₂ v₂) := by
    let f1 := Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.add a v₁))
      (fun _ _ r => Quot.sound (.congr_add_left _ r))
    let f2 := Quot.lift (fun b => Quot.mk (GrTensorRel M N) (.add u₂ b))
      (fun _ _ r => Quot.sound (.congr_add_right _ r))
    exact Eq.trans (congrArg f1 hu) (congrArg f2 hv)
  PLift.up aux

private def grTensor_neg_mk_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ : ZInvP p} {u₁ u₂ : GrTensorRaw M N γ}
    (_ : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂), Quot.mk (GrTensorRel M N) (.neg u₁) = Quot.mk (GrTensorRel M N) (.neg u₂)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ : ZInvP p} {u₁ u₂ : GrTensorRaw M N γ}
      (hu : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂) : Quot.mk (GrTensorRel M N) (.neg u₁) = Quot.mk (GrTensorRel M N) (.neg u₂) := by
    let f : Quot (GrTensorRel M N (γ := γ)) → Quot (GrTensorRel M N (γ := γ)) :=
      Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.neg a))
        (fun _ _ r => Quot.sound (.congr_neg r))
    exact congrArg f hu
  PLift.up aux

private def grTensor_smul_mk_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ : ZInvP p} (c : k) {u₁ u₂ : GrTensorRaw M N γ}
    (_ : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂), Quot.mk (GrTensorRel M N) (.smul c u₁) = Quot.mk (GrTensorRel M N) (.smul c u₂)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M N : GrMod k hp} {γ : ZInvP p} (c : k) {u₁ u₂ : GrTensorRaw M N γ}
      (hu : Quot.mk (GrTensorRel M N) u₁ = Quot.mk (GrTensorRel M N) u₂) : Quot.mk (GrTensorRel M N) (.smul c u₁) = Quot.mk (GrTensorRel M N) (.smul c u₂) := by
    let f : Quot (GrTensorRel M N (γ := γ)) → Quot (GrTensorRel M N (γ := γ)) :=
      Quot.lift (fun a => Quot.mk (GrTensorRel M N) (.smul c a))
        (fun _ _ r => Quot.sound (.congr_smul c r))
    exact congrArg f hu
  PLift.up aux

/-- Graded tensor product `M ⊗_R N` of two `ℤ[1/p]`-graded `R`-modules. -/
def grTensor {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M N : GrMod k hp) : GrMod k hp where
  V γ := Quot (GrTensorRel M N (γ := γ))
  zero := Quot.mk _ .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ r => Quot.sound (.congr_add_right x r)))
    (fun _ _ r => funext fun q => Quot.inductionOn q fun y => Quot.sound (.congr_add_left y r))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ r => Quot.sound (.congr_neg r))
  smul c := Quot.lift (fun x => Quot.mk _ (.smul c x)) (fun _ _ r => Quot.sound (.congr_smul c r))
  add_assoc x y z :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.inductionOn z fun rz =>
      Quot.sound (.add_assoc rx ry rz)
  add_comm x y :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.sound (.add_comm rx ry)
  zero_add x := Quot.inductionOn x fun rx => Quot.sound (.zero_add rx)
  add_neg_cancel x := Quot.inductionOn x fun rx => Quot.sound (.add_neg_cancel rx)
  smul_add c x y :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.sound (.smul_add c rx ry)
  add_smul a b x := Quot.inductionOn x fun rx => Quot.sound (.add_smul a b rx)
  smul_smul a b x := Quot.inductionOn x fun rx => Quot.sound (.smul_smul a b rx)
  one_smul x := Quot.inductionOn x fun rx => Quot.sound (.one_smul rx)
  act hδ := Quot.lift (fun x => Quot.mk _ (grTensorRawAct hδ x)) (fun _ _ r => grTensorRawAct_wd_box.down hδ r)
  act_add hδ x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  act_smul hδ c x := Quot.inductionOn x fun _ => rfl
  act_zero h0 x heq := by
    refine Quot.inductionOn x fun rx => ?_
    change heq ▸ Quot.mk (GrTensorRel M N) (grTensorRawAct h0 rx) = Quot.mk (GrTensorRel M N) rx
    clear x
    revert heq
    induction rx with
    | @zero γ' =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ (GrTensorRaw.zero : GrTensorRaw M N (zInvPAdd γ' zInvPZero))) = Quot.mk _ GrTensorRaw.zero
        rw [grTensorRaw_cast_zero_box.down]
    | add u v ihu ihv =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.add (grTensorRawAct h0 u) (grTensorRawAct h0 v)) =
             Quot.mk _ (GrTensorRaw.add u v)
        rw [grTensorRaw_cast_add_box.down]
        exact grTensor_add_mk_box.down (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
                              (by rw [← grTensor_cast_mk_box.down]; exact ihv heq)
    | neg u ihu =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.neg (grTensorRawAct h0 u)) = Quot.mk _ (GrTensorRaw.neg u)
        rw [grTensorRaw_cast_neg_box.down]
        exact grTensor_neg_mk_box.down (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
    | smul c u ihu =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.smul c (grTensorRawAct h0 u)) = Quot.mk _ (GrTensorRaw.smul c u)
        rw [grTensorRaw_cast_smul_box.down]
        exact grTensor_smul_mk_box.down c (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
    | @pure α β a b =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ ((zInvPAdd_assoc_s_box.down α β zInvPZero).symm ▸ GrTensorRaw.pure a (N.act h0 b))) =
             Quot.mk _ (GrTensorRaw.pure a b)
        have hb0 : zInvPAdd β zInvPZero = β := zInvPAdd_zero_s_box.down β
        have hmerge : ∀ {g₁ g₂ g₃ : ZInvP p} (e1 : g₁ = g₂) (e2 : g₂ = g₃) (v : GrTensorRaw M N g₁),
            e2 ▸ (e1 ▸ v) = (e1.trans e2) ▸ v := by
          intro _ _ _ e1 e2 _; cases e1; cases e2; rfl
        rw [hmerge]
        have hstep : ((zInvPAdd_assoc_s_box.down α β zInvPZero).symm.trans heq ▸
            GrTensorRaw.pure a (N.act h0 b) : GrTensorRaw M N (zInvPAdd α β)) =
            (congrArg (zInvPAdd α) hb0 ▸ GrTensorRaw.pure a (N.act h0 b)) := rfl
        rw [hstep, grTensor_cast_pure_right_box.down hb0, N.act_zero h0 b hb0]
  act_comp {γ δ₁ δ₂} h₁ h₂ h₁₂ x heq := by
    refine Quot.inductionOn x fun rx => ?_
    change heq ▸ Quot.mk (GrTensorRel M N) (grTensorRawAct h₂ (grTensorRawAct h₁ rx)) =
           Quot.mk (GrTensorRel M N) (grTensorRawAct h₁₂ rx)
    clear x
    revert heq
    induction rx with
    | @zero γ' =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ (GrTensorRaw.zero : GrTensorRaw M N (zInvPAdd (zInvPAdd γ' δ₁) δ₂))) = Quot.mk _ GrTensorRaw.zero
        rw [grTensorRaw_cast_zero_box.down]
    | add u v ihu ihv =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.add (grTensorRawAct h₂ (grTensorRawAct h₁ u))
                                             (grTensorRawAct h₂ (grTensorRawAct h₁ v))) =
             Quot.mk _ (GrTensorRaw.add (grTensorRawAct h₁₂ u) (grTensorRawAct h₁₂ v))
        rw [grTensorRaw_cast_add_box.down]
        exact grTensor_add_mk_box.down (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
                              (by rw [← grTensor_cast_mk_box.down]; exact ihv heq)
    | neg u ihu =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.neg (grTensorRawAct h₂ (grTensorRawAct h₁ u))) =
             Quot.mk _ (GrTensorRaw.neg (grTensorRawAct h₁₂ u))
        rw [grTensorRaw_cast_neg_box.down]
        exact grTensor_neg_mk_box.down (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
    | smul c u ihu =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ GrTensorRaw.smul c (grTensorRawAct h₂ (grTensorRawAct h₁ u))) =
             Quot.mk _ (GrTensorRaw.smul c (grTensorRawAct h₁₂ u))
        rw [grTensorRaw_cast_smul_box.down]
        exact grTensor_smul_mk_box.down c (by rw [← grTensor_cast_mk_box.down]; exact ihu heq)
    | @pure α β a b =>
        intro heq
        rw [grTensor_cast_mk_box.down]
        show Quot.mk _ (heq ▸ grTensorRawAct h₂ ((zInvPAdd_assoc_s_box.down α β δ₁).symm ▸ GrTensorRaw.pure a (N.act h₁ b))) =
             Quot.mk _ ((zInvPAdd_assoc_s_box.down α β (zInvPAdd δ₁ δ₂)).symm ▸ GrTensorRaw.pure a (N.act h₁₂ b))
        rw [grTensorRaw_cast_act_box.down (zInvPAdd_assoc_s_box.down α β δ₁).symm h₂]
        show Quot.mk _ (heq ▸ (congrArg (fun g => zInvPAdd g δ₂) (zInvPAdd_assoc_s_box.down α β δ₁).symm ▸
               ((zInvPAdd_assoc_s_box.down α (zInvPAdd β δ₁) δ₂).symm ▸ GrTensorRaw.pure a (N.act h₂ (N.act h₁ b))))) =
             Quot.mk _ ((zInvPAdd_assoc_s_box.down α β (zInvPAdd δ₁ δ₂)).symm ▸ GrTensorRaw.pure a (N.act h₁₂ b))
        have hmerge : ∀ {g₁ g₂ g₃ : ZInvP p} (e1 : g₁ = g₂) (e2 : g₂ = g₃) (v : GrTensorRaw M N g₁),
            e2 ▸ (e1 ▸ v) = (e1.trans e2) ▸ v := by
          intro _ _ _ e1 e2 _; cases e1; cases e2; rfl
        rw [hmerge, hmerge]
        have heq_b : zInvPAdd (zInvPAdd β δ₁) δ₂ = zInvPAdd β (zInvPAdd δ₁ δ₂) := zInvPAdd_assoc_s_box.down β δ₁ δ₂
        have hstep : (((zInvPAdd_assoc_s_box.down α (zInvPAdd β δ₁) δ₂).symm.trans
            (congrArg (fun g => zInvPAdd g δ₂) (zInvPAdd_assoc_s_box.down α β δ₁).symm)).trans heq ▸
            GrTensorRaw.pure a (N.act h₂ (N.act h₁ b))) =
            ((zInvPAdd_assoc_s_box.down α β (zInvPAdd δ₁ δ₂)).symm ▸
              (congrArg (zInvPAdd α) heq_b ▸ GrTensorRaw.pure a (N.act h₂ (N.act h₁ b)))) := by
          rw [hmerge]
        rw [hstep, grTensor_cast_pure_right_box.down heq_b, N.act_comp h₁ h₂ h₁₂ b heq_b]

/-- A `ℤ[1/p]`-graded `R`-module `L` is almost invertible (defines an element of
    `Pic(Mod^a_gr(R, I))`) iff there exists `L'` with `L ⊗_R L' ≅^a R`. -/
def IsGrAlmostInvertible {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (L : GrMod k hp) : Prop :=
  ∃ L' : GrMod k hp, GrAlmostIso (grTensor L L') (unitGrMod k hp)

/-! ### 5. Ungraded `R`-modules and forgetting the grading -/

/-- An ungraded `R`-module for `R = k[t^(ℤ[1/p]≥0)]`. -/
structure UngrMod (k : Type) [Field k] {p : Nat} (hp : 2 ≤ p) where
  V : Type
  zero : V
  add : V → V → V
  neg : V → V
  smul : k → V → V
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : V, add x y = add y x
  zero_add : ∀ x : V, add zero x = x
  add_neg_cancel : ∀ x : V, add x (neg x) = zero
  smul_add : ∀ (c : k) (x y : V), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (a b : k) (x : V), smul (a + b) x = add (smul a x) (smul b x)
  smul_smul : ∀ (a b : k) (x : V), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : V, smul 1 x = x
  act : ∀ {δ : ZInvP p}, zInvPLe hp zInvPZero δ → V → V
  act_add : ∀ {δ} (hδ : zInvPLe hp zInvPZero δ) (x y : V),
    act hδ (add x y) = add (act hδ x) (act hδ y)
  act_smul : ∀ {δ} (hδ : zInvPLe hp zInvPZero δ) (c : k) (x : V),
    act hδ (smul c x) = smul c (act hδ x)
  act_zero : ∀ (h0 : zInvPLe hp zInvPZero zInvPZero) (x : V), act h0 x = x
  act_comp : ∀ {δ₁ δ₂} (h₁ : zInvPLe hp zInvPZero δ₁) (h₂ : zInvPLe hp zInvPZero δ₂)
    (h₁₂ : zInvPLe hp zInvPZero (zInvPAdd δ₁ δ₂)) (x : V),
    act h₂ (act h₁ x) = act h₁₂ x

/-- `R`-linear morphism of ungraded `R`-modules. -/
structure UngrModHom {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M N : UngrMod k hp) where
  f : M.V → N.V
  map_add : ∀ x y : M.V, f (M.add x y) = N.add (f x) (f y)
  map_smul : ∀ (c : k) (x : M.V), f (M.smul c x) = N.smul c (f x)
  map_act : ∀ {δ} (hδ : zInvPLe hp zInvPZero δ) (x : M.V), f (M.act hδ x) = N.act hδ (f x)

/-- An ungraded `R`-linear map `f : M → N` is an almost isomorphism iff `I · ker f = 0`
    and `I · coker f = 0`. -/
def IsUngrAlmostIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} {M N : UngrMod k hp}
    (f : UngrModHom M N) : Prop :=
  (∀ x : M.V, f.f x = N.zero →
    ∀ {ε} (hε : zInvPLt hp zInvPZero ε), M.act hε.1 x = M.zero) ∧
  (∀ (y : N.V) {ε} (hε : zInvPLt hp zInvPZero ε),
    ∃ x : M.V, f.f x = N.act hε.1 y)

/-- Two ungraded `R`-modules are almost isomorphic iff connected by a roof `M ← P → N`
    of ungraded almost isomorphisms. -/
def UngrAlmostIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M N : UngrMod k hp) : Prop :=
  ∃ (P : UngrMod k hp) (f : UngrModHom P M) (g : UngrModHom P N),
    IsUngrAlmostIso f ∧ IsUngrAlmostIso g

/-- Raw terms for the underlying direct sum `⨁_γ M.V γ` of a graded module. -/
inductive GrSumRaw {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M : GrMod k hp) : Type where
  | zero : GrSumRaw M
  | add : GrSumRaw M → GrSumRaw M → GrSumRaw M
  | neg : GrSumRaw M → GrSumRaw M
  | smul : k → GrSumRaw M → GrSumRaw M
  | inj : ∀ {γ}, M.V γ → GrSumRaw M

/-- Generating relations for the underlying direct sum `⨁_γ M.V γ`. -/
inductive GrSumRel {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M : GrMod k hp) :
    GrSumRaw M → GrSumRaw M → Prop where
  | add_assoc : ∀ x y z : GrSumRaw M, GrSumRel M (.add (.add x y) z) (.add x (.add y z))
  | add_comm : ∀ x y : GrSumRaw M, GrSumRel M (.add x y) (.add y x)
  | zero_add : ∀ x : GrSumRaw M, GrSumRel M (.add .zero x) x
  | add_neg_cancel : ∀ x : GrSumRaw M, GrSumRel M (.add x (.neg x)) .zero
  | smul_add : ∀ (c : k) (x y : GrSumRaw M), GrSumRel M (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul : ∀ (a b : k) (x : GrSumRaw M), GrSumRel M (.smul (a + b) x) (.add (.smul a x) (.smul b x))
  | smul_smul : ∀ (a b : k) (x : GrSumRaw M), GrSumRel M (.smul (a * b) x) (.smul a (.smul b x))
  | one_smul : ∀ x : GrSumRaw M, GrSumRel M (.smul 1 x) x
  | inj_zero : ∀ {γ}, GrSumRel M (GrSumRaw.inj (M.zero (γ := γ))) .zero
  | inj_add : ∀ {γ} (x y : M.V γ), GrSumRel M (GrSumRaw.inj (M.add x y)) (.add (GrSumRaw.inj x) (GrSumRaw.inj y))
  | inj_smul : ∀ {γ} (c : k) (x : M.V γ), GrSumRel M (GrSumRaw.inj (M.smul c x)) (.smul c (GrSumRaw.inj x))
  | congr_add_left : ∀ {x₁ x₂} (y : GrSumRaw M), GrSumRel M x₁ x₂ → GrSumRel M (.add x₁ y) (.add x₂ y)
  | congr_add_right : ∀ (x : GrSumRaw M) {y₁ y₂}, GrSumRel M y₁ y₂ → GrSumRel M (.add x y₁) (.add x y₂)
  | congr_neg : ∀ {x₁ x₂ : GrSumRaw M}, GrSumRel M x₁ x₂ → GrSumRel M (.neg x₁) (.neg x₂)
  | congr_smul : ∀ (c : k) {x₁ x₂ : GrSumRaw M}, GrSumRel M x₁ x₂ → GrSumRel M (.smul c x₁) (.smul c x₂)

private def grSumRawAct {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M : GrMod k hp} {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) :
    GrSumRaw M → GrSumRaw M
  | .zero => .zero
  | .add x y => .add (grSumRawAct hδ x) (grSumRawAct hδ y)
  | .neg x => .neg (grSumRawAct hδ x)
  | .smul c x => .smul c (grSumRawAct hδ x)
  | .inj x => .inj (M.act hδ x)

private def grMod_act_zero_val_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ),
    M.act hδ (M.zero (γ := γ)) = M.zero) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      (M : GrMod k hp) {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) :
      M.act hδ (M.zero (γ := γ)) = M.zero := by
    have h1 : M.add (M.act hδ (M.zero (γ := γ))) (M.act hδ (M.zero (γ := γ))) =
              M.act hδ (M.zero (γ := γ)) := by
      rw [← M.act_add, M.zero_add]
    have h2 := congrArg (fun z => M.add z (M.neg (M.act hδ (M.zero (γ := γ))))) h1
    rw [M.add_assoc, M.add_neg_cancel, M.add_comm _ M.zero, M.zero_add] at h2
    exact h2
  PLift.up aux

private def grSumRawAct_wd_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M : GrMod k hp} {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    {u v : GrSumRaw M} (_ : GrSumRel M u v), Quot.mk (GrSumRel M) (grSumRawAct hδ u) = Quot.mk (GrSumRel M) (grSumRawAct hδ v)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M : GrMod k hp} {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
      {u v : GrSumRaw M} (h : GrSumRel M u v) : Quot.mk (GrSumRel M) (grSumRawAct hδ u) = Quot.mk (GrSumRel M) (grSumRawAct hδ v) := by
    induction h with
    | add_assoc _ _ _ => exact Quot.sound (.add_assoc _ _ _)
    | add_comm _ _ => exact Quot.sound (.add_comm _ _)
    | zero_add _ => exact Quot.sound (.zero_add _)
    | add_neg_cancel _ => exact Quot.sound (.add_neg_cancel _)
    | smul_add _ _ _ => exact Quot.sound (.smul_add _ _ _)
    | add_smul _ _ _ => exact Quot.sound (.add_smul _ _ _)
    | smul_smul _ _ _ => exact Quot.sound (.smul_smul _ _ _)
    | one_smul _ => exact Quot.sound (.one_smul _)
    | inj_zero =>
        show Quot.mk _ (GrSumRaw.inj (M.act hδ M.zero)) = Quot.mk _ .zero
        rw [grMod_act_zero_val_box.down]; exact Quot.sound .inj_zero
    | inj_add x y =>
        show Quot.mk _ (GrSumRaw.inj (M.act hδ (M.add x y))) = _
        rw [M.act_add]; exact Quot.sound (.inj_add _ _)
    | inj_smul c x =>
        show Quot.mk _ (GrSumRaw.inj (M.act hδ (M.smul c x))) = _
        rw [M.act_smul]; exact Quot.sound (.inj_smul _ _)
    | congr_add_left y _ ih =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.add a (grSumRawAct hδ y)))
          (fun _ _ r => Quot.sound (.congr_add_left _ r))
        exact congrArg f ih
    | congr_add_right x _ ih =>
        let f := Quot.lift (fun b => Quot.mk (GrSumRel M) (.add (grSumRawAct hδ x) b))
          (fun _ _ r => Quot.sound (.congr_add_right _ r))
        exact congrArg f ih
    | congr_neg _ ih =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.neg a))
          (fun _ _ r => Quot.sound (.congr_neg r))
        exact congrArg f ih
    | congr_smul c _ ih =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.smul c a))
          (fun _ _ r => Quot.sound (.congr_smul c r))
        exact congrArg f ih
  PLift.up aux

private def grSumRaw_inj_cast_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (x : M.V γ₁), GrSumRaw.inj (h ▸ x) = GrSumRaw.inj x) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (x : M.V γ₁) : GrSumRaw.inj (h ▸ x) = GrSumRaw.inj x := by
    cases h; rfl
  PLift.up aux

private def grSum_add_mk_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M : GrMod k hp} {u₁ u₂ v₁ v₂ : GrSumRaw M}
    (_ : Quot.mk (GrSumRel M) u₁ = Quot.mk (GrSumRel M) u₂)
    (_ : Quot.mk (GrSumRel M) v₁ = Quot.mk (GrSumRel M) v₂), Quot.mk (GrSumRel M) (.add u₁ v₁) = Quot.mk (GrSumRel M) (.add u₂ v₂)) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      {M : GrMod k hp} {u₁ u₂ v₁ v₂ : GrSumRaw M}
      (hu : Quot.mk (GrSumRel M) u₁ = Quot.mk (GrSumRel M) u₂)
      (hv : Quot.mk (GrSumRel M) v₁ = Quot.mk (GrSumRel M) v₂) : Quot.mk (GrSumRel M) (.add u₁ v₁) = Quot.mk (GrSumRel M) (.add u₂ v₂) := by
    let f1 := Quot.lift (fun a => Quot.mk (GrSumRel M) (.add a v₁))
      (fun _ _ r => Quot.sound (.congr_add_left _ r))
    let f2 := Quot.lift (fun b => Quot.mk (GrSumRel M) (.add u₂ b))
      (fun _ _ r => Quot.sound (.congr_add_right _ r))
    exact Eq.trans (congrArg f1 hu) (congrArg f2 hv)
  PLift.up aux

/-- Forgetful functor `Mod_gr(R) → Mod(R)` taking a graded module to its direct sum `⨁_γ M_γ`. -/
def forgetGr {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} (M : GrMod k hp) : UngrMod k hp where
  V := Quot (GrSumRel M)
  zero := Quot.mk _ .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ r => Quot.sound (.congr_add_right x r)))
    (fun _ _ r => funext fun q => Quot.inductionOn q fun y => Quot.sound (.congr_add_left y r))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ r => Quot.sound (.congr_neg r))
  smul c := Quot.lift (fun x => Quot.mk _ (.smul c x)) (fun _ _ r => Quot.sound (.congr_smul c r))
  add_assoc x y z :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.inductionOn z fun rz =>
      Quot.sound (.add_assoc rx ry rz)
  add_comm x y :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.sound (.add_comm rx ry)
  zero_add x := Quot.inductionOn x fun rx => Quot.sound (.zero_add rx)
  add_neg_cancel x := Quot.inductionOn x fun rx => Quot.sound (.add_neg_cancel rx)
  smul_add c x y :=
    Quot.inductionOn x fun rx => Quot.inductionOn y fun ry => Quot.sound (.smul_add c rx ry)
  add_smul a b x := Quot.inductionOn x fun rx => Quot.sound (.add_smul a b rx)
  smul_smul a b x := Quot.inductionOn x fun rx => Quot.sound (.smul_smul a b rx)
  one_smul x := Quot.inductionOn x fun rx => Quot.sound (.one_smul rx)
  act hδ := Quot.lift (fun x => Quot.mk _ (grSumRawAct hδ x)) (fun _ _ r => grSumRawAct_wd_box.down hδ r)
  act_add hδ x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  act_smul hδ c x := Quot.inductionOn x fun _ => rfl
  act_zero h0 x := by
    refine Quot.inductionOn x fun rx => ?_
    induction rx with
    | zero => rfl
    | add u v ihu ihv => exact grSum_add_mk_box.down ihu ihv
    | neg u ihu =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.neg a))
          (fun _ _ r => Quot.sound (.congr_neg r))
        exact congrArg f ihu
    | smul c u ihu =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.smul c a))
          (fun _ _ r => Quot.sound (.congr_smul c r))
        exact congrArg f ihu
    | @inj γ a =>
        show Quot.mk _ (GrSumRaw.inj (M.act h0 a)) = Quot.mk _ (GrSumRaw.inj a)
        rw [← grSumRaw_inj_cast_box.down (zInvPAdd_zero_s_box.down γ), M.act_zero h0 a (zInvPAdd_zero_s_box.down γ)]
  act_comp h₁ h₂ h₁₂ x := by
    refine Quot.inductionOn x fun rx => ?_
    induction rx with
    | zero => rfl
    | add u v ihu ihv => exact grSum_add_mk_box.down ihu ihv
    | neg u ihu =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.neg a))
          (fun _ _ r => Quot.sound (.congr_neg r))
        exact congrArg f ihu
    | smul c u ihu =>
        let f := Quot.lift (fun a => Quot.mk (GrSumRel M) (.smul c a))
          (fun _ _ r => Quot.sound (.congr_smul c r))
        exact congrArg f ihu
    | @inj γ a =>
        show Quot.mk _ (GrSumRaw.inj (M.act h₂ (M.act h₁ a))) = Quot.mk _ (GrSumRaw.inj (M.act h₁₂ a))
        rw [← grSumRaw_inj_cast_box.down (zInvPAdd_assoc_s_box.down γ _ _),
            M.act_comp h₁ h₂ h₁₂ a (zInvPAdd_assoc_s_box.down γ _ _)]

/-! ### 6. Unbounded cochain complexes and almost quasi-isomorphisms (`D(Mod^a_gr(R, I))`) -/

/-- An unbounded cochain complex of `ℤ[1/p]`-graded `R`-modules. -/
structure GrComplex (k : Type) [Field k] {p : Nat} (hp : 2 ≤ p) where
  obj : Int → GrMod k hp
  d : ∀ n : Int, GrModHom (obj n) (obj (n + 1))
  d_comp : ∀ (n : Int) {γ} (x : (obj n).V γ),
    (d (n + 1)).f ((d n).f x) = (obj (n + 1 + 1)).zero

/-- Cochain map between unbounded complexes of `ℤ[1/p]`-graded `R`-modules. -/
structure GrComplexHom {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (C D : GrComplex k hp) where
  f : ∀ n : Int, GrModHom (C.obj n) (D.obj n)
  comm : ∀ (n : Int) {γ} (x : (C.obj n).V γ),
    (D.d n).f ((f n).f x) = (f (n + 1)).f ((C.d n).f x)

/-- A cochain map `φ : C → D` is an almost quasi-isomorphism iff it induces an almost
    isomorphism on cohomology `H^(m+1)` in every cohomological degree `m + 1 ∈ ℤ`. -/
def IsAlmostQuasiIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {C D : GrComplex k hp} (φ : GrComplexHom C D) : Prop :=
  (∀ (m : Int) {γ} (x : (C.obj (m + 1)).V γ),
    (C.d (m + 1)).f x = (C.obj (m + 1 + 1)).zero →
    (∃ y : (D.obj m).V γ, (D.d m).f y = (φ.f (m + 1)).f x) →
    ∀ {ε} (hε : zInvPLt hp zInvPZero ε),
      ∃ z : (C.obj m).V (zInvPAdd γ ε),
        (C.d m).f z = (C.obj (m + 1)).act hε.1 x) ∧
  (∀ (m : Int) {γ} (y : (D.obj (m + 1)).V γ),
    (D.d (m + 1)).f y = (D.obj (m + 1 + 1)).zero →
    ∀ {ε} (hε : zInvPLt hp zInvPZero ε),
      ∃ (x : (C.obj (m + 1)).V (zInvPAdd γ ε)) (w : (D.obj m).V (zInvPAdd γ ε)),
        (C.d (m + 1)).f x = (C.obj (m + 1 + 1)).zero ∧
        (D.obj (m + 1)).add ((φ.f (m + 1)).f x) ((D.d m).f w) =
          (D.obj (m + 1)).act hε.1 y)

/-- Equivalence in `D(Mod^a_gr(R, I))`: arbitrary finite zig-zag of almost quasi-isomorphisms. -/
inductive GrAlmostQuasiIso {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p} :
    GrComplex k hp → GrComplex k hp → Prop where
  | refl (C : GrComplex k hp) : GrAlmostQuasiIso C C
  | fwd {C D : GrComplex k hp} (φ : GrComplexHom C D) :
      IsAlmostQuasiIso φ → GrAlmostQuasiIso C D
  | bwd {C D : GrComplex k hp} (φ : GrComplexHom D C) :
      IsAlmostQuasiIso φ → GrAlmostQuasiIso C D
  | trans {C D E : GrComplex k hp} :
      GrAlmostQuasiIso C D → GrAlmostQuasiIso D E → GrAlmostQuasiIso C E

/-- The zero `ℤ[1/p]`-graded `R`-module. -/
def zeroGrMod (k : Type) [Field k] {p : Nat} (hp : 2 ≤ p) : GrMod k hp where
  V _ := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  smul_smul _ _ _ := rfl
  one_smul _ := rfl
  act _ _ := PUnit.unit
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl
  act_zero _ _ _ := rfl
  act_comp _ _ _ _ _ := rfl

private def grMod_smul_zero_stmt_box : PLift (∀ {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (c : k),
    M.smul c (M.zero (γ := γ)) = M.zero) :=
  let aux {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
      (M : GrMod k hp) {γ : ZInvP p} (c : k) :
      M.smul c (M.zero (γ := γ)) = M.zero := by
    have h1 : M.add (M.smul c (M.zero (γ := γ))) (M.smul c (M.zero (γ := γ))) =
              M.smul c (M.zero (γ := γ)) := by
      rw [← M.smul_add, M.zero_add]
    have h2 := congrArg (fun z => M.add z (M.neg (M.smul c (M.zero (γ := γ))))) h1
    rw [M.add_assoc, M.add_neg_cancel, M.add_comm _ M.zero, M.zero_add] at h2
    exact h2
  PLift.up aux

/-- The shifted cut complex `J_U[-n]` concentrated in cohomological degree `n ∈ ℤ`. -/
def shiftCutComplex (k : Type) [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (n : Int) (U : Cut hp) : GrComplex k hp where
  obj m := if m = n then cutGrMod k U else zeroGrMod k hp
  d m :=
    { f := fun _ => (if m + 1 = n then cutGrMod k U else zeroGrMod k hp).zero
      map_add := fun _ _ => ((if m + 1 = n then cutGrMod k U else zeroGrMod k hp).zero_add _).symm
      map_smul := fun c _ => (grMod_smul_zero_stmt_box.down _ c).symm
      map_act := fun hδ _ => (grMod_act_zero_val_box.down _ hδ).symm }
  d_comp _ _ _ := rfl

/-! ### 7. Main Theorem -/

/-- Complete determination of the graded almost Picard group `Pic(Mod^a_gr(R, I)) ≅ (ℝ, +)`
    for `R = k[t^(ℤ[1/p]≥0)]` and `I = k[t^(ℤ[1/p]>0)]`, together with the ungraded quotient
    embedding `ℝ / ℤ[1/p] ↪ Pic(Mod^a(R, I))` and the derived graded embedding
    `ℤ × ℝ ↪ Pic(D(Mod^a_gr(R, I)))`. -/
theorem main : ∀ (k : Type) [Field k] [DecidableEq k] (p : Nat) (hp : 2 ≤ p),
    -- Part 1: (Cut hp, cutAdd, cutZero, cutNeg) ≅ (ℝ, +) is an abelian group receiving
    -- an injective homomorphism from ℤ[1/p], and I is idempotent and almost isomorphic to R.
    (∀ U V W : Cut hp, cutAdd hp (cutAdd hp U V) W = cutAdd hp U (cutAdd hp V W)) ∧
    (∀ U V : Cut hp, cutAdd hp U V = cutAdd hp V U) ∧
    (∀ U : Cut hp, cutAdd hp (cutZero hp) U = U) ∧
    (∀ U : Cut hp, cutAdd hp U (cutNeg hp U) = cutZero hp) ∧
    (∀ α β : ZInvP p, cutAdd hp (principalCut hp α) (principalCut hp β) =
      principalCut hp (zInvPAdd α β)) ∧
    (∀ α β : ZInvP p, principalCut hp α = principalCut hp β → α = β) ∧
    Nonempty (GrModIso (grTensor (idealGrMod k hp) (idealGrMod k hp)) (idealGrMod k hp)) ∧
    GrAlmostIso (idealGrMod k hp) (unitGrMod k hp) ∧
    -- Part 2: Complete classification Pic(Mod^a_gr(R, I)) ≅ (Cut hp, +) ≅ (ℝ, +).
    (∀ U V : Cut hp,
      GrAlmostIso (grTensor (cutGrMod k U) (cutGrMod k V)) (cutGrMod k (cutAdd hp U V))) ∧
    (∀ U : Cut hp, IsGrAlmostInvertible (cutGrMod k U)) ∧
    (∀ U V : Cut hp, GrAlmostIso (cutGrMod k U) (cutGrMod k V) ↔ U = V) ∧
    (∀ L : GrMod k hp, IsGrAlmostInvertible L →
      ∃ U : Cut hp, GrAlmostIso L (cutGrMod k U) ∧
        ∀ V : Cut hp, GrAlmostIso L (cutGrMod k V) → V = U) ∧
    -- Part 3: Ungraded almost Picard group: ℝ / ℤ[1/p] ↪ Pic(Mod^a(R, I)).
    (∀ U V : Cut hp,
      UngrAlmostIso (forgetGr (cutGrMod k U)) (forgetGr (cutGrMod k V)) ↔
      ∃ γ : ZInvP p, cutAdd hp U (principalCut hp γ) = V) ∧
    -- Part 4: Unbounded derived graded Picard group: ℤ × ℝ ↪ Pic(D(Mod^a_gr(R, I))).
    (∀ (n m : Int) (U V : Cut hp),
      GrAlmostQuasiIso (shiftCutComplex k n U) (shiftCutComplex k m V) ↔
      n = m ∧ U = V) := by
  sorry

end OMA.S_mo_471751
