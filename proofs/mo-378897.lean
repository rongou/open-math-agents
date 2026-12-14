import OMAStatements.S_mo_378897
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_378897

namespace OMA.X378897

/-- Mathlib ring from a RingData. -/
abbrev toRing {A : Type} (R : RingData A) : Ring A :=
  letI : Add A := ⟨R.add⟩
  letI : Mul A := ⟨R.mul⟩
  letI : Neg A := ⟨R.neg⟩
  letI : Zero A := ⟨R.zero⟩
  letI : One A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => by show R.add (R.neg a) a = R.zero; rw [R.add_comm]; exact R.add_neg a) R.mul_assoc R.one_mul R.mul_one
    R.left_distrib R.right_distrib

/-- RingData from a Mathlib ring. -/
def ofRing (A : Type) [Ring A] : RingData A where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul

theorem ofRing_toRing {A : Type} (R : RingData A) : @ofRing A (toRing R) = R := by
  cases R; rfl

abbrev toACG {M : Type} (g : AbGrp M) : AddCommGroup M :=
  letI : Add M := ⟨g.add⟩
  letI : Neg M := ⟨g.neg⟩
  letI : Zero M := ⟨g.zero⟩
  letI := AddGroup.ofLeftAxioms (G := M) g.add_assoc g.zero_add
    (fun a => by show g.add (g.neg a) a = g.zero; rw [g.add_comm]; exact g.add_neg a)
  { add_comm := g.add_comm }

def ofACG (M : Type) [AddCommGroup M] : AbGrp M where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel

theorem ofACG_toACG {M : Type} (g : AbGrp M) : @ofACG M (toACG g) = g := by
  cases g; rfl

section
variable {A : Type} [Ring A]

@[simp] theorem oR_zero : (ofRing A).zero = 0 := rfl
@[simp] theorem oR_one : (ofRing A).one = 1 := rfl
@[simp] theorem oR_add (x y : A) : (ofRing A).add x y = x + y := rfl
@[simp] theorem oR_neg (x : A) : (ofRing A).neg x = -x := rfl
@[simp] theorem oR_mul (x y : A) : (ofRing A).mul x y = x * y := rfl
@[simp] theorem oR_sub (x y : A) : rSub (ofRing A) x y = x - y := (sub_eq_add_neg x y).symm

@[simp] theorem oR_negPow (n : ℕ) (x : A) : negPow (ofRing A) n x = (-1) ^ n * x := by
  unfold negPow
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · simp [h]
  · have : n % 2 = 1 := by omega
    simp [this]

@[simp] theorem oR_natMul (n : ℕ) (x : A) : natMul (ofRing A) n x = (n : A) * x := by
  induction n with
  | zero => simp [natMul]
  | succ n ih =>
    simp only [natMul, oR_add, ih]
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

@[simp] theorem oR_finSum : ∀ {n : ℕ} (f : Fin n → A), finSum (ofRing A) f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by simp [finSum, oR_finSum, Fin.sum_univ_succ]

end

section
variable {M : Type} [AddCommGroup M]
@[simp] theorem oG_natMul (n : ℕ) (x : M) : natMulG (ofACG M) n x = n • x := by
  induction n with
  | zero => simp [natMulG, ofACG]
  | succ n ih => simp only [natMulG, ih]; rw [succ_nsmul']; rfl
@[simp] theorem oG_sub (x y : M) : subG (ofACG M) x y = x - y := (sub_eq_add_neg x y).symm
end

theorem fact_eq : ∀ n, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by simp [fact, fact_eq n, Nat.factorial_succ]

theorem removeAt_eq {n : ℕ} {α : Type} (i : Fin (n + 1)) (f : Fin (n + 1) → α) :
    removeAt i f = f ∘ i.succAbove := by
  funext j
  simp only [removeAt, Function.comp]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt]; · rfl
    exact h
  · rw [Fin.succAbove_of_le_castSucc]; · rfl
    simp only [Fin.le_def, Fin.val_castSucc]; omega

end OMA.X378897

namespace OMA.X378897

section
variable {M : Type} [AddCommGroup M]
@[simp] theorem oG_zero : (ofACG M).zero = 0 := rfl
@[simp] theorem oG_add (x y : M) : (ofACG M).add x y = x + y := rfl
@[simp] theorem oG_neg (x : M) : (ofACG M).neg x = -x := rfl
end

theorem part1 (A U V : Type) [Ring A] [AddCommGroup U] [AddCommGroup V] :
      (∀ β : U → V → A, IsBiAdditive (ofRing A) (ofACG U) (ofACG V) β →
        IsPure11Form (ofRing A) (ofACG U) (ofACG V) (fromPairing (ofRing A) β) ∧
        (∀ a : U, ∀ v : V, fromPairing (ofRing A) β (a, (ofACG V).zero) ((ofACG U).zero, v) = β a v) ∧
        (∀ a : U, ∀ v : V, fromPairing (ofRing A) β ((ofACG U).zero, v) (a, (ofACG V).zero) =
          (ofRing A).neg (β a v))) ∧
      (∀ ω : (U × V) → (U × V) → A, IsPure11Form (ofRing A) (ofACG U) (ofACG V) ω →
        IsBiAdditive (ofRing A) (ofACG U) (ofACG V)
          (fun a v => ω (a, (ofACG V).zero) ((ofACG U).zero, v)) ∧
        (∀ x y : U × V, ω x y = fromPairing (ofRing A)
          (fun a v => ω (a, (ofACG V).zero) ((ofACG U).zero, v)) x y)) := by
  simp only [IsBiAdditive, IsPure11Form, fromPairing, oG_add, oG_zero, oR_add, oR_neg, oR_sub,
    oR_zero]
  refine ⟨?_, ?_⟩
  · rintro β ⟨h1, h2⟩
    have z2 : ∀ a, β a 0 = 0 := fun a => by
      have := h2 a 0 0; simp only [add_zero] at this
      exact (left_eq_add.mp this)
    have z1 : ∀ v, β 0 v = 0 := fun v => by
      have := h1 0 0 v; simp only [add_zero] at this
      exact (left_eq_add.mp this)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x y; rw [neg_sub]
    · intro a1 a2 v1 v2 y; rw [h1, h2]; abel
    · intro x a1 a2 v1 v2; rw [h1, h2]; abel
    · intro a1 a2; simp [z2]
    · intro v1 v2; simp [z1]
    · intro a v; simp [z1]
    · intro a v; simp [z2]
  · rintro ω ⟨hanti, hadd1, hadd2, hz1, hz2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a1 a2 v
      have := hadd1 a1 a2 0 0 (0, v); simpa using this
    · intro a v1 v2
      have := hadd2 (a, 0) 0 0 v1 v2; simpa using this
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
      have e1 := hadd1 x1 0 0 x2 (y1, y2)
      have e2 := hadd2 (x1, 0) y1 0 0 y2
      have e3 := hadd2 (0, x2) y1 0 0 y2
      simp only [add_zero, zero_add] at e1 e2 e3
      rw [e1, e2, e3, hz1, hz2, hanti (0, x2) (y1, 0)]
      abel

theorem part1b (A V : Type) [Ring A] (v0 : V) (FA : V → V → A)
        (a1 a2 : V → A) (v1 v2 : V) :
      a1 v0 = (ofRing A).zero → a2 v0 = (ofRing A).zero →
      univCurv (ofRing A) FA (a1, v1) (a2, v2) =
        (ofRing A).add (FA v1 v2) (rSub (ofRing A) (a1 v2) (a2 v1)) ∧
      univF11 (ofRing A) (a1, v0) (fun _ => (ofRing A).zero, v2) = a1 v2 ∧
      univF11 (ofRing A) (fun _ => (ofRing A).zero, v1) (a2, v0) = (ofRing A).neg (a2 v1) := by
  intro _ _
  simp [univCurv, univF11, fromPairing]

end OMA.X378897

namespace OMA.X378897

section
variable {X : Type}

/-- reindex a tuple by a natural-number index map -/
def ri {n m : ℕ} (f : ℕ → ℕ) (hf : ∀ j, j < m → f j < n) (w : Fin n → X) : Fin m → X :=
  fun j => w ⟨f j.1, hf j.1 j.2⟩

theorem ri_ri {n m l : ℕ} (f : ℕ → ℕ) (hf : ∀ j, j < m → f j < n) (g : ℕ → ℕ)
    (hg : ∀ j, j < l → g j < m) (w : Fin n → X) :
    ri g hg (ri f hf w) = ri (fun j => f (g j)) (fun j hj => hf _ (hg j hj)) w := rfl

theorem ri_congr {n m : ℕ} (f g : ℕ → ℕ) (hf : ∀ j, j < m → f j < n)
    (hg : ∀ j, j < m → g j < n) (w : Fin n → X) (h : ∀ j, j < m → f j = g j) :
    ri f hf w = ri g hg w := by
  funext j
  simp only [ri]
  congr 1
  exact Fin.ext (h j.1 j.2)

theorem ri_id {n : ℕ} (hf : ∀ j, j < n → j < n) (w : Fin n → X) :
    ri (fun j => j) hf w = w := rfl

def sw (p i : ℕ) : ℕ := if i = p then p + 1 else if i = p + 1 then p else i

theorem sw_lt {n p : ℕ} (h : p + 1 < n) : ∀ j, j < n → sw p j < n := by
  intro j hj; unfold sw; split_ifs <;> omega

def swF {n : ℕ} (p : ℕ) (h : p + 1 < n) (w : Fin n → X) : Fin n → X :=
  ri (sw p) (sw_lt h) w

theorem swF_apply {n : ℕ} (p : ℕ) (h : p + 1 < n) (w : Fin n → X) (i : Fin n) :
    swF p h w i = w ⟨sw p i.1, sw_lt h _ i.2⟩ := rfl

def r2 (a b j : ℕ) : ℕ := if j < a then j else if j + 1 < b then j + 1 else j + 2

theorem remove2_eq {m : ℕ} (a b : Fin (m + 2)) (hab : a.1 < b.1) (w : Fin (m + 2) → X) :
    remove2 a b hab w = ri (r2 a.1 b.1) (fun j hj => by unfold r2; split_ifs <;> omega) w := by
  funext j
  simp only [remove2, removeAt, ri, r2]
  split_ifs <;> first | omega | rfl

variable {A : Type} [Ring A]

def Alt {n : ℕ} (η : (Fin n → X) → A) : Prop :=
  ∀ (p : ℕ) (h : p + 1 < n) (w : Fin n → X), η (swF p h w) = -η w

theorem isAlt_of_Alt {m : ℕ} (η : (Fin (m + 1) → X) → A) (h : Alt η) :
    IsAltForm (ofRing A) η := by
  intro p w
  have e : swapAdj p w = swF p.1 (by omega) w := by
    funext i
    simp only [swapAdj, swF, ri, sw]
    split_ifs <;> first | omega | rfl
  rw [e, h]; rfl

theorem neg_one_pow_ite (n : ℕ) : ((-1 : A)) ^ n = if n % 2 = 0 then 1 else -1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · simp [h]
  · have : n % 2 = 1 := by omega
    simp [this]

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : ((-1 : A)) ^ a = (-1) ^ b := by
  rw [neg_one_pow_ite, neg_one_pow_ite, h]

theorem neg_one_pow_flip {a b : ℕ} (h : a % 2 ≠ b % 2) : ((-1 : A)) ^ a = -(-1) ^ b := by
  rw [neg_one_pow_ite, neg_one_pow_ite]
  split_ifs <;> first | omega | simp

/-- involution on pairs used in the alternation proof -/
def phiP (n p : ℕ) (hp : p + 1 < n) (x : Fin n × Fin n) : Fin n × Fin n :=
  if (x.1.1 = p ∧ x.2.1 = p + 1) ∨ (x.1.1 = p + 1 ∧ x.2.1 = p) then x
  else (⟨sw p x.1.1, sw_lt hp _ x.1.2⟩, ⟨sw p x.2.1, sw_lt hp _ x.2.2⟩)

theorem phiP_fst (n p : ℕ) (hp : p + 1 < n) (x : Fin n × Fin n) :
    (phiP n p hp x).1.1 = if (x.1.1 = p ∧ x.2.1 = p + 1) ∨ (x.1.1 = p + 1 ∧ x.2.1 = p) then x.1.1
      else sw p x.1.1 := by
  unfold phiP; split_ifs <;> rfl

theorem phiP_snd (n p : ℕ) (hp : p + 1 < n) (x : Fin n × Fin n) :
    (phiP n p hp x).2.1 = if (x.1.1 = p ∧ x.2.1 = p + 1) ∨ (x.1.1 = p + 1 ∧ x.2.1 = p) then x.2.1
      else sw p x.2.1 := by
  unfold phiP; split_ifs <;> rfl

theorem phiP_inv (n p : ℕ) (hp : p + 1 < n) : Function.Involutive (phiP n p hp) := by
  rintro ⟨a, b⟩
  ext
  · rw [phiP_fst, phiP_fst, phiP_snd]; simp only [sw]; split_ifs <;> omega
  · rw [phiP_snd, phiP_fst, phiP_snd]; simp only [sw]; split_ifs <;> omega

/-- summand of wedge2 -/
def wT {m : ℕ} (ω : X → X → A) (η : (Fin m → X) → A) (w : Fin (m + 2) → X)
    (x : Fin (m + 2) × Fin (m + 2)) : A :=
  if h : x.1.1 < x.2.1 then (-1) ^ (x.1.1 + x.2.1 - 1) * (ω (w x.1) (w x.2) * η (remove2 x.1 x.2 h w))
  else 0

theorem wedge2_alt {m : ℕ} (ω : X → X → A) (hω : ∀ x y, ω x y = -ω y x)
    (η : (Fin m → X) → A) (hη : Alt η) : Alt (wedge2 (ofRing A) ω η) := by
  intro p hp w
  simp only [wedge2, oR_finSum, oR_negPow, oR_mul, oR_zero]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  change ∑ x, wT ω η (swF p hp w) x = -∑ x, wT ω η w x
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ (phiP_inv (m + 2) p hp)) _ _ ?_
  rintro ⟨a, b⟩
  simp only [Function.Involutive.coe_toPerm]
  generalize hq : phiP (m + 2) p hp (a, b) = q
  obtain ⟨c, d⟩ := q
  simp only [wT]
  have hc : c.1 = (phiP (m + 2) p hp (a, b)).1.1 := by rw [hq]
  have hd : d.1 = (phiP (m + 2) p hp (a, b)).2.1 := by rw [hq]
  rw [phiP_fst] at hc
  rw [phiP_snd] at hd
  dsimp only at hc hd ⊢
  by_cases hC : (a.1 = p ∧ b.1 = p + 1) ∨ (a.1 = p + 1 ∧ b.1 = p)
  · rw [if_pos hC] at hc hd
    obtain rfl : c = a := Fin.ext hc
    obtain rfl : d = b := Fin.ext hd
    rcases hC with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have e3 : remove2 c d (by omega) (swF p hp w) = remove2 c d (by omega) w := by
        rw [remove2_eq, remove2_eq, swF, ri_ri]
        apply ri_congr; intro j hj; simp only [r2, sw]; split_ifs <;> omega
      rw [e3, swF_apply, swF_apply]
      have e1 : (⟨sw p c.1, sw_lt hp _ c.2⟩ : Fin (m + 2)) = d :=
        Fin.ext (by simp only [sw]; split_ifs <;> omega)
      have e2 : (⟨sw p d.1, sw_lt hp _ d.2⟩ : Fin (m + 2)) = c :=
        Fin.ext (by simp only [sw]; split_ifs <;> omega)
      rw [e1, e2, hω (w d) (w c)]
      simp [neg_mul, mul_neg]
    · rw [dif_neg (by omega), dif_neg (by omega)]; simp
  · rw [if_neg hC] at hc hd
    have wc : swF p hp w a = w c := by
      rw [swF_apply]; congr 1; exact Fin.ext hc.symm
    have wd : swF p hp w b = w d := by
      rw [swF_apply]; congr 1; exact Fin.ext hd.symm
    rw [wc, wd]
    by_cases hab : a.1 < b.1
    · have hcd : c.1 < d.1 := by rw [hc, hd]; simp only [sw]; split_ifs <;> omega
      rw [dif_pos hab, dif_pos hcd]
      by_cases hN : a.1 ≠ p ∧ a.1 ≠ p + 1 ∧ b.1 ≠ p ∧ b.1 ≠ p + 1
      · have hca : c.1 = a.1 := by rw [hc]; simp only [sw]; split_ifs <;> omega
        have hdb : d.1 = b.1 := by rw [hd]; simp only [sw]; split_ifs <;> omega
        obtain rfl : c = a := Fin.ext hca
        obtain rfl : d = b := Fin.ext hdb
        obtain ⟨q, hq1, hq2⟩ : ∃ q, q + 1 < m ∧ ∀ j, j < m → sw p (r2 c.1 d.1 j) = r2 c.1 d.1 (sw q j) := by
          rcases Nat.lt_or_ge d.1 p with h1 | h1
          · refine ⟨p - 2, by omega, fun j hj => ?_⟩
            simp only [r2, sw]; split_ifs <;> omega
          · rcases Nat.lt_or_ge c.1 p with h2 | h2
            · refine ⟨p - 1, by omega, fun j hj => ?_⟩
              simp only [r2, sw]; split_ifs <;> omega
            · refine ⟨p, by omega, fun j hj => ?_⟩
              simp only [r2, sw]; split_ifs <;> omega
        have e3 : remove2 c d hab (swF p hp w) = swF q hq1 (remove2 c d hcd w) := by
          rw [remove2_eq, remove2_eq, swF, swF, ri_ri, ri_ri]
          exact ri_congr _ _ _ _ _ hq2
        rw [e3, hη]
        simp only [mul_neg]
      · have e3 : remove2 a b hab (swF p hp w) = remove2 c d hcd w := by
          rw [remove2_eq, remove2_eq, swF, ri_ri]
          apply ri_congr; intro j hj
          simp only [sw] at hc hd
          split_ifs at hc hd <;> simp only [r2, sw] <;> split_ifs <;> omega
        rw [e3, neg_one_pow_flip (b := c.1 + d.1 - 1)
          (by simp only [sw] at hc hd; split_ifs at hc hd <;> omega)]
        simp only [neg_mul]
    · have hcd : ¬ c.1 < d.1 := by rw [hc, hd]; simp only [sw]; split_ifs <;> omega
      rw [dif_neg hab, dif_neg hcd]; simp

end
end OMA.X378897

namespace OMA.X378897

section
variable {X : Type}

def ps (lo c i : ℕ) : ℕ := if lo ≤ i ∧ i < lo + 2 * c then (if (i - lo) % 2 = 0 then i + 1 else i - 1) else i

theorem ps_lt {n lo c : ℕ} (hc : lo + 2 * c ≤ n) : ∀ j, j < n → ps lo c j < n := by
  intro j hj; unfold ps; split_ifs <;> omega

def mb (p r i : ℕ) : ℕ := if p ≤ i ∧ i ≤ p + r then (if i = p then p + r else i - 1) else i

theorem mb_lt {n p r : ℕ} (h : p + r < n) : ∀ j, j < n → mb p r j < n := by
  intro j hj; unfold mb; split_ifs <;> omega

variable {A : Type} [Ring A]

theorem alt_ps {n : ℕ} (η : (Fin n → X) → A) (hη : Alt η) (lo : ℕ) :
    ∀ (c : ℕ) (hc : lo + 2 * c ≤ n) (w : Fin n → X),
      η (ri (ps lo c) (ps_lt hc) w) = (-1) ^ c * η w := by
  intro c
  induction c with
  | zero =>
    intro hc w
    rw [ri_congr _ (fun j => j) _ (fun j hj => hj) w (fun j hj => by simp [ps])]
    simp [ri_id]
  | succ c ih =>
    intro hc w
    have e : ri (ps lo (c + 1)) (ps_lt hc) w =
        swF (lo + 2 * c) (by omega) (ri (ps lo c) (ps_lt (by omega)) w) := by
      rw [swF, ri_ri]
      apply ri_congr; intro j hj; simp only [ps, sw]; split_ifs <;> omega
    rw [e, hη, ih (by omega) w, pow_succ]
    simp [mul_neg, neg_mul]

theorem alt_mb {n : ℕ} (η : (Fin n → X) → A) (hη : Alt η) (p : ℕ) :
    ∀ (r : ℕ) (h : p + r < n) (w : Fin n → X),
      η (ri (mb p r) (mb_lt h) w) = (-1) ^ r * η w := by
  intro r
  induction r with
  | zero =>
    intro h w
    rw [ri_congr _ (fun j => j) _ (fun j hj => hj) w (fun j hj => by simp only [mb]; split_ifs <;> omega)]
    simp [ri_id]
  | succ r ih =>
    intro h w
    have e : ri (mb p (r + 1)) (mb_lt h) w =
        ri (mb p r) (mb_lt (by omega)) (swF (p + r) (by omega) w) := by
      rw [swF, ri_ri]
      apply ri_congr; intro j hj; simp only [mb, sw]; split_ifs <;> omega
    rw [e, ih (by omega), hη, pow_succ]
    simp [mul_neg, neg_mul]

theorem w2p_alt (ω : X → X → A) (hω : ∀ x y, ω x y = -ω y x) :
    ∀ k, Alt (wedge2Pow (ofRing A) k ω)
  | 0 => by intro p h; omega
  | k + 1 => wedge2_alt ω hω _ (w2p_alt ω hω k)

/-- generic interleaving -/
def il {k : ℕ} (bE vE : Fin k → X) : Fin (2 * k) → X :=
  fun t => if t.1 % 2 = 0 then bE ⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩
    else vE ⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩

/-- generic grouping -/
def gr {k : ℕ} (bE vE : Fin k → X) : Fin (2 * k) → X :=
  fun t => if h : t.1 < k then bE ⟨t.1, h⟩ else vE ⟨t.1 - k, by omega⟩

/-- intermediate tuples between interleaved and grouped -/
def qT {k : ℕ} (bE vE : Fin k → X) (s : ℕ) (hs : s ≤ k) : Fin (2 * k) → X :=
  fun t => if h1 : t.1 < s then bE ⟨t.1, by omega⟩ else
    if h2 : t.1 < 2 * s then vE ⟨t.1 - s, by omega⟩ else il bE vE t

theorem qT_zero {k : ℕ} (bE vE : Fin k → X) : qT bE vE 0 (Nat.zero_le _) = il bE vE := by
  funext t; simp [qT]

theorem qT_top {k : ℕ} (bE vE : Fin k → X) : qT bE vE k le_rfl = gr bE vE := by
  funext t
  simp only [qT, gr]
  split_ifs <;> first | omega | rfl

theorem qT_succ {k : ℕ} (bE vE : Fin k → X) (s : ℕ) (hs : s < k) :
    qT bE vE (s + 1) hs = ri (mb s s) (mb_lt (by omega)) (qT bE vE s hs.le) := by
  funext t
  simp only [qT, ri, mb, il]
  split_ifs <;> first | omega | (congr 1 <;> first | omega | (simp only [Fin.mk.injEq]; omega))

theorem alt_gr {k : ℕ} (η : (Fin (2 * k) → X) → A) (hη : Alt η) (bE vE : Fin k → X) :
    η (gr bE vE) = (-1) ^ (k * (k - 1) / 2) * η (il bE vE) := by
  have key : ∀ s (hs : s ≤ k), η (qT bE vE s hs) = (-1) ^ (s * (s - 1) / 2) * η (il bE vE) := by
    intro s
    induction s with
    | zero => intro hs; simp [qT_zero]
    | succ s ih =>
      intro hs
      rw [qT_succ bE vE s hs, alt_mb η hη s s (by omega), ih, ← mul_assoc, ← pow_add, Nat.triangle_succ,
        add_comm s]
  rw [← qT_top, key]

end
end OMA.X378897

namespace OMA.X378897
section
variable {X : Type}

theorem fin_tup {n : ℕ} (g : Fin n → X) (x y : ℕ) (hx : x < n) (hy : y < n) (h : x = y) :
    g ⟨x, hx⟩ = g ⟨y, hy⟩ := by subst h; rfl

theorem rem_il_A {k : ℕ} (bE vE : Fin (k + 1) → X) (i j : Fin (k + 1)) (hij : i.1 ≤ j.1) :
    remove2 (m := 2 * k) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ (by simp only []; omega)
      (il bE vE) =
    ri (ps (2 * i.1) (j.1 - i.1)) (ps_lt (by omega)) (il (removeAt i bE) (removeAt j vE)) := by
  rw [remove2_eq]
  funext t
  simp only [ri, il, removeAt]
  split_ifs <;> first
    | exact fin_tup _ _ _ _ _ (by simp only [r2, ps] at *; split_ifs at * <;> omega)
    | (exfalso; simp only [r2, ps] at *; split_ifs at * <;> omega)

theorem rem_il_B {k : ℕ} (bE vE : Fin (k + 1) → X) (i j : Fin (k + 1)) (hji : j.1 < i.1) :
    remove2 (m := 2 * k) ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ (by simp only []; omega)
      (il bE vE) =
    ri (ps (2 * j.1 + 1) (i.1 - 1 - j.1)) (ps_lt (by omega)) (il (removeAt i bE) (removeAt j vE)) := by
  rw [remove2_eq]
  funext t
  simp only [ri, il, removeAt]
  split_ifs <;> first
    | exact fin_tup _ _ _ _ _ (by simp only [r2, ps] at *; split_ifs at * <;> omega)
    | (exfalso; simp only [r2, ps] at *; split_ifs at * <;> omega)

end
end OMA.X378897

namespace OMA.X378897
section

theorem sum_split2 {M : Type} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : Fin (2 * n + 2) → M),
      ∑ a, f a = ∑ i : Fin (n + 1), (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩)
  | 0, f => by simp [Fin.sum_univ_two]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    erw [sum_split2 n (fun i => f (Fin.castSucc (Fin.castSucc i)))]
    rw [Fin.sum_univ_castSucc (n := n + 1), add_assoc]
    rfl

variable {A : Type} [Ring A]

theorem il_even {X : Type} {k : ℕ} (bE vE : Fin k → X) (i : Fin k) (h : 2 * i.1 < 2 * k) :
    il bE vE ⟨2 * i.1, h⟩ = bE i := by
  simp only [il]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; simp only []; omega

theorem il_odd {X : Type} {k : ℕ} (bE vE : Fin k → X) (i : Fin k) (h : 2 * i.1 + 1 < 2 * k) :
    il bE vE ⟨2 * i.1 + 1, h⟩ = vE i := by
  simp only [il]; rw [if_neg (by omega)]; congr 1; apply Fin.ext; simp only []; omega

theorem mul_npow (b x : A) (n : ℕ) : b * ((-1) ^ n * x) = (-1) ^ n * (b * x) := by
  rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_left b).pow_left n).eq]

theorem sgnA (i j : ℕ) (hij : i ≤ j) (b x : A) :
    (-1) ^ (2 * i + (2 * j + 1) - 1) * (b * ((-1) ^ (j - i) * x)) = (-1) ^ i * ((-1) ^ j * (b * x)) := by
  rw [mul_npow, ← mul_assoc, ← pow_add, neg_one_pow_congr (b := i + j) (by omega), pow_add,
    mul_assoc]

theorem sgnB (i j : ℕ) (hji : j < i) (b x : A) :
    (-1) ^ (2 * j + 1 + 2 * i - 1) * (-b * ((-1) ^ (i - 1 - j) * x)) =
      (-1) ^ i * ((-1) ^ j * (b * x)) := by
  rw [neg_mul, mul_npow, mul_neg, ← mul_assoc, ← pow_add, ← neg_mul,
    ← neg_one_pow_flip (a := i + j) (by omega), pow_add, mul_assoc]

theorem univF11_anti {V : Type} (x y : (V → A) × V) :
    univF11 (ofRing A) x y = -univF11 (ofRing A) y x := by
  simp [univF11, fromPairing]

theorem removeAt_pair {V : Type} {k : ℕ} (B : Fin (k + 1) → V → A) (v0 : V) (i : Fin (k + 1)) :
    removeAt i (fun i => (B i, v0)) = fun i' => (removeAt i B i', v0) := by
  funext j; simp only [removeAt]; split_ifs <;> rfl

theorem removeAt_pair' {V : Type} {k : ℕ} (v : Fin (k + 1) → V) (j : Fin (k + 1)) :
    removeAt j (fun i => ((fun _ : V => (0 : A)), v i)) = fun i' => ((fun _ : V => (0 : A)), removeAt j v i') := by
  funext j; simp only [removeAt]; split_ifs <;> rfl

theorem w2p_il {V : Type} (v0 : V) : ∀ (k : ℕ) (B : Fin k → V → A) (v : Fin k → V),
    (∀ i, B i v0 = 0) →
    wedge2Pow (ofRing A) k (univF11 (ofRing A))
      (il (fun i => (B i, v0)) (fun i => ((fun _ : V => (0 : A)), v i))) = antisymWedge (ofRing A) k B v
  | 0, B, v, _ => rfl
  | k + 1, B, v, hB => by
    have IH := w2p_il v0 k
    have hAlt := w2p_alt (univF11 (ofRing A)) univF11_anti (X := (V → A) × V) k
    set F := univF11 (V := V) (ofRing A) with hFdef
    set bE : Fin (k + 1) → (V → A) × V := fun i => (B i, v0) with hbE
    set vE : Fin (k + 1) → (V → A) × V := fun i => ((fun _ : V => (0 : A)), v i) with hvE
    set w := il bE vE with hw
    have hF : ∀ x y : (V → A) × V, F x y = x.1 y.2 - y.1 x.2 := fun _ _ => by
      simp [hFdef, univF11, fromPairing]
    show wedge2 (ofRing A) F (wedge2Pow (ofRing A) k F) w = _
    simp only [wedge2, oR_finSum, oR_negPow, oR_mul, oR_zero]
    change ∑ a, ∑ b, wT F (wedge2Pow (ofRing A) k F) w (a, b) = _
    rw [sum_split2]
    simp only [sum_split2 k (fun b => wT F (wedge2Pow (ofRing A) k F) w (_, b))]
    set η := wedge2Pow (ofRing A) k F with hη
    have hB' : ∀ i : Fin (k + 1), ∀ i', removeAt i B i' v0 = 0 := by
      intro i i'; simp only [removeAt]; split_ifs <;> apply hB
    have hEE : ∀ i j : Fin (k + 1),
        wT F η w (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) = 0 := by
      intro i j; unfold wT; split_ifs
      · simp only [hw, il_even, hF, hbE, hB, sub_self, zero_mul, mul_zero]
      · rfl
    have hOO : ∀ i j : Fin (k + 1),
        wT F η w (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) = 0 := by
      intro i j; unfold wT; split_ifs
      · simp only [hw, il_odd, hF, hvE, sub_self, zero_mul, mul_zero]
      · rfl
    have hEO : ∀ i j : Fin (k + 1),
        wT F η w (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) =
          if i.1 ≤ j.1 then (-1) ^ i.1 * ((-1) ^ j.1 *
            (B i (v j) * antisymWedge (ofRing A) k (removeAt i B) (removeAt j v))) else 0 := by
      intro i j; unfold wT; dsimp only
      by_cases hij : i.1 ≤ j.1
      · rw [dif_pos (by omega), if_pos hij]
        rw [hw, rem_il_A bE vE i j hij, alt_ps η hAlt _ _ (by have := j.2; omega), hbE, hvE, removeAt_pair, removeAt_pair',
          IH _ _ (hB' i), il_even, il_odd, hF]
        simp only [sub_zero]
        exact sgnA _ _ hij _ _
      · rw [dif_neg (by omega), if_neg hij]
    have hOE : ∀ i j : Fin (k + 1),
        wT F η w (⟨2 * j.1 + 1, by omega⟩, ⟨2 * i.1, by omega⟩) =
          if j.1 < i.1 then (-1) ^ i.1 * ((-1) ^ j.1 *
            (B i (v j) * antisymWedge (ofRing A) k (removeAt i B) (removeAt j v))) else 0 := by
      intro i j; unfold wT; dsimp only
      by_cases hji : j.1 < i.1
      · rw [dif_pos (by omega), if_pos hji]
        rw [hw, rem_il_B bE vE i j hji, alt_ps η hAlt _ _ (by have := i.2; omega), hbE, hvE, removeAt_pair, removeAt_pair',
          IH _ _ (hB' i), il_even, il_odd, hF]
        simp only [zero_sub]
        exact sgnB _ _ hji _ _
      · rw [dif_neg (by omega), if_neg hji]
    have hswap : ∑ x : Fin (k + 1), ∑ i : Fin (k + 1),
        wT F η w (⟨2 * x.1 + 1, by omega⟩, ⟨2 * i.1, by omega⟩) =
        ∑ x : Fin (k + 1), ∑ i : Fin (k + 1),
        wT F η w (⟨2 * i.1 + 1, by omega⟩, ⟨2 * x.1, by omega⟩) := Finset.sum_comm
    simp only [hEE, hOO, zero_add, add_zero, Finset.sum_add_distrib]
    rw [hswap]
    simp only [hEO, hOE, antisymWedge, wedge1, oR_finSum, oR_negPow, oR_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hij : i.1 ≤ j.1
    · rw [if_pos hij, if_neg (by omega), add_zero]
    · rw [if_neg hij, if_pos (by omega), zero_add]

end
end OMA.X378897

namespace OMA.X378897

theorem part2 (A V : Type) [Ring A] (v0 : V) (k : ℕ) (B : Fin k → V → A) (v : Fin k → V)
    (hB : ∀ i : Fin k, B i v0 = (ofRing A).zero) :
    IsAltForm (ofRing A) (wedge2Pow (ofRing A) k (univF11 (V := V) (ofRing A))) ∧
    wedge2Pow (ofRing A) k (univF11 (ofRing A)) (interleave (ofRing A) v0 B v) =
      antisymWedge (ofRing A) k B v ∧
    wedge2Pow (ofRing A) k (univF11 (ofRing A)) (grouped (ofRing A) v0 B v) =
      negPow (ofRing A) (k * (k - 1) / 2) (antisymWedge (ofRing A) k B v) := by
  have hil : interleave (ofRing A) v0 B v =
      il (fun i => (B i, v0)) (fun i => ((fun _ : V => (0 : A)), v i)) := rfl
  have hgr : grouped (ofRing A) v0 B v =
      gr (fun i => (B i, v0)) (fun i => ((fun _ : V => (0 : A)), v i)) := by
    funext t; simp only [grouped, gr]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · cases k with
    | zero => trivial
    | succ k => exact isAlt_of_Alt (m := 2 * k + 1) _ (w2p_alt _ univF11_anti (k + 1))
  · rw [hil]; exact w2p_il v0 k B v hB
  · rw [hgr, alt_gr _ (w2p_alt _ univF11_anti k), w2p_il v0 k B v hB, oR_negPow]

section
variable {A : Type} [CommRing A]

theorem w1L_det {V : Type} : ∀ (k : ℕ) (B : Fin k → V → A) (v : Fin k → V),
    wedge1List (ofRing A) k B v = Matrix.det (Matrix.of fun t s => B t (v s))
  | 0, B, v => by simp [wedge1List]
  | k + 1, B, v => by
    simp only [wedge1List, wedge1, oR_finSum, oR_negPow, oR_mul]
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [w1L_det k, removeAt_eq]
    simp only [Matrix.of_apply, mul_assoc]
    rfl

theorem aW_det {V : Type} : ∀ (k : ℕ) (B : Fin k → V → A) (v : Fin k → V),
    antisymWedge (ofRing A) k B v = (k.factorial : A) * Matrix.det (Matrix.of fun t s => B t (v s))
  | 0, B, v => by simp [antisymWedge]
  | k + 1, B, v => by
    simp only [antisymWedge, wedge1, oR_finSum, oR_negPow, oR_mul]
    have key : ∀ i : Fin (k + 1), (-1) ^ i.1 * ∑ j : Fin (k + 1), (-1) ^ j.1 *
        (B i (v j) * antisymWedge (ofRing A) k (removeAt i B) (removeAt j v)) =
        (k.factorial : A) * Matrix.det (Matrix.of fun t s => B t (v s)) := by
      intro i
      rw [Matrix.det_succ_row _ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [aW_det k, removeAt_eq, removeAt_eq, pow_add]
      have hm : (Matrix.of fun t s => B t (v s)).submatrix i.succAbove j.succAbove =
          Matrix.of fun t s => B (i.succAbove t) (v (j.succAbove s)) := rfl
      rw [hm]
      simp only [Matrix.of_apply, Function.comp]
      ring
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.factorial_succ]
    push_cast; ring

end

/-- commutative ring from RingData and commutativity -/
abbrev toCommRing {A : Type} (R : RingData A) (h : ∀ x y : A, R.mul x y = R.mul y x) : CommRing A :=
  { toRing R with mul_comm := h }

theorem ofRing_toCommRing {A : Type} (R : RingData A) (h : ∀ x y : A, R.mul x y = R.mul y x) :
    @ofRing A (@CommRing.toRing A (toCommRing R h)) = R := by
  cases R; rfl

theorem part3 (A V : Type) [CommRing A] (v0 : V) (k : ℕ) (B : Fin k → V → A) (v : Fin k → V)
    (hB : ∀ i : Fin k, B i v0 = (ofRing A).zero) :
    antisymWedge (ofRing A) k B v = natMul (ofRing A) (fact k) (wedge1List (ofRing A) k B v) ∧
    wedge2Pow (ofRing A) k (univF11 (ofRing A)) (interleave (ofRing A) v0 B v) =
      natMul (ofRing A) (fact k) (wedge1List (ofRing A) k B v) ∧
    wedge2Pow (ofRing A) k (univF11 (ofRing A)) (grouped (ofRing A) v0 B v) =
      negPow (ofRing A) (k * (k - 1) / 2) (natMul (ofRing A) (fact k) (wedge1List (ofRing A) k B v)) := by
  have h1 : antisymWedge (ofRing A) k B v = natMul (ofRing A) (fact k) (wedge1List (ofRing A) k B v) := by
    rw [oR_natMul, aW_det, w1L_det, fact_eq]
  obtain ⟨_, h2, h3⟩ := part2 A V v0 k B v hB
  exact ⟨h1, h2.trans h1, h3.trans (by rw [h1])⟩

end OMA.X378897

namespace OMA.X378897

theorem part4 (A V M : Type) [Ring A] [AddCommGroup M] (T : CyclicTrace (ofRing A) (ofACG M))
    (v0 : V) :
      (∀ (B : Fin 1 → V → A) (v : Fin 1 → V), (∀ i, B i v0 = (ofRing A).zero) →
        T.tr (wedge2Pow (ofRing A) 1 (univF11 (ofRing A)) (interleave (ofRing A) v0 B v)) =
          T.tr (wedge1List (ofRing A) 1 B v)) ∧
      (∀ (B : Fin 2 → V → A) (v : Fin 2 → V), (∀ i, B i v0 = (ofRing A).zero) →
        T.tr (wedge2Pow (ofRing A) 2 (univF11 (ofRing A)) (interleave (ofRing A) v0 B v)) =
          natMulG (ofACG M) 2 (T.tr (wedge1List (ofRing A) 2 B v))) ∧
      (∀ (B : Fin 3 → V → A) (v : Fin 3 → V), (∀ i, B i v0 = (ofRing A).zero) →
        T.tr (wedge2Pow (ofRing A) 3 (univF11 (ofRing A)) (interleave (ofRing A) v0 B v)) =
          subG (ofACG M)
            (natMulG (ofACG M) 3 (T.tr (wedge1List (ofRing A) 3 B v)))
            (natMulG (ofACG M) 3 (T.tr (wedge1List (ofRing A) 3
              (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v)))) := by
  have hadd : ∀ x y : A, T.tr (x + y) = T.tr x + T.tr y := T.tr_add
  obtain ⟨f, hf⟩ : ∃ f : A →+ M, ∀ x, T.tr x = f x := ⟨AddMonoidHom.mk' T.tr hadd, fun _ => rfl⟩
  have hc : ∀ x y : A, f (x * y) = f (y * x) := by
    intro x y; rw [← hf, ← hf]; exact T.tr_mul_comm x y
  have h3 : ∀ x y z : A, f (x * (y * z)) = f (y * (z * x)) := by
    intro x y z; rw [hc, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro B v hB
    rw [(part2 A V v0 1 B v hB).2.1]
    simp [antisymWedge, wedge1List, wedge1, removeAt, Fin.sum_univ_succ]
  · intro B v hB
    rw [(part2 A V v0 2 B v hB).2.1, oG_natMul]
    have r2 : ∀ p q, f (B 1 p * B 0 q) = f (B 0 q * B 1 p) := fun p q => hc _ _
    simp [antisymWedge, wedge1List, wedge1, removeAt, Fin.sum_univ_succ, hf, mul_add, mul_neg, r2]
    abel
  · intro B v hB
    rw [(part2 A V v0 3 B v hB).2.1, oG_natMul, oG_natMul, oG_sub]
    have r31 : ∀ p q r, f (B 1 p * (B 0 q * B 2 r)) = f (B 0 q * (B 2 r * B 1 p)) :=
      fun p q r => h3 _ _ _
    have r32 : ∀ p q r, f (B 1 p * (B 2 q * B 0 r)) = f (B 0 r * (B 1 p * B 2 q)) :=
      fun p q r => by rw [h3, h3]
    have r33 : ∀ p q r, f (B 2 p * (B 0 q * B 1 r)) = f (B 0 q * (B 1 r * B 2 p)) :=
      fun p q r => h3 _ _ _
    have r34 : ∀ p q r, f (B 2 p * (B 1 q * B 0 r)) = f (B 0 r * (B 2 p * B 1 q)) :=
      fun p q r => by rw [h3, h3]
    simp [antisymWedge, wedge1List, wedge1, removeAt, swapAdj, Fin.sum_univ_succ, hf, mul_add,
      mul_neg, r31, r32, r33, r34]
    abel

end OMA.X378897

theorem OMA.X378897.part5a :
    mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) = 3 := by
  decide

theorem OMA.X378897.part5b :
    natMulG intAbGrp (fact 3) (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) = 6 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_378897.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A U V R gU gV
    have h := @OMA.X378897.part1 A U V (OMA.X378897.toRing R) (OMA.X378897.toACG gU)
      (OMA.X378897.toACG gV)
    rw [OMA.X378897.ofRing_toRing, OMA.X378897.ofACG_toACG, OMA.X378897.ofACG_toACG] at h
    exact h
  · intro A V R v0 FA a1 a2 v1 v2
    have h := @OMA.X378897.part1b A V (OMA.X378897.toRing R) v0 FA a1 a2 v1 v2
    rw [OMA.X378897.ofRing_toRing] at h
    exact h
  · intro A V R v0 k B v hB
    have h := @OMA.X378897.part2 A V (OMA.X378897.toRing R) v0 k B v
    rw [OMA.X378897.ofRing_toRing] at h
    exact h hB
  · intro A V R v0 hcomm k B v hB
    have h := @OMA.X378897.part3 A V (OMA.X378897.toCommRing R hcomm) v0 k B v
    rw [OMA.X378897.ofRing_toCommRing] at h
    exact h hB
  · intro A V M R gM T v0
    have h := @OMA.X378897.part4 A V M (OMA.X378897.toRing R) (OMA.X378897.toACG gM)
    rw [OMA.X378897.ofRing_toRing, OMA.X378897.ofACG_toACG] at h
    exact h T v0
  · refine ⟨OMA.X378897.part5a, OMA.X378897.part5b, ?_⟩
    rw [OMA.X378897.part5a, OMA.X378897.part5b]
    decide
