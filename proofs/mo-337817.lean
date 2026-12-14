import OMAStatements.S_mo_337817
import Mathlib

-- Credit: @pankajarm

namespace OMA.X337817

open OMA.S_mo_337817

variable {K : Type}

abbrev fieldOf (F : FinField K) : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨F.inv⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm
    F.one_mul F.mul_inv_cancel F.inv_zero F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

def TF {F : FinField K} (M : Mobius F) : Prop :=
  M.b = F.zero ∧ M.c = F.zero ∧ M.a ≠ F.zero ∧ M.d ≠ F.zero

def TT {F : FinField K} (M : Mobius F) : Prop :=
  M.a = F.zero ∧ M.d = F.zero ∧ M.b ≠ F.zero ∧ M.c ≠ F.zero

def Typ {F : FinField K} (ε : Bool) (M : Mobius F) : Prop := if ε then TT M else TF M

def lamOf (F : FinField K) (f : P1 K → P1 K) : K := (f (some F.one)).getD F.zero

def epsOf (f : P1 K → P1 K) : Bool := (f none).isSome

theorem mob_type (F : FinField K) (M : Mobius F) (b0 b1 : Bool)
    (h0 : M.eval (some F.zero) = branchPt F b0) (h1 : M.eval none = branchPt F b1) :
    b1 = !b0 ∧ Typ b0 M := by
  letI := fieldOf F
  obtain ⟨a, b, c, d, hdet⟩ := M
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e4 : F.sub = fun x y => x - y := rfl
  have e5 : F.div = fun x y => x / y := rfl
  simp only [Mobius.eval, Typ, TF, TT, e1, e2, e3, e4, e5] at h0 h1 hdet ⊢
  cases b0 <;> cases b1 <;> simp only [branchPt, e3] at h0 h1 <;> split_ifs at h0 h1 with hc hd <;>
    simp_all

theorem lam_TF (F : FinField K) (M : Mobius F) (h : TF M) : lamOf F M.eval = F.div M.a M.d := by
  letI := fieldOf F
  obtain ⟨a, b, c, d, hdet⟩ := M
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e6 : F.one = 1 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  simp only [TF, lamOf, Mobius.eval, e1, e2, e3, e5, e6] at h ⊢
  obtain ⟨hb, hc, ha, hd⟩ := h
  subst hb hc
  split_ifs with h1
  · simp only [e1, e2, e3, e6] at h1; simp at h1; exact absurd h1 hd
  · simp

theorem lam_TT (F : FinField K) (M : Mobius F) (h : TT M) : lamOf F M.eval = F.div M.b M.c := by
  letI := fieldOf F
  obtain ⟨a, b, c, d, hdet⟩ := M
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e6 : F.one = 1 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  simp only [TT, lamOf, Mobius.eval, e1, e2, e3, e5, e6] at h ⊢
  obtain ⟨ha, hd, hb, hc⟩ := h
  subst ha hd
  split_ifs with h1
  · simp only [e1, e2, e3, e6] at h1; simp at h1; exact absurd h1 hc
  · simp

theorem lam_ne (F : FinField K) (ε : Bool) (M : Mobius F) (h : Typ ε M) :
    lamOf F M.eval ≠ F.zero := by
  letI := fieldOf F
  have e3 : F.zero = 0 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  cases ε
  · have h' : TF M := h
    rw [lam_TF F M h']
    obtain ⟨_, _, ha, hd⟩ := h'
    simp only [e3, e5] at ha hd ⊢
    exact div_ne_zero ha hd
  · have h' : TT M := h
    rw [lam_TT F M h']
    obtain ⟨_, _, hb, hc⟩ := h'
    simp only [e3, e5] at hb hc ⊢
    exact div_ne_zero hb hc

theorem eps_typ (F : FinField K) (ε : Bool) (M : Mobius F) (h : Typ ε M) :
    epsOf M.eval = ε := by
  cases ε
  · have h' : TF M := h
    obtain ⟨_, hc, _, _⟩ := h'
    simp [epsOf, Mobius.eval, hc]
  · have h' : TT M := h
    obtain ⟨_, _, _, hc⟩ := h'
    simp [epsOf, Mobius.eval, hc]

theorem eval_congr (F : FinField K) (ε : Bool) (M N : Mobius F) (hM : Typ ε M) (hN : Typ ε N)
    (hl : lamOf F M.eval = lamOf F N.eval) : ∀ p, M.eval p = N.eval p := by
  letI := fieldOf F
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  cases ε
  · have hM' : TF M := hM
    have hN' : TF N := hN
    rw [lam_TF F M hM', lam_TF F N hN'] at hl
    obtain ⟨a, b, c, d, _⟩ := M
    obtain ⟨a', b', c', d', _⟩ := N
    simp only [TF, e3] at hM' hN'
    obtain ⟨hb, hc, ha, hd⟩ := hM'
    obtain ⟨hb', hc', ha', hd'⟩ := hN'
    subst hb hc hb' hc'
    simp only [e5] at hl
    intro p
    cases p with
    | none => simp [Mobius.eval, e3]
    | some x =>
      simp only [Mobius.eval]
      split_ifs with h1 h2 h2 <;> simp only [e1, e2, e3, e5] at h1 h2 ⊢ <;> simp at h1 h2
      all_goals first
        | rfl
        | (exfalso; tauto)
        | (congr 1; simp only [zero_mul, zero_add, add_zero]; rw [div_eq_div_iff hd hd'] at hl; rw [div_eq_div_iff hd hd']; linear_combination x * hl)
  · have hM' : TT M := hM
    have hN' : TT N := hN
    rw [lam_TT F M hM', lam_TT F N hN'] at hl
    obtain ⟨a, b, c, d, _⟩ := M
    obtain ⟨a', b', c', d', _⟩ := N
    simp only [TT, e3] at hM' hN'
    obtain ⟨ha, hd, hb, hc⟩ := hM'
    obtain ⟨ha', hd', hb', hc'⟩ := hN'
    subst ha hd ha' hd'
    simp only [e5] at hl
    intro p
    cases p with
    | none => simp [Mobius.eval, hc, hc', e3, e5]
    | some x =>
      simp only [Mobius.eval]
      split_ifs with h1 h2 h2 <;> simp only [e1, e2, e3, e5] at h1 h2 ⊢ <;>
        simp [hc, hc'] at h1 h2
      all_goals first
        | rfl
        | (exfalso; tauto)
        | (congr 1; simp only [zero_mul, zero_add, add_zero]; rw [div_eq_div_iff hc hc'] at hl; rw [div_eq_div_iff (mul_ne_zero hc h1) (mul_ne_zero hc' h2)]; linear_combination x * hl)
theorem comp_both (F : FinField K) (ε1 ε2 : Bool) (M1 M2 M3 : Mobius F)
    (ha : M3.a = F.add (F.mul M1.a M2.a) (F.mul M1.b M2.c))
    (hb : M3.b = F.add (F.mul M1.a M2.b) (F.mul M1.b M2.d))
    (hc : M3.c = F.add (F.mul M1.c M2.a) (F.mul M1.d M2.c))
    (hd : M3.d = F.add (F.mul M1.c M2.b) (F.mul M1.d M2.d))
    (h1 : Typ ε1 M1) (h2 : Typ ε2 M2) :
    Typ (xor ε1 ε2) M3 ∧ lamOf F M3.eval =
      (if ε1 then F.div (lamOf F M1.eval) (lamOf F M2.eval)
        else F.mul (lamOf F M1.eval) (lamOf F M2.eval)) := by
  letI := fieldOf F
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  cases ε1 <;> cases ε2
  · have h1' : TF M1 := h1
    have h2' : TF M2 := h2
    have h3 : TF M3 := by
      obtain ⟨b1, c1, a1, d1⟩ := h1'
      obtain ⟨b2, c2, a2, d2⟩ := h2'
      simp only [TF, TT] at *
      simp only [e1, e2, e3] at *
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hb, b1, b2]; ring
      · rw [hc, c1, c2]; ring
      · rw [ha, b1]; simp [a1, a2]
      · rw [hd, c1]; simp [d1, d2]
    refine ⟨h3, ?_⟩
    rw [lam_TF F _ h1', lam_TF F _ h2', lam_TF F _ h3]
    obtain ⟨b1, c1, a1, d1⟩ := h1'
    obtain ⟨b2, c2, a2, d2⟩ := h2'
    simp only [e1, e2, e3, e5, Bool.false_eq_true, if_false] at *
    rw [ha, hd, b1, c1]
    field_simp
    ring
  · have h1' : TF M1 := h1
    have h2' : TT M2 := h2
    have h3 : TT M3 := by
      obtain ⟨b1, c1, a1, d1⟩ := h1'
      obtain ⟨a2, d2, b2, c2⟩ := h2'
      simp only [TF, TT] at *
      simp only [e1, e2, e3] at *
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ha, a2, b1]; ring
      · rw [hd, d2, c1]; ring
      · rw [hb, b1]; simp [a1, b2]
      · rw [hc, c1]; simp [d1, c2]
    refine ⟨h3, ?_⟩
    rw [lam_TF F _ h1', lam_TT F _ h2', lam_TT F _ h3]
    obtain ⟨b1, c1, a1, d1⟩ := h1'
    obtain ⟨a2, d2, b2, c2⟩ := h2'
    simp only [e1, e2, e3, e5, Bool.false_eq_true, if_false] at *
    rw [hb, hc, b1, c1]
    field_simp
    ring
  · have h1' : TT M1 := h1
    have h2' : TF M2 := h2
    have h3 : TT M3 := by
      obtain ⟨a1, d1, b1, c1⟩ := h1'
      obtain ⟨b2, c2, a2, d2⟩ := h2'
      simp only [TF, TT] at *
      simp only [e1, e2, e3] at *
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ha, a1, c2]; ring
      · rw [hd, d1, b2]; ring
      · rw [hb, a1]; simp [b1, d2]
      · rw [hc, d1]; simp [c1, a2]
    refine ⟨h3, ?_⟩
    rw [lam_TT F _ h1', lam_TF F _ h2', lam_TT F _ h3]
    obtain ⟨a1, d1, b1, c1⟩ := h1'
    obtain ⟨b2, c2, a2, d2⟩ := h2'
    simp only [e1, e2, e3, e5, if_true] at *
    rw [hb, hc, a1, d1]
    field_simp
    ring
  · have h1' : TT M1 := h1
    have h2' : TT M2 := h2
    have h3 : TF M3 := by
      obtain ⟨a1, d1, b1, c1⟩ := h1'
      obtain ⟨a2, d2, b2, c2⟩ := h2'
      simp only [TF, TT] at *
      simp only [e1, e2, e3] at *
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hb, a1, d2]; ring
      · rw [hc, a2, d1]; ring
      · rw [ha, a1]; simp [b1, c2]
      · rw [hd, d1]; simp [c1, b2]
    refine ⟨h3, ?_⟩
    rw [lam_TT F _ h1', lam_TT F _ h2', lam_TF F _ h3]
    obtain ⟨a1, d1, b1, c1⟩ := h1'
    obtain ⟨a2, d2, b2, c2⟩ := h2'
    simp only [e1, e2, e3, e5, if_true] at *
    rw [ha, hd, a1, d1]
    field_simp
    ring
theorem dih_eq (n : ℕ) (hm : n + 1 ≥ 1) (r : Fin (n + 1)) (ε : Bool) (i : Fin (n + 1)) :
    dihedralAct (n + 1) hm r ε i = if ε then r - i else r + i := by
  apply Fin.ext
  cases ε
  · simp [dihedralAct, Fin.val_add]
  · simp only [dihedralAct, if_true, Fin.sub_def]
    rw [Nat.add_comm]

theorem succ_iff (n : ℕ) (i j : Fin (n + 1)) : j.val = (i.val + 1) % (n + 1) ↔ j = i + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

def SN (n : ℕ) (p₁ p₂ : Fin (n + 1) × Bool) : Prop :=
  p₁ = p₂ ∨ (p₁.2 = true ∧ p₂.2 = false ∧ p₂.1 = p₁.1 + 1) ∨
  (p₁.2 = false ∧ p₂.2 = true ∧ p₁.1 = p₂.1 + 1)

theorem sn_iff (n : ℕ) (p₁ p₂ : Fin (n + 1) × Bool) : SameNode (n + 1) p₁ p₂ ↔ SN n p₁ p₂ := by
  simp only [SameNode, SN, succ_iff]

def Phi (n : ℕ) (r : Fin (n + 1)) (ε : Bool) (p : Fin (n + 1) × Bool) : Fin (n + 1) × Bool :=
  (if ε then r - p.1 else r + p.1, xor p.2 ε)

theorem fwd (n : ℕ) (r : Fin (n + 1)) (ε : Bool) (p₁ p₂ : Fin (n + 1) × Bool)
    (h : SN n p₁ p₂) : SN n (Phi n r ε p₁) (Phi n r ε p₂) := by
  obtain ⟨i, b⟩ := p₁
  obtain ⟨j, c⟩ := p₂
  simp only [SN, Phi, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · cases ε
    · right; left; simp only [Bool.false_eq_true, if_false, Bool.xor_false, true_and]; abel
    · right; right; refine ⟨rfl, rfl, ?_⟩; simp only [if_true]; abel
  · cases ε
    · right; right; simp only [Bool.false_eq_true, if_false, Bool.xor_false, true_and]; abel
    · right; left; refine ⟨rfl, rfl, ?_⟩; simp only [if_true]; abel

def rInv (n : ℕ) (r : Fin (n + 1)) (ε : Bool) : Fin (n + 1) := if ε then r else -r

theorem phi_inv (n : ℕ) (r : Fin (n + 1)) (ε : Bool) (p : Fin (n + 1) × Bool) :
    Phi n (rInv n r ε) ε (Phi n r ε p) = p := by
  obtain ⟨i, b⟩ := p
  cases ε <;> simp only [Phi, rInv, Bool.false_eq_true, if_false, if_true, Bool.xor_false,
    Bool.xor_assoc, Bool.xor_self, Prod.mk.injEq, and_true] <;> abel
theorem typ_raw (F : FinField K) {m : Nat} {hm : m ≥ 1} (g : NeronAutRaw F m hm) (i : Fin m) :
    g.branchMap i true = !g.branchMap i false ∧ Typ (g.branchMap i false) (g.φ i) :=
  mob_type F (g.φ i) _ _ (g.pres_branch i false) (g.pres_branch i true)

theorem step_raw (F : FinField K) (n : ℕ) {hm : n + 1 ≥ 1} (g : NeronAutRaw F (n + 1) hm)
    (i : Fin (n + 1)) :
    g.branchMap (i + 1) false = g.branchMap i false ∧
      g.σ (i + 1) = if g.branchMap i false then g.σ i - 1 else g.σ i + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : ∀ a b : Fin (0 + 1), a = b := fun a b =>
      Fin.ext (by have := a.isLt; have := b.isLt; omega)
    rw [hs (i + 1) i]
    refine ⟨rfl, ?_⟩
    split <;> exact hs _ _
  · have hsn := (g.pres_node (i, true) (i + 1, false)).1
      (by rw [sn_iff]; right; left; exact ⟨rfl, rfl, rfl⟩)
    rw [sn_iff] at hsn
    obtain ⟨hT, _⟩ := typ_raw F g i
    simp only [SN, Prod.mk.injEq, hT] at hsn
    have hinj : g.σ i ≠ g.σ (i + 1) := by
      intro h
      have h2 := congrArg g.σInv h
      rw [g.σ_left, g.σ_left] at h2
      have h3 : (1 : Fin (n + 1)) = 0 := by
        have := congrArg (fun x => x - i) h2
        simp only [sub_self, add_sub_cancel_left] at this
        exact this.symm
      rw [Fin.one_eq_zero_iff] at h3
      omega
    rcases hsn with ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact absurd h1 hinj
    · have hb : g.branchMap i false = false := by simpa using h1
      rw [hb, h2, h3]
      exact ⟨rfl, rfl⟩
    · have hb : g.branchMap i false = true := by simpa using h1
      rw [hb, h2, h3]
      refine ⟨rfl, ?_⟩
      simp only [if_true]
      abel

open Fin.NatCast in
theorem global_raw (F : FinField K) (n : ℕ) {hm : n + 1 ≥ 1} (g : NeronAutRaw F (n + 1) hm) :
    ∀ i, g.branchMap i false = g.branchMap 0 false ∧
      g.σ i = dihedralAct (n + 1) hm (g.σ 0) (g.branchMap 0 false) i := by
  have key : ∀ k : ℕ, g.branchMap (k : Fin (n + 1)) false = g.branchMap 0 false ∧
      g.σ (k : Fin (n + 1)) = if g.branchMap 0 false then g.σ 0 - k else g.σ 0 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨s1, s2⟩ := step_raw F n g (k : Fin (n + 1))
      rw [Nat.cast_succ, s1, ih1, s2, ih1, ih2]
      refine ⟨rfl, ?_⟩
      cases g.branchMap 0 false
      · simp only [Bool.false_eq_true, if_false]; abel
      · simp only [if_true]; abel
  intro i
  have := key i.val
  rw [Fin.cast_val_eq_self] at this
  rw [dih_eq]
  exact this
def canonF (F : FinField K) (l : UnitOf F) : Mobius F where
  a := l.1
  b := F.zero
  c := F.zero
  d := F.one
  det_ne := by
    letI := fieldOf F
    have e2 : F.mul = fun x y => x * y := rfl
    have e3 : F.zero = 0 := rfl
    have e4 : F.sub = fun x y => x - y := rfl
    have e6 : F.one = 1 := rfl
    have hl := l.2
    simp only [e2, e3, e4, e6] at hl ⊢
    simpa using hl

def canonT (F : FinField K) (l : UnitOf F) : Mobius F where
  a := F.zero
  b := l.1
  c := F.one
  d := F.zero
  det_ne := by
    letI := fieldOf F
    have e2 : F.mul = fun x y => x * y := rfl
    have e3 : F.zero = 0 := rfl
    have e4 : F.sub = fun x y => x - y := rfl
    have e6 : F.one = 1 := rfl
    have hl := l.2
    simp only [e2, e3, e4, e6] at hl ⊢
    simpa using hl

def canon (F : FinField K) (ε : Bool) (l : UnitOf F) : Mobius F :=
  match ε with
  | false => canonF F l
  | true => canonT F l

theorem canon_typ (F : FinField K) (ε : Bool) (l : UnitOf F) : Typ ε (canon F ε l) := by
  cases ε
  · exact ⟨rfl, rfl, l.2, fun h => F.zero_ne_one h.symm⟩
  · exact ⟨rfl, rfl, l.2, fun h => F.zero_ne_one h.symm⟩

theorem canon_lam (F : FinField K) (ε : Bool) (l : UnitOf F) :
    lamOf F (canon F ε l).eval = l.1 := by
  letI := fieldOf F
  have e5 : F.div = fun x y => x / y := rfl
  have e6 : F.one = 1 := rfl
  cases ε
  · rw [lam_TF F _ (canon_typ F false l)]
    simp only [canon, canonF, e5, e6, div_one]
  · rw [lam_TT F _ (canon_typ F true l)]
    simp only [canon, canonT, e5, e6, div_one]

theorem canon_branch (F : FinField K) (ε : Bool) (l : UnitOf F) (b : Bool) :
    (canon F ε l).eval (branchPt F b) = branchPt F (xor b ε) := by
  letI := fieldOf F
  have e1 : F.add = fun x y => x + y := rfl
  have e2 : F.mul = fun x y => x * y := rfl
  have e3 : F.zero = 0 := rfl
  have e5 : F.div = fun x y => x / y := rfl
  have e6 : F.one = 1 := rfl
  have hl := l.2
  have h01 : (0 : K) ≠ 1 := F.zero_ne_one
  simp only [e3] at hl
  cases ε <;> cases b <;>
    simp only [canon, canonF, canonT, branchPt, Mobius.eval, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor] <;>
    split_ifs with h1 <;> simp only [e1, e2, e3, e5, e6] at h1 ⊢ <;> simp_all

def mkRaw (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) (s : SemidirectAut F (n + 1)) :
    NeronAutRaw F (n + 1) hm where
  σ := dihedralAct (n + 1) hm s.r s.ε
  σInv := dihedralAct (n + 1) hm (rInv n s.r s.ε) s.ε
  σ_left := fun i => by
    have := phi_inv n s.r s.ε (i, false)
    simp only [Phi, Prod.mk.injEq] at this
    rw [dih_eq, dih_eq]
    exact this.1
  σ_right := fun i => by
    rw [dih_eq, dih_eq]
    cases s.ε <;> simp only [rInv, Bool.false_eq_true, if_false, if_true] <;> abel
  φ := fun i => canon F s.ε (s.lam i)
  branchMap := fun _ b => xor b s.ε
  pres_branch := fun i b => canon_branch F s.ε (s.lam i) b
  pres_node := fun p₁ p₂ => by
    rw [sn_iff, sn_iff, dih_eq, dih_eq]
    constructor
    · intro h
      exact fwd n s.r s.ε p₁ p₂ h
    · intro h
      have := fwd n (rInv n s.r s.ε) s.ε _ _ h
      have e : ∀ p : Fin (n + 1) × Bool,
          ((if s.ε = true then s.r - p.1 else s.r + p.1), xor p.2 s.ε) = Phi n s.r s.ε p :=
        fun p => rfl
      rw [e, e, phi_inv, phi_inv] at this
      exact this
def eRaw (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) (g : NeronAutRaw F (n + 1) hm) :
    SemidirectAut F (n + 1) where
  r := g.σ 0
  ε := epsOf (g.φ 0).eval
  lam i := ⟨lamOf F (g.φ i).eval, lam_ne F _ _ (typ_raw F g i).2⟩

theorem eRaw_resp (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) (g₁ g₂ : NeronAutRaw F (n + 1) hm)
    (h : NeronAutEq g₁ g₂) : eRaw F n hm g₁ = eRaw F n hm g₂ := by
  obtain ⟨h1, h2⟩ := h
  have hf : ∀ i, (g₁.φ i).eval = (g₂.φ i).eval := fun i => funext (h2 i)
  unfold eRaw
  congr 1
  · exact h1 0
  · rw [hf 0]
  · funext i
    apply Subtype.ext
    simp only
    rw [hf i]

theorem eps_raw (F : FinField K) (n : ℕ) {hm : n + 1 ≥ 1} (g : NeronAutRaw F (n + 1) hm) :
    epsOf (g.φ 0).eval = g.branchMap 0 false :=
  eps_typ F _ _ (typ_raw F g 0).2

theorem typ_raw' (F : FinField K) (n : ℕ) {hm : n + 1 ≥ 1} (g : NeronAutRaw F (n + 1) hm)
    (i : Fin (n + 1)) : Typ (g.branchMap 0 false) (g.φ i) := by
  rw [← (global_raw F n g i).1]
  exact (typ_raw F g i).2

def eBij (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) :
    Bijection (NeronAut F (n + 1) hm) (SemidirectAut F (n + 1)) where
  toFun := Quot.lift (eRaw F n hm) (fun a b h => eRaw_resp F n hm a b h)
  invFun s := Quot.mk _ (mkRaw F n hm s)
  left_inv := by
    intro a
    induction a using Quot.ind with
    | mk g =>
      apply Quot.sound
      refine ⟨fun i => ?_, fun i p => ?_⟩
      · show dihedralAct (n + 1) hm (g.σ 0) (epsOf (g.φ 0).eval) i = g.σ i
        rw [eps_raw]
        exact (global_raw F n g i).2.symm
      · show (canon F (epsOf (g.φ 0).eval) _).eval p = (g.φ i).eval p
        rw [eps_raw]
        exact eval_congr F _ _ _ (canon_typ F _ _) (typ_raw' F n g i) (canon_lam F _ _) p
  right_inv := by
    intro s
    obtain ⟨r, ε, lam⟩ := s
    show eRaw F n hm (mkRaw F n hm ⟨r, ε, lam⟩) = ⟨r, ε, lam⟩
    unfold eRaw
    congr 1
    · show dihedralAct (n + 1) hm r ε 0 = r
      rw [dih_eq]
      cases ε <;> simp
    · exact eps_typ F _ _ (canon_typ F _ _)
    · funext i
      apply Subtype.ext
      exact canon_lam F _ _

theorem e_mul (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) (g₁ g₂ : NeronAutRaw F (n + 1) hm)
    (hdet : ∀ i,
            F.sub
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).c))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).d)))
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).d))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).c))) ≠ F.zero)
    (g₁₂ : NeronAutRaw F (n + 1) hm)
    (hσ : ∀ i, g₁₂.σ i = g₁.σ (g₂.σ i))
    (hφ : ∀ i, g₁₂.φ i = Mobius.comp (g₁.φ (g₂.σ i)) (g₂.φ i) (hdet i)) :
    eRaw F n hm g₁₂ = SemidirectAut.mul hm (eRaw F n hm g₁) (eRaw F n hm g₂) := by
  have hc : ∀ i, Typ (xor (g₁.branchMap 0 false) (g₂.branchMap 0 false)) (g₁₂.φ i) ∧
      lamOf F (g₁₂.φ i).eval =
      (if g₁.branchMap 0 false then F.div (lamOf F (g₁.φ (g₂.σ i)).eval) (lamOf F (g₂.φ i).eval)
        else F.mul (lamOf F (g₁.φ (g₂.σ i)).eval) (lamOf F (g₂.φ i).eval)) := fun i =>
    comp_both F _ _ (g₁.φ (g₂.σ i)) (g₂.φ i) (g₁₂.φ i) (by rw [hφ i]; rfl) (by rw [hφ i]; rfl)
      (by rw [hφ i]; rfl) (by rw [hφ i]; rfl) (typ_raw' F n g₁ _) (typ_raw' F n g₂ i)
  unfold eRaw SemidirectAut.mul
  congr 1
  · rw [hσ, eps_raw]
    exact (global_raw F n g₁ _).2
  · show epsOf (g₁₂.φ 0).eval = xor (epsOf (g₁.φ 0).eval) (epsOf (g₂.φ 0).eval)
    rw [eps_typ F _ _ (hc 0).1, eps_raw, eps_raw]
  · funext i
    apply Subtype.ext
    simp only
    rw [(hc i).2, eps_raw, eps_raw, ← (global_raw F n g₂ i).2]
def bijOfEquiv {α β : Type} (e : α ≃ β) : Bijection α β := ⟨e, e.symm, e.left_inv, e.right_inv⟩

def equivOfBij {α β : Type} (b : Bijection α β) : α ≃ β :=
  ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩

def semiEquiv (F : FinField K) (m : ℕ) :
    SemidirectAut F m ≃ Fin m × Bool × (Fin m → UnitOf F) where
  toFun s := (s.r, s.ε, s.lam)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv s := rfl
  right_inv t := rfl

theorem card_K (F : FinField K) [DecidableEq K] :
    (⟨F.elems.toFinset, fun x => List.mem_toFinset.2 (F.elems_complete x)⟩ : Fintype K).card =
      F.card :=
  List.toFinset_card_of_nodup F.elems_nodup

theorem card_ge_two (F : FinField K) : 2 ≤ F.card := by
  classical
  letI : Fintype K := ⟨F.elems.toFinset, fun x => List.mem_toFinset.2 (F.elems_complete x)⟩
  rw [← card_K F]
  exact Fintype.one_lt_card_iff.2 ⟨F.zero, F.one, F.zero_ne_one⟩

theorem count (F : FinField K) (n : ℕ) (hm : n + 1 ≥ 1) :
    Nonempty (Bijection (NeronAut F (n + 1) hm) (Fin (2 * (n + 1) * (F.card - 1) ^ (n + 1)))) := by
  classical
  letI : Fintype K := ⟨F.elems.toFinset, fun x => List.mem_toFinset.2 (F.elems_complete x)⟩
  have hK : Fintype.card K = F.card := card_K F
  have hU : Fintype.card (UnitOf F) = F.card - 1 := by
    show Fintype.card {x : K // ¬ (x = F.zero)} = F.card - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hK]
  have hc : Fintype.card (Fin (n + 1) × Bool × (Fin (n + 1) → UnitOf F)) =
      2 * (n + 1) * (F.card - 1) ^ (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, hU, Fintype.card_fin,
      Fintype.card_bool]
    ring
  exact ⟨bijOfEquiv ((equivOfBij (eBij F n hm)).trans
    ((semiEquiv F (n + 1)).trans (Fintype.equivFinOfCardEq hc)))⟩

theorem count' (F : FinField K) (m : ℕ) (hm : m ≥ 1) (N : ℕ) (hN : 2 * m * (F.card - 1) ^ m = N) :
    Nonempty (Bijection (NeronAut F m hm) (Fin N)) := by
  subst hN
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact count F n hm

theorem part1 : ∀ {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1),
      neronArithmeticGenus m = 1 ∧
      (∃ (e : Bijection (NeronAut F m hm) (SemidirectAut F m)),
        ∀ (g₁ g₂ : NeronAutRaw F m hm)
          (hdet : ∀ i,
            F.sub
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).c))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).d)))
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).d))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).c))) ≠ F.zero)
          (g₁₂ : NeronAutRaw F m hm),
          (∀ i, g₁₂.σ i = g₁.σ (g₂.σ i)) →
          (∀ i, g₁₂.φ i = Mobius.comp (g₁.φ (g₂.σ i)) (g₂.φ i) (hdet i)) →
          e.toFun (Quot.mk _ g₁₂) =
            SemidirectAut.mul hm (e.toFun (Quot.mk _ g₁)) (e.toFun (Quot.mk _ g₂))) ∧
      Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m))) := by
  intro K F m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨by simp [neronArithmeticGenus], ⟨eBij F n hm, ?_⟩, count F n hm⟩
  intro g₁ g₂ hdet g₁₂ hσ hφ
  exact e_mul F n hm g₁ g₂ hdet g₁₂ hσ hφ

theorem part2 : ∀ {K : Type} (F : FinField K) (B : Nat),
      ∃ (m : Nat) (hm : m ≥ 1),
        2 * m * (F.card - 1) ^ m > B ∧
        Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m))) := by
  intro K F B
  refine ⟨B + 1, by omega, ?_, count' F _ _ _ rfl⟩
  have h2 := card_ge_two F
  have h1 : 1 ≤ (F.card - 1) ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
  nlinarith
def F2 : FinField (Fin 2) where
  zero := 0
  one := 1
  add := fun x y => x + y
  neg := fun x => -x
  mul := fun x y => x * y
  inv := fun x => x
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [0, 1]
  elems_nodup := by decide
  elems_complete := by decide

def F3 : FinField (Fin 3) where
  zero := 0
  one := 1
  add := fun x y => x + y
  neg := fun x => -x
  mul := fun x y => x * y
  inv := fun x => x
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [0, 1, 2]
  elems_nodup := by decide
  elems_complete := by decide

instance ntFintype : Fintype (NormOneTorus F3 2) := by
  unfold NormOneTorus
  infer_instance

theorem nt_card : Fintype.card (NonSplitNodalAut F3 2) = 8 := by decide

theorem part3 : ∃ (F2 : FinField (Fin 2)) (F3 : FinField (Fin 3)) (d3 : Fin 3),
      F2.card = 2 ∧ F3.card = 3 ∧
      (∀ x : Fin 3, F3.mul x x ≠ d3) ∧
      Nonempty (Bijection (NeronAut F2 1 (by decide)) (Fin 2)) ∧
      Nonempty (Bijection (NeronAut F2 3 (by decide)) (Fin 6)) ∧
      Nonempty (Bijection (NeronAut F3 1 (by decide)) (Fin 4)) ∧
      Nonempty (Bijection (NeronAut F3 2 (by decide)) (Fin 16)) ∧
      Nonempty (Bijection (NeronAut F3 3 (by decide)) (Fin 48)) ∧
      Nonempty (Bijection (NonSplitNodalAut F3 d3) (Fin 8)) ∧
      (∀ g₁ g₂ : NonSplitNodalAut F3 d3,
        ∃ hnorm,
          let _ := NonSplitNodalAut.mul g₁ g₂ hnorm
          True) ∧
      (∃ (g₁ g₂ : NonSplitNodalAut F3 d3) (h₁₂ : _) (h₂₁ : _),
        NonSplitNodalAut.mul g₁ g₂ h₁₂ ≠ NonSplitNodalAut.mul g₂ g₁ h₂₁) := by
  refine ⟨F2, F3, 2, rfl, rfl, by decide, count' F2 1 _ 2 rfl, count' F2 3 _ 6 rfl,
    count' F3 1 _ 4 rfl, count' F3 2 _ 16 rfl, count' F3 3 _ 48 rfl,
    ⟨bijOfEquiv (Fintype.equivFinOfCardEq nt_card)⟩, ?_, ?_⟩
  · intro g₁ g₂
    refine ⟨?_, trivial⟩
    revert g₁ g₂
    decide
  · refine ⟨(⟨(0, 1), by decide⟩, false), (⟨(1, 0), by decide⟩, true), by decide, by decide, ?_⟩
    intro h
    have := congrArg (fun x => x.1.1.2) h
    revert this
    decide

end OMA.X337817

theorem OMA.solution : type_of% @OMA.S_mo_337817.main :=
  ⟨OMA.X337817.part1, OMA.X337817.part2, OMA.X337817.part3⟩

