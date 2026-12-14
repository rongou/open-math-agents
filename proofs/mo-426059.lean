import OMAStatements.S_mo_426059
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_426059.Pf

open OMA.S_mo_426059

theorem xx_zero (K : IDomain) (x : K.carrier) (h : x = K.add x x) : x = K.zero := by
  have h1 : K.add (K.neg x) (K.add x x) = x := by
    rw [← K.add_assoc, K.add_left_neg, K.zero_add]
  rw [← h, K.add_left_neg] at h1
  exact h1.symm

theorem mul_zero' (K : IDomain) (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply xx_zero
  rw [← K.left_distrib, K.zero_add]

theorem zero_mul' (K : IDomain) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact mul_zero' K a

instance instZ (K : IDomain) : Zero K.carrier := ⟨K.zero⟩
instance instO (K : IDomain) : One K.carrier := ⟨K.one⟩
instance instA (K : IDomain) : Add K.carrier := ⟨K.add⟩
instance instN (K : IDomain) : Neg K.carrier := ⟨K.neg⟩
instance instM (K : IDomain) : Mul K.carrier := ⟨K.mul⟩

instance instCR (K : IDomain) : CommRing K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by
    show K.add a K.zero = a
    rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul := fun a => by
    show K.mul K.zero a = K.zero
    exact zero_mul' K a
  mul_zero := fun a => by
    show K.mul a K.zero = K.zero
    exact mul_zero' K a
  mul_comm := K.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instNT (K : IDomain) : Nontrivial K.carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩

instance instNZD (K : IDomain) : NoZeroDivisors K.carrier :=
  ⟨fun {a b} h => K.mul_eq_zero a b h⟩

instance instDom (K : IDomain) : IsDomain K.carrier := NoZeroDivisors.to_isDomain _

@[simp] theorem add_eq (K : IDomain) (a b : K.carrier) : K.add a b = a + b := rfl
@[simp] theorem mul_eq (K : IDomain) (a b : K.carrier) : K.mul a b = a * b := rfl
@[simp] theorem neg_eq (K : IDomain) (a : K.carrier) : K.neg a = -a := rfl
@[simp] theorem zero_eq (K : IDomain) : K.zero = (0 : K.carrier) := rfl
@[simp] theorem one_eq (K : IDomain) : K.one = (1 : K.carrier) := rfl

theorem domSumFin_eq (K : IDomain) (n : Nat) (f : Fin n → K.carrier) :
    domSumFin K n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    show K.add _ _ = _
    rw [ih]
    rfl

theorem part1 (K : IDomain) (d m : Nat) :
    (∃ φ : TruncAlgHom K (d + 1) m, ∀ y : TruncPoly K m, ∃ x : TruncPoly K (d + 1), φ.toFun x = y) ↔
       m ≤ d + 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    let L : (Fin (d + 1) → K.carrier) →ₗ[K.carrier] (Fin m → K.carrier) :=
      { toFun := φ.toFun
        map_add' := fun x y => φ.map_add x y
        map_smul' := fun c x => φ.map_smul c x }
    exact le_of_fin_surjective K.carrier L (fun y => hφ y)
  · intro hm
    refine ⟨{ toFun := fun x i => x ⟨i.val, by omega⟩
              map_one := rfl
              map_add := fun _ _ => rfl
              map_mul := fun _ _ => rfl
              map_smul := fun _ _ => rfl }, ?_⟩
    intro y
    refine ⟨fun i => if h : i.val < m then y ⟨i.val, h⟩ else K.zero, ?_⟩
    funext i
    simp [i.isLt]

theorem psMul_apply (K : IDomain) (p q : PS1 K) (r : Nat) :
    psMul K p q r = ∑ j : Fin (r + 1), p j.val * q (r - j.val) := by
  show domSumFin K r.succ _ = _
  rw [domSumFin_eq]; rfl

theorem psMul_apply' (K : IDomain) (p q : Nat → K.carrier) (r : Nat) :
    psMul K p q r = ∑ j : Fin (r + 1), p j.val * q (r - j.val) := psMul_apply K p q r

theorem psMul_apply'' (K : IDomain) (p : PS1 K) (q : Nat → K.carrier) (r : Nat) :
    psMul K p q r = ∑ j : Fin (r + 1), p j.val * q (r - j.val) := psMul_apply K p q r

theorem psMul_apply''' (K : IDomain) (p : Nat → K.carrier) (q : PS1 K) (r : Nat) :
    psMul K p q r = ∑ j : Fin (r + 1), p j.val * q (r - j.val) := psMul_apply K p q r

theorem ord_mul (K : IDomain) (p q : PS1 K) (d : Nat) (h : HasOrderGe K q d) :
    HasOrderGe K (psMul K p q) d := by
  intro r hr
  rw [psMul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [h (r - j.val) (by omega)]
  exact mul_zero' K _

theorem ord_comb (K : IDomain) (k : Nat) (A : Fin k → PS1 K) (f : Fin k → PS1 K) (d : Nat)
    (h : ∀ i, HasOrderGe K (f i) d) :
    HasOrderGe K (fun r => domSumFin K k (fun i => psMul K (A i) (f i) r)) d := by
  intro r hr
  show domSumFin K k _ = _
  rw [domSumFin_eq]
  exact Finset.sum_eq_zero (fun i _ => ord_mul K _ _ d (h i) r hr)

theorem part2 (K : IDomain) (n k : Nat) (f g : CurveGermMap K n k) :
    ContactEquiv K f g → ∀ d : Nat, HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d := by
  rintro ⟨Φ, Φinv, h1, h2, h3⟩ d
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨Φ γ, fun j => ?_⟩
    obtain ⟨⟨A, hA⟩, _⟩ := h3 γ
    rw [hA j]
    exact ord_comb K k (A j) (fun i => f γ.val i) d hγ
  · rintro ⟨γ', hγ'⟩
    refine ⟨Φinv γ', fun i => ?_⟩
    obtain ⟨_, ⟨B, hB⟩⟩ := h3 (Φinv γ')
    rw [h2] at hB
    rw [hB i]
    exact ord_comb K k (B i) (fun j => g γ'.val j) d hγ'

theorem cT0 (K : IDomain) : curveT2T K 0 = fun r => if r = 2 then K.one else K.zero := rfl
theorem cT1 (K : IDomain) : curveT2T K 1 = fun r => if r = 1 then K.one else K.zero := rfl
theorem eF0 (K : IDomain) (γ : Fin 2 → PS1 K) :
    exampleF K γ 0 = psAdd K (γ 0) (psNeg K (psMul K (γ 1) (γ 1))) := rfl
theorem eF1 (K : IDomain) (γ : Fin 2 → PS1 K) :
    exampleF K γ 1 = psMul K (γ 0) (γ 1) := rfl

theorem part3a1 (K : IDomain) :
    ∃ γ : RegCurve K 2,
          γ.val = curveT2T K ∧
          GermOrderGeAlong K (exampleF K) γ 3 ∧
          exampleF K γ.val ⟨1, by decide⟩ 3 = K.one := by
  refine ⟨⟨curveT2T K, ?_, ⟨1, ?_⟩⟩, rfl, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [cT0, cT1]
  · simp [cT1]
  · intro j r hr
    interval_cases r <;> fin_cases j <;>
      simp [eF0, eF1, cT0, cT1, psAdd, psNeg, psMul_apply, psMul_apply', Fin.sum_univ_succ]
  · show exampleF K (curveT2T K) 1 3 = _
    simp [eF1, cT0, cT1, psMul_apply, psMul_apply', Fin.sum_univ_succ]

theorem part3a2 (K : IDomain) : ¬ HasCurveOfOrderGe K (exampleF K) 4 := by
  rintro ⟨⟨γ, hz, hreg⟩, hγ⟩
  have h0 := hγ ⟨0, by decide⟩
  have h1 := hγ ⟨1, by decide⟩
  have x0 : γ 0 0 = 0 := hz 0
  have y0 : γ 1 0 = 0 := hz 1
  have hreg' : γ 0 1 ≠ 0 ∨ γ 1 1 ≠ 0 := by
    obtain ⟨i, hi⟩ := hreg
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have e1 := h0 1 (by decide)
  have e2 := h0 2 (by decide)
  have e3 := h1 3 (by decide)
  simp [exampleF, psAdd, psNeg, psMul_apply, psMul_apply', Fin.sum_univ_succ] at e1 e2 e3
  simp only [x0, y0, zero_mul, mul_zero, neg_zero, add_zero, zero_add] at e1 e2 e3
  have hx1 : γ 0 1 = 0 := by linear_combination e1
  have hy1 : γ 1 1 ^ 3 = 0 := by linear_combination e3 - (γ 1 1) * e2 - (γ 1 2) * e1
  rcases hreg' with h | h
  · exact h hx1
  · exact h (pow_eq_zero_iff (by norm_num) |>.mp hy1)

theorem psMul_add_left (K : IDomain) (a b c : PS1 K) :
    psMul K (psAdd K a b) c = psAdd K (psMul K a c) (psMul K b c) := by
  funext r
  simp only [psAdd, psMul_apply, psMul_apply']
  simp [add_mul, Finset.sum_add_distrib]

theorem psMul_neg_left (K : IDomain) (a c : PS1 K) :
    psMul K (psNeg K a) c = psNeg K (psMul K a c) := by
  funext r
  simp only [psNeg, psMul_apply, psMul_apply']
  simp [neg_mul, Finset.sum_neg_distrib]

def deltaPS (K : IDomain) : PS1 K := fun r => if r = 0 then K.one else K.zero
def zeroPS (K : IDomain) : PS1 K := fun _ => K.zero

theorem psMul_delta (K : IDomain) (s : PS1 K) : psMul K (deltaPS K) s = s := by
  funext r
  rw [psMul_apply]
  simp [deltaPS, Fin.sum_univ_succ]

theorem psMul_zeroPS (K : IDomain) (s : PS1 K) (r : Nat) : psMul K (zeroPS K) s r = 0 := by
  rw [psMul_apply]
  simp [zeroPS]

def Aid (K : IDomain) (j i : Fin 2) : PS1 K := if j = i then deltaPS K else zeroPS K

theorem comb_id (K : IDomain) (s : Fin 2 → PS1 K) (j : Fin 2) :
    (fun r => domSumFin K 2 (fun i => psMul K (Aid K j i) (s i) r)) = s j := by
  funext r
  rw [domSumFin_eq, Fin.sum_univ_two]
  fin_cases j <;> simp [Aid, psMul_delta, psMul_zeroPS]

def phiF (K : IDomain) (γ : Fin 2 → PS1 K) : Fin 2 → PS1 K :=
  fun i => if i.val = 0 then psAdd K (γ 0) (psNeg K (psMul K (γ 1) (γ 1))) else γ 1

def phiI (K : IDomain) (γ : Fin 2 → PS1 K) : Fin 2 → PS1 K :=
  fun i => if i.val = 0 then psAdd K (γ 0) (psMul K (γ 1) (γ 1)) else γ 1

theorem phiF_reg (K : IDomain) (γ : Fin 2 → PS1 K) (hz : ∀ i, γ i 0 = K.zero)
    (hr : ∃ i, γ i 1 ≠ K.zero) :
    (∀ i, phiF K γ i 0 = K.zero) ∧ (∃ i, phiF K γ i 1 ≠ K.zero) := by
  have y0 : γ 1 0 = 0 := hz 1
  have x0 : γ 0 0 = 0 := hz 0
  constructor
  · intro i
    fin_cases i <;> simp [phiF, psAdd, psNeg, psMul_apply, x0, y0]
  · obtain ⟨i, hi⟩ := hr
    refine ⟨i, ?_⟩
    fin_cases i
    · simpa [phiF, psAdd, psNeg, psMul_apply, Fin.sum_univ_succ, y0] using hi
    · simpa [phiF] using hi

theorem phiI_reg (K : IDomain) (γ : Fin 2 → PS1 K) (hz : ∀ i, γ i 0 = K.zero)
    (hr : ∃ i, γ i 1 ≠ K.zero) :
    (∀ i, phiI K γ i 0 = K.zero) ∧ (∃ i, phiI K γ i 1 ≠ K.zero) := by
  have y0 : γ 1 0 = 0 := hz 1
  have x0 : γ 0 0 = 0 := hz 0
  constructor
  · intro i
    fin_cases i <;> simp [phiI, psAdd, psMul_apply, x0, y0]
  · obtain ⟨i, hi⟩ := hr
    refine ⟨i, ?_⟩
    fin_cases i
    · simpa [phiI, psAdd, psMul_apply, Fin.sum_univ_succ, y0] using hi
    · simpa [phiI] using hi

def PhiR (K : IDomain) (γ : RegCurve K 2) : RegCurve K 2 :=
  ⟨phiF K γ.val, phiF_reg K γ.val γ.2.1 γ.2.2⟩

def PhiIR (K : IDomain) (γ : RegCurve K 2) : RegCurve K 2 :=
  ⟨phiI K γ.val, phiI_reg K γ.val γ.2.1 γ.2.2⟩

theorem invL (K : IDomain) (γ : Fin 2 → PS1 K) : phiI K (phiF K γ) = γ := by
  funext i
  fin_cases i
  · funext r
    simp [phiF, phiI, psAdd, psNeg]
  · simp [phiF, phiI]

theorem invR (K : IDomain) (γ : Fin 2 → PS1 K) : phiF K (phiI K γ) = γ := by
  funext i
  fin_cases i
  · funext r
    simp [phiF, phiI, psAdd, psNeg]
  · simp [phiF, phiI]

theorem wG0 (K : IDomain) (η : Fin 2 → PS1 K) : whitneyG K η 0 = η 0 := rfl
theorem wG1 (K : IDomain) (η : Fin 2 → PS1 K) :
    whitneyG K η 1 = psAdd K (psMul K (psMul K (η 1) (η 1)) (η 1)) (psMul K (η 0) (η 1)) := rfl

theorem key (K : IDomain) (γ : Fin 2 → PS1 K) : whitneyG K (phiF K γ) = exampleF K γ := by
  funext j
  fin_cases j
  · simp [wG0, eF0, phiF]
  · simp only [Fin.mk_one, wG1, eF1]
    simp only [phiF, Fin.val_one, Fin.val_zero, if_true, one_ne_zero, if_false]
    rw [psMul_add_left, psMul_neg_left]
    funext r
    simp [psAdd, psNeg]

theorem part3b (K : IDomain) : ContactEquiv K (exampleF K) (whitneyG K) := by
  refine ⟨PhiR K, PhiIR K, fun γ => Subtype.ext (invL K γ.val),
    fun γ => Subtype.ext (invR K γ.val), fun γ => ⟨⟨Aid K, fun j => ?_⟩, ⟨Aid K, fun i => ?_⟩⟩⟩
  · show whitneyG K (phiF K γ.val) j = _
    rw [key, comb_id]
  · show exampleF K γ.val i =
      fun r => domSumFin K 2 (fun j => psMul K (Aid K i j) (whitneyG K (phiF K γ.val) j) r)
    rw [key, comb_id]

theorem fE0 (K : IDomain) : foldCurveEta K 0 =
    fun r => if r = 2 then K.neg (K.add K.one (K.add K.one K.one)) else K.zero := rfl
theorem fE1 (K : IDomain) : foldCurveEta K 1 = fun r => if r = 1 then K.one else K.zero := rfl

theorem part3c (K : IDomain) (h3 : K.add K.one (K.add K.one K.one) ≠ K.zero) :
    ∃ η : RegCurve K 2,
         η.val = foldCurveEta K ∧
         GermOrderGeAlong K (whitneyG K) η 2 ∧
         ¬ GermOrderGeAlong K (whitneyG K) η 3 := by
  refine ⟨⟨foldCurveEta K, ?_, ⟨1, ?_⟩⟩, rfl, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [fE0, fE1]
  · simp [fE1]
  · intro j r hr
    interval_cases r <;> fin_cases j <;>
      simp [wG0, wG1, fE0, fE1, psAdd, psMul_apply, psMul_apply', psMul_apply'', psMul_apply''', Fin.sum_univ_succ]
  · intro h
    have := h 0 2 (by decide)
    change K.neg (K.add K.one (K.add K.one K.one)) = K.zero at this
    exact h3 (neg_eq_zero.mp this)

def curve0T (K : IDomain) : Fin 2 → PS1 K := fun i => if i.val = 0 then (fun _ => K.zero) else (fun r => if r = 1 then K.one else K.zero)

theorem part3d1 (K : IDomain) : HasCurveOfOrderGe K (whitneyG K) 3 := by
  refine ⟨⟨curve0T K, ?_, ⟨1, ?_⟩⟩, ?_⟩
  · intro i; fin_cases i <;> simp [curve0T]
  · simp [curve0T]
  · intro j r hr
    interval_cases r <;> fin_cases j <;>
      simp [wG0, wG1, curve0T, psAdd, psMul_apply, psMul_apply', psMul_apply'', psMul_apply''', Fin.sum_univ_succ]

end OMA.S_mo_426059.Pf

open OMA.S_mo_426059.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_426059.main :=
  ⟨part1, part2, fun K => ⟨part3a1 K, part3a2 K⟩, part3b, part3c,
    ⟨part3d1 _, fun h => part3a2 _ ((part2 _ _ _ _ _ (part3b _) 4).mpr h),
      part3c _ (fun h => absurd (h : (3 : Int) = 0) (by decide : ¬ (3 : Int) = 0))⟩⟩
