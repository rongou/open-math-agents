import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R2

-- Step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R2
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H1.lean (via LTS Wiki)
-- The same statement was proved as step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H1; its proof is reused here.
/-! Generic rank of complex tensors of format (4,m,m).

Use a three-dimensional base and m-3 individual coordinates on each large
axis. Five points occupy the base. Each other group has two points whose
factors are supported in that group and the base. A pair of distinct
one-dimensional groups needs four independent directions. For one group
together with the base, a 28-row projected tangent matrix has a right inverse
modulo two. The 36 base rows have their own binary right inverse. Nonzero
determinants modulo two lift these rank bounds to the complex numbers. A common specialization makes all sectors span. The total
point count is 2m-1.

Dimension counting excludes smaller ranks on a dense open set. The tangent
map yields the matching generic upper bound. For the known rank formula
see [Friedland, equation (5.7)](https://arxiv.org/abs/0805.3777).
-/

namespace FourSlice

def Spans (m : ℕ) : Prop :=
  ∃ a : Fin (2*m-1) → Fin 4 → ℂ, ∃ b c : Fin (2*m-1) → Fin m → ℂ,
    ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin (2*m-1) → Fin 4 → ℂ,
      ∃ v w : Fin (2*m-1) → Fin m → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))

end FourSlice

namespace FourSlice

abbrev LocalAxis := Option (Fin 3)

/-- The base group is a four-by-three-by-three tensor, with five complete points. -/
def Base (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → Fin 3 → Fin 3 → ℂ, ∃ u : Fin 5 → Fin 4 → ℂ, ∃ v w : Fin 5 → Fin 3 → ℂ,
    ∀ i j k, T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))

/-- In a single regular group, none is its one new coordinate. The base
coordinates are some j. Two complete points and ten incoming directions
from the five base points span the two arms and their intersection. -/
def Border (A : Fin 2 → Fin 4 → ℂ) (B C : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → LocalAxis → LocalAxis → ℂ,
    ∃ u : Fin 2 → Fin 4 → ℂ, ∃ v w : Fin 2 → LocalAxis → ℂ, ∃ vb wb : Fin 5 → ℂ,
      ∀ i j k, (j=none ∨ k=none) →
        T i j k = (∑ t, (u t i*(B t j*C t k) + A t i*(v t j*C t k) + A t i*(B t j*w t k))) +
          ∑ t, (a t i*((if j=none then vb t else 0)*k.elim 0 (c t)) +
            a t i*(j.elim 0 (b t)*(if k=none then wb t else 0)))

end FourSlice

namespace FourSlice.Finite

def prodFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A×B ≃ Fin (a*b) :=
  (ea.prodCongr eb).trans finProdFinEquiv
def sumFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A⊕B ≃ Fin (a+b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv

def tab {m n : ℕ} (data : Array ℤ) (i : Fin m) (j : Fin n) : ℤ := data[i.val*n+j.val]?.getD 0
abbrev R₀ := Fin 4 × Fin 3 × Fin 3
abbrev C₀ := Fin 5 × (Fin 4 ⊕ (Fin 3 ⊕ Fin 3))
def r₀ : R₀ ≃ Fin 36 := prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))
def c₀ : C₀ ≃ Fin 50 := prodFin (Equiv.refl _) (sumFin (Equiv.refl _) finSumFinEquiv)

def baseMatrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₀ C₀ ℤ
  | (i,j,k),(t,Sum.inl h) => if h=i then b t j*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inl h)) => if h=j then a t i*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inr h)) => if h=k then a t i*b t j else 0

lemma base_of_matrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((baseMatrix a b c).map (Int.castRingHom ℂ)).mulVec) :
    Base (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T z.1 z.2.1 z.2.2
  refine ⟨fun t i => y (t,Sum.inl i),fun t j => y (t,Sum.inr (Sum.inl j)),fun t k => y (t,Sum.inr (Sum.inr k)),?_⟩
  intro i j k
  refine (congrFun hy (i,j,k)).symm.trans ?_
  change (∑ z : C₀, ((baseMatrix a b c (i,j,k) z : ℤ) : ℂ)*y z) = _
  simp [baseMatrix,Fintype.sum_prod_type,Fintype.sum_sum_type,apply_ite,Finset.sum_ite_eq',
    mul_comm,mul_assoc,add_assoc]

abbrev R₁ := Fin 4 × (LocalAxis ⊕ Fin 3)
abbrev C₁ := (Fin 2 × (Fin 4 ⊕ (LocalAxis ⊕ LocalAxis))) ⊕ (Fin 5 × Fin 2)
def r₁ : R₁ ≃ Fin 28 := prodFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (Equiv.refl _))
def c₁ : C₁ ≃ Fin 34 :=
  sumFin (prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (finSuccEquiv 3).symm)))
    (prodFin (Equiv.refl _) (Equiv.refl _))
def coords : R₁ → Fin 4 × LocalAxis × LocalAxis
  | (i,Sum.inl k) => (i,none,k)
  | (i,Sum.inr j) => (i,some j,none)

def borderMatrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₁ C₁ ℤ := fun r z =>
  let (i,j,k) := coords r
  match z with
  | Sum.inl (t,Sum.inl h) => if h=i then B t j*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inl h)) => if h=j then A t i*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inr h)) => if h=k then A t i*B t j else 0
  | Sum.inr (t,h) => if h=0 then (if j=none then a t i*k.elim 0 (c t) else 0)
    else (if k=none then a t i*j.elim 0 (b t) else 0)

lemma border_of_matrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((borderMatrix A B C a b c).map (Int.castRingHom ℂ)).mulVec) :
    Border (fun t i => (A t i : ℂ)) (fun t i => (B t i : ℂ)) (fun t i => (C t i : ℂ))
      (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T (coords z).1 (coords z).2.1 (coords z).2.2
  refine ⟨fun t i => y (Sum.inl (t,Sum.inl i)),fun t j => y (Sum.inl (t,Sum.inr (Sum.inl j))),
    fun t k => y (Sum.inl (t,Sum.inr (Sum.inr k))),fun t => y (Sum.inr (t,0)),fun t => y (Sum.inr (t,1)),?_⟩
  intro i j k he
  obtain ⟨r,hr⟩ : ∃ r : R₁, coords r=(i,j,k) := by
    cases j with
    | none => exact ⟨(i,Sum.inl k),rfl⟩
    | some j =>
      have hk := he.resolve_left (by simp)
      subst k
      exact ⟨(i,Sum.inr j),rfl⟩
  have heq := congrFun hy r
  change (∑ z : C₁, ((borderMatrix A B C a b c r z : ℤ) : ℂ)*y z) = T (coords r).1 (coords r).2.1 (coords r).2.2 at heq
  rw [hr] at heq
  refine heq.symm.trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [borderMatrix,hr,apply_ite,Finset.sum_ite_eq']
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fin.sum_univ_two]
    cases j <;> cases k <;> simp [borderMatrix,hr,mul_comm,mul_assoc]

end FourSlice.Finite

namespace FourSlice.Finite.Parity

def intBit (b : Bool) : ℤ := if b then 1 else 0
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma cast_intBit (b : Bool) : ((intBit b : ℤ) : ZMod 2) = fieldBit b := by cases b <;> rfl

lemma fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

/-- XOR of the columns whose index occurs in the mask. -/
def xorColumns (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => xorColumns cols mask m ^^^ (if mask.testBit m then cols m else 0)

lemma xorColumns_entry (cols : ℕ → ℕ) (mask row m : ℕ) :
    fieldBit ((xorColumns cols mask m).testBit row) =
      ∑ j ∈ Finset.range m, fieldBit ((cols j).testBit row) * fieldBit (mask.testBit j) := by
  induction m with
  | zero => simp [xorColumns, fieldBit]
  | succ m ih =>
    rw [xorColumns, Nat.testBit_xor, fieldBit_xor, ih, Finset.sum_range_succ]
    cases mask.testBit m <;> simp [fieldBit]

lemma complex_surjectivity {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (hab : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

lemma surjective_of_certificate {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = intBit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ := fun j i => intBit ((masks i.val).testBit j.val)
  apply complex_surjectivity A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) * fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) * ((intBit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_intBit, cast_intBit]
    _ = ∑ k ∈ Finset.range m, fieldBit ((cols k).testBit i.val) * fieldBit ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k)) m
    _ = fieldBit ((xorColumns cols (masks j.val) m).testBit i.val) := (xorColumns_entry _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j; simp [fieldBit]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, fieldBit]

end FourSlice.Finite.Parity

namespace FourSlice.Finite

private lemma reindexed_rank {I K : Type} [Fintype K] {d n : ℕ}
    (M : Matrix I K ℤ) (rows : I ≃ Fin d) (cols : K ≃ Fin n) (words masks : ℕ → ℕ)
    (entries : ∀ i : Fin d, ∀ j : Fin n, M (rows.symm i) (cols.symm j) = Parity.intBit ((words j.val).testBit i.val))
    (checked : ∀ i : Fin d, Parity.xorColumns words (masks i.val) n = 2^i.val) :
    Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  let F : Matrix (Fin d) (Fin n) ℤ := fun i j => M (rows.symm i) (cols.symm j)
  have hs := Parity.surjective_of_certificate F words masks entries checked
  intro y
  obtain ⟨z,hz⟩ := hs fun i => y (rows.symm i)
  refine ⟨fun k => z (cols k),?_⟩
  funext i
  have h := congrFun hz (rows i)
  change (∑ k, ((F (rows i) k : ℤ) : ℂ) * z k) = y (rows.symm (rows i)) at h
  change (∑ k, (M i k : ℂ)*z (cols k)) = y i
  have he := cols.sum_comp (fun j : Fin n => (M i (cols.symm j) : ℂ)*z j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  simpa only [F,Equiv.symm_apply_apply] using h


namespace BaseWitness

def A : Fin 5 → Fin 4 → ℤ := tab #[1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1]
def B : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]
def C : Fin 5 → Fin 3 → ℤ := tab #[0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]

def M : Matrix R₀ C₀ ℤ := baseMatrix A B C
private def columnWords : Array ℕ := #[0x120, 0x24000, 0x4800000, 0x900000000, 0x804, 0x4020, 0x20100, 0x9048, 0x12090, 0x24120, 0x9, 0x1200, 0x240000, 0x48000000, 0x40000, 0x200000, 0x1000000, 0x240000, 0x480000, 0x900000, 0x186, 0x30c00, 0x6180000, 0xc30000000, 0x30180000, 0x180c00000, 0xc06000000, 0x209040000, 0x412080000, 0x824100000, 0x10, 0x2000, 0x400000, 0x80000000, 0x80002, 0x400010, 0x2000080, 0x200008, 0x400010, 0x800020, 0x140, 0x28000, 0x5000000, 0xa00000000, 0x28000a05, 0x140005028, 0xa00028140, 0x200008040, 0x400010080, 0x800020100]
private def rightMasks : Array ℕ := #[0x2000005400, 0x500040000, 0x49400590001, 0x2000005000, 0x40000000, 0x48000010004, 0x58000010005, 0x11004c0004, 0x48000010005, 0x320000058a3, 0x5c0340133, 0x49400590011, 0x320000050a3, 0x80000000, 0x48000010024, 0x68000010026, 0x11c04c0104, 0x48000010026, 0x4000, 0x100040000, 0x40000090004, 0x5000, 0x100000000, 0x40000010004, 0x10000, 0x1004c0004, 0x40000010000, 0xc030a00400c, 0x213c4000c, 0x40312c90008, 0xc030a00600c, 0x200000000, 0x40302010004, 0xc030201000c, 0x2038c0008, 0x4030201000c]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0

lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₀ c₀ word mask
  · decide +kernel
  · decide +kernel

end BaseWitness

namespace BorderWitness

def A : Fin 2 → Fin 4 → ℤ := tab #[0, 0, 0, 1, 1, 0, 0, 0]
def B (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 0, 0, 1, 1, 0, 1] t ((finSuccEquiv 3).symm j)
def C (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 1, 1, 1, 0, 1, 0] t ((finSuccEquiv 3).symm j)
def a : Fin 5 → Fin 4 → ℤ := tab #[1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1]
def b : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0]
def c : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]

def M : Matrix R₁ C₁ ℤ := borderMatrix A B C a b c
private def columnWords : Array ℕ := #[0xd, 0x680, 0x34000, 0x1a00000, 0x1a00000, 0x2000000, 0x4000000, 0x8000000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x55, 0x2a80, 0x154000, 0xaa00000, 0x5, 0x10, 0x20, 0x40, 0x51, 0x2, 0x4, 0x8, 0x10004, 0x80020, 0x183060c, 0x2040810, 0x180060c, 0xa002850, 0x140050a, 0xe003870, 0xc18000, 0x2040000]
private def rightMasks : Array ℕ := #[0x111000, 0x200000, 0x101000, 0x10001, 0x20000, 0x40000, 0x31000, 0x1011110b, 0x602037ab, 0x301021ab, 0x200130a2, 0x208020000, 0xa0040040, 0x2280310a0, 0x14000004, 0x101101600, 0x1101000, 0x15101000, 0x200000020, 0x2040000, 0x215105024, 0x100, 0x200, 0x400, 0x508, 0x20, 0x40, 0x80]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0

lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₁ c₁ word mask
  · decide +kernel
  · decide +kernel

end BorderWitness

end FourSlice.Finite

namespace FourSlice

open _root_.FourSlice.Finite

lemma base_witness : ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Base a b c := by
  exact ⟨_,_,_,base_of_matrix BaseWitness.A BaseWitness.B BaseWitness.C BaseWitness.rank⟩

lemma border_witness : ∃ A : Fin 2 → Fin 4 → ℂ, ∃ B C : Fin 2 → LocalAxis → ℂ,
    ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Border A B C a b c := by
  exact ⟨_,_,_,_,_,_,border_of_matrix BorderWitness.A BorderWitness.B BorderWitness.C
    BorderWitness.a BorderWitness.b BorderWitness.c BorderWitness.rank⟩

end FourSlice

namespace FourSlice.Grid

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/-- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end FourSlice.Grid

namespace FourSlice.Grid

open MvPolynomial

abbrev Pt (G : Type) := Fin 5 ⊕ (G × Fin 2)
abbrev Axis (G : Type) := Fin 3 ⊕ G
abbrev Dir (I : Type) := Fin 4 ⊕ (I ⊕ I)
abbrev V (G : Type) := (Fin 5 × Dir (Fin 3)) ⊕ (G × Fin 2 × Dir LocalAxis)
abbrev RR (G : Type) := Fin 4 × Axis G × Axis G
abbrev CC (G : Type) := Pt G × Dir (Axis G)
abbrev Pair (G : Type) := {p : G × G // p.1 ≠ p.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := Fin 3 ⊕ (Fin 3 ⊕ Unit)

def arms : Arm → LocalAxis × LocalAxis
  | .inl k => (none,some k)
  | .inr (.inl j) => (some j,none)
  | .inr (.inr _) => (none,none)

def loc {G : Type} (g : G) : LocalAxis → Axis G
  | none => .inr g
  | some j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin 4 × Fin 3 × Fin 3
  | .inr (.inl _) => Fin 4 × Arm
  | .inr (.inr _) => Fin 4

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin 5 × Dir (Fin 3)
  | .inr (.inl _) => (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool)
  | .inr (.inr _) => Fin 2 ⊕ Fin 2

instance {G : Type} (s : Sector G) : Fintype (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row s → RR G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc g (arms z).1,loc g (arms z).2)
  | .inr (.inr p),i => (i,.inr p.val.1,.inr p.val.2)

def col {G : Type} : (s : Sector G) → Col s → CC G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc g) (loc g)))
  | .inr (.inl g),.inr (t,false) => (.inl t,.inr (.inl (.inr g)))
  | .inr (.inl g),.inr (t,true) => (.inl t,.inr (.inr (.inr g)))
  | .inr (.inr p),.inl t => (.inr (p.val.1,t),.inr (.inr (.inr p.val.2)))
  | .inr (.inr p),.inr t => (.inr (p.val.2,t),.inr (.inl (.inr p.val.1)))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V G → K) : Pt G → Fin 4 → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail (b : Fin 5 → Fin 3 → K) (B : G → Fin 2 → LocalAxis → K) : Pt G → Axis G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (some j)
  | .inr (g,t),.inr h => if h=g then B g t none else 0

def B (x : V G → K) := tail (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V G → K) := tail (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V G → K) (r : RR G) : CC G → K
  | (t,.inl h) => if h=r.1 then B x t r.2.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A x t r.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A x t r.1 * B x t r.2.1 else 0

def full (x : V G → K) : Matrix (Σ s : Sector G, Row s) (Σ s : Sector G, Col s) K :=
  fun r c => tangent x (row r.1 r.2) (col c.1 c.2)

def block (x : V G → K) (s : Sector G) : Matrix (Row s) (Col s) K :=
  fun r c => tangent x (row s r) (col s c)

lemma tail_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 2) (j : LocalAxis) :
    tail b H (.inr (g,t)) (loc g j) = H g t j := by cases j <;> simp [tail,loc]

lemma base_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 5) (j : LocalAxis) :
    tail b H (.inl t) (loc g j) = j.elim 0 (b t) := by cases j <;> rfl

omit [DecidableEq G] in
lemma loc_eq (g : G) (j k : LocalAxis) : loc g j=loc g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] (φ : K →+* L) (b : Fin 5 → Fin 3 → K)
    (H : G → Fin 2 → LocalAxis → K) (t : Pt G) (j : Axis G) :
    φ (tail b H t j) = tail (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|h <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma block_eval (x : V G → ℂ) (s : Sector G) :
    (block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s).map (eval x) = block x s := by
  ext r j
  change eval x (tangent MvPolynomial.X (row s r) (col s j)) = tangent x (row s r) (col s j)
  generalize hc : col s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row s => row z.1 z.2) := by
  rintro ⟨i,j|j,k|k⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl k),i,.inr (.inl j)⟩,rfl⟩
  · exact ⟨⟨.inr (.inl j),i,.inl k⟩,rfl⟩
  · by_cases h : j=k
    · subst k
      exact ⟨⟨.inr (.inl j),i,.inr (.inr ())⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(j,k),h⟩),i⟩,rfl⟩

end FourSlice.Grid

namespace FourSlice.Grid

variable {G : Type} [DecidableEq G]

def param (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ)
    (A : G → Fin 2 → Fin 4 → ℂ) (B C : G → Fin 2 → LocalAxis → ℂ) : V G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma base_rank (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hb : Base a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inl ())).mulVec := by
  classical
  let x : V G → ℂ := param a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin 5 × Dir (Fin 3) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin 5 × Dir (Fin 3), tangent x (i,.inl j,.inl k) (col (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin 4 × Arm → ℂ) (i : Fin 4) : LocalAxis → LocalAxis → ℂ
  | none,none => y (i,.inr (.inr ()))
  | none,some k => y (i,.inl k)
  | some j,none => y (i,.inr (.inl j))
  | some _,some _ => 0

lemma target_arms (y : Fin 4 × Arm → ℂ) (i : Fin 4) (r : Arm) :
    target y i (arms r).1 (arms r).2=y (i,r) := by rcases r with k|j|⟨⟩ <;> rfl

lemma arms_hit (r : Arm) : (arms r).1=none ∨ (arms r).2=none := by rcases r with k|j|u <;> simp [arms]

lemma border_rank (g : G) (aa : Fin 2 → Fin 4 → ℂ) (bb cc : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hr : Border aa bb cc a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inl g))).mulVec := by
  classical
  let x : V G → ℂ := param a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target y)
  let z : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,false) => vb t
    | .inr (t,true) => wb t
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool),
    tangent x (i,loc g (arms r).1,loc g (arms r).2) (col (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms y i r,hu i _ _ (arms_hit r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    rcases r with k|j|⟨⟩ <;> simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc] <;> ring

lemma cross_rank (p : Pair G) : ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inr p))).mulVec := by
  classical
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let a (g : G) (t : Fin 2) (i : Fin 4) : ℂ :=
    if g=p.val.1 then (if e (.inl t)=i then 1 else 0) else (if e (.inr t)=i then 1 else 0)
  let x : V G → ℂ := param 0 0 0 a (fun _ _ _ => 1) (fun _ _ _ => 1)
  refine ⟨x,?_⟩
  intro y
  refine ⟨fun j => y (e j),?_⟩
  funext i
  change (∑ j : Fin 2 ⊕ Fin 2, tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j)*y (e j))=y i
  have he (j : Fin 2 ⊕ Fin 2) : tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j) =
      (if e j=i then 1 else 0) := by cases j <;> simp [row,col,tangent,x,param,A,B,Cc,tail,a,p.property.symm]
  simp_rw [he]
  have hh := e.sum_comp (fun k => (if k=i then (1:ℂ) else 0)*y k)
  refine hh.trans ?_
  simp only [ite_mul,one_mul,zero_mul]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (Fintype.sum_ite_eq' i (fun j : Fin 4 => y j))
  by_cases hij : j=i <;> simp [hij]
  · exact fun hi => (hi rfl).elim
  · exact fun h => (hij h).elim

end FourSlice.Grid

namespace FourSlice.Grid

variable {G : Type} [DecidableEq G] (x : V G → ℂ)

private lemma arm_base (g : G) (r : Row (.inr (.inl g))) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inl g)) r) (col (.inl ()) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row (.inr (.inl g))) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inl g)) r) (col (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

private lemma pair_base (p : Pair G) (r : Fin 4) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inr p)) r) (col (.inl ()) z)=0 := by
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

private lemma pair_arm (p : Pair G) (h : G) (r : Fin 4) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inl h)) z)=0 := by
  rcases p with ⟨⟨g,k⟩,hg⟩
  change g≠k at hg
  rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    by_cases he : g=h <;> by_cases hf : k=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

private lemma pair_other (p q : Pair G) (hpq : p≠q) (r : Fin 4) (z : Fin 2 ⊕ Fin 2) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inr q)) z)=0 := by
  rcases p with ⟨⟨a,b⟩,hab⟩
  rcases q with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  cases z <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

lemma off (s t : Sector G) (h : s≠t) (hl : lev s≤lev t) (r : Row s) (z : Col t) :
    tangent x (row s r) (col t z)=0 := by
  rcases s with ⟨⟩|g|p <;> rcases t with ⟨⟩|h'|q
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact arm_base x g r z
  · exact arm_other x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact pair_base x p r z
  · exact pair_arm x p h' r z
  · exact pair_other x p q (fun e => h (e ▸ rfl)) r z

end FourSlice.Grid

namespace FourSlice.Grid

open MvPolynomial

variable {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V G → ℂ) : Matrix (RR G) (CC G) ℂ := tangent x

lemma common (hb : ∃ a b c, Base a b c) (hr : ∃ a b c d e f, Border a b c d e f) :
    ∃ x : V G → ℂ, Function.Surjective (actual x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective (block x s).mulVec := by
    rcases s with ⟨⟩|g|p
    · obtain ⟨a,b,c,h⟩ := hb
      exact base_rank a b c h
    · obtain ⟨a,b,c,d,e,f,h⟩ := hr
      exact border_rank g a b c d e f h
    · exact cross_rank p
  let M (s : Sector G) := block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off x s t h ht i j
    · intro s
      apply cover_matrix _ (block x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual x) (full x) (fun r => row r.1 r.2) (fun j => col j.1 j.2)
    row_surj (fun _ _ => rfl) hfull⟩

lemma action (x : V G → ℂ) (z : CC G → ℂ) (i : Fin 4) (j k : Axis G) :
    (actual x).mulVec z (i,j,k) = ∑ t : Pt G,
      (z (t,.inl i)*(B x t j*Cc x t k) + A x t i*(z (t,.inr (.inl j))*Cc x t k) +
      A x t i*(B x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC G, tangent x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end FourSlice.Grid

namespace FourSlice

open Grid

/-- A three-dimensional base and one extra coordinate per regular group suffice.
The ordered regular pairs are solved first, then the individual borders, then the base. -/
lemma spans_of_blocks (m : ℕ) (hm : 3 ≤ m) (hb : ∃ a b c, Base a b c)
    (hr : ∃ A B C a b c, Border A B C a b c) : Spans m := by
  classical
  let G := Fin (m-3)
  let e : Fin m ≃ Axis G := Fintype.equivOfCardEq (by simp [G,Axis]; omega)
  let p : Fin (2*m-1) ≃ Pt G := Fintype.equivOfCardEq (by simp [G,Pt]; omega)
  obtain ⟨x,hx⟩ := common (G:=G) hb hr
  refine ⟨fun t i => A x (p t) i,fun t j => B x (p t) (e j),fun t k => Cc x (p t) (e k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (e.symm r.2.1) (e.symm r.2.2)
  refine ⟨fun t i => z (p t,.inl i),fun t j => z (p t,.inr (.inl (e j))),
    fun t k => z (p t,.inr (.inr (e k))),?_⟩
  intro i j k
  have h := (congrFun hz (i,e j,e k)).symm
  simp only [Equiv.symm_apply_apply] at h
  rw [action] at h
  exact h.trans (p.sum_comp (fun t => z (t,Sum.inl i)*(B x t (e j)*Cc x t (e k)) +
    A x t i*(z (t,Sum.inr (Sum.inl (e j)))*Cc x t (e k)) +
    A x t i*(B x t (e j)*z (t,Sum.inr (Sum.inr (e k)))))).symm

end FourSlice

namespace FourSlice
open Arxiv.«0805.3777» Set
open scoped Topology

lemma ceiling (m : ℕ) (hm : 3 ≤ m) : 4*m^2 ⌈/⌉ (2*m+2) = 2*m-1 := by
  have hd : 0 < 2*m+2 := by omega
  have hprev : 2*m-2+2=2*m := by omega
  have num : 4*m^2=(2*m+2)*(2*m-2)+4 := by
    nlinarith [congrArg (fun x : ℕ => (2*m+2)*x) hprev]
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [num,show 2*m-1=2*m-2+1 by omega,Nat.mul_succ]
    omega
  · by_contra! h
    have hsmall : 4*m^2 ⌈/⌉ (2*m+2) ≤ 2*m-2 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hsmall
    omega

end FourSlice

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R2.H1 := by
  intro m hm
  dsimp only
  have hceil : 4*m*m ⌈/⌉ (4+m+m-2) = 2*m-1 := by
    rw [show 4*m*m = 4*m^2 by ring, show 4+m+m-2 = 2*m+2 by omega]
    exact FourSlice.ceiling m (by omega)
  rw [hceil]
  exact CriticalReduction.bounded_of_witness (a := 4) (b := m) (c := m) (r := 2*m-1)
    (FourSlice.spans_of_blocks m (by omega) FourSlice.base_witness FourSlice.border_witness)
