import OMAStatements.S_mo_486492
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_486492

theorem x8_pair_zero {R : Type} [CommRing R] (k : ℕ) (g : Fin k → Fin k → R)
    (hanti : ∀ α β, g α β + g β α = 0) (hdiag : ∀ α, g α α = 0) :
    ∑ α : Fin k, ∑ β : Fin k, g α β = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := g)]
  refine Finset.sum_ninvolution (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p; exact hanti p.1 p.2
  · intro p hp heq
    apply hp
    have h1 : p.2 = p.1 := congrArg Prod.fst heq
    have : g p.1 p.2 = 0 := by rw [h1]; exact hdiag _
    exact this
  · intro p; simp
  · intro p; rfl

/-- four-fold sum in order α γ β δ -/
def x8S4 {R : Type} [CommRing R] (k : ℕ) (F : Fin k → Fin k → Fin k → Fin k → R) : R :=
  ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k, F α β γ δ

theorem x8S4_add {R : Type} [CommRing R] (k : ℕ) (F G : Fin k → Fin k → Fin k → Fin k → R) :
    x8S4 k F + x8S4 k G = x8S4 k (fun α β γ δ => F α β γ δ + G α β γ δ) := by
  simp only [x8S4, ← Finset.sum_add_distrib]

theorem x8S4_sub {R : Type} [CommRing R] (k : ℕ) (F G : Fin k → Fin k → Fin k → Fin k → R) :
    x8S4 k F - x8S4 k G = x8S4 k (fun α β γ δ => F α β γ δ - G α β γ δ) := by
  simp only [x8S4, ← Finset.sum_sub_distrib]

theorem x8S4_smul {R : Type} [CommRing R] (k : ℕ) (c : R)
    (F : Fin k → Fin k → Fin k → Fin k → R) :
    c * x8S4 k F = x8S4 k (fun α β γ δ => c * F α β γ δ) := by
  simp only [x8S4, Finset.mul_sum]

theorem x8S4_congr {R : Type} [CommRing R] (k : ℕ) (F G : Fin k → Fin k → Fin k → Fin k → R)
    (h : ∀ α β γ δ, F α β γ δ = G α β γ δ) : x8S4 k F = x8S4 k G := by
  simp only [x8S4, h]

theorem x8_mulsum {R : Type} [CommRing R] (k : ℕ) (x y : Fin k → Fin k → R) :
    (∑ α : Fin k, ∑ β : Fin k, x α β) * (∑ γ : Fin k, ∑ δ : Fin k, y γ δ) =
      x8S4 k (fun α β γ δ => x α β * y γ δ) := by
  simp only [x8S4, Finset.sum_mul_sum]

theorem x8S4_anti {R : Type} [CommRing R] (k : ℕ) (F : Fin k → Fin k → Fin k → Fin k → R)
    (hanti : ∀ α β γ δ, F α β γ δ + F β α γ δ = 0) (hdiag : ∀ α γ δ, F α α γ δ = 0) :
    x8S4 k F = 0 := by
  unfold x8S4
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro γ _
  apply x8_pair_zero k (fun α β => ∑ δ : Fin k, F α β γ δ)
  · intro α β; rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero (fun δ _ => hanti _ _ _ _)
  · intro α; exact Finset.sum_eq_zero (fun δ _ => hdiag _ _ _)

def x8Inner {R : Type} [CommRing R] (x y : Quat R) : R :=
  x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

def x8P {R : Type} [CommRing R] (a e b : Quat R) : Quat R := qMul (qMul (qConj a) e) b

theorem x8_normSq_comp {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R)
    (U : Fin k → Quat R) (e : Quat R) :
    qNormSq (adhmCurvComp k f U e) = x8S4 k (fun α β γ δ =>
      f α β * f γ δ * x8Inner (x8P (U α) e (U β)) (x8P (U γ) e (U δ))) := by
  unfold qNormSq
  change (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).re) *
      (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).re) +
    (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imI) *
      (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imI) +
    (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imJ) *
      (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imJ) +
    (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imK) *
      (∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).imK) = _
  rw [x8_mulsum, x8_mulsum, x8_mulsum, x8_mulsum, x8S4_add, x8S4_add, x8S4_add]
  apply x8S4_congr
  intro α β γ δ
  simp only [x8Inner]
  ring

def x8K {R : Type} [CommRing R] (a b c d : Quat R) : R :=
  x8Inner (x8P a qI b) (x8P c qI d) + x8Inner (x8P a qJ b) (x8P c qJ d) +
    x8Inner (x8P a qK b) (x8P c qK d)

def x8G {R : Type} [CommRing R] (a b : Quat R) : R := (qMul (qConj a) b).re

theorem x8_energy_S4 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R)
    (U : Fin k → Quat R) :
    adhmEnergyCore k f U = x8S4 k (fun α β γ δ => f α β * f γ δ * x8K (U α) (U β) (U γ) (U δ)) := by
  unfold adhmEnergyCore
  rw [x8_normSq_comp, x8_normSq_comp, x8_normSq_comp, x8S4_add, x8S4_add]
  apply x8S4_congr
  intro α β γ δ
  simp only [x8K]
  ring

theorem x8_rhs_S4 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R)
    (U : Fin k → Quat R) :
    4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
        (matTrace k (matMul k f (gramMatrix k U))) ^ 2 =
      x8S4 k (fun α β γ δ => f α β * f γ δ *
        (4 * x8G (U β) (U γ) * x8G (U δ) (U α) - x8G (U β) (U α) * x8G (U δ) (U γ))) := by
  have h1 : matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) =
      x8S4 k (fun α β γ δ => f α β * x8G (U β) (U γ) * (f γ δ * x8G (U δ) (U α))) := by
    unfold matTrace matMul x8S4 gramMatrix x8G
    simp only [Finset.sum_mul_sum]
  have h2 : (matTrace k (matMul k f (gramMatrix k U))) ^ 2 =
      x8S4 k (fun α β γ δ => f α β * x8G (U β) (U α) * (f γ δ * x8G (U δ) (U γ))) := by
    rw [sq]
    unfold matTrace matMul
    rw [x8_mulsum]
    rfl
  rw [h1, h2, x8S4_smul, x8S4_sub]
  apply x8S4_congr
  intro α β γ δ
  ring

theorem x8_part2 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R)
    (hf : ∀ α β, f α β = f β α) :
    adhmEnergyCore k f U =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
        (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  rw [x8_energy_S4, x8_rhs_S4, ← sub_eq_zero, x8S4_sub]
  apply x8S4_anti
  · intro α β γ δ
    rw [hf β α]
    simp only [x8K, x8G, x8Inner, x8P, qMul, qConj, qI, qJ, qK]
    ring
  · intro α γ δ
    simp only [x8K, x8G, x8Inner, x8P, qMul, qConj, qI, qJ, qK]
    ring

theorem x8_part1 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R)
    (e : Quat R) (hf : ∀ α β, f α β = f β α) (he : e.re = 0) :
    (adhmCurvComp k f U e).re = 0 := by
  change ∑ α : Fin k, ∑ β : Fin k, f α β * (x8P (U α) e (U β)).re = 0
  apply x8_pair_zero
  · intro α β
    rw [hf β α]
    simp only [x8P, qMul, qConj, he]
    ring
  · intro α
    simp only [x8P, qMul, qConj, he]
    ring


theorem x8_gram_inner {R : Type} [CommRing R] (x y : Quat R) :
    (qMul (qConj x) y).re = x8Inner x y := by
  simp only [qMul, qConj, x8Inner]; ring

theorem x8_inner_sum {R : Type} [CommRing R] (k : ℕ) (c d : Fin k → R) (U : Fin k → Quat R) :
    x8Inner (qSum fun γ => qScale (c γ) (U γ)) (qSum fun δ => qScale (d δ) (U δ)) =
      ∑ γ : Fin k, ∑ δ : Fin k, c γ * d δ * x8Inner (U γ) (U δ) := by
  simp only [x8Inner, qSum, qScale, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro γ _
  apply Finset.sum_congr rfl; intro δ _
  ring

theorem x8_matMul {R : Type} [CommRing R] (k : ℕ) (A B : Fin k → Fin k → R) :
    matMul k A B = Matrix.of.symm (Matrix.of A * Matrix.of B) := by
  funext α β; simp [matMul, Matrix.mul_apply]

theorem x8_matTrace {R : Type} [CommRing R] (k : ℕ) (A : Fin k → Fin k → R) :
    matTrace k A = Matrix.trace (Matrix.of A) := by
  simp [matTrace, Matrix.trace]

theorem x8_matTransp {R : Type} [CommRing R] (k : ℕ) (A : Fin k → Fin k → R) :
    matTransp k A = Matrix.of.symm (Matrix.transpose (Matrix.of A)) := by
  funext α β; simp [matTransp]

theorem x8_conj_trace {R : Type} [CommRing R] (k : ℕ) (A X : Matrix (Fin k) (Fin k) R)
    (hO : Matrix.transpose A * A = 1) : Matrix.trace (A * X * Matrix.transpose A) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul]

theorem x8_conj_mul {R : Type} [CommRing R] (k : ℕ) (A X Y : Matrix (Fin k) (Fin k) R)
    (hO : Matrix.transpose A * A = 1) : A * X * Matrix.transpose A * (A * Y * Matrix.transpose A) = A * (X * Y) * Matrix.transpose A := by
  calc A * X * Matrix.transpose A * (A * Y * Matrix.transpose A) = A * X * (Matrix.transpose A * A) * Y * Matrix.transpose A := by
        simp only [Matrix.mul_assoc]
    _ = A * (X * Y) * Matrix.transpose A := by rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem x8_part3 {R : Type} [CommRing R] (k : ℕ) (f O : Fin k → Fin k → R) (U : Fin k → Quat R)
    (hf : ∀ α β, f α β = f β α)
    (hOO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
      adhmEnergyCore k f U := by
  have hf' : ∀ α β, matMul k (matMul k O f) (matTransp k O) α β =
      matMul k (matMul k O f) (matTransp k O) β α := by
    intro α β
    simp only [matMul, matTransp, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro δ _
    rw [hf]; ring
  rw [x8_part2 k _ _ hf', x8_part2 k _ _ hf]
  have hO : Matrix.transpose (Matrix.of O) * Matrix.of O = 1 := by
    ext α β
    have := hOO α β
    simp only [matMul, matTransp] at this
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact this
  have hG : Matrix.of (gramMatrix k (quatVecAct k O U)) =
      Matrix.of O * Matrix.of (gramMatrix k U) * Matrix.transpose (Matrix.of O) := by
    ext α β
    simp only [Matrix.of_apply, gramMatrix, quatVecAct, x8_gram_inner, x8_inner_sum,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro δ _
    ring
  simp only [x8_matMul, x8_matTrace, x8_matTransp, Equiv.apply_symm_apply]
  rw [hG]
  have e1 : Matrix.of O * Matrix.of f * Matrix.transpose (Matrix.of O) *
      (Matrix.of O * Matrix.of (gramMatrix k U) * Matrix.transpose (Matrix.of O)) =
      Matrix.of O * (Matrix.of f * Matrix.of (gramMatrix k U)) * Matrix.transpose (Matrix.of O) :=
    x8_conj_mul k _ _ _ hO
  rw [e1, x8_conj_mul k _ _ _ hO, x8_conj_trace k _ _ hO, x8_conj_trace k _ _ hO]

theorem x8_normSq_scale {K : Type} [Field K] (s : K) (x : Quat K) :
    qNormSq (qScale s x) = s ^ 2 * qNormSq x := by
  simp only [qNormSq, qScale]; ring

theorem x8_part4 : ∀ (K : Type) [Field K] (b q : Quat K) (lam : K),
      let rSq := qNormSq (qAdd q (qScale (-1) b))
      rSq ≠ 0 → lam * lam + rSq ≠ 0 →
      let u : Quat K := qScale (lam * rSq⁻¹) (qAdd b (qScale (-1) q))
      let U : Fin 1 → Quat K := fun _ => u
      let f : Fin 1 → Fin 1 → K := fun _ _ => (lam * lam + rSq)⁻¹
      let sigSq : K := (1 + qNormSq u)⁻¹
      sigSq * sigSq * adhmEnergyCore 1 f U =
        3 * lam ^ 4 / (lam * lam + rSq) ^ 4 := by
  intro K _ b q lam rSq hr hl u U f sigSq
  have hN0 : qNormSq (qAdd b (qScale (-1) q)) = rSq := by
    simp only [rSq, qNormSq, qAdd, qScale]; ring
  have hN : qNormSq u = lam ^ 2 * rSq⁻¹ := by
    simp only [u]
    rw [x8_normSq_scale, hN0]
    field_simp
  have hE : adhmEnergyCore 1 f U = 3 * ((lam * lam + rSq)⁻¹ * qNormSq u) ^ 2 := by
    rw [x8_part2 1 f U (fun _ _ => rfl)]
    simp only [matTrace, matMul, gramMatrix, Fin.sum_univ_one, x8_gram_inner, f, U]
    simp only [x8Inner, qNormSq]
    ring
  have hS : sigSq = rSq * (lam * lam + rSq)⁻¹ := by
    simp only [sigSq]
    rw [hN]
    field_simp
    ring
  rw [hE, hS, hN]
  field_simp

theorem x8_part5 :
    (let U2 : Fin 2 → Quat ℤ := fun α => if α.1 = 0 then ⟨1, 0, 0, 0⟩ else qI
     let f2 : Fin 2 → Fin 2 → ℤ := fun α β => if α = β then 1 else 0
     adhmEnergyCore 2 f2 U2 = 4 ∧
     3 * (matTrace 2 (matMul 2 f2 (gramMatrix 2 U2))) ^ 2 = 12) := by
  intro U2 f2
  constructor
  · simp [U2, f2, adhmEnergyCore, adhmCurvComp, qSum, qScale, qMul, qConj, qNormSq, qI, qJ, qK,
      Fin.sum_univ_two]
  · simp [U2, f2, matTrace, matMul, gramMatrix, qMul, qConj, qI, Fin.sum_univ_two]

end OMA.S_mo_486492

theorem OMA.solution : type_of% @OMA.S_mo_486492.main :=
  ⟨fun _ _ k f U e hf he => OMA.S_mo_486492.x8_part1 k f U e hf he,
   fun _ _ k f U hf => OMA.S_mo_486492.x8_part2 k f U hf,
   fun _ _ k f O U hf hO => OMA.S_mo_486492.x8_part3 k f O U hf hO,
   OMA.S_mo_486492.x8_part4,
   OMA.S_mo_486492.x8_part5⟩
