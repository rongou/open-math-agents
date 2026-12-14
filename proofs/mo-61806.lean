import OMAStatements.S_mo_61806

namespace OMA.P_mo_61806

open OMA.S_mo_61806

/-! ## Section 1: Algebra of `Poly2 K` -/

private lemma poly2_ext {K : Type*} [Field K] {f g : Poly2 K}
    (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f; cases g; congr; funext i j; exact h i j

private def pNeg {K : Type*} [Field K] (f : Poly2 K) : Poly2 K where
  coeff i j := -f.coeff i j
  exists_deg := by
    rcases f.exists_deg with ⟨N, hN⟩
    exact ⟨N, fun i j h => by simp [hN i j h]⟩

private def pSub {K : Type*} [Field K] (f g : Poly2 K) : Poly2 K :=
  pAdd f (pNeg g)

private def pMonom {K : Type*} [Field K] (a b : ℕ) (c : K) : Poly2 K where
  coeff i j := if i = a ∧ j = b then c else 0
  exists_deg := ⟨a + b, fun i j h => if_neg (by omega)⟩

private def pX {K : Type*} [Field K] : Poly2 K := pMonom 1 0 1
private def pY {K : Type*} [Field K] : Poly2 K := pMonom 0 1 1

private lemma sum_range_rev {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (n + 1), f (n - k) = ∑ k ∈ Finset.range (n + 1), f k := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_tri_reindex {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℕ → ℕ → α) :
    ∑ ab ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (ab + 1), F a (ab - a) =
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), F a b := by
  rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun ab => Finset.range (ab + 1))
    (fun x => F x.2 (x.1 - x.2))]
  rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun a => Finset.range (n + 1 - a))
    (fun x => F x.1 x.2)]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    rcases x₁ with ⟨ab₁, a₁⟩; rcases x₂ with ⟨ab₂, a₂⟩
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, h2⟩
    dsimp only at hx₁ hx₂
    have h2' : ab₁ - a₁ = ab₂ - a₁ := by simpa using h2
    have : ab₁ = ab₂ := by omega
    subst this; rfl
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro _ _; rfl

private lemma pAdd_comm {K : Type*} [Field K] (f g : Poly2 K) : pAdd f g = pAdd g f :=
  poly2_ext fun _ _ => add_comm _ _

private lemma pAdd_assoc {K : Type*} [Field K] (f g h : Poly2 K) :
    pAdd (pAdd f g) h = pAdd f (pAdd g h) :=
  poly2_ext fun _ _ => add_assoc _ _ _

private lemma pZero_add {K : Type*} [Field K] (f : Poly2 K) : pAdd pZero f = f :=
  poly2_ext fun _ _ => zero_add _

private lemma pAdd_zero {K : Type*} [Field K] (f : Poly2 K) : pAdd f pZero = f :=
  poly2_ext fun _ _ => add_zero _

private lemma pAdd_neg {K : Type*} [Field K] (f : Poly2 K) : pAdd f (pNeg f) = pZero :=
  poly2_ext fun _ _ => add_neg_cancel _

private lemma pMul_comm {K : Type*} [Field K] (f g : Poly2 K) : pMul f g = pMul g f := by
  apply poly2_ext; intro i j
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * g.coeff (i - a) (j - b) =
    ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      g.coeff a b * f.coeff (i - a) (j - b)
  rw [← sum_range_rev i (fun a => ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * g.coeff (i - a) (j - b))]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.mem_range] at ha
  rw [← sum_range_rev j (fun b =>
      f.coeff (i - a) b * g.coeff (i - (i - a)) (j - b))]
  apply Finset.sum_congr rfl; intro b hb
  rw [Finset.mem_range] at hb
  have ha2 : i - (i - a) = a := by omega
  have hb2 : j - (j - b) = b := by omega
  rw [ha2, hb2, mul_comm]

private lemma pMul_zero {K : Type*} [Field K] (f : Poly2 K) : pMul f pZero = pZero := by
  apply poly2_ext; intro i j
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), f.coeff a b * 0 = 0
  simp

private lemma pZero_mul {K : Type*} [Field K] (f : Poly2 K) : pMul pZero f = pZero := by
  rw [pMul_comm, pMul_zero]

private lemma pOne_mul {K : Type*} [Field K] (f : Poly2 K) : pMul pOne f = f := by
  apply poly2_ext; intro i j
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      (if a = 0 ∧ b = 0 then (1 : K) else 0) * f.coeff (i - a) (j - b) = f.coeff i j
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [ha]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ i)) h

private lemma pMul_one {K : Type*} [Field K] (f : Poly2 K) : pMul f pOne = f := by
  rw [pMul_comm, pOne_mul]

private lemma pMul_add {K : Type*} [Field K] (f g h : Poly2 K) :
    pMul f (pAdd g h) = pAdd (pMul f g) (pMul f h) := by
  apply poly2_ext; intro i j
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * (g.coeff (i - a) (j - b) + h.coeff (i - a) (j - b)) =
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * g.coeff (i - a) (j - b)) +
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * h.coeff (i - a) (j - b))
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma pAdd_mul {K : Type*} [Field K] (f g h : Poly2 K) :
    pMul (pAdd f g) h = pAdd (pMul f h) (pMul g h) := by
  rw [pMul_comm, pMul_add, pMul_comm h f, pMul_comm h g]

private lemma pMul_assoc {K : Type*} [Field K] (f g h : Poly2 K) :
    pMul (pMul f g) h = pMul f (pMul g h) := by
  apply poly2_ext; intro i j
  have lhs : (pMul (pMul f g) h).coeff i j =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a),
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
        f.coeff a p * g.coeff b q * h.coeff (i - a - b) (j - p - q) := by
    change ∑ ab ∈ Finset.range (i + 1), ∑ pq ∈ Finset.range (j + 1),
        (∑ a ∈ Finset.range (ab + 1), ∑ p ∈ Finset.range (pq + 1),
          f.coeff a p * g.coeff (ab - a) (pq - p)) * h.coeff (i - ab) (j - pq) = _
    simp_rw [Finset.sum_mul]
    have step1 : (∑ ab ∈ Finset.range (i + 1), ∑ pq ∈ Finset.range (j + 1),
        ∑ a ∈ Finset.range (ab + 1), ∑ p ∈ Finset.range (pq + 1),
          f.coeff a p * g.coeff (ab - a) (pq - p) * h.coeff (i - ab) (j - pq)) =
      ∑ ab ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (ab + 1),
        ∑ pq ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (pq + 1),
          f.coeff a p * g.coeff (ab - a) (pq - p) * h.coeff (i - ab) (j - pq) := by
      apply Finset.sum_congr rfl; intro ab _
      rw [Finset.sum_comm]
    rw [step1]
    have step2 : (∑ ab ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (ab + 1),
        ∑ pq ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (pq + 1),
          f.coeff a p * g.coeff (ab - a) (pq - p) * h.coeff (i - ab) (j - pq)) =
      ∑ ab ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (ab + 1),
        ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
          f.coeff a p * g.coeff (ab - a) q * h.coeff (i - ab) (j - p - q) := by
      apply Finset.sum_congr rfl; intro ab _
      apply Finset.sum_congr rfl; intro a _
      have := sum_tri_reindex j (fun p q => f.coeff a p * g.coeff (ab - a) q * h.coeff (i - ab) (j - (p + q)))
      convert this using 1
      · apply Finset.sum_congr rfl; intro pq hpq
        apply Finset.sum_congr rfl; intro p hp
        rw [Finset.mem_range] at hpq hp
        have : p + (pq - p) = pq := by omega
        rw [this]
      · apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [Nat.sub_add_eq]
    rw [step2]
    have := sum_tri_reindex i (fun a b => ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
        f.coeff a p * g.coeff b q * h.coeff (i - (a + b)) (j - p - q))
    convert this using 1
    · apply Finset.sum_congr rfl; intro ab hab
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.mem_range] at hab ha
      have : a + (ab - a) = ab := by omega
      rw [this]
    · apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [Nat.sub_add_eq]
  rw [lhs]
  change _ = ∑ a ∈ Finset.range (i + 1), ∑ p ∈ Finset.range (j + 1),
      f.coeff a p * ∑ b ∈ Finset.range (i - a + 1), ∑ q ∈ Finset.range (j - p + 1),
        g.coeff b q * h.coeff (i - a - b) (j - p - q)
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.mem_range] at ha
  have hi : i + 1 - a = i - a + 1 := by omega
  rw [hi, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p hp
  rw [Finset.mem_range] at hp
  have hj : j + 1 - p = j - p + 1 := by omega
  rw [hj, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [mul_assoc]

private instance poly2Zero (K : Type*) [Field K] : Zero (Poly2 K) := ⟨pZero⟩
private instance poly2Add (K : Type*) [Field K] : Add (Poly2 K) := ⟨pAdd⟩
private instance poly2Neg (K : Type*) [Field K] : Neg (Poly2 K) := ⟨pNeg⟩
private instance poly2One (K : Type*) [Field K] : One (Poly2 K) := ⟨pOne⟩
private instance poly2Mul (K : Type*) [Field K] : Mul (Poly2 K) := ⟨pMul⟩

private instance poly2CommRing (K : Type*) [Field K] : CommRing (Poly2 K) where
  add := pAdd
  add_assoc := pAdd_assoc
  zero := pZero
  zero_add := pZero_add
  add_zero := pAdd_zero
  nsmul := nsmulRec
  neg := pNeg
  zsmul := zsmulRec
  neg_add_cancel f := by change pAdd (pNeg f) f = pZero; rw [pAdd_comm]; exact pAdd_neg f
  add_comm := pAdd_comm
  mul := pMul
  left_distrib := pMul_add
  right_distrib := pAdd_mul
  zero_mul := pZero_mul
  mul_zero := pMul_zero
  mul_assoc := pMul_assoc
  one := pOne
  one_mul := pOne_mul
  mul_one := pMul_one
  mul_comm := pMul_comm

private lemma pPow_eq_pow {K : Type*} [Field K] (f : Poly2 K) (n : ℕ) :
    pPow f n = f ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => change pMul (pPow f n) f = f ^ (n + 1); rw [ih, pow_succ]; rfl

private lemma pSum_eq_sum {K : Type*} [Field K] (k : ℕ) (f : Fin k → Poly2 K) :
    pSum k f = ∑ t : Fin k, f t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pAdd (pSum k (fun i => f i.castSucc)) (f (Fin.last k)) = _
    rw [ih, Fin.sum_univ_castSucc]
    rfl

private lemma pMul_monom_coeff {K : Type*} [Field K] (a b : ℕ) (c : K) (f : Poly2 K) (i j : ℕ) :
    (pMul (pMonom a b c) f).coeff i j =
      if a ≤ i ∧ b ≤ j then c * f.coeff (i - a) (j - b) else 0 := by
  change ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
      (if p = a ∧ q = b then c else 0) * f.coeff (i - p) (j - q) = _
  by_cases h : a ≤ i ∧ b ≤ j
  · rw [if_pos h]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hq; simp [hq]
      · intro hnb; exact absurd (Finset.mem_range.mpr (by omega)) hnb
    · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
    · intro hna; exact absurd (Finset.mem_range.mpr (by omega)) hna
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro p hp
    apply Finset.sum_eq_zero; intro q hq
    rw [Finset.mem_range] at hp hq
    have hne : ¬ (p = a ∧ q = b) := by omega
    simp [hne]

private lemma pMul_x_coeff {K : Type*} [Field K] (f : Poly2 K) (i j : ℕ) :
    (pMul pX f).coeff i j = if 1 ≤ i then f.coeff (i - 1) j else 0 := by
  have h := pMul_monom_coeff 1 0 (1 : K) f i j
  simp only [Nat.zero_le, and_true, one_mul, Nat.sub_zero] at h
  exact h

private lemma pMul_y_coeff {K : Type*} [Field K] (f : Poly2 K) (i j : ℕ) :
    (pMul pY f).coeff i j = if 1 ≤ j then f.coeff i (j - 1) else 0 := by
  have h := pMul_monom_coeff 0 1 (1 : K) f i j
  simp only [Nat.zero_le, true_and, one_mul, Nat.sub_zero] at h
  exact h

private lemma pMonom_mul_pMonom {K : Type*} [Field K] (a₁ b₁ a₂ b₂ : ℕ) (c₁ c₂ : K) :
    pMul (pMonom a₁ b₁ c₁) (pMonom a₂ b₂ c₂) = pMonom (a₁ + a₂) (b₁ + b₂) (c₁ * c₂) := by
  apply poly2_ext; intro i j
  rw [pMul_monom_coeff]
  change (if a₁ ≤ i ∧ b₁ ≤ j then c₁ * (if i - a₁ = a₂ ∧ j - b₁ = b₂ then c₂ else 0) else 0) =
    if i = a₁ + a₂ ∧ j = b₁ + b₂ then c₁ * c₂ else 0
  by_cases h : i = a₁ + a₂ ∧ j = b₁ + b₂
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    split_ifs with h1 h2
    · omega
    · simp
    · rfl

private lemma pPow_monom {K : Type*} [Field K] (a b n : ℕ) :
    pPow (pMonom a b (1 : K)) n = pMonom (n * a) (n * b) 1 := by
  induction n with
  | zero =>
    apply poly2_ext; intro i j; simp [pPow, pOne, pMonom]
  | succ n ih =>
    change pMul (pPow (pMonom a b 1) n) (pMonom a b 1) = _
    rw [ih, pMonom_mul_pMonom, one_mul]
    congr 1 <;> ring

/-- Integral domain property of `Poly2 K`: via lexicographic maximal monomial `(i₀, j₀)`. -/
private lemma pMul_eq_zero {K : Type*} [Field K] {f g : Poly2 K}
    (h : pMul f g = pZero) : f = pZero ∨ g = pZero := by
  classical
  by_contra hne
  push Not at hne
  rcases hne with ⟨hf, hg⟩
  have exists_max : ∀ (p : Poly2 K), p ≠ pZero →
      ∃ i₀ j₀, p.coeff i₀ j₀ ≠ 0 ∧
        ∀ i j, p.coeff i j ≠ 0 → i < i₀ ∨ (i = i₀ ∧ j ≤ j₀) := by
    intro p hp
    rcases p.exists_deg with ⟨N, hN⟩
    have hne_pt : ∃ i j, p.coeff i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp (poly2_ext fun i j => hall i j)
    let S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ij => p.coeff ij.1 ij.2 ≠ 0)
    have hS : S.Nonempty := by
      rcases hne_pt with ⟨i, j, hij⟩
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hij⟩⟩
      · rw [Finset.mem_range]; by_contra hc; exact hij (hN i j (by omega))
      · rw [Finset.mem_range]; by_contra hc; exact hij (hN i j (by omega))
    let I := S.image Prod.fst
    have hI : I.Nonempty := hS.image _
    let i₀ := I.max' hI
    have hi₀ : i₀ ∈ I := Finset.max'_mem I hI
    let J := (S.filter (fun ij => ij.1 = i₀)).image Prod.snd
    have hJ : J.Nonempty := by
      rcases Finset.mem_image.mp hi₀ with ⟨ij, hijS, hij1⟩
      exact ⟨ij.2, Finset.mem_image.mpr ⟨ij, Finset.mem_filter.mpr ⟨hijS, hij1⟩, rfl⟩⟩
    let j₀ := J.max' hJ
    have hj₀ : j₀ ∈ J := Finset.max'_mem J hJ
    rcases Finset.mem_image.mp hj₀ with ⟨ij, hijF, hij2⟩
    rcases Finset.mem_filter.mp hijF with ⟨hijS, hij1⟩
    rcases Finset.mem_filter.mp hijS with ⟨_, hcoeff⟩
    refine ⟨i₀, j₀, ?_, ?_⟩
    · rw [← hij1, ← hij2]; exact hcoeff
    · intro i j hij
      have hmemS : (i, j) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hij⟩
        · rw [Finset.mem_range]; by_contra hc; exact hij (hN i j (by omega))
        · rw [Finset.mem_range]; by_contra hc; exact hij (hN i j (by omega))
      have hi_le : i ≤ i₀ := Finset.le_max' I i (Finset.mem_image.mpr ⟨(i, j), hmemS, rfl⟩)
      rcases lt_or_eq_of_le hi_le with hlt | heq
      · exact Or.inl hlt
      · right
        refine ⟨heq, Finset.le_max' J j (Finset.mem_image.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨hmemS, heq⟩, rfl⟩)⟩
  rcases exists_max f hf with ⟨i₁, j₁, hf1, hmaxf⟩
  rcases exists_max g hg with ⟨i₂, j₂, hg1, hmaxg⟩
  have hzero : (pMul f g).coeff (i₁ + i₂) (j₁ + j₂) = 0 := by rw [h]; rfl
  have hval : (pMul f g).coeff (i₁ + i₂) (j₁ + j₂) = f.coeff i₁ j₁ * g.coeff i₂ j₂ := by
    change ∑ a ∈ Finset.range (i₁ + i₂ + 1), ∑ b ∈ Finset.range (j₁ + j₂ + 1),
        f.coeff a b * g.coeff (i₁ + i₂ - a) (j₁ + j₂ - b) = _
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · simp
      · intro b _ hne_b
        by_cases hfa : f.coeff i₁ b = 0
        · simp [hfa]
        · have hb_le : b ≤ j₁ := by
            rcases hmaxf i₁ b hfa with hlt | ⟨_, hle⟩
            · omega
            · exact hle
          by_cases hgb : g.coeff (i₁ + i₂ - i₁) (j₁ + j₂ - b) = 0
          · rw [hgb, mul_zero]
          · have h2 := hmaxg (i₁ + i₂ - i₁) (j₁ + j₂ - b) hgb
            omega
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · intro a _ hne_a
      apply Finset.sum_eq_zero; intro b _
      by_cases hfa : f.coeff a b = 0
      · simp [hfa]
      · by_cases hgb : g.coeff (i₁ + i₂ - a) (j₁ + j₂ - b) = 0
        · rw [hgb, mul_zero]
        · have h1 := hmaxf a b hfa
          have h2 := hmaxg (i₁ + i₂ - a) (j₁ + j₂ - b) hgb
          omega
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  rw [hval] at hzero
  exact mul_ne_zero hf1 hg1 hzero

private lemma pMul_left_cancel {K : Type*} [Field K] {a b c : Poly2 K}
    (ha : a ≠ pZero) (h : pMul a b = pMul a c) : b = c := by
  have h0 : pMul a (pSub b c) = pZero := by
    change a * (b + -c) = 0
    have : a * b = a * c := h
    calc a * (b + -c) = a * b + -(a * c) := by ring
      _ = a * c + -(a * c) := by rw [this]
      _ = 0 := by ring
  rcases pMul_eq_zero h0 with h1 | h2
  · exact absurd h1 ha
  · have : b + -c = 0 := h2
    calc b = (b + -c) + c := by ring
      _ = 0 + c := by rw [this]
      _ = c := by ring

private lemma isHomogMod_zero {K : Type*} [Field K] (d r : ℕ) :
    IsHomogMod d r (pZero : Poly2 K) := by
  intro _ _ h; exact absurd rfl h

private lemma isHomogMod_add {K : Type*} [Field K] {d r : ℕ} {f g : Poly2 K}
    (hf : IsHomogMod d r f) (hg : IsHomogMod d r g) : IsHomogMod d r (pAdd f g) := by
  intro i j h
  by_cases h1 : f.coeff i j = 0
  · apply hg i j; intro h2; exact h (by change f.coeff i j + g.coeff i j = 0; rw [h1, h2, add_zero])
  · exact hf i j h1

private lemma isHomogMod_neg {K : Type*} [Field K] {d r : ℕ} {f : Poly2 K}
    (hf : IsHomogMod d r f) : IsHomogMod d r (pNeg f) := by
  intro i j h; exact hf i j (by intro h0; exact h (by change -f.coeff i j = 0; simp [h0]))

private lemma isHomogMod_smul {K : Type*} [Field K] {d r : ℕ} (c : K) {f : Poly2 K}
    (hf : IsHomogMod d r f) : IsHomogMod d r (pSmul c f) := by
  intro i j h; exact hf i j (by intro h0; exact h (by change c * f.coeff i j = 0; simp [h0]))

private lemma isHomogMod_mul {K : Type*} [Field K] {d r₁ r₂ : ℕ} {f g : Poly2 K}
    (hf : IsHomogMod d r₁ f) (hg : IsHomogMod d r₂ g) :
    IsHomogMod d (r₁ + r₂) (pMul f g) := by
  intro i j h
  by_contra hne
  apply h
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * g.coeff (i - a) (j - b) = 0
  apply Finset.sum_eq_zero; intro a ha
  apply Finset.sum_eq_zero; intro b hb
  rw [Finset.mem_range] at ha hb
  by_cases h1 : f.coeff a b = 0
  · simp [h1]
  · by_cases h2 : g.coeff (i - a) (j - b) = 0
    · simp [h2]
    · exfalso; apply hne
      have ha1 := hf a b h1
      have hb1 := hg (i - a) (j - b) h2
      have hsum : i + j = (a + b) + ((i - a) + (j - b)) := by omega
      rw [hsum, Nat.add_mod, ha1, hb1, ← Nat.add_mod]

/-! ## Section 2: Univariate Polynomials `UPoly F` (Euclidean Domain & Normality) -/

private structure UPoly (F : Type*) [Field F] where
  c : ℕ → F
  exists_deg : ∃ N : ℕ, ∀ n : ℕ, N < n → c n = 0

private lemma uPoly_ext {F : Type*} [Field F] {f g : UPoly F}
    (h : ∀ n, f.c n = g.c n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

private def uZero {F : Type*} [Field F] : UPoly F := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
private def uOne {F : Type*} [Field F] : UPoly F :=
  ⟨fun n => if n = 0 then 1 else 0, ⟨0, fun n h => if_neg (by omega)⟩⟩
private def uConst {F : Type*} [Field F] (a : F) : UPoly F :=
  ⟨fun n => if n = 0 then a else 0, ⟨0, fun n h => if_neg (by omega)⟩⟩
private def uMonom {F : Type*} [Field F] (k : ℕ) (a : F) : UPoly F :=
  ⟨fun n => if n = k then a else 0, ⟨k, fun n h => if_neg (by omega)⟩⟩
private def uNeg {F : Type*} [Field F] (f : UPoly F) : UPoly F :=
  ⟨fun n => -f.c n, let ⟨N, hN⟩ := f.exists_deg; ⟨N, fun n h => by simp [hN n h]⟩⟩
private def uAdd {F : Type*} [Field F] (f g : UPoly F) : UPoly F :=
  ⟨fun n => f.c n + g.c n,
   let ⟨N₁, h₁⟩ := f.exists_deg; let ⟨N₂, h₂⟩ := g.exists_deg
   ⟨max N₁ N₂, fun n h => by simp [h₁ n (by omega), h₂ n (by omega)]⟩⟩
private def uMul {F : Type*} [Field F] (f g : UPoly F) : UPoly F :=
  ⟨fun n => ∑ k ∈ Finset.range (n + 1), f.c k * g.c (n - k), by
    rcases f.exists_deg with ⟨N₁, h₁⟩
    rcases g.exists_deg with ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, fun n hn => Finset.sum_eq_zero fun k hk => ?_⟩
    rw [Finset.mem_range] at hk
    by_cases h : N₁ < k
    · simp [h₁ k h]
    · simp [h₂ (n - k) (by omega)]⟩

private lemma uMul_comm {F : Type*} [Field F] (f g : UPoly F) : uMul f g = uMul g f := by
  apply uPoly_ext; intro n
  change ∑ k ∈ Finset.range (n + 1), f.c k * g.c (n - k) =
    ∑ k ∈ Finset.range (n + 1), g.c k * f.c (n - k)
  rw [← sum_range_rev n (fun k => f.c k * g.c (n - k))]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk
  have h2 : n - (n - k) = k := by omega
  rw [h2, mul_comm]

private lemma uMul_assoc {F : Type*} [Field F] (f g h : UPoly F) :
    uMul (uMul f g) h = uMul f (uMul g h) := by
  apply uPoly_ext; intro n
  change ∑ ab ∈ Finset.range (n + 1), (∑ a ∈ Finset.range (ab + 1), f.c a * g.c (ab - a)) * h.c (n - ab) =
    ∑ a ∈ Finset.range (n + 1), f.c a * ∑ b ∈ Finset.range (n - a + 1), g.c b * h.c (n - a - b)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have htri := sum_tri_reindex n (fun a b => f.c a * (g.c b * h.c (n - (a + b))))
  convert htri using 1
  · apply Finset.sum_congr rfl; intro ab hab
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mem_range] at hab ha
    have : a + (ab - a) = ab := by omega
    rw [this]
  · apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mem_range] at ha
    have h1 : n + 1 - a = n - a + 1 := by omega
    rw [h1]
    apply Finset.sum_congr rfl; intro b _
    rw [Nat.sub_add_eq]

private instance uPolyZero (F : Type*) [Field F] : Zero (UPoly F) := ⟨uZero⟩
private instance uPolyAdd (F : Type*) [Field F] : Add (UPoly F) := ⟨uAdd⟩
private instance uPolyNeg (F : Type*) [Field F] : Neg (UPoly F) := ⟨uNeg⟩
private instance uPolyOne (F : Type*) [Field F] : One (UPoly F) := ⟨uOne⟩
private instance uPolyMul (F : Type*) [Field F] : Mul (UPoly F) := ⟨uMul⟩

private instance uPolyCommRing (F : Type*) [Field F] : CommRing (UPoly F) where
  add := uAdd
  add_assoc _ _ _ := uPoly_ext fun _ => add_assoc _ _ _
  zero := uZero
  zero_add _ := uPoly_ext fun _ => zero_add _
  add_zero _ := uPoly_ext fun _ => add_zero _
  nsmul := nsmulRec
  neg := uNeg
  zsmul := zsmulRec
  neg_add_cancel _ := uPoly_ext fun _ => neg_add_cancel _
  add_comm _ _ := uPoly_ext fun _ => add_comm _ _
  mul := uMul
  left_distrib a b c := uPoly_ext fun n => by
    change ∑ k ∈ Finset.range (n + 1), a.c k * (b.c (n - k) + c.c (n - k)) = _
    simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  right_distrib a b c := uPoly_ext fun n => by
    change ∑ k ∈ Finset.range (n + 1), (a.c k + b.c k) * c.c (n - k) = _
    simp_rw [add_mul, Finset.sum_add_distrib]; rfl
  zero_mul a := uPoly_ext fun n => by
    change ∑ k ∈ Finset.range (n + 1), 0 * a.c (n - k) = 0; simp
  mul_zero a := uPoly_ext fun n => by
    change ∑ k ∈ Finset.range (n + 1), a.c k * 0 = 0; simp
  mul_assoc := uMul_assoc
  one := uOne
  one_mul a := uPoly_ext fun n => by
    change ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : F) else 0) * a.c (n - k) = a.c n
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
  mul_one a := by
    change uMul a uOne = a
    rw [uMul_comm]
    exact uPoly_ext fun n => by
      change ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : F) else 0) * a.c (n - k) = a.c n
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
  mul_comm := uMul_comm

private lemma uOne_ne_zero {F : Type*} [Field F] : (1 : UPoly F) ≠ 0 := fun h => by
  have h0 : (1 : UPoly F).c 0 = (0 : UPoly F).c 0 := congrArg (fun p : UPoly F => p.c 0) h
  change (if (0 : ℕ) = 0 then (1 : F) else 0) = 0 at h0
  simp at h0

private noncomputable def uDeg {F : Type*} [Field F] (f : UPoly F) : ℕ :=
  open Classical in
  if _ : f = 0 then 0
  else
    let N := Classical.choose f.exists_deg
    let S := (Finset.range (N + 1)).filter (fun n => f.c n ≠ 0)
    if hS : S.Nonempty then S.max' hS else 0

private lemma uDeg_spec {F : Type*} [Field F] {f : UPoly F} (hf : f ≠ 0) :
    f.c (uDeg f) ≠ 0 ∧ ∀ n, uDeg f < n → f.c n = 0 := by
  classical
  unfold uDeg
  rw [dif_neg hf]
  set N := Classical.choose f.exists_deg
  have hN : ∀ n, N < n → f.c n = 0 := Classical.choose_spec f.exists_deg
  set S := (Finset.range (N + 1)).filter (fun n => f.c n ≠ 0)
  have hS : S.Nonempty := by
    have hex : ∃ n, f.c n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (uPoly_ext fun n => hall n)
    rcases hex with ⟨n, hn⟩
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩⟩
    by_contra hc; exact hn (hN n (by omega))
  rw [dif_pos hS]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun n hn => ?_⟩
  by_contra hne
  have hmem : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    by_contra hc; exact hne (hN n (by omega))), hne⟩
  have hle : n ≤ S.max' hS := Finset.le_max' S n hmem
  exact not_le_of_gt hn hle

private lemma uDeg_le {F : Type*} [Field F] {f : UPoly F} {d : ℕ}
    (h : ∀ n, d < n → f.c n = 0) : uDeg f ≤ d := by
  by_cases hf : f = 0
  · classical unfold uDeg; rw [dif_pos hf]; exact Nat.zero_le _
  · by_contra hc
    exact (uDeg_spec hf).1 (h (uDeg f) (by omega))

private lemma uDeg_one {F : Type*} [Field F] : uDeg (1 : UPoly F) = 0 :=
  Nat.le_zero.mp (uDeg_le fun n hn => if_neg (by omega))

private lemma uMul_eq_zero {F : Type*} [Field F] {f g : UPoly F}
    (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hne; push Not at hne
  rcases hne with ⟨hf, hg⟩
  have h1 := uDeg_spec hf
  have h2 := uDeg_spec hg
  have h0 : (f * g).c (uDeg f + uDeg g) = 0 := by rw [h]; rfl
  have hval : (f * g).c (uDeg f + uDeg g) = f.c (uDeg f) * g.c (uDeg g) := by
    change ∑ k ∈ Finset.range (uDeg f + uDeg g + 1), f.c k * g.c (uDeg f + uDeg g - k) = _
    rw [Finset.sum_eq_single (uDeg f)]
    · simp
    · intro k _ hne_k
      by_cases hlt : uDeg f < k
      · simp [h1.2 k hlt]
      · simp [h2.2 (uDeg f + uDeg g - k) (by omega)]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  rw [hval] at h0
  exact mul_ne_zero h1.1 h2.1 h0

private lemma uDeg_mul {F : Type*} [Field F] {f g : UPoly F} (hf : f ≠ 0) (hg : g ≠ 0) :
    uDeg (f * g) = uDeg f + uDeg g := by
  have hfg : f * g ≠ 0 := fun h => by rcases uMul_eq_zero h with rfl | rfl <;> contradiction
  have h1 := uDeg_spec hf
  have h2 := uDeg_spec hg
  have hle : uDeg (f * g) ≤ uDeg f + uDeg g := uDeg_le fun n hn => by
    change ∑ k ∈ Finset.range (n + 1), f.c k * g.c (n - k) = 0
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_range] at hk
    by_cases hlt : uDeg f < k
    · simp [h1.2 k hlt]
    · simp [h2.2 (n - k) (by omega)]
  have hge : uDeg f + uDeg g ≤ uDeg (f * g) := by
    by_contra hc
    have h0 := (uDeg_spec hfg).2 (uDeg f + uDeg g) (by omega)
    have hval : (f * g).c (uDeg f + uDeg g) = f.c (uDeg f) * g.c (uDeg g) := by
      change ∑ k ∈ Finset.range (uDeg f + uDeg g + 1), f.c k * g.c (uDeg f + uDeg g - k) = _
      rw [Finset.sum_eq_single (uDeg f)]
      · simp
      · intro k _ hne_k
        by_cases hlt : uDeg f < k
        · simp [h1.2 k hlt]
        · simp [h2.2 (uDeg f + uDeg g - k) (by omega)]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    rw [hval] at h0
    exact mul_ne_zero h1.1 h2.1 h0
  omega

private lemma uMul_monom_c {F : Type*} [Field F] (k : ℕ) (a : F) (f : UPoly F) (n : ℕ) :
    (uMonom k a * f).c n = if k ≤ n then a * f.c (n - k) else 0 := by
  change ∑ j ∈ Finset.range (n + 1), (if j = k then a else 0) * f.c (n - j) = _
  by_cases h : k ≤ n
  · rw [if_pos h, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro j hj
    rw [Finset.mem_range] at hj
    have : j ≠ k := by omega
    simp [this]

private lemma uDivMod {F : Type*} [Field F] (a b : UPoly F) (hb : b ≠ 0) :
    ∃ q r : UPoly F, a = q * b + r ∧ (r = 0 ∨ uDeg r < uDeg b) := by
  suffices h : ∀ d : ℕ, ∀ a : UPoly F, (a = 0 ∨ uDeg a ≤ d) →
      ∃ q r : UPoly F, a = q * b + r ∧ (r = 0 ∨ uDeg r < uDeg b) by
    exact h (uDeg a) a (Or.inr le_rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0], Or.inl rfl⟩
    · by_cases hlt : uDeg a < uDeg b
      · exact ⟨0, a, by ring, Or.inr hlt⟩
      · have hbd := uDeg_spec hb
        let c := a.c (uDeg a) * (b.c (uDeg b))⁻¹
        let t := uMonom (uDeg a - uDeg b) c
        let a' := a + -(t * b)
        have ha'_deg : a' = 0 ∨ uDeg a' < uDeg a := by
          by_cases h0 : a' = 0
          · exact Or.inl h0
          · right
            have hbound : ∀ n, uDeg a ≤ n → a'.c n = 0 := by
              intro n hn
              change a.c n + -(uMonom (uDeg a - uDeg b) c * b).c n = 0
              rw [uMul_monom_c]
              by_cases heq : n = uDeg a
              · subst heq
                rw [if_pos (by omega)]
                have hsub : uDeg a - (uDeg a - uDeg b) = uDeg b := by omega
                rw [hsub]
                dsimp [c]
                rw [mul_assoc, inv_mul_cancel₀ hbd.1, mul_one, add_neg_cancel]
              · have hgt : uDeg a < n := by omega
                rw [(uDeg_spec ha0).2 n hgt]
                split_ifs with hge
                · rw [hbd.2 (n - (uDeg a - uDeg b)) (by omega), mul_zero, neg_zero, add_zero]
                · simp
            by_contra hc
            exact (uDeg_spec h0).1 (hbound (uDeg a') (by omega))
        rcases ha'_deg with h0 | hlt'
        · refine ⟨t, 0, ?_, Or.inl rfl⟩
          have : a + -(t * b) = 0 := h0
          calc a = (a + -(t * b)) + t * b := by ring
            _ = 0 + t * b := by rw [this]
            _ = t * b + 0 := by ring
        · have had : uDeg a ≤ d := ha.resolve_left ha0
          rcases ih (uDeg a') (by omega) a' (Or.inr le_rfl) with ⟨q', r, heq, hr⟩
          refine ⟨t + q', r, ?_, hr⟩
          calc a = t * b + a' := by dsimp [a']; ring
            _ = t * b + (q' * b + r) := by rw [heq]
            _ = (t + q') * b + r := by ring

private lemma uBezout {F : Type*} [Field F] (a b : UPoly F) :
    ∃ g s t : UPoly F, g ∣ a ∧ g ∣ b ∧ s * a + t * b = g := by
  suffices h : ∀ d : ℕ, ∀ b a : UPoly F, (b = 0 ∨ uDeg b ≤ d) →
      ∃ g s t : UPoly F, g ∣ a ∧ g ∣ b ∧ s * a + t * b = g by
    exact h (uDeg b) b a (Or.inr le_rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro b a hb
    by_cases hb0 : b = 0
    · refine ⟨a, 1, 0, dvd_refl a, ⟨0, by simp [hb0]⟩, by ring⟩
    · rcases uDivMod a b hb0 with ⟨q, r, heq, hr⟩
      rcases hr with hr0 | hrlt
      · refine ⟨b, 0, 1, ⟨q, by rw [heq, hr0, add_zero, mul_comm]⟩, dvd_refl b, by ring⟩
      · have hbd : uDeg b ≤ d := hb.resolve_left hb0
        rcases ih (uDeg r) (by omega) r b (Or.inr le_rfl) with ⟨g, s, t, hgb, hgr, hst⟩
        refine ⟨g, t, s - t * q, ?_, hgb, ?_⟩
        · rcases hgb with ⟨k₁, hk₁⟩; rcases hgr with ⟨k₂, hk₂⟩
          exact ⟨q * k₁ + k₂, by rw [heq, hk₁, hk₂]; ring⟩
        · calc t * a + (s - t * q) * b = s * b + t * (a - q * b) := by ring
            _ = s * b + t * r := by rw [heq]; ring
            _ = g := hst

private lemma uDeg_zero_is_unit {F : Type*} [Field F] {f : UPoly F} (hf : f ≠ 0) (hd : uDeg f = 0) :
    ∃ u : UPoly F, f * u = 1 := by
  have h0 : f.c 0 ≠ 0 := by rw [← hd]; exact (uDeg_spec hf).1
  refine ⟨uConst (f.c 0)⁻¹, uPoly_ext fun n => ?_⟩
  change ∑ k ∈ Finset.range (n + 1), f.c k * (if n - k = 0 then (f.c 0)⁻¹ else 0) =
    if n = 0 then 1 else 0
  by_cases hn : n = 0
  · subst hn; simp [mul_inv_cancel₀ h0]
  · rw [if_neg hn]
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkn : k = n
    · subst hkn
      have hgt : uDeg f < k := by omega
      rw [(uDeg_spec hf).2 k hgt, zero_mul]
    · have : n - k ≠ 0 := by omega
      simp [this]

private def uIrred {F : Type*} [Field F] (p : UPoly F) : Prop :=
  p ≠ 0 ∧ 1 ≤ uDeg p ∧ ∀ q : UPoly F, q ∣ p → uDeg q = 0 ∨ uDeg q = uDeg p

private lemma uExists_irred_factor {F : Type*} [Field F] :
    ∀ d : ℕ, ∀ f : UPoly F, f ≠ 0 → 1 ≤ uDeg f → uDeg f ≤ d →
      ∃ p : UPoly F, uIrred p ∧ p ∣ f := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hf h1 hd
    by_cases hirr : ∀ q : UPoly F, q ∣ f → uDeg q = 0 ∨ uDeg q = uDeg f
    · exact ⟨f, ⟨hf, h1, hirr⟩, dvd_refl f⟩
    · push Not at hirr
      rcases hirr with ⟨q, ⟨r, hr⟩, hq0, hqf⟩
      have hqne : q ≠ 0 := fun h => hf (by rw [hr, h, zero_mul])
      have hrne : r ≠ 0 := fun h => hf (by rw [hr, h, mul_zero])
      have hdm := uDeg_mul hqne hrne
      rw [← hr] at hdm
      rcases ih (uDeg q) (by omega) q hqne (by omega) le_rfl with ⟨p, hp, hpq⟩
      exact ⟨p, hp, dvd_trans hpq ⟨r, hr⟩⟩

private lemma uIrred_dvd_mul {F : Type*} [Field F] {p a b : UPoly F}
    (hp : uIrred p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases uBezout p a with ⟨g, s, t, hgp, hga, hst⟩
  have hgne : g ≠ 0 := fun hg0 => hp.1 (by rcases hgp with ⟨k, hk⟩; rw [hk, hg0, zero_mul])
  rcases hp.2.2 g hgp with hg0 | hgp_deg
  · right
    rcases uDeg_zero_is_unit hgne hg0 with ⟨u, hu⟩
    rcases h with ⟨k, hk⟩
    refine ⟨u * (s * b + t * k), ?_⟩
    calc b = b * 1 := (mul_one b).symm
      _ = b * (g * u) := by rw [hu]
      _ = b * ((s * p + t * a) * u) := by rw [hst]
      _ = u * (s * p * b + t * (a * b)) := by ring
      _ = u * (s * p * b + t * (p * k)) := by rw [hk]
      _ = p * (u * (s * b + t * k)) := by ring
  · left
    rcases hgp with ⟨r, hr⟩
    have hrne : r ≠ 0 := fun hr0 => hp.1 (by rw [hr, hr0, mul_zero])
    have hdm := uDeg_mul hgne hrne
    rw [← hr] at hdm
    have hr0 : uDeg r = 0 := by omega
    rcases uDeg_zero_is_unit hrne hr0 with ⟨u, hu⟩
    rcases hga with ⟨k, hk⟩
    refine ⟨u * k, ?_⟩
    calc a = g * k := hk
      _ = g * 1 * k := by ring
      _ = g * (r * u) * k := by rw [hu]
      _ = (g * r) * (u * k) := by ring
      _ = p * (u * k) := by rw [← hr]

private lemma uPoly_pow_ne_zero {F : Type*} [Field F] {g : UPoly F} (hg : g ≠ 0) (m : ℕ) :
    g ^ m ≠ 0 := by
  induction m with
  | zero => exact uOne_ne_zero
  | succ k ih =>
    intro h; rw [pow_succ] at h
    rcases uMul_eq_zero h with h1 | h2
    · exact ih h1
    · exact hg h2

private lemma uIrred_dvd_pow {F : Type*} [Field F] {p a : UPoly F} (hp : uIrred p)
    (m : ℕ) (h : p ∣ a ^ m) : p ∣ a := by
  induction m with
  | zero =>
    exfalso
    rcases h with ⟨k, hk⟩
    have hkne : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; exact uOne_ne_zero hk
    have hdm := uDeg_mul hp.1 hkne
    rw [← hk] at hdm
    have h1 : (a ^ 0 : UPoly F) = 1 := rfl
    rw [h1, uDeg_one] at hdm
    have := hp.2.1; omega
  | succ k ih =>
    rw [pow_succ] at h
    rcases uIrred_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

private lemma uPoly_integrally_closed {F : Type*} [Field F] (u v : UPoly F) (hv : v ≠ 0)
    (m : ℕ) (_hm : 1 ≤ m) (c : Fin m → UPoly F)
    (heq : u ^ m + ∑ j : Fin m, c j * (u ^ j.1 * v ^ (m - j.1)) = 0) :
    v ∣ u := by
  rcases uBezout u v with ⟨g, s, t, ⟨u', hu'⟩, ⟨v', hv'⟩, hst⟩
  have hgne : g ≠ 0 := fun hg0 => hv (by rw [hv', hg0, zero_mul])
  have hv'ne : v' ≠ 0 := fun h0 => hv (by rw [hv', h0, mul_zero])
  have hcop : s * u' + t * v' = 1 := by
    have h1 : g * (s * u' + t * v' - 1) = 0 := by
      calc g * (s * u' + t * v' - 1) = s * (g * u') + t * (g * v') - g := by ring
        _ = s * u + t * v - g := by rw [← hu', ← hv']
        _ = 0 := by rw [hst, sub_self]
    rcases uMul_eq_zero h1 with h | h
    · exact absurd h hgne
    · calc s * u' + t * v' = (s * u' + t * v' - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h]
        _ = 1 := by ring
  have heq' : u' ^ m + ∑ j : Fin m, c j * (u' ^ j.1 * v' ^ (m - j.1)) = 0 := by
    have hmul : g ^ m * (u' ^ m + ∑ j : Fin m, c j * (u' ^ j.1 * v' ^ (m - j.1))) = 0 := by
      rw [mul_add, Finset.mul_sum]
      have h1 : g ^ m * u' ^ m = u ^ m := by rw [hu', mul_pow]
      have h2 : ∑ j : Fin m, g ^ m * (c j * (u' ^ j.1 * v' ^ (m - j.1))) =
          ∑ j : Fin m, c j * (u ^ j.1 * v ^ (m - j.1)) := by
        apply Finset.sum_congr rfl; intro j _
        have hgm_split : g ^ m = g ^ j.1 * g ^ (m - j.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.2)]
        rw [hgm_split, hu', hv', mul_pow, mul_pow]; ring
      rw [h1, h2, heq]
    rcases uMul_eq_zero hmul with h1 | h2
    · exact absurd h1 (uPoly_pow_ne_zero hgne m)
    · exact h2
  have hdvd : v' ∣ u' ^ m := by
    have hsum : v' ∣ ∑ j : Fin m, c j * (u' ^ j.1 * v' ^ (m - j.1)) := by
      apply Finset.dvd_sum; intro j _
      have hsplit : v' ^ (m - j.1) = v' * v' ^ (m - j.1 - 1) := by
        conv_lhs => rw [show m - j.1 = (m - j.1 - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hsplit]
      exact ⟨c j * (u' ^ j.1 * v' ^ (m - j.1 - 1)), by ring⟩
    rcases hsum with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    calc u' ^ m = (u' ^ m + ∑ j : Fin m, c j * (u' ^ j.1 * v' ^ (m - j.1))) -
          ∑ j : Fin m, c j * (u' ^ j.1 * v' ^ (m - j.1)) := by ring
      _ = 0 - v' * k := by rw [heq', hk]
      _ = v' * -k := by ring
  have hv'0 : uDeg v' = 0 := by
    by_contra hpos
    rcases uExists_irred_factor (uDeg v') v' hv'ne (by omega) le_rfl with ⟨p, hp, hpv'⟩
    have hpu' : p ∣ u' := uIrred_dvd_pow hp m (dvd_trans hpv' hdvd)
    have hp1 : p ∣ (1 : UPoly F) := by
      rw [← hcop]
      rcases hpu' with ⟨k₁, hk₁⟩; rcases hpv' with ⟨k₂, hk₂⟩
      exact ⟨s * k₁ + t * k₂, by rw [hk₁, hk₂]; ring⟩
    rcases hp1 with ⟨k, hk⟩
    have hkne : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; exact uOne_ne_zero hk
    have hdm := uDeg_mul hp.1 hkne
    rw [← hk, uDeg_one] at hdm
    have := hp.2.1; omega
  rcases uDeg_zero_is_unit hv'ne hv'0 with ⟨w, hw⟩
  refine ⟨w * u', ?_⟩
  calc u = g * u' := hu'
    _ = g * 1 * u' := by ring
    _ = g * (v' * w) * u' := by rw [hw]
    _ = (g * v') * (w * u') := by ring
    _ = v * (w * u') := by rw [← hv']

/-! ## Section 3: Rational Functions `RatFun K` and Normality of `Poly2 K` and `A_d` -/

private structure RatPair (K : Type*) [Field K] where
  num : UPoly K
  den : UPoly K
  den_ne : den ≠ 0

private def ratEquiv {K : Type*} [Field K] (p q : RatPair K) : Prop :=
  p.num * q.den = q.num * p.den

private def ratSetoid (K : Type*) [Field K] : Setoid (RatPair K) where
  r := ratEquiv
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {p q r} h1 h2 => by
      have h : q.den * (p.num * r.den - r.num * p.den) = 0 := by
        calc q.den * (p.num * r.den - r.num * p.den)
            = (p.num * q.den) * r.den - p.den * (r.num * q.den) := by ring
          _ = (q.num * p.den) * r.den - p.den * (q.num * r.den) := by rw [h1, ← h2]
          _ = 0 := by ring
      rcases uMul_eq_zero h with hq | h0
      · exact absurd hq q.den_ne
      · change p.num * r.den = r.num * p.den
        calc p.num * r.den = (p.num * r.den - r.num * p.den) + r.num * p.den := by ring
          _ = 0 + r.num * p.den := by rw [h0]
          _ = r.num * p.den := by ring
  }

private abbrev RatFun (K : Type*) [Field K] := Quotient (ratSetoid K)

private def mkRat {K : Type*} [Field K] (a b : UPoly K) (hb : b ≠ 0) : RatFun K :=
  Quotient.mk (ratSetoid K) ⟨a, b, hb⟩

private def ratAdd {K : Type*} [Field K] : RatFun K → RatFun K → RatFun K :=
  Quotient.lift₂
    (fun p q => mkRat (p.num * q.den + q.num * p.den) (p.den * q.den)
      (fun h => by rcases uMul_eq_zero h with h1 | h2; exact p.den_ne h1; exact q.den_ne h2))
    (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
      change (p₁.num * q₁.den + q₁.num * p₁.den) * (p₂.den * q₂.den) =
        (p₂.num * q₂.den + q₂.num * p₂.den) * (p₁.den * q₁.den)
      have hp' : p₁.num * p₂.den = p₂.num * p₁.den := hp
      have hq' : q₁.num * q₂.den = q₂.num * q₁.den := hq
      calc (p₁.num * q₁.den + q₁.num * p₁.den) * (p₂.den * q₂.den)
          = (p₁.num * p₂.den) * (q₁.den * q₂.den) + (q₁.num * q₂.den) * (p₁.den * p₂.den) := by ring
        _ = (p₂.num * p₁.den) * (q₁.den * q₂.den) + (q₂.num * q₁.den) * (p₁.den * p₂.den) := by rw [hp', hq']
        _ = (p₂.num * q₂.den + q₂.num * p₂.den) * (p₁.den * q₁.den) := by ring))

private def ratNeg {K : Type*} [Field K] : RatFun K → RatFun K :=
  Quotient.lift (fun p => mkRat (-p.num) p.den p.den_ne) (fun p q h => Quotient.sound (by
    change (-p.num) * q.den = (-q.num) * p.den
    have h' : p.num * q.den = q.num * p.den := h
    rw [neg_mul, neg_mul, h']))

private def ratMul {K : Type*} [Field K] : RatFun K → RatFun K → RatFun K :=
  Quotient.lift₂
    (fun p q => mkRat (p.num * q.num) (p.den * q.den)
      (fun h => by rcases uMul_eq_zero h with h1 | h2; exact p.den_ne h1; exact q.den_ne h2))
    (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
      change (p₁.num * q₁.num) * (p₂.den * q₂.den) = (p₂.num * q₂.num) * (p₁.den * q₁.den)
      have hp' : p₁.num * p₂.den = p₂.num * p₁.den := hp
      have hq' : q₁.num * q₂.den = q₂.num * q₁.den := hq
      calc (p₁.num * q₁.num) * (p₂.den * q₂.den)
          = (p₁.num * p₂.den) * (q₁.num * q₂.den) := by ring
        _ = (p₂.num * p₁.den) * (q₂.num * q₁.den) := by rw [hp', hq']
        _ = (p₂.num * q₂.num) * (p₁.den * q₁.den) := by ring))

private noncomputable def ratInv {K : Type*} [Field K] : RatFun K → RatFun K :=
  Quotient.lift
    (fun p => open Classical in if h : p.num = 0 then mkRat 0 1 uOne_ne_zero else mkRat p.den p.num h)
    (fun p q hpq => by
      classical
      have hpq' : p.num * q.den = q.num * p.den := hpq
      by_cases hp0 : p.num = 0
      · have hq0 : q.num = 0 := by
          rw [hp0, zero_mul] at hpq'
          rcases uMul_eq_zero hpq'.symm with h | h
          · exact h
          · exact absurd h p.den_ne
        rw [dif_pos hp0, dif_pos hq0]
      · have hq0 : q.num ≠ 0 := fun h => by
          rw [h, zero_mul] at hpq'
          rcases uMul_eq_zero hpq' with h1 | h2
          · exact hp0 h1
          · exact q.den_ne h2
        rw [dif_neg hp0, dif_neg hq0]
        exact Quotient.sound (by change p.den * q.num = q.den * p.num; rw [mul_comm, ← hpq', mul_comm]))

private instance ratZero (K : Type*) [Field K] : Zero (RatFun K) := ⟨mkRat 0 1 uOne_ne_zero⟩
private instance ratAddInst (K : Type*) [Field K] : Add (RatFun K) := ⟨ratAdd⟩
private instance ratNegInst (K : Type*) [Field K] : Neg (RatFun K) := ⟨ratNeg⟩
private instance ratOne (K : Type*) [Field K] : One (RatFun K) := ⟨mkRat 1 1 uOne_ne_zero⟩
private instance ratMulInst (K : Type*) [Field K] : Mul (RatFun K) := ⟨ratMul⟩

private noncomputable instance ratFunField (K : Type*) [Field K] : Field (RatFun K) where
  add := ratAdd
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change ((p.num * q.den + q.num * p.den) * r.den + r.num * (p.den * q.den)) * (p.den * (q.den * r.den)) =
      (p.num * (q.den * r.den) + (q.num * r.den + r.num * q.den) * p.den) * ((p.den * q.den) * r.den)
    ring)
  zero := mkRat 0 1 uOne_ne_zero
  zero_add a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (0 * p.den + p.num * 1) * p.den = p.num * (1 * p.den); ring)
  add_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.num * 1 + 0 * p.den) * p.den = p.num * (p.den * 1); ring)
  nsmul := nsmulRec
  neg := ratNeg
  zsmul := zsmulRec
  neg_add_cancel a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((-p.num) * p.den + p.num * p.den) * 1 = 0 * (p.den * p.den); ring)
  add_comm a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
    change (p.num * q.den + q.num * p.den) * (q.den * p.den) =
      (q.num * p.den + p.num * q.den) * (p.den * q.den); ring)
  mul := ratMul
  left_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change (p.num * (q.num * r.den + r.num * q.den)) * ((p.den * q.den) * (p.den * r.den)) =
      ((p.num * q.num) * (p.den * r.den) + (p.num * r.num) * (p.den * q.den)) * (p.den * (q.den * r.den))
    ring)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change ((p.num * q.den + q.num * p.den) * r.num) * ((p.den * r.den) * (q.den * r.den)) =
      ((p.num * r.num) * (q.den * r.den) + (q.num * r.num) * (p.den * r.den)) * ((p.den * q.den) * r.den)
    ring)
  zero_mul a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (0 * p.num) * 1 = 0 * (1 * p.den); ring)
  mul_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.num * 0) * 1 = 0 * (p.den * 1); ring)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change ((p.num * q.num) * r.num) * (p.den * (q.den * r.den)) =
      (p.num * (q.num * r.num)) * ((p.den * q.den) * r.den); ring)
  one := mkRat 1 1 uOne_ne_zero
  one_mul a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (1 * p.num) * p.den = p.num * (1 * p.den); ring)
  mul_one a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.num * 1) * p.den = p.num * (p.den * 1); ring)
  mul_comm a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
    change (p.num * q.num) * (q.den * p.den) = (q.num * p.num) * (p.den * q.den); ring)
  inv := ratInv
  exists_pair_ne := ⟨mkRat 0 1 uOne_ne_zero, mkRat 1 1 uOne_ne_zero, fun h => by
    have h' : (0 : UPoly K) * 1 = 1 * 1 := Quotient.exact h
    simp only [zero_mul, one_mul] at h'
    exact uOne_ne_zero h'.symm⟩
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun p hp => ?_) ha
    classical
    have hp0 : p.num ≠ 0 := fun h0 => hp (Quotient.sound (by
      change p.num * 1 = 0 * p.den; rw [h0, zero_mul, zero_mul]))
    change ratMul (Quotient.mk _ p) (if h : p.num = 0 then _ else _) = _
    rw [dif_neg hp0]
    exact Quotient.sound (by change (p.num * p.den) * 1 = 1 * (p.den * p.num); ring)
  inv_zero := by
    classical
    change (if h : (0 : UPoly K) = 0 then mkRat 0 1 uOne_ne_zero else _) = mkRat 0 1 uOne_ne_zero
    rw [dif_pos rfl]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Extract the j-th y-coefficient of a bivariate polynomial as a univariate polynomial in x. -/
private def coeffY {K : Type*} [Field K] (f : Poly2 K) (j : ℕ) : UPoly K where
  c i := f.coeff i j
  exists_deg := by
    rcases f.exists_deg with ⟨N, hN⟩
    exact ⟨N, fun i hi => hN i j (by omega)⟩

/-- Embed a univariate polynomial in x into `Poly2 K`. -/
private def embedX {K : Type*} [Field K] (p : UPoly K) : Poly2 K where
  coeff i j := if j = 0 then p.c i else 0
  exists_deg := by
    rcases p.exists_deg with ⟨N, hN⟩
    exact ⟨N, fun i j hij => by split_ifs with hj; exact hN i (by omega); rfl⟩

private lemma coeffY_mul {K : Type*} [Field K] (f g : Poly2 K) (j : ℕ) :
    coeffY (pMul f g) j = ∑ b ∈ Finset.range (j + 1), coeffY f b * coeffY g (j - b) := by
  apply uPoly_ext; intro i
  change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f.coeff a b * g.coeff (i - a) (j - b) =
    (∑ b ∈ Finset.range (j + 1), coeffY f b * coeffY g (j - b)).c i
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → UPoly K), (∑ b ∈ S, F b).c i = ∑ b ∈ S, (F b).c i := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
  rw [hsum, Finset.sum_comm]
  rfl

private lemma coeffY_embedX_mul {K : Type*} [Field K] (p : UPoly K) (f : Poly2 K) (j : ℕ) :
    coeffY (pMul (embedX p) f) j = p * coeffY f j := by
  rw [coeffY_mul]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    have h0 : coeffY (embedX p) 0 = p := uPoly_ext fun _ => rfl
    rw [h0]
  · intro b _ hb
    have h0 : coeffY (embedX p) b = 0 := uPoly_ext fun i => by
      change (if b = 0 then p.c i else 0) = 0; simp [hb]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h

private lemma embedX_mul {K : Type*} [Field K] (p q : UPoly K) :
    pMul (embedX p) (embedX q) = embedX (p * q) := by
  apply poly2_ext; intro i j
  have h := congrArg (fun u : UPoly K => u.c i) (coeffY_embedX_mul p (embedX q) j)
  change (coeffY (pMul (embedX p) (embedX q)) j).c i = (embedX (p * q)).coeff i j
  rw [h]
  by_cases hj : j = 0
  · subst hj
    have hq : coeffY (embedX q) 0 = q := uPoly_ext fun k => by simp [coeffY, embedX]
    rw [hq]; simp [embedX]
  · have hq : coeffY (embedX q) j = 0 := uPoly_ext fun k => by
      change (if j = 0 then q.c k else 0) = 0; simp [hj]
    rw [hq, mul_zero]
    change (0 : K) = if j = 0 then (p * q).c i else 0
    simp [hj]

private lemma embedX_eq_zero {K : Type*} [Field K] {p : UPoly K} (h : embedX p = pZero) : p = 0 :=
  uPoly_ext fun i => by
    have := congrArg (fun f : Poly2 K => f.coeff i 0) h
    change p.c i = (0 : K)
    simpa [embedX, pZero] using this

/-- Gauss's Lemma for `Poly2 K`. -/
private lemma gauss_poly2 {K : Type*} [Field K] {p : UPoly K} (hp : uIrred p)
    {f g : Poly2 K} (h : ∀ j, p ∣ coeffY (pMul f g) j) :
    (∀ j, p ∣ coeffY f j) ∨ (∀ j, p ∣ coeffY g j) := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
  classical
  have hex1 : ∃ j, ¬ p ∣ coeffY f j := ⟨j₁, hj₁⟩
  have hex2 : ∃ j, ¬ p ∣ coeffY g j := ⟨j₂, hj₂⟩
  let a₀ := Nat.find hex1
  let b₀ := Nat.find hex2
  have ha₀ : ¬ p ∣ coeffY f a₀ := Nat.find_spec hex1
  have hb₀ : ¬ p ∣ coeffY g b₀ := Nat.find_spec hex2
  have ha_min : ∀ a < a₀, p ∣ coeffY f a := fun a ha => by
    by_contra hc; exact Nat.find_min hex1 ha hc
  have hb_min : ∀ b < b₀, p ∣ coeffY g b := fun b hb => by
    by_contra hc; exact Nat.find_min hex2 hb hc
  have hsum := h (a₀ + b₀)
  rw [coeffY_mul] at hsum
  have hsplit : ∑ b ∈ Finset.range (a₀ + b₀ + 1), coeffY f b * coeffY g (a₀ + b₀ - b) =
      coeffY f a₀ * coeffY g b₀ +
      ∑ b ∈ (Finset.range (a₀ + b₀ + 1)).erase a₀, coeffY f b * coeffY g (a₀ + b₀ - b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show a₀ < a₀ + b₀ + 1 by omega)), Nat.add_sub_cancel_left]
  rw [hsplit] at hsum
  have hrest : p ∣ ∑ b ∈ (Finset.range (a₀ + b₀ + 1)).erase a₀, coeffY f b * coeffY g (a₀ + b₀ - b) := by
    apply Finset.dvd_sum; intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hne_b, hlt⟩
    rw [Finset.mem_range] at hlt
    by_cases hlt' : b < a₀
    · exact dvd_mul_of_dvd_left (ha_min b hlt') _
    · exact dvd_mul_of_dvd_right (hb_min (a₀ + b₀ - b) (by omega)) _
  have hprod : p ∣ coeffY f a₀ * coeffY g b₀ := by
    rcases hsum with ⟨k₁, hk₁⟩; rcases hrest with ⟨k₂, hk₂⟩
    refine ⟨k₁ - k₂, ?_⟩
    calc coeffY f a₀ * coeffY g b₀
        = (coeffY f a₀ * coeffY g b₀ +
            ∑ b ∈ (Finset.range (a₀ + b₀ + 1)).erase a₀, coeffY f b * coeffY g (a₀ + b₀ - b)) -
          ∑ b ∈ (Finset.range (a₀ + b₀ + 1)).erase a₀, coeffY f b * coeffY g (a₀ + b₀ - b) := by ring
      _ = p * k₁ - p * k₂ := by rw [hk₁, hk₂]
      _ = p * (k₁ - k₂) := by ring
  rcases uIrred_dvd_mul hp hprod with h1 | h2
  · exact ha₀ h1
  · exact hb₀ h2

private lemma poly2_div_by_uPoly {K : Type*} [Field K] (p : UPoly K) (hp : p ≠ 0)
    (f : Poly2 K) (h : ∀ j, p ∣ coeffY f j) :
    ∃ g : Poly2 K, f = pMul (embedX p) g := by
  classical
  rcases f.exists_deg with ⟨N, hN⟩
  let q : ℕ → UPoly K := fun j => if j ≤ N then Classical.choose (h j) else 0
  have hq : ∀ j, coeffY f j = p * q j := by
    intro j
    dsimp [q]
    split_ifs with hj
    · exact Classical.choose_spec (h j)
    · rw [mul_zero]
      apply uPoly_ext; intro i
      exact hN i j (by omega)
  let g : Poly2 K := {
    coeff := fun i j => (q j).c i
    exists_deg := by
      refine ⟨N + N, fun i j hij => ?_⟩
      by_cases hj : j ≤ N
      · have hq0 : q j = 0 ∨ uDeg (q j) ≤ N := by
          by_cases hz : q j = 0
          · exact Or.inl hz
          · right
            have hdm := uDeg_mul hp hz
            rw [← hq j] at hdm
            have hcf : uDeg (coeffY f j) ≤ N := uDeg_le fun k hk => hN k j (by omega)
            omega
        rcases hq0 with hz | hle
        · rw [hz]; rfl
        · by_cases hz : q j = 0
          · rw [hz]; rfl
          · exact (uDeg_spec hz).2 i (by omega)
      · dsimp [q]; rw [if_neg hj]; rfl
  }
  refine ⟨g, poly2_ext fun i j => ?_⟩
  have h1 := congrArg (fun u : UPoly K => u.c i) (coeffY_embedX_mul p g j)
  have h2 : coeffY g j = q j := uPoly_ext fun _ => rfl
  rw [h2, ← hq j] at h1
  exact h1.symm

/-- Embed `Poly2 K` into `UPoly (RatFun K)` by viewing y as the main variable. -/
private def toRatPoly {K : Type*} [Field K] (f : Poly2 K) : UPoly (RatFun K) where
  c j := mkRat (coeffY f j) 1 uOne_ne_zero
  exists_deg := by
    rcases f.exists_deg with ⟨N, hN⟩
    refine ⟨N, fun j hj => Quotient.sound (by
      change coeffY f j * 1 = 0 * 1
      rw [mul_one, zero_mul]
      exact uPoly_ext fun i => hN i j (by omega))⟩

private lemma toRatPoly_zero {K : Type*} [Field K] : toRatPoly (pZero : Poly2 K) = 0 :=
  uPoly_ext fun j => Quotient.sound (by
    change coeffY (pZero : Poly2 K) j * 1 = 0 * 1
    rw [mul_one, zero_mul]; exact uPoly_ext fun _ => rfl)

private lemma toRatPoly_add {K : Type*} [Field K] (f g : Poly2 K) :
    toRatPoly (pAdd f g) = toRatPoly f + toRatPoly g :=
  uPoly_ext fun j => Quotient.sound (by
    change coeffY (pAdd f g) j * (1 * 1) = (coeffY f j * 1 + coeffY g j * 1) * 1
    simp only [mul_one]
    exact uPoly_ext fun _ => rfl)

private lemma toRatPoly_mul {K : Type*} [Field K] (f g : Poly2 K) :
    toRatPoly (pMul f g) = toRatPoly f * toRatPoly g := by
  apply uPoly_ext; intro j
  change mkRat (coeffY (pMul f g) j) 1 uOne_ne_zero =
    ∑ b ∈ Finset.range (j + 1),
      mkRat (coeffY f b) 1 uOne_ne_zero * mkRat (coeffY g (j - b)) 1 uOne_ne_zero
  rw [coeffY_mul]
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → UPoly K),
      mkRat (∑ b ∈ S, F b) 1 uOne_ne_zero = ∑ b ∈ S, mkRat (F b) 1 uOne_ne_zero := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
      exact Quotient.sound (by
        change (F x + ∑ b ∈ s, F b) * (1 * 1) = (F x * 1 + (∑ b ∈ s, F b) * 1) * 1; ring)
  rw [hsum]
  apply Finset.sum_congr rfl; intro b _
  exact Quotient.sound (by
    change (coeffY f b * coeffY g (j - b)) * (1 * 1) = (coeffY f b * coeffY g (j - b)) * 1; ring)

private lemma toRatPoly_pow {K : Type*} [Field K] (f : Poly2 K) (n : ℕ) :
    toRatPoly (pPow f n) = (toRatPoly f) ^ n := by
  induction n with
  | zero =>
    apply uPoly_ext; intro j
    change mkRat (coeffY (pOne : Poly2 K) j) 1 uOne_ne_zero =
      if j = 0 then mkRat 1 1 uOne_ne_zero else mkRat 0 1 uOne_ne_zero
    by_cases hj : j = 0
    · subst hj; rw [if_pos rfl]
      exact Quotient.sound (by
        change coeffY (pOne : Poly2 K) 0 * 1 = 1 * 1
        simp only [mul_one]
        exact uPoly_ext fun i => by change (if i = 0 ∧ (0 : ℕ) = 0 then (1 : K) else 0) = if i = 0 then 1 else 0; simp)
    · rw [if_neg hj]
      exact Quotient.sound (by
        change coeffY (pOne : Poly2 K) j * 1 = 0 * 1
        simp only [mul_one]
        exact uPoly_ext fun i => by change (if i = 0 ∧ j = 0 then (1 : K) else 0) = 0; simp [hj])
  | succ n ih =>
    change toRatPoly (pMul (pPow f n) f) = _
    rw [toRatPoly_mul, ih, pow_succ]

private lemma toRatPoly_eq_zero {K : Type*} [Field K] {f : Poly2 K}
    (h : toRatPoly f = 0) : f = pZero := by
  apply poly2_ext; intro i j
  have hj := congrArg (fun p : UPoly (RatFun K) => p.c j) h
  have hq : coeffY f j * 1 = 0 * 1 := Quotient.exact hj
  rw [mul_one, zero_mul] at hq
  exact congrArg (fun u : UPoly K => u.c i) hq

private lemma toRatPoly_sum {K : Type*} [Field K] (k : ℕ) (f : Fin k → Poly2 K) :
    toRatPoly (pSum k f) = ∑ t : Fin k, toRatPoly (f t) := by
  induction k with
  | zero => exact toRatPoly_zero
  | succ k ih =>
    change toRatPoly (pAdd (pSum k (fun i => f i.castSucc)) (f (Fin.last k))) = _
    rw [toRatPoly_add, ih, Fin.sum_univ_castSucc]

/-- Clear denominators of `w_rat : UPoly (RatFun K)` into `Poly2 K`. -/
private lemma ratPoly_clear_denom {K : Type*} [Field K] (w : UPoly (RatFun K)) :
    ∃ (s : UPoly K) (w' : Poly2 K), s ≠ 0 ∧
      toRatPoly (embedX s) * w = toRatPoly w' := by
  classical
  rcases w.exists_deg with ⟨N, hN⟩
  have hrep : ∀ j : ℕ, ∃ p : RatPair K, Quotient.mk (ratSetoid K) p = w.c j :=
    fun j => Quotient.exists_rep (w.c j)
  let rep : ℕ → RatPair K := fun j => Classical.choose (hrep j)
  have hrep_eq : ∀ j, w.c j = Quotient.mk (ratSetoid K) (rep j) :=
    fun j => (Classical.choose_spec (hrep j)).symm
  let s : UPoly K := ∏ j ∈ Finset.range (N + 1), (rep j).den
  have hs : s ≠ 0 := by
    have hprod : ∀ (S : Finset ℕ), (∏ j ∈ S, (rep j).den) ≠ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact uOne_ne_zero
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        intro h0
        rcases uMul_eq_zero h0 with h1 | h2
        · exact (rep a).den_ne h1
        · exact ih h2
    exact hprod _
  let q : ℕ → UPoly K := fun j =>
    if j ≤ N then (rep j).num * ∏ k ∈ (Finset.range (N + 1)).erase j, (rep k).den else 0
  have hq_mul : ∀ j, mkRat s 1 uOne_ne_zero * w.c j = mkRat (q j) 1 uOne_ne_zero := by
    intro j
    by_cases hj : j ≤ N
    · rw [hrep_eq j]
      dsimp [q]; rw [if_pos hj]
      refine Quotient.sound ?_
      change (s * (rep j).num) * 1 =
        ((rep j).num * ∏ k ∈ (Finset.range (N + 1)).erase j, (rep k).den) * (1 * (rep j).den)
      have hs_split : s = (rep j).den * ∏ k ∈ (Finset.range (N + 1)).erase j, (rep k).den :=
        (Finset.mul_prod_erase (Finset.range (N + 1)) (fun k => (rep k).den)
          (Finset.mem_range.mpr (by omega))).symm
      rw [hs_split]; ring
    · rw [hN j (by omega), mul_zero]
      dsimp [q]; rw [if_neg hj]; rfl
  let M : ℕ := (Finset.range (N + 1)).sup (fun j => uDeg (q j))
  let w' : Poly2 K := {
    coeff := fun i j => (q j).c i
    exists_deg := ⟨N + M, fun i j hij => by
      by_cases hj : j ≤ N
      · have hle : uDeg (q j) ≤ M :=
          Finset.le_sup (f := fun k => uDeg (q k)) (Finset.mem_range.mpr (by omega))
        by_cases hq0 : q j = 0
        · rw [hq0]; rfl
        · exact (uDeg_spec hq0).2 i (by omega)
      · dsimp [q]; rw [if_neg hj]; rfl⟩
  }
  refine ⟨s, w', hs, uPoly_ext fun j => ?_⟩
  have h1 : (toRatPoly (embedX s) * w).c j = mkRat s 1 uOne_ne_zero * w.c j := by
    change ∑ b ∈ Finset.range (j + 1), (toRatPoly (embedX s)).c b * w.c (j - b) = _
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]
      have h0 : (toRatPoly (embedX s)).c 0 = mkRat s 1 uOne_ne_zero := by
        change mkRat (coeffY (embedX s) 0) 1 uOne_ne_zero = _
        have hs0 : coeffY (embedX s) 0 = s := uPoly_ext fun _ => rfl
        rw [hs0]
      rw [h0]
    · intro b _ hb
      have hb0 : (toRatPoly (embedX s)).c b = 0 := Quotient.sound (by
        change coeffY (embedX s) b * 1 = 0 * 1
        rw [mul_one, zero_mul]
        exact uPoly_ext fun i => by change (if b = 0 then s.c i else 0) = 0; simp [hb])
      rw [hb0, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
  rw [h1, hq_mul j]
  exact Quotient.sound (by
    change q j * 1 = coeffY w' j * 1
    simp only [mul_one]; exact uPoly_ext fun _ => rfl)

private lemma poly2_pow_ne_zero {K : Type*} [Field K] {f : Poly2 K} (hf : f ≠ pZero) (m : ℕ) :
    pPow f m ≠ pZero := by
  induction m with
  | zero =>
    intro h
    have h0 := congrArg (fun p : Poly2 K => p.coeff 0 0) h
    change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then (1 : K) else 0) = 0 at h0
    simp at h0
  | succ k ih =>
    change pMul (pPow f k) f ≠ pZero
    intro h
    rcases pMul_eq_zero h with h1 | h2
    · exact ih h1
    · exact hf h2

private lemma gauss_poly2_pow {K : Type*} [Field K] {p : UPoly K} (hp : uIrred p)
    {u : Poly2 K} (m : ℕ) (hm : 1 ≤ m) (h : ∀ j, p ∣ coeffY (pPow u m) j) :
    ∀ j, p ∣ coeffY u j := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      intro j
      have hj := h j
      change p ∣ coeffY (pMul pOne u) j at hj
      rw [pOne_mul] at hj
      exact hj
    · change ∀ j, p ∣ coeffY (pMul (pPow u k) u) j at h
      rcases gauss_poly2 hp h with h1 | h2
      · exact ih (by omega) h1
      · exact h2

/-- Normality of `Poly2 K`: integral closure in its fraction field. -/
private lemma poly2_integrally_closed {K : Type*} [Field K] :
    ∀ (u v : Poly2 K), v ≠ pZero →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (c : Fin m → Poly2 K),
        pAdd (pPow u m)
          (pSum m fun j => pMul (c j) (pMul (pPow u j.1) (pPow v (m - j.1)))) = pZero →
        ∃ w : Poly2 K, u = pMul v w := by
  have hprim : ∀ (u v : Poly2 K), v ≠ pZero →
      (∀ p : UPoly K, uIrred p → ¬ ∀ j, p ∣ coeffY v j) →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (c : Fin m → Poly2 K),
        pAdd (pPow u m)
          (pSum m fun j => pMul (c j) (pMul (pPow u j.1) (pPow v (m - j.1)))) = pZero →
        ∃ w : Poly2 K, u = pMul v w := by
    intro u v hv hv_prim m hm c heq
    have hrat_eq : (toRatPoly u) ^ m +
        ∑ j : Fin m, toRatPoly (c j) * ((toRatPoly u) ^ j.1 * (toRatPoly v) ^ (m - j.1)) = 0 := by
      have h0 := congrArg toRatPoly heq
      rw [toRatPoly_zero, toRatPoly_add, toRatPoly_pow, toRatPoly_sum] at h0
      convert h0 using 2
      apply Finset.sum_congr rfl; intro j _
      rw [toRatPoly_mul, toRatPoly_mul, toRatPoly_pow, toRatPoly_pow]
    have hv_rat : toRatPoly v ≠ 0 := fun h0 => hv (toRatPoly_eq_zero h0)
    rcases uPoly_integrally_closed (toRatPoly u) (toRatPoly v) hv_rat m hm
      (fun j => toRatPoly (c j)) hrat_eq with ⟨w_rat, hw_rat⟩
    rcases ratPoly_clear_denom w_rat with ⟨s, w', hs, hsw⟩
    have hmul_eq : pMul (embedX s) u = pMul v w' := by
      have h1 : toRatPoly (pMul (embedX s) u) = toRatPoly (pMul v w') := by
        rw [toRatPoly_mul, toRatPoly_mul, hw_rat, ← hsw]; ring
      have h2 : toRatPoly (pSub (pMul (embedX s) u) (pMul v w')) = 0 := by
        have : pAdd (pMul (embedX s) u) (pNeg (pMul v w')) = pSub (pMul (embedX s) u) (pMul v w') := rfl
        have hneg : toRatPoly (pNeg (pMul v w')) = -toRatPoly (pMul v w') := by
          have := toRatPoly_add (pMul v w') (pNeg (pMul v w'))
          rw [pAdd_neg, toRatPoly_zero] at this
          calc toRatPoly (pNeg (pMul v w'))
              = -toRatPoly (pMul v w') + (toRatPoly (pMul v w') + toRatPoly (pNeg (pMul v w'))) := by ring
            _ = -toRatPoly (pMul v w') + 0 := by rw [← this]
            _ = -toRatPoly (pMul v w') := by ring
        rw [← this, toRatPoly_add, hneg, h1, add_neg_cancel]
      have h3 := toRatPoly_eq_zero h2
      have h4 : pMul (embedX s) u + -pMul v w' = 0 := h3
      calc pMul (embedX s) u = (pMul (embedX s) u + -pMul v w') + pMul v w' := by ring
        _ = 0 + pMul v w' := by rw [h4]
        _ = pMul v w' := by ring
    suffices hpeel : ∀ d : ℕ, ∀ (s : UPoly K) (w' : Poly2 K),
        s ≠ 0 → uDeg s ≤ d → pMul (embedX s) u = pMul v w' → ∃ w : Poly2 K, u = pMul v w by
      exact hpeel (uDeg s) s w' hs le_rfl hmul_eq
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro s w' hs hsd hsw_eq
      by_cases hds : uDeg s = 0
      · rcases uDeg_zero_is_unit hs hds with ⟨s_inv, hs_inv⟩
        refine ⟨pMul (embedX s_inv) w', ?_⟩
        have h1 : pMul (embedX (s_inv * s)) u = pMul v (pMul (embedX s_inv) w') := by
          rw [← embedX_mul, pMul_assoc, hsw_eq]
          change embedX s_inv * (v * w') = v * (embedX s_inv * w'); ring
        rw [mul_comm, hs_inv] at h1
        have hone : embedX (1 : UPoly K) = pOne := poly2_ext fun i j => by
          by_cases hj : j = 0
          · subst hj; change (if i = 0 then (1 : K) else 0) = if i = 0 ∧ (0 : ℕ) = 0 then 1 else 0; simp
          · change (if j = 0 then (1 : UPoly K).c i else 0) = if i = 0 ∧ j = 0 then 1 else 0; simp [hj]
        rw [hone, pOne_mul] at h1
        exact h1
      · rcases uExists_irred_factor (uDeg s) s hs (by omega) le_rfl with ⟨p, hp, ⟨s', hs'⟩⟩
        have hs'ne : s' ≠ 0 := fun h0 => hs (by rw [hs', h0, mul_zero])
        have hdm := uDeg_mul hp.1 hs'ne
        rw [← hs'] at hdm
        have hdiv : ∀ j, p ∣ coeffY (pMul v w') j := by
          intro j
          rw [← hsw_eq, coeffY_embedX_mul, hs']
          exact ⟨s' * coeffY u j, by ring⟩
        rcases gauss_poly2 hp hdiv with hdv | hdw
        · exact absurd hdv (hv_prim p hp)
        · rcases poly2_div_by_uPoly p hp.1 w' hdw with ⟨w'', hw''⟩
          have hcancel : pMul (embedX s') u = pMul v w'' := by
            apply pMul_left_cancel (a := embedX p) (fun h0 => hp.1 (embedX_eq_zero h0))
            calc pMul (embedX p) (pMul (embedX s') u)
                = pMul (embedX (p * s')) u := by rw [← embedX_mul, pMul_assoc]
              _ = pMul (embedX s) u := by rw [← hs']
              _ = pMul v w' := hsw_eq
              _ = pMul v (pMul (embedX p) w'') := by rw [hw'']
              _ = pMul (embedX p) (pMul v w'') := by change v * (embedX p * w'') = embedX p * (v * w''); ring
          exact ih (uDeg s') (by have := hp.2.1; omega) s' w'' hs'ne le_rfl hcancel
  suffices hgen : ∀ d : ℕ, ∀ (u v : Poly2 K) (j₀ : ℕ),
      coeffY v j₀ ≠ 0 → uDeg (coeffY v j₀) ≤ d →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (c : Fin m → Poly2 K),
        pAdd (pPow u m)
          (pSum m fun j => pMul (c j) (pMul (pPow u j.1) (pPow v (m - j.1)))) = pZero →
        ∃ w : Poly2 K, u = pMul v w by
    intro u v hv m hm c heq
    have hex : ∃ j₀, coeffY v j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (poly2_ext fun i j => by
        have := congrArg (fun p : UPoly K => p.c i) (hall j); exact this)
    rcases hex with ⟨j₀, hj₀⟩
    exact hgen (uDeg (coeffY v j₀)) u v j₀ hj₀ le_rfl m hm c heq
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u v j₀ hj₀ hdeg m hm c heq
    have hv : v ≠ pZero := fun h0 => hj₀ (uPoly_ext fun _ => by rw [h0]; rfl)
    by_cases hv_prim : ∀ p : UPoly K, uIrred p → ¬ ∀ j, p ∣ coeffY v j
    · exact hprim u v hv hv_prim m hm c heq
    · push Not at hv_prim
      rcases hv_prim with ⟨p, hp, hpv⟩
      rcases poly2_div_by_uPoly p hp.1 v hpv with ⟨v', hv'⟩
      have hpu_m : ∀ j, p ∣ coeffY (pPow u m) j := by
        intro j
        have hsum_dvd : p ∣ coeffY (pSum m fun k => pMul (c k) (pMul (pPow u k.1) (pPow v (m - k.1)))) j := by
          have hsum_eq : ∀ (k : ℕ) (F : Fin k → Poly2 K),
              (∀ t, p ∣ coeffY (F t) j) → p ∣ coeffY (pSum k F) j := by
            intro k F hF
            induction k with
            | zero => exact ⟨0, by rw [mul_zero]; exact uPoly_ext fun _ => rfl⟩
            | succ k ihk =>
              have h1 := ihk (fun i => F i.castSucc) (fun i => hF i.castSucc)
              have h2 := hF (Fin.last k)
              have hadd : coeffY (pAdd (pSum k (fun i => F i.castSucc)) (F (Fin.last k))) j =
                  coeffY (pSum k (fun i => F i.castSucc)) j + coeffY (F (Fin.last k)) j :=
                uPoly_ext fun _ => rfl
              change p ∣ coeffY (pAdd (pSum k (fun i => F i.castSucc)) (F (Fin.last k))) j
              rw [hadd]
              exact dvd_add h1 h2
          apply hsum_eq; intro k
          have hpow : pPow v (m - k.1) = pMul (embedX p) (pMul v' (pPow v (m - k.1 - 1))) := by
            have h1 : m - k.1 = (m - k.1 - 1) + 1 := by omega
            conv_lhs => rw [h1]
            change pMul (pPow v (m - k.1 - 1)) v = _
            calc pMul (pPow v (m - k.1 - 1)) v
                = pMul (pPow v (m - k.1 - 1)) (pMul (embedX p) v') := by rw [hv']
              _ = pMul (embedX p) (pMul v' (pPow v (m - k.1 - 1))) := by
                  change pPow v (m - k.1 - 1) * (embedX p * v') = embedX p * (v' * pPow v (m - k.1 - 1)); ring
          rw [hpow]
          have hre : pMul (c k) (pMul (pPow u k.1) (pMul (embedX p) (pMul v' (pPow v (m - k.1 - 1))))) =
              pMul (embedX p) (pMul (c k) (pMul (pPow u k.1) (pMul v' (pPow v (m - k.1 - 1))))) := by
            change c k * (pPow u k.1 * (embedX p * (v' * pPow v (m - k.1 - 1)))) =
              embedX p * (c k * (pPow u k.1 * (v' * pPow v (m - k.1 - 1)))); ring
          rw [hre, coeffY_embedX_mul]
          exact dvd_mul_right p _
        rcases hsum_dvd with ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        have h0 : coeffY (pPow u m) j +
            coeffY (pSum m fun k => pMul (c k) (pMul (pPow u k.1) (pPow v (m - k.1)))) j = 0 :=
          congrArg (fun f => coeffY f j) heq
        calc coeffY (pPow u m) j
            = (coeffY (pPow u m) j + coeffY (pSum m fun k => pMul (c k) (pMul (pPow u k.1) (pPow v (m - k.1)))) j) -
              coeffY (pSum m fun k => pMul (c k) (pMul (pPow u k.1) (pPow v (m - k.1)))) j := by ring
          _ = 0 - p * q := by rw [h0, hq]
          _ = p * -q := by ring
      have hpu : ∀ j, p ∣ coeffY u j := gauss_poly2_pow hp m hm hpu_m
      rcases poly2_div_by_uPoly p hp.1 u hpu with ⟨u', hu'⟩
      have hpm_ne : pPow (embedX p) m ≠ pZero :=
        poly2_pow_ne_zero (fun h0 => hp.1 (embedX_eq_zero h0)) m
      have heq' : pAdd (pPow u' m)
          (pSum m fun k => pMul (c k) (pMul (pPow u' k.1) (pPow v' (m - k.1)))) = pZero := by
        apply pMul_left_cancel hpm_ne
        rw [pMul_zero, pMul_add]
        have h1 : pMul (pPow (embedX p) m) (pPow u' m) = pPow u m := by
          rw [pPow_eq_pow, pPow_eq_pow, pPow_eq_pow, hu']
          change (embedX p) ^ m * u' ^ m = (embedX p * u') ^ m; rw [mul_pow]
        have h2 : pMul (pPow (embedX p) m)
            (pSum m fun k => pMul (c k) (pMul (pPow u' k.1) (pPow v' (m - k.1)))) =
            pSum m fun k => pMul (c k) (pMul (pPow u k.1) (pPow v (m - k.1))) := by
          rw [pSum_eq_sum, pSum_eq_sum]
          change (pPow (embedX p) m) * ∑ k : Fin m, _ = _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          simp only [pPow_eq_pow]
          have hsplit : (embedX p) ^ m = (embedX p) ^ k.1 * (embedX p) ^ (m - k.1) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.2)]
          rw [hsplit, hu', hv']
          change (embedX p ^ k.1 * embedX p ^ (m - k.1)) * (c k * (u' ^ k.1 * v' ^ (m - k.1))) =
            c k * ((embedX p * u') ^ k.1 * (embedX p * v') ^ (m - k.1))
          rw [mul_pow, mul_pow]; ring
        rw [h1, h2, heq]
      have hv'j₀ : coeffY v' j₀ ≠ 0 := by
        intro h0
        have := coeffY_embedX_mul p v' j₀
        rw [← hv', h0, mul_zero] at this
        exact hj₀ this
      have hdm : uDeg (coeffY v j₀) = uDeg p + uDeg (coeffY v' j₀) := by
        rw [hv', coeffY_embedX_mul]
        exact uDeg_mul hp.1 hv'j₀
      rcases ih (uDeg (coeffY v' j₀)) (by have := hp.2.1; omega) u' v' j₀ hv'j₀ le_rfl m hm c heq' with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hu', hv', hw, pMul_assoc]

/-- Normality of the d-th Veronese surface cone coordinate ring `A_d = K[x,y]^(d)`. -/
private lemma veronese_integrally_closed {K : Type*} [Field K] (d : ℕ) (_hd : 2 ≤ d) :
    IsIntegrallyClosedVeronese K d := by
  intro u v hv m hm c heq
  rcases poly2_integrally_closed u.val v.val hv m hm (fun j => (c j).val) heq with ⟨w, hw⟩
  have hw_homog : IsHomogMod d 0 w := by
    intro i₀ j₀ hw0
    by_contra hne
    set r := (i₀ + j₀) % d
    have hr0 : r ≠ 0 := by intro h; exact hne (by simpa [r] using h)
    let wr : Poly2 K := {
      coeff := fun i j => if (i + j) % d = r then w.coeff i j else 0
      exists_deg := by
        rcases w.exists_deg with ⟨N, hN⟩
        exact ⟨N, fun i j hij => by split_ifs; exact hN i j hij; rfl⟩
    }
    have hwr_ne : wr ≠ pZero := fun h0 => hw0 (by
      have := congrArg (fun f : Poly2 K => f.coeff i₀ j₀) h0
      simpa [wr, r, pZero] using this)
    have hmul0 : pMul v.val wr = pZero := by
      apply poly2_ext; intro i j
      by_cases hmod : (i + j) % d = r
      · have hu0 : u.val.coeff i j = 0 := by
          by_contra huc
          have := u.homog i j huc
          rw [Nat.zero_mod] at this
          exact hr0 (by omega)
        have hvw : (pMul v.val w).coeff i j = 0 := by rw [← hw]; exact hu0
        change (pMul v.val wr).coeff i j = 0
        rw [← hvw]
        change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            v.val.coeff a b * (if (i - a + (j - b)) % d = r then w.coeff (i - a) (j - b) else 0) =
          ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            v.val.coeff a b * w.coeff (i - a) (j - b)
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        rw [Finset.mem_range] at ha hb
        by_cases hva : v.val.coeff a b = 0
        · simp [hva]
        · have hvmod : (a + b) % d = 0 := by simpa using v.homog a b hva
          have hsum : i + j = (a + b) + (i - a + (j - b)) := by omega
          have hsub : (i - a + (j - b)) % d = r := by
            have := congrArg (· % d) hsum
            rw [hmod, Nat.add_mod, hvmod, zero_add, Nat.mod_mod] at this
            exact this.symm
          rw [if_pos hsub]
      · change ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            v.val.coeff a b * (if (i - a + (j - b)) % d = r then w.coeff (i - a) (j - b) else 0) = 0
        apply Finset.sum_eq_zero; intro a ha
        apply Finset.sum_eq_zero; intro b hb
        rw [Finset.mem_range] at ha hb
        by_cases hva : v.val.coeff a b = 0
        · simp [hva]
        · have hvmod : (a + b) % d = 0 := by simpa using v.homog a b hva
          have hsum : i + j = (a + b) + (i - a + (j - b)) := by omega
          split_ifs with hsub
          · exfalso; apply hmod
            rw [hsum, Nat.add_mod, hvmod, hsub, zero_add, Nat.mod_mod]
          · simp
    rcases pMul_eq_zero hmul0 with h1 | h2
    · exact hv h1
    · exact hwr_ne h2
  exact ⟨⟨w, hw_homog⟩, hw⟩


private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2


private lemma mod_eq_sub_of_add_mod_zero (d r n : ℕ) (hr1 : 1 ≤ r) (hr2 : r < d)
    (h : (n + r) % d = 0) : n % d = (d - r) % d := by
  have hlt : n % d < d := Nat.mod_lt n (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr2] at h
  have hsum : n % d + r = d := by
    by_cases hlt2 : n % d + r < d
    · rw [Nat.mod_eq_of_lt hlt2] at h; omega
    · have hsub : (n % d + r) % d = n % d + r - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  rw [Nat.mod_eq_of_lt (by omega : d - r < d)]
  omega

private lemma mod_zero_of_add_one_mod_one (d n : ℕ) (hd : 2 ≤ d)
    (h : (n + 1) % d = 1) : n % d = 0 := by
  have hlt : n % d < d := Nat.mod_lt n (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at h
  by_cases hlt2 : n % d + 1 < d
  · rw [Nat.mod_eq_of_lt hlt2] at h; omega
  · have heq : n % d + 1 = d := by omega
    rw [heq, Nat.mod_self] at h; omega

private lemma mod_sub_one_of_add_one_mod_zero (d n : ℕ) (hd : 2 ≤ d)
    (h : (n + 1) % d = 0) : n % d = d - 1 := by
  have hlt : n % d < d := Nat.mod_lt n (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at h
  by_cases hlt2 : n % d + 1 < d
  · rw [Nat.mod_eq_of_lt hlt2] at h; omega
  · omega

/-! ## Section 4: Generic Rank 1 and Reflexivity of `M_{d, r}` -/

private lemma pMonom_ne_zero {K : Type*} [Field K] (a b : ℕ) :
    (pMonom a b (1 : K)) ≠ pZero := fun h => by
  have h0 := congrArg (fun f : Poly2 K => f.coeff a b) h
  change (if a = a ∧ b = b then (1 : K) else 0) = 0 at h0
  simp at h0

private lemma isHomogMod_monom {K : Type*} [Field K] (d a b : ℕ) (c : K) :
    IsHomogMod d (a + b) (pMonom a b c) := by
  intro i j h
  have hij : i = a ∧ j = b := by
    by_contra hc
    exact h (by change (if i = a ∧ j = b then c else 0) = 0; simp [hc])
  rw [hij.1, hij.2]

private lemma isHomogMod_of_mod_eq {K : Type*} [Field K] {d r₁ r₂ : ℕ} {f : Poly2 K}
    (hmod : r₁ % d = r₂ % d) (hf : IsHomogMod d r₁ f) : IsHomogMod d r₂ f := by
  intro i j hij; rw [← hmod]; exact hf i j hij

private lemma veroneseMod_ext {K : Type*} [Field K] {d r : ℕ} {x y : VeroneseMod K d r}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private lemma vModHom_ext {K : Type*} [Field K] {d r₁ r₂ : ℕ} {φ ψ : VModHom K d r₁ r₂}
    (h : ∀ m, (φ.toFun m).val = (ψ.toFun m).val) : φ = ψ := by
  cases φ; cases ψ; congr; funext m; exact veroneseMod_ext (h m)

private lemma vModDoubleDual_ext {K : Type*} [Field K] {d r : ℕ} {Φ Ψ : VModDoubleDual K d r}
    (h : ∀ φ, (Φ.toFun φ).val = (Ψ.toFun φ).val) : Φ = Ψ := by
  cases Φ; cases Ψ; congr; funext φ; exact veroneseMod_ext (h φ)

private lemma veronese_rank_one {K : Type*} [Field K] (d r : ℕ) (_hd : 2 ≤ d)
    (_hr1 : 1 ≤ r) (hr2 : r < d) : HasGenericRankOne K d r := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨pMonom r 0 1, isHomogMod_of_mod_eq (by rw [add_zero]) (isHomogMod_monom d r 0 1)⟩,
      pMonom_ne_zero r 0⟩
  · intro a f h; exact pMul_eq_zero h
  · intro f g
    by_cases hf : f.val = pZero
    · refine ⟨⟨pOne, isHomogMod_of_mod_eq rfl (isHomogMod_monom d 0 0 1)⟩,
        ⟨pZero, isHomogMod_zero d 0⟩, Or.inl (pMonom_ne_zero 0 0), ?_⟩
      rw [hf, pMul_zero, pZero_mul, pAdd_zero]
    · let xdr : Poly2 K := pMonom (d - r) 0 1
      have hxdr_homog : IsHomogMod d (d - r) xdr :=
        isHomogMod_of_mod_eq (by rw [add_zero]) (isHomogMod_monom d (d - r) 0 1)
      have hmod0 : (r + (d - r)) % d = 0 % d := by
        rw [Nat.add_sub_of_le (le_of_lt hr2), Nat.mod_self, Nat.zero_mod]
      let a : VeroneseRing K d := ⟨pMul g.val xdr,
        isHomogMod_of_mod_eq hmod0 (isHomogMod_mul g.homog hxdr_homog)⟩
      let b : VeroneseRing K d := ⟨pNeg (pMul f.val xdr),
        isHomogMod_neg (isHomogMod_of_mod_eq hmod0 (isHomogMod_mul f.homog hxdr_homog))⟩
      refine ⟨a, b, Or.inr ?_, ?_⟩
      · intro hb0
        have hfx : pMul f.val xdr = pZero := by
          have : -(f.val * xdr) = 0 := hb0
          calc f.val * xdr = -(-(f.val * xdr)) := by ring
            _ = -0 := by rw [this]
            _ = 0 := by ring
        rcases pMul_eq_zero hfx with h1 | h2
        · exact hf h1
        · exact pMonom_ne_zero (d - r) 0 h2
      · change (g.val * xdr) * f.val + (-(f.val * xdr)) * g.val = 0
        ring

private def mulHom {K : Type*} [Field K] {d r : ℕ} (hr : r ≤ d)
    (g : VeroneseMod K d (d - r)) : VModHom K d r 0 where
  toFun f := ⟨pMul f.val g.val,
    isHomogMod_of_mod_eq (by rw [Nat.add_sub_of_le hr, Nat.mod_self, Nat.zero_mod])
      (isHomogMod_mul f.homog g.homog)⟩
  map_add x y z hz := by
    change pMul z.val g.val = pAdd (pMul x.val g.val) (pMul y.val g.val)
    rw [hz, pAdd_mul]
  map_smul a x z hz := by
    change pMul z.val g.val = pMul a.val (pMul x.val g.val)
    rw [hz, pMul_assoc]

private lemma vModHom_char {K : Type*} [Field K] {d r : ℕ} (_hd : 2 ≤ d)
    (hr1 : 1 ≤ r) (hr2 : r < d) (φ : VModHom K d r 0) :
    ∃ g : VeroneseMod K d (d - r), φ = mulHom (le_of_lt hr2) g := by
  let xr : VeroneseMod K d r := ⟨pMonom r 0 1,
    isHomogMod_of_mod_eq (by rw [add_zero]) (isHomogMod_monom d r 0 1)⟩
  let yr : VeroneseMod K d r := ⟨pMonom 0 r 1,
    isHomogMod_of_mod_eq (by rw [zero_add]) (isHomogMod_monom d 0 r 1)⟩
  let yd : VeroneseRing K d := ⟨pMonom 0 d 1,
    isHomogMod_of_mod_eq (by rw [zero_add, Nat.mod_self, Nat.zero_mod]) (isHomogMod_monom d 0 d 1)⟩
  let xrydr : VeroneseRing K d := ⟨pMonom r (d - r) 1,
    isHomogMod_of_mod_eq (by rw [Nat.add_sub_of_le (le_of_lt hr2), Nat.mod_self, Nat.zero_mod])
      (isHomogMod_monom d r (d - r) 1)⟩
  let z : VeroneseMod K d r := ⟨pMonom r d 1,
    isHomogMod_of_mod_eq (by rw [Nat.add_mod_right]) (isHomogMod_monom d r d 1)⟩
  have hz1 : z.val = pMul yd.val xr.val := by
    change pMonom r d 1 = pMul (pMonom 0 d 1) (pMonom r 0 1)
    rw [pMonom_mul_pMonom, zero_add, add_zero, one_mul]
  have hz2 : z.val = pMul xrydr.val yr.val := by
    change pMonom r d 1 = pMul (pMonom r (d - r) 1) (pMonom 0 r 1)
    rw [pMonom_mul_pMonom, add_zero, Nat.sub_add_cancel (le_of_lt hr2), one_mul]
  have hrel : pMul yd.val (φ.toFun xr).val = pMul xrydr.val (φ.toFun yr).val := by
    rw [← φ.map_smul yd xr z hz1, ← φ.map_smul xrydr yr z hz2]
  have hrel2 : pMul (pMonom 0 r 1) (φ.toFun xr).val = pMul (pMonom r 0 1) (φ.toFun yr).val := by
    apply pMul_left_cancel (a := pMonom 0 (d - r) 1) (pMonom_ne_zero 0 (d - r))
    have h1 : pMul (pMonom 0 (d - r) 1) (pMonom 0 r 1) = yd.val := by
      rw [pMonom_mul_pMonom, zero_add, Nat.sub_add_cancel (le_of_lt hr2), one_mul]
    have h2 : pMul (pMonom 0 (d - r) 1) (pMonom r 0 1) = xrydr.val := by
      rw [pMonom_mul_pMonom, zero_add, add_zero, one_mul]
    rw [← pMul_assoc, ← pMul_assoc, h1, h2, hrel]
  have ha_zero : ∀ i j, i < r → (φ.toFun xr).val.coeff i j = 0 := by
    intro i j hi
    have hcoeff := congrArg (fun f : Poly2 K => f.coeff i (j + r)) hrel2
    rw [pMul_monom_coeff, pMul_monom_coeff] at hcoeff
    have hpos : 0 ≤ i ∧ r ≤ j + r := by omega
    have hneg : ¬ (r ≤ i ∧ 0 ≤ j + r) := by omega
    rw [if_pos hpos, if_neg hneg, one_mul, Nat.sub_zero, Nat.add_sub_cancel] at hcoeff
    exact hcoeff
  let gVal : Poly2 K := {
    coeff := fun i j => (φ.toFun xr).val.coeff (i + r) j
    exists_deg := by
      rcases (φ.toFun xr).val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => hN (i + r) j (by omega)⟩
  }
  have hg_homog : IsHomogMod d (d - r) gVal := by
    intro i j hg0
    have ha0 := (φ.toFun xr).homog (i + r) j hg0
    rw [Nat.zero_mod] at ha0
    have h1 : (i + j + r) % d = 0 := by simpa [add_assoc, add_comm, add_left_comm] using ha0
    exact mod_eq_sub_of_add_mod_zero d r (i + j) hr1 hr2 h1
  let g : VeroneseMod K d (d - r) := ⟨gVal, hg_homog⟩
  have hmul_xr : pMul xr.val g.val = (φ.toFun xr).val := by
    apply poly2_ext; intro i j
    change (pMul (pMonom r 0 1) gVal).coeff i j = (φ.toFun xr).val.coeff i j
    rw [pMul_monom_coeff]
    by_cases hi : r ≤ i
    · rw [if_pos ⟨hi, Nat.zero_le j⟩, one_mul, Nat.sub_zero]
      change (φ.toFun xr).val.coeff (i - r + r) j = _
      rw [Nat.sub_add_cancel hi]
    · rw [if_neg (by omega)]
      exact (ha_zero i j (by omega)).symm
  refine ⟨g, vModHom_ext fun f => ?_⟩
  let xd : VeroneseRing K d := ⟨pMonom d 0 1,
    isHomogMod_of_mod_eq (by rw [add_zero, Nat.mod_self, Nat.zero_mod]) (isHomogMod_monom d d 0 1)⟩
  have hmod0 : (r + (d - r)) % d = 0 % d := by
    rw [Nat.add_sub_of_le (le_of_lt hr2), Nat.mod_self, Nat.zero_mod]
  let fxdr : VeroneseRing K d := ⟨pMul f.val (pMonom (d - r) 0 1),
    isHomogMod_of_mod_eq hmod0 (isHomogMod_mul f.homog
      (isHomogMod_of_mod_eq (by rw [add_zero]) (isHomogMod_monom d (d - r) 0 1)))⟩
  let w : VeroneseMod K d r := ⟨pMul xd.val f.val,
    isHomogMod_of_mod_eq (by rw [zero_add]) (isHomogMod_mul xd.homog f.homog)⟩
  have hw2 : w.val = pMul fxdr.val xr.val := by
    change pMul (pMonom d 0 1) f.val = pMul (pMul f.val (pMonom (d - r) 0 1)) (pMonom r 0 1)
    rw [pMul_assoc, pMonom_mul_pMonom, Nat.sub_add_cancel (le_of_lt hr2), add_zero, one_mul, pMul_comm]
  apply pMul_left_cancel (a := xd.val) (pMonom_ne_zero d 0)
  rw [← φ.map_smul xd f w rfl, φ.map_smul fxdr xr w hw2, ← hmul_xr]
  change (f.val * pMonom (d - r) 0 1) * (pMonom r 0 1 * g.val) =
    pMonom d 0 1 * (f.val * g.val)
  have hd_split : pMonom (d - r) 0 (1 : K) * pMonom r 0 1 = pMonom d 0 1 := by
    change pMul (pMonom (d - r) 0 1) (pMonom r 0 1) = pMonom d 0 1
    rw [pMonom_mul_pMonom, Nat.sub_add_cancel (le_of_lt hr2), add_zero, one_mul]
  calc (f.val * pMonom (d - r) 0 1) * (pMonom r 0 1 * g.val)
      = (pMonom (d - r) 0 1 * pMonom r 0 1) * (f.val * g.val) := by ring
    _ = pMonom d 0 1 * (f.val * g.val) := by rw [hd_split]

private lemma veronese_reflexive {K : Type*} [Field K] (d r : ℕ) (hd : 2 ≤ d)
    (hr1 : 1 ≤ r) (hr2 : r < d) : IsReflexiveVeroneseMod K d r := by
  constructor
  · intro m₁ m₂ h
    let g0 : VeroneseMod K d (d - r) := ⟨pMonom (d - r) 0 1,
      isHomogMod_of_mod_eq (by rw [add_zero]) (isHomogMod_monom d (d - r) 0 1)⟩
    have hval := congrArg (fun Φ : VModDoubleDual K d r => (Φ.toFun (mulHom (le_of_lt hr2) g0)).val) h
    change pMul m₁.val (pMonom (d - r) 0 1) = pMul m₂.val (pMonom (d - r) 0 1) at hval
    rw [pMul_comm m₁.val, pMul_comm m₂.val] at hval
    exact veroneseMod_ext (pMul_left_cancel (pMonom_ne_zero (d - r) 0) hval)
  · intro Φ
    let ψ : VModHom K d (d - r) 0 := {
      toFun := fun g => Φ.toFun (mulHom (le_of_lt hr2) g)
      map_add := fun x y z hz => Φ.map_add (mulHom (le_of_lt hr2) x) (mulHom (le_of_lt hr2) y)
        (mulHom (le_of_lt hr2) z) (fun m => by
          change pMul m.val z.val = pAdd (pMul m.val x.val) (pMul m.val y.val)
          rw [hz, pMul_add])
      map_smul := fun a x z hz => Φ.map_smul a (mulHom (le_of_lt hr2) x) (mulHom (le_of_lt hr2) z)
        (fun m => by
          change pMul m.val z.val = pMul a.val (pMul m.val x.val)
          rw [hz]; change m.val * (a.val * x.val) = a.val * (m.val * x.val); ring)
    }
    rcases vModHom_char hd (show 1 ≤ d - r by omega) (show d - r < d by omega) ψ with ⟨m', hm'⟩
    have hddr : d - (d - r) = r := by omega
    let m : VeroneseMod K d r := ⟨m'.val, isHomogMod_of_mod_eq (by rw [hddr]) m'.homog⟩
    refine ⟨m, vModDoubleDual_ext fun φ => ?_⟩
    rcases vModHom_char hd hr1 hr2 φ with ⟨g, rfl⟩
    have hg := congrArg (fun χ : VModHom K d (d - r) 0 => (χ.toFun g).val) hm'
    change (Φ.toFun (mulHom (le_of_lt hr2) g)).val = pMul g.val m'.val at hg
    change pMul m.val g.val = (Φ.toFun (mulHom (le_of_lt hr2) g)).val
    rw [hg, pMul_comm]

/-! ## Section 5: Degree-0 Fiber Dimension (`HasFiberDim K d (d - 1) d`) -/

private lemma veronese_fiber_dim {K : Type*} [Field K] (d : ℕ) (hd : 2 ≤ d) :
    HasFiberDim K d (d - 1) d := by
  let π : VeroneseMod K d (d - 1) → (Fin d → K) :=
    fun m t => m.val.coeff t.1 (d - 1 - t.1)
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro x y z hz t; simp only [π, hz]; rfl
  · intro c x z hz t; simp only [π, hz]; rfl
  · intro v
    let f : Poly2 K := {
      coeff := fun i j => if h : i + j = d - 1 then v ⟨i, by omega⟩ else 0
      exists_deg := ⟨d - 1, fun i j hij => dif_neg (by omega)⟩
    }
    have hf : IsHomogMod d (d - 1) f := by
      intro i j h0
      by_cases h : i + j = d - 1
      · rw [h]
      · exact absurd (dif_neg h) h0
    refine ⟨⟨f, hf⟩, funext fun t => ?_⟩
    dsimp [π, f]
    rw [if_pos (by omega)]
  · intro m
    constructor
    · intro hzero
      have hge : ∀ i j, m.val.coeff i j ≠ 0 → 2 * d - 1 ≤ i + j := by
        intro i j hij
        have hmod := m.homog i j hij
        have hmod1 : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1] at hmod
        have hne : i + j ≠ d - 1 := by
          intro heq
          have hi : i < d := by omega
          have hj : j = d - 1 - i := by omega
          have := hzero ⟨i, hi⟩
          dsimp [π] at this
          rw [← hj] at this
          exact hij this
        have hq := Nat.div_add_mod (i + j) d
        rw [hmod] at hq
        by_cases h0 : (i + j) / d = 0
        · rw [h0, mul_zero, zero_add] at hq
          exact absurd hq.symm hne
        · have hmul : d ≤ d * ((i + j) / d) := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero h0)
          omega
      let f₁Val : Poly2 K := {
        coeff := fun i j => m.val.coeff (i + d) j
        exists_deg := by
          rcases m.val.exists_deg with ⟨N, hN⟩
          exact ⟨N, fun i j hij => hN (i + d) j (by omega)⟩
      }
      let f₂Val : Poly2 K := {
        coeff := fun i j => if i < d then m.val.coeff i (j + d) else 0
        exists_deg := by
          rcases m.val.exists_deg with ⟨N, hN⟩
          exact ⟨N, fun i j hij => by split_ifs; exact hN i (j + d) (by omega); rfl⟩
      }
      have hf₁ : IsHomogMod d (d - 1) f₁Val := by
        intro i j h0
        have := m.homog (i + d) j h0
        have h1 : (i + d + j) % d = (i + j) % d := by
          rw [show i + d + j = (i + j) + d by omega, Nat.add_mod_right]
        rw [← h1]; exact this
      have hf₂ : IsHomogMod d (d - 1) f₂Val := by
        intro i j h0
        by_cases hi : i < d
        · have h0' : m.val.coeff i (j + d) ≠ 0 := by simpa [f₂Val, hi] using h0
          have := m.homog i (j + d) h0'
          have h1 : (i + (j + d)) % d = (i + j) % d := by
            rw [← add_assoc, Nat.add_mod_right]
          rw [← h1]; exact this
        · exact absurd (by simp [f₂Val, hi]) h0
      let a₀ : VeroneseRing K d := ⟨pMonom d 0 1,
        isHomogMod_of_mod_eq (by rw [add_zero, Nat.mod_self, Nat.zero_mod]) (isHomogMod_monom d d 0 1)⟩
      let a₁ : VeroneseRing K d := ⟨pMonom 0 d 1,
        isHomogMod_of_mod_eq (by rw [zero_add, Nat.mod_self, Nat.zero_mod]) (isHomogMod_monom d 0 d 1)⟩
      refine ⟨2, ![a₀, a₁], ![⟨f₁Val, hf₁⟩, ⟨f₂Val, hf₂⟩], ?_, ?_⟩
      · intro t
        revert t; refine fin2_cases ?_ ?_
        · change (if (0 : ℕ) = d ∧ (0 : ℕ) = 0 then (1 : K) else 0) = 0; simp [show (0 : ℕ) ≠ d by omega]
        · change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = d then (1 : K) else 0) = 0; simp [show (0 : ℕ) ≠ d by omega]
      · apply poly2_ext; intro i j
        change m.val.coeff i j =
          (pAdd (pAdd pZero (pMul (pMonom d 0 1) f₁Val)) (pMul (pMonom 0 d 1) f₂Val)).coeff i j
        rw [pZero_add]
        change m.val.coeff i j =
          (pMul (pMonom d 0 1) f₁Val).coeff i j + (pMul (pMonom 0 d 1) f₂Val).coeff i j
        rw [pMul_monom_coeff, pMul_monom_coeff]
        by_cases hi : d ≤ i
        · rw [if_pos ⟨hi, Nat.zero_le j⟩, one_mul, Nat.sub_zero]
          have h2 : (if 0 ≤ i ∧ d ≤ j then (1 : K) * f₂Val.coeff (i - 0) (j - d) else 0) = 0 := by
            split_ifs
            · simp [f₂Val, show ¬ i < d by omega]
            · rfl
          rw [h2, add_zero]
          change m.val.coeff i j = m.val.coeff (i - d + d) j
          rw [Nat.sub_add_cancel hi]
        · rw [if_neg (by omega), zero_add]
          by_cases hj : d ≤ j
          · rw [if_pos ⟨Nat.zero_le i, hj⟩, one_mul, Nat.sub_zero]
            dsimp [f₂Val]; rw [if_pos (by omega), Nat.sub_add_cancel hj]
          · rw [if_neg (by omega)]
            by_contra hne
            have := hge i j hne
            omega
    · rintro ⟨k, a, f, ha, hm⟩ t
      have hterm : ∀ (u : VeroneseRing K d) (v : VeroneseMod K d (d - 1)),
          inMaxIdeal u → (pMul u.val v.val).coeff t.1 (d - 1 - t.1) = 0 := by
        intro u v hu
        change ∑ p ∈ Finset.range (t.1 + 1), ∑ q ∈ Finset.range (d - 1 - t.1 + 1),
            u.val.coeff p q * v.val.coeff (t.1 - p) (d - 1 - t.1 - q) = 0
        apply Finset.sum_eq_zero; intro p hp
        apply Finset.sum_eq_zero; intro q hq
        rw [Finset.mem_range] at hp hq
        by_cases hu0 : u.val.coeff p q = 0
        · simp [hu0]
        · exfalso
          have hmod := u.homog p q hu0
          rw [Nat.zero_mod] at hmod
          have hne0 : p + q ≠ 0 := by
            intro h0
            have hp0 : p = 0 := by omega
            have hq0 : q = 0 := by omega
            subst hp0; subst hq0
            exact hu0 hu
          have hlt : p + q < d := by omega
          rw [Nat.mod_eq_of_lt hlt] at hmod
          exact hne0 hmod
      have hsum : ∀ (n : ℕ) (a : Fin n → VeroneseRing K d) (f : Fin n → VeroneseMod K d (d - 1)),
          (∀ s, inMaxIdeal (a s)) →
          (pSum n (fun s => pMul (a s).val (f s).val)).coeff t.1 (d - 1 - t.1) = 0 := by
        intro n a f ha
        induction n with
        | zero => rfl
        | succ n ih =>
          change (pSum n (fun s => pMul (a s.castSucc).val (f s.castSucc).val)).coeff t.1 (d - 1 - t.1) +
            (pMul (a (Fin.last n)).val (f (Fin.last n)).val).coeff t.1 (d - 1 - t.1) = 0
          rw [ih (fun s => a s.castSucc) (fun s => f s.castSucc) (fun s => ha s.castSucc),
            hterm (a (Fin.last n)) (f (Fin.last n)) (ha (Fin.last n)), add_zero]
      dsimp [π]
      rw [hm]
      exact hsum k a f ha

/-! ## Section 6: Minimal Free Resolutions (`M_{2,1}`, `M_{3,2}`, `M_{3,1}`) & Multiplicity Bound -/

private lemma isHomogMod_pX {K : Type*} [Field K] (d : ℕ) : IsHomogMod d 1 (pX : Poly2 K) :=
  isHomogMod_monom d 1 0 1

private lemma isHomogMod_pY {K : Type*} [Field K] (d : ℕ) : IsHomogMod d 1 (pY : Poly2 K) :=
  isHomogMod_of_mod_eq (by rw [zero_add]) (isHomogMod_monom d 0 1 1)

/-- Kernel and surjectivity of `eps1 : A_d^2 -> M_{d,1}`, `(a, b) |-> a*x + b*y`. -/
private lemma eps1_surj {K : Type*} [Field K] (d : ℕ) (hd : 2 ≤ d) (m : VeroneseMod K d 1) :
    ∃ a b : VeroneseRing K d, m.val = pAdd (pMul a.val pX) (pMul b.val pY) := by
  have hm00 : m.val.coeff 0 0 = 0 := by
    by_contra h
    have := m.homog 0 0 h
    have h1 : (1 : ℕ) % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, Nat.zero_mod, h1] at this
    omega
  let aVal : Poly2 K := {
    coeff := fun i j => m.val.coeff (i + 1) j
    exists_deg := by
      rcases m.val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => hN (i + 1) j (by omega)⟩
  }
  let bVal : Poly2 K := {
    coeff := fun i j => if i = 0 then m.val.coeff 0 (j + 1) else 0
    exists_deg := by
      rcases m.val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => by split_ifs with hi; exact hN 0 (j + 1) (by omega); rfl⟩
  }
  have ha : IsHomogMod d 0 aVal := by
    intro i j h0
    have := m.homog (i + 1) j h0
    have h1 : (1 : ℕ) % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at this
    rw [Nat.zero_mod]
    have h2 : (i + j + 1) % d = 1 := by simpa [add_assoc, add_comm, add_left_comm] using this
    exact mod_zero_of_add_one_mod_one d (i + j) hd h2
  have hb : IsHomogMod d 0 bVal := by
    intro i j h0
    by_cases hi : i = 0
    · subst hi
      have h0' : m.val.coeff 0 (j + 1) ≠ 0 := by simpa [bVal] using h0
      have := m.homog 0 (j + 1) h0'
      have h1 : (1 : ℕ) % d = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1] at this
      rw [Nat.zero_mod]
      have h2 : (0 + j + 1) % d = 1 := by simpa [add_assoc, add_comm, add_left_comm] using this
      exact mod_zero_of_add_one_mod_one d (0 + j) hd h2
    · exact absurd (by simp [bVal, hi]) h0
  refine ⟨⟨aVal, ha⟩, ⟨bVal, hb⟩, poly2_ext fun i j => ?_⟩
  change m.val.coeff i j = (pMul aVal pX).coeff i j + (pMul bVal pY).coeff i j
  rw [pMul_comm aVal pX, pMul_x_coeff, pMul_comm bVal pY, pMul_y_coeff]
  by_cases hi : 1 ≤ i
  · rw [if_pos hi]
    have h2 : (if 1 ≤ j then bVal.coeff i (j - 1) else 0) = 0 := by
      split_ifs; simp [bVal, show i ≠ 0 by omega]; rfl
    rw [h2, add_zero]
    change m.val.coeff i j = m.val.coeff (i - 1 + 1) j
    rw [Nat.sub_add_cancel hi]
  · have hi0 : i = 0 := by omega
    subst hi0
    rw [if_neg (by omega), zero_add]
    by_cases hj : 1 ≤ j
    · rw [if_pos hj]; simp [bVal, Nat.sub_add_cancel hj]
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [if_neg (by omega)]
      exact hm00

private lemma eps1_ker {K : Type*} [Field K] (d : ℕ) (hd : 2 ≤ d) (a b : VeroneseRing K d) :
    pAdd (pMul a.val pX) (pMul b.val pY) = pZero ↔
      ∃ g : VeroneseMod K d (d - 1), a.val = pMul pY g.val ∧ b.val = pNeg (pMul pX g.val) := by
  constructor
  · intro h0
    have ha_y : ∀ i, a.val.coeff i 0 = 0 := by
      intro i
      have hc := congrArg (fun f : Poly2 K => f.coeff (i + 1) 0) h0
      change (pMul a.val pX).coeff (i + 1) 0 + (pMul b.val pY).coeff (i + 1) 0 = 0 at hc
      rw [pMul_comm a.val pX, pMul_x_coeff, pMul_comm b.val pY, pMul_y_coeff] at hc
      simpa using hc
    let gVal : Poly2 K := {
      coeff := fun i j => a.val.coeff i (j + 1)
      exists_deg := by
        rcases a.val.exists_deg with ⟨N, hN⟩
        exact ⟨N, fun i j hij => hN i (j + 1) (by omega)⟩
    }
    have hg : IsHomogMod d (d - 1) gVal := by
      intro i j hne
      have := a.homog i (j + 1) hne
      rw [Nat.zero_mod] at this
      have h1 : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : (i + j + 1) % d = 0 := by simpa [add_assoc] using this
      exact mod_sub_one_of_add_one_mod_zero d (i + j) hd h2
    have ha_eq : a.val = pMul pY gVal := by
      apply poly2_ext; intro i j
      rw [pMul_y_coeff]
      by_cases hj : 1 ≤ j
      · rw [if_pos hj]; change a.val.coeff i j = a.val.coeff i (j - 1 + 1); rw [Nat.sub_add_cancel hj]
      · have hj0 : j = 0 := by omega
        subst hj0; rw [if_neg (by omega)]; exact ha_y i
    have hb_eq : b.val = pNeg (pMul pX gVal) := by
      apply pMul_left_cancel (a := pY) (pMonom_ne_zero 0 1)
      have ha_eq' : a.val = pY * gVal := ha_eq
      have h1 : pY * b.val + pY * (pX * gVal) = 0 := by
        calc pY * b.val + pY * (pX * gVal) = (pY * gVal) * pX + b.val * pY := by ring
          _ = a.val * pX + b.val * pY := by rw [← ha_eq']
          _ = 0 := h0
      change pY * b.val = pY * -(pX * gVal)
      calc pY * b.val = (pY * b.val + pY * (pX * gVal)) + -(pY * (pX * gVal)) := by ring
        _ = 0 + -(pY * (pX * gVal)) := by rw [h1]
        _ = pY * -(pX * gVal) := by ring
    exact ⟨⟨gVal, hg⟩, ha_eq, hb_eq⟩
  · rintro ⟨g, ha, hb⟩
    rw [ha, hb]
    change (pY * g.val) * pX + (-(pX * g.val)) * pY = 0
    ring

/-- Concrete 2-periodic minimal free resolution of `M_{2,1}` over the quadric cone `A_2`. -/
private lemma mfr_A2_M21 {K : Type*} [Field K] :
    Nonempty (MinimalFreeResolution K 2 1 (fun _ => 2)) := by
  let aug : (Fin 2 → VeroneseRing K 2) → VeroneseMod K 2 1 := fun u =>
    ⟨pAdd (pMul (u 0).val pX) (pMul (u 1).val pY),
      isHomogMod_add
        (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 0).homog (isHomogMod_pX 2)))
        (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 1).homog (isHomogMod_pY 2)))⟩
  let diff0 : (Fin 2 → VeroneseRing K 2) → (Fin 2 → VeroneseRing K 2) := fun u =>
    ![⟨pMul pY (aug u).val,
        isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pY 2) (aug u).homog)⟩,
      ⟨pNeg (pMul pX (aug u).val),
        isHomogMod_neg (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pX 2) (aug u).homog))⟩]
  have haug_add : ∀ u v w, (∀ j, (w j).val = pAdd (u j).val (v j).val) →
      (aug w).val = pAdd (aug u).val (aug v).val := by
    intro u v w hw
    change (w 0).val * pX + (w 1).val * pY = ((u 0).val * pX + (u 1).val * pY) + ((v 0).val * pX + (v 1).val * pY)
    rw [hw 0, hw 1]; change ((u 0).val + (v 0).val) * pX + ((u 1).val + (v 1).val) * pY = _; ring
  have haug_smul : ∀ (a : VeroneseRing K 2) u w, (∀ j, (w j).val = pMul a.val (u j).val) →
      (aug w).val = pMul a.val (aug u).val := by
    intro a u w hw
    change (w 0).val * pX + (w 1).val * pY = a.val * ((u 0).val * pX + (u 1).val * pY)
    rw [hw 0, hw 1]; change (a.val * (u 0).val) * pX + (a.val * (u 1).val) * pY = _; ring
  have haug_surj : ∀ m : VeroneseMod K 2 1, ∃ u, aug u = m := by
    intro m
    rcases eps1_surj 2 le_rfl m with ⟨a, b, hab⟩
    exact ⟨![a, b], veroneseMod_ext hab.symm⟩
  have hexact0 : ∀ u, (aug u).val = pZero ↔ ∃ w, diff0 w = u := by
    intro u
    rw [show (aug u).val = pAdd (pMul (u 0).val pX) (pMul (u 1).val pY) from rfl,
      eps1_ker 2 le_rfl (u 0) (u 1)]
    constructor
    · rintro ⟨g, h0, h1⟩
      rcases haug_surj g with ⟨w, hw⟩
      refine ⟨w, funext fun j => ?_⟩
      revert j; refine fin2_cases ?_ ?_
      · exact veroneseMod_ext (by change pMul pY (aug w).val = (u 0).val; rw [hw, h0])
      · exact veroneseMod_ext (by change pNeg (pMul pX (aug w).val) = (u 1).val; rw [hw, h1])
    · rintro ⟨w, hw⟩
      refine ⟨aug w, ?_, ?_⟩
      · have := congrArg (fun f => (f 0).val) hw; exact this.symm
      · have := congrArg (fun f => (f 1).val) hw; exact this.symm
  have hdiff_ker : ∀ u, (∀ j, (diff0 u j).val = pZero) ↔ (aug u).val = pZero := by
    intro u
    constructor
    · intro h
      have h0 := h 0
      change pMul pY (aug u).val = pZero at h0
      rcases pMul_eq_zero h0 with hy | haug
      · exact absurd hy (pMonom_ne_zero 0 1)
      · exact haug
    · intro h j
      revert j; refine fin2_cases ?_ ?_
      · change pMul pY (aug u).val = pZero; rw [h, pMul_zero]
      · change pNeg (pMul pX (aug u).val) = pZero; rw [h, pMul_zero]; exact poly2_ext fun _ _ => neg_zero
  refine ⟨{
    aug := aug
    aug_add := haug_add
    aug_smul := haug_smul
    aug_surj := haug_surj
    diff := fun _ => diff0
    diff_add := fun _ u v w hw k => by
      have ha := haug_add u v w hw
      revert k; refine fin2_cases ?_ ?_
      · change pMul pY (aug w).val = pAdd (pMul pY (aug u).val) (pMul pY (aug v).val)
        rw [ha, pMul_add]
      · change pNeg (pMul pX (aug w).val) = pAdd (pNeg (pMul pX (aug u).val)) (pNeg (pMul pX (aug v).val))
        rw [ha]; change -(pX * ((aug u).val + (aug v).val)) = -(pX * (aug u).val) + -(pX * (aug v).val); ring
    diff_smul := fun _ a u w hw k => by
      have ha := haug_smul a u w hw
      revert k; refine fin2_cases ?_ ?_
      · change pMul pY (aug w).val = pMul a.val (pMul pY (aug u).val)
        rw [ha]; change pY * (a.val * (aug u).val) = a.val * (pY * (aug u).val); ring
      · change pNeg (pMul pX (aug w).val) = pMul a.val (pNeg (pMul pX (aug u).val))
        rw [ha]; change -(pX * (a.val * (aug u).val)) = a.val * -(pX * (aug u).val); ring
    exact_zero := hexact0
    exact_succ := fun _ u => by rw [hdiff_ker u, hexact0 u]
    minimal := fun _ w j => by
      revert j; refine fin2_cases ?_ ?_
      · change (pMul pY (aug w).val).coeff 0 0 = 0
        rw [pMul_y_coeff]; simp
      · change (pNeg (pMul pX (aug w).val)).coeff 0 0 = 0
        change -(pMul pX (aug w).val).coeff 0 0 = 0
        rw [pMul_x_coeff]; simp
  }⟩

/-- Surjectivity and kernel of `eps2 : A_3^3 -> M_{3,2}`, `(a, b, c) |-> a*x^2 + b*x*y + c*y^2`. -/
private lemma eps2_surj {K : Type*} [Field K] (m : VeroneseMod K 3 2) :
    ∃ a b c : VeroneseRing K 3,
      m.val = pAdd (pAdd (pMul a.val (pMonom 2 0 1)) (pMul b.val (pMonom 1 1 1)))
        (pMul c.val (pMonom 0 2 1)) := by
  have hm_small : ∀ i j, i + j < 2 → m.val.coeff i j = 0 := by
    intro i j hij
    by_contra h
    have := m.homog i j h
    omega
  let aVal : Poly2 K := {
    coeff := fun i j => m.val.coeff (i + 2) j
    exists_deg := by
      rcases m.val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => hN (i + 2) j (by omega)⟩
  }
  let bVal : Poly2 K := {
    coeff := fun i j => if i = 0 then m.val.coeff 1 (j + 1) else 0
    exists_deg := by
      rcases m.val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => by split_ifs with hi; exact hN 1 (j + 1) (by omega); rfl⟩
  }
  let cVal : Poly2 K := {
    coeff := fun i j => if i = 0 then m.val.coeff 0 (j + 2) else 0
    exists_deg := by
      rcases m.val.exists_deg with ⟨N, hN⟩
      exact ⟨N, fun i j hij => by split_ifs with hi; exact hN 0 (j + 2) (by omega); rfl⟩
  }
  have ha : IsHomogMod 3 0 aVal := by
    intro i j h0; have := m.homog (i + 2) j h0; omega
  have hb : IsHomogMod 3 0 bVal := by
    intro i j h0
    by_cases hi : i = 0
    · subst hi; have h0' : m.val.coeff 1 (j + 1) ≠ 0 := by simpa [bVal] using h0
      have := m.homog 1 (j + 1) h0'; omega
    · exact absurd (by simp [bVal, hi]) h0
  have hc : IsHomogMod 3 0 cVal := by
    intro i j h0
    by_cases hi : i = 0
    · subst hi; have h0' : m.val.coeff 0 (j + 2) ≠ 0 := by simpa [cVal] using h0
      have := m.homog 0 (j + 2) h0'; omega
    · exact absurd (by simp [cVal, hi]) h0
  refine ⟨⟨aVal, ha⟩, ⟨bVal, hb⟩, ⟨cVal, hc⟩, poly2_ext fun i j => ?_⟩
  change m.val.coeff i j =
    ((pMul aVal (pMonom 2 0 1)).coeff i j + (pMul bVal (pMonom 1 1 1)).coeff i j) +
      (pMul cVal (pMonom 0 2 1)).coeff i j
  rw [pMul_comm aVal, pMul_monom_coeff, pMul_comm bVal, pMul_monom_coeff, pMul_comm cVal, pMul_monom_coeff]
  by_cases hi2 : 2 ≤ i
  · rw [if_pos ⟨hi2, Nat.zero_le j⟩, one_mul, Nat.sub_zero]
    have hb0 : (if 1 ≤ i ∧ 1 ≤ j then (1 : K) * bVal.coeff (i - 1) (j - 1) else 0) = 0 := by
      split_ifs; simp [bVal, show i - 1 ≠ 0 by omega]; rfl
    have hc0 : (if 0 ≤ i ∧ 2 ≤ j then (1 : K) * cVal.coeff (i - 0) (j - 2) else 0) = 0 := by
      split_ifs
      · simp [cVal, show i ≠ 0 by omega]
      · rfl
    rw [hb0, hc0, add_zero, add_zero]
    change m.val.coeff i j = m.val.coeff (i - 2 + 2) j
    rw [Nat.sub_add_cancel hi2]
  · rw [if_neg (by omega), zero_add]
    by_cases hi1 : i = 1
    · subst hi1
      have hc0 : (if 0 ≤ (1 : ℕ) ∧ 2 ≤ j then (1 : K) * cVal.coeff (1 - 0) (j - 2) else 0) = 0 := by
        split_ifs; simp [cVal]; rfl
      rw [hc0, add_zero]
      by_cases hj1 : 1 ≤ j
      · rw [if_pos ⟨le_rfl, hj1⟩, one_mul]
        dsimp [bVal]; simp [Nat.sub_add_cancel hj1]
      · rw [if_neg (by omega)]; exact hm_small 1 j (by omega)
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [if_neg (by omega), zero_add]
      by_cases hj2 : 2 ≤ j
      · rw [if_pos ⟨le_rfl, hj2⟩, one_mul]
        dsimp [cVal]; simp [Nat.sub_add_cancel hj2]
      · rw [if_neg (by omega)]; exact hm_small 0 j (by omega)

private lemma eps2_ker {K : Type*} [Field K] (a b c : VeroneseRing K 3) :
    pAdd (pAdd (pMul a.val (pMonom 2 0 1)) (pMul b.val (pMonom 1 1 1)))
      (pMul c.val (pMonom 0 2 1)) = pZero ↔
      ∃ g h : VeroneseMod K 3 2,
        a.val = pMul pY g.val ∧
        b.val = pAdd (pNeg (pMul pX g.val)) (pMul pY h.val) ∧
        c.val = pNeg (pMul pX h.val) := by
  have hx2 : pMonom 2 0 (1 : K) = pMul pX pX := by
    change pMonom 2 0 1 = pMul (pMonom 1 0 1) (pMonom 1 0 1)
    rw [pMonom_mul_pMonom, one_mul]
  have hxy : pMonom 1 1 (1 : K) = pMul pX pY := by
    change pMonom 1 1 1 = pMul (pMonom 1 0 1) (pMonom 0 1 1)
    rw [pMonom_mul_pMonom, one_mul]
  have hy2 : pMonom 0 2 (1 : K) = pMul pY pY := by
    change pMonom 0 2 1 = pMul (pMonom 0 1 1) (pMonom 0 1 1)
    rw [pMonom_mul_pMonom, one_mul]
  constructor
  · intro h0
    have ha_y : ∀ i, a.val.coeff i 0 = 0 := by
      intro i
      have hc := congrArg (fun f : Poly2 K => f.coeff (i + 2) 0) h0
      change ((pMul a.val (pMonom 2 0 1)).coeff (i + 2) 0 + (pMul b.val (pMonom 1 1 1)).coeff (i + 2) 0) +
        (pMul c.val (pMonom 0 2 1)).coeff (i + 2) 0 = 0 at hc
      rw [pMul_comm a.val, pMul_monom_coeff, pMul_comm b.val, pMul_monom_coeff,
        pMul_comm c.val, pMul_monom_coeff] at hc
      simpa using hc
    have hc_x : ∀ j, c.val.coeff 0 j = 0 := by
      intro j
      have hc := congrArg (fun f : Poly2 K => f.coeff 0 (j + 2)) h0
      change ((pMul a.val (pMonom 2 0 1)).coeff 0 (j + 2) + (pMul b.val (pMonom 1 1 1)).coeff 0 (j + 2)) +
        (pMul c.val (pMonom 0 2 1)).coeff 0 (j + 2) = 0 at hc
      rw [pMul_comm a.val, pMul_monom_coeff, pMul_comm b.val, pMul_monom_coeff,
        pMul_comm c.val, pMul_monom_coeff] at hc
      simpa using hc
    let gVal : Poly2 K := {
      coeff := fun i j => a.val.coeff i (j + 1)
      exists_deg := by
        rcases a.val.exists_deg with ⟨N, hN⟩
        exact ⟨N, fun i j hij => hN i (j + 1) (by omega)⟩
    }
    let hVal : Poly2 K := {
      coeff := fun i j => -c.val.coeff (i + 1) j
      exists_deg := by
        rcases c.val.exists_deg with ⟨N, hN⟩
        exact ⟨N, fun i j hij => by simp [hN (i + 1) j (by omega)]⟩
    }
    have hg : IsHomogMod 3 2 gVal := by
      intro i j hne; have := a.homog i (j + 1) hne; omega
    have hh : IsHomogMod 3 2 hVal := by
      intro i j hne
      have hne' : c.val.coeff (i + 1) j ≠ 0 := fun hc0 => hne (by simp [hVal, hc0])
      have := c.homog (i + 1) j hne'; omega
    have ha_eq : a.val = pMul pY gVal := by
      apply poly2_ext; intro i j
      rw [pMul_y_coeff]
      by_cases hj : 1 ≤ j
      · rw [if_pos hj]; change a.val.coeff i j = a.val.coeff i (j - 1 + 1); rw [Nat.sub_add_cancel hj]
      · have hj0 : j = 0 := by omega
        subst hj0; rw [if_neg (by omega)]; exact ha_y i
    have hc_eq : c.val = pNeg (pMul pX hVal) := by
      apply poly2_ext; intro i j
      change c.val.coeff i j = -(pMul pX hVal).coeff i j
      rw [pMul_x_coeff]
      by_cases hi : 1 ≤ i
      · rw [if_pos hi]; change c.val.coeff i j = -(-c.val.coeff (i - 1 + 1) j)
        rw [Nat.sub_add_cancel hi, neg_neg]
      · have hi0 : i = 0 := by omega
        subst hi0; rw [if_neg (by omega), neg_zero]; exact hc_x j
    have hb_eq : b.val = pAdd (pNeg (pMul pX gVal)) (pMul pY hVal) := by
      apply pMul_left_cancel (a := pMonom 1 1 1) (pMonom_ne_zero 1 1)
      rw [hxy]
      have ha_eq' : a.val = pY * gVal := ha_eq
      have hc_eq' : c.val = -(pX * hVal) := hc_eq
      have hx2' : pMonom 2 0 (1 : K) = pX * pX := hx2
      have hxy' : pMonom 1 1 (1 : K) = pX * pY := hxy
      have hy2' : pMonom 0 2 (1 : K) = pY * pY := hy2
      have h1 : pX * pY * (b.val + pX * gVal + -(pY * hVal)) = 0 := by
        calc pX * pY * (b.val + pX * gVal + -(pY * hVal))
            = (pY * gVal) * (pX * pX) + b.val * (pX * pY) + (-(pX * hVal)) * (pY * pY) := by ring
          _ = a.val * pMonom 2 0 1 + b.val * pMonom 1 1 1 + c.val * pMonom 0 2 1 := by
              rw [← ha_eq', ← hc_eq', ← hx2', ← hxy', ← hy2']
          _ = 0 := h0
      calc pX * pY * b.val
          = pX * pY * (b.val + pX * gVal + -(pY * hVal)) + pX * pY * (-(pX * gVal) + pY * hVal) := by ring
        _ = 0 + pX * pY * (-(pX * gVal) + pY * hVal) := by rw [h1]
        _ = pX * pY * (-(pX * gVal) + pY * hVal) := by ring
    exact ⟨⟨gVal, hg⟩, ⟨hVal, hh⟩, ha_eq, hb_eq, hc_eq⟩
  · rintro ⟨g, h, ha, hb, hc⟩
    rw [ha, hb, hc, hx2, hxy, hy2]
    change ((pY * g.val) * (pX * pX) + (-(pX * g.val) + pY * h.val) * (pX * pY)) +
      (-(pX * h.val)) * (pY * pY) = 0
    ring

/-- Explicit minimal free resolution of `M_{3,2}` over `A_3` with Betti numbers `3 * 2^i`. -/
private def mfr_A3_M32 {K : Type*} [Field K] :
    MinimalFreeResolution K 3 2 (fun i => 3 * 2 ^ i) := by
  let aug3 : (Fin 3 → VeroneseRing K 3) → VeroneseMod K 3 2 := fun u =>
    ⟨pAdd (pAdd (pMul (u 0).val (pMonom 2 0 1)) (pMul (u 1).val (pMonom 1 1 1)))
        (pMul (u 2).val (pMonom 0 2 1)),
      isHomogMod_add
        (isHomogMod_add
          (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 0).homog (isHomogMod_monom 3 2 0 1)))
          (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 1).homog (isHomogMod_monom 3 1 1 1))))
        (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 2).homog (isHomogMod_monom 3 0 2 1)))⟩
  have haug3_add : ∀ u v w, (∀ j, (w j).val = pAdd (u j).val (v j).val) →
      (aug3 w).val = pAdd (aug3 u).val (aug3 v).val := by
    intro u v w hw
    change ((w 0).val * pMonom 2 0 1 + (w 1).val * pMonom 1 1 1) + (w 2).val * pMonom 0 2 1 =
      (((u 0).val * pMonom 2 0 1 + (u 1).val * pMonom 1 1 1) + (u 2).val * pMonom 0 2 1) +
      (((v 0).val * pMonom 2 0 1 + (v 1).val * pMonom 1 1 1) + (v 2).val * pMonom 0 2 1)
    rw [hw 0, hw 1, hw 2]
    change (((u 0).val + (v 0).val) * pMonom 2 0 1 + ((u 1).val + (v 1).val) * pMonom 1 1 1) +
      ((u 2).val + (v 2).val) * pMonom 0 2 1 = _
    ring
  have haug3_smul : ∀ (a : VeroneseRing K 3) u w, (∀ j, (w j).val = pMul a.val (u j).val) →
      (aug3 w).val = pMul a.val (aug3 u).val := by
    intro a u w hw
    change ((w 0).val * pMonom 2 0 1 + (w 1).val * pMonom 1 1 1) + (w 2).val * pMonom 0 2 1 =
      a.val * (((u 0).val * pMonom 2 0 1 + (u 1).val * pMonom 1 1 1) + (u 2).val * pMonom 0 2 1)
    rw [hw 0, hw 1, hw 2]
    change ((a.val * (u 0).val) * pMonom 2 0 1 + (a.val * (u 1).val) * pMonom 1 1 1) +
      (a.val * (u 2).val) * pMonom 0 2 1 = _
    ring
  have haug3_surj : ∀ m : VeroneseMod K 3 2, ∃ u, aug3 u = m := by
    intro m; rcases eps2_surj m with ⟨a, b, c, h⟩
    exact ⟨![a, b, c], veroneseMod_ext h.symm⟩
  -- Single-block differential D : A_3^3 x A_3^3 -> A_3^3
  let D : (Fin 3 → VeroneseRing K 3) → (Fin 3 → VeroneseRing K 3) → (Fin 3 → VeroneseRing K 3) :=
    fun u v =>
      ![⟨pMul pY (aug3 u).val,
          isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pY 3) (aug3 u).homog)⟩,
        ⟨pAdd (pNeg (pMul pX (aug3 u).val)) (pMul pY (aug3 v).val),
          isHomogMod_add
            (isHomogMod_neg (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pX 3) (aug3 u).homog)))
            (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pY 3) (aug3 v).homog))⟩,
        ⟨pNeg (pMul pX (aug3 v).val),
          isHomogMod_neg (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pX 3) (aug3 v).homog))⟩]
  have hD_ker : ∀ u v, (∀ r : Fin 3, (D u v r).val = pZero) ↔
      (aug3 u).val = pZero ∧ (aug3 v).val = pZero := by
    intro u v
    constructor
    · intro h
      have h0 : pMul pY (aug3 u).val = pZero := h 0
      have h2 : pNeg (pMul pX (aug3 v).val) = pZero := h 2
      have hu : (aug3 u).val = pZero := by
        rcases pMul_eq_zero h0 with hy | hu
        · exact absurd hy (pMonom_ne_zero 0 1)
        · exact hu
      have hv : (aug3 v).val = pZero := by
        have h2' : pMul pX (aug3 v).val = pZero := by
          have : -(pX * (aug3 v).val) = 0 := h2
          calc pX * (aug3 v).val = -(-(pX * (aug3 v).val)) := by ring
            _ = -0 := by rw [this]
            _ = 0 := by ring
        rcases pMul_eq_zero h2' with hx | hv
        · exact absurd hx (pMonom_ne_zero 1 0)
        · exact hv
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩ r
      revert r; refine fin3_cases ?_ ?_ ?_
      · change pMul pY (aug3 u).val = pZero; rw [hu, pMul_zero]
      · change pAdd (pNeg (pMul pX (aug3 u).val)) (pMul pY (aug3 v).val) = pZero
        rw [hu, hv]; change -(pX * 0) + pY * 0 = 0; ring
      · change pNeg (pMul pX (aug3 v).val) = pZero
        rw [hv]; change -(pX * 0) = 0; ring
  have hD_im : ∀ z : Fin 3 → VeroneseRing K 3,
      (aug3 z).val = pZero ↔ ∃ u v, D u v = z := by
    intro z
    rw [show (aug3 z).val = pAdd (pAdd (pMul (z 0).val (pMonom 2 0 1)) (pMul (z 1).val (pMonom 1 1 1)))
        (pMul (z 2).val (pMonom 0 2 1)) from rfl, eps2_ker (z 0) (z 1) (z 2)]
    constructor
    · rintro ⟨g, h, h0, h1, h2⟩
      rcases haug3_surj g with ⟨u, hu⟩
      rcases haug3_surj h with ⟨v, hv⟩
      refine ⟨u, v, funext fun r => ?_⟩
      revert r; refine fin3_cases ?_ ?_ ?_
      · exact veroneseMod_ext (by change pMul pY (aug3 u).val = (z 0).val; rw [hu, h0])
      · exact veroneseMod_ext (by
          change pAdd (pNeg (pMul pX (aug3 u).val)) (pMul pY (aug3 v).val) = (z 1).val
          rw [hu, hv, h1])
      · exact veroneseMod_ext (by change pNeg (pMul pX (aug3 v).val) = (z 2).val; rw [hv, h2])
    · rintro ⟨u, v, huv⟩
      refine ⟨aug3 u, aug3 v, ?_, ?_, ?_⟩
      · exact (congrArg (fun f => (f 0).val) huv).symm
      · exact (congrArg (fun f => (f 1).val) huv).symm
      · exact (congrArg (fun f => (f 2).val) huv).symm
  -- Block extraction: block k (k < 2^i) of w : Fin (3 * 2^i) -> A_3
  let blk : {i : ℕ} → (Fin (3 * 2 ^ i) → VeroneseRing K 3) → Fin (2 ^ i) → (Fin 3 → VeroneseRing K 3) :=
    fun {i} w k r => w ⟨3 * k.1 + r.1, by have := k.2; have := r.2; omega⟩
  let diff : (i : ℕ) → (Fin (3 * 2 ^ (i + 1)) → VeroneseRing K 3) →
      (Fin (3 * 2 ^ i) → VeroneseRing K 3) := fun i w j =>
    let k : Fin (2 ^ i) := ⟨j.1 / 3, by have := j.2; omega⟩
    let r : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
    let u := blk w ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩
    let v := blk w ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩
    D u v r
  have hblk_diff : ∀ (i : ℕ) (w : Fin (3 * 2 ^ (i + 1)) → VeroneseRing K 3) (k : Fin (2 ^ i)),
      blk (diff i w) k = D (blk w ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk w ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) := by
    intro i w k
    funext r
    dsimp [blk, diff]
    have hdiv : (3 * k.1 + r.1) / 3 = k.1 := by have := r.2; omega
    have hmod : (3 * k.1 + r.1) % 3 = r.1 := by have := r.2; omega
    simp only [hdiv, hmod]
  refine {
    aug := fun u => aug3 (fun r => u ⟨r.1, by simp [r.2]⟩)
    aug_add := fun u v w hw => haug3_add _ _ _ (fun r => hw _)
    aug_smul := fun a u w hw => haug3_smul a _ _ (fun r => hw _)
    aug_surj := fun m => by
      rcases haug3_surj m with ⟨u, hu⟩
      refine ⟨fun j => u ⟨j.1, by have := j.2; simp at this; omega⟩, ?_⟩
      exact hu
    diff := diff
    diff_add := fun i u v w hw j => by
      dsimp [diff]
      set k : Fin (2 ^ i) := ⟨j.1 / 3, by have := j.2; omega⟩
      set r : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
      have hu1 := haug3_add (blk u ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk v ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk w ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩) (fun t => hw _)
      have hv1 := haug3_add (blk u ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk v ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk w ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) (fun t => hw _)
      clear_value r; revert r; refine fin3_cases ?_ ?_ ?_
      · change pMul pY (aug3 _).val = pAdd (pMul pY (aug3 _).val) (pMul pY (aug3 _).val)
        rw [hu1, pMul_add]
      · change pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val) =
          pAdd (pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val))
               (pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val))
        rw [hu1, hv1]
        change -(pX * ((aug3 _).val + (aug3 _).val)) + pY * ((aug3 _).val + (aug3 _).val) =
          (-(pX * (aug3 _).val) + pY * (aug3 _).val) + (-(pX * (aug3 _).val) + pY * (aug3 _).val)
        ring
      · change pNeg (pMul pX (aug3 _).val) = pAdd (pNeg (pMul pX (aug3 _).val)) (pNeg (pMul pX (aug3 _).val))
        rw [hv1]
        change -(pX * ((aug3 _).val + (aug3 _).val)) = -(pX * (aug3 _).val) + -(pX * (aug3 _).val)
        ring
    diff_smul := fun i a u w hw j => by
      dsimp [diff]
      set k : Fin (2 ^ i) := ⟨j.1 / 3, by have := j.2; omega⟩
      set r : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
      have hu1 := haug3_smul a (blk u ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk w ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩) (fun t => hw _)
      have hv1 := haug3_smul a (blk u ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩)
        (blk w ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) (fun t => hw _)
      clear_value r; revert r; refine fin3_cases ?_ ?_ ?_
      · change pMul pY (aug3 _).val = pMul a.val (pMul pY (aug3 _).val)
        rw [hu1]; change pY * (a.val * (aug3 _).val) = a.val * (pY * (aug3 _).val); ring
      · change pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val) =
          pMul a.val (pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val))
        rw [hu1, hv1]
        change -(pX * (a.val * (aug3 _).val)) + pY * (a.val * (aug3 _).val) =
          a.val * (-(pX * (aug3 _).val) + pY * (aug3 _).val)
        ring
      · change pNeg (pMul pX (aug3 _).val) = pMul a.val (pNeg (pMul pX (aug3 _).val))
        rw [hv1]; change -(pX * (a.val * (aug3 _).val)) = a.val * -(pX * (aug3 _).val); ring
    exact_zero := fun u => by
      have h0 : (fun r : Fin 3 => u ⟨r.1, by simp [r.2]⟩) = blk u ⟨0, by decide⟩ := by
        funext r; simp [blk]
      rw [h0, hD_im]
      constructor
      · rintro ⟨a, b, hab⟩
        refine ⟨fun j => if hlt : j.1 < 3 then a ⟨j.1, hlt⟩ else b ⟨j.1 - 3, by have := j.2; simp at this; omega⟩, ?_⟩
        funext j
        let w0 : Fin (3 * 2 ^ (0 + 1)) → VeroneseRing K 3 :=
          fun j => if hlt : j.1 < 3 then a ⟨j.1, hlt⟩ else b ⟨j.1 - 3, by have := j.2; simp at this; omega⟩
        have hblk0 : blk (diff 0 w0) ⟨0, by decide⟩ = D a b := by
          rw [hblk_diff 0 w0 ⟨0, by decide⟩]
          congr 1
          · funext r; simp [blk, w0, r.2]
          · funext r; simp [blk, w0, show ¬ (3 + r.1 < 3) by omega]
        have hj3 : j.1 < 3 := by have := j.2; simp at this; omega
        have h1 := congrFun hblk0 ⟨j.1, hj3⟩
        rw [hab] at h1
        simpa [blk] using h1
      · rintro ⟨w, hw⟩
        refine ⟨blk w ⟨0, by decide⟩, blk w ⟨1, by decide⟩, ?_⟩
        have h00 := hblk_diff 0 w ⟨0, by decide⟩
        dsimp only at h00
        rw [← h00, hw]
    exact_succ := fun i u => by
      have hker : (∀ j, (diff i u j).val = pZero) ↔
          ∀ m : Fin (2 ^ (i + 1)), (aug3 (blk u m)).val = pZero := by
        constructor
        · intro h m
          have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
          have hk : m.1 / 2 < 2 ^ i := by have := m.2; omega
          have hblk_zero : ∀ r : Fin 3,
              (D (blk u ⟨2 * (m.1 / 2), by omega⟩)
                 (blk u ⟨2 * (m.1 / 2) + 1, by omega⟩) r).val = pZero := by
            intro r
            have h1 := h ⟨3 * (m.1 / 2) + r.1, by have := r.2; omega⟩
            have h2 := congrFun (hblk_diff i u ⟨m.1 / 2, hk⟩) r
            dsimp [blk] at h2
            rw [← h2]; exact h1
          have hpair := (hD_ker _ _).mp hblk_zero
          by_cases heven : m.1 % 2 = 0
          · have hm : m = ⟨2 * (m.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm]; exact hpair.1
          · have hm : m = ⟨2 * (m.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm]; exact hpair.2
        · intro h j
          have hk : j.1 / 3 < 2 ^ i := by have := j.2; omega
          have h1 := congrFun (hblk_diff i u ⟨j.1 / 3, hk⟩) ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
          have hj_eq : 3 * (j.1 / 3) + j.1 % 3 = j.1 := Nat.div_add_mod j.1 3
          have h2 : diff i u j = D (blk u ⟨2 * (j.1 / 3), by rw [pow_succ]; omega⟩)
              (blk u ⟨2 * (j.1 / 3) + 1, by rw [pow_succ]; omega⟩) ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ := by
            dsimp [blk] at h1
            convert h1 using 2
            exact Fin.ext hj_eq.symm
          rw [h2]
          exact (hD_ker _ _).mpr ⟨h _, h _⟩ _
      rw [hker]
      constructor
      · intro hall
        classical
        have hex : ∀ m : Fin (2 ^ (i + 1)), ∃ uv : (Fin 3 → VeroneseRing K 3) × (Fin 3 → VeroneseRing K 3),
            D uv.1 uv.2 = blk u m := fun m => by
          rcases (hD_im (blk u m)).mp (hall m) with ⟨a, b, hab⟩
          exact ⟨(a, b), hab⟩
        let ch : Fin (2 ^ (i + 1)) → (Fin 3 → VeroneseRing K 3) × (Fin 3 → VeroneseRing K 3) :=
          fun m => Classical.choose (hex m)
        have hch : ∀ m, D (ch m).1 (ch m).2 = blk u m := fun m => Classical.choose_spec (hex m)
        let w : Fin (3 * 2 ^ (i + 2)) → VeroneseRing K 3 := fun j =>
          let blkIdx := j.1 / 3
          let r : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
          let m : Fin (2 ^ (i + 1)) := ⟨blkIdx / 2, by have := j.2; have hpow : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := pow_succ 2 (i + 1); omega⟩
          if blkIdx % 2 = 0 then (ch m).1 r else (ch m).2 r
        refine ⟨w, funext fun j => ?_⟩
        have hm : j.1 / 3 < 2 ^ (i + 1) := by have := j.2; omega
        have hbd := hblk_diff (i + 1) w ⟨j.1 / 3, hm⟩
        have hpow2 : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := pow_succ 2 (i + 1)
        have hw1 : blk w ⟨2 * (j.1 / 3), by omega⟩ = (ch ⟨j.1 / 3, hm⟩).1 := by
          funext r; dsimp [blk, w]
          have hdiv : (3 * (2 * (j.1 / 3)) + r.1) / 3 = 2 * (j.1 / 3) := by have := r.2; omega
          have hmod : (3 * (2 * (j.1 / 3)) + r.1) % 3 = r.1 := by have := r.2; omega
          simp only [hdiv, hmod]
          rw [if_pos (by omega)]
          have hfin : (⟨2 * (j.1 / 3) / 2, by omega⟩ : Fin (2 ^ (i + 1))) = ⟨j.1 / 3, hm⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
        have hw2 : blk w ⟨2 * (j.1 / 3) + 1, by omega⟩ = (ch ⟨j.1 / 3, hm⟩).2 := by
          funext r; dsimp [blk, w]
          have hdiv : (3 * (2 * (j.1 / 3) + 1) + r.1) / 3 = 2 * (j.1 / 3) + 1 := by have := r.2; omega
          have hmod : (3 * (2 * (j.1 / 3) + 1) + r.1) % 3 = r.1 := by have := r.2; omega
          simp only [hdiv, hmod]
          rw [if_neg (by omega)]
          have hfin : (⟨(2 * (j.1 / 3) + 1) / 2, by omega⟩ : Fin (2 ^ (i + 1))) = ⟨j.1 / 3, hm⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
        rw [hw1, hw2, hch] at hbd
        have h1 := congrFun hbd ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
        dsimp [blk] at h1
        have hj_eq : 3 * (j.1 / 3) + j.1 % 3 = j.1 := Nat.div_add_mod j.1 3
        convert h1 using 2 <;> exact Fin.ext hj_eq.symm
      · rintro ⟨w, rfl⟩ m
        rw [hblk_diff]
        exact (hD_im _).mpr ⟨_, _, rfl⟩
    minimal := fun i w j => by
      dsimp [diff]
      set r : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
      clear_value r; revert r; refine fin3_cases ?_ ?_ ?_
      · change (pMul pY (aug3 _).val).coeff 0 0 = 0
        rw [pMul_y_coeff]; simp
      · change (pAdd (pNeg (pMul pX (aug3 _).val)) (pMul pY (aug3 _).val)).coeff 0 0 = 0
        change -(pMul pX (aug3 _).val).coeff 0 0 + (pMul pY (aug3 _).val).coeff 0 0 = 0
        rw [pMul_x_coeff, pMul_y_coeff]; simp
      · change (pNeg (pMul pX (aug3 _).val)).coeff 0 0 = 0
        change -(pMul pX (aug3 _).val).coeff 0 0 = 0
        rw [pMul_x_coeff]; simp
  }

/-- Explicit minimal free resolution of `M_{3,1}` over `A_3` with Betti numbers
    `2` (i = 0) and `3 * 2^(i - 1)` (i >= 1). -/
private lemma mfr_A3_M31 {K : Type*} [Field K] :
    Nonempty (MinimalFreeResolution K 3 1 (fun i => if i = 0 then 2 else 3 * 2 ^ (i - 1))) := by
  let R2 := @mfr_A3_M32 K _
  let aug1 : (Fin 2 → VeroneseRing K 3) → VeroneseMod K 3 1 := fun u =>
    ⟨pAdd (pMul (u 0).val pX) (pMul (u 1).val pY),
      isHomogMod_add
        (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 0).homog (isHomogMod_pX 3)))
        (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (u 1).homog (isHomogMod_pY 3)))⟩
  let diff0 : (Fin 3 → VeroneseRing K 3) → (Fin 2 → VeroneseRing K 3) := fun u =>
    let m := R2.aug (fun j => u ⟨j.1, by have := j.2; simp at this; omega⟩)
    ![⟨pMul pY m.val,
        isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pY 3) m.homog)⟩,
      ⟨pNeg (pMul pX m.val),
        isHomogMod_neg (isHomogMod_of_mod_eq (by decide) (isHomogMod_mul (isHomogMod_pX 3) m.homog))⟩]
  let β1 : ℕ → ℕ := fun i => if i = 0 then 2 else 3 * 2 ^ (i - 1)
  have hβ0 : β1 0 = 2 := rfl
  have hβs : ∀ i, β1 (i + 1) = 3 * 2 ^ i := fun _ => rfl
  let castVec : {a b : ℕ} → (a = b) → (Fin a → VeroneseRing K 3) → (Fin b → VeroneseRing K 3) :=
    fun h u j => u ⟨j.1, h ▸ j.2⟩
  let diff1 : (i : ℕ) → (Fin (β1 (i + 1)) → VeroneseRing K 3) → (Fin (β1 i) → VeroneseRing K 3)
    | 0, w => diff0 (castVec (by simp [β1]) w)
    | i + 1, w => R2.diff i w
  refine ⟨{
    aug := aug1
    aug_add := fun u v w hw => by
      change (w 0).val * pX + (w 1).val * pY =
        ((u 0).val * pX + (u 1).val * pY) + ((v 0).val * pX + (v 1).val * pY)
      rw [hw 0, hw 1]; change ((u 0).val + (v 0).val) * pX + ((u 1).val + (v 1).val) * pY = _; ring
    aug_smul := fun a u w hw => by
      change (w 0).val * pX + (w 1).val * pY = a.val * ((u 0).val * pX + (u 1).val * pY)
      rw [hw 0, hw 1]; change (a.val * (u 0).val) * pX + (a.val * (u 1).val) * pY = _; ring
    aug_surj := fun m => by
      rcases eps1_surj 3 (by decide) m with ⟨a, b, hab⟩
      exact ⟨![a, b], veroneseMod_ext hab.symm⟩
    diff := diff1
    diff_add := fun i u v w hw k => by
      cases i with
      | zero =>
        have hm := R2.aug_add (fun j => u ⟨j.1, by simp⟩)
          (fun j => v ⟨j.1, by simp⟩)
          (fun j => w ⟨j.1, by simp⟩) (fun j => hw _)
        revert k; refine fin2_cases ?_ ?_
        · change pMul pY (R2.aug _).val = pAdd (pMul pY (R2.aug _).val) (pMul pY (R2.aug _).val)
          rw [hm, pMul_add]
        · change pNeg (pMul pX (R2.aug _).val) = pAdd (pNeg (pMul pX (R2.aug _).val)) (pNeg (pMul pX (R2.aug _).val))
          rw [hm]; change -(pX * ((R2.aug _).val + (R2.aug _).val)) = -(pX * (R2.aug _).val) + -(pX * (R2.aug _).val); ring
      | succ i => exact R2.diff_add i u v w hw k
    diff_smul := fun i a u w hw k => by
      cases i with
      | zero =>
        have hm := R2.aug_smul a (fun j => u ⟨j.1, by simp⟩)
          (fun j => w ⟨j.1, by simp⟩) (fun j => hw _)
        revert k; refine fin2_cases ?_ ?_
        · change pMul pY (R2.aug _).val = pMul a.val (pMul pY (R2.aug _).val)
          rw [hm]; change pY * (a.val * (R2.aug _).val) = a.val * (pY * (R2.aug _).val); ring
        · change pNeg (pMul pX (R2.aug _).val) = pMul a.val (pNeg (pMul pX (R2.aug _).val))
          rw [hm]; change -(pX * (a.val * (R2.aug _).val)) = a.val * -(pX * (R2.aug _).val); ring
      | succ i => exact R2.diff_smul i a u w hw k
    exact_zero := fun u => by
      rw [show (aug1 u).val = pAdd (pMul (u 0).val pX) (pMul (u 1).val pY) from rfl,
        eps1_ker 3 (by decide) (u 0) (u 1)]
      constructor
      · rintro ⟨g, h0, h1⟩
        rcases R2.aug_surj g with ⟨w, hw⟩
        refine ⟨w, funext fun j => ?_⟩
        revert j; refine fin2_cases ?_ ?_
        · exact veroneseMod_ext (by
            change pMul pY (R2.aug w).val = (u 0).val; rw [hw, h0])
        · exact veroneseMod_ext (by
            change pNeg (pMul pX (R2.aug w).val) = (u 1).val; rw [hw, h1])
      · rintro ⟨w, hw⟩
        refine ⟨R2.aug w, ?_, ?_⟩
        · exact (congrArg (fun f => (f 0).val) hw).symm
        · exact (congrArg (fun f => (f 1).val) hw).symm
    exact_succ := fun i u => by
      cases i with
      | zero =>
        have hker : (∀ j, (diff1 0 u j).val = pZero) ↔ (R2.aug u).val = pZero := by
          constructor
          · intro h
            have h0 : pMul pY (R2.aug u).val = pZero := h 0
            rcases pMul_eq_zero h0 with hy | hm
            · exact absurd hy (pMonom_ne_zero 0 1)
            · exact hm
          · intro h j
            revert j; refine fin2_cases ?_ ?_
            · change pMul pY (R2.aug u).val = pZero; rw [h, pMul_zero]
            · change pNeg (pMul pX (R2.aug u).val) = pZero; rw [h, pMul_zero]; exact poly2_ext fun _ _ => neg_zero
        rw [hker]
        exact R2.exact_zero u
      | succ i => exact R2.exact_succ i u
    minimal := fun i w j => by
      cases i with
      | zero =>
        revert j; refine fin2_cases ?_ ?_
        · change (pMul pY (R2.aug _).val).coeff 0 0 = 0
          rw [pMul_y_coeff]; simp
        · change (pNeg (pMul pX (R2.aug _).val)).coeff 0 0 = 0
          change -(pMul pX (R2.aug _).val).coeff 0 0 = 0
          rw [pMul_x_coeff]; simp
      | succ i => exact R2.minimal i w j
  }⟩

/-- General syzygy-rank multiplicity upper bound `beta_i <= e * (e - 1)^i * n`. -/
private lemma syzygy_multiplicity_bound (e n : ℕ) (rk β : ℕ → ℕ)
    (he : 1 ≤ e) (h0 : rk 0 = n)
    (hβ : ∀ i, β i ≤ e * rk i) (_hrk : ∀ i, rk i ≤ β i)
    (hstep : ∀ i, rk (i + 1) = β i - rk i) :
    ∀ i, β i ≤ e * (e - 1) ^ i * n := by
  have hrk_le : ∀ i, rk i ≤ (e - 1) ^ i * n := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rw [hstep i, pow_succ]
      have h1 : β i - rk i ≤ (e - 1) * rk i := by
        have hbi := hβ i
        have hmul : e * rk i = (e - 1) * rk i + rk i := by
          have : e = (e - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      calc β i - rk i ≤ (e - 1) * rk i := h1
        _ ≤ (e - 1) * ((e - 1) ^ i * n) := Nat.mul_le_mul_left (e - 1) ih
        _ = (e - 1) ^ i * (e - 1) * n := by ring
  intro i
  calc β i ≤ e * rk i := hβ i
    _ ≤ e * ((e - 1) ^ i * n) := Nat.mul_le_mul_left e (hrk_le i)
    _ = e * (e - 1) ^ i * n := by ring

end OMA.P_mo_61806

/-- Main proof of MO 61806 (`OMA.S_mo_61806.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_61806.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ d hd
    refine ⟨OMA.P_mo_61806.veronese_integrally_closed d hd, fun r hr1 hr2 =>
      ⟨OMA.P_mo_61806.veronese_rank_one d r hd hr1 hr2,
       OMA.P_mo_61806.veronese_reflexive d r hd hr1 hr2⟩⟩
  · intro K _ d hd
    exact OMA.P_mo_61806.veronese_fiber_dim d hd
  · intro K _
    exact ⟨⟨OMA.P_mo_61806.mfr_A3_M32⟩, OMA.P_mo_61806.mfr_A3_M31⟩
  · refine ⟨?_, fun K _ => OMA.P_mo_61806.mfr_A2_M21⟩
    intro e n rk β he h0 hβ hrk hstep i
    exact OMA.P_mo_61806.syzygy_multiplicity_bound e n rk β he h0 hβ hrk hstep i
