import OMAReductions.R_arxiv_2406_19715_R1

-- Credit: @longvvy

open scoped TensorProduct BigOperators
open OMA.S_arxiv_2406_19715

namespace Arxiv240619715H3Proof

private abbrev MyMonomialKey (n : ℕ) :=
  (Fin n → Fin (2 * n)) × (Fin n × Fin 2 → Bool)

private noncomputable def myBosonPower (n : ℕ) (i : Fin n) : SuperPolynomial n :=
  TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * n)) (1 : Anticommuting n)

private noncomputable def myOverflow (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  Submodule.span ℂ {z | ∃ (i : Fin n) (a b : SuperPolynomial n),
    z = a * myBosonPower n i * b}

private noncomputable def myOddVariable (n : ℕ) (i : Fin n × Fin 2) : Anticommuting n :=
  ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))

private noncomputable def myBoxFermion (n : ℕ) (s : Fin n × Fin 2 → Bool) : Anticommuting n :=
  (List.ofFn fun i : Fin n ↦
    (if s (i, 0) then myOddVariable n (i, 0) else 1) *
    (if s (i, 1) then myOddVariable n (i, 1) else 1)).prod

private noncomputable def myBoxMonomial (n : ℕ) (u : MyMonomialKey n) : SuperPolynomial n :=
  TensorProduct.tmul ℂ
    (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (u.1 i).val)
    (myBoxFermion n u.2)

private noncomputable def myPowerSum (n : ℕ) (g : Fin 4 × Fin n) : SuperPolynomial n :=
  ∑ i : Fin n,
    let x := MvPolynomial.X i
    let θ := myOddVariable n (i, 0)
    let ξ := myOddVariable n (i, 1)
    let r := g.2.val
    match g.1.val with
    | 0 => TensorProduct.tmul ℂ (x ^ (2 * (r + 1))) 1
    | 1 => TensorProduct.tmul ℂ (x ^ (2 * r + 1)) θ
    | 2 => TensorProduct.tmul ℂ (x ^ (2 * r + 1)) ξ
    | _ => TensorProduct.tmul ℂ (x ^ (2 * r)) (θ * ξ)

private abbrev MyColumnKey (n : ℕ) := MyMonomialKey n × (Fin 4 × Fin n) × MyMonomialKey n

private noncomputable def myRelationColumn (n : ℕ) (u : MyColumnKey n) :
    SuperPolynomial n ⧸ myOverflow n :=
  (myOverflow n).mkQ (myBoxMonomial n u.1 * myPowerSum n u.2.1 * myBoxMonomial n u.2.2)

private noncomputable def myTwoSidedPS (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  Submodule.span ℂ {z | ∃ (a b : SuperPolynomial n) (g : Fin 4 × Fin n),
    z = a * myPowerSum n g * b}

private noncomputable def J (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  myTwoSidedPS n ⊔ myOverflow n

private lemma myOverflow_mul_left {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ myOverflow n) : c * z ∈ myOverflow n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, a, b, rfl⟩
    refine Submodule.subset_span ⟨i, c * a, b, ?_⟩
    simp only [mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

private lemma myOverflow_mul_right {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ myOverflow n) : z * c ∈ myOverflow n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, a, b, rfl⟩
    refine Submodule.subset_span ⟨i, a, b * c, ?_⟩
    simp only [mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

private lemma myTwoSidedPS_mul_left {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ myTwoSidedPS n) : c * z ∈ myTwoSidedPS n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, g, rfl⟩
    refine Submodule.subset_span ⟨c * a, b, g, ?_⟩
    simp only [mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

private lemma myTwoSidedPS_mul_right {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ myTwoSidedPS n) : z * c ∈ myTwoSidedPS n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, g, rfl⟩
    refine Submodule.subset_span ⟨a, b * c, g, ?_⟩
    simp only [mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

private lemma J_mul_left {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ J n) : c * z ∈ J n := by
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (myTwoSidedPS_mul_left c hx))
    (Submodule.mem_sup_right (myOverflow_mul_left c hy))

private lemma J_mul_right {n : ℕ} (c : SuperPolynomial n) {z : SuperPolynomial n}
    (hz : z ∈ J n) : z * c ∈ J n := by
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [add_mul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (myTwoSidedPS_mul_right c hx))
    (Submodule.mem_sup_right (myOverflow_mul_right c hy))

private lemma constantTerm_tmul {n : ℕ} (p : Commuting n) (q : Anticommuting n) :
    constantTerm n (TensorProduct.tmul ℂ p q) =
      MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ)) p * ExteriorAlgebra.algebraMapInv q := by
  change Algebra.TensorProduct.lift (MvPolynomial.aeval (fun _ => (0 : ℂ)))
    ExteriorAlgebra.algebraMapInv (fun x y => Commute.all _ _) (p ⊗ₜ[ℂ] q) = _
  rw [Algebra.TensorProduct.lift_tmul]

private lemma myPowerSum_constantTerm_zero (n : ℕ) (g : Fin 4 × Fin n) :
    constantTerm n (myPowerSum n g) = 0 := by
  unfold myPowerSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases g with ⟨g1, g2⟩
  fin_cases g1
  · simp [constantTerm_tmul, map_pow, MvPolynomial.aeval_X]
  · simp [constantTerm_tmul, map_pow, MvPolynomial.aeval_X]
  · simp [constantTerm_tmul, map_pow, MvPolynomial.aeval_X]
  · simp only [constantTerm_tmul, map_pow, MvPolynomial.aeval_X, map_mul,
      ExteriorAlgebra.algebraMapInv, myOddVariable, ExteriorAlgebra.lift_ι_apply]
    simp

private lemma sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private lemma sign_pow_two_mul (b : Bool) (k : ℕ) : sign b ^ (2 * k) = 1 := by
  rw [pow_mul, pow_two, sign_sq, one_pow]

private lemma signedAction_tmul {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (p : Commuting n) (q : Anticommuting n) :
    signedAction σ s (TensorProduct.tmul ℂ p q) =
      TensorProduct.tmul ℂ
        (MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i)) * MvPolynomial.X (σ i)) p)
        (ExteriorAlgebra.map
          (LinearMap.pi fun j : Fin n × Fin 2 =>
            sign (s (σ.symm j.1)) • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ.symm j.1, j.2)) q) := by
  rfl

private lemma algebraMapInv_oddVar {n : ℕ} (a : Fin n × Fin 2) :
    ExteriorAlgebra.algebraMapInv (myOddVariable n a) = 0 := by
  unfold myOddVariable ExteriorAlgebra.algebraMapInv
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

private lemma signedAction_fermions_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (i : Fin n) (k : Fin 2) :
    (LinearMap.pi fun j : Fin n × Fin 2 =>
        sign (s (σ.symm j.1)) • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ.symm j.1, j.2))
      (Pi.single (M := fun _ => ℂ) (i, k) (1 : ℂ)) =
      sign (s i) • Pi.single (M := fun _ => ℂ) (σ i, k) (1 : ℂ) := by
  ext ⟨j₁, j₂⟩
  simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hj : (j₁, j₂) = (σ i, k)
  · obtain rfl : j₁ = σ i := (Prod.ext_iff.mp hj).1
    obtain rfl : j₂ = k := (Prod.ext_iff.mp hj).2
    simp
  · have hneq : (σ.symm j₁, j₂) ≠ (i, k) := by
      intro heq
      apply hj
      have h1 : σ.symm j₁ = i := congrArg Prod.fst heq
      have h2 : j₂ = k := congrArg Prod.snd heq
      exact Prod.ext (by rw [← h1, Equiv.apply_symm_apply]) h2
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hneq]

private lemma signedAction_oddVariable {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (i : Fin n) (k : Fin 2) :
    ExteriorAlgebra.map
      (LinearMap.pi fun j : Fin n × Fin 2 =>
        sign (s (σ.symm j.1)) • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ.symm j.1, j.2))
      (myOddVariable n (i, k)) =
      sign (s i) • myOddVariable n (σ i, k) := by
  unfold myOddVariable
  rw [ExteriorAlgebra.map_apply_ι, signedAction_fermions_single, map_smul]

private lemma myPowerSum_invariant (n : ℕ) (g : Fin 4 × Fin n)
    (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    signedAction σ s (myPowerSum n g) = myPowerSum n g := by
  rcases g with ⟨g1, g2⟩
  let term : Fin n → SuperPolynomial n := fun i =>
    match g1.val with
    | 0 => TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * (g2.val + 1))) 1
    | 1 => TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * g2.val + 1)) (myOddVariable n (i, 0))
    | 2 => TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * g2.val + 1)) (myOddVariable n (i, 1))
    | _ => TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * g2.val)) (myOddVariable n (i, 0) * myOddVariable n (i, 1))
  have hps : myPowerSum n (g1, g2) = ∑ i : Fin n, term i := rfl
  rw [hps, map_sum]
  have hterm : ∀ i : Fin n, signedAction σ s (term i) = term (σ i) := by
    intro i
    dsimp [term]
    fin_cases g1
    · simp only [signedAction_tmul, map_pow, MvPolynomial.aeval_X, map_one]
      rw [mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.smul_eq_C_mul, sign_pow_two_mul, one_smul]
    · simp only [signedAction_tmul, map_pow, MvPolynomial.aeval_X, signedAction_oddVariable]
      rw [mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul,
        smul_smul]
      have hs : sign (s i) ^ (2 * g2.val + 1) * sign (s i) = 1 := by
        rw [pow_succ, mul_assoc, sign_sq, mul_one, sign_pow_two_mul]
      rw [hs, one_smul]
    · simp only [signedAction_tmul, map_pow, MvPolynomial.aeval_X, signedAction_oddVariable]
      rw [mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul,
        smul_smul]
      have hs : sign (s i) ^ (2 * g2.val + 1) * sign (s i) = 1 := by
        rw [pow_succ, mul_assoc, sign_sq, mul_one, sign_pow_two_mul]
      rw [hs, one_smul]
    · simp only [signedAction_tmul, map_pow, MvPolynomial.aeval_X, map_mul,
        signedAction_oddVariable]
      rw [mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.smul_eq_C_mul, sign_pow_two_mul, one_smul,
        smul_mul_smul_comm, sign_sq, one_smul]
  simp_rw [hterm]
  exact Equiv.sum_comp σ term

private lemma oddVar_sq_zero {n : ℕ} (a : Fin n × Fin 2) :
    myOddVariable n a * myOddVariable n a = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma oddVar_anticomm {n : ℕ} (a b : Fin n × Fin 2) :
    myOddVariable n a * myOddVariable n b = -(myOddVariable n b * myOddVariable n a) :=
  add_eq_zero_iff_eq_neg.mp (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma oddVar_mul_ite {n : ℕ} (a j : Fin n × Fin 2) (b : Bool) :
    myOddVariable n a * (if b then myOddVariable n j else 1) =
      (if b then (-1 : ℂ) else 1) • ((if b then myOddVariable n j else 1) * myOddVariable n a) := by
  cases b
  · simp
  · simp [oddVar_anticomm a j]

private noncomputable def siteFermion (n : ℕ) (i : Fin n) (s : Fin n × Fin 2 → Bool) : Anticommuting n :=
  (if s (i, 0) then myOddVariable n (i, 0) else 1) *
  (if s (i, 1) then myOddVariable n (i, 1) else 1)

private lemma oddVar_mul_siteFermion_ne {n : ℕ} (a : Fin n × Fin 2) (i : Fin n) (_hne : a.1 ≠ i)
    (s : Fin n × Fin 2 → Bool) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      myOddVariable n a * siteFermion n i s = ε • (siteFermion n i s * myOddVariable n a) := by
  dsimp [siteFermion]
  have h1 : myOddVariable n a * (if s (i, 0) then myOddVariable n (i, 0) else 1) =
      (if s (i, 0) then (-1 : ℂ) else 1) • ((if s (i, 0) then myOddVariable n (i, 0) else 1) * myOddVariable n a) :=
    oddVar_mul_ite a (i, 0) (s (i, 0))
  have h2 : myOddVariable n a * (if s (i, 1) then myOddVariable n (i, 1) else 1) =
      (if s (i, 1) then (-1 : ℂ) else 1) • ((if s (i, 1) then myOddVariable n (i, 1) else 1) * myOddVariable n a) :=
    oddVar_mul_ite a (i, 1) (s (i, 1))
  refine ⟨(if s (i, 0) then (-1 : ℂ) else 1) * (if s (i, 1) then (-1 : ℂ) else 1), ?_, ?_⟩
  · cases s (i, 0) <;> cases s (i, 1) <;> simp
  · cases s (i, 0) <;> cases s (i, 1)
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_smul]
      exact oddVar_anticomm a (i, 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, neg_one_smul]
      exact oddVar_anticomm a (i, 0)
    · simp only [↓reduceIte, mul_neg, neg_neg, mul_one, one_smul]
      calc myOddVariable n a * (myOddVariable n (i, 0) * myOddVariable n (i, 1))
          = (myOddVariable n a * myOddVariable n (i, 0)) * myOddVariable n (i, 1) := by rw [mul_assoc]
        _ = (-(myOddVariable n (i, 0) * myOddVariable n a)) * myOddVariable n (i, 1) := by
            rw [oddVar_anticomm a (i, 0)]
        _ = -(myOddVariable n (i, 0) * (myOddVariable n a * myOddVariable n (i, 1))) := by
            rw [neg_mul, mul_assoc]
        _ = -(myOddVariable n (i, 0) * (-(myOddVariable n (i, 1) * myOddVariable n a))) := by
            rw [oddVar_anticomm a (i, 1)]
        _ = (myOddVariable n (i, 0) * myOddVariable n (i, 1)) * myOddVariable n a := by
            rw [mul_neg, neg_neg, mul_assoc]

private lemma oddVar_mul_siteFermion_eq {n : ℕ} (a : Fin n × Fin 2) (s : Fin n × Fin 2 → Bool) :
    ∃ c : ℂ, myOddVariable n a * siteFermion n a.1 s =
      c • siteFermion n a.1 (Function.update s a true) := by
  rcases a with ⟨i, k⟩
  fin_cases k
  · cases hs0 : s (i, 0)
    · refine ⟨1, ?_⟩
      simp [siteFermion, hs0]
    · refine ⟨0, ?_⟩
      simp [siteFermion, hs0, ← mul_assoc, oddVar_sq_zero]
  · cases hs1 : s (i, 1)
    · cases hs0 : s (i, 0)
      · refine ⟨1, ?_⟩
        simp [siteFermion, hs0, hs1]
      · refine ⟨-1, ?_⟩
        simp only [siteFermion, hs0, hs1, ↓reduceIte, Function.update_apply]
        have hne : (i, (1 : Fin 2)) ≠ (i, (0 : Fin 2)) := by simp
        simp [mul_one, oddVar_anticomm (i, 1) (i, 0)]
    · refine ⟨0, ?_⟩
      cases hs0 : s (i, 0)
      · simp [siteFermion, hs0, hs1, oddVar_sq_zero]
      · simp only [siteFermion, hs0, hs1, ↓reduceIte, zero_smul]
        calc myOddVariable n (i, 1) * (myOddVariable n (i, 0) * myOddVariable n (i, 1))
            = (myOddVariable n (i, 1) * myOddVariable n (i, 0)) * myOddVariable n (i, 1) := by rw [mul_assoc]
          _ = (-(myOddVariable n (i, 0) * myOddVariable n (i, 1))) * myOddVariable n (i, 1) := by
              rw [oddVar_anticomm (i, 1) (i, 0)]
          _ = -(myOddVariable n (i, 0) * (myOddVariable n (i, 1) * myOddVariable n (i, 1))) := by
              simp [mul_assoc]
          _ = 0 := by rw [oddVar_sq_zero, mul_zero, neg_zero]

private lemma oddVar_mul_list_ne {n : ℕ} (a : Fin n × Fin 2) (L : List (Fin n)) (hL : a.1 ∉ L)
    (s : Fin n × Fin 2 → Bool) :
    ∃ ε : ℂ, myOddVariable n a * (L.map fun i => siteFermion n i s).prod =
      ε • ((L.map fun i => siteFermion n i s).prod * myOddVariable n a) := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons i L ih =>
    have hai : a.1 ≠ i := fun h => hL (by simp [h])
    have haL : a.1 ∉ L := fun h => hL (by simp [h])
    obtain ⟨ε₁, -, h1⟩ := oddVar_mul_siteFermion_ne a i hai s
    obtain ⟨ε₂, h2⟩ := ih haL
    refine ⟨ε₁ * ε₂, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    calc myOddVariable n a * (siteFermion n i s * (L.map fun j => siteFermion n j s).prod)
        = (myOddVariable n a * siteFermion n i s) * (L.map fun j => siteFermion n j s).prod := by rw [mul_assoc]
      _ = (ε₁ • (siteFermion n i s * myOddVariable n a)) * (L.map fun j => siteFermion n j s).prod := by rw [h1]
      _ = ε₁ • (siteFermion n i s * (myOddVariable n a * (L.map fun j => siteFermion n j s).prod)) := by
          simp [mul_assoc]
      _ = ε₁ • (siteFermion n i s * (ε₂ • ((L.map fun j => siteFermion n j s).prod * myOddVariable n a))) := by
          rw [h2]
      _ = _ := by simp [smul_smul, mul_assoc]

private lemma oddVar_mul_boxFermion {n : ℕ} (a : Fin n × Fin 2) (s : Fin n × Fin 2 → Bool) :
    ∃ c : ℂ, myOddVariable n a * myBoxFermion n s =
      c • myBoxFermion n (Function.update s a true) := by
  have hmem : a.1 ∈ List.finRange n := List.mem_finRange a.1
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  rw [hsplit] at hnodup
  have haL1 : a.1 ∉ L₁ := by
    intro h
    exact (List.nodup_append.mp hnodup).2.2 a.1 h a.1 (by simp) rfl
  have haL2 : a.1 ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hL1_upd : (L₁.map fun i => siteFermion n i (Function.update s a true)).prod =
      (L₁.map fun i => siteFermion n i s).prod := by
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hne : i ≠ a.1 := fun h => haL1 (h ▸ hi)
    simp [siteFermion, Prod.ext_iff, hne]
  have hL2_upd : (L₂.map fun i => siteFermion n i (Function.update s a true)).prod =
      (L₂.map fun i => siteFermion n i s).prod := by
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hne : i ≠ a.1 := fun h => haL2 (h ▸ hi)
    simp [siteFermion, Prod.ext_iff, hne]
  have hbox : ∀ t : Fin n × Fin 2 → Bool, myBoxFermion n t =
      (L₁.map fun i => siteFermion n i t).prod *
        (siteFermion n a.1 t * (L₂.map fun i => siteFermion n i t).prod) := by
    intro t
    unfold myBoxFermion
    rw [List.ofFn_eq_map]
    change (List.map (fun i => siteFermion n i t) (List.finRange n)).prod = _
    rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  obtain ⟨ε, hε⟩ := oddVar_mul_list_ne a L₁ haL1 s
  obtain ⟨c, hc⟩ := oddVar_mul_siteFermion_eq a s
  refine ⟨ε * c, ?_⟩
  rw [hbox s, hbox (Function.update s a true), hL1_upd, hL2_upd]
  calc myOddVariable n a * ((L₁.map fun i => siteFermion n i s).prod *
        (siteFermion n a.1 s * (L₂.map fun i => siteFermion n i s).prod))
      = (myOddVariable n a * (L₁.map fun i => siteFermion n i s).prod) *
          (siteFermion n a.1 s * (L₂.map fun i => siteFermion n i s).prod) := by rw [mul_assoc]
    _ = (ε • ((L₁.map fun i => siteFermion n i s).prod * myOddVariable n a)) *
          (siteFermion n a.1 s * (L₂.map fun i => siteFermion n i s).prod) := by rw [hε]
    _ = ε • ((L₁.map fun i => siteFermion n i s).prod *
          ((myOddVariable n a * siteFermion n a.1 s) * (L₂.map fun i => siteFermion n i s).prod)) := by
        simp [mul_assoc]
    _ = ε • ((L₁.map fun i => siteFermion n i s).prod *
          ((c • siteFermion n a.1 (Function.update s a true)) *
            (L₂.map fun i => siteFermion n i s).prod)) := by rw [hc]
    _ = _ := by simp [smul_smul]

private lemma boxFermion_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (myBoxFermion n)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  let S : Submodule ℂ (Anticommuting n) := Submodule.span ℂ (Set.range (myBoxFermion n))
  have h1 : (1 : Anticommuting n) ∈ S := by
    refine Submodule.subset_span ⟨fun _ => false, ?_⟩
    simp [myBoxFermion]
  have hmul_odd : ∀ (a : Fin n × Fin 2) {y : Anticommuting n}, y ∈ S → myOddVariable n a * y ∈ S := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨s, rfl⟩
      obtain ⟨c, hc⟩ := oddVar_mul_boxFermion a s
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Function.update s a true, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  have hι : ∀ (v : FermionSpace n) {y : Anticommuting n}, y ∈ S →
      ExteriorAlgebra.ι ℂ v * y ∈ S := by
    intro v y hy
    have hv : v = ∑ a : Fin n × Fin 2, v a • Pi.single a (1 : ℂ) := by
      ext a
      simp [Finset.sum_apply, Pi.single_apply]
    have hιv : ExteriorAlgebra.ι ℂ v = ∑ a : Fin n × Fin 2, v a • myOddVariable n a := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, myOddVariable]
    rw [hιv, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ (v a) (hmul_odd a hy)
  have hclosed : ∀ x : Anticommuting n, ∀ y ∈ S, x * y ∈ S := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hy
    | ι v => exact fun y hy => hι v hy
    | mul a b iha ihb =>
      intro y hy
      rw [mul_assoc]
      exact iha _ (ihb _ hy)
    | add a b iha ihb =>
      intro y hy
      rw [add_mul]
      exact Submodule.add_mem _ (iha _ hy) (ihb _ hy)
  simpa using hclosed q 1 h1

private noncomputable def myMono (n : ℕ) (e : Fin n → ℕ) (s : Fin n × Fin 2 → Bool) :
    SuperPolynomial n :=
  TensorProduct.tmul ℂ (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (e i)) (myBoxFermion n s)

private lemma myMono_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (fun p : (Fin n → ℕ) × (Fin n × Fin 2 → Bool) => myMono n p.1 p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro x hx_top
  clear hx_top
  let T : Submodule ℂ (SuperPolynomial n) :=
    Submodule.span ℂ (Set.range (fun p : (Fin n → ℕ) × (Fin n × Fin 2 → Bool) => myMono n p.1 p.2))
  have htmul : ∀ (p : Commuting n) (q : Anticommuting n), TensorProduct.tmul ℂ p q ∈ T := by
    intro p q
    have hq : q ∈ Submodule.span ℂ (Set.range (myBoxFermion n)) := by
      rw [boxFermion_span_eq_top]; trivial
    induction hq using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨s, rfl⟩
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hr : TensorProduct.tmul ℂ (MvPolynomial.C r) (myBoxFermion n s) =
            r • myMono n (fun _ => 0) s := by
          simp [myMono, MvPolynomial.C_eq_smul_one, TensorProduct.smul_tmul']
        rw [hr]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(0, s), rfl⟩)
      | add p₁ p₂ hp₁ hp₂ =>
        rw [TensorProduct.add_tmul]
        exact Submodule.add_mem _ hp₁ hp₂
      | mul_X p₁ i hp₁ =>
        have hmulX : ∀ z ∈ T, TensorProduct.tmul ℂ (MvPolynomial.X i : Commuting n) 1 * z ∈ T := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨⟨e, s'⟩, rfl⟩
            have heq : TensorProduct.tmul ℂ (MvPolynomial.X i : Commuting n) 1 * myMono n e s' =
                myMono n (Function.update e i (e i + 1)) s' := by
              dsimp [myMono]
              rw [one_mul]
              congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X j : Commuting n) ^ (Function.update e i (e i + 1) j)) (Finset.mem_univ i)]
              have hprod : ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : Commuting n) ^ (Function.update e i (e i + 1) j) =
                  ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : Commuting n) ^ (e j) := by
                refine Finset.prod_congr rfl fun j hj => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hprod, Function.update_self, pow_succ']
              ring
            rw [heq]
            exact Submodule.subset_span ⟨(Function.update e i (e i + 1), s'), rfl⟩
          | zero => simp
          | add w₁ w₂ _ _ hw₁ hw₂ => rw [mul_add]; exact Submodule.add_mem _ hw₁ hw₂
          | smul r w _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hw
        have hstep : TensorProduct.tmul ℂ (p₁ * MvPolynomial.X i) (myBoxFermion n s) =
            TensorProduct.tmul ℂ (MvPolynomial.X i : Commuting n) 1 *
              TensorProduct.tmul ℂ p₁ (myBoxFermion n s) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
        rw [hstep]
        exact hmulX _ hp₁
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smul r y _ hy => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r hy
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul p q => exact htmul p q
  | add x₁ x₂ hx₁ hx₂ => exact Submodule.add_mem _ hx₁ hx₂

private lemma myMono_mem_myOverflow_of_ge {n : ℕ} (e : Fin n → ℕ) (s : Fin n × Fin 2 → Bool)
    (i : Fin n) (hi : 2 * n ≤ e i) : myMono n e s ∈ myOverflow n := by
  let e' : Fin n → ℕ := Function.update e i (e i - 2 * n)
  have hprod : ∏ j : Fin n, (MvPolynomial.X j : Commuting n) ^ (e j) =
      (∏ j : Fin n, (MvPolynomial.X j : Commuting n) ^ (e' j)) * (MvPolynomial.X i : Commuting n) ^ (2 * n) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X j : Commuting n) ^ (e' j)) (Finset.mem_univ i)]
    have her : ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : Commuting n) ^ (e' j) =
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : Commuting n) ^ (e j) :=
      Finset.prod_congr rfl fun j hj => by dsimp [e']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [her]
    dsimp [e']
    rw [Function.update_self]
    have hpow : (MvPolynomial.X i : Commuting n) ^ (e i) =
        (MvPolynomial.X i : Commuting n) ^ (e i - 2 * n) * (MvPolynomial.X i : Commuting n) ^ (2 * n) := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hpow]
    ring
  have heq : myMono n e s =
      TensorProduct.tmul ℂ (∏ j : Fin n, (MvPolynomial.X j : Commuting n) ^ (e' j)) (1 : Anticommuting n) *
        myBosonPower n i * TensorProduct.tmul ℂ (1 : Commuting n) (myBoxFermion n s) := by
    dsimp [myMono, myBosonPower]
    rw [mul_one, one_mul, one_mul, hprod]
  rw [heq]
  exact Submodule.subset_span ⟨i, _, _, rfl⟩

private lemma boxMonomial_span_quot (n : ℕ) :
    Submodule.span ℂ (Set.range fun u : MyMonomialKey n => (myOverflow n).mkQ (myBoxMonomial n u)) = ⊤ := by
  rw [eq_top_iff]
  rintro q hq_top
  clear hq_top
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (myOverflow n) q
  have hx : x ∈ Submodule.span ℂ (Set.range (fun p : (Fin n → ℕ) × (Fin n × Fin 2 → Bool) => myMono n p.1 p.2)) := by
    rw [myMono_span_eq_top]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨e, s⟩, rfl⟩
    by_cases hlt : ∀ i : Fin n, e i < 2 * n
    · refine Submodule.subset_span ⟨(fun i => ⟨e i, hlt i⟩, s), rfl⟩
    · push Not at hlt
      rcases hlt with ⟨i, hi⟩
      have hov : myMono n e s ∈ myOverflow n := myMono_mem_myOverflow_of_ge e s i hi
      have h0 : (myOverflow n).mkQ (myMono n e s) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hov
      rw [h0]
      exact Submodule.zero_mem _
  | zero => simp
  | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

private noncomputable def site (n : ℕ) (i : Fin n) (t : ℕ × Bool × Bool) : SuperPolynomial n :=
  TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ t.1)
    ((if t.2.1 then myOddVariable n (i, 0) else 1) *
     (if t.2.2 then myOddVariable n (i, 1) else 1))

private lemma site_zero {n : ℕ} (i : Fin n) : site n i (0, false, false) = 1 := by
  simp [site, Algebra.TensorProduct.one_def]

private lemma myMono_eq_prod_site {n : ℕ} (e : Fin n → ℕ) (s : Fin n × Fin 2 → Bool) :
    myMono n e s = (List.ofFn fun i : Fin n => site n i (e i, s (i, 0), s (i, 1))).prod := by
  have h : ∀ (L : List (Fin n)),
      (L.map fun i => site n i (e i, s (i, 0), s (i, 1))).prod =
        TensorProduct.tmul ℂ (L.map fun i => (MvPolynomial.X i : Commuting n) ^ (e i)).prod
          (L.map fun i => siteFermion n i s).prod := by
    intro L
    induction L with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      change TensorProduct.tmul ℂ _ _ * TensorProduct.tmul ℂ _ _ = _
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      rfl
  have h1 := h (List.finRange n)
  have hp1 : (List.map (fun i => (MvPolynomial.X i : Commuting n) ^ (e i)) (List.finRange n)).prod =
      ∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (e i) := by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext i
    simp
  have hp2 : (List.map (fun i => siteFermion n i s) (List.finRange n)).prod = myBoxFermion n s := by
    unfold myBoxFermion
    rw [List.ofFn_eq_map]
    rfl
  rw [hp1, hp2] at h1
  rw [List.ofFn_eq_map]
  exact h1.symm

private lemma signedAction_site {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (i : Fin n) (t : ℕ × Bool × Bool) :
    signedAction σ s (site n i t) =
      (sign (s i) ^ (t.1 + t.2.1.toNat + t.2.2.toNat)) • site n (σ i) t := by
  dsimp [site]
  rw [signedAction_tmul, map_pow, MvPolynomial.aeval_X, map_mul]
  have hf0 : ExteriorAlgebra.map
      (LinearMap.pi fun j : Fin n × Fin 2 =>
        sign (s (σ.symm j.1)) • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ.symm j.1, j.2))
      (if t.2.1 then myOddVariable n (i, 0) else 1) =
      (sign (s i) ^ t.2.1.toNat) • (if t.2.1 then myOddVariable n (σ i, 0) else 1) := by
    cases t.2.1 <;> simp [signedAction_oddVariable]
  have hf1 : ExteriorAlgebra.map
      (LinearMap.pi fun j : Fin n × Fin 2 =>
        sign (s (σ.symm j.1)) • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ.symm j.1, j.2))
      (if t.2.2 then myOddVariable n (i, 1) else 1) =
      (sign (s i) ^ t.2.2.toNat) • (if t.2.2 then myOddVariable n (σ i, 1) else 1) := by
    cases t.2.2 <;> simp [signedAction_oddVariable]
  have hexp : sign (s i) ^ t.1 * (sign (s i) ^ t.2.1.toNat * sign (s i) ^ t.2.2.toNat) =
      sign (s i) ^ (t.1 + t.2.1.toNat + t.2.2.toNat) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hf0, hf1, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.smul_eq_C_mul,
    smul_mul_smul_comm, TensorProduct.smul_tmul, smul_smul, hexp, ← TensorProduct.tmul_smul]

private lemma signedAction_mono {n : ℕ} (s : Fin n → Bool)
    (e : Fin n → ℕ) (w : Fin n × Fin 2 → Bool) :
    signedAction (Equiv.refl _) s (myMono n e w) =
      (∏ i : Fin n, sign (s i) ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat)) • myMono n e w := by
  rw [myMono_eq_prod_site, map_list_prod]
  have hmap : (List.ofFn fun i : Fin n => site n i (e i, w (i, 0), w (i, 1))).map
      (signedAction (Equiv.refl _) s) =
      List.ofFn fun i : Fin n =>
        (sign (s i) ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat)) • site n i (e i, w (i, 0), w (i, 1)) := by
    rw [List.map_ofFn]
    congr 1
    ext i
    exact signedAction_site (Equiv.refl _) s i (e i, w (i, 0), w (i, 1))
  rw [hmap]
  have hprod : ∀ (L : List (Fin n)) (c : Fin n → ℂ) (g : Fin n → SuperPolynomial n),
      (L.map fun i => c i • g i).prod = (L.map c).prod • (L.map g).prod := by
    intro L c g
    induction L with
    | nil => simp
    | cons i L ih => simp [ih, smul_mul_smul_comm]
  rw [List.ofFn_eq_map]
  have h1 := hprod (List.finRange n)
    (fun i => sign (s i) ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat))
    (fun i => site n i (e i, w (i, 0), w (i, 1)))
  change (List.map (fun i => sign (s i) ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) •
    site n i (e i, w (i, 0), w (i, 1))) (List.finRange n)).prod = _
  rw [h1]
  congr 1
  rw [List.ofFn_eq_map]

private lemma avg_sign_mono_eq {n : ℕ} (e : Fin n → ℕ) (w : Fin n × Fin 2 → Bool) :
    (∑ s : Fin n → Bool, signedAction (Equiv.refl _) s (myMono n e w)) =
      if ∀ i : Fin n, Even (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) then
        (2 ^ n : ℂ) • myMono n e w
      else 0 := by
  simp_rw [signedAction_mono]
  rw [← Finset.sum_smul]
  have hsum : ∑ s : Fin n → Bool, ∏ i : Fin n, sign (s i) ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) =
      ∏ i : Fin n, ∑ b : Bool, sign b ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) :=
    (Fintype.prod_sum (fun i b => sign b ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat))).symm
  rw [hsum]
  by_cases hev : ∀ i : Fin n, Even (e i + (w (i, 0)).toNat + (w (i, 1)).toNat)
  · rw [if_pos hev]
    have hprod : ∏ i : Fin n, ∑ b : Bool, sign b ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) = (2 ^ n : ℂ) := by
      have hterm : ∀ i : Fin n, ∑ b : Bool, sign b ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) = 2 := by
        intro i
        obtain ⟨k, hk⟩ := hev i
        have hk2 : e i + (w (i, 0)).toNat + (w (i, 1)).toNat = 2 * k := by omega
        rw [hk2, Fintype.sum_bool, sign_pow_two_mul, sign_pow_two_mul]
        norm_num
      simp_rw [hterm]
      simp
    rw [hprod]
  · rw [if_neg hev]
    push Not at hev
    obtain ⟨i₀, hi₀⟩ := hev
    have hodd : Odd (e i₀ + (w (i₀, 0)).toNat + (w (i₀, 1)).toNat) := Nat.not_even_iff_odd.mp hi₀
    obtain ⟨k, hk⟩ := hodd
    have hzero : ∑ b : Bool, sign b ^ (e i₀ + (w (i₀, 0)).toNat + (w (i₀, 1)).toNat) = 0 := by
      rw [hk, Fintype.sum_bool, pow_succ, pow_succ, sign_pow_two_mul, sign_pow_two_mul]
      simp [sign]
    have hprod0 : ∏ i : Fin n, ∑ b : Bool, sign b ^ (e i + (w (i, 0)).toNat + (w (i, 1)).toNat) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [hprod0, zero_smul]

private def IsGoodTriple (t : ℕ × Bool × Bool) : Prop :=
  t ≠ (0, false, false) ∧ Even (t.1 + t.2.1.toNat + t.2.2.toNat)

private lemma site_singleton_mem_J {n : ℕ} (t : ℕ × Bool × Bool) (ht : IsGoodTriple t) :
    (∑ i : Fin n, site n i t) ∈ J n := by
  by_cases hge : 2 * n ≤ t.1
  · refine Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)
    have hpow : (MvPolynomial.X i : Commuting n) ^ t.1 =
        (MvPolynomial.X i : Commuting n) ^ (t.1 - 2 * n) * (MvPolynomial.X i : Commuting n) ^ (2 * n) := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have heq : site n i t =
        TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (t.1 - 2 * n)) (1 : Anticommuting n) *
          myBosonPower n i *
          TensorProduct.tmul ℂ (1 : Commuting n)
            ((if t.2.1 then myOddVariable n (i, 0) else 1) *
             (if t.2.2 then myOddVariable n (i, 1) else 1)) := by
      dsimp [site, myBosonPower]
      rw [mul_one, one_mul, one_mul, hpow]
    rw [heq]
    exact Submodule.subset_span ⟨i, _, _, rfl⟩
  · have hlt : t.1 < 2 * n := Nat.lt_of_not_ge hge
    refine Submodule.mem_sup_left ?_
    rcases t with ⟨a, b0, b1⟩
    rcases ht with ⟨hne, hev⟩
    dsimp only at hne hev hlt
    cases b0 <;> cases b1
    · simp only [Bool.toNat_false, add_zero] at hev
      obtain ⟨k, hk⟩ := hev
      have ha_pos : 0 < a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        exact hne rfl
      have hk_pos : 0 < k := by omega
      let r : ℕ := k - 1
      have hr : r < n := by omega
      have ha_eq : a = 2 * (r + 1) := by omega
      have hps : (∑ i : Fin n, site n i (a, false, false)) = myPowerSum n (0, ⟨r, hr⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [site, ha_eq]
      rw [hps]
      exact Submodule.subset_span ⟨1, 1, (0, ⟨r, hr⟩), by simp⟩
    · simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at hev
      have hodd : Odd a := by
        rw [Nat.odd_iff]
        obtain ⟨k, hk⟩ := hev
        omega
      obtain ⟨r, hr_eq⟩ := hodd
      have hr : r < n := by omega
      have hps : (∑ i : Fin n, site n i (a, false, true)) = myPowerSum n (2, ⟨r, hr⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [site, hr_eq]
      rw [hps]
      exact Submodule.subset_span ⟨1, 1, (2, ⟨r, hr⟩), by simp⟩
    · simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at hev
      have hodd : Odd a := by
        rw [Nat.odd_iff]
        obtain ⟨k, hk⟩ := hev
        omega
      obtain ⟨r, hr_eq⟩ := hodd
      have hr : r < n := by omega
      have hps : (∑ i : Fin n, site n i (a, true, false)) = myPowerSum n (1, ⟨r, hr⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [site, hr_eq]
      rw [hps]
      exact Submodule.subset_span ⟨1, 1, (1, ⟨r, hr⟩), by simp⟩
    · simp only [Bool.toNat_true] at hev
      have ha_even : Even a := by
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - 1, by omega⟩
      obtain ⟨r, hr_eq⟩ := ha_even
      have hr : r < n := by omega
      have ha_eq : a = 2 * r := by omega
      have hps : (∑ i : Fin n, site n i (a, true, true)) = myPowerSum n (3, ⟨r, hr⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [site, ha_eq]
      rw [hps]
      exact Submodule.subset_span ⟨1, 1, (3, ⟨r, hr⟩), by simp⟩

private def tripleSign (t₁ t₂ : ℕ × Bool × Bool) : ℂ :=
  if (t₁.2.1.toNat + t₁.2.2.toNat) * (t₂.2.1.toNat + t₂.2.2.toNat) % 2 = 0 then 1 else -1

private lemma site_mul_site_ne_sign {n : ℕ} {i j : Fin n} (_hij : i ≠ j) (t₁ t₂ : ℕ × Bool × Bool) :
    site n i t₁ * site n j t₂ = tripleSign t₁ t₂ • (site n j t₂ * site n i t₁) := by
  dsimp [site, tripleSign]
  change ((MvPolynomial.X i ^ t₁.1 * MvPolynomial.X j ^ t₂.1) ⊗ₜ[ℂ] _) = _
  rw [mul_comm ((MvPolynomial.X i : Commuting n) ^ t₁.1)]
  suffices hferm :
      ((if t₁.2.1 then myOddVariable n (i, 0) else 1) *
        (if t₁.2.2 then myOddVariable n (i, 1) else 1)) *
      ((if t₂.2.1 then myOddVariable n (j, 0) else 1) *
        (if t₂.2.2 then myOddVariable n (j, 1) else 1)) =
      (if (t₁.2.1.toNat + t₁.2.2.toNat) * (t₂.2.1.toNat + t₂.2.2.toNat) % 2 = 0 then (1 : ℂ) else -1) •
      (((if t₂.2.1 then myOddVariable n (j, 0) else 1) *
        (if t₂.2.2 then myOddVariable n (j, 1) else 1)) *
       ((if t₁.2.1 then myOddVariable n (i, 0) else 1) *
        (if t₁.2.2 then myOddVariable n (i, 1) else 1))) by
    rw [hferm, TensorProduct.tmul_smul]
  have s00 := oddVar_anticomm (i, 0) (j, 0)
  have s01 := oddVar_anticomm (i, 0) (j, 1)
  have s10 := oddVar_anticomm (i, 1) (j, 0)
  have s11 := oddVar_anticomm (i, 1) (j, 1)
  rcases t₁ with ⟨a₁, b0₁, b1₁⟩
  rcases t₂ with ⟨a₂, b0₂, b1₂⟩
  cases b0₁ <;> cases b1₁ <;> cases b0₂ <;> cases b1₂ <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte,
      mul_one, one_mul, add_zero, zero_add, mul_zero, zero_mul, Nat.zero_mod, Nat.reduceMod,
      Nat.one_ne_zero, one_smul, neg_smul, mul_assoc]
  · exact s11
  · exact s10
  · calc myOddVariable n (i, 1) * (myOddVariable n (j, 0) * myOddVariable n (j, 1))
        = (myOddVariable n (i, 1) * myOddVariable n (j, 0)) * myOddVariable n (j, 1) := by rw [mul_assoc]
      _ = (-(myOddVariable n (j, 0) * myOddVariable n (i, 1))) * myOddVariable n (j, 1) := by rw [s10]
      _ = -(myOddVariable n (j, 0) * (myOddVariable n (i, 1) * myOddVariable n (j, 1))) := by
          rw [neg_mul, mul_assoc]
      _ = -(myOddVariable n (j, 0) * (-(myOddVariable n (j, 1) * myOddVariable n (i, 1)))) := by rw [s11]
      _ = myOddVariable n (j, 0) * (myOddVariable n (j, 1) * myOddVariable n (i, 1)) := by
          rw [mul_neg, neg_neg]
  · exact s01
  · exact s00
  · calc myOddVariable n (i, 0) * (myOddVariable n (j, 0) * myOddVariable n (j, 1))
        = (myOddVariable n (i, 0) * myOddVariable n (j, 0)) * myOddVariable n (j, 1) := by rw [mul_assoc]
      _ = (-(myOddVariable n (j, 0) * myOddVariable n (i, 0))) * myOddVariable n (j, 1) := by rw [s00]
      _ = -(myOddVariable n (j, 0) * (myOddVariable n (i, 0) * myOddVariable n (j, 1))) := by
          rw [neg_mul, mul_assoc]
      _ = -(myOddVariable n (j, 0) * (-(myOddVariable n (j, 1) * myOddVariable n (i, 0)))) := by rw [s01]
      _ = myOddVariable n (j, 0) * (myOddVariable n (j, 1) * myOddVariable n (i, 0)) := by
          rw [mul_neg, neg_neg]
  · calc myOddVariable n (i, 0) * (myOddVariable n (i, 1) * myOddVariable n (j, 1))
        = myOddVariable n (i, 0) * (-(myOddVariable n (j, 1) * myOddVariable n (i, 1))) := by rw [s11]
      _ = -((myOddVariable n (i, 0) * myOddVariable n (j, 1)) * myOddVariable n (i, 1)) := by
          rw [mul_neg, mul_assoc]
      _ = -((-(myOddVariable n (j, 1) * myOddVariable n (i, 0))) * myOddVariable n (i, 1)) := by rw [s01]
      _ = myOddVariable n (j, 1) * (myOddVariable n (i, 0) * myOddVariable n (i, 1)) := by
          rw [neg_mul, neg_neg, mul_assoc]
  · calc myOddVariable n (i, 0) * (myOddVariable n (i, 1) * myOddVariable n (j, 0))
        = myOddVariable n (i, 0) * (-(myOddVariable n (j, 0) * myOddVariable n (i, 1))) := by rw [s10]
      _ = -((myOddVariable n (i, 0) * myOddVariable n (j, 0)) * myOddVariable n (i, 1)) := by
          rw [mul_neg, mul_assoc]
      _ = -((-(myOddVariable n (j, 0) * myOddVariable n (i, 0))) * myOddVariable n (i, 1)) := by rw [s00]
      _ = myOddVariable n (j, 0) * (myOddVariable n (i, 0) * myOddVariable n (i, 1)) := by
          rw [neg_mul, neg_neg, mul_assoc]
  · calc myOddVariable n (i, 0) * (myOddVariable n (i, 1) * (myOddVariable n (j, 0) * myOddVariable n (j, 1)))
        = myOddVariable n (i, 0) * ((myOddVariable n (i, 1) * myOddVariable n (j, 0)) * myOddVariable n (j, 1)) := by
          rw [← mul_assoc (myOddVariable n (i, 1))]
      _ = myOddVariable n (i, 0) * ((-(myOddVariable n (j, 0) * myOddVariable n (i, 1))) * myOddVariable n (j, 1)) := by
          rw [s10]
      _ = myOddVariable n (i, 0) * (-(myOddVariable n (j, 0) * (myOddVariable n (i, 1) * myOddVariable n (j, 1)))) := by
          rw [neg_mul, mul_assoc]
      _ = myOddVariable n (i, 0) * (-(myOddVariable n (j, 0) * (-(myOddVariable n (j, 1) * myOddVariable n (i, 1))))) := by
          rw [s11]
      _ = (myOddVariable n (i, 0) * myOddVariable n (j, 0)) * (myOddVariable n (j, 1) * myOddVariable n (i, 1)) := by
          simp only [mul_neg, neg_neg, mul_assoc]
      _ = (-(myOddVariable n (j, 0) * myOddVariable n (i, 0))) * (myOddVariable n (j, 1) * myOddVariable n (i, 1)) := by
          rw [s00]
      _ = -(myOddVariable n (j, 0) * ((myOddVariable n (i, 0) * myOddVariable n (j, 1)) * myOddVariable n (i, 1))) := by
          rw [neg_mul, mul_assoc, mul_assoc]
      _ = -(myOddVariable n (j, 0) * ((-(myOddVariable n (j, 1) * myOddVariable n (i, 0))) * myOddVariable n (i, 1))) := by
          rw [s01]
      _ = myOddVariable n (j, 0) * (myOddVariable n (j, 1) * (myOddVariable n (i, 0) * myOddVariable n (i, 1))) := by
          rw [neg_mul, mul_neg, neg_neg, mul_assoc]

private def tripleMulCoeff (t₁ t₂ : ℕ × Bool × Bool) : ℂ :=
  if (t₁.2.1 && t₂.2.1) || (t₁.2.2 && t₂.2.2) then 0
  else if t₁.2.2 && t₂.2.1 then -1 else 1

private def tripleMulVal (t₁ t₂ : ℕ × Bool × Bool) : ℕ × Bool × Bool :=
  if (t₁.2.1 && t₂.2.1) || (t₁.2.2 && t₂.2.2) then (1, false, true)
  else (t₁.1 + t₂.1, t₁.2.1 || t₂.2.1, t₁.2.2 || t₂.2.2)

private lemma tripleMulVal_good {t₁ t₂ : ℕ × Bool × Bool}
    (ht₁ : IsGoodTriple t₁) (ht₂ : IsGoodTriple t₂) :
    IsGoodTriple (tripleMulVal t₁ t₂) := by
  rcases t₁ with ⟨a₁, b0₁, b1₁⟩
  rcases t₂ with ⟨a₂, b0₂, b1₂⟩
  have h1 := ht₁.2; have h2 := ht₂.2
  rw [Nat.even_iff] at h1 h2
  dsimp only [tripleMulVal, IsGoodTriple]
  simp only [Nat.even_iff]
  cases b0₁ <;> cases b1₁ <;> cases b0₂ <;> cases b1₂ <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte, Bool.toNat_false, Bool.toNat_true, add_zero] at h1 h2 ⊢
  · refine ⟨?_, by omega⟩
    intro h
    have : a₁ + a₂ = 0 := by simpa using h
    have : a₁ = 0 := by omega
    exact ht₁.1 (by simp [this])
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by omega⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩

private lemma site_mul_site_eq {n : ℕ} (i : Fin n) (t₁ t₂ : ℕ × Bool × Bool) :
    site n i t₁ * site n i t₂ = tripleMulCoeff t₁ t₂ • site n i (tripleMulVal t₁ t₂) := by
  rcases t₁ with ⟨a₁, b0₁, b1₁⟩
  rcases t₂ with ⟨a₂, b0₂, b1₂⟩
  have hmul : site n i (a₁, b0₁, b1₁) * site n i (a₂, b0₂, b1₂) =
      TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (a₁ + a₂))
        (((if b0₁ then myOddVariable n (i, 0) else 1) * (if b1₁ then myOddVariable n (i, 1) else 1)) *
         ((if b0₂ then myOddVariable n (i, 0) else 1) * (if b1₂ then myOddVariable n (i, 1) else 1))) := by
    dsimp [site]
    rw [pow_add]
  have hswap : myOddVariable n (i, 1) * myOddVariable n (i, 0) = -(myOddVariable n (i, 0) * myOddVariable n (i, 1)) :=
    oddVar_anticomm (i, 1) (i, 0)
  have hz0 : myOddVariable n (i, 0) * myOddVariable n (i, 0) = 0 := oddVar_sq_zero _
  have hz1 : myOddVariable n (i, 1) * myOddVariable n (i, 1) = 0 := oddVar_sq_zero _
  rw [hmul]
  dsimp only [tripleMulCoeff, tripleMulVal, site]
  cases b0₁ <;> cases b1₁ <;> cases b0₂ <;> cases b1₂ <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte, mul_one, one_mul, one_smul, zero_smul]
  · rw [hz1, TensorProduct.tmul_zero]
  · rw [hswap, TensorProduct.tmul_neg, ← neg_one_smul ℂ]
  · have h0 : myOddVariable n (i, 1) * (myOddVariable n (i, 0) * myOddVariable n (i, 1)) = 0 := by
      rw [← mul_assoc, hswap, neg_mul, mul_assoc, hz1, mul_zero, neg_zero]
    rw [h0, TensorProduct.tmul_zero]
  · rw [hz0, TensorProduct.tmul_zero]
  · rw [← mul_assoc, hz0, zero_mul, TensorProduct.tmul_zero]
  · rw [mul_assoc, hz1, mul_zero, TensorProduct.tmul_zero]
  · have h0 : myOddVariable n (i, 0) * myOddVariable n (i, 1) * myOddVariable n (i, 0) = 0 := by
      rw [mul_assoc, hswap, mul_neg, ← mul_assoc, hz0, zero_mul, neg_zero]
    rw [h0, TensorProduct.tmul_zero]
  · have h0 : (myOddVariable n (i, 0) * myOddVariable n (i, 1)) *
        (myOddVariable n (i, 0) * myOddVariable n (i, 1)) = 0 := by
      calc (myOddVariable n (i, 0) * myOddVariable n (i, 1)) *
            (myOddVariable n (i, 0) * myOddVariable n (i, 1))
          = myOddVariable n (i, 0) * (myOddVariable n (i, 1) * myOddVariable n (i, 0)) *
              myOddVariable n (i, 1) := by rw [mul_assoc, mul_assoc, mul_assoc]
        _ = myOddVariable n (i, 0) * (-(myOddVariable n (i, 0) * myOddVariable n (i, 1))) *
              myOddVariable n (i, 1) := by rw [hswap]
        _ = -((myOddVariable n (i, 0) * myOddVariable n (i, 0)) *
              (myOddVariable n (i, 1) * myOddVariable n (i, 1))) := by
              rw [mul_neg, neg_mul, mul_assoc, mul_assoc, mul_assoc]
        _ = 0 := by rw [hz0, zero_mul, neg_zero]
    rw [h0, TensorProduct.tmul_zero]

private noncomputable def injSum (n : ℕ) (ts : List (ℕ × Bool × Bool)) : SuperPolynomial n :=
  ∑ f : Fin ts.length ↪ Fin n,
    (List.ofFn fun r : Fin ts.length => site n (f r) ts[r]).prod

private noncomputable def embSnocEquiv (m n : ℕ) :
    (Σ f : Fin m ↪ Fin n, {j : Fin n // j ∉ Set.range f}) ≃ (Fin (m + 1) ↪ Fin n) where
  toFun p := Fin.Embedding.snoc p.1 p.2.2
  invFun g :=
    ⟨Fin.Embedding.init g,
      ⟨g (Fin.last m), fun ⟨r, hr⟩ => absurd (g.injective hr) (Fin.castSucc_lt_last r).ne⟩⟩
  left_inv p := by
    rcases p with ⟨f, j, hj⟩
    have hfst : Fin.Embedding.init (Fin.Embedding.snoc f hj) = f := Fin.Embedding.init_snoc f hj
    refine Sigma.ext hfst ?_
    refine (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hfst])).mpr ?_
    exact Fin.Embedding.snoc_last
  right_inv g := by
    refine Function.Embedding.ext fun i => ?_
    rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
    · exact Fin.Embedding.snoc_castSucc
    · exact Fin.Embedding.snoc_last

private lemma site_comm_list {n k : ℕ} (ts' : List (ℕ × Bool × Bool)) (hts' : ts'.length = k)
    (t : ℕ × Bool × Bool) (r₀ : Fin k) (L : List (Fin k)) (hr₀ : r₀ ∉ L) :
    ∃ ε : ℂ, ∀ f : Fin k ↪ Fin n,
      (L.map fun r => site n (f r) ts'[r]).prod * site n (f r₀) t =
        ε • (site n (f r₀) t * (L.map fun r => site n (f r) ts'[r]).prod) := by
  induction L with
  | nil => exact ⟨1, fun f => by simp⟩
  | cons r L ih =>
    have hr_ne : r ≠ r₀ := fun h => hr₀ (by simp [h])
    have hr₀L : r₀ ∉ L := fun h => hr₀ (by simp [h])
    obtain ⟨ε₂, hih⟩ := ih hr₀L
    refine ⟨tripleSign ts'[r] t * ε₂, fun f => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    calc (site n (f r) ts'[r] * (L.map fun r' => site n (f r') ts'[r']).prod) * site n (f r₀) t
        = site n (f r) ts'[r] *
            ((L.map fun r' => site n (f r') ts'[r']).prod * site n (f r₀) t) := by rw [mul_assoc]
      _ = site n (f r) ts'[r] *
            (ε₂ • (site n (f r₀) t * (L.map fun r' => site n (f r') ts'[r']).prod)) := by rw [hih f]
      _ = ε₂ • ((site n (f r) ts'[r] * site n (f r₀) t) *
            (L.map fun r' => site n (f r') ts'[r']).prod) := by
            rw [mul_smul_comm, mul_assoc]
      _ = ε₂ • ((tripleSign ts'[r] t • (site n (f r₀) t * site n (f r) ts'[r])) *
            (L.map fun r' => site n (f r') ts'[r']).prod) := by
            rw [site_mul_site_ne_sign (f.injective.ne hr_ne)]
      _ = (tripleSign ts'[r] t * ε₂) •
            (site n (f r₀) t * (site n (f r) ts'[r] * (L.map fun r' => site n (f r') ts'[r']).prod)) := by
            rw [smul_mul_assoc, smul_smul, mul_comm ε₂, mul_assoc]

private lemma injSum_partA (n : ℕ) (ts' ts : List (ℕ × Bool × Bool)) (t : ℕ × Bool × Bool)
    (hts_eq : ts = ts' ++ [t]) :
    (∑ f : Fin ts'.length ↪ Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
        (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t) =
      injSum n ts := by
  have hsig : (∑ f : Fin ts'.length ↪ Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
        (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t) =
      ∑ p : (Σ f : Fin ts'.length ↪ Fin n, {j : Fin n // j ∉ Set.range f}),
        (List.ofFn fun r : Fin ts'.length => site n (p.1 r) ts'[r]).prod * site n p.2.1 t := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_subtype (Finset.univ.filter fun j => j ∉ Set.range f)
      (fun j => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
      (fun j => (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t)]
  rw [hsig]
  let castEmb : (Fin (ts'.length + 1) ↪ Fin n) ≃ (Fin ts.length ↪ Fin n) :=
    Equiv.embeddingCongr (Fin.castOrderIso (by rw [hts_eq]; simp)).toEquiv (Equiv.refl _)
  let E := (embSnocEquiv ts'.length n).trans castEmb
  unfold injSum
  refine Fintype.sum_equiv E _ _ fun ⟨f, j, hj⟩ => ?_
  have hsnoc : (List.ofFn fun r : Fin ts.length =>
        site n (E ⟨f, j, hj⟩ r) ts[r]) =
      (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]) ++ [site n j t] := by
    apply List.ext_getElem
    · simp [hts_eq]
    · intro idx h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.getElem_singleton]
      by_cases hidx : idx < ts'.length
      · have hidx' : idx < (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).length := by
          rw [List.length_ofFn]; exact hidx
        rw [dif_pos hidx']
        have hval : (E ⟨f, j, hj⟩ ⟨idx, by rw [hts_eq, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hidx⟩) = f ⟨idx, hidx⟩ := by
          have hcast : (⟨idx, by rw [hts_eq, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hidx⟩ : Fin ts.length) =
              Fin.cast (by simp [hts_eq]) (Fin.castSucc ⟨idx, hidx⟩) := rfl
          rw [hcast]
          dsimp [E, castEmb]
          have harg : (Fin.castOrderIso (by rw [hts_eq]; simp : ts'.length + 1 = ts.length)).toEquiv.symm
              (Fin.cast (by simp [hts_eq]) (Fin.castSucc ⟨idx, hidx⟩)) = Fin.castSucc ⟨idx, hidx⟩ := Fin.ext rfl
          change (embSnocEquiv ts'.length n ⟨f, j, hj⟩)
              ((Fin.castOrderIso (by rw [hts_eq]; simp : ts'.length + 1 = ts.length)).toEquiv.symm
                (Fin.cast (by simp [hts_eq]) (Fin.castSucc ⟨idx, hidx⟩))) = f ⟨idx, hidx⟩
          rw [harg]
          dsimp only [embSnocEquiv]
          exact Fin.Embedding.snoc_castSucc (x := f) (a := j) (ha := hj) (i := ⟨idx, hidx⟩)
        rw [hval]
        congr 1
        simp only [hts_eq]
        exact List.getElem_append_left hidx
      · have hidx' : ¬ idx < (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).length := by
          rw [List.length_ofFn]; exact hidx
        rw [dif_neg hidx']
        have hlen_ts : ts.length = ts'.length + 1 := by simp [hts_eq]
        have h1' : idx < ts.length := by simpa [List.length_ofFn] using h1
        have hidx_eq : idx = ts'.length := by omega
        subst hidx_eq
        have hval : (E ⟨f, j, hj⟩ ⟨ts'.length, h1'⟩) = j := by
          have hlast : (⟨ts'.length, h1'⟩ : Fin ts.length) =
              Fin.cast (by simp [hts_eq]) (Fin.last ts'.length) := rfl
          rw [hlast]
          dsimp [E, castEmb]
          have harg : (Fin.castOrderIso (by rw [hts_eq]; simp : ts'.length + 1 = ts.length)).toEquiv.symm
              (Fin.cast (by simp [hts_eq]) (Fin.last ts'.length)) = Fin.last ts'.length := Fin.ext rfl
          change (embSnocEquiv ts'.length n ⟨f, j, hj⟩)
              ((Fin.castOrderIso (by rw [hts_eq]; simp : ts'.length + 1 = ts.length)).toEquiv.symm
                (Fin.cast (by simp [hts_eq]) (Fin.last ts'.length))) = j
          rw [harg]
          dsimp only [embSnocEquiv]
          exact Fin.Embedding.snoc_last (x := f) (a := j) (ha := hj)
        rw [hval]
        congr 1
        simp [hts_eq]
  rw [hsnoc, List.prod_append, List.prod_singleton]

private lemma injSum_partB_summand (n : ℕ) (ts' : List (ℕ × Bool × Bool))
    (t : ℕ × Bool × Bool) (r₀ : Fin ts'.length)
    (hIH : injSum n (ts'.set r₀.val (tripleMulVal ts'[r₀] t)) ∈ J n) :
    (∑ f : Fin ts'.length ↪ Fin n,
        (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t) ∈ J n := by
  have hmem : r₀ ∈ List.finRange ts'.length := List.mem_finRange r₀
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  have hnodup := List.nodup_finRange ts'.length
  rw [hsplit] at hnodup
  have hr₀L2 : r₀ ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hr₀L1 : r₀ ∉ L₁ := fun h => (List.nodup_append.mp hnodup).2.2 r₀ h r₀ (by simp) rfl
  obtain ⟨ε, hε⟩ := site_comm_list (n := n) ts' rfl t r₀ L₂ hr₀L2
  let t' := tripleMulVal ts'[r₀] t
  let c := tripleMulCoeff ts'[r₀] t
  let ts_new := ts'.set r₀.val t'
  have hts_new_eq : ts_new.length = ts'.length := by simp [ts_new]
  have hts_new_eq' : ts'.length = ts_new.length := hts_new_eq.symm
  have hterm : ∀ f : Fin ts'.length ↪ Fin n,
      (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t =
        (ε * c) • (List.ofFn fun r : Fin ts_new.length => site n (f (Fin.cast hts_new_eq r)) ts_new[r]).prod := by
    intro f
    have hprod1 : (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod =
        (L₁.map fun r => site n (f r) ts'[r]).prod *
          (site n (f r₀) ts'[r₀] * (L₂.map fun r => site n (f r) ts'[r]).prod) := by
      rw [List.ofFn_eq_map, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have hprod2 : (List.ofFn fun r : Fin ts_new.length => site n (f (Fin.cast hts_new_eq r)) ts_new[r]).prod =
        (L₁.map fun r => site n (f r) ts'[r]).prod *
          (site n (f r₀) t' * (L₂.map fun r => site n (f r) ts'[r]).prod) := by
      let ts_at : Fin ts'.length → ℕ × Bool × Bool := fun r => if r = r₀ then t' else ts'[r]
      have heq_fn : (List.ofFn fun r : Fin ts_new.length => site n (f (Fin.cast hts_new_eq r)) ts_new[r]) =
          List.ofFn fun r : Fin ts'.length => site n (f r) (ts_at r) := by
        apply List.ext_getElem
        · simp [hts_new_eq]
        · intro idx h1 h2
          simp only [List.getElem_ofFn]
          congr 1
          have hidx_ts' : idx < ts'.length := by simpa [List.length_ofFn] using h2
          by_cases hidx : idx = r₀.val
          · have hidx_eq : (⟨idx, hidx_ts'⟩ : Fin ts'.length) = r₀ := Fin.ext hidx
            have hr_eq : ts_at ⟨idx, hidx_ts'⟩ = t' := if_pos hidx_eq
            rw [hr_eq]
            have h1' : idx < (ts'.set r₀.val t').length := by simpa [List.length_ofFn, ts_new] using h1
            change (ts'.set r₀.val t')[idx]'h1' = t'
            subst hidx
            exact List.getElem_set_self h1'
          · have hidx_ne : (⟨idx, hidx_ts'⟩ : Fin ts'.length) ≠ r₀ := fun h => hidx (congrArg Fin.val h)
            have hr_ne : ts_at ⟨idx, hidx_ts'⟩ = ts'[idx] := if_neg hidx_ne
            rw [hr_ne]
            have h1' : idx < (ts'.set r₀.val t').length := by simpa [List.length_ofFn, ts_new] using h1
            change (ts'.set r₀.val t')[idx]'h1' = ts'[idx]
            exact List.getElem_set_ne (Ne.symm hidx) h1'
      rw [heq_fn, List.ofFn_eq_map, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      have hL1 : L₁.map (fun r => site n (f r) (ts_at r)) =
          L₁.map (fun r => site n (f r) ts'[r]) := by
        refine List.map_congr_left fun r hr => ?_
        have hne : r ≠ r₀ := fun h => hr₀L1 (h ▸ hr)
        simp [ts_at, hne]
      have hL2 : L₂.map (fun r => site n (f r) (ts_at r)) =
          L₂.map (fun r => site n (f r) ts'[r]) := by
        refine List.map_congr_left fun r hr => ?_
        have hne : r ≠ r₀ := fun h => hr₀L2 (h ▸ hr)
        simp [ts_at, hne]
      have hr0 : ts_at r₀ = t' := if_pos rfl
      rw [hL1, hL2, hr0]
    rw [hprod1, hprod2]
    calc ((L₁.map fun r => site n (f r) ts'[r]).prod *
            (site n (f r₀) ts'[r₀] * (L₂.map fun r => site n (f r) ts'[r]).prod)) * site n (f r₀) t
        = (L₁.map fun r => site n (f r) ts'[r]).prod *
            (site n (f r₀) ts'[r₀] *
              ((L₂.map fun r => site n (f r) ts'[r]).prod * site n (f r₀) t)) := by
            rw [mul_assoc, mul_assoc]
      _ = (L₁.map fun r => site n (f r) ts'[r]).prod *
            (site n (f r₀) ts'[r₀] *
              (ε • (site n (f r₀) t * (L₂.map fun r => site n (f r) ts'[r]).prod))) := by rw [hε f]
      _ = ε • ((L₁.map fun r => site n (f r) ts'[r]).prod *
            ((site n (f r₀) ts'[r₀] * site n (f r₀) t) *
              (L₂.map fun r => site n (f r) ts'[r]).prod)) := by
            rw [mul_smul_comm, mul_smul_comm, mul_assoc]
      _ = ε • ((L₁.map fun r => site n (f r) ts'[r]).prod *
            ((c • site n (f r₀) t') *
              (L₂.map fun r => site n (f r) ts'[r]).prod)) := by
            rw [site_mul_site_eq]
      _ = (ε * c) • ((L₁.map fun r => site n (f r) ts'[r]).prod *
            (site n (f r₀) t' * (L₂.map fun r => site n (f r) ts'[r]).prod)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp_rw [hterm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ (ε * c) ?_
  let castE : (Fin ts'.length ↪ Fin n) ≃ (Fin ts_new.length ↪ Fin n) :=
    Equiv.embeddingCongr (Fin.castOrderIso hts_new_eq').toEquiv (Equiv.refl _)
  have hsum_eq : (∑ f : Fin ts'.length ↪ Fin n,
        (List.ofFn fun r : Fin ts_new.length => site n (f (Fin.cast hts_new_eq r)) ts_new[r]).prod) =
      injSum n ts_new := by
    unfold injSum
    refine Fintype.sum_equiv castE _ _ fun f => ?_
    congr 1
  rw [hsum_eq]
  exact hIH

private lemma injSum_mem_J (n : ℕ) :
    ∀ (k : ℕ) (ts : List (ℕ × Bool × Bool)),
      ts.length = k → 1 ≤ k → (∀ t ∈ ts, IsGoodTriple t) → injSum n ts ∈ J n := by
  intro k
  induction k with
  | zero => intro _ _ hk _; omega
  | succ k ih =>
    intro ts hlen hk hgood
    by_cases hk0 : k = 0
    · subst hk0
      have hts_len : ts.length = 1 := hlen
      rcases ts with _ | ⟨t, _ | _⟩ <;> simp at hts_len
      have hsum : injSum n [t] = ∑ i : Fin n, site n i t := by
        unfold injSum
        let e : (Fin 1 ↪ Fin n) ≃ Fin n :=
          { toFun := fun f => f 0
            invFun := fun i => ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
            left_inv := fun f => by ext x; rw [Subsingleton.elim x 0]; rfl
            right_inv := fun i => rfl }
        refine Fintype.sum_equiv e _ _ fun f => ?_
        simp [e, List.ofFn_succ]
      rw [hsum]
      exact site_singleton_mem_J t (hgood t (by simp))
    · have hk_ge : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hne_ts : ts ≠ [] := by intro h; subst h; simp at hlen
      let ts' := ts.dropLast
      let t := ts.getLast hne_ts
      have hts_eq : ts = ts' ++ [t] := (List.dropLast_append_getLast hne_ts).symm
      have hts'_len : ts'.length = k := by simp [ts', hlen]
      have hgood' : ∀ x ∈ ts', IsGoodTriple x := fun x hx =>
        hgood x (hts_eq ▸ List.mem_append_left [t] hx)
      have hgood_t : IsGoodTriple t := hgood t (hts_eq ▸ by simp)
      have hsing : (∑ j : Fin n, site n j t) ∈ J n := site_singleton_mem_J t hgood_t
      have hprod_mem : injSum n ts' * (∑ j : Fin n, site n j t) ∈ J n :=
        J_mul_left _ hsing
      have hdecomp : injSum n ts' * (∑ j : Fin n, site n j t) =
          (∑ f : Fin ts'.length ↪ Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
            (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t) +
          ∑ r₀ : Fin ts'.length, ∑ f : Fin ts'.length ↪ Fin n,
            (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t := by
        rw [injSum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hinner : ∀ f : Fin ts'.length ↪ Fin n,
            (∑ j : Fin n, (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t) =
              (∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
                (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t) +
              ∑ r₀ : Fin ts'.length,
                (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t := by
          intro f
          have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (fun j => j ∉ Set.range f)
            (fun j => (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n j t)
          rw [← hsplit]
          congr 1
          have hfilt : Finset.univ.filter (fun j => ¬ j ∉ Set.range f) = Finset.univ.image f := by
            ext j; simp
          rw [hfilt, Finset.sum_image (fun a _ b _ h => f.injective h)]
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      have hpartA := injSum_partA n ts' ts t hts_eq
      have hpartB : (∑ r₀ : Fin ts'.length, ∑ f : Fin ts'.length ↪ Fin n,
            (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t) ∈ J n := by
        refine Submodule.sum_mem _ fun r₀ _ => injSum_partB_summand n ts' t r₀ ?_
        let ts_new := ts'.set r₀.val (tripleMulVal ts'[r₀] t)
        have hlen_new : ts_new.length = k := by simp [ts_new, hts'_len]
        have hgood_new : ∀ x ∈ ts_new, IsGoodTriple x := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi' : i < ts'.length := by simpa [ts_new] using hi
          by_cases hir : i = r₀.val
          · subst hir
            simp only [ts_new, List.getElem_set_self]
            exact tripleMulVal_good (hgood' ts'[r₀] (List.getElem_mem _)) hgood_t
          · simp only [ts_new, List.getElem_set_ne (Ne.symm hir)]
            exact hgood' ts'[i] (List.getElem_mem hi')
        exact ih ts_new hlen_new hk_ge hgood_new
      have hsub : injSum n ts =
          injSum n ts' * (∑ j : Fin n, site n j t) -
            ∑ r₀ : Fin ts'.length, ∑ f : Fin ts'.length ↪ Fin n,
              (List.ofFn fun r : Fin ts'.length => site n (f r) ts'[r]).prod * site n (f r₀) t := by
        rw [hdecomp, hpartA, add_sub_cancel_right]
      rw [hsub]
      exact Submodule.sub_mem _ hprod_mem hpartB

private lemma perm_sum_mono_mem_J {n : ℕ} (e : Fin n → ℕ) (w : Fin n × Fin 2 → Bool)
    (hne : ¬ (e = 0 ∧ w = fun _ => false))
    (hev : ∀ i : Fin n, Even (e i + (w (i, 0)).toNat + (w (i, 1)).toNat)) :
    (∑ σ : Equiv.Perm (Fin n), signedAction σ (fun _ => false) (myMono n e w)) ∈ J n := by
  let L : List (Fin n) := (List.finRange n).filter (fun i => decide ((e i, w (i, 0), w (i, 1)) ≠ (0, false, false)))
  have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
  have hL_ne : L ≠ [] := by
    intro h0
    apply hne
    have hall : ∀ i : Fin n, (e i, w (i, 0), w (i, 1)) = (0, false, false) := by
      intro i
      by_contra h
      have hi : i ∈ L := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩
      rw [h0] at hi
      simp at hi
    constructor
    · ext i; exact congrArg Prod.fst (hall i)
    · ext ⟨i, k⟩
      fin_cases k
      · exact congrArg (fun p => p.2.1) (hall i)
      · exact congrArg (fun p => p.2.2) (hall i)
  have hmono_L : myMono n e w = (L.map fun i => site n i (e i, w (i, 0), w (i, 1))).prod := by
    rw [myMono_eq_prod_site, List.ofFn_eq_map]
    have hgen : ∀ (xs : List (Fin n)),
        (xs.map fun i => site n i (e i, w (i, 0), w (i, 1))).prod =
          ((xs.filter fun i => decide ((e i, w (i, 0), w (i, 1)) ≠ (0, false, false))).map
            fun i => site n i (e i, w (i, 0), w (i, 1))).prod := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        by_cases hi : (e i, w (i, 0), w (i, 1)) = (0, false, false)
        · rw [List.map_cons, List.prod_cons, hi, site_zero, one_mul, ih,
            List.filter_cons_of_neg (by simp [hi])]
        · rw [List.map_cons, List.prod_cons, ih, List.filter_cons_of_pos (by simp [hi]),
            List.map_cons, List.prod_cons]
    exact hgen (List.finRange n)
  let k := L.length
  have hk_pos : 1 ≤ k := List.length_pos_of_ne_nil hL_ne
  let g₀ : Fin k ↪ Fin n :=
    ⟨fun r => L[r], fun a b hab => Fin.ext (List.Nodup.getElem_inj_iff hL_nodup |>.mp hab)⟩
  let ts : List (ℕ × Bool × Bool) := L.map fun i => (e i, w (i, 0), w (i, 1))
  have hts_len : ts.length = k := by simp [ts, k]
  have hts_good : ∀ t ∈ ts, IsGoodTriple t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hmem := (List.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at hmem
    exact ⟨hmem, hev i⟩
  have haction : ∀ σ : Equiv.Perm (Fin n),
      signedAction σ (fun _ => false) (myMono n e w) =
        (List.ofFn fun r : Fin ts.length => site n (σ (g₀ (Fin.cast hts_len r))) ts[r]).prod := by
    intro σ
    rw [hmono_L, map_list_prod]
    have hL_ofFn : L = List.ofFn g₀ := by
      apply List.ext_getElem
      · simp [k]
      · intro i _ _; simp [g₀]
    conv_lhs => rw [hL_ofFn, List.map_ofFn, List.map_ofFn]
    have hmap : (List.ofFn fun r : Fin k => signedAction σ (fun _ => false) (site n (g₀ r) (e (g₀ r), w (g₀ r, 0), w (g₀ r, 1)))) =
        List.ofFn fun r : Fin ts.length => site n (σ (g₀ (Fin.cast hts_len r))) ts[r] := by
      apply List.ext_getElem
      · simp [hts_len]
      · intro r hr1 hr2
        simp only [List.getElem_ofFn]
        rw [signedAction_site]
        have hs0 : sign (false : Bool) = 1 := rfl
        simp only [hs0, one_pow, one_smul]
        congr 1
        simp [ts, g₀]
    exact congrArg List.prod hmap
  simp_rw [haction]
  let φ : Equiv.Perm (Fin n) → (Fin ts.length ↪ Fin n) :=
    fun σ => ⟨fun r => σ (g₀ (Fin.cast hts_len r)), fun a b hab => Fin.cast_injective _ (g₀.injective (σ.injective hab))⟩
  have hfiber : ∀ f : Fin ts.length ↪ Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = f).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = φ 1).card := by
    intro f
    let g₁ : Fin ts.length ↪ Fin n := φ 1
    let a := Equiv.ofInjective g₁ g₁.injective
    let b := Equiv.ofInjective f f.injective
    let τ : Equiv.Perm (Fin n) := (a.symm.trans b).extendSubtype
    have hτ : ∀ r : Fin ts.length, τ (g₁ r) = f r := fun r => by
      dsimp [τ]
      rw [Equiv.extendSubtype_apply_of_mem _ (g₁ r) ⟨r, rfl⟩]
      change (b (a.symm (a r))).val = f r
      rw [a.symm_apply_apply]
      rfl
    have hbij : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ σ = f) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ σ = φ 1)).image (τ * ·) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hσ
        refine ⟨τ⁻¹ * σ, ?_, by simp⟩
        ext r
        have h1 : τ (g₁ r) = f r := hτ r
        have h2 : φ σ r = f r := by rw [hσ]
        have h1' : τ (g₀ (Fin.cast hts_len r)) = f r := h1
        have h2' : σ (g₀ (Fin.cast hts_len r)) = f r := h2
        have heq : τ ((τ⁻¹ * σ) (g₀ (Fin.cast hts_len r))) = τ (g₀ (Fin.cast hts_len r)) := by
          simp [h1', h2']
        have h3 : (τ⁻¹ * σ) (g₀ (Fin.cast hts_len r)) = g₀ (Fin.cast hts_len r) := τ.injective heq
        exact congrArg Fin.val h3
      · rintro ⟨σ', hσ', rfl⟩
        ext r
        have h1 : φ σ' r = g₁ r := by rw [hσ']
        have h1' : σ' (g₀ (Fin.cast hts_len r)) = g₀ (Fin.cast hts_len r) := h1
        have h2' : (τ * σ') (g₀ (Fin.cast hts_len r)) = f r := by
          change τ (σ' (g₀ (Fin.cast hts_len r))) = f r
          rw [h1']
          exact hτ r
        exact congrArg Fin.val h2'
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective τ)]
  let c₀ : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = φ 1).card
  have hsum_eq : (∑ σ : Equiv.Perm (Fin n),
        (List.ofFn fun r : Fin ts.length => site n (σ (g₀ (Fin.cast hts_len r))) ts[r]).prod) =
      (c₀ : ℂ) • injSum n ts := by
    have h1 : (∑ σ : Equiv.Perm (Fin n),
          (List.ofFn fun r : Fin ts.length => site n (σ (g₀ (Fin.cast hts_len r))) ts[r]).prod) =
        ∑ σ : Equiv.Perm (Fin n),
          (List.ofFn fun r : Fin ts.length => site n (φ σ r) ts[r]).prod := rfl
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ) (fun _ _ => Finset.mem_univ _)]
    have hfib_sum : ∀ f : Fin ts.length ↪ Fin n,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ σ = f),
          (List.ofFn fun r : Fin ts.length => site n (φ σ r) ts[r]).prod) =
        (c₀ : ℂ) • (List.ofFn fun r : Fin ts.length => site n (f r) ts[r]).prod := by
      intro f
      have heq : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ σ = f),
          (List.ofFn fun r : Fin ts.length => site n (φ σ r) ts[r]).prod =
            (List.ofFn fun r : Fin ts.length => site n (f r) ts[r]).prod := by
        intro σ hσ
        rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hfiber f, ← Nat.cast_smul_eq_nsmul ℂ]
    simp_rw [hfib_sum, ← Finset.smul_sum]
    rfl
  rw [hsum_eq]
  exact Submodule.smul_mem _ (c₀ : ℂ) (injSum_mem_J n k ts hts_len hk_pos hts_good)

private lemma invariant_mem_J {n : ℕ} (f : SuperPolynomial n)
    (hf0 : constantTerm n f = 0)
    (hfinv : ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool), signedAction σ s f = f) :
    f ∈ J n := by
  have hf_span : f ∈ Submodule.span ℂ
      (Set.range (fun p : (Fin n → ℕ) × (Fin n × Fin 2 → Bool) => myMono n p.1 p.2)) := by
    rw [myMono_span_eq_top]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf_span
  have hconst_mono : ∀ (e : Fin n → ℕ) (w : Fin n × Fin 2 → Bool),
      constantTerm n (myMono n e w) = if e = 0 ∧ w = fun _ => false then 1 else 0 := by
    intro e w
    dsimp [myMono]
    rw [constantTerm_tmul]
    by_cases hw : w = fun _ => false
    · subst hw
      have hbf : myBoxFermion n (fun _ => false) = 1 := by simp [myBoxFermion]
      rw [hbf, map_one, mul_one, map_prod]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg (fun h => he h.1)]
        have hex : ∃ i : Fin n, e i ≠ 0 := by
          by_contra hall; push Not at hall; apply he; ext i; exact hall i
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · rw [if_neg (fun h => hw h.2)]
      suffices hzero : ExteriorAlgebra.algebraMapInv (myBoxFermion n w) = 0 by
        rw [hzero, mul_zero]
      have hex : ∃ ik : Fin n × Fin 2, w ik = true := by
        by_contra hall; push Not at hall; apply hw; ext ik
        cases h : w ik
        · rfl
        · exact absurd h (hall ik)
      obtain ⟨⟨i₀, k₀⟩, hik⟩ := hex
      unfold myBoxFermion
      rw [map_list_prod]
      refine List.prod_eq_zero ?_
      rw [List.mem_map]
      refine ⟨(if w (i₀, 0) then myOddVariable n (i₀, 0) else 1) *
          (if w (i₀, 1) then myOddVariable n (i₀, 1) else 1), ?_, ?_⟩
      · exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
      · rw [map_mul]
        fin_cases k₀
        · have hik0 : w (i₀, 0) = true := by simpa using hik
          rw [if_pos hik0, algebraMapInv_oddVar, zero_mul]
        · have hik1 : w (i₀, 1) = true := by simpa using hik
          rw [if_pos hik1, algebraMapInv_oddVar, mul_zero]
  have hc0 : c (0, fun _ => false) = 0 := by
    have hct := congrArg (constantTerm n) hc
    rw [hf0, Finsupp.sum, map_sum] at hct
    have hsingle : (∑ p ∈ c.support, constantTerm n (c p • myMono n p.1 p.2)) =
        c (0, fun _ => false) := by
      have hterm : ∀ p : (Fin n → ℕ) × (Fin n × Fin 2 → Bool),
          constantTerm n (c p • myMono n p.1 p.2) =
            if p = (0, fun _ => false) then c p else 0 := by
        intro p
        rw [map_smul, hconst_mono]
        by_cases hp : p = (0, fun _ => false)
        · subst hp; simp
        · have hp' : ¬ (p.1 = 0 ∧ p.2 = fun _ => false) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
          rw [if_neg hp', if_neg hp, smul_zero]
      simp_rw [hterm]
      by_cases hmem : (0, fun _ => false) ∈ c.support
      · rw [Finset.sum_eq_single (0, fun _ => false) (fun b _ hb => if_neg hb) (fun h => (h hmem).elim), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (h : b = (0, fun _ => false)) => by rw [h] at hb; exact hmem hb)),
          Finsupp.notMem_support_iff.mp hmem]
    rw [hsingle] at hct
    exact hct
  let S₀ := c.support.erase (0, fun _ => false)
  have hf_sum : f = ∑ p ∈ S₀, c p • myMono n p.1 p.2 := by
    rw [← hc, Finsupp.sum]
    by_cases hmem : (0, fun _ => false) ∈ c.support
    · rw [← Finset.add_sum_erase c.support _ hmem, hc0, zero_smul, zero_add]
    · simp [S₀, Finset.erase_eq_of_notMem hmem]
  have hf_sign : (2 ^ n : ℂ) • f =
      ∑ p ∈ S₀, if ∀ i : Fin n, Even (p.1 i + (p.2 (i, 0)).toNat + (p.2 (i, 1)).toNat) then
        (2 ^ n : ℂ) • (c p • myMono n p.1 p.2) else 0 := by
    have h1 : (2 ^ n : ℂ) • f = ∑ s : Fin n → Bool, signedAction (Equiv.refl _) s f := by
      simp_rw [hfinv (Equiv.refl _), Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1]
    conv_lhs => arg 2; ext s; rw [hf_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [map_smul, ← Finset.smul_sum, avg_sign_mono_eq]
    split_ifs <;> simp [smul_smul, mul_comm]
  have h2n_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hf_even : f = ∑ p ∈ S₀, if ∀ i : Fin n, Even (p.1 i + (p.2 (i, 0)).toNat + (p.2 (i, 1)).toNat) then
      c p • myMono n p.1 p.2 else 0 := by
    apply smul_right_injective (SuperPolynomial n) h2n_ne
    dsimp only
    rw [hf_sign, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hperm_sum : ((Nat.factorial n : ℂ)) • f ∈ J n := by
    have h1 : (Nat.factorial n : ℂ) • f = ∑ σ : Equiv.Perm (Fin n), signedAction σ (fun _ => false) f := by
      simp_rw [hfinv _ (fun _ => false), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [Finset.sum_congr rfl fun σ _ => by rw [hf_even, map_sum]] at h1
    rw [h1, Finset.sum_comm]
    refine Submodule.sum_mem _ fun p hp => ?_
    split_ifs with hev
    · simp_rw [map_smul, ← Finset.smul_sum]
      refine Submodule.smul_mem _ (c p) ?_
      have hpne : ¬ (p.1 = 0 ∧ p.2 = fun _ => false) := by
        intro ⟨h1, h2⟩
        exact (Finset.ne_of_mem_erase hp) (Prod.ext h1 h2)
      exact perm_sum_mono_mem_J p.1 p.2 hpne hev
    · simp
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq_inv : f = (Nat.factorial n : ℂ)⁻¹ • ((Nat.factorial n : ℂ) • f) := by
    rw [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
  rw [heq_inv]
  exact Submodule.smul_mem _ _ hperm_sum

end Arxiv240619715H3Proof

theorem OMA.solution : OMA.R_arxiv_2406_19715_R1.H3 := by
  intro n
  change (invariantRelations n).map (Arxiv240619715H3Proof.myOverflow n).mkQ =
    Submodule.span ℂ (Set.range (Arxiv240619715H3Proof.myRelationColumn n))
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, invariantRelations, Submodule.span_le]
    rintro z ⟨a, b, f, hf0, hfinv, rfl⟩
    change (Arxiv240619715H3Proof.myOverflow n).mkQ (a * f * b) ∈
      Submodule.span ℂ (Set.range (Arxiv240619715H3Proof.myRelationColumn n))
    have hfJ : f ∈ Arxiv240619715H3Proof.J n :=
      Arxiv240619715H3Proof.invariant_mem_J f hf0 hfinv
    have hzJ : a * f * b ∈ Arxiv240619715H3Proof.J n :=
      Arxiv240619715H3Proof.J_mul_right b (Arxiv240619715H3Proof.J_mul_left a hfJ)
    rcases Submodule.mem_sup.mp hzJ with ⟨x, hx, y, hy, hxy⟩
    have hmkQ : (Arxiv240619715H3Proof.myOverflow n).mkQ (a * f * b) =
        (Arxiv240619715H3Proof.myOverflow n).mkQ x := by
      have hy0 : (Arxiv240619715H3Proof.myOverflow n).mkQ y = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hy
      rw [← hxy, map_add, hy0, add_zero]
    rw [hmkQ]
    clear hxy hmkQ
    induction hx using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a', b', g, rfl⟩
      have ha' : (Arxiv240619715H3Proof.myOverflow n).mkQ a' ∈
          Submodule.span ℂ (Set.range fun u : Arxiv240619715H3Proof.MyMonomialKey n =>
            (Arxiv240619715H3Proof.myOverflow n).mkQ (Arxiv240619715H3Proof.myBoxMonomial n u)) := by
        rw [Arxiv240619715H3Proof.boxMonomial_span_quot]; trivial
      obtain ⟨ca, hca⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha'
      have hb' : (Arxiv240619715H3Proof.myOverflow n).mkQ b' ∈
          Submodule.span ℂ (Set.range fun u : Arxiv240619715H3Proof.MyMonomialKey n =>
            (Arxiv240619715H3Proof.myOverflow n).mkQ (Arxiv240619715H3Proof.myBoxMonomial n u)) := by
        rw [Arxiv240619715H3Proof.boxMonomial_span_quot]; trivial
      obtain ⟨cb, hcb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb'
      let A := ca.sum fun u r => r • Arxiv240619715H3Proof.myBoxMonomial n u
      let B := cb.sum fun v s => s • Arxiv240619715H3Proof.myBoxMonomial n v
      have hA_diff : a' - A ∈ Arxiv240619715H3Proof.myOverflow n := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (Arxiv240619715H3Proof.myOverflow n).mkQ (a' - A) = 0
        rw [map_sub, ← hca]
        simp [A, Finsupp.sum, map_sum, map_smul]
      have hB_diff : b' - B ∈ Arxiv240619715H3Proof.myOverflow n := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (Arxiv240619715H3Proof.myOverflow n).mkQ (b' - B) = 0
        rw [map_sub, ← hcb]
        simp [B, Finsupp.sum, map_sum, map_smul]
      have hdiff : a' * Arxiv240619715H3Proof.myPowerSum n g * b' -
          A * Arxiv240619715H3Proof.myPowerSum n g * B ∈ Arxiv240619715H3Proof.myOverflow n := by
        have hid : a' * Arxiv240619715H3Proof.myPowerSum n g * b' -
            A * Arxiv240619715H3Proof.myPowerSum n g * B =
            (a' - A) * (Arxiv240619715H3Proof.myPowerSum n g * b') +
            (A * Arxiv240619715H3Proof.myPowerSum n g) * (b' - B) := by
          simp only [sub_mul, mul_sub, mul_assoc]
          abel
        rw [hid]
        exact Submodule.add_mem _
          (Arxiv240619715H3Proof.myOverflow_mul_right _ hA_diff)
          (Arxiv240619715H3Proof.myOverflow_mul_left _ hB_diff)
      have heq_mkQ : (Arxiv240619715H3Proof.myOverflow n).mkQ (a' * Arxiv240619715H3Proof.myPowerSum n g * b') =
          (Arxiv240619715H3Proof.myOverflow n).mkQ (A * Arxiv240619715H3Proof.myPowerSum n g * B) := by
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hdiff
      rw [heq_mkQ]
      simp only [A, B, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, map_smul]
      refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (cb v) ?_
      refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (ca u) ?_
      exact Submodule.subset_span ⟨(u, g, v), rfl⟩
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | smul r x₁ _ hx₁ => rw [map_smul]; exact Submodule.smul_mem _ r hx₁
  · rw [Submodule.span_le]
    rintro _ ⟨⟨u, g, v⟩, rfl⟩
    refine ⟨Arxiv240619715H3Proof.myBoxMonomial n u * Arxiv240619715H3Proof.myPowerSum n g *
        Arxiv240619715H3Proof.myBoxMonomial n v, ?_, rfl⟩
    refine Submodule.subset_span ⟨_, _, Arxiv240619715H3Proof.myPowerSum n g,
      Arxiv240619715H3Proof.myPowerSum_constantTerm_zero n g,
      Arxiv240619715H3Proof.myPowerSum_invariant n g, rfl⟩
