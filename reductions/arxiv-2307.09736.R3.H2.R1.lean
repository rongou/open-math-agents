import OMAReductions.R_arxiv_2307_09736_R3

-- Credit: @Eloitor
/-!
# Symmetric sign matrices from Paley and propus constructions

The unconditional part proves the bound for all orders through 256 and in
every interval [N-3,N] where N is a product of the following orders.

* 2 and the positive multiples of four through 256
* q+1 for any prime power q congruent to 3 modulo 4
* 2(q+1) for any prime power q congruent to 1 modulo 4

For the finite range, doubling reduces to odd indices m in N=4m.
Paley covers all but six. For those six we verify cyclic propus certificates
by checking the three generating sequences, then prove orthogonality using
the block identities. The tensor and Paley I ingredients build on the
earlier reductions credited below.

Only the two even orders in each remaining block need to be considered.
At even length the absolute row product bound 3 improves to 2 by parity.
One principal deletion then handles the preceding odd order. For the lower
even order we also remove every case 4m-2 with 4m-3 a prime power. The converse below shows that
the two residual hypotheses together are equivalent to the original step.
-/
namespace OMA.R_arxiv_2307_09736_R3_H2_R1

open Finset Matrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R2.lean#L129-L158 (via LTS Wiki)
theorem char_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (a + x) * quadraticChar F (b + x) = -1 := by
  let χ := quadraticChar F
  let d := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.subRight a)
  have he (t : F) : e t = d * t - a := rfl
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at hj
  have hJ : ∑ t : F, χ t * χ (1 - t) = -χ (-1) := hj
  change ∑ x : F, χ (a + x) * χ (b + x) = -1
  rw [← e.sum_comp (fun x => χ (a + x) * χ (b + x))]
  calc
    ∑ t : F, χ (a + e t) * χ (b + e t) =
        ∑ t : F, (χ d * χ d) * χ (-1) * (χ t * χ (1 - t)) := by
      apply sum_congr rfl
      intro t _
      rw [show a + e t = d * t by rw [he]; ring,
          show b + e t = d * (-1) * (1 - t) by rw [he]; dsimp [d]; ring]
      simp only [map_mul]
      ring
    _ = -1 := by
      rw [← mul_sum, hJ]
      have hds : χ d * χ d = 1 := by
        simpa [χ,pow_two] using quadraticChar_sq_one hd
      have hns : χ (-1) * χ (-1) = 1 := by
        simpa [χ,pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))
      rw [hds]
      nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R2.lean#L160-L203 (via LTS Wiki)
theorem paley_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ∃ H : Matrix F F ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      (∀ i, ∑ k, H i k = 1) ∧
      ∀ i j, i ≠ j → (∑ k, H i k * H j k) = -1 + quadraticChar F (j-i) + quadraticChar F (i-j) := by
  let χ := quadraticChar F
  let H : Matrix F F ℤ := fun i j => χ (i+j) + if j = -i then 1 else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · ext i j
    change χ (j+i) + (if i = -j then 1 else 0) = χ (i+j) + (if j = -i then 1 else 0)
    have hiff : i = -j ↔ j = -i := ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
    simp only [add_comm j i, hiff]
  · intro i j
    by_cases h : j = -i
    · simp [H,h,χ]
    · have hne : i+j ≠ 0 := by intro he; exact h (eq_neg_of_add_eq_zero_right he)
      simpa [H,h,χ] using quadraticChar_dichotomy hne
  · intro i
    change ∑ k : F, (χ (i+k) + if k = -i then 1 else 0) = 1
    rw [Finset.sum_add_distrib]
    have hsum : ∑ k : F, χ (i+k) = 0 := by
      calc
        _ = ∑ k : F, χ k := Equiv.sum_comp (Equiv.addLeft i) χ
        _ = 0 := quadraticChar_sum_zero hF
    rw [hsum]
    simp
  · intro i j hij
    have hcor := char_corr hF i j hij
    have heq : ∑ k, H i k * H j k =
        -1 + χ (j-i) + χ (i-j) := by
      calc
       ∑ k, H i k * H j k =
          ∑ k : F, (χ (i+k) * χ (j+k) +
            (if k = -i then χ (j+k) else 0) +
            (if k = -j then χ (i+k) else 0)) := by
          apply sum_congr rfl
          intro k _
          by_cases hki : k = -i <;> by_cases hkj : k = -j <;>
            simp [H,hki,hkj,add_mul,mul_add] <;> aesop
       _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← sub_eq_add_neg]
          rw [hcor]
    exact heq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R2.lean#L239-L274 (via LTS Wiki)
theorem paley_border_exact {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Option F) (Option F) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → (∑ k, H i k * H j k) = 0 := by
  obtain ⟨A, hs, hp, hr, hc⟩ := paley_core hF
  let H : Matrix (Option F) (Option F) ℤ :=
    fun i j => match i, j with
      | none, none => -1
      | some i, some j => A i j
      | _, _ => 1
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp [H, hs.apply]
  · intro i j; cases i <;> cases j <;> simp [H, hp]
  · intro i j hij
    rw [Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some b => simp [H, hr]
    | some a =>
      cases j with
      | none => simp [H, hr]
      | some b =>
        have hab : a ≠ b := fun h => hij (congrArg some h)
        simp only [H, one_mul]
        rw [hc a b hab]
        have hneg : quadraticChar F (-1) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr (by simp [FiniteField.isSquare_neg_one_iff, h4])
        have he : quadraticChar F (a-b) = -quadraticChar F (b-a) := by
          rw [show a-b = (-1 : F) * (b-a) by ring, map_mul, hneg, neg_one_mul]
        rw [he]
        ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R2.lean#L276-L304 (via LTS Wiki)
theorem restrict_bound {γ : Type*} [Fintype γ] [DecidableEq γ] (n : ℕ)
    (hcard : n ≤ Fintype.card γ) (B : ℤ)
    (A : Matrix γ γ ℤ) (hs : A.IsSymm) (hp : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hb : ∀ i j, i ≠ j → |∑ z, A i z * A j z| ≤ B) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ B + ((Fintype.card γ - n : ℕ) : ℤ) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card γ by simpa using hcard)
  refine ⟨Matrix.of fun i j => A (e i) (e j), ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => hs.apply _ _
  · exact fun i j => hp _ _
  · intro i j hij
    let g : γ → ℤ := fun z => A (e i) z * A (e j) z
    have h := Finset.sum_add_sum_compl (Finset.univ.map e) g
    rw [Finset.sum_map] at h
    have hdiff : (∑ z, g (e z)) = (∑ z, g z) - ∑ z ∈ (Finset.univ.map e)ᶜ, g z := by linarith
    change |∑ z, g (e z)| ≤ _
    rw [hdiff]
    refine (abs_sub _ _).trans (add_le_add (hb _ _ (e.injective.ne hij)) ?_)
    calc
      |∑ z ∈ (Finset.univ.map e)ᶜ, g z| ≤ ∑ z ∈ (Finset.univ.map e)ᶜ, |g z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ (Finset.univ.map e)ᶜ, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro z hz
        rcases hp (e i) z with h0 | h0 <;> rcases hp (e j) z with h1 | h1 <;> simp [g,h0,h1]
      _ = ((Fintype.card γ - n : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R1.H2.R2.lean#L31-L32 (via LTS Wiki)
lemma pm_mul {x y : ℤ} (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    x*y=1 ∨ x*y= -1 := by rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R1.H2.R2.lean#L34-L38 (via LTS Wiki)
lemma separated_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    (∑ z : α × β, f z.1*g z.2)=(∑ a, f a)*(∑ b, g b) := by
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum]
  rw [←sum_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R1.H2.R2.lean#L65-L87 (via LTS Wiki)
lemma tensor_exact {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α α ℤ) (B : Matrix β β ℤ)
    (sa : A.IsSymm) (sb : B.IsSymm) (pa : ∀ i j, A i j=1 ∨ A i j= -1)
    (pb : ∀ i j, B i j=1 ∨ B i j= -1)
    (ra : ∀ i j, i≠j → ∑ k, A i k*A j k=0) (rb : ∀ i j, i≠j → ∑ k, B i k*B j k=0) :
    ∃ M : Matrix (α×β) (α×β) ℤ, M.IsSymm ∧ (∀ i j, M i j=1 ∨ M i j= -1) ∧
      ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let M := Matrix.of fun (x y : α×β) => A x.1 y.1*B x.2 y.2
  refine ⟨M,Matrix.IsSymm.ext ?_,fun x y => pm_mul (pa _ _) (pb _ _),?_⟩
  · intro x y
    change A y.1 x.1*B y.2 x.2=A x.1 y.1*B x.2 y.2
    rw [sa.apply x.1 y.1,sb.apply x.2 y.2]
  intro x y ne
  calc ∑ k, M x k*M y k = ∑ k : α×β, (A x.1 k.1*A y.1 k.1)*(B x.2 k.2*B y.2 k.2) := by
         apply sum_congr rfl
         intro k _
         dsimp [M]
         ring
       _ = (∑ k, A x.1 k*A y.1 k)*(∑ k, B x.2 k*B y.2 k) := separated_sum (fun k => A x.1 k*A y.1 k) (fun k => B x.2 k*B y.2 k)
       _ = 0 := by
         by_cases h : x.1=y.1
         · have hh : x.2≠y.2 := fun e => ne (Prod.ext h e)
           rw [rb _ _ hh,mul_zero]
         · rw [ra _ _ h,zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R1.H2.R2.lean#L147-L158 (via LTS Wiki)
theorem product_orders {a b : ℕ} :
    let Good := fun n : ℕ => ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧
      (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0
    Good a → Good b → Good (a*b) := by
  intro Good ⟨A,sa,pa,ra⟩ ⟨B,sb,pb,rb⟩
  obtain ⟨M,sm,pm,rm⟩ := tensor_exact A B sa sb pa pb ra rb
  let e := (finProdFinEquiv : Fin a × Fin b ≃ Fin (a*b)).symm
  let H := Matrix.of fun i j => M (e i) (e j)
  refine ⟨H,Matrix.IsSymm.ext (fun i j => sm.apply (e i) (e j)),fun i j => pm _ _,?_⟩
  intro i j ne
  change (∑ k, (fun u => M (e i) u*M (e j) u) (e k))=0
  exact (e.sum_comp (fun u : Fin a × Fin b => M (e i) u*M (e j) u)).trans (rm _ _ (e.injective.ne ne))

/-- Paley's second construction. Replacing the zeros of a symmetric conference
matrix C by opposite signs in the two blocks makes their error terms cancel. -/
lemma double_conference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : C.IsSymm) (hz : ∀ i, C i i = 0)
    (hp : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hc : ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0) :
    ∃ H : Matrix (Bool × ι) (Bool × ι) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  let A := C + 1
  let B := C - 1
  have sa : A.IsSymm := hs.add Matrix.isSymm_one
  have sb : B.IsSymm := hs.sub Matrix.isSymm_one
  have sign (i j : ι) : (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1) := by
    by_cases h : i = j
    · subst j
      simp [A, B, hz]
    · simp [A, B, h, hp i j h]
  have same (i j : ι) (h : i ≠ j) :
      (∑ k, A i k * A j k) + (∑ k, B i k * B j k) = 0 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ k, 2 * (C i k * C j k) := by
        apply sum_congr rfl
        intro k _
        by_cases hi : i = k
        · have hj : j ≠ k := fun he => h (hi.trans he.symm)
          simp [A, B, hi, hj, hz]
        · simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, if_neg hi]
          ring
      _ = 0 := by rw [← mul_sum, hc i j h, mul_zero]
  have cross (i j : ι) : (∑ k, A i k * B j k) = ∑ k, B i k * A j k := by
    have hab : A * B = B * A := by dsimp [A, B]; noncomm_ring
    simpa only [Matrix.mul_apply, ← sa.apply j, ← sb.apply j] using
      congrArg (fun M : Matrix ι ι ℤ => M i j) hab
  let H : Matrix (Bool × ι) (Bool × ι) ℤ := fun x y =>
    if x.1 = y.1 then (if x.1 then -A x.2 y.2 else A x.2 y.2) else B x.2 y.2
  refine ⟨H, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩
    cases b <;> cases c <;> simp [H, sa.apply i j, sb.apply i j]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    obtain ⟨ha,hb⟩ := sign i j
    cases b <;> cases c <;> simp [H, ha, hb]
    omega
  · rintro ⟨b,i⟩ ⟨c,j⟩ hij
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hc' := cross i j
    cases b <;> cases c <;> simp [H, Finset.sum_neg_distrib] at hij ⊢
    all_goals first | exact same i j hij | exact (add_comm _ _).trans (same i j hij) | linarith

/-- Symmetric conference matrix over a field in the square case. -/
lemma paley_double {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h4 : Fintype.card F % 4 ≠ 3) :
    ∃ H : Matrix (Bool × Option F) (Bool × Option F) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  let χ := quadraticChar F
  let C : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | some a, some b => χ (-a + b)
    | _, _ => 1
  have hneg : χ (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr h4)
  have hsum (a : F) : ∑ x, χ (-a + x) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (-a)) χ).trans (quadraticChar_sum_zero hF)
  apply double_conference C
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> try rfl
    rename_i a b
    change χ (-b + a) = χ (-a + b)
    rw [show -b + a = (-1 : F) * (-a + b) by ring, map_mul, hneg, one_mul]
  · rintro (_|a) <;> simp [C, χ]
  · rintro (_|a) (_|b) h <;> simp [C] at h ⊢
    exact quadraticChar_dichotomy (by exact fun he => h (by linear_combination -he))
  · rintro (_|a) (_|b) h <;> rw [Fintype.sum_option] <;> simp [C, hsum] at h ⊢
    have ht := char_corr hF (-a) (-b) (fun he => h (neg_injective he))
    change 1 + (∑ x, χ (-a + x) * χ (-b + x)) = 0
    rw [ht]
    norm_num

lemma reindex_exact {ι : Type*} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    (h : ∃ A : Matrix ι ι ℤ, A.IsSymm ∧ (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  obtain ⟨A, sa, pa, ra⟩ := h
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨A.submatrix e e, Matrix.IsSymm.ext (fun i j => sa.apply _ _), fun i j => pa _ _, ?_⟩
  intro i j hij
  exact (e.sum_comp (fun k => A (e i) k * A (e j) k)).trans (ra _ _ (e.injective.ne hij))

/-- Each odd prime power supplies an exact symmetric order. -/
lemma paley_seed (q : ℕ) (hq : IsPrimePow q) (ho : Odd q) :
    let n := if q % 4 = 3 then q+1 else 2*(q+1)
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  classical
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), he]
  have hF : ringChar F ≠ 2 := by
    intro h
    have hh := FiniteField.even_card_of_char_two h
    rw [hc] at hh
    have := Nat.odd_iff.mp ho
    omega
  intro n
  by_cases h : q % 4 = 3
  · rw [show n = q + 1 from if_pos h]
    exact reindex_exact (by simp [hc]) (paley_border_exact hF (by rwa [hc]))
  · rw [show n = 2*(q+1) from if_neg h]
    exact reindex_exact (by simp [hc]) (paley_double hF (by rwa [hc]))

/-- At even length every sign sum is even. This saves the unit of slack
needed to cover the preceding odd order. -/
lemma even_bound {n : ℕ} (h : Even n) (f : Fin n → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hs : |∑ i, f i| ≤ 3) : |∑ i, f i| ≤ 2 := by
  let g (i : Fin n) : ℤ := if f i = 1 then 0 else 1
  have he (i : Fin n) : f i = 1 - 2 * g i := by
    rcases hf i with hi | hi <;> norm_num [g, hi]
  have hv : (∑ i, f i) = (n : ℤ) - 2 * ∑ i, g i := by
    simp_rw [he, sum_sub_distrib, ← mul_sum]
    simp
  obtain ⟨k, hk⟩ := h
  have hh := abs_le.mp hs
  apply abs_le.mpr
  omega

/-- Shifting the summation index commutes a circulant with each reversed block. -/
lemma commute_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (a f : G → ℤ) (x y : G) :
    (∑ z, a (x-z) * f (y+z)) = ∑ z, f (x+z) * a (y-z) := by
  rw [← Equiv.sum_comp (Equiv.addLeft (y-x)) (fun z => f (x+z) * a (y-z))]
  apply sum_congr rfl
  intro z _
  change a (x-z) * f (y+z) = f (x+(y-x+z)) * a (y-(y-x+z))
  rw [show x+(y-x+z) = y+z by abel, show y-(y-x+z) = x-z by abel, mul_comm]

lemma reflect_sum {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x y : G) :
    (∑ z, f (x+z) * g (y+z)) = ∑ z, g (-(x+z)) * f (-(y+z)) := by
  rw [← (Equiv.subLeft (-x-y)).sum_comp (fun z => g (-(x+z)) * f (-(y+z)))]
  apply sum_congr rfl
  intro z _
  change f (x+z) * g (y+z) = g (-(x+(-x-y-z))) * f (-(y+(-x-y-z)))
  rw [show -(x+(-x-y-z)) = y+z by abel, show -(y+(-x-y-z)) = x+z by abel, mul_comm]

/- The propus array of Seberry and Balonin. Three short sequences suffice.
See also Theorem 6 of arXiv:2612.12658. -/
set_option maxHeartbeats 2400000 in
lemma propus {G : Type*} [AddCommGroup G] [Fintype G] (a b d : G → ℤ)
    (pa : ∀ t, a t = 1 ∨ a t = -1) (pb : ∀ t, b t = 1 ∨ b t = -1)
    (pd : ∀ t, d t = 1 ∨ d t = -1) (ha : ∀ t, a (-t) = a t)
    (hc : ∀ t : G, t ≠ 0 → (∑ z, a z * a (t+z)) + 2 * (∑ z, b z * b (t+z)) +
      (∑ z, d z * d (t+z)) = 0) :
    ∃ M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  let A (x y : G) := a (x-y)
  let P (x y : G) := b (x+y)
  let Q (x y : G) := d (x+y)
  let R (x y : G) := d (-(x+y))
  let S (x y : G) := b (-(x+y))
  let T : Matrix (Fin 4) (Fin 4) (G → G → ℤ) :=
    !![-A, P, P, Q; P, R, A, -S; P, A, -R, S; Q, -S, S, A]
  let M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun i j => T i.1 j.1 i.2 j.2
  have asy (y x : G) : A y x = A x y := by
    change a (y-x) = a (x-y)
    rw [← neg_sub x y, ha]
  refine ⟨M, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    fin_cases i <;> fin_cases j <;> simp [M, T, asy y x, P, Q, R, S, add_comm y x, add_comm (-x) (-y)]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    have na (t : G) : -a t = 1 ∨ a t = 1 := by have := pa t; omega
    have ns (t : G) : -b t = 1 ∨ b t = 1 := by have := pb t; omega
    have nr (t : G) : -d t = 1 ∨ d t = 1 := by have := pd t; omega
    fin_cases i <;> fin_cases j <;> simp [M, T, A, P, Q, R, S, pa, pb, pd, na, ns, nr]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hij
    have diag (h : x ≠ y) : (∑ z, A x z * A y z) + 2 * (∑ z, P x z * P y z) +
        (∑ z, Q x z * Q y z) = 0 := by
      have self (f : G → ℤ) : (∑ z, f (x+z) * f (y+z)) =
          ∑ z, f z * f (y-x+z) := by
        rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => f z * f (y-x+z))]
        simp only [Equiv.coe_addLeft, show ∀ z, y-x+(x+z) = y+z from fun z => by abel]
      have aa : (∑ z, A x z * A y z) = ∑ z, a (x+z) * a (y+z) := by
        simpa [A, sub_eq_add_neg] using
          Equiv.sum_comp (Equiv.neg G) (fun z => a (x+z) * a (y+z))
      rw [aa]
      dsimp only [P, Q]
      rw [self a, self b, self d]
      exact hc _ (sub_ne_zero.mpr h.symm)
    have ap : (∑ z, A x z * P y z) = ∑ z, P x z * A y z := commute_sum a b x y
    have aq : (∑ z, A x z * Q y z) = ∑ z, Q x z * A y z := commute_sum a d x y
    have ar : (∑ z, A x z * R y z) = ∑ z, R x z * A y z :=
      commute_sum a (fun z => d (-z)) x y
    have as' : (∑ z, A x z * S y z) = ∑ z, S x z * A y z :=
      commute_sum a (fun z => b (-z)) x y
    have pp : (∑ z, P x z * P y z) = ∑ z, S x z * S y z := reflect_sum b b x y
    have qq : (∑ z, Q x z * Q y z) = ∑ z, R x z * R y z := reflect_sum d d x y
    have pq : (∑ z, P x z * Q y z) = ∑ z, R x z * S y z := reflect_sum b d x y
    have qp : (∑ z, Q x z * P y z) = ∑ z, S x z * R y z := reflect_sum d b x y
    have pr : (∑ z, P x z * R y z) = ∑ z, Q x z * S y z := by
      simpa only [P,R,Q,S,neg_neg] using reflect_sum b (fun z => d (-z)) x y
    have rp : (∑ z, R x z * P y z) = ∑ z, S x z * Q y z := by
      simpa only [P,R,Q,S,neg_neg] using reflect_sum (fun z => d (-z)) b x y
    rw [Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, M, T, sum_neg_distrib] at hij ⊢ <;>
      (try simp only [ap, aq, ar, as', ← pp, ← qq, pq, qp, pr, rp]) <;>
      first | ring1 | linarith only [diag hij]

/-- Each mask records the negative entries of one sequence.
Only a symmetry test and one correlation per nonzero shift remain. -/
lemma from_masks (v : ℕ) [NeZero v] (u w r : ℕ)
    (test : let s := fun (m : ℕ) (i : Fin v) => if m.testBit i.val then (-1:ℤ) else 1
            (∀ i, s u (-i) = s u i) ∧ ∀ t : Fin v, t ≠ 0 →
              (∑ z, s u z * s u (t+z)) + 2 * (∑ z, s w z * s w (t+z)) +
              (∑ z, s r z * s r (t+z)) = 0) :
    ∃ M : Matrix (Fin (4*v)) (Fin (4*v)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  let s := fun (m : ℕ) (i : Fin v) => if m.testBit i.val then (-1:ℤ) else 1
  have pm (m : ℕ) (i : Fin v) : s m i = 1 ∨ s m i = -1 := by
    dsimp [s]
    split <;> simp
  exact reindex_exact (by simp) (propus (s u) (s w) (s r) (pm u) (pm w) (pm r) test.1 test.2)

/- Negative index sets packed into natural numbers, in order A, B, D.
For 23, 29, 39 and 43 see Balonin et al., arXiv:1708.05098 (swap A,D for 43).
For 47 use the first (47; 22,20,20,19; 34) example in arXiv:1710.03037.
For 59 use the first (59; 28,29,29,22; 49) example in arXiv:2101.05429,
expanding the symmetric half of the first set by negation. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order92 :
    ∃ M : Matrix (Fin 92) (Fin 92) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 23 3286093 2371829 120908 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order116 :
    ∃ M : Matrix (Fin 116) (Fin 116) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 29 155312293 72771528 281186843 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order156 :
    ∃ M : Matrix (Fin 156) (Fin 156) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 39 28511225185 456479174761 298567397742 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order172 :
    ∃ M : Matrix (Fin 172) (Fin 172) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 43 87879508609 3678700564050 3048164840223 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order188 :
    ∃ M : Matrix (Fin 188) (Fin 188) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 47 85592862170034 18028069224591 19881608362767 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma order236 :
    ∃ M : Matrix (Fin 236) (Fin 236) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 :=
  from_masks 59 381496322813963562 344545146234845067 135671497544679865 (by decide +kernel)

lemma order_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  refine ⟨!![1, 1; 1, -1], Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]

/- After removing factors of two only six exceptional odd indices remain. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma small_index :
    ∀ i : Fin 65, i.val % 2 = 1 →
      IsPrimePow (4*i.val - 1) ∨ IsPrimePow (2*i.val - 1) ∨
      i.val = 23 ∨ i.val = 29 ∨ i.val = 39 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 59 := by
  decide +kernel

/-- Exact symmetric Hadamard matrices of all positive orders divisible by four
up to and including 256. -/
lemma small_exact (m : ℕ) (hm : 0 < m) (hm' : m ≤ 64) :
    ∃ M : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m % 2 = 1
    · have hsmall := small_index ⟨m, by omega⟩ h
      simp only at hsmall
      rcases hsmall with hp | hp | rfl | rfl | rfl | rfl | rfl | rfl
      · have hx := paley_seed (4*m-1) hp (Nat.odd_iff.mpr (by omega))
        rw [show (if (4*m-1) % 4 = 3 then 4*m-1+1 else 2*(4*m-1+1)) = 4*m by
          split <;> omega] at hx
        exact hx
      · have hx := paley_seed (2*m-1) hp (Nat.odd_iff.mpr (by omega))
        rw [show (if (2*m-1) % 4 = 3 then 2*m-1+1 else 2*(2*m-1+1)) = 4*m by
          split <;> omega] at hx
        exact hx
      · exact order92
      · exact order116
      · exact order156
      · exact order172
      · exact order188
      · exact order236
    · have hp := product_orders order_two (ih (m/2) (by omega) (by omega) (by omega))
      rwa [show 2*(4*(m/2)) = 4*m by omega] at hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/arxiv-2307.09736.R2.lean#L205-L237 (via LTS Wiki)
theorem paley_border {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ∃ H : Matrix (Option F) (Option F) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (2 : ℤ) := by
  obtain ⟨A, hs, hp, hr, hc⟩ := paley_core hF
  let H : Matrix (Option F) (Option F) ℤ :=
    fun i j => match i, j with
      | none, none => -1
      | some i, some j => A i j
      | _, _ => 1
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp [H, hs.apply]
  · intro i j; cases i <;> cases j <;> simp [H, hp]
  · intro i j hij
    rw [Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some b => simp [H, hr]
    | some a =>
      cases j with
      | none => simp [H, hr]
      | some b =>
        have hab : a ≠ b := fun h => hij (congrArg some h)
        simp only [H, one_mul]
        rw [hc a b hab]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h | h <;>
          rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab.symm) with g | g <;>
          simp [h,g]

lemma odd_field_bound (q : ℕ) (hq : IsPrimePow q) (ho : Odd q) :
    ∃ M : Matrix (Fin (q+1)) (Fin (q+1)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, M i k * M j k| ≤ 2 := by
  classical
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), he]
  have hF : ringChar F ≠ 2 := by
    intro h
    have hh := FiniteField.even_card_of_char_two h
    rw [hc] at hh
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨A,hs,pa,ha⟩ := paley_border hF
  obtain ⟨H,st,pt,ht⟩ := restrict_bound (q+1) (by simp [hc]) 2 A hs pa ha
  exact ⟨H,st,pt,fun i j ne => by simpa [hc] using ht i j ne⟩

/-- The order of any tensor product of small, dyadic and Paley factors. -/
lemma exact_product (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) :
    ∃ M : Matrix (Fin l.prod) (Fin l.prod) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact ⟨Matrix.of (fun _ _ => 1), Matrix.IsSymm.ext (fun _ _ => rfl),
      fun _ _ => Or.inl rfl, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  | cons r l ih =>
    rw [List.prod_cons]
    refine product_orders ?_ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)))
    rcases hl r List.mem_cons_self with rfl | ⟨j,hj,hj',rfl⟩ | ⟨q,hq,ho,rfl⟩
    · exact order_two
    · exact small_exact j hj hj'
    · exact paley_seed q hq ho

/-- Deleting at most three coordinates from an exact product. -/
lemma near_product (n : ℕ) (l : List ℕ) (lo : n ≤ l.prod) (hi : l.prod ≤ n+3)
    (hl : ∀ r ∈ l, r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ 3 := by
  obtain ⟨A,hs,pa,ha⟩ := exact_product l hl
  obtain ⟨H,st,pt,ht⟩ := restrict_bound n (by simpa using lo) 0 A hs pa
    (fun i j ne => by simp [ha i j ne])
  refine ⟨H,st,pt,fun i j ne => (ht i j ne).trans ?_⟩
  rw [Fintype.card_fin]
  omega

/-- A symmetric witness at an even order also solves the preceding odd order. -/
lemma cover_pair {n k : ℕ} (hk : Even k) (lo : n ≤ k) (hi : k ≤ n+1)
    (h : ∃ A : Matrix (Fin k) (Fin k) ℤ, A.IsSymm ∧ (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, A i z * A j z| ≤ 3) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3 := by
  obtain ⟨A,hs,pa,ha⟩ := h
  obtain ⟨H,st,pt,ht⟩ := restrict_bound n (by simpa using lo) 2 A hs pa
    (fun i j ne => even_bound hk (fun z => A i z * A j z)
      (fun z => pm_mul (pa i z) (pa j z)) (ha i j ne))
  refine ⟨H,st,pt,fun i j ne => (ht i j ne).trans ?_⟩
  rw [Fintype.card_fin]
  omega

/-- Top even order in each uncovered block. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 < m →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

/-- Lower even order, omitting the additional cases supplied by a Paley border. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → ¬ IsPrimePow (4*m-3) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m-2)) (Fin (4*m-2)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

/-- Unconditional range, with a principal restriction of an exact matrix. -/
lemma through_256 (n : ℕ) (hn : 0 < n) (hu : n ≤ 256) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3 := by
  let m := (n+3)/4
  apply near_product n [4*m] (by simp; omega) (by simp; omega)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact Or.inr (Or.inl ⟨m, by omega, by omega, rfl⟩)

/-- The reduction actually works for all positive orders at the minimum requested
parameter, whether or not the order is a power of two. -/
lemma all_orders (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3 := by
  by_cases hu : n ≤ 256
  · exact through_256 n hn hu
  let m := (n+3)/4
  have hm : 64 < m := by omega
  by_cases h : ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))
  · obtain ⟨l,he,hl⟩ := h
    exact near_product n l (by omega) (by omega) hl
  by_cases top : 4*m ≤ n+1
  · exact cover_pair (k := 4*m) ⟨2*m, by omega⟩ (by omega) top (h1 m hm h)
  apply cover_pair (k := 4*m-2) ⟨2*m-1, by omega⟩ (by omega) (by omega)
  by_cases hp : IsPrimePow (4*m-3)
  · have hh := odd_field_bound (4*m-3) hp (Nat.odd_iff.mpr (by omega))
    rw [show 4*m-3+1 = 4*m-2 by omega] at hh
    obtain ⟨M,hs,pa,ha⟩ := hh
    exact ⟨M,hs,pa,fun i j ne => (ha i j ne).trans (by decide)⟩
  · exact h2 m hm hp h

/-- Neither remaining hypothesis is stronger than the leased step.
A power of two has a factorization consisting entirely of twos, and an
order congruent to two modulo four above two cannot be a power of two. -/
theorem converse (h : OMA.R_arxiv_2307_09736_R3.H2) : H1 ∧ H2 := by
  constructor
  · intro m hm outside
    apply h 3 (4*m) (by decide) (by omega)
    rintro ⟨k,hk⟩
    apply outside
    refine ⟨List.replicate k 2, by simp [hk], ?_⟩
    intro r hr
    exact Or.inl (List.mem_replicate.mp hr).2
  · intro m hm _ _
    apply h 3 (4*m-2) (by decide) (by omega)
    rintro ⟨k,hk⟩
    match k with
    | 0 => simp at hk; omega
    | 1 => simp at hk; omega
    | k+2 => rw [pow_succ, pow_succ] at hk; omega

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3.H2 := by
  intro h1 h2 alpha n ha hn _
  obtain ⟨M,hs,pa,hb⟩ := all_orders h1 h2 n hn
  exact ⟨M,hs,pa,fun i j ne => (hb i j ne).trans (by omega)⟩

end OMA.R_arxiv_2307_09736_R3_H2_R1
