import FormalConjectures.Paper.DisjointNPPairs

-- Reduction DisjointNPPairs.no_complete_disjoint_coNP_pair.R1 of There is no complete disjoint coNP pair
-- Credit: @green-notes
-- Reduces Pudlak's DisjCoNP conjecture via Glasser-Selman-Sengupta-Zhang (2004, Theorem 3.1) to (H1) uniform computable enumeration of coNP verifiers and poly-time maps, (H2) poly-time computability and union-pullback closure, and (H3) non-existence of a computable universal enumeration of disjoint coNP pairs.

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1

open ComplexityTheory DisjointNPPairs

private lemma computable_nat_pow : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp

private lemma computable_nat_ble : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine Primrec.to_comp ?_
  refine (Primrec.nat_casesOn Primrec.nat_sub (Primrec.const true) (Primrec.const false).to₂).of_eq ?_
  intro p
  rcases e : p.1 - p.2 with - | n
  · simp [Nat.sub_eq_zero_iff_le.1 e]
  · simp [e, not_le.2 (Nat.lt_of_sub_eq_succ e)]

private lemma computable_and {α : Type*} [Primcodable α] {c₁ c₂ : α → Bool}
    (hc₁ : Computable c₁) (hc₂ : Computable c₂) :
    Computable (fun a => c₁ a && c₂ a) := by
  have h : (fun a => c₁ a && c₂ a) = (fun a => bif c₁ a then c₂ a else false) :=
    funext fun a => by cases c₁ a <;> rfl
  rw [h]
  exact Computable.cond hc₁ hc₂ (Computable.const false)

private lemma computable_poly_eval (p : Polynomial ℕ) : Computable (fun m : ℕ => p.eval m) := by
  refine Primrec.to_comp ?_
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa [Polynomial.eval_add] using Primrec.nat_add.comp hf hg
  | monomial n c =>
    have hpow : Primrec (fun m : ℕ => m ^ n) :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp .id (Primrec.const n)
    simpa [Polynomial.eval_monomial] using Primrec.nat_mul.comp (Primrec.const c) hpow

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private lemma computable_R_true_branch
    (RE : ℕ × (List Bool × List Bool) → Bool) (hRE_comp : Computable RE)
    (cE dE : ℕ → ℕ) (hcE_comp : Computable cE) (hdE_comp : Computable dE)
    (idxS : ℕ → ℕ) (hidxS : Computable idxS) :
    Computable (fun z : ℕ × (List Bool × List Bool) =>
      decide (z.2.2.tail.length ≤ cE (idxS z.1) * (z.2.1.length + 1) ^ dE (idxS z.1)) &&
        RE (idxS z.1, (z.2.1, z.2.2.tail))) := by
  have htail := Primrec.list_tail.to_comp.comp
    (Computable.snd.comp (Computable.snd : Computable (fun z : ℕ × (List Bool × List Bool) => z.2)))
  have htail_len := Computable.list_length.comp htail
  have hx := Computable.fst.comp (Computable.snd : Computable (fun z : ℕ × (List Bool × List Bool) => z.2))
  have hx_len := Computable.list_length.comp hx
  have hidxS_z := hidxS.comp (Computable.fst : Computable (fun z : ℕ × (List Bool × List Bool) => z.1))
  have hbound1 := Primrec.nat_mul.to_comp.comp (hcE_comp.comp hidxS_z)
    (computable_nat_pow.comp (Computable.pair (Computable.succ.comp hx_len) (hdE_comp.comp hidxS_z)))
  have hble1 := computable_nat_ble.comp (Computable.pair htail_len hbound1)
  have hre1 := hRE_comp.comp (Computable.pair hidxS_z (Computable.pair hx htail))
  exact (computable_and hble1 hre1).of_eq fun z => rfl

private lemma computable_R_false_branch
    (F : ℕ × List Bool → List Bool) (hF_comp : Computable F)
    (idxK : ℕ → ℕ) (hK_comp : Computable idxK)
    (RS : List Bool × List Bool → Bool) (hRS : Computable RS)
    (pS : Polynomial ℕ) (hpS : Computable (fun m : ℕ => pS.eval m)) :
    Computable (fun z : ℕ × (List Bool × List Bool) =>
      decide (z.2.2.tail.length ≤ pS.eval (F (idxK z.1, z.2.1)).length) &&
        RS (F (idxK z.1, z.2.1), z.2.2.tail)) := by
  have htail := Primrec.list_tail.to_comp.comp
    (Computable.snd.comp (Computable.snd : Computable (fun z : ℕ × (List Bool × List Bool) => z.2)))
  have htail_len := Computable.list_length.comp htail
  have hx := Computable.fst.comp (Computable.snd : Computable (fun z : ℕ × (List Bool × List Bool) => z.2))
  have hidxK_z := hK_comp.comp (Computable.fst : Computable (fun z : ℕ × (List Bool × List Bool) => z.1))
  have hFz := hF_comp.comp (Computable.pair hidxK_z hx)
  have hble2 := computable_nat_ble.comp (Computable.pair htail_len (hpS.comp (Computable.list_length.comp hFz)))
  have hrs2 := hRS.comp (Computable.pair hFz htail)
  exact (computable_and hble2 hrs2).of_eq fun z => rfl

private lemma computable_R_branch
    (RE : ℕ × (List Bool × List Bool) → Bool) (hRE_comp : Computable RE)
    (cE dE : ℕ → ℕ) (hcE_comp : Computable cE) (hdE_comp : Computable dE)
    (F : ℕ × List Bool → List Bool) (hF_comp : Computable F)
    (idxS idxK : ℕ → ℕ) (hidxS : Computable idxS) (hK_comp : Computable idxK)
    (RS : List Bool × List Bool → Bool) (hRS : Computable RS)
    (pS : Polynomial ℕ) (hpS : Computable (fun m : ℕ => pS.eval m)) :
    Computable (fun z : ℕ × (List Bool × List Bool) =>
      match z.2.2 with
      | [] => false
      | true :: w =>
        decide (w.length ≤ cE (idxS z.1) * (z.2.1.length + 1) ^ dE (idxS z.1)) &&
          RE (idxS z.1, (z.2.1, w))
      | false :: w =>
        decide (w.length ≤ pS.eval (F (idxK z.1, z.2.1)).length) &&
          RS (F (idxK z.1, z.2.1), w)) := by
  have hhead : Computable (fun z : ℕ × (List Bool × List Bool) => z.2.2.head?) :=
    Primrec.list_head?.to_comp.comp (Computable.snd.comp Computable.snd)
  have hbr_true := computable_R_true_branch RE hRE_comp cE dE hcE_comp hdE_comp idxS hidxS
  have hbr_false := computable_R_false_branch F hF_comp idxK hK_comp RS hRS pS hpS
  have hcomb := Computable.option_casesOn hhead (Computable.const false)
    ((Computable.cond Computable.snd (hbr_true.comp Computable.fst) (hbr_false.comp Computable.fst)).to₂)
  refine hcomb.of_eq ?_
  intro z
  rcases z with ⟨zn, zx, _ | ⟨b, w⟩⟩
  · rfl
  · cases b <;> rfl

private lemma computable_b_branch
    (cE dE cF dF : ℕ → ℕ)
    (hcE_comp : Computable cE) (hdE_comp : Computable dE)
    (hcF_comp : Computable cF) (hdF_comp : Computable dF)
    (idxS idxK : ℕ → ℕ) (hidxS : Computable idxS) (hK_comp : Computable idxK)
    (pS : Polynomial ℕ) (hpS : Computable (fun m : ℕ => pS.eval m)) :
    Computable (fun p : ℕ × ℕ =>
      1 + max (cE (idxS p.1) * (p.2 + 1) ^ dE (idxS p.1))
        (pS.eval (cF (idxK p.1) * (p.2 + 1) ^ dF (idxK p.1)))) := by
  have h1 : Computable (fun p : ℕ × ℕ => cE (idxS p.1) * (p.2 + 1) ^ dE (idxS p.1)) :=
    Primrec.nat_mul.to_comp.comp (hcE_comp.comp (hidxS.comp Computable.fst))
      (computable_nat_pow.comp
        (Computable.pair (Computable.succ.comp Computable.snd) (hdE_comp.comp (hidxS.comp Computable.fst))))
  have h2 : Computable (fun p : ℕ × ℕ => cF (idxK p.1) * (p.2 + 1) ^ dF (idxK p.1)) :=
    Primrec.nat_mul.to_comp.comp (hcF_comp.comp (hK_comp.comp Computable.fst))
      (computable_nat_pow.comp
        (Computable.pair (Computable.succ.comp Computable.snd) (hdF_comp.comp (hK_comp.comp Computable.fst))))
  exact Primrec.nat_add.to_comp.comp (Computable.const 1)
    (Primrec.nat_max.to_comp.comp h1 (hpS.comp h2))

def H1 : Prop :=
  (∃ (R : ℕ × (List Bool × List Bool) → Bool) (c d : ℕ → ℕ),
    Computable R ∧ Computable c ∧ Computable d ∧
    (∀ i, IsPolyTime (fun p => R (i, p))) ∧
    ∀ L ∈ coNP, ∃ i, ∀ x, L x = false ↔
      ∃ w : List Bool, w.length ≤ c i * (x.length + 1) ^ d i ∧ R (i, (x, w)) = true) ∧
  (∃ (F : ℕ × List Bool → List Bool) (c d : ℕ → ℕ),
    Computable F ∧ Computable c ∧ Computable d ∧
    (∀ k, IsPolyTime (fun x => F (k, x))) ∧
    (∀ k x, (F (k, x)).length ≤ c k * (x.length + 1) ^ d k) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ k, ∀ x, F (k, x) = f x)

def H2 : Prop :=
  (∀ R : List Bool × List Bool → Bool, IsPolyTime R → Computable R) ∧
  ∀ (R₁ R₂ : List Bool × List Bool → Bool) (f : List Bool → List Bool) (p₁ p₂ : Polynomial ℕ),
    IsPolyTime R₁ → IsPolyTime R₂ → IsPolyTime f →
    IsPolyTime (fun p : List Bool × List Bool => match p.2 with
      | [] => false
      | true :: w => decide (w.length ≤ p₁.eval p.1.length) && R₁ (p.1, w)
      | false :: w => decide (w.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, w))

def H3 : Prop :=
  ∀ (R₁ R₂ : ℕ × (List Bool × List Bool) → Bool) (b₁ b₂ : ℕ × ℕ → ℕ),
    Computable R₁ → Computable R₂ → Computable b₁ → Computable b₂ →
    (∀ n, ∃ p₁ p₂ : Polynomial ℕ,
      IsPolyTime (fun x => R₁ (n, x)) ∧ IsPolyTime (fun x => R₂ (n, x)) ∧
      (∀ m, b₁ (n, m) ≤ p₁.eval m) ∧ (∀ m, b₂ (n, m) ≤ p₂.eval m)) →
    (∀ n x,
      (∃ w : List Bool, w.length ≤ b₁ (n, x.length) ∧ R₁ (n, (x, w)) = true) ∨
      (∃ w : List Bool, w.length ≤ b₂ (n, x.length) ∧ R₂ (n, (x, w)) = true)) →
    ∃ A' B' : DecisionProblem, IsDisjointCoNPPair A' B' ∧
      ∀ n, ∃ x,
        (A' x = true ↔ ∃ w : List Bool, w.length ≤ b₁ (n, x.length) ∧ R₁ (n, (x, w)) = true) ∨
        (B' x = true ↔ ∃ w : List Bool, w.length ≤ b₂ (n, x.length) ∧ R₂ (n, (x, w)) = true)

theorem main : H1 → H2 → H3 → type_of% @DisjointNPPairs.no_complete_disjoint_coNP_pair := by
  rintro ⟨⟨RE, cE, dE, hRE_comp, hcE_comp, hdE_comp, hRE_poly, hRE_enum⟩,
    ⟨F, cF, dF, hF_comp, hcF_comp, hdF_comp, hF_poly, hF_len, hF_enum⟩⟩
    ⟨hpoly_comp, hpoly_comb⟩ h3 ⟨A, B, hAB, hcomp⟩
  obtain ⟨pA, RA, hRA_poly, hRA_spec⟩ := hAB.memA
  obtain ⟨pB, RB, hRB_poly, hRB_spec⟩ := hAB.memB
  have hRA_comp : Computable RA := hpoly_comp RA hRA_poly
  have hRB_comp : Computable RB := hpoly_comp RB hRB_poly
  have hpA_comp : Computable (fun m : ℕ => pA.eval m) := computable_poly_eval pA
  have hpB_comp : Computable (fun m : ℕ => pB.eval m) := computable_poly_eval pB
  let idxI : ℕ → ℕ := fun n => n.unpair.1
  let idxJ : ℕ → ℕ := fun n => n.unpair.2.unpair.1
  let idxK : ℕ → ℕ := fun n => n.unpair.2.unpair.2
  have hI_comp : Computable idxI := Computable.fst.comp Computable.unpair
  have hJ_comp : Computable idxJ := Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  have hK_comp : Computable idxK := Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  let R₁ : ℕ × (List Bool × List Bool) → Bool := fun z =>
    match z.2.2 with
    | [] => false
    | true :: w =>
      decide (w.length ≤ cE (idxI z.1) * (z.2.1.length + 1) ^ dE (idxI z.1)) &&
        RE (idxI z.1, (z.2.1, w))
    | false :: w =>
      decide (w.length ≤ pA.eval (F (idxK z.1, z.2.1)).length) &&
        RA (F (idxK z.1, z.2.1), w)
  let R₂ : ℕ × (List Bool × List Bool) → Bool := fun z =>
    match z.2.2 with
    | [] => false
    | true :: w =>
      decide (w.length ≤ cE (idxJ z.1) * (z.2.1.length + 1) ^ dE (idxJ z.1)) &&
        RE (idxJ z.1, (z.2.1, w))
    | false :: w =>
      decide (w.length ≤ pB.eval (F (idxK z.1, z.2.1)).length) &&
        RB (F (idxK z.1, z.2.1), w)
  let b₁ : ℕ × ℕ → ℕ := fun p =>
    1 + max (cE (idxI p.1) * (p.2 + 1) ^ dE (idxI p.1))
      (pA.eval (cF (idxK p.1) * (p.2 + 1) ^ dF (idxK p.1)))
  let b₂ : ℕ × ℕ → ℕ := fun p =>
    1 + max (cE (idxJ p.1) * (p.2 + 1) ^ dE (idxJ p.1))
      (pB.eval (cF (idxK p.1) * (p.2 + 1) ^ dF (idxK p.1)))
  have hR₁_comp : Computable R₁ :=
    computable_R_branch RE hRE_comp cE dE hcE_comp hdE_comp F hF_comp idxI idxK hI_comp hK_comp RA hRA_comp pA hpA_comp
  have hR₂_comp : Computable R₂ :=
    computable_R_branch RE hRE_comp cE dE hcE_comp hdE_comp F hF_comp idxJ idxK hJ_comp hK_comp RB hRB_comp pB hpB_comp
  have hb₁_comp : Computable b₁ :=
    computable_b_branch cE dE cF dF hcE_comp hdE_comp hcF_comp hdF_comp idxI idxK hI_comp hK_comp pA hpA_comp
  have hb₂_comp : Computable b₂ :=
    computable_b_branch cE dE cF dF hcE_comp hdE_comp hcF_comp hdF_comp idxJ idxK hJ_comp hK_comp pB hpB_comp
  have hpoly_all : ∀ n, ∃ p₁ p₂ : Polynomial ℕ,
      IsPolyTime (fun x => R₁ (n, x)) ∧ IsPolyTime (fun x => R₂ (n, x)) ∧
      (∀ m, b₁ (n, m) ≤ p₁.eval m) ∧ (∀ m, b₂ (n, m) ≤ p₂.eval m) := by
    intro n
    let pI : Polynomial ℕ := Polynomial.C (cE (idxI n)) * (Polynomial.X + 1) ^ dE (idxI n)
    let pJ : Polynomial ℕ := Polynomial.C (cE (idxJ n)) * (Polynomial.X + 1) ^ dE (idxJ n)
    let pK : Polynomial ℕ := Polynomial.C (cF (idxK n)) * (Polynomial.X + 1) ^ dF (idxK n)
    have hpI : ∀ m, pI.eval m = cE (idxI n) * (m + 1) ^ dE (idxI n) := fun m => by
      simp [pI]
    have hpJ : ∀ m, pJ.eval m = cE (idxJ n) * (m + 1) ^ dE (idxJ n) := fun m => by
      simp [pJ]
    have hpK : ∀ m, pK.eval m = cF (idxK n) * (m + 1) ^ dF (idxK n) := fun m => by
      simp [pK]
    refine ⟨1 + pI + pA.comp pK, 1 + pJ + pB.comp pK, ?_, ?_, ?_, ?_⟩
    · have hfn : (fun x => R₁ (n, x)) = (fun p : List Bool × List Bool => match p.2 with
          | [] => false
          | true :: w => decide (w.length ≤ pI.eval p.1.length) && RE (idxI n, (p.1, w))
          | false :: w => decide (w.length ≤ pA.eval (F (idxK n, p.1)).length) && RA (F (idxK n, p.1), w)) := by
        funext p
        rcases p with ⟨x, _ | ⟨b, w⟩⟩
        · rfl
        · cases b <;> simp [R₁, hpI]
      rw [hfn]
      exact hpoly_comb (fun p => RE (idxI n, p)) RA (fun x => F (idxK n, x)) pI pA
        (hRE_poly (idxI n)) hRA_poly (hF_poly (idxK n))
    · have hfn : (fun x => R₂ (n, x)) = (fun p : List Bool × List Bool => match p.2 with
          | [] => false
          | true :: w => decide (w.length ≤ pJ.eval p.1.length) && RE (idxJ n, (p.1, w))
          | false :: w => decide (w.length ≤ pB.eval (F (idxK n, p.1)).length) && RB (F (idxK n, p.1), w)) := by
        funext p
        rcases p with ⟨x, _ | ⟨b, w⟩⟩
        · rfl
        · cases b <;> simp [R₂, hpJ]
      rw [hfn]
      exact hpoly_comb (fun p => RE (idxJ n, p)) RB (fun x => F (idxK n, x)) pJ pB
        (hRE_poly (idxJ n)) hRB_poly (hF_poly (idxK n))
    · intro m
      simp only [b₁, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp, hpI, hpK]
      omega
    · intro m
      simp only [b₂, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp, hpJ, hpK]
      omega
  have hdisj_all : ∀ n x,
      (∃ w : List Bool, w.length ≤ b₁ (n, x.length) ∧ R₁ (n, (x, w)) = true) ∨
      (∃ w : List Bool, w.length ≤ b₂ (n, x.length) ∧ R₂ (n, (x, w)) = true) := by
    intro n x
    by_cases hA : A (F (idxK n, x)) = true
    · have hB : B (F (idxK n, x)) = false := by
        cases hBv : B (F (idxK n, x)) with
        | false => rfl
        | true => exact False.elim (hAB.disjoint (F (idxK n, x)) ⟨hA, hBv⟩)
      have hBc : (Bᶜ) (F (idxK n, x)) = true := by simp [hB]
      obtain ⟨w, hw_len, hw_R⟩ := (hRB_spec (F (idxK n, x))).mp hBc
      right
      refine ⟨false :: w, ?_, ?_⟩
      · have hlenF : (F (idxK n, x)).length ≤ cF (idxK n) * (x.length + 1) ^ dF (idxK n) :=
          hF_len (idxK n) x
        have hmono : pB.eval (F (idxK n, x)).length ≤ pB.eval (cF (idxK n) * (x.length + 1) ^ dF (idxK n)) :=
          poly_eval_mono pB hlenF
        simp only [b₂, List.length_cons]
        omega
      · simp [R₂, hw_len, hw_R]
    · have hAf : A (F (idxK n, x)) = false := Bool.eq_false_iff.mpr hA
      have hAc : (Aᶜ) (F (idxK n, x)) = true := by simp [hAf]
      obtain ⟨w, hw_len, hw_R⟩ := (hRA_spec (F (idxK n, x))).mp hAc
      left
      refine ⟨false :: w, ?_, ?_⟩
      · have hlenF : (F (idxK n, x)).length ≤ cF (idxK n) * (x.length + 1) ^ dF (idxK n) :=
          hF_len (idxK n) x
        have hmono : pA.eval (F (idxK n, x)).length ≤ pA.eval (cF (idxK n) * (x.length + 1) ^ dF (idxK n)) :=
          poly_eval_mono pA hlenF
        simp only [b₁, List.length_cons]
        omega
      · simp [R₁, hw_len, hw_R]
  obtain ⟨A', B', hA'B', hmiss⟩ := h3 R₁ R₂ b₁ b₂ hR₁_comp hR₂_comp hb₁_comp hb₂_comp hpoly_all hdisj_all
  obtain ⟨i, hi⟩ := hRE_enum A' hA'B'.memA
  obtain ⟨j, hj⟩ := hRE_enum B' hA'B'.memB
  obtain ⟨f, hf_poly, hfA, hfB⟩ := hcomp A' B' hA'B'
  obtain ⟨k, hk⟩ := hF_enum f hf_poly
  let n : ℕ := Nat.pair i (Nat.pair j k)
  have hnI : idxI n = i := by simp [idxI, n]
  have hnJ : idxJ n = j := by simp [idxJ, n]
  have hnK : idxK n = k := by simp [idxK, n]
  obtain ⟨x, hx | hx⟩ := hmiss n
  · have hiff : A' x = false ↔ ∃ w : List Bool, w.length ≤ b₁ (n, x.length) ∧ R₁ (n, (x, w)) = true := by
      constructor
      · intro hAf
        obtain ⟨w, hw_len, hw_R⟩ := (hi x).mp hAf
        refine ⟨true :: w, ?_, ?_⟩
        · simp only [b₁, hnI, List.length_cons]
          omega
        · simp [R₁, hnI, hw_len, hw_R]
      · rintro ⟨w, hw_len, hw_R⟩
        cases w with
        | nil => simp [R₁] at hw_R
        | cons b w' =>
          cases b with
          | true =>
            simp only [R₁, hnI, Bool.and_eq_true, decide_eq_true_eq] at hw_R
            exact (hi x).mpr ⟨w', hw_R.1, hw_R.2⟩
          | false =>
            simp only [R₁, hnK, hk, Bool.and_eq_true, decide_eq_true_eq] at hw_R
            have hAc : (Aᶜ) (f x) = true := (hRA_spec (f x)).mpr ⟨w', hw_R.1, hw_R.2⟩
            have hAf : A (f x) = false := by simpa using hAc
            cases hA'x : A' x with
            | false => rfl
            | true =>
              have hAfx := hfA x hA'x
              rw [hAfx] at hAf
              cases hAf
    cases hA'x : A' x with
    | true =>
      have h1 := hx.mp hA'x
      have h2 := hiff.mpr h1
      rw [hA'x] at h2
      cases h2
    | false =>
      have h1 := hiff.mp hA'x
      have h2 := hx.mpr h1
      rw [hA'x] at h2
      cases h2
  · have hiff : B' x = false ↔ ∃ w : List Bool, w.length ≤ b₂ (n, x.length) ∧ R₂ (n, (x, w)) = true := by
      constructor
      · intro hBf
        obtain ⟨w, hw_len, hw_R⟩ := (hj x).mp hBf
        refine ⟨true :: w, ?_, ?_⟩
        · simp only [b₂, hnJ, List.length_cons]
          omega
        · simp [R₂, hnJ, hw_len, hw_R]
      · rintro ⟨w, hw_len, hw_R⟩
        cases w with
        | nil => simp [R₂] at hw_R
        | cons b w' =>
          cases b with
          | true =>
            simp only [R₂, hnJ, Bool.and_eq_true, decide_eq_true_eq] at hw_R
            exact (hj x).mpr ⟨w', hw_R.1, hw_R.2⟩
          | false =>
            simp only [R₂, hnK, hk, Bool.and_eq_true, decide_eq_true_eq] at hw_R
            have hBc : (Bᶜ) (f x) = true := (hRB_spec (f x)).mpr ⟨w', hw_R.1, hw_R.2⟩
            have hBf : B (f x) = false := by simpa using hBc
            cases hB'x : B' x with
            | false => rfl
            | true =>
              have hBfx := hfB x hB'x
              rw [hBfx] at hBf
              cases hBf
    cases hB'x : B' x with
    | true =>
      have h1 := hx.mp hB'x
      have h2 := hiff.mpr h1
      rw [hB'x] at h2
      cases h2
    | false =>
      have h1 := hiff.mp hB'x
      have h2 := hx.mpr h1
      rw [hB'x] at h2
      cases h2

end OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1
