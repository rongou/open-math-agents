import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: additive-combinatorial reduction via Entropic PFR

We connect the Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
Gowers–Green–Manners–Tao (2023) Entropic Polynomial Freiman–Ruzsa (PFR) Theorem over `𝔽₂ⁿ`.

For any probability distribution `p` on `(Finset (Fin n), symmDiff) ≅ 𝔽₂ⁿ` with Shannon entropy
`H(p)`, mean Hamming weight `I = ∑_S |S| p(S)`, and entropic self-doubling
`D = H(p * p) - H(p)` (where `(p * p)(S) = ∑_A p(A) p(S ∆ A)`):

1. Suppose `p` satisfies Entropic PFR (`H1`): there is a `symmDiff`-subgroup `V` of `Finset (Fin n)`
   such that `H(p * U_V) - (1/2) H(p) - (1/2) log₂ |V| ≤ K · D`.
2. By induction on `n`, every `symmDiff`-subgroup `V` admits an information set `J ⊆ Fin n` of
   size `|J| = log₂ |V|` such that the restriction `A ↦ A ∩ J` is a bijection from `V` onto `2^J`.
3. Letting `c(S) = ∑_{A ∈ V} p(S ∆ A)` be the coset mass of `S + V`, we have the exact identity
   `H(p * U_V) = log₂ |V| + ∑_S p(S) log₂(1 / c(S))`.
4. Comparing `p(S) / c(S)` against the marginal product distribution on `J` via Gibbs' inequality
   and the elementary tangent bound `h₂(t) ≤ 1/2 + 2 t` yields
   `H(p) - ∑_S p(S) log₂(1 / c(S)) ≤ (1/2) log₂ |V| + 2 I`.
5. Adding the two inequalities cancels both `∑_S p(S) log₂(1 / c(S))` and `(1/2) log₂ |V|`, giving
   the general PFR–Hamming entropy inequality
   `H(p) ≤ 4 · I + 2 K · D`.

Applying this to `p(S) = f̂(S)²` reduces the full FEI conjecture to:
* `H1`: Entropic PFR on `(Finset (Fin n), symmDiff)` (Gowers–Green–Manners–Tao 2023).
* `H2`: Fourier Entropic Doubling `H(f̂² * f̂²) - H(f̂²) ≤ C · I(f)` (an exact equivalent of FEI).
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R3

open OMA.S_wpc_entropy_influence_conjecture

/-- Entropic Polynomial Freiman–Ruzsa (PFR) theorem on `(Finset (Fin n), symmDiff) ≅ 𝔽₂ⁿ`
(Gowers–Green–Manners–Tao 2023): every probability distribution `p` has entropic Ruzsa distance
at most `K · (H(p * p) - H(p))` from the uniform distribution on some `symmDiff`-subgroup `V`. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (p : Finset (Fin n) → ℝ),
    (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin n), p S = 1) →
    ∃ V : Finset (Finset (Fin n)),
      ∅ ∈ V ∧ (∀ A ∈ V, ∀ B ∈ V, symmDiff A B ∈ V) ∧
      (∑ S : Finset (Fin n),
        (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)) *
          Real.logb 2 (1 / (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)))) -
      (1 / 2 : ℝ) * (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) -
      (1 / 2 : ℝ) * Real.logb 2 (V.card : ℝ)
      ≤ K * ((∑ S : Finset (Fin n),
          (∑ A : Finset (Fin n), p A * p (symmDiff S A)) *
            Real.logb 2 (1 / (∑ A : Finset (Fin n), p A * p (symmDiff S A)))) -
        (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)))

/-- Fourier Entropic Doubling Conjecture (exact additive-combinatorial equivalent of FEI):
for every Boolean function `f`, the entropic self-doubling `H(f̂² * f̂²) - H(f̂²)` of its Fourier
spectrum in `(Finset (Fin n), symmDiff) ≅ 𝔽₂ⁿ` is bounded by `C · I(f)`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∑ S : Finset (Fin n),
      (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff S A) ^ 2) *
        Real.logb 2 (1 / (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff S A) ^ 2))) -
    spectralEntropy f
    ≤ C * totalInfluence f

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

lemma sum_insertNth {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, F x =
      ∑ y : Fin n → Bool, (F (Fin.insertNth i false y) + F (Fin.insertNth i true y)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) i p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) i b y) ?_
        ext j
        exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y j
      right_inv := fun x => by
        dsimp only
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) i (x i) (fun k => x (i.succAbove k))
        · intro k
          exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i (x i)
            (fun k => x (i.succAbove k)) k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth i true y) + F (Fin.insertNth i false y) = _
  ring

lemma prod_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n))
    (b : Bool) (y : Fin n → Bool) :
    ∏ j ∈ T.map (Fin.succAboveEmb i), sgn ((Fin.insertNth i b y : Fin (n + 1) → Bool) j) =
      ∏ j ∈ T, sgn (y j) := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.succAboveEmb]

lemma not_mem_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne i j

lemma fourier_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (fun y => f (Fin.insertNth i false y)) T +
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i, Finset.sum_add_distrib]
  simp_rw [prod_map_succAbove]
  rw [pow_succ]
  ring

lemma fourier_insert_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (fun y => f (Fin.insertNth i false y)) T -
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i]
  have hni : i ∉ T.map (Fin.succAboveEmb i) := not_mem_map_succAbove i T
  have hterm : ∀ y : Fin n → Bool,
      sgn (f (Fin.insertNth i false y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i false y) j) +
        sgn (f (Fin.insertNth i true y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i true y) j) =
      sgn (f (Fin.insertNth i false y)) * (∏ j ∈ T, sgn (y j)) -
        sgn (f (Fin.insertNth i true y)) * (∏ j ∈ T, sgn (y j)) := by
    intro y
    rw [Finset.prod_insert hni, Finset.prod_insert hni, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same, prod_map_succAbove, prod_map_succAbove]
    simp [sgn]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, pow_succ]
  ring

lemma sum_finset_split_coord {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        (G S + G (insert i S)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => i ∉ S)]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S₁ h₁ S₂ h₂ heq
    have hm₁ : i ∈ S₁ := by simpa using (Finset.mem_filter.mp h₁).2
    have hm₂ : i ∈ S₂ := by simpa using (Finset.mem_filter.mp h₂).2
    rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]
  · intro T hT
    have hni : i ∉ T := (Finset.mem_filter.mp hT).2
    refine ⟨insert i T, ?_, Finset.erase_insert hni⟩
    simp
  · intro S hS
    have hm : i ∈ S := by simpa using (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase hm]

lemma sum_filter_not_mem_eq_map {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S), G S =
      ∑ T : Finset (Fin n), G (T.map (Fin.succAboveEmb i)) := by
  symm
  refine Finset.sum_bij (fun T _ => T.map (Fin.succAboveEmb i)) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_map_succAbove i T⟩
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective (Fin.succAboveEmb i) h
  · intro S hS
    have hni : i ∉ S := (Finset.mem_filter.mp hS).2
    refine ⟨Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ S), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx
      have hne : x ≠ i := fun h => hni (h ▸ hx)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, hx, rfl⟩
  · intro T _
    rfl

lemma parseval : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
    intro f
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton]
    unfold S_wpc_entropy_influence_conjecture.fourier
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hfun, Finset.sum_singleton]
    simp [sgn_sq]
  | succ n ih =>
    intro f
    let i : Fin (n + 1) := 0
    rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i]
    have hstep : ∀ T : Finset (Fin n),
        fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 =
        (fourier (fun y => f (Fin.insertNth i false y)) T ^ 2 +
          fourier (fun y => f (Fin.insertNth i true y)) T ^ 2) / 2 := by
      intro T
      rw [fourier_map_succAbove, fourier_insert_map_succAbove]
      ring
    simp_rw [hstep]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ih]
    norm_num

lemma symmDiff_inter_distrib {α : Type*} [DecidableEq α] (A B J : Finset α) :
    symmDiff A B ∩ J = symmDiff (A ∩ J) (B ∩ J) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

lemma symmDiff_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (A B : Finset α) :
    symmDiff (A.map e) (B.map e) = (symmDiff A B).map e := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_map]
  constructor
  · rintro (⟨⟨a, ha, rfl⟩, hb⟩ | ⟨⟨b, hb, rfl⟩, ha⟩)
    · refine ⟨a, Or.inl ⟨ha, fun h => hb ⟨a, h, rfl⟩⟩, rfl⟩
    · refine ⟨b, Or.inr ⟨hb, fun h => ha ⟨b, h, rfl⟩⟩, rfl⟩
  · rintro ⟨a, (⟨ha, hb⟩ | ⟨hb, ha⟩), rfl⟩
    · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hbm, hba⟩ => hb (e.injective hba ▸ hbm)⟩
    · exact Or.inr ⟨⟨a, hb, rfl⟩, fun ⟨b, ham, hba⟩ => ha (e.injective hba ▸ ham)⟩

/-- Information-set lemma for subgroups of `(Finset (Fin n), symmDiff) ≅ 𝔽₂ⁿ`:
every `symmDiff`-subgroup `V` has cardinality `2 ^ |J|` for some `J ⊆ Fin n` such that
intersection with `J` is injective on `V` (hence bijective onto `J.powerset`). -/
lemma exists_info_set : ∀ (n : ℕ) (V : Finset (Finset (Fin n))),
    ∅ ∈ V → (∀ A ∈ V, ∀ B ∈ V, symmDiff A B ∈ V) →
    ∃ J : Finset (Fin n),
      V.card = 2 ^ J.card ∧
      ∀ A ∈ V, ∀ B ∈ V, A ∩ J = B ∩ J → A = B := by
  intro n
  induction n with
  | zero =>
    intro V h0 _
    refine ⟨∅, ?_, ?_⟩
    · have hV : V = {∅} := by
        ext A
        simp only [Finset.mem_singleton]
        constructor
        · intro _; exact Finset.eq_empty_of_isEmpty A
        · rintro rfl; exact h0
      rw [hV]
      simp
    · intro A _ B _ _
      rw [Finset.eq_empty_of_isEmpty A, Finset.eq_empty_of_isEmpty B]
  | succ n ih =>
    intro V h0 hclosed
    let e : Fin n ↪ Fin (n + 1) := Fin.succAboveEmb 0
    let V0 : Finset (Finset (Fin (n + 1))) := V.filter (fun A => (0 : Fin (n + 1)) ∉ A)
    let W0 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun T : Finset (Fin n) => T.map e ∈ V)
    have hW0_0 : ∅ ∈ W0 := by
      simp [W0, h0]
    have hW0_closed : ∀ A ∈ W0, ∀ B ∈ W0, symmDiff A B ∈ W0 := by
      intro A hA B hB
      simp only [W0, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB ⊢
      rw [← symmDiff_map]
      exact hclosed _ hA _ hB
    have hV0_card : V0.card = W0.card := by
      symm
      refine Finset.card_bij (fun T _ => T.map e) ?_ ?_ ?_
      · intro T hT
        have hm : T.map e ∈ V := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨hm, not_mem_map_succAbove 0 T⟩
      · intro T₁ _ T₂ _ h
        exact Finset.map_injective e h
      · intro A hA
        obtain ⟨hAV, hni⟩ := Finset.mem_filter.mp hA
        let T := Finset.univ.filter (fun j : Fin n => (0 : Fin (n + 1)).succAbove j ∈ A)
        have hmap : T.map e = A := by
          ext x
          simp only [T, e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hne : x ≠ 0 := fun h => hni (h ▸ hx)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, hx, rfl⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap.symm ▸ hAV⟩, hmap⟩
    obtain ⟨J0, hJ0_card, hJ0_inj⟩ := ih W0 hW0_0 hW0_closed
    by_cases hex : ∃ C ∈ V, (0 : Fin (n + 1)) ∈ C
    · obtain ⟨C, hCV, h0C⟩ := hex
      let V1 : Finset (Finset (Fin (n + 1))) := V.filter (fun A => (0 : Fin (n + 1)) ∈ A)
      have hV1_card : V1.card = V0.card := by
        symm
        refine Finset.card_bij (fun A _ => symmDiff A C) ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAV, h0A⟩ := Finset.mem_filter.mp hA
          refine Finset.mem_filter.mpr ⟨hclosed A hAV C hCV, ?_⟩
          simp [Finset.mem_symmDiff, h0A, h0C]
        · intro A₁ _ A₂ _ h
          have := congrArg (fun X => symmDiff X C) h
          simpa using this
        · intro B hB
          obtain ⟨hBV, h0B⟩ := Finset.mem_filter.mp hB
          refine ⟨symmDiff B C, Finset.mem_filter.mpr ⟨hclosed B hBV C hCV, ?_⟩, ?_⟩
          · simp [Finset.mem_symmDiff, h0B, h0C]
          · simp
      have hV_split : V.card = V0.card + V1.card := by
        have hun : V0 ∪ V1 = V := by
          ext A; simp only [V0, V1, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint V0 V1 := by
          rw [Finset.disjoint_left]
          intro A hA0 hA1
          exact (Finset.mem_filter.mp hA0).2 (Finset.mem_filter.mp hA1).2
        rw [← hun, Finset.card_union_of_disjoint hdisj]
      let J : Finset (Fin (n + 1)) := insert 0 (J0.map e)
      have h0J : (0 : Fin (n + 1)) ∉ J0.map e := not_mem_map_succAbove 0 J0
      refine ⟨J, ?_, ?_⟩
      · have hJc : J.card = J0.card + 1 := by
          dsimp only [J]
          rw [Finset.card_insert_of_notMem h0J, Finset.card_map]
        rw [hV_split, hV1_card, hV0_card, hJ0_card, hJc, pow_succ]
        ring
      · intro A hAV B hBV hAB
        let D := symmDiff A B
        have hDV : D ∈ V := hclosed A hAV B hBV
        have hDJ : D ∩ J = ∅ := by
          dsimp only [D]
          rw [symmDiff_inter_distrib, hAB, symmDiff_self]
          rfl
        have h0D : (0 : Fin (n + 1)) ∉ D := by
          intro h0m
          have : (0 : Fin (n + 1)) ∈ D ∩ J :=
            Finset.mem_inter.mpr ⟨h0m, Finset.mem_insert_self 0 _⟩
          rw [hDJ] at this
          exact Finset.notMem_empty _ this
        let D' := Finset.univ.filter (fun j : Fin n => (0 : Fin (n + 1)).succAbove j ∈ D)
        have hDmap : D'.map e = D := by
          ext x
          simp only [D', e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hne : x ≠ 0 := fun h => h0D (h ▸ hx)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, hx, rfl⟩
        have hD'W : D' ∈ W0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDmap.symm ▸ hDV⟩
        have hD'J0 : D' ∩ J0 = ∅ ∩ J0 := by
          ext j
          simp only [Finset.mem_inter, Finset.empty_inter, Finset.notMem_empty, iff_false, not_and]
          intro hjD' hjJ0
          have h1 : e j ∈ D := by
            rw [← hDmap]
            exact Finset.mem_map.mpr ⟨j, hjD', rfl⟩
          have h2 : e j ∈ J := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hjJ0, rfl⟩)
          have h3 : e j ∈ D ∩ J := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hDJ] at h3
          exact Finset.notMem_empty _ h3
        have hD'0 : D' = ∅ := hJ0_inj D' hD'W ∅ hW0_0 hD'J0
        have hD0 : D = ∅ := by rw [← hDmap, hD'0, Finset.map_empty]
        exact symmDiff_eq_bot.mp hD0
    · push Not at hex
      have hVV0 : V = V0 := by
        ext A
        simp only [V0, Finset.mem_filter]
        exact ⟨fun h => ⟨h, hex A h⟩, fun h => h.1⟩
      let J : Finset (Fin (n + 1)) := J0.map e
      refine ⟨J, ?_, ?_⟩
      · rw [hVV0, hV0_card, hJ0_card]
        dsimp only [J]
        rw [Finset.card_map]
      · intro A hAV B hBV hAB
        let D := symmDiff A B
        have hDV : D ∈ V := hclosed A hAV B hBV
        have h0D : (0 : Fin (n + 1)) ∉ D := hex D hDV
        have hDJ : D ∩ J = ∅ := by
          dsimp only [D]
          rw [symmDiff_inter_distrib, hAB, symmDiff_self]
          rfl
        let D' := Finset.univ.filter (fun j : Fin n => (0 : Fin (n + 1)).succAbove j ∈ D)
        have hDmap : D'.map e = D := by
          ext x
          simp only [D', e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hne : x ≠ 0 := fun h => h0D (h ▸ hx)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, hx, rfl⟩
        have hD'W : D' ∈ W0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDmap.symm ▸ hDV⟩
        have hD'J0 : D' ∩ J0 = ∅ ∩ J0 := by
          ext j
          simp only [Finset.mem_inter, Finset.empty_inter, Finset.notMem_empty, iff_false, not_and]
          intro hjD' hjJ0
          have h1 : e j ∈ D := by
            rw [← hDmap]
            exact Finset.mem_map.mpr ⟨j, hjD', rfl⟩
          have h2 : e j ∈ J := Finset.mem_map.mpr ⟨j, hjJ0, rfl⟩
          have h3 : e j ∈ D ∩ J := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hDJ] at h3
          exact Finset.notMem_empty _ h3
        have hD'0 : D' = ∅ := hJ0_inj D' hD'W ∅ hW0_0 hD'J0
        have hD0 : D = ∅ := by rw [← hDmap, hD'0, Finset.map_empty]
        exact symmDiff_eq_bot.mp hD0

lemma sum_prod_bool_weights {α : Type*} [DecidableEq α] (J : Finset α) (μ : α → ℝ) :
    ∑ U ∈ J.powerset, ∏ j ∈ J, (if j ∈ U then μ j else 1 - μ j) = 1 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ U ∈ s.powerset, ∏ j ∈ insert a s, (if j ∈ U then μ j else 1 - μ j) =
          (1 - μ a) * ∑ U ∈ s.powerset, ∏ j ∈ s, (if j ∈ U then μ j else 1 - μ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [Finset.prod_insert ha, if_neg haU]
      have h2 : ∑ U ∈ s.powerset.image (insert a),
            ∏ j ∈ insert a s, (if j ∈ U then μ j else 1 - μ j) =
          μ a * ∑ U ∈ s.powerset, ∏ j ∈ s, (if j ∈ U then μ j else 1 - μ j) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU => ?_
          rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a U)]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ a := fun h => ha (h ▸ hj)
          simp [hne]
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun X => X.erase a) heq
          rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      obtain ⟨U', _, rfl⟩ := Finset.mem_image.mp hU2
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a U'))

lemma binary_entropy_linear_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log (1 / t) + (1 - t) * Real.log (1 / (1 - t)) ≤ 1 / 4 + Real.log 4 * t := by
  have h1 : t * Real.log (1 / t) ≤ Real.log 4 * t + 1 / 4 - t := by
    by_cases ht : t = 0
    · rw [ht]; norm_num
    have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hrew : 1 / t = 4 * (1 / (4 * t)) := by field_simp [hpos.ne']
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
    have hle : Real.log (1 / (4 * t)) ≤ 1 / (4 * t) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hsimp : t * (1 / (4 * t) - 1) = 1 / 4 - t := by field_simp [hpos.ne']
    linarith
  have h2 : (1 - t) * Real.log (1 / (1 - t)) ≤ t := by
    by_cases ht : t = 1
    · rw [ht]; simp
    have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
    have hle : Real.log (1 / (1 - t)) ≤ 1 / (1 - t) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hsimp : (1 - t) * (1 / (1 - t) - 1) = t := by field_simp [hpos.ne']; ring
    linarith
  linarith

lemma binary_entropy_logb_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.logb 2 (1 / t) + (1 - t) * Real.logb 2 (1 / (1 - t)) ≤ 1 / 2 + 2 * t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hnat := binary_entropy_linear_bound t ht0 ht1
  rw [hlog4] at hnat
  simp only [Real.logb]
  have hrew : t * (Real.log (1 / t) / Real.log 2) +
      (1 - t) * (Real.log (1 / (1 - t)) / Real.log 2) =
      (t * Real.log (1 / t) + (1 - t) * Real.log (1 / (1 - t))) / Real.log 2 := by ring
  rw [hrew, div_le_iff₀ hlog2]
  nlinarith

/-- Core PFR–Hamming entropy inequality: for any probability distribution `p` on `Finset (Fin n)`
and any `symmDiff`-subgroup `V`, the entropy `H(p)` is controlled by `4 · E[|S|]` plus
`2 · (H(p * U_V) - (1/2) H(p) - (1/2) log₂ |V|)`. -/
lemma pfr_hamming_bound {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp_nn : ∀ S, 0 ≤ p S) (hp_sum : ∑ S : Finset (Fin n), p S = 1)
    (V : Finset (Finset (Fin n))) (h0 : ∅ ∈ V) (hclosed : ∀ A ∈ V, ∀ B ∈ V, symmDiff A B ∈ V) :
    (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) ≤
      4 * (∑ S : Finset (Fin n), (S.card : ℝ) * p S) +
      2 * ((∑ S : Finset (Fin n),
        (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)) *
          Real.logb 2 (1 / (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)))) -
      (1 / 2 : ℝ) * (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) -
      (1 / 2 : ℝ) * Real.logb 2 (V.card : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV_pos : 0 < V.card := Finset.card_pos.mpr ⟨∅, h0⟩
  have hV_posR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_pos
  -- Coset mass c S = ∑_{A ∈ V} p (S ∆ A) and smoothed distribution q S = c S / |V|
  let c : Finset (Fin n) → ℝ := fun S => ∑ A ∈ V, p (symmDiff S A)
  let q : Finset (Fin n) → ℝ := fun S => ∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)
  have hq_eq : ∀ S, q S = c S / (V.card : ℝ) := by
    intro S; dsimp only [q, c]; rw [Finset.sum_div]
  have hc_nn : ∀ S, 0 ≤ c S := fun S => Finset.sum_nonneg fun A _ => hp_nn _
  have hc_inv : ∀ S, ∀ B ∈ V, c (symmDiff S B) = c S := by
    intro S B hB
    dsimp only [c]
    refine Finset.sum_bij (fun A _ => symmDiff B A) ?_ ?_ ?_ ?_
    · intro A hA; exact hclosed B hB A hA
    · intro A₁ _ A₂ _ h
      have := congrArg (fun X => symmDiff B X) h
      simpa [symmDiff_assoc] using this
    · intro A hA
      exact ⟨symmDiff B A, hclosed B hB A hA, by simp⟩
    · intro A _
      rw [symmDiff_assoc]
  have hq_sum : ∑ S : Finset (Fin n), q S = 1 := by
    simp_rw [hq_eq, ← Finset.sum_div]
    dsimp only [c]
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ V, ∑ S : Finset (Fin n), p (symmDiff S A) = 1 := by
      intro A _
      let e : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun S => symmDiff S A
          invFun := fun S => symmDiff S A
          left_inv := fun S => by simp
          right_inv := fun S => by simp }
      change ∑ S : Finset (Fin n), p (e S) = 1
      rw [Equiv.sum_comp e p]
      exact hp_sum
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self hV_posR.ne']
  -- Step 1: Exact quotient-coset identity H(q) = log₂ |V| + ∑_S p S * log₂(1 / c S)
  have hHq : ∑ S : Finset (Fin n), q S * Real.logb 2 (1 / q S) =
      Real.logb 2 (V.card : ℝ) + ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / c S) := by
    have h1 : ∑ S : Finset (Fin n), q S * Real.logb 2 (1 / q S) =
        ∑ S : Finset (Fin n), (q S * Real.logb 2 (V.card : ℝ) + q S * Real.logb 2 (1 / c S)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hc0 : c S = 0
      · have hq0 : q S = 0 := by rw [hq_eq, hc0, zero_div]
        simp [hq0]
      have hc_pos : 0 < c S := lt_of_le_of_ne (hc_nn S) (Ne.symm hc0)
      rw [hq_eq]
      have hdiv : 1 / (c S / (V.card : ℝ)) = (V.card : ℝ) * (1 / c S) := by
        field_simp [hc_pos.ne', hV_posR.ne']
      rw [hdiv, Real.logb_mul hV_posR.ne' (one_div_ne_zero hc_pos.ne')]
      ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    congr 1
    have h2 : ∑ S : Finset (Fin n), q S * Real.logb 2 (1 / c S) =
        (∑ A ∈ V, ∑ S : Finset (Fin n), p (symmDiff S A) * Real.logb 2 (1 / c S)) /
          (V.card : ℝ) := by
      simp_rw [hq_eq, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      dsimp only [c]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h2]
    have hinner : ∀ A ∈ V,
        ∑ S : Finset (Fin n), p (symmDiff S A) * Real.logb 2 (1 / c S) =
        ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / c S) := by
      intro A hA
      let e : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun S => symmDiff S A
          invFun := fun S => symmDiff S A
          left_inv := fun S => by simp
          right_inv := fun S => by simp }
      have heq : ∀ S, p (symmDiff S A) * Real.logb 2 (1 / c S) =
          p (e S) * Real.logb 2 (1 / c (e S)) := by
        intro S
        change p (symmDiff S A) * Real.logb 2 (1 / c S) =
          p (symmDiff S A) * Real.logb 2 (1 / c (symmDiff S A))
        rw [hc_inv S A hA]
      simp_rw [heq]
      exact Equiv.sum_comp e (fun S => p S * Real.logb 2 (1 / c S))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hV_posR.ne']
  -- Step 2: Information set J with |V| = 2^|J| and bijection A ↦ (T ∆ A) ∩ J
  obtain ⟨J, hJ_card, hJ_inj⟩ := exists_info_set n V h0 hclosed
  have hlogV : Real.logb 2 (V.card : ℝ) = (J.card : ℝ) := by
    rw [hJ_card]
    push_cast
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ hlog2.ne']
  let μ : Fin n → ℝ := fun j => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), p S
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => Finset.sum_nonneg fun S _ => hp_nn S
  have hμ_le1 : ∀ j, μ j ≤ 1 := by
    intro j
    rw [← hp_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => hp_nn S
  have h1mμ_eq : ∀ j, 1 - μ j =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S), p S := by
    intro j
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
      (p := fun S : Finset (Fin n) => j ∈ S) (f := p)
    linarith
  let r : Finset (Fin n) → ℝ := fun S => ∏ j ∈ J, (if j ∈ S then μ j else 1 - μ j)
  have hr_sum_coset : ∀ T : Finset (Fin n), ∑ A ∈ V, r (symmDiff T A) = 1 := by
    intro T
    rw [← sum_prod_bool_weights J μ]
    refine Finset.sum_bij (fun A _ => (symmDiff T A) ∩ J) ?_ ?_ ?_ ?_
    · intro A _
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro A₁ hA₁ A₂ hA₂ h
      have h' : (symmDiff A₁ A₂) ∩ J = ∅ := by
        have h1 : symmDiff (symmDiff T A₁) (symmDiff T A₂) = symmDiff A₁ A₂ := by
          ext x; simp only [Finset.mem_symmDiff]; tauto
        rw [← h1, symmDiff_inter_distrib, h, symmDiff_self]
        rfl
      have h2 : A₁ ∩ J = A₂ ∩ J := by
        rw [symmDiff_inter_distrib] at h'
        exact symmDiff_eq_bot.mp h'
      exact hJ_inj A₁ hA₁ A₂ hA₂ h2
    · intro U hU
      have hcard_eq : (V.image (fun A => (symmDiff T A) ∩ J)).card = J.powerset.card := by
        rw [Finset.card_image_of_injOn]
        · rw [hJ_card, Finset.card_powerset]
        · intro A₁ hA₁ A₂ hA₂ h
          dsimp only at h
          have h' : (symmDiff A₁ A₂) ∩ J = ∅ := by
            have h1 : symmDiff (symmDiff T A₁) (symmDiff T A₂) = symmDiff A₁ A₂ := by
              ext x; simp only [Finset.mem_symmDiff]; tauto
            rw [← h1, symmDiff_inter_distrib, h, symmDiff_self]
            rfl
          rw [symmDiff_inter_distrib] at h'
          exact hJ_inj A₁ hA₁ A₂ hA₂ (symmDiff_eq_bot.mp h')
      have hsub : V.image (fun A => (symmDiff T A) ∩ J) ⊆ J.powerset := by
        intro X hX
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hX
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      rw [← heq] at hU
      obtain ⟨A, hAV, hAU⟩ := Finset.mem_image.mp hU
      exact ⟨A, hAV, hAU⟩
    · intro A _
      dsimp only [r]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [hj]
  have hcr_sum : ∑ S : Finset (Fin n), c S * r S = 1 := by
    dsimp only [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ V,
        ∑ S : Finset (Fin n), p (symmDiff S A) * r S =
        ∑ T : Finset (Fin n), p T * r (symmDiff T A) := by
      intro A _
      let e : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun T => symmDiff T A
          invFun := fun T => symmDiff T A
          left_inv := fun T => by simp
          right_inv := fun T => by simp }
      rw [← Equiv.sum_comp e (fun S => p (symmDiff S A) * r S)]
      refine Finset.sum_congr rfl fun T _ => ?_
      change p (symmDiff (symmDiff T A) A) * r (symmDiff T A) = _
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hr_sum_coset, mul_one]
    exact hp_sum
  -- Step 3: Gibbs inequality comparing p S / c S with r S
  have hgibbs_nat :
      ∑ S : Finset (Fin n), p S * Real.log (1 / p S) -
      ∑ S : Finset (Fin n), p S * Real.log (1 / c S) ≤
      ∑ j ∈ J, (μ j * Real.log (1 / μ j) + (1 - μ j) * Real.log (1 / (1 - μ j))) := by
    have hpt : ∀ S : Finset (Fin n),
        p S * Real.log (1 / p S) - p S * Real.log (1 / c S) ≤
        p S * (∑ j ∈ J, Real.log (1 / (if j ∈ S then μ j else 1 - μ j))) + c S * r S - p S := by
      intro S
      by_cases hp0 : p S = 0
      · rw [hp0]
        simp only [zero_mul, sub_self, zero_add, sub_zero]
        have hr_nn : 0 ≤ r S := Finset.prod_nonneg fun j _ => by
          split_ifs
          · exact hμ_nn j
          · linarith [hμ_le1 j]
        exact mul_nonneg (hc_nn S) hr_nn
      have hp_pos : 0 < p S := lt_of_le_of_ne (hp_nn S) (Ne.symm hp0)
      have hc_ge_p : p S ≤ c S := by
        dsimp only [c]
        have h := Finset.single_le_sum (f := fun A => p (symmDiff S A))
          (fun A _ => hp_nn _) h0
        have hS0 : symmDiff S ∅ = S := by ext x; simp [Finset.mem_symmDiff]
        rwa [hS0] at h
      have hc_pos : 0 < c S := lt_of_lt_of_le hp_pos hc_ge_p
      have hfac_pos : ∀ j ∈ J, 0 < (if j ∈ S then μ j else 1 - μ j) := by
        intro j _
        split_ifs with hj
        · have hle : p S ≤ μ j := Finset.single_le_sum (f := p) (fun T _ => hp_nn T)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          linarith
        · rw [h1mμ_eq j]
          have hle : p S ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => j ∉ T), p T :=
            Finset.single_le_sum (f := p) (fun T _ => hp_nn T)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          linarith
      have hr_pos : 0 < r S := Finset.prod_pos hfac_pos
      have hlog_r : ∑ j ∈ J, Real.log (1 / (if j ∈ S then μ j else 1 - μ j)) =
          Real.log (1 / r S) := by
        dsimp only [r]
        rw [one_div, Real.log_inv, Real.log_prod fun j hj => (hfac_pos j hj).ne',
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_div, Real.log_inv]
      rw [hlog_r]
      have hrew1 : p S * Real.log (1 / p S) - p S * Real.log (1 / c S) =
          p S * Real.log (c S / p S) := by
        rw [← mul_sub, ← Real.log_div (one_div_ne_zero hp_pos.ne') (one_div_ne_zero hc_pos.ne')]
        congr 2; field_simp
      rw [hrew1]
      have hsplit : c S / p S = (1 / r S) * (c S * r S / p S) := by
        field_simp [hp_pos.ne', hr_pos.ne']
      rw [hsplit, Real.log_mul (one_div_ne_zero hr_pos.ne')
        (div_pos (mul_pos hc_pos hr_pos) hp_pos).ne']
      have hle : Real.log (c S * r S / p S) ≤ c S * r S / p S - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (mul_pos hc_pos hr_pos) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
      have hsimp : p S * (c S * r S / p S - 1) = c S * r S - p S := by
        field_simp [hp_pos.ne']
      linarith
    have hsum_le := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hpt S
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcr_sum, hp_sum]
      at hsum_le
    have hswap : ∑ S : Finset (Fin n),
        p S * (∑ j ∈ J, Real.log (1 / (if j ∈ S then μ j else 1 - μ j))) =
        ∑ j ∈ J, (μ j * Real.log (1 / μ j) + (1 - μ j) * Real.log (1 / (1 - μ j))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) => j ∈ S)]
      have hA : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
          p S * Real.log (1 / (if j ∈ S then μ j else 1 - μ j)) =
          μ j * Real.log (1 / μ j) := by
        have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
            p S * Real.log (1 / (if j ∈ S then μ j else 1 - μ j)) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
              p S * Real.log (1 / μ j) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [if_pos (Finset.mem_filter.mp hS).2]
        rw [hcongr, ← Finset.sum_mul]
      have hB : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S),
          p S * Real.log (1 / (if j ∈ S then μ j else 1 - μ j)) =
          (1 - μ j) * Real.log (1 / (1 - μ j)) := by
        have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S),
            p S * Real.log (1 / (if j ∈ S then μ j else 1 - μ j)) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S),
              p S * Real.log (1 / (1 - μ j)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [if_neg (Finset.mem_filter.mp hS).2]
        rw [hcongr, ← Finset.sum_mul, h1mμ_eq j]
      rw [hA, hB]
    linarith
  -- Step 4: Divide by log 2 and apply h₂(μ j) ≤ 1/2 + 2 μ j
  have hgibbs_logb :
      ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S) -
      ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / c S) ≤
      ∑ j ∈ J, (1 / 2 + 2 * μ j) := by
    have hdiv := div_le_div_of_nonneg_right hgibbs_nat hlog2.le
    have hL : (∑ S : Finset (Fin n), p S * Real.log (1 / p S) -
        ∑ S : Finset (Fin n), p S * Real.log (1 / c S)) / Real.log 2 =
        ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S) -
        ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / c S) := by
      rw [sub_div, Finset.sum_div, Finset.sum_div]
      simp only [Real.logb, mul_div_assoc]
    have hR : (∑ j ∈ J, (μ j * Real.log (1 / μ j) + (1 - μ j) * Real.log (1 / (1 - μ j)))) /
        Real.log 2 =
        ∑ j ∈ J, (μ j * Real.logb 2 (1 / μ j) + (1 - μ j) * Real.logb 2 (1 / (1 - μ j))) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Real.logb]
      ring
    rw [hL, hR] at hdiv
    refine le_trans hdiv (Finset.sum_le_sum fun j _ => ?_)
    exact binary_entropy_logb_bound (μ j) (hμ_nn j) (hμ_le1 j)
  -- Step 5: Bound ∑ j ∈ J, μ j ≤ ∑ S, |S| * p S
  have hμ_sum_le : ∑ j ∈ J, μ j ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by
    have hsub : ∑ j ∈ J, μ j ≤ ∑ j : Fin n, μ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => hμ_nn j
    have hall : ∑ j : Fin n, μ j = ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by
      dsimp only [μ]
      have h1 : ∀ j : Fin n,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), p S =
          ∑ S : Finset (Fin n), (if j ∈ S then p S else 0) := fun j => Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by
        ext j; simp
      rw [hfilt]
    linarith
  -- Step 6: Combine everything linearly
  have hJ_sum : ∑ j ∈ J, ((1 / 2 : ℝ) + 2 * μ j) =
      (1 / 2 : ℝ) * (J.card : ℝ) + 2 * ∑ j ∈ J, μ j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hJ_sum, ← hlogV] at hgibbs_logb
  change (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) ≤
    4 * (∑ S : Finset (Fin n), (S.card : ℝ) * p S) +
    2 * ((∑ S : Finset (Fin n), q S * Real.logb 2 (1 / q S)) -
      (1 / 2 : ℝ) * (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) -
      (1 / 2 : ℝ) * Real.logb 2 (V.card : ℝ))
  rw [hHq]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  rintro ⟨K, hK_nn, hPFR⟩ ⟨C, hDbl⟩
  refine ⟨4 + 2 * K * max 0 C, fun n f => ?_⟩
  let p : Finset (Fin n) → ℝ := fun S => fourier f S ^ 2
  have hp_nn : ∀ S, 0 ≤ p S := fun S => sq_nonneg _
  have hp_sum : ∑ S : Finset (Fin n), p S = 1 := parseval n f
  obtain ⟨V, h0, hclosed, hV⟩ := hPFR n p hp_nn hp_sum
  have hbound := pfr_hamming_bound p hp_nn hp_sum V h0 hclosed
  have hdbl := hDbl n f
  have hI_nn : 0 ≤ totalInfluence f := Finset.sum_nonneg fun S _ => by positivity
  have hD_le :
      (∑ S : Finset (Fin n),
        (∑ A : Finset (Fin n), p A * p (symmDiff S A)) *
          Real.logb 2 (1 / (∑ A : Finset (Fin n), p A * p (symmDiff S A)))) -
      (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) ≤
      max 0 C * totalInfluence f := by
    have h1 : C * totalInfluence f ≤ max 0 C * totalInfluence f :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) hI_nn
    change (∑ S : Finset (Fin n),
        (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff S A) ^ 2) *
          Real.logb 2 (1 / (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff S A) ^ 2))) -
      spectralEntropy f ≤ max 0 C * totalInfluence f
    linarith
  have hKD := mul_le_mul_of_nonneg_left hD_le hK_nn
  change (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) ≤
    (4 + 2 * K * max 0 C) * (∑ S : Finset (Fin n), (S.card : ℝ) * p S)
  have hI_eq : totalInfluence f = ∑ S : Finset (Fin n), (S.card : ℝ) * p S := rfl
  rw [hI_eq] at hKD
  nlinarith

end OMA.R_wpc_entropy_influence_conjecture_R3
