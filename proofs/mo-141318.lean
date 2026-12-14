import OMAStatements.S_mo_141318

namespace OMA.S_mo_141318

private lemma exists_orth_covector :
    ∀ (s r : ℕ), s < r → ∀ (B : Fin s → Fin r → ℤ),
      ∃ α : Fin r → ℤ, (∃ i : Fin r, α i ≠ 0) ∧ ∀ j : Fin s, intDot α (B j) = 0 := by
  intro s
  induction s with
  | zero =>
    intro r hr B
    refine ⟨fun i => if i = ⟨0, hr⟩ then 1 else 0, ?_, ?_⟩
    · refine ⟨⟨0, hr⟩, ?_⟩
      simp
    · intro j
      exact Fin.elim0 j
  | succ s ih =>
    intro r hr B
    cases r with
    | zero => omega
    | succ r' =>
      by_cases h0 : ∃ p : Fin (r' + 1), B 0 p ≠ 0
      · rcases h0 with ⟨p, hp⟩
        set c : ℤ := B 0 p
        let B' : Fin s → Fin r' → ℤ := fun j k =>
          c * B j.succ (p.succAbove k) - B j.succ p * B 0 (p.succAbove k)
        obtain ⟨β, ⟨k₀, hk₀⟩, hβ⟩ := ih r' (by omega) B'
        let α : Fin (r' + 1) → ℤ :=
          p.insertNth (-∑ k : Fin r', β k * B 0 (p.succAbove k)) (fun k => c * β k)
        refine ⟨α, ?_, ?_⟩
        · refine ⟨p.succAbove k₀, ?_⟩
          have hval : α (p.succAbove k₀) = c * β k₀ := by
            simp [α]
          rw [hval]
          exact mul_ne_zero hp hk₀
        · intro j
          refine Fin.cases ?_ ?_ j
          · unfold intDot
            rw [Fin.sum_univ_succAbove _ p]
            have hpval : α p = -∑ k : Fin r', β k * B 0 (p.succAbove k) := by
              simp [α]
            rw [hpval]
            have hsucc : ∀ k : Fin r',
                α (p.succAbove k) * B 0 (p.succAbove k) =
                  (β k * B 0 (p.succAbove k)) * c := by
              intro k
              have hk : α (p.succAbove k) = c * β k := by simp [α]
              rw [hk]
              ring
            simp_rw [hsucc]
            rw [← Finset.sum_mul]
            change (-∑ k : Fin r', β k * B 0 (p.succAbove k)) * c +
              (∑ k : Fin r', β k * B 0 (p.succAbove k)) * c = 0
            ring
          · intro j'
            unfold intDot
            rw [Fin.sum_univ_succAbove _ p]
            have hpval : α p = -∑ k : Fin r', β k * B 0 (p.succAbove k) := by
              simp [α]
            rw [hpval]
            have h1 : (-∑ k : Fin r', β k * B 0 (p.succAbove k)) * B j'.succ p =
                ∑ k : Fin r', -(β k * (B j'.succ p * B 0 (p.succAbove k))) := by
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl ?_
              intro k _
              ring
            have h2 : ∑ k : Fin r', α (p.succAbove k) * B j'.succ (p.succAbove k) =
                ∑ k : Fin r', β k * (c * B j'.succ (p.succAbove k)) := by
              refine Finset.sum_congr rfl ?_
              intro k _
              have hk : α (p.succAbove k) = c * β k := by simp [α]
              rw [hk]
              ring
            rw [h1, h2, ← Finset.sum_add_distrib]
            have h3 : ∀ k : Fin r',
                -(β k * (B j'.succ p * B 0 (p.succAbove k))) +
                  β k * (c * B j'.succ (p.succAbove k)) =
                β k * B' j' k := by
              intro k
              simp only [B']
              ring
            simp_rw [h3]
            exact hβ j'
      · push Not at h0
        let B' : Fin s → Fin (r' + 1) → ℤ := fun j => B j.succ
        obtain ⟨α, hαne, hα⟩ := ih (r' + 1) (by omega) B'
        refine ⟨α, hαne, ?_⟩
        intro j
        refine Fin.cases ?_ ?_ j
        · unfold intDot
          refine Finset.sum_eq_zero ?_
          intro i _
          rw [h0 i, mul_zero]
        · intro j'
          exact hα j'

private def polyEval {r : ℕ} (c : Fin r → ℤ) (k : ℤ) : ℤ :=
  ∑ j : Fin r, c j * k ^ j.1

private lemma pow_sub_pow_eq (k k₀ : ℤ) :
    ∀ n : ℕ, k ^ n - k₀ ^ n = (k - k₀) * ∑ i ∈ Finset.range n, k ^ i * k₀ ^ (n - 1 - i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hsplit : ∑ x ∈ Finset.range n, k ^ x * k₀ ^ (n - x) =
        k₀ * ∑ x ∈ Finset.range n, k ^ x * k₀ ^ (n - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxn : x < n := Finset.mem_range.mp hx
      have hexp : n - x = (n - 1 - x) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hsub : n - n = 0 := Nat.sub_self n
    rw [hsub, pow_zero, mul_one, hsplit, mul_add]
    have hmul : (k - k₀) * (k₀ * ∑ x ∈ Finset.range n, k ^ x * k₀ ^ (n - 1 - x)) =
        k₀ * ((k - k₀) * ∑ x ∈ Finset.range n, k ^ x * k₀ ^ (n - 1 - x)) := by ring
    rw [hmul, ← ih]
    ring

private lemma polyEval_sub_eq_mul {r : ℕ} (c : Fin (r + 1) → ℤ) (k k₀ : ℤ) :
    let d : Fin r → ℤ := fun i =>
      ∑ j : Fin (r + 1), if i.1 < j.1 then c j * k₀ ^ (j.1 - 1 - i.1) else 0
    polyEval c k - polyEval c k₀ = (k - k₀) * polyEval d k := by
  intro d
  unfold polyEval
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin (r + 1), (c j * k ^ j.1 - c j * k₀ ^ j.1) =
      (k - k₀) * ∑ j : Fin (r + 1),
        ∑ i ∈ Finset.range j.1, c j * (k ^ i * k₀ ^ (j.1 - 1 - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hj : c j * k ^ j.1 - c j * k₀ ^ j.1 = c j * (k ^ j.1 - k₀ ^ j.1) := by ring
    rw [hj, pow_sub_pow_eq k k₀ j.1, ← Finset.mul_sum]
    ring
  rw [h1]
  congr 1
  have h2 : ∀ j : Fin (r + 1),
      ∑ i ∈ Finset.range j.1, c j * (k ^ i * k₀ ^ (j.1 - 1 - i)) =
      ∑ i : Fin r, if i.1 < j.1 then c j * k₀ ^ (j.1 - 1 - i.1) * k ^ i.1 else 0 := by
    intro j
    have hsum := Fin.sum_univ_eq_sum_range (n := r)
      (fun i => if i < j.1 then c j * k₀ ^ (j.1 - 1 - i) * k ^ i else 0)
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (Finset.range r).filter (fun i => i < j.1) = Finset.range j.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [d, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  split_ifs <;> simp

private lemma card_polyEval_roots_lt :
    ∀ (r : ℕ) (c : Fin r → ℤ), (∃ i : Fin r, c i ≠ 0) →
      ∀ (S : Finset ℤ), (S.filter (fun k => polyEval c k = 0)).card < r := by
  intro r
  induction r with
  | zero =>
    intro c ⟨i, _⟩
    exact Fin.elim0 i
  | succ r' ih =>
    intro c hc S
    set R := S.filter (fun k => polyEval c k = 0)
    by_cases hR : R.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hR
      have hk₀_root : polyEval c k₀ = 0 := (Finset.mem_filter.mp hk₀).2
      let d : Fin r' → ℤ := fun i =>
        ∑ j : Fin (r' + 1), if i.1 < j.1 then c j * k₀ ^ (j.1 - 1 - i.1) else 0
      have hd_ne : ∃ i : Fin r', d i ≠ 0 := by
        let nz := (Finset.univ : Finset (Fin (r' + 1))).filter (fun j => c j ≠ 0)
        have hnz : nz.Nonempty := by
          obtain ⟨i, hi⟩ := hc
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let jmax : Fin (r' + 1) := nz.max' hnz
        have hjmax_ne : c jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz)).2
        have hjmax_le : ∀ j : Fin (r' + 1), jmax < j → c j = 0 := by
          intro j hj
          by_contra hne
          have hmem : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          have hle : j ≤ jmax := Finset.le_max' nz j hmem
          exact not_lt_of_ge hle hj
        by_cases hj0 : jmax.1 = 0
        · exfalso
          have hval : polyEval c k₀ = c jmax := by
            unfold polyEval
            rw [Finset.sum_eq_single jmax]
            · rw [hj0, pow_zero, mul_one]
            · intro j _ hjne
              have hlt : jmax < j := by
                change jmax.1 < j.1
                have : j.1 ≠ jmax.1 := fun h => hjne (Fin.ext h)
                omega
              rw [hjmax_le j hlt, zero_mul]
            · intro hnot
              exact absurd (Finset.mem_univ jmax) hnot
          exact hjmax_ne (hval.symm.trans hk₀_root)
        · refine ⟨⟨jmax.1 - 1, by omega⟩, ?_⟩
          have hdval : d ⟨jmax.1 - 1, by omega⟩ = c jmax := by
            simp only [d]
            rw [Finset.sum_eq_single jmax]
            · have hlt : jmax.1 - 1 < jmax.1 := by omega
              have hsub : jmax.1 - 1 - (jmax.1 - 1) = 0 := Nat.sub_self _
              rw [if_pos hlt, hsub, pow_zero, mul_one]
            · intro j _ hjne
              split_ifs with hlt
              · have hjgt : jmax < j := by
                  change jmax.1 < j.1
                  have : j.1 ≠ jmax.1 := fun h => hjne (Fin.ext h)
                  omega
                rw [hjmax_le j hjgt, zero_mul]
              · rfl
            · intro hnot
              exact absurd (Finset.mem_univ jmax) hnot
          rw [hdval]
          exact hjmax_ne
      have hsub : R.erase k₀ ⊆ (S.erase k₀).filter (fun k => polyEval d k = 0) := by
        intro k hk
        rw [Finset.mem_erase] at hk
        rcases hk with ⟨hkne, hkR⟩
        rw [Finset.mem_filter] at hkR ⊢
        refine ⟨Finset.mem_erase.mpr ⟨hkne, hkR.1⟩, ?_⟩
        have hfac := polyEval_sub_eq_mul c k k₀
        dsimp only at hfac
        rw [hkR.2, hk₀_root, sub_self] at hfac
        have hkne' : k - k₀ ≠ 0 := sub_ne_zero.mpr hkne
        exact (mul_eq_zero.mp hfac.symm).resolve_left hkne'
      have hcard_erase : (R.erase k₀).card < r' :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (ih d hd_ne (S.erase k₀))
      have hcard_R : R.card = (R.erase k₀).card + 1 :=
        (Finset.card_erase_add_one hk₀).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      rw [hR, Finset.card_empty]
      omega

private lemma exists_primitive_avoid :
    ∀ (r m : ℕ), 0 < r → ∀ (A : Fin m → Fin r → ℤ),
      (∀ k : Fin m, ∃ i : Fin r, A k i ≠ 0) →
      ∃ v : Fin r → ℤ, IsPrimitiveVec v ∧ ∀ k : Fin m, intDot (A k) v ≠ 0 := by
  intro r m hr A hA
  let S : Finset ℤ := (Finset.range (m * r + 1)).image (fun n : ℕ => (n : ℤ))
  have hS_card : S.card = m * r + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  let bad : Finset ℤ :=
    Finset.univ.biUnion (fun idx : Fin m => S.filter (fun k => polyEval (A idx) k = 0))
  have hbad_card : bad.card < S.card := by
    have h1 : bad.card ≤ ∑ idx : Fin m, (S.filter (fun k => polyEval (A idx) k = 0)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ idx : Fin m, (S.filter (fun k => polyEval (A idx) k = 0)).card ≤
        ∑ _idx : Fin m, r := by
      refine Finset.sum_le_sum ?_
      intro idx _
      exact le_of_lt (card_polyEval_roots_lt r (A idx) (hA idx) S)
    have h3 : (∑ _idx : Fin m, r) = m * r := by
      simp
    omega
  obtain ⟨k, _, hk_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  let v : Fin r → ℤ := fun j => k ^ j.1
  refine ⟨v, ?_, ?_⟩
  · refine ⟨fun j => if j = ⟨0, hr⟩ then 1 else 0, ?_⟩
    unfold intDot
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · simp [v]
    · intro j _ hjne
      simp [hjne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro idx hzero
    apply hk_not_bad
    rw [Finset.mem_biUnion]
    refine ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · assumption
    · exact hzero

private lemma intDot_transpose {r : ℕ} (α : Fin r → ℤ) (M : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    intDot (fun j => ∑ i : Fin r, α i * M i j) v = intDot α (intMatMulVec M v) := by
  unfold intDot intMatMulVec
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

private lemma circleSubgroup_faithful {G : Type} [Group G] {r : ℕ}
    (T : MaximalTorusParam G r) (v : Fin r → ℤ) (hv : IsPrimitiveVec v) :
    IsFaithfulCircleAction (circleSubgroup T v) := by
  constructor
  · intro s t
    unfold circleSubgroup
    have hfun : (fun i : Fin r => (s + t) * (v i : ℝ)) =
        (fun i : Fin r => s * (v i : ℝ)) + (fun i : Fin r => t * (v i : ℝ)) := by
      funext i
      simp [add_mul]
    rw [hfun, T.map_add]
  · intro t
    unfold circleSubgroup
    rw [T.ker_eq_int]
    constructor
    · intro h
      choose z hz using h
      obtain ⟨u, hu⟩ := hv
      refine ⟨intDot u z, ?_⟩
      have hcast : (intDot u v : ℝ) = 1 := by
        rw [hu]
        norm_num
      have hcalc : (intDot u z : ℝ) = t * (intDot u v : ℝ) := by
        unfold intDot
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← hz i]
        ring
      rw [hcast, mul_one] at hcalc
      exact hcalc.symm
    · rintro ⟨z, rfl⟩ i
      refine ⟨z * v i, ?_⟩
      push_cast
      rfl

private lemma general_existence :
    ∀ (G : Type) [Group G] (H : Subgroup G) (r s m : ℕ), s < r →
      ∀ (T : MaximalTorusParam G r)
        (B : Fin s → Fin r → ℤ)
        (W : Fin m → Fin r → Fin r → ℤ),
        (∀ k : Fin m, IsUnimodular (W k)) →
        (∀ (v : Fin r → ℤ) (g : G),
          (∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H) →
          ∃ k : Fin m, InRationalSpan B (intMatMulVec (W k) v)) →
        ∃ v : Fin r → ℤ,
          IsPrimitiveVec v ∧
          IsFaithfulCircleAction (circleSubgroup T v) ∧
          (∀ d : (G ⧸ H) → (G ⧸ H) → ℝ, IsGInvariantMetric H d →
            ∀ (t : ℝ) (x y : G ⧸ H),
              d (circleSubgroup T v t • x) (circleSubgroup T v t • y) = d x y) ∧
          HasNoFixedPoint H (circleSubgroup T v) := by
  intro G _ H r s m hsr T B W hW hconj
  obtain ⟨α, ⟨i₀, hi₀⟩, hαB⟩ := exists_orth_covector s r hsr B
  let A : Fin m → Fin r → ℤ := fun k j => ∑ i : Fin r, α i * W k i j
  have hA_ne : ∀ k : Fin m, ∃ j : Fin r, A k j ≠ 0 := by
    intro k
    obtain ⟨N, _, hMN⟩ := hW k
    let e : Fin r → ℤ := fun i => if i = i₀ then 1 else 0
    let v₀ : Fin r → ℤ := intMatMulVec N e
    have hdot : intDot (A k) v₀ = α i₀ := by
      rw [intDot_transpose, hMN e]
      unfold intDot
      rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hine
        simp [e, hine]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    by_contra hzero
    push Not at hzero
    have h0 : intDot (A k) v₀ = 0 := by
      unfold intDot
      refine Finset.sum_eq_zero ?_
      intro j _
      rw [hzero j, zero_mul]
    exact hi₀ (hdot.symm.trans h0)
  obtain ⟨v, hv_prim, hv_avoid⟩ := exists_primitive_avoid r m (by omega) A hA_ne
  refine ⟨v, hv_prim, circleSubgroup_faithful T v hv_prim, ?_, ?_⟩
  · intro d hd t x y
    exact hd (circleSubgroup T v t) x y
  · intro x
    refine QuotientGroup.induction_on x ?_
    intro g
    by_contra hfix
    push Not at hfix
    have hmem : ∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H := by
      intro t
      have hqt : ((circleSubgroup T v t * g : G) : G ⧸ H) = (g : G ⧸ H) := hfix t
      rw [QuotientGroup.eq] at hqt
      have hinv : ((circleSubgroup T v t * g)⁻¹ * g)⁻¹ ∈ H := H.inv_mem hqt
      simpa [mul_assoc] using hinv
    obtain ⟨k, d, c, hd_ne, hspan⟩ := hconj v g hmem
    have hzero : d * intDot (A k) v = 0 := by
      rw [intDot_transpose]
      unfold intDot
      rw [Finset.mul_sum]
      have hstep : ∑ i : Fin r, d * (α i * intMatMulVec (W k) v i) =
          ∑ i : Fin r, α i * ∑ j : Fin s, c j * B j i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← hspan i]
        ring
      rw [hstep]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero ?_
      intro j _
      have hj : ∑ i : Fin r, α i * (c j * B j i) = c j * intDot α (B j) := by
        unfold intDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      rw [hj, hαB j, mul_zero]
    exact hv_avoid k ((mul_eq_zero.mp hzero).resolve_left hd_ne)

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] :
    ∀ (n : ℕ) (f : Fin (2 * n) → α),
      (∑ i : Fin (2 * n), f i) =
        ∑ k : Fin n, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  intro n
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    have h1 : (∑ i : Fin (2 * (n + 1)), f i) =
        (∑ i : Fin (2 * n + 1), f ⟨i.1, by omega⟩) + f ⟨2 * n + 1, by omega⟩ := by
      exact Fin.sum_univ_castSucc (n := 2 * n + 1) f
    have h2 : (∑ i : Fin (2 * n + 1), f ⟨i.1, by omega⟩) =
        (∑ i : Fin (2 * n), f ⟨i.1, by omega⟩) + f ⟨2 * n, by omega⟩ := by
      exact Fin.sum_univ_castSucc (n := 2 * n) (fun i : Fin (2 * n + 1) => f ⟨i.1, by omega⟩)
    rw [h1, h2, ih (fun i => f ⟨i.1, by omega⟩), add_assoc]
    symm
    exact Fin.sum_univ_castSucc (n := n)
      (fun k : Fin (n + 1) => f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩)

private lemma hopfRotation_even (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (k : Fin n) :
    hopfRotation n t x ⟨2 * k.1, by omega⟩ =
      Real.cos (2 * Real.pi * t) * x ⟨2 * k.1, by omega⟩ -
        Real.sin (2 * Real.pi * t) * x ⟨2 * k.1 + 1, by omega⟩ := by
  unfold hopfRotation
  have hev : (2 * k.1) % 2 = 0 := by omega
  simp [hev]

private lemma hopfRotation_odd (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (k : Fin n) :
    hopfRotation n t x ⟨2 * k.1 + 1, by omega⟩ =
      Real.sin (2 * Real.pi * t) * x ⟨2 * k.1, by omega⟩ +
        Real.cos (2 * Real.pi * t) * x ⟨2 * k.1 + 1, by omega⟩ := by
  unfold hopfRotation
  simp

private lemma rot_dist_sq (θ a₁ b₁ a₂ b₂ : ℝ) :
    ((Real.cos θ * a₁ - Real.sin θ * b₁) - (Real.cos θ * a₂ - Real.sin θ * b₂)) ^ 2 +
      ((Real.sin θ * a₁ + Real.cos θ * b₁) - (Real.sin θ * a₂ + Real.cos θ * b₂)) ^ 2 =
    (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    ((Real.cos θ * a₁ - Real.sin θ * b₁) - (Real.cos θ * a₂ - Real.sin θ * b₂)) ^ 2 +
        ((Real.sin θ * a₁ + Real.cos θ * b₁) - (Real.sin θ * a₂ + Real.cos θ * b₂)) ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by ring
    _ = 1 * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by rw [hsc]
    _ = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := one_mul _

private lemma hopf_action_odd_sphere :
    ∀ (n : ℕ), 0 < n →
      (∀ (t : ℝ) (x y : Fin (2 * n) → ℝ),
        euclidDistSq (hopfRotation n t x) (hopfRotation n t y) = euclidDistSq x y) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2) ∧
      (∀ (x : Fin (2 * n) → ℝ), hopfRotation n 0 x = x) ∧
      (∀ (s t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (s + t) x = hopfRotation n s (hopfRotation n t x)) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (t + 1) x = hopfRotation n t x) ∧
      (∀ (x : Fin (2 * n) → ℝ) (t : ℝ),
        (∑ i : Fin (2 * n), (x i) ^ 2 = 1) →
        hopfRotation n t x = x →
        ∃ z : ℤ, t = (z : ℝ)) := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y
    unfold euclidDistSq
    rw [sum_fin_two_mul, sum_fin_two_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hopfRotation_even, hopfRotation_even, hopfRotation_odd, hopfRotation_odd]
    exact rot_dist_sq (2 * Real.pi * t) _ _ _ _
  · intro t x
    rw [sum_fin_two_mul, sum_fin_two_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hopfRotation_even, hopfRotation_odd]
    have h := rot_dist_sq (2 * Real.pi * t) (x ⟨2 * k.1, by omega⟩)
      (x ⟨2 * k.1 + 1, by omega⟩) 0 0
    simpa using h
  · intro x
    funext i
    unfold hopfRotation
    split_ifs <;> simp
  · intro s t x
    funext i
    let k : Fin n := ⟨i.1 / 2, by omega⟩
    have harg : 2 * Real.pi * (s + t) = 2 * Real.pi * s + 2 * Real.pi * t := by ring
    by_cases h : i.1 % 2 = 0
    · have hi : i = ⟨2 * k.1, by omega⟩ := by
        ext
        change i.1 = 2 * (i.1 / 2)
        omega
      rw [hi, hopfRotation_even, hopfRotation_even, hopfRotation_even, hopfRotation_odd,
        harg, Real.cos_add, Real.sin_add]
      ring
    · have hi : i = ⟨2 * k.1 + 1, by omega⟩ := by
        ext
        change i.1 = 2 * (i.1 / 2) + 1
        omega
      rw [hi, hopfRotation_odd, hopfRotation_odd, hopfRotation_even, hopfRotation_odd,
        harg, Real.cos_add, Real.sin_add]
      ring
  · intro t x
    funext i
    have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    unfold hopfRotation
    split_ifs <;> rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro x t hnorm hfix
    have hex : ∃ k : Fin n,
        (x ⟨2 * k.1, by omega⟩) ^ 2 + (x ⟨2 * k.1 + 1, by omega⟩) ^ 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [sum_fin_two_mul] at hnorm
      have h0 : ∑ k : Fin n, ((x ⟨2 * k.1, by omega⟩) ^ 2 + (x ⟨2 * k.1 + 1, by omega⟩) ^ 2) = 0 :=
        Finset.sum_eq_zero (fun k _ => hall k)
      rw [h0] at hnorm
      norm_num at hnorm
    obtain ⟨k, hk⟩ := hex
    set a := x ⟨2 * k.1, by omega⟩
    set b := x ⟨2 * k.1 + 1, by omega⟩
    have h1 : Real.cos (2 * Real.pi * t) * a - Real.sin (2 * Real.pi * t) * b = a := by
      have := congrFun hfix ⟨2 * k.1, by omega⟩
      rwa [hopfRotation_even] at this
    have h2 : Real.sin (2 * Real.pi * t) * a + Real.cos (2 * Real.pi * t) * b = b := by
      have := congrFun hfix ⟨2 * k.1 + 1, by omega⟩
      rwa [hopfRotation_odd] at this
    have hmul : (Real.cos (2 * Real.pi * t) - 1) * (a ^ 2 + b ^ 2) = 0 := by
      calc
        (Real.cos (2 * Real.pi * t) - 1) * (a ^ 2 + b ^ 2)
          = a * ((Real.cos (2 * Real.pi * t) * a - Real.sin (2 * Real.pi * t) * b) - a) +
            b * ((Real.sin (2 * Real.pi * t) * a + Real.cos (2 * Real.pi * t) * b) - b) := by
              ring
        _ = a * (a - a) + b * (b - b) := by rw [h1, h2]
        _ = 0 := by ring
    have hcos : Real.cos (2 * Real.pi * t) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk)
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hcos
    refine ⟨z, ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by
      have := Real.pi_pos
      positivity
    have hmul_eq : (2 * Real.pi) * t = (2 * Real.pi) * (z : ℝ) := by
      have hz' : (z : ℝ) * (2 * Real.pi) = 2 * Real.pi * t := hz
      linarith
    exact mul_left_cancel₀ hpi hmul_eq

private lemma even_sphere_fixed_point :
    ∀ (n : ℕ) (freq : Fin n → ℤ),
      ∃ x : Fin (2 * n + 1) → ℝ,
        (∑ i : Fin (2 * n + 1), (x i) ^ 2 = 1) ∧
        ∀ t : ℝ, evenSphereRotation n freq t x = x := by
  intro n freq
  let x : Fin (2 * n + 1) → ℝ := fun i => if i.1 = 2 * n then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · rw [Finset.sum_eq_single ⟨2 * n, by omega⟩]
    · simp [x]
    · intro i _ hine
      have hne : i.1 ≠ 2 * n := fun h => hine (Fin.ext h)
      simp [x, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro t
    funext i
    unfold evenSphereRotation
    split_ifs with hlt hev
    · have h1 : i.1 ≠ 2 * n := by omega
      have h2 : i.1 + 1 ≠ 2 * n := by omega
      simp [x, h1, h2]
    · have h1 : i.1 ≠ 2 * n := by omega
      have h2 : i.1 - 1 ≠ 2 * n := by omega
      simp [x, h1, h2]
    · rfl

end OMA.S_mo_141318

theorem OMA.solution : type_of% @OMA.S_mo_141318.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s hsr B
    exact OMA.S_mo_141318.exists_orth_covector s r hsr B
  · exact OMA.S_mo_141318.exists_primitive_avoid
  · exact OMA.S_mo_141318.general_existence
  · exact OMA.S_mo_141318.hopf_action_odd_sphere
  · exact OMA.S_mo_141318.even_sphere_fixed_point
