import OMAStatements.S_arxiv_2605_13567

open scoped BigOperators

namespace OMA.R_arxiv_2605_13567_R1

/-!
# Reduction R1 for `arxiv-2605.13567` (4/9 is the smallest non-jump for 3-graphs)

We establish five unconditional mathematical pillars in Lean 4 for Xizhi Liu and Dhruv Mubayi's
Theorem 1.1 and Conjecture 1.2 (`arXiv:2605.13567`), reducing `OMA.S_arxiv_2605_13567.main` to:
- `H1`: Delcourt and Postle's (2024) high-cogirth pair of edge-disjoint Steiner triple systems
  (Theorem 4.1 of `arXiv:2605.13567`, proved in *Forum Math. Pi* 12 (2024)), from which we prove
  `¬ OMA.S_arxiv_2605_13567.IsJump (4 / 9)` unconditionally;
- `H2`: Erdős's $1,000 jump conjecture at `2 / 9` reduced via Katona–Nemetz–Simonovits downward
  averaging to tripartite scales `S.card = 3 * m`;
- `H3`: The Liu–Mubayi jump conjecture on the open interval `(2 / 9, 4 / 9)` reduced to tripartite
  scales `S.card = 3 * m`, after discharging the entire `[0, 2 / 9)` regime unconditionally via a
  complete formalization of Erdős's 1964 hypergraph jump theorem.
-/

def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∃ t : ℕ, 5 ≤ t ∧
    ∃ S1 S2 : Finset (Finset (Fin t)),
      Disjoint S1 S2 ∧
      (∀ e ∈ S1, e.card = 3) ∧
      (∀ u v : Fin t, u ≠ v → (S1.filter (fun e => u ∈ e ∧ v ∈ e)).card = 1) ∧
      (∀ e ∈ S2, e.card = 3) ∧
      (∀ u v : Fin t, u ≠ v → (S2.filter (fun e => u ∈ e ∧ v ∈ e)).card = 1) ∧
      (∀ F : Finset (Finset (Fin t)), F ⊆ S1 ∪ S2 → 2 ≤ F.card → F.card < g →
        F.card + 2 ≤ (F.biUnion id).card)

def H2 : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∀ ε : ℝ, ε > 0 → ∀ m : ℕ, 1 ≤ m → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
      (E.card : ℝ) ≥ (2 / 9 + ε) * (n.choose 3 : ℝ) →
      ∃ S : Finset (Fin n), S.card = 3 * m ∧
        ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (2 / 9 + c) * ((3 * m).choose 3 : ℝ)

def H3 : Prop :=
  ∀ α : ℝ, 2 / 9 < α → α < 4 / 9 →
    ∃ c : ℝ, c > 0 ∧ ∀ ε : ℝ, ε > 0 → ∀ m : ℕ, 1 ≤ m → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
        (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) →
        ∃ S : Finset (Fin n), S.card = 3 * m ∧
          ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (α + c) * ((3 * m).choose 3 : ℝ)

/-! ## Pillar 1: Katona–Nemetz–Simonovits Averaging and Structural Jump Equivalences -/

lemma card_subsets_containing_triple {α : Type*} [DecidableEq α]
    (U e : Finset α) (t : ℕ) (ht : 3 ≤ t) (heU : e ⊆ U) (he3 : e.card = 3) :
    ((U.powersetCard t).filter (fun S => e ⊆ S)).card = (U.card - 3).choose (t - 3) := by
  have hbij : ((U.powersetCard t).filter (fun S => e ⊆ S)).card =
      ((U \ e).powersetCard (t - 3)).card := by
    symm
    refine Finset.card_bij (fun T _ => e ∪ T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hdisj : Disjoint e T := Finset.disjoint_of_subset_right hT.1 disjoint_sdiff_self_right
      refine ⟨⟨Finset.union_subset heU (hT.1.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, he3, hT.2]
      omega
    · intro T1 hT1 T2 hT2 heq
      rw [Finset.mem_powersetCard] at hT1 hT2
      have hd1 : Disjoint e T1 := Finset.disjoint_of_subset_right hT1.1 disjoint_sdiff_self_right
      have hd2 : Disjoint e T2 := Finset.disjoint_of_subset_right hT2.1 disjoint_sdiff_self_right
      ext x
      constructor
      · intro hx
        have hxu : x ∈ e ∪ T1 := Finset.mem_union_right _ hx
        rw [heq] at hxu
        rcases Finset.mem_union.mp hxu with hxe | hx2
        · exact False.elim (Finset.disjoint_left.mp hd1 hxe hx)
        · exact hx2
      · intro hx
        have hxu : x ∈ e ∪ T2 := Finset.mem_union_right _ hx
        rw [← heq] at hxu
        rcases Finset.mem_union.mp hxu with hxe | hx1
        · exact False.elim (Finset.disjoint_left.mp hd2 hxe hx)
        · exact hx1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨S \ e, ?_, Finset.union_sdiff_of_subset hS.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hS.1.1 (Finset.Subset.refl e), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1.2, he3]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr heU, he3]

lemma kns_sum_edges {α : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset (Finset α)) (t : ℕ)
    (ht : 3 ≤ t) (hE : ∀ e ∈ E, e.card = 3) :
    ∑ S ∈ U.powersetCard t, (E.filter (fun e => e ⊆ S)).card =
      (E.filter (fun e => e ⊆ U)).card * (U.card - 3).choose (t - 3) := by
  have h1 : ∀ S ∈ U.powersetCard t,
      (E.filter (fun e => e ⊆ S)).card =
        ((E.filter (fun e => e ⊆ U)).filter (fun e => e ⊆ S)).card := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨he, heS⟩ => ⟨⟨he, heS.trans hS.1⟩, heS⟩, fun ⟨⟨he, _⟩, heS⟩ => ⟨he, heS⟩⟩
  rw [Finset.sum_congr rfl h1]
  conv_lhs =>
    arg 2
    ext S
    rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ E.filter (fun e => e ⊆ U),
      (∑ x ∈ U.powersetCard t, if e ⊆ x then 1 else 0) = (U.card - 3).choose (t - 3) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [← Finset.card_filter]
    exact card_subsets_containing_triple U e t ht he.2 (hE e he.1)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

lemma kns_choose_identity (u t : ℕ) (ht : 3 ≤ t) :
    u.choose t * t.choose 3 = u.choose 3 * (u - 3).choose (t - 3) := by
  let U : Finset (Fin u) := Finset.univ
  let E : Finset (Finset (Fin u)) := U.powersetCard 3
  have hE : ∀ e ∈ E, e.card = 3 := fun e he => (Finset.mem_powersetCard.mp he).2
  have hkns := kns_sum_edges U E t ht hE
  have hL : (∑ S ∈ U.powersetCard t, (E.filter (fun e => e ⊆ S)).card) =
      u.choose t * t.choose 3 := by
    have hS : ∀ S ∈ U.powersetCard t, (E.filter (fun e => e ⊆ S)).card = t.choose 3 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hsub : E.filter (fun e => e ⊆ S) = S.powersetCard 3 := by
        ext e
        simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, heS⟩ => ⟨heS, hc⟩, fun ⟨heS, hc⟩ => ⟨⟨heS.trans hS.1, hc⟩, heS⟩⟩
      rw [hsub, Finset.card_powersetCard, hS.2]
    rw [Finset.sum_congr rfl hS, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    simp [U]
  have hR : (E.filter (fun e => e ⊆ U)).card = u.choose 3 := by
    have hsub : E.filter (fun e => e ⊆ U) = E := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
      tauto
    rw [hsub, Finset.card_powersetCard]
    simp [U]
  have hUcard : U.card = u := by simp [U]
  rw [hL, hR, hUcard] at hkns
  exact hkns

lemma kns_downward {α : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset (Finset α)) (t : ℕ) (γ : ℝ)
    (ht : 3 ≤ t) (htU : t ≤ U.card) (hE : ∀ e ∈ E, e.card = 3)
    (hdens : ((E.filter (fun e => e ⊆ U)).card : ℝ) ≥ γ * (U.card.choose 3 : ℝ)) :
    ∃ S : Finset α, S ⊆ U ∧ S.card = t ∧
      ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ γ * (t.choose 3 : ℝ) := by
  have hkns := kns_sum_edges U E t ht hE
  have hch := kns_choose_identity U.card t ht
  have hne : (U.powersetCard t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_powersetCard t U
    rw [hemp, Finset.card_empty] at hc
    exact Nat.ne_of_gt (Nat.choose_pos htU) hc.symm
  by_contra hno
  push Not at hno
  have hlt : ∑ S ∈ U.powersetCard t, ((E.filter (fun e => e ⊆ S)).card : ℝ) <
      ∑ _S ∈ U.powersetCard t, γ * (t.choose 3 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact hno S hS.1 hS.2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard] at hlt
  have hknsR : (∑ S ∈ U.powersetCard t, ((E.filter (fun e => e ⊆ S)).card : ℝ)) =
      ((E.filter (fun e => e ⊆ U)).card : ℝ) * ((U.card - 3).choose (t - 3) : ℝ) := by
    exact_mod_cast hkns
  have hchR : (U.card.choose t : ℝ) * (t.choose 3 : ℝ) =
      (U.card.choose 3 : ℝ) * ((U.card - 3).choose (t - 3) : ℝ) := by
    exact_mod_cast hch
  have hnonneg : (0 : ℝ) ≤ ((U.card - 3).choose (t - 3) : ℝ) := Nat.cast_nonneg _
  have hge : ((E.filter (fun e => e ⊆ U)).card : ℝ) * ((U.card - 3).choose (t - 3) : ℝ) ≥
      (γ * (U.card.choose 3 : ℝ)) * ((U.card - 3).choose (t - 3) : ℝ) :=
    mul_le_mul_of_nonneg_right hdens hnonneg
  have hmul : (U.card.choose t : ℝ) * (γ * (t.choose 3 : ℝ)) =
      γ * ((U.card.choose t : ℝ) * (t.choose 3 : ℝ)) := by ring
  rw [hmul, hchR] at hlt
  have hge' : ((E.filter (fun e => e ⊆ U)).card : ℝ) * ((U.card - 3).choose (t - 3) : ℝ) ≥
      γ * ((U.card.choose 3 : ℝ) * ((U.card - 3).choose (t - 3) : ℝ)) := by linarith
  linarith

theorem isJump_iff_tripartite_scale (α : ℝ) :
    OMA.S_arxiv_2605_13567.IsJump α ↔
      ∃ c : ℝ, c > 0 ∧ ∀ ε : ℝ, ε > 0 → ∀ m : ℕ, 1 ≤ m → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
          (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) →
          ∃ S : Finset (Fin n), S.card = 3 * m ∧
            ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (α + c) * ((3 * m).choose 3 : ℝ) := by
  constructor
  · rintro ⟨c, hc, hjump⟩
    exact ⟨c, hc, fun ε hε m hm => hjump ε hε (3 * m) (by omega)⟩
  · rintro ⟨c, hc, htri⟩
    refine ⟨c, hc, fun ε hε t ht => ?_⟩
    obtain ⟨n0, hn0⟩ := htri ε hε t (by omega)
    refine ⟨n0, fun n hn E hE hcard => ?_⟩
    obtain ⟨U, hUcard, hUdens⟩ := hn0 n hn E hE hcard
    have htU : t ≤ U.card := by omega
    obtain ⟨S, _, hScard, hSdens⟩ := kns_downward U E t (α + c) ht htU hE
      (by simpa [hUcard] using hUdens)
    exact ⟨S, hScard, hSdens⟩

theorem h2_iff_isJump_two_ninths :
    H2 ↔ OMA.S_arxiv_2605_13567.IsJump (2 / 9) :=
  (isJump_iff_tripartite_scale (2 / 9)).symm

theorem h3_iff_isJump_open_interval :
    H3 ↔ ∀ α : ℝ, 2 / 9 < α → α < 4 / 9 → OMA.S_arxiv_2605_13567.IsJump α := by
  constructor
  · intro h3 α hlo hhi
    exact (isJump_iff_tripartite_scale α).mpr (h3 α hlo hhi)
  · intro hjump α hlo hhi
    exact (isJump_iff_tripartite_scale α).mp (hjump α hlo hhi)

theorem isJump_interval {α β c : ℝ}
    (_hc : c > 0)
    (hjump : ∀ ε : ℝ, ε > 0 → ∀ t : ℕ, 3 ≤ t → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
        (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (α + c) * (t.choose 3 : ℝ))
    (hαβ : α ≤ β) (hβ : β < α + c) :
    OMA.S_arxiv_2605_13567.IsJump β := by
  refine ⟨α + c - β, by linarith, fun ε hε t ht => ?_⟩
  obtain ⟨n0, hn0⟩ := hjump ε hε t ht
  refine ⟨n0, fun n hn E hE hcard => ?_⟩
  have hge : (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨S, hScard, hSdens⟩ := hn0 n hn E hE hge
  refine ⟨S, hScard, ?_⟩
  have heq : β + (α + c - β) = α + c := by ring
  rw [heq]
  exact hSdens

/-! ## Pillar 2: Erdős's 1964 Jump Theorem (`[0, 2/9)` Jumps Unconditionally to `2/9`) -/

lemma pow_two_pow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) ≤ (s.card : ℝ) ^ (2 ^ k - 1) * ∑ i ∈ s, f i ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
    have hpow_nn : 0 ≤ (∑ i ∈ s, f i) ^ (2 ^ k) := pow_nonneg hsum_nn _
    have hsq : ((∑ i ∈ s, f i) ^ (2 ^ k)) ^ 2 ≤
        ((s.card : ℝ) ^ (2 ^ k - 1) * ∑ i ∈ s, f i ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ hpow_nn ih 2
    have hcs : (∑ i ∈ s, (1 : ℝ) * f i ^ (2 ^ k)) ^ 2 ≤
        (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, (f i ^ (2 ^ k)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun i => f i ^ (2 ^ k))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_nn : 0 ≤ ((s.card : ℝ) ^ (2 ^ k - 1)) ^ 2 := sq_nonneg _
    have hcomb : ((s.card : ℝ) ^ (2 ^ k - 1) * ∑ i ∈ s, f i ^ (2 ^ k)) ^ 2 ≤
        ((s.card : ℝ) ^ (2 ^ k - 1)) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (f i ^ (2 ^ k)) ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs hcard_nn
    have hle := hsq.trans hcomb
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp1 : 2 ^ k * 2 = 2 ^ (k + 1) := by ring
    have hexp2 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by omega
    rw [← pow_mul, hexp1] at hle
    have hrew : ((s.card : ℝ) ^ (2 ^ k - 1)) ^ 2 *
        ((s.card : ℝ) * ∑ i ∈ s, (f i ^ (2 ^ k)) ^ 2) =
        (s.card : ℝ) ^ (2 ^ (k + 1) - 1) * ∑ i ∈ s, f i ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, ← mul_assoc, ← pow_succ, hexp2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, hexp1]
    linarith

lemma pow_le_factorial_mul_add_choose (p m : ℕ) :
    m ^ p ≤ p.factorial * (p + m).choose p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have habs : (p + 1) * (p + 1 + m).choose (p + 1) = (p + 1 + m) * (p + m).choose p := by
      have h := Nat.add_one_mul_choose_eq (p + m) p
      have h1 : p + m + 1 = p + 1 + m := by omega
      rw [h1] at h
      linarith
    calc
      m ^ (p + 1) = m * m ^ p := by ring
      _ ≤ (p + 1 + m) * (p.factorial * (p + m).choose p) :=
        Nat.mul_le_mul (by omega) ih
      _ = p.factorial * ((p + 1 + m) * (p + m).choose p) := by ring
      _ = p.factorial * ((p + 1) * (p + 1 + m).choose (p + 1)) := by rw [← habs]
      _ = (p + 1).factorial * (p + 1 + m).choose (p + 1) := by
        rw [Nat.factorial_succ]
        ring

lemma factorial_mul_choose_le_pow (p u : ℕ) :
    p.factorial * u.choose p ≤ u ^ p := by
  induction p generalizing u with
  | zero => simp
  | succ p ih =>
    cases u with
    | zero => simp
    | succ u =>
      have habs : (p + 1) * (u + 1).choose (p + 1) = (u + 1) * u.choose p := by
        have h := Nat.add_one_mul_choose_eq u p
        linarith
      calc
        (p + 1).factorial * (u + 1).choose (p + 1)
            = p.factorial * ((p + 1) * (u + 1).choose (p + 1)) := by
              rw [Nat.factorial_succ]
              ring
        _ = (u + 1) * (p.factorial * u.choose p) := by
              rw [habs]
              ring
        _ ≤ (u + 1) * u ^ p := Nat.mul_le_mul_left (u + 1) (ih u)
        _ ≤ (u + 1) * (u + 1) ^ p :=
              Nat.mul_le_mul_left (u + 1) (Nat.pow_le_pow_left (Nat.le_succ u) p)
        _ = (u + 1) ^ (p + 1) := by ring

lemma max_sub_pow_le_factorial_mul_choose (d p : ℕ) (hp : 1 ≤ p) :
    max (0 : ℝ) ((d : ℝ) - (p : ℝ)) ^ p ≤ (p.factorial : ℝ) * (d.choose p : ℝ) := by
  by_cases hdp : d ≤ p
  · have hle : (d : ℝ) - (p : ℝ) ≤ 0 := by
      have : (d : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hdp
      linarith
    rw [max_eq_left hle, zero_pow (by omega)]
    positivity
  · push Not at hdp
    obtain ⟨m, rfl⟩ : ∃ m, d = p + m := ⟨d - p, by omega⟩
    have hge : (0 : ℝ) ≤ ((p + m : ℕ) : ℝ) - (p : ℝ) := by
      push_cast
      linarith
    rw [max_eq_right hge]
    have hsub : ((p + m : ℕ) : ℝ) - (p : ℝ) = (m : ℝ) := by
      push_cast
      ring
    rw [hsub]
    exact_mod_cast pow_le_factorial_mul_add_choose p m

lemma bipartite_common_neighbors {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (R : Finset (α × β)) (k : ℕ) (η : ℝ)
    (hw : 1 ≤ Fintype.card β) (hη : 0 < η)
    (hcard : (R.card : ℝ) ≥ η * (Fintype.card α : ℝ) * (Fintype.card β : ℝ))
    (hu : (η / 2) * (Fintype.card α : ℝ) ≥ ((2 ^ k : ℕ) : ℝ)) :
    ∃ A : Finset α, ∃ B' : Finset β,
      A.card = 2 ^ k ∧
      (∀ b ∈ B', ∀ a ∈ A, (a, b) ∈ R) ∧
      (B'.card : ℝ) ≥ (η / 2) ^ (2 ^ k) * (Fintype.card β : ℝ) := by
  set p : ℕ := 2 ^ k
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  set u : ℕ := Fintype.card α
  set w : ℕ := Fintype.card β
  have hR_le : R.card ≤ u * w := by
    calc
      R.card ≤ (Finset.univ : Finset (α × β)).card := Finset.card_le_univ R
      _ = u * w := by simp [u, w, Fintype.card_prod]
  have hη_le_one : η ≤ 1 := by
    have hR_leR : (R.card : ℝ) ≤ (u : ℝ) * (w : ℝ) := by exact_mod_cast hR_le
    have hu_pos : (0 : ℝ) < (u : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      nlinarith
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    have hprod_pos : (0 : ℝ) < (u : ℝ) * (w : ℝ) := mul_pos hu_pos hw_pos
    nlinarith
  have hpu : p ≤ u := by
    have : (p : ℝ) ≤ (u : ℝ) := by nlinarith
    exact_mod_cast this
  let Nb : β → Finset α := fun b => (Finset.univ : Finset α).filter (fun a => (a, b) ∈ R)
  have hsum_deg : (∑ b ∈ (Finset.univ : Finset β), (Nb b).card) = R.card := by
    simp_rw [Nb, Finset.card_filter]
    rw [Finset.sum_comm]
    have hprod := (Finset.sum_product' (Finset.univ : Finset α) (Finset.univ : Finset β)
      (fun a b => if (a, b) ∈ R then 1 else 0)).symm
    rw [hprod]
    have huniv : (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) = Finset.univ := by
      ext x
      simp
    rw [huniv, ← Finset.card_filter]
    congr 1
    ext x
    simp
  have hdbl : ∑ A ∈ (Finset.univ : Finset α).powersetCard p,
      ((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card =
      ∑ b ∈ (Finset.univ : Finset β), (Nb b).card.choose p := by
    conv_lhs =>
      arg 2
      ext A
      rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_filter]
    have hsub : (((Finset.univ : Finset α).powersetCard p).filter (fun A => ∀ a ∈ A, (a, b) ∈ R)) =
        (Nb b).powersetCard p := by
      ext A
      simp only [Nb, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_univ, true_and]
      tauto
    rw [hsub, Finset.card_powersetCard]
  let xb : β → ℝ := fun b => max (0 : ℝ) (((Nb b).card : ℝ) - (p : ℝ))
  have hxb_nn : ∀ b ∈ (Finset.univ : Finset β), 0 ≤ xb b := fun _ _ => le_max_left 0 _
  have hsum_xb : (η / 2) * (u : ℝ) * (w : ℝ) ≤ ∑ b ∈ (Finset.univ : Finset β), xb b := by
    have hle : ∑ b ∈ (Finset.univ : Finset β), (((Nb b).card : ℝ) - (p : ℝ)) ≤
        ∑ b ∈ (Finset.univ : Finset β), xb b :=
      Finset.sum_le_sum fun b _ => le_max_right 0 _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hle
    have hsdR : (∑ b ∈ (Finset.univ : Finset β), ((Nb b).card : ℝ)) = (R.card : ℝ) := by
      exact_mod_cast hsum_deg
    have hcw : ((Finset.univ : Finset β).card : ℝ) = (w : ℝ) := by simp [w]
    rw [hsdR, hcw] at hle
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hjensen := pow_two_pow_sum_le (Finset.univ : Finset β) xb hxb_nn k
  have hcw : ((Finset.univ : Finset β).card : ℝ) = (w : ℝ) := by simp [w]
  rw [hcw] at hjensen
  have hpow_lb : ((η / 2) * (u : ℝ) * (w : ℝ)) ^ p ≤ (∑ b ∈ (Finset.univ : Finset β), xb b) ^ p :=
    pow_le_pow_left₀ (by positivity) hsum_xb p
  have hsum_pow_le : ∑ b ∈ (Finset.univ : Finset β), xb b ^ p ≤
      (p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => max_sub_pow_le_factorial_mul_choose (Nb b).card p hp1
  have hw_pow_pos : (0 : ℝ) < (w : ℝ) ^ (p - 1) := by
    have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    positivity
  have hwp : (w : ℝ) ^ p = (w : ℝ) ^ (p - 1) * (w : ℝ) := by
    have : p - 1 + 1 = p := by omega
    rw [← pow_succ, this]
  have hcomb1 : ((η / 2) ^ p * (u : ℝ) ^ p * (w : ℝ)) * (w : ℝ) ^ (p - 1) ≤
      ((p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ)) *
        (w : ℝ) ^ (p - 1) := by
    have hL : ((η / 2) * (u : ℝ) * (w : ℝ)) ^ p =
        ((η / 2) ^ p * (u : ℝ) ^ p * (w : ℝ)) * (w : ℝ) ^ (p - 1) := by
      rw [mul_pow, mul_pow, hwp]
      ring
    calc
      ((η / 2) ^ p * (u : ℝ) ^ p * (w : ℝ)) * (w : ℝ) ^ (p - 1)
          = ((η / 2) * (u : ℝ) * (w : ℝ)) ^ p := hL.symm
      _ ≤ (∑ b ∈ (Finset.univ : Finset β), xb b) ^ p := hpow_lb
      _ ≤ (w : ℝ) ^ (p - 1) * ∑ b ∈ (Finset.univ : Finset β), xb b ^ p := hjensen
      _ ≤ (w : ℝ) ^ (p - 1) *
            ((p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_pow_le (le_of_lt hw_pow_pos)
      _ = ((p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ)) *
            (w : ℝ) ^ (p - 1) := by ring
  have hcomb2 : (η / 2) ^ p * (u : ℝ) ^ p * (w : ℝ) ≤
      (p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ) :=
    le_of_mul_le_mul_right hcomb1 hw_pow_pos
  have hfac_choose : (p.factorial : ℝ) * (u.choose p : ℝ) ≤ (u : ℝ) ^ p := by
    exact_mod_cast factorial_mul_choose_le_pow p u
  have hdblR : (∑ A ∈ (Finset.univ : Finset α).powersetCard p,
      (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ)) =
      ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ) := by
    exact_mod_cast hdbl
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hsumA_ge : ((u.choose p : ℝ) * ((η / 2) ^ p * (w : ℝ))) * (p.factorial : ℝ) ≤
      (∑ A ∈ (Finset.univ : Finset α).powersetCard p,
        (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ)) *
        (p.factorial : ℝ) := by
    have hnn : (0 : ℝ) ≤ (η / 2) ^ p * (w : ℝ) := by positivity
    calc
      ((u.choose p : ℝ) * ((η / 2) ^ p * (w : ℝ))) * (p.factorial : ℝ)
          = ((p.factorial : ℝ) * (u.choose p : ℝ)) * ((η / 2) ^ p * (w : ℝ)) := by ring
      _ ≤ (u : ℝ) ^ p * ((η / 2) ^ p * (w : ℝ)) := mul_le_mul_of_nonneg_right hfac_choose hnn
      _ = (η / 2) ^ p * (u : ℝ) ^ p * (w : ℝ) := by ring
      _ ≤ (p.factorial : ℝ) * ∑ b ∈ (Finset.univ : Finset β), ((Nb b).card.choose p : ℝ) := hcomb2
      _ = (∑ A ∈ (Finset.univ : Finset α).powersetCard p,
            (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ)) *
            (p.factorial : ℝ) := by
            rw [hdblR]
            ring
  have hsumA : (u.choose p : ℝ) * ((η / 2) ^ p * (w : ℝ)) ≤
      ∑ A ∈ (Finset.univ : Finset α).powersetCard p,
        (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ) :=
    le_of_mul_le_mul_right hsumA_ge hfac_pos
  have hne : ((Finset.univ : Finset α).powersetCard p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_powersetCard p (Finset.univ : Finset α)
    rw [hemp, Finset.card_empty, Finset.card_univ] at hc
    exact Nat.ne_of_gt (Nat.choose_pos hpu) hc.symm
  have hEx : ∃ A : Finset α, A.card = p ∧
      (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ) ≥
        (η / 2) ^ p * (w : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ A ∈ (Finset.univ : Finset α).powersetCard p,
        (((Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R)).card : ℝ) <
        ∑ _A ∈ (Finset.univ : Finset α).powersetCard p, (η / 2) ^ p * (w : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne ?_
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      exact hno A hA.2
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ] at hlt
    linarith
  obtain ⟨A, hAcard, hBcard⟩ := hEx
  refine ⟨A, (Finset.univ : Finset β).filter (fun b => ∀ a ∈ A, (a, b) ∈ R), hAcard, ?_, hBcard⟩
  intro b hb
  exact (Finset.mem_filter.mp hb).2

lemma six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h3 : 3 * (m + 3).choose 3 = (m + 3) * (m + 2).choose 2 := by
    have h := Nat.add_one_mul_choose_eq (m + 2) 2
    linarith
  have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    have h := Nat.add_one_mul_choose_eq (m + 1) 1
    rw [Nat.choose_one_right] at h
    linarith
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  rw [hsub1, hsub2]
  calc
    6 * (m + 3).choose 3 = 2 * (3 * (m + 3).choose 3) := by ring
    _ = 2 * ((m + 3) * (m + 2).choose 2) := by rw [h3]
    _ = (m + 3) * (2 * (m + 2).choose 2) := by ring
    _ = (m + 3) * ((m + 2) * (m + 1)) := by rw [h2]
    _ = (m + 3) * (m + 2) * (m + 1) := by ring

lemma six_mul_card_le_ordered_triples {n : ℕ}
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = 3) :
    6 * E.card ≤
      ((Finset.univ : Finset (Fin n × (Fin n × Fin n))).filter
        (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) ∈ E)).card := by
  let R1 : Finset (Fin n × (Fin n × Fin n)) :=
    Finset.univ.filter (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) ∈ E)
  let fib : Finset (Fin n) → Finset (Fin n × (Fin n × Fin n)) :=
    fun e => R1.filter (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) = e)
  have hdisj : (E : Set (Finset (Fin n))).PairwiseDisjoint fib := by
    intro e1 _ e2 _ hne
    change Disjoint (fib e1) (fib e2)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    exact hne (hq1.2.symm.trans hq2.2)
  have hsub : E.biUnion fib ⊆ R1 := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨e, _, hqe⟩ := hq
    exact (Finset.mem_filter.mp hqe).1
  have hle_bi : (E.biUnion fib).card ≤ R1.card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hle_bi
  have hfib6 : ∀ e ∈ E, 6 ≤ (fib e).card := by
    intro e he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hE e he)
    let S6 : Finset (Fin n × (Fin n × Fin n)) :=
      {(a, (b, c)), (a, (c, b)), (b, (a, c)), (b, (c, a)), (c, (a, b)), (c, (b, a))}
    have hS6_sub : S6 ⊆ fib {a, b, c} := by
      intro q hq
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [fib, R1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hset : ({q.1, q.2.1, q.2.2} : Finset (Fin n)) = {a, b, c} := by
        ext x
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          try tauto
      exact ⟨hset.symm ▸ he, hset⟩
    have hS6_card : S6.card = 6 := by
      simp [S6, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
    calc
      6 = S6.card := hS6_card.symm
      _ ≤ (fib {a, b, c}).card := Finset.card_le_card hS6_sub
  calc
    6 * E.card = ∑ _e ∈ E, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ E, (fib e).card := Finset.sum_le_sum hfib6
    _ ≤ R1.card := hle_bi

theorem exists_complete_tripartite (ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
        (E.card : ℝ) ≥ ε * (n.choose 3 : ℝ) →
        ∃ U : Finset (Fin n), U.card = 3 * m ∧
          m ^ 3 ≤ (E.filter (fun e => e ⊆ U)).card := by
  let p : ℕ := 2 ^ m
  have hmp : m ≤ p := Nat.le_of_lt m.lt_two_pow_self
  let η1 : ℝ := ε / 2
  have hη1 : 0 < η1 := by positivity
  let η2 : ℝ := (η1 / 2) ^ (2 ^ m)
  have hη2 : 0 < η2 := by positivity
  let η3 : ℝ := (η2 / 2) ^ (2 ^ m)
  have hη3 : 0 < η3 := by positivity
  let N1 : ℕ := Nat.ceil ((2 * (p : ℝ)) / η1)
  let N2 : ℕ := Nat.ceil ((2 * (p : ℝ)) / η2)
  let N3 : ℕ := Nat.ceil ((p : ℝ) / η3)
  refine ⟨max 6 (max N1 (max N2 N3)), fun n hn E hE hcard => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hn
  have hnN3 : N3 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hn
  set R1 : Finset (Fin n × (Fin n × Fin n)) :=
    Finset.univ.filter (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) ∈ E)
  have hR1_nat := six_mul_card_le_ordered_triples E hE
  have hch3 := six_mul_choose_three n (by omega)
  have hcub : (n : ℝ) ^ 3 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    set h : ℝ := (n : ℝ) - 6
    have hh : 0 ≤ h := by linarith
    have hn_eq : (n : ℝ) = 6 + h := by linarith
    rw [hn_eq]
    nlinarith [sq_nonneg h, mul_nonneg hh (sq_nonneg h)]
  have hch3R : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h1 : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hch3
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    push_cast [Nat.cast_sub hn1, Nat.cast_sub hn2] at h1
    exact h1
  have hR1_card : (R1.card : ℝ) ≥
      η1 * (Fintype.card (Fin n) : ℝ) * (Fintype.card (Fin n × Fin n) : ℝ) := by
    have h6E : (6 : ℝ) * (E.card : ℝ) ≤ (R1.card : ℝ) := by exact_mod_cast hR1_nat
    simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, η1]
    nlinarith [h6E, hcard, hch3R, hcub]
  have hu1 : (η1 / 2) * (Fintype.card (Fin n) : ℝ) ≥ ((2 ^ m : ℕ) : ℝ) := by
    simp only [Fintype.card_fin]
    have hle : (2 * (p : ℝ)) / η1 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnN1)
    have hmul : 2 * (p : ℝ) ≤ (n : ℝ) * η1 := (div_le_iff₀ hη1).mp hle
    change (η1 / 2) * (n : ℝ) ≥ (p : ℝ)
    linarith
  obtain ⟨A, R2, hAcard, hR2_mem, hR2_card⟩ := bipartite_common_neighbors R1 m η1
    (by simp; omega) hη1 hR1_card hu1
  have hR2_ge : (R2.card : ℝ) ≥ η2 * (Fintype.card (Fin n) : ℝ) * (Fintype.card (Fin n) : ℝ) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at hR2_card ⊢
    dsimp only [η2]
    have hassoc : (η1 / 2) ^ 2 ^ m * ((n : ℝ) * (n : ℝ)) =
        (η1 / 2) ^ 2 ^ m * (n : ℝ) * (n : ℝ) := by ring
    linarith [hR2_card, hassoc]
  have hu2 : (η2 / 2) * (Fintype.card (Fin n) : ℝ) ≥ ((2 ^ m : ℕ) : ℝ) := by
    simp only [Fintype.card_fin]
    have hle : (2 * (p : ℝ)) / η2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnN2)
    have hmul : 2 * (p : ℝ) ≤ (n : ℝ) * η2 := (div_le_iff₀ hη2).mp hle
    change (η2 / 2) * (n : ℝ) ≥ (p : ℝ)
    linarith
  obtain ⟨B, C', hBcard, hC_mem, hC_card⟩ := bipartite_common_neighbors R2 m η2
    (by simp; omega) hη2 hR2_ge hu2
  have hC_ge_p : p ≤ C'.card := by
    simp only [Fintype.card_fin] at hC_card
    have hC_ge' : (C'.card : ℝ) ≥ η3 * (n : ℝ) := hC_card
    have hle : (p : ℝ) / η3 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnN3)
    have hmul : (p : ℝ) ≤ (n : ℝ) * η3 := (div_le_iff₀ hη3).mp hle
    have hCR : (p : ℝ) ≤ (C'.card : ℝ) := by linarith
    exact_mod_cast hCR
  obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq (hmp.trans (le_of_eq hAcard.symm))
  obtain ⟨B0, hB0sub, hB0card⟩ := Finset.exists_subset_card_eq (hmp.trans (le_of_eq hBcard.symm))
  obtain ⟨C0, hC0sub, hC0card⟩ := Finset.exists_subset_card_eq (hmp.trans hC_ge_p)
  have hmemE : ∀ a ∈ A0, ∀ b ∈ B0, ∀ c ∈ C0, ({a, b, c} : Finset (Fin n)) ∈ E := by
    intro a ha b hb c hc
    have hbc := hC_mem c (hC0sub hc) b (hB0sub hb)
    have habc := hR2_mem (b, c) hbc a (hA0sub ha)
    exact (Finset.mem_filter.mp habc).2
  have hA0ne : A0.Nonempty := Finset.card_pos.mp (by omega)
  have hB0ne : B0.Nonempty := Finset.card_pos.mp (by omega)
  have hC0ne : C0.Nonempty := Finset.card_pos.mp (by omega)
  have hAB : Disjoint A0 B0 := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨c, hc⟩ := hC0ne
    have he := hmemE x hxA x hxB c hc
    have hc3 := hE _ he
    have hle2 : ({x, x, c} : Finset (Fin n)).card ≤ 2 := by
      have : ({x, x, c} : Finset (Fin n)) = {x, c} := by ext y; simp
      rw [this]
      exact Finset.card_le_two
    omega
  have hAC : Disjoint A0 C0 := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    obtain ⟨b, hb⟩ := hB0ne
    have he := hmemE x hxA b hb x hxC
    have hc3 := hE _ he
    have hle2 : ({x, b, x} : Finset (Fin n)).card ≤ 2 := by
      have : ({x, b, x} : Finset (Fin n)) = {x, b} := by ext y; simp; tauto
      rw [this]
      exact Finset.card_le_two
    omega
  have hBC : Disjoint B0 C0 := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    obtain ⟨a, ha⟩ := hA0ne
    have he := hmemE a ha x hxB x hxC
    have hc3 := hE _ he
    have hle2 : ({a, x, x} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, x, x} : Finset (Fin n)) = {a, x} := by ext y; simp
      rw [this]
      exact Finset.card_le_two
    omega
  let U : Finset (Fin n) := A0 ∪ B0 ∪ C0
  have hUcard : U.card = 3 * m := by
    have hd1 : Disjoint (A0 ∪ B0) C0 := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hAB,
      hA0card, hB0card, hC0card]
    omega
  refine ⟨U, hUcard, ?_⟩
  let P : Finset (Fin n × Fin n × Fin n) := A0 ×ˢ (B0 ×ˢ C0)
  have hPcard : P.card = m ^ 3 := by
    simp [P, Finset.card_product, hA0card, hB0card, hC0card]
    ring
  rw [← hPcard]
  refine Finset.card_le_card_of_injOn (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe] at ht ⊢
    simp only [P, Finset.mem_product] at ht
    rw [Finset.mem_filter]
    refine ⟨hmemE t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2, ?_⟩
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (Or.inl ht.1)
    · exact Or.inl (Or.inr ht.2.1)
    · exact Or.inr ht.2.2
  · intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe] at ht1 ht2
    simp only [P, Finset.mem_product] at ht1 ht2
    dsimp only at heq
    have ha : t1.1 = t2.1 := by
      have hmem : t1.1 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin n)) := by
        rw [← heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hAB ht1.1 (h ▸ ht2.2.1))
      · exact False.elim (Finset.disjoint_left.mp hAC ht1.1 (h ▸ ht2.2.2))
    have hb : t1.2.1 = t2.2.1 := by
      have hmem : t1.2.1 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin n)) := by
        rw [← heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact False.elim (Finset.disjoint_left.mp hAB (h ▸ ht2.1) ht1.2.1)
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hBC ht1.2.1 (h ▸ ht2.2.2))
    have hc : t1.2.2 = t2.2.2 := by
      have hmem : t1.2.2 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin n)) := by
        rw [← heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact False.elim (Finset.disjoint_left.mp hAC (h ▸ ht2.1) ht1.2.2)
      · exact False.elim (Finset.disjoint_left.mp hBC (h ▸ ht2.2.1) ht1.2.2)
      · exact h
    exact Prod.ext ha (Prod.ext hb hc)

theorem erdos_1964_jump (α : ℝ) (hα : α < 2 / 9) :
    OMA.S_arxiv_2605_13567.IsJump α := by
  by_cases hneg : α < 0
  · refine ⟨-α / 2, by linarith, fun ε _ t ht => ⟨t, fun n htn E _ _ => ?_⟩⟩
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using htn)
    refine ⟨S, hScard, ?_⟩
    have h1 : (0 : ℝ) ≤ ((E.filter (fun e => e ⊆ S)).card : ℝ) := Nat.cast_nonneg _
    have h2 : (α + -α / 2) * (t.choose 3 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  · push Not at hneg
    rw [isJump_iff_tripartite_scale]
    refine ⟨(2 / 9 - α) / 2, by linarith, fun ε hε m hm => ?_⟩
    obtain ⟨n0, hn0⟩ := exists_complete_tripartite ε hε (max m 1) (le_max_right _ _)
    have hm_eq : max m 1 = m := max_eq_left hm
    rw [hm_eq] at hn0
    refine ⟨n0, fun n hn E hE hcard => ?_⟩
    have hcard' : (E.card : ℝ) ≥ ε * (n.choose 3 : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨U, hUcard, hUedges⟩ := hn0 n hn E hE hcard'
    refine ⟨U, hUcard, ?_⟩
    have hch3 := six_mul_choose_three (3 * m) (by omega)
    have hch3_le : 2 * (3 * m).choose 3 ≤ 9 * m ^ 3 := by
      have hmul : 6 * (3 * m).choose 3 ≤ 27 * m ^ 3 := by
        rw [hch3]
        have h1 : 3 * m - 1 ≤ 3 * m := Nat.sub_le _ _
        have h2 : 3 * m - 2 ≤ 3 * m := Nat.sub_le _ _
        calc
          3 * m * (3 * m - 1) * (3 * m - 2) ≤ 3 * m * (3 * m) * (3 * m) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 27 * m ^ 3 := by ring
      omega
    have hch3R : (2 : ℝ) * ((3 * m).choose 3 : ℝ) ≤ 9 * ((m : ℝ) ^ 3) := by
      exact_mod_cast hch3_le
    have hUedgesR : ((m : ℝ) ^ 3) ≤ ((E.filter (fun e => e ⊆ U)).card : ℝ) := by
      exact_mod_cast hUedges
    have hnn : (0 : ℝ) ≤ ((3 * m).choose 3 : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ## Pillar 3: Liu–Mubayi Local Cone Lagrangian Estimate (`Λ(cone(Q)) ≤ 4/9`) -/

private noncomputable def qPoly {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (z : V → ℝ) : ℝ :=
  ∑ e ∈ Q, ∏ i ∈ e, z i

private noncomputable def rhoVal {V : Type*} [Fintype V] (z : V → ℝ) : ℝ :=
  ∑ i : V, (z i) ^ 2

private noncomputable def tauFn (ρ : ℝ) : ℝ :=
  if ρ ≤ 5 / 9 then (1 - ρ) * (1 - Real.sqrt (1 - ρ)) / 2 else 2 / 27

private noncomputable def linkVal {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (z : V → ℝ) (u : V) : ℝ :=
  ∑ e ∈ Q.filter (fun e => u ∈ e), ∏ i ∈ e.erase u, z i

lemma cone_threshold_le_four_ninths {b ρ q : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : q ≤ tauFn ρ) :
    3 * (1 - b) * b ^ 2 * (1 - ρ) + 6 * b ^ 3 * q ≤ 4 / 9 := by
  by_cases hρ : ρ ≤ 5 / 9
  · rw [tauFn, if_pos hρ] at hq
    set s : ℝ := Real.sqrt (1 - ρ)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    rw [← hsq] at hq ⊢
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have hle1 : b ^ 3 * q ≤ b ^ 3 * (s ^ 2 * (1 - s) / 2) :=
      mul_le_mul_of_nonneg_left hq hb3
    set u : ℝ := s * b
    have hid : 3 * (1 - b) * b ^ 2 * s ^ 2 + 6 * (b ^ 3 * (s ^ 2 * (1 - s) / 2)) =
        3 * u ^ 2 * (1 - u) := by
      simp only [u]
      ring
    have hub : 3 * u ^ 2 * (1 - u) ≤ 4 / 9 := by
      have hu0 : 0 ≤ u := mul_nonneg hs0 hb0
      nlinarith [sq_nonneg (3 * u - 2)]
    linarith
  · rw [tauFn, if_neg hρ] at hq
    have hc : 1 - ρ ≤ 4 / 9 := by linarith
    have hb2 : 0 ≤ 3 * (1 - b) * b ^ 2 := by nlinarith [sq_nonneg b]
    have hb3 : 0 ≤ b ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc hb2, mul_le_mul_of_nonneg_left hq hb3, sq_nonneg (1 - b)]

lemma cubic_am_gm_three {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    27 * (x * y * w) ≤ (x + y + w) ^ 3 := by
  have hxy : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h1 : 4 * (27 * (x * y * w)) ≤ 27 * (x + y) ^ 2 * w := by nlinarith
  have h2 : 27 * (x + y) ^ 2 * w ≤ 4 * (x + y + w) ^ 3 := by
    nlinarith [sq_nonneg (x + y - 2 * w)]
  linarith

lemma qPoly_eq_filter_subset {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (S : Finset V) (z : V → ℝ)
    (hzS : ∀ i, i ∉ S → z i = 0) :
    qPoly Q z = ∑ e ∈ Q.filter (fun e => e ⊆ S), ∏ i ∈ e, z i := by
  unfold qPoly
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases heS : e ⊆ S
  · simp [heS]
  · simp only [heS, ite_false]
    obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp heS
    exact Finset.prod_eq_zero hxe (hzS x hxS)

private lemma shift_unpaired_le {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (S : Finset V) (z : V → ℝ) (u v : V)
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hz0 : ∀ i, 0 ≤ z i) (hzS : ∀ i, i ∉ S → z i = 0) (hsum : ∑ i ∈ S, z i = 1)
    (hno_pair : ∀ e ∈ Q.filter (fun e => e ⊆ S), ¬ (u ∈ e ∧ v ∈ e))
    (hL : ∑ e ∈ (Q.filter (fun e => e ⊆ S)).filter (fun e => v ∈ e), ∏ i ∈ e.erase v, z i ≤
          ∑ e ∈ (Q.filter (fun e => e ⊆ S)).filter (fun e => u ∈ e), ∏ i ∈ e.erase u, z i) :
    ∃ z' : V → ℝ, (∀ i, 0 ≤ z' i) ∧ (∀ i, i ∉ S.erase v → z' i = 0) ∧
      (∑ i ∈ S.erase v, z' i = 1) ∧ qPoly Q z ≤ qPoly Q z' := by
  let z' : V → ℝ := fun w => if w = u then z u + z v else if w = v then 0 else z w
  refine ⟨z', ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [z']
    split_ifs
    · linarith [hz0 u, hz0 v]
    · linarith
    · exact hz0 i
  · intro i hi
    rw [Finset.mem_erase] at hi
    dsimp only [z']
    by_cases hiv : i = v
    · simp [hiv, huv.symm]
    · have hiS : i ∉ S := fun h => hi ⟨hiv, h⟩
      have hiu : i ≠ u := fun h => hiS (h ▸ huS)
      simp [hiu, hiv, hzS i hiS]
  · have hsum_er : ∑ i ∈ S, z i = z v + ∑ i ∈ S.erase v, z i :=
      (Finset.add_sum_erase S z hvS).symm
    have hu_er : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, huS⟩
    have hsum1 : ∑ i ∈ S.erase v, z i = z u + ∑ i ∈ (S.erase v).erase u, z i :=
      (Finset.add_sum_erase (S.erase v) z hu_er).symm
    have hsum2 : ∑ i ∈ S.erase v, z' i = z' u + ∑ i ∈ (S.erase v).erase u, z' i :=
      (Finset.add_sum_erase (S.erase v) z' hu_er).symm
    have hrest : ∑ i ∈ (S.erase v).erase u, z' i = ∑ i ∈ (S.erase v).erase u, z i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      dsimp only [z']
      simp [hi.1, hi.2.1]
    have hzu : z' u = z u + z v := by simp [z']
    linarith [hsum, hsum_er, hsum1, hsum2, hrest, hzu]
  · set QS := Q.filter (fun e => e ⊆ S)
    have hq1 : qPoly Q z = ∑ e ∈ QS, ∏ i ∈ e, z i := qPoly_eq_filter_subset Q S z hzS
    have hz'S : ∀ i, i ∉ S → z' i = 0 := by
      intro i hiS
      have hiu : i ≠ u := fun h => hiS (h ▸ huS)
      have hiv : i ≠ v := fun h => hiS (h ▸ hvS)
      simp [z', hiu, hiv, hzS i hiS]
    have hq2 : qPoly Q z' = ∑ e ∈ QS, ∏ i ∈ e, z' i := qPoly_eq_filter_subset Q S z' hz'S
    rw [hq1, hq2]
    set Qu := QS.filter (fun e => u ∈ e)
    set Qv := QS.filter (fun e => v ∈ e)
    set Qr := QS.filter (fun e => u ∉ e ∧ v ∉ e)
    have hsplit : ∀ f : Finset V → ℝ,
        ∑ e ∈ QS, f e = (∑ e ∈ Qu, f e) + (∑ e ∈ Qv, f e) + (∑ e ∈ Qr, f e) := by
      intro f
      have hd1 : Disjoint Qu Qv := by
        rw [Finset.disjoint_left]
        intro e heu hev
        rw [Finset.mem_filter] at heu hev
        exact hno_pair e heu.1 ⟨heu.2, hev.2⟩
      have hd2 : Disjoint (Qu ∪ Qv) Qr := by
        rw [Finset.disjoint_left]
        intro e heuv her
        rw [Finset.mem_filter] at her
        rcases Finset.mem_union.mp heuv with heu | hev
        · exact her.2.1 (Finset.mem_filter.mp heu).2
        · exact her.2.2 (Finset.mem_filter.mp hev).2
      have hunion : Qu ∪ Qv ∪ Qr = QS := by
        ext e
        simp only [Qu, Qv, Qr, Finset.mem_union, Finset.mem_filter]
        by_cases he : e ∈ QS <;> by_cases hu : u ∈ e <;> by_cases hv : v ∈ e <;> simp [he, hu, hv]
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hsplit (fun e => ∏ i ∈ e, z i), hsplit (fun e => ∏ i ∈ e, z' i)]
    have hQu_z : ∑ e ∈ Qu, (∏ i ∈ e, z i) = z u * ∑ e ∈ Qu, ∏ i ∈ e.erase u, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      exact (Finset.mul_prod_erase e z he.2).symm
    have hQu_z' : ∑ e ∈ Qu, (∏ i ∈ e, z' i) =
        (z u + z v) * ∑ e ∈ Qu, ∏ i ∈ e.erase u, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      rw [← Finset.mul_prod_erase e z' he.2]
      have hzu : z' u = z u + z v := by simp [z']
      rw [hzu]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_erase] at hi
      have hiv : i ≠ v := fun h => hno_pair e he.1 ⟨he.2, h ▸ hi.2⟩
      simp [z', hi.1, hiv]
    have hQv_z : ∑ e ∈ Qv, (∏ i ∈ e, z i) = z v * ∑ e ∈ Qv, ∏ i ∈ e.erase v, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      exact (Finset.mul_prod_erase e z he.2).symm
    have hQv_z' : ∑ e ∈ Qv, (∏ i ∈ e, z' i) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [Finset.mem_filter] at he
      refine Finset.prod_eq_zero he.2 ?_
      simp [z', huv.symm]
    have hQr_eq : ∑ e ∈ Qr, (∏ i ∈ e, z' i) = ∑ e ∈ Qr, (∏ i ∈ e, z i) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiu : i ≠ u := fun h => he.2.1 (h ▸ hi)
      have hiv : i ≠ v := fun h => he.2.2 (h ▸ hi)
      simp [z', hiu, hiv]
    have hzv_nn : 0 ≤ z v := hz0 v
    nlinarith [hQu_z, hQu_z', hQv_z, hQv_z', hQr_eq, mul_le_mul_of_nonneg_left hL hzv_nn]

lemma sparse_qPoly_le_one_div_27_on_support {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V))
    (hQ3 : ∀ e ∈ Q, e.card = 3)
    (hsparse : ∀ S : Finset V, 2 ≤ S.card → (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → ∀ z : V → ℝ,
      (∀ i, 0 ≤ z i) → (∀ i, i ∉ S → z i = 0) → (∑ i ∈ S, z i = 1) →
      qPoly Q z ≤ 1 / 27 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard z hz0 hzS hsum
    set QS := Q.filter (fun e => e ⊆ S)
    have hq : qPoly Q z = ∑ e ∈ QS, ∏ i ∈ e, z i := qPoly_eq_filter_subset Q S z hzS
    have hsingle : ∀ e ∈ QS, ∏ i ∈ e, z i ≤ 1 / 27 := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hQ3 e he.1)
      have hprod : (∏ i ∈ ({a, b, c} : Finset V), z i) = z a * z b * z c := by
        simp [hab, hac, hbc, mul_assoc]
      have hsub_sum : z a + z b + z c ≤ 1 := by
        have hsum_abc : (∑ i ∈ ({a, b, c} : Finset V), z i) = z a + z b + z c := by
          simp [hab, hac, hbc, add_assoc]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg he.2 (fun i _ _ => hz0 i)
        linarith
      have hamgm := cubic_am_gm_three (hz0 a) (hz0 b) (hz0 c)
      have hcub1 : (z a + z b + z c) ^ 3 ≤ 1 ^ 3 :=
        pow_le_pow_left₀ (by linarith [hz0 a, hz0 b, hz0 c]) hsub_sum 3
      linarith
    by_cases hn2 : n ≤ 2
    · have h0 : QS.card = 0 := by
        by_contra hne
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        rw [Finset.mem_filter] at he
        have hc := Finset.card_le_card he.2
        have he3 := hQ3 e he.1
        omega
      rw [hq, Finset.card_eq_zero.mp h0, Finset.sum_empty]
      norm_num
    · by_cases hn3 : n = 3
      · have hs : QS.card ≤ S.card - 2 := hsparse S (by omega)
        have hle1 : QS.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [hq, Finset.card_eq_zero.mp h0, Finset.sum_empty]
          norm_num
        · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
          have he : e ∈ QS := he_eq ▸ Finset.mem_singleton_self e
          rw [hq, he_eq, Finset.sum_singleton]
          exact hsingle e he
      · by_cases hn4 : n = 4
        · have hs : QS.card ≤ S.card - 2 := hsparse S (by omega)
          have hle2 : QS.card ≤ 2 := by omega
          by_cases hle1 : QS.card ≤ 1
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
            · rw [hq, Finset.card_eq_zero.mp h0, Finset.sum_empty]
              norm_num
            · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
              have he : e ∈ QS := he_eq ▸ Finset.mem_singleton_self e
              rw [hq, he_eq, Finset.sum_singleton]
              exact hsingle e he
          · have hcard2 : QS.card = 2 := by omega
            obtain ⟨e1, e2, he12, hQS_eq⟩ := Finset.card_eq_two.mp hcard2
            have he1 : e1 ∈ QS := hQS_eq ▸ Finset.mem_insert_self e1 {e2}
            have he2 : e2 ∈ QS := hQS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
            rw [Finset.mem_filter] at he1 he2
            have he1_3 := hQ3 e1 he1.1
            have he2_3 := hQ3 e2 he2.1
            have hun_le : (e1 ∪ e2).card ≤ 4 := by
              have hsub : e1 ∪ e2 ⊆ S := Finset.union_subset he1.2 he2.2
              have hc := Finset.card_le_card hsub
              omega
            have hint_add := Finset.card_union_add_card_inter e1 e2
            have hint_ge2 : 2 ≤ (e1 ∩ e2).card := by omega
            have hint_ne3 : (e1 ∩ e2).card ≠ 3 := by
              intro h3
              have h1eq : e1 ∩ e2 = e1 :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              have h2eq : e1 ∩ e2 = e2 :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              exact he12 (h1eq.symm.trans h2eq)
            have hint_le3 : (e1 ∩ e2).card ≤ 3 := by
              have hc := Finset.card_le_card (Finset.inter_subset_left (s₁ := e1) (s₂ := e2))
              omega
            have hint2 : (e1 ∩ e2).card = 2 := by omega
            obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hint2
            have hd1_card : (e1 \ (e1 ∩ e2)).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, he1_3, hint2]
            have hd2_card : (e2 \ (e1 ∩ e2)).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, he2_3, hint2]
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hd1_card
            obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd2_card
            have hc_mem : c ∈ e1 \ (e1 ∩ e2) := hc_eq ▸ Finset.mem_singleton_self c
            have hd_mem : d ∈ e2 \ (e1 ∩ e2) := hd_eq ▸ Finset.mem_singleton_self d
            rw [Finset.mem_sdiff, hab_eq, Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
            have he1_eq : e1 = {a, b, c} := by
              have h := Finset.union_sdiff_of_subset (Finset.inter_subset_left (s₁ := e1) (s₂ := e2))
              rw [hc_eq, hab_eq] at h
              ext x
              have hx := congrArg (x ∈ ·) h
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              tauto
            have he2_eq : e2 = {a, b, d} := by
              have h := Finset.union_sdiff_of_subset (Finset.inter_subset_right (s₁ := e1) (s₂ := e2))
              rw [hd_eq, hab_eq] at h
              ext x
              have hx := congrArg (x ∈ ·) h
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              tauto
            have hcd : c ≠ d := by
              intro hcd_eq
              apply he12
              rw [he1_eq, he2_eq, hcd_eq]
            have hca : c ≠ a := fun h => hc_mem.2 (Or.inl h)
            have hcb : c ≠ b := fun h => hc_mem.2 (Or.inr h)
            have hda : d ≠ a := fun h => hd_mem.2 (Or.inl h)
            have hdb : d ≠ b := fun h => hd_mem.2 (Or.inr h)
            have h4sub : ({a, b, c, d} : Finset V) ⊆ S := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact he1.2 (he1_eq ▸ by simp)
              · exact he1.2 (he1_eq ▸ by simp)
              · exact he1.2 hc_mem.1
              · exact he2.2 hd_mem.1
            have h4sum : z a + z b + z c + z d ≤ 1 := by
              have hs4 : (∑ i ∈ ({a, b, c, d} : Finset V), z i) = z a + z b + z c + z d := by
                simp [hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd, add_assoc]
              have hle := Finset.sum_le_sum_of_subset_of_nonneg h4sub (fun i _ _ => hz0 i)
              linarith
            rw [hq, hQS_eq, Finset.sum_pair he12, he1_eq, he2_eq]
            have hp1 : (∏ i ∈ ({a, b, c} : Finset V), z i) = z a * z b * z c := by
              simp [hab, hca.symm, hcb.symm, mul_assoc]
            have hp2 : (∏ i ∈ ({a, b, d} : Finset V), z i) = z a * z b * z d := by
              simp [hab, hda.symm, hdb.symm, mul_assoc]
            rw [hp1, hp2]
            set u : ℝ := z a + z b
            have hu0 : 0 ≤ u := by linarith [hz0 a, hz0 b]
            have hcd_nn : 0 ≤ z c + z d := by linarith [hz0 c, hz0 d]
            have hcd_le : z c + z d ≤ 1 - u := by linarith
            have hab_le : 4 * (z a * z b) ≤ u ^ 2 := by nlinarith [sq_nonneg (z a - z b)]
            have hprod_le : 4 * (z a * z b * (z c + z d)) ≤ u ^ 2 * (1 - u) := by
              have h1 : 4 * (z a * z b) * (z c + z d) ≤ u ^ 2 * (z c + z d) :=
                mul_le_mul_of_nonneg_right hab_le hcd_nn
              have h2 : u ^ 2 * (z c + z d) ≤ u ^ 2 * (1 - u) :=
                mul_le_mul_of_nonneg_left hcd_le (sq_nonneg u)
              linarith
            nlinarith [hprod_le, sq_nonneg (3 * u - 2)]
        · have hn5 : 5 ≤ n := by omega
          have hoffS : S.offDiag.card = n * (n - 1) := by
            rw [Finset.offDiag_card, hScard]
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have hsub1 : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
              have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
              omega
            simpa using hsub1
          have hcov_le : (QS.biUnion Finset.offDiag).card ≤ 6 * (n - 2) := by
            have h1 : (QS.biUnion Finset.offDiag).card ≤ ∑ e ∈ QS, e.offDiag.card :=
              Finset.card_biUnion_le
            have h2 : ∀ e ∈ QS, e.offDiag.card = 6 := by
              intro e he
              rw [Finset.offDiag_card, hQ3 e (Finset.mem_filter.mp he).1]
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
            have hsp : QS.card ≤ S.card - 2 := hsparse S (by omega)
            have hsp' : QS.card ≤ n - 2 := by omega
            exact h1.trans (Nat.mul_le_mul_left 6 hsp')
          have hlt_pairs : 6 * (n - 2) < n * (n - 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
            have hs1 : m + 5 - 2 = m + 3 := by omega
            have hs2 : m + 5 - 1 = m + 4 := by omega
            rw [hs1, hs2]
            nlinarith
          have hnot_sub : ¬ (S.offDiag ⊆ QS.biUnion Finset.offDiag) := by
            intro hsub
            have hle := Finset.card_le_card hsub
            omega
          obtain ⟨uv, huvS, huv_not⟩ := Finset.not_subset.mp hnot_sub
          rw [Finset.mem_offDiag] at huvS
          obtain ⟨huS, hvS, huv_ne⟩ := huvS
          have hno_pair : ∀ e ∈ QS, ¬ (uv.1 ∈ e ∧ uv.2 ∈ e) := by
            intro e he ⟨hu, hv⟩
            apply huv_not
            rw [Finset.mem_biUnion]
            exact ⟨e, he, Finset.mem_offDiag.mpr ⟨hu, hv, huv_ne⟩⟩
          let Lu := ∑ e ∈ QS.filter (fun e => uv.1 ∈ e), ∏ i ∈ e.erase uv.1, z i
          let Lv := ∑ e ∈ QS.filter (fun e => uv.2 ∈ e), ∏ i ∈ e.erase uv.2, z i
          by_cases hL : Lv ≤ Lu
          · obtain ⟨z', hz'0, hz'S, hsum', hqle⟩ :=
              shift_unpaired_le Q S z uv.1 uv.2 huS hvS huv_ne hz0 hzS hsum hno_pair hL
            have hcard' : (S.erase uv.2).card = n - 1 := by
              rw [Finset.card_erase_of_mem hvS, hScard]
            have hbound := ih (n - 1) (by omega) (S.erase uv.2) hcard' z' hz'0 hz'S hsum'
            exact hqle.trans hbound
          · push Not at hL
            have hno_pair' : ∀ e ∈ QS, ¬ (uv.2 ∈ e ∧ uv.1 ∈ e) :=
              fun e he ⟨hv, hu⟩ => hno_pair e he ⟨hu, hv⟩
            obtain ⟨z', hz'0, hz'S, hsum', hqle⟩ :=
              shift_unpaired_le Q S z uv.2 uv.1 hvS huS huv_ne.symm hz0 hzS hsum hno_pair'
                (le_of_lt hL)
            have hcard' : (S.erase uv.1).card = n - 1 := by
              rw [Finset.card_erase_of_mem huS, hScard]
            have hbound := ih (n - 1) (by omega) (S.erase uv.1) hcard' z' hz'0 hz'S hsum'
            exact hqle.trans hbound

theorem sparse_qPoly_le_one_div_27 {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset (Finset V))
    (hQ3 : ∀ e ∈ Q, e.card = 3)
    (hsparse : ∀ S : Finset V, 2 ≤ S.card → (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2)
    (z : V → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hsum : ∑ i : V, z i = 1) :
    qPoly Q z ≤ 1 / 27 :=
  sparse_qPoly_le_one_div_27_on_support Q hQ3 hsparse (Fintype.card V) Finset.univ
    (Finset.card_univ) z hz0 (fun _ hi => False.elim (hi (Finset.mem_univ _))) hsum

lemma one_div_27_le_tauFn {ρ : ℝ} (hlo : (5 - 2 * Real.sqrt 3) / 9 ≤ ρ) (_hhi : ρ ≤ 1) :
    1 / 27 ≤ tauFn ρ := by
  by_cases hρ : ρ ≤ 5 / 9
  · rw [tauFn, if_pos hρ]
    set s : ℝ := Real.sqrt (1 - ρ)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hs_ge : 2 / 3 ≤ s := by nlinarith
    have hs_sq_le : s ^ 2 ≤ ((1 + Real.sqrt 3) / 3) ^ 2 := by nlinarith
    have hs_le : s ≤ (1 + Real.sqrt 3) / 3 := by nlinarith
    have h3s_sq : (3 * s - 1) ^ 2 ≤ 3 := by nlinarith
    have hid : s ^ 2 * (1 - s) / 2 - 1 / 27 = -(3 * s - 1) * ((3 * s - 1) ^ 2 - 3) / 54 := by
      ring
    rw [← hsq]
    nlinarith
  · rw [tauFn, if_neg hρ]
    norm_num

lemma tau_concave_upper {ρ ρ' : ℝ} (hρ : ρ ≤ 1) (hρ' : ρ' ≤ 1) :
    (1 - ρ') * (1 - Real.sqrt (1 - ρ')) / 2 - (1 - ρ) * (1 - Real.sqrt (1 - ρ)) / 2 ≤
      ((3 * Real.sqrt (1 - ρ) - 2) / 4) * (ρ' - ρ) := by
  set s : ℝ := Real.sqrt (1 - ρ)
  set s' : ℝ := Real.sqrt (1 - ρ')
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs'0 : 0 ≤ s' := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  have hsq' : s' ^ 2 = 1 - ρ' := Real.sq_sqrt (by linarith)
  have hid : 4 * (s' ^ 2 * (1 - s') / 2 - s ^ 2 * (1 - s) / 2 -
      ((3 * s - 2) / 4) * (s ^ 2 - s' ^ 2)) = -(s - s') ^ 2 * (2 * s' + s) := by ring
  have hle : -(s - s') ^ 2 * (2 * s' + s) ≤ 0 := by
    have : 0 ≤ (s - s') ^ 2 * (2 * s' + s) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  nlinarith [hsq, hsq', hid, hle]

lemma euler_linkVal {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset (Finset V)) (hQ3 : ∀ e ∈ Q, e.card = 3) (z : V → ℝ) :
    ∑ u : V, z u * linkVal Q z u = 3 * qPoly Q z := by
  unfold linkVal qPoly
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : ∀ u ∈ (Finset.univ : Finset V),
      (if u ∈ e then z u * ∏ i ∈ e.erase u, z i else 0) =
        (if u ∈ e then ∏ i ∈ e, z i else 0) := by
    intro u _
    by_cases hu : u ∈ e
    · simp [hu, Finset.mul_prod_erase e z hu]
    · simp [hu]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset V).filter (fun u => u ∈ e)).card = 3 := by
    have : (Finset.univ : Finset V).filter (fun u => u ∈ e) = e := by ext x; simp
    rw [this, hQ3 e he]
  rw [hcard]
  norm_num

lemma qPoly_two_coord_shift {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (z : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) :
    let zt : V → ℝ := fun w => if w = u then z u + t else if w = v then z v - t else z w
    let Cuv : ℝ := ∑ e ∈ Q.filter (fun e => u ∈ e ∧ v ∈ e), ∏ i ∈ (e.erase u).erase v, z i
    qPoly Q zt = qPoly Q z + t * (linkVal Q z u - linkVal Q z v) - Cuv * t ^ 2 := by
  intro zt Cuv
  have hterm : ∀ e ∈ Q,
      ∏ i ∈ e, zt i = (∏ i ∈ e, z i) +
        t * ((if u ∈ e then ∏ i ∈ e.erase u, z i else 0) -
             (if v ∈ e then ∏ i ∈ e.erase v, z i else 0)) -
        (if u ∈ e ∧ v ∈ e then ∏ i ∈ (e.erase u).erase v, z i else 0) * t ^ 2 := by
    intro e _
    by_cases hu : u ∈ e
    · by_cases hv : v ∈ e
      · have hv' : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        have hu' : u ∈ e.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        have her_comm : (e.erase v).erase u = (e.erase u).erase v := by
          ext x
          simp only [Finset.mem_erase]
          tauto
        have hp_zt : ∏ i ∈ e, zt i =
            zt u * (zt v * ∏ i ∈ (e.erase u).erase v, zt i) := by
          rw [← Finset.mul_prod_erase e zt hu, ← Finset.mul_prod_erase (e.erase u) zt hv']
        have hp_z : ∏ i ∈ e, z i =
            z u * (z v * ∏ i ∈ (e.erase u).erase v, z i) := by
          rw [← Finset.mul_prod_erase e z hu, ← Finset.mul_prod_erase (e.erase u) z hv']
        have hp_eu : ∏ i ∈ e.erase u, z i = z v * ∏ i ∈ (e.erase u).erase v, z i := by
          rw [← Finset.mul_prod_erase (e.erase u) z hv']
        have hp_ev : ∏ i ∈ e.erase v, z i = z u * ∏ i ∈ (e.erase u).erase v, z i := by
          rw [← Finset.mul_prod_erase (e.erase v) z hu', her_comm]
        have hp_rest : ∏ i ∈ (e.erase u).erase v, zt i = ∏ i ∈ (e.erase u).erase v, z i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp only [Finset.mem_erase] at hi
          simp [zt, hi.1, hi.2.1]
        have hzt_u : zt u = z u + t := by simp [zt]
        have hzt_v : zt v = z v - t := by simp [zt, huv.symm]
        simp only [hu, hv, and_self, ite_true]
        rw [hp_zt, hp_rest, hzt_u, hzt_v, hp_z, hp_eu, hp_ev]
        ring
      · simp only [hu, hv, and_false, ite_true, ite_false, sub_zero, zero_mul]
        rw [← Finset.mul_prod_erase e zt hu, ← Finset.mul_prod_erase e z hu]
        have hp_rest : ∏ i ∈ e.erase u, zt i = ∏ i ∈ e.erase u, z i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_erase] at hi
          have hiv : i ≠ v := fun h => hv (h ▸ hi.2)
          simp [zt, hi.1, hiv]
        have hzt_u : zt u = z u + t := by simp [zt]
        rw [hp_rest, hzt_u]
        ring
    · by_cases hv : v ∈ e
      · simp only [hu, hv, false_and, ite_false, ite_true, zero_sub, zero_mul, sub_zero]
        rw [← Finset.mul_prod_erase e zt hv, ← Finset.mul_prod_erase e z hv]
        have hp_rest : ∏ i ∈ e.erase v, zt i = ∏ i ∈ e.erase v, z i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_erase] at hi
          have hiu : i ≠ u := fun h => hu (h ▸ hi.2)
          simp [zt, hiu, hi.1]
        have hzt_v : zt v = z v - t := by simp [zt, huv.symm]
        rw [hp_rest, hzt_v]
        ring
      · simp only [hu, hv, false_and, ite_false, sub_self, mul_zero, add_zero, zero_mul, sub_zero]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiu : i ≠ u := fun h => hu (h ▸ hi)
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [zt, hiu, hiv]
  unfold qPoly linkVal
  rw [Finset.sum_congr rfl hterm]
  dsimp only [Cuv]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_filter]

lemma rhoVal_two_coord_shift {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) :
    let zt : V → ℝ := fun w => if w = u then z u + t else if w = v then z v - t else z w
    (∑ w : V, zt w = ∑ w : V, z w) ∧
      rhoVal zt = rhoVal z + 2 * t * (z u - z v) + 2 * t ^ 2 := by
  intro zt
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv : v ∈ ((Finset.univ : Finset V).erase u) :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hzt_u : zt u = z u + t := by simp [zt]
  have hzt_v : zt v = z v - t := by simp [zt, huv.symm]
  constructor
  · have h1 := (Finset.add_sum_erase (Finset.univ : Finset V) zt hu).symm
    have h2 := (Finset.add_sum_erase ((Finset.univ : Finset V).erase u) zt hv).symm
    have h3 := (Finset.add_sum_erase (Finset.univ : Finset V) z hu).symm
    have h4 := (Finset.add_sum_erase ((Finset.univ : Finset V).erase u) z hv).symm
    have hrest : ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, zt w =
        ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, z w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [Finset.mem_erase] at hw
      simp [zt, hw.1, hw.2.1]
    linarith
  · unfold rhoVal
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset V) (fun w => zt w ^ 2) hu).symm
    have h2 := (Finset.add_sum_erase ((Finset.univ : Finset V).erase u) (fun w => zt w ^ 2) hv).symm
    have h3 := (Finset.add_sum_erase (Finset.univ : Finset V) (fun w => z w ^ 2) hu).symm
    have h4 := (Finset.add_sum_erase ((Finset.univ : Finset V).erase u) (fun w => z w ^ 2) hv).symm
    have hrest : ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, zt w ^ 2 =
        ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, z w ^ 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [Finset.mem_erase] at hw
      simp [zt, hw.1, hw.2.1]
    rw [h1, h2, h3, h4, hrest, hzt_u, hzt_v]
    ring

lemma offDiag_sum_linkVal {V : Type*} [DecidableEq V]
    (Q : Finset (Finset V)) (S : Finset V) (z : V → ℝ)
    (hQ3 : ∀ e ∈ Q, e.card = 3) (hzS : ∀ i, i ∉ S → z i = 0) :
    2 * ∑ u ∈ S, linkVal Q z u =
      ∑ p ∈ S.offDiag,
        (((Q.filter (fun e => e ⊆ S)).filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) *
          (z p.1 * z p.2) := by
  set QS := Q.filter (fun e => e ⊆ S)
  have hlink : ∀ u ∈ S, linkVal Q z u = linkVal QS z u := by
    intro u huS
    unfold linkVal
    have hflt : QS.filter (fun e => u ∈ e) = Q.filter (fun e => e ⊆ S ∧ u ∈ e) := by
      ext e
      simp [QS, and_assoc]
    rw [hflt]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hu : u ∈ e
    · by_cases heS : e ⊆ S
      · simp [hu, heS]
      · simp only [hu, heS, false_and, ite_true, ite_false]
        obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp heS
        have hxu : x ≠ u := fun h => hxS (h ▸ huS)
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxu, hxe⟩) (hzS x hxS)
    · simp [hu]
  have hsum_link : ∑ u ∈ S, linkVal Q z u = ∑ u ∈ S, linkVal QS z u :=
    Finset.sum_congr rfl hlink
  rw [hsum_link]
  unfold linkVal
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hRHS : ∑ p ∈ S.offDiag,
      ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) * (z p.1 * z p.2) =
      ∑ e ∈ QS, ∑ p ∈ S.offDiag, if p.1 ∈ e ∧ p.2 ∈ e then z p.1 * z p.2 else 0 := by
    conv_lhs =>
      arg 2
      ext p
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ e ∧ p.2 ∈ e <;> simp [hp]
  rw [hRHS]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := Finset.mem_filter.mp he
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hQ3 e he'.1)
  have haS : a ∈ S := he'.2 (by simp)
  have hbS : b ∈ S := he'.2 (by simp)
  have hcS : c ∈ S := he'.2 (by simp)
  have hL_e : (∑ x ∈ S, if x ∈ ({a, b, c} : Finset V) then ∏ i ∈ ({a, b, c} : Finset V).erase x, z i else 0) =
      ∏ i ∈ ({a, b, c} : Finset V).erase a, z i +
      ∏ i ∈ ({a, b, c} : Finset V).erase b, z i +
      ∏ i ∈ ({a, b, c} : Finset V).erase c, z i := by
    rw [← Finset.sum_filter]
    have hf : S.filter (fun x => x ∈ ({a, b, c} : Finset V)) = {a, b, c} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne x a with rfl | _
      · simp [haS]
      · rcases eq_or_ne x b with rfl | _
        · simp [hbS]
        · rcases eq_or_ne x c with rfl | _
          · simp [hcS]
          · tauto
    rw [hf]
    simp [hab, hac, hbc, add_assoc]
  have ha_er : ({a, b, c} : Finset V).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have hb_er : ({a, b, c} : Finset V).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have hc_er : ({a, b, c} : Finset V).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  rw [hL_e, ha_er, hb_er, hc_er]
  have hR_e : (∑ p ∈ S.offDiag, if p.1 ∈ ({a, b, c} : Finset V) ∧ p.2 ∈ ({a, b, c} : Finset V) then z p.1 * z p.2 else 0) =
      ∑ p ∈ ({(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} : Finset (V × V)), z p.1 * z p.2 := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hxy⟩, hx, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [haS, hbS, hcS, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  rw [hR_e]
  simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  ring

private lemma offDiag_cs_contradiction {k : ℕ}
    (Q : Finset (Finset (Fin k)))
    (hQ3 : ∀ e ∈ Q, e.card = 3)
    (hsparse : ∀ S : Finset (Fin k), 2 ≤ S.card → (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2)
    (hcodeg : ∀ u v : Fin k, u ≠ v → (Q.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2)
    (S : Finset (Fin k)) (z : Fin k → ℝ)
    (hzS : ∀ i, i ∉ S → z i = 0)
    (hN_ge5 : 5 ≤ S.card)
    (s : ℝ) (hsq : s ^ 2 = 1 - rhoVal z) (hs_lt_one : s < 1) (hs_gt_91 : 91 / 100 < s)
    (hsum_du_gt :
      (S.card : ℝ) * ((1 - s) * (2 - s) / 2) + 2 * ((3 * s - 2) / 4) <
        ∑ u ∈ S, linkVal Q z u) :
    False := by
  set A : ℝ := (1 - s) * (2 - s) / 2
  set B : ℝ := (3 * s - 2) / 4
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  set QS := Q.filter (fun e => e ⊆ S)
  have hoff_eq := offDiag_sum_linkVal Q S z hQ3 hzS
  have hm_sum : (∑ p ∈ S.offDiag, (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card) = 6 * QS.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h6 : ∀ e ∈ QS, (∑ x ∈ S.offDiag, if x.1 ∈ e ∧ x.2 ∈ e then 1 else 0) = 6 := by
      intro e he
      rw [← Finset.card_filter]
      have he' := Finset.mem_filter.mp he
      have hf : S.offDiag.filter (fun p => p.1 ∈ e ∧ p.2 ∈ e) = e.offDiag := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨fun ⟨⟨_, _, hne⟩, h1, h2⟩ => ⟨h1, h2, hne⟩,
          fun ⟨h1, h2, hne⟩ => ⟨⟨he'.2 h1, he'.2 h2, hne⟩, h1, h2⟩⟩
      rw [hf, Finset.offDiag_card, hQ3 e he'.1]
    rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, mul_comm]
  have hm_sq_le : ∑ p ∈ S.offDiag, ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) ^ 2 ≤
      12 * ((S.card : ℝ) - 2) := by
    have hle_nat : ∑ p ∈ S.offDiag, (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card ^ 2 ≤
        12 * (S.card - 2) := by
      have hpt : ∀ p ∈ S.offDiag,
          (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card ^ 2 ≤
            2 * (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card := by
        intro p hp
        rw [Finset.mem_offDiag] at hp
        have hsub : QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e) ⊆
            Q.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e) := by
          intro e he
          simp only [QS, Finset.mem_filter] at he ⊢
          exact ⟨he.1.1, he.2⟩
        have hc2 : (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (hcodeg p.1 p.2 hp.2.2)
        nlinarith
      have hsp : QS.card ≤ S.card - 2 := hsparse S (by omega)
      calc
        ∑ p ∈ S.offDiag, (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card ^ 2
            ≤ ∑ p ∈ S.offDiag, 2 * (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card :=
              Finset.sum_le_sum hpt
        _ = 2 * ∑ p ∈ S.offDiag, (QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card :=
              (Finset.mul_sum _ _ _).symm
        _ = 12 * QS.card := by rw [hm_sum]; ring
        _ ≤ 12 * (S.card - 2) := Nat.mul_le_mul_left 12 hsp
    have hcast : (∑ p ∈ S.offDiag, ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) ^ 2) ≤
        ((12 * (S.card - 2) : ℕ) : ℝ) := by exact_mod_cast hle_nat
    have hs2 : 2 ≤ S.card := by omega
    push_cast [Nat.cast_sub hs2] at hcast
    exact hcast
  have hz_off_le : ∑ p ∈ S.offDiag, (z p.1 * z p.2) ^ 2 ≤ rhoVal z ^ 2 := by
    have hsub : S.offDiag ⊆ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => sq_nonneg (z p.1 * z p.2)
    have hprod : ∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
        (z p.1 * z p.2) ^ 2 = rhoVal z ^ 2 := by
      simp_rw [mul_pow]
      have hpr := (Finset.sum_product' (Finset.univ : Finset (Fin k))
        (Finset.univ : Finset (Fin k)) (fun a b => z a ^ 2 * z b ^ 2)).symm
      rw [← hpr, ← Finset.sum_mul_sum]
      unfold rhoVal
      ring
    linarith
  have hcs_off := Finset.sum_mul_sq_le_sq_mul_sq S.offDiag
    (fun p => ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ))
    (fun p => z p.1 * z p.2)
  have hS5R : (5 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN_ge5
  have h12_nn : (0 : ℝ) ≤ 12 * ((S.card : ℝ) - 2) := by linarith
  have h4_sq : 4 * (∑ u ∈ S, linkVal Q z u) ^ 2 ≤
      12 * ((S.card : ℝ) - 2) * rhoVal z ^ 2 := by
    have h1 : (∑ p ∈ S.offDiag,
        ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) * (z p.1 * z p.2)) ^ 2 =
        4 * (∑ u ∈ S, linkVal Q z u) ^ 2 := by
      dsimp only [QS]
      rw [← hoff_eq]
      ring
    have h2 : (∑ p ∈ S.offDiag, ((QS.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card : ℝ) ^ 2) *
        (∑ p ∈ S.offDiag, (z p.1 * z p.2) ^ 2) ≤
        (12 * ((S.card : ℝ) - 2)) * rhoVal z ^ 2 :=
      mul_le_mul hm_sq_le hz_off_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) h12_nn
    linarith
  have hNAB_pos : 0 < (S.card : ℝ) * A + 2 * B := by positivity
  have hsq_lt : ((S.card : ℝ) * A + 2 * B) ^ 2 < 3 * ((S.card : ℝ) - 2) * rhoVal z ^ 2 := by
    have hsq1 : ((S.card : ℝ) * A + 2 * B) ^ 2 < (∑ u ∈ S, linkVal Q z u) ^ 2 := by
      nlinarith [hsum_du_gt, hNAB_pos]
    linarith
  set X : ℝ := (S.card : ℝ) - 2
  have hX_pos : 0 < X := by dsimp only [X]; linarith
  have hquad_id : ((X + 2) * A + 2 * B) ^ 2 - 3 * X * rhoVal z ^ 2 =
      (X * A - 2 * (A + B)) ^ 2 + (8 * A * (A + B) - 3 * rhoVal z ^ 2) * X := by ring
  have halg_id : 8 * A * (A + B) - 3 * (1 - s ^ 2) ^ 2 =
      (1 - s) * (s ^ 3 + 10 * s ^ 2 - 11 * s + 1) := by
    dsimp only [A, B]
    ring
  have hgs_pos : 0 < s ^ 3 + 10 * s ^ 2 - 11 * s + 1 := by
    set h : ℝ := s - 91 / 100
    have hh : 0 < h := by dsimp only [h]; linarith
    have hs_eq : s = 91 / 100 + h := by dsimp only [h]; ring
    rw [hs_eq]
    nlinarith [sq_nonneg h, mul_nonneg (le_of_lt hh) (sq_nonneg h)]
  have h8A_pos : 0 < 8 * A * (A + B) - 3 * rhoVal z ^ 2 := by
    have hrho_eq : rhoVal z = 1 - s ^ 2 := by linarith
    rw [hrho_eq, halg_id]
    exact mul_pos (by linarith) hgs_pos
  have hN_eq : (S.card : ℝ) = X + 2 := by dsimp only [X]; ring
  rw [hN_eq] at hsq_lt
  nlinarith [hquad_id, sq_nonneg (X * A - 2 * (A + B)), mul_pos h8A_pos hX_pos, hsq_lt]

lemma maximizer_kkt_eq {k : ℕ}
    (Q : Finset (Finset (Fin k)))
    (z : Fin k → ℝ) (hz_nn : ∀ i, 0 ≤ z i) (hz_sum : ∑ i : Fin k, z i = 1)
    (ρ0 : ℝ) (hρ0_le_one : ρ0 ≤ 1) (hz_rho_lt : rhoVal z < ρ0)
    (B : ℝ) (hB_eq : B = (3 * Real.sqrt (1 - rhoVal z) - 2) / 4)
    (hmax : ∀ y : Fin k → ℝ, (∀ i, 0 ≤ y i) → (∑ i : Fin k, y i = 1) → rhoVal y ≤ ρ0 →
      qPoly Q y - (1 - rhoVal y) * (1 - Real.sqrt (1 - rhoVal y)) / 2 ≤
        qPoly Q z - (1 - rhoVal z) * (1 - Real.sqrt (1 - rhoVal z)) / 2) :
    ∀ u v : Fin k, 0 < z u → 0 < z v →
      linkVal Q z u - 2 * B * z u = linkVal Q z v - 2 * B * z v := by
  have hz_le_one : ∀ i : Fin k, z i ≤ 1 := by
    intro i
    have := Finset.single_le_sum (fun j _ => hz_nn j) (Finset.mem_univ i)
    linarith
  have hkkt_le : ∀ u v : Fin k, 0 < z u → 0 < z v → u ≠ v →
      linkVal Q z u - 2 * B * z u ≤ linkVal Q z v - 2 * B * z v := by
    intro u v hzu_pos hzv_pos huv
    let δ : ℝ := min 1 (min (min (z v) (1 - z u)) ((ρ0 - rhoVal z) / 4))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      refine lt_min zero_lt_one (lt_min (lt_min hzv_pos ?_) (by linarith))
      have hsub : ({u, v} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hz_nn i)
      rw [Finset.sum_pair huv, hz_sum] at hle
      linarith
    let Cuv : ℝ := ∑ e ∈ Q.filter (fun e => u ∈ e ∧ v ∈ e), ∏ i ∈ (e.erase u).erase v, z i
    let M : ℝ := |Cuv + 2 * B| + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hstep : ∀ t : ℝ, 0 < t → t ≤ δ →
        (linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v) ≤ M * t := by
      intro t ht_pos ht_le
      have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
      have ht_rest : t ≤ min (min (z v) (1 - z u)) ((ρ0 - rhoVal z) / 4) :=
        le_trans ht_le (min_le_right _ _)
      have ht_zv : t ≤ z v := le_trans (le_trans ht_rest (min_le_left _ _)) (min_le_left _ _)
      have ht_zu : t ≤ 1 - z u := le_trans (le_trans ht_rest (min_le_left _ _)) (min_le_right _ _)
      have ht_rho : t ≤ (ρ0 - rhoVal z) / 4 := le_trans ht_rest (min_le_right _ _)
      let zt : Fin k → ℝ := fun w => if w = u then z u + t else if w = v then z v - t else z w
      obtain ⟨hzt_sum_raw, hzt_rho_raw⟩ := rhoVal_two_coord_shift z u v huv t
      have hzt_sum : ∑ w : Fin k, zt w = 1 := hzt_sum_raw.trans hz_sum
      have hzt_rho : rhoVal zt = rhoVal z + 2 * t * (z u - z v) + 2 * t ^ 2 := hzt_rho_raw
      have hzt_q : qPoly Q zt = qPoly Q z + t * (linkVal Q z u - linkVal Q z v) - Cuv * t ^ 2 :=
        qPoly_two_coord_shift Q z u v huv t
      have hzt_rho_le : rhoVal zt ≤ ρ0 := by
        have ht2 : t ^ 2 ≤ t := by nlinarith
        have hzu1 : z u ≤ 1 := hz_le_one u
        have hzv0 : 0 ≤ z v := hz_nn v
        have hmul_diff : 2 * t * (z u - z v) ≤ 2 * t := by nlinarith
        linarith
      have hzt_nn : ∀ w : Fin k, 0 ≤ zt w := by
        intro w
        dsimp only [zt]
        split_ifs
        · linarith
        · linarith
        · exact hz_nn w
      have hF_le := hmax zt hzt_nn hzt_sum hzt_rho_le
      have hconc := tau_concave_upper (ρ := rhoVal z) (ρ' := rhoVal zt)
        (by linarith) (by linarith)
      rw [← hB_eq] at hconc
      have hsum_ineq : qPoly Q zt - qPoly Q z ≤ B * (rhoVal zt - rhoVal z) := by
        linarith [hF_le, hconc]
      rw [hzt_q, hzt_rho] at hsum_ineq
      have hineq1 : t * ((linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v)) ≤
          (Cuv + 2 * B) * t ^ 2 := by linarith
      have hle_M : Cuv + 2 * B ≤ M := by
        dsimp only [M]
        linarith [le_abs_self (Cuv + 2 * B)]
      have hineq2 : ((linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v)) * t ≤
          (M * t) * t := by
        have : (Cuv + 2 * B) * t ^ 2 ≤ M * t ^ 2 :=
          mul_le_mul_of_nonneg_right hle_M (sq_nonneg t)
        linarith [show M * t ^ 2 = (M * t) * t by ring,
          show t * ((linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v)) =
            ((linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v)) * t by ring]
      exact le_of_mul_le_mul_right hineq2 ht_pos
    by_contra hgt
    push Not at hgt
    set X : ℝ := (linkVal Q z u - 2 * B * z u) - (linkVal Q z v - 2 * B * z v)
    have hX_pos : 0 < X := by dsimp only [X]; linarith
    let t0 : ℝ := min δ (X / (2 * M))
    have ht0_pos : 0 < t0 := lt_min hδ_pos (div_pos hX_pos (by positivity))
    have ht0_δ : t0 ≤ δ := min_le_left _ _
    have ht0_X : t0 ≤ X / (2 * M) := min_le_right _ _
    have hMt0 : M * t0 ≤ X / 2 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp ht0_X
      linarith
    have hst : X ≤ M * t0 := hstep t0 ht0_pos ht0_δ
    exact absurd (hst.trans hMt0) (not_le.mpr (half_lt_self hX_pos))
  intro u v hzu hzv
  by_cases huv : u = v
  · subst huv; rfl
  · exact le_antisymm (hkkt_le u v hzu hzv huv) (hkkt_le v u hzv hzu (Ne.symm huv))

theorem qPoly_le_tauFn {k : ℕ}
    (Q : Finset (Finset (Fin k)))
    (hQ3 : ∀ e ∈ Q, e.card = 3)
    (hsparse : ∀ S : Finset (Fin k), 2 ≤ S.card → (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2)
    (hcodeg : ∀ u v : Fin k, u ≠ v → (Q.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2)
    (z0 : Fin k → ℝ) (hz0_nn : ∀ i, 0 ≤ z0 i) (hz0_sum : ∑ i : Fin k, z0 i = 1) :
    qPoly Q z0 ≤ tauFn (rhoVal z0) := by
  by_contra hcontra
  push Not at hcontra
  let ρ0 : ℝ := (5 - 2 * Real.sqrt 3) / 9
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 173 / 100 < Real.sqrt 3 := by
    have : (173 / 100 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_ub : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hρ0_lt_quarter : ρ0 < 1 / 4 := by dsimp only [ρ0]; linarith
  have hρ0_le_59 : ρ0 ≤ 5 / 9 := by dsimp only [ρ0]; linarith
  have hz_le_one : ∀ y : Fin k → ℝ, (∀ i, 0 ≤ y i) → (∑ i : Fin k, y i = 1) → ∀ i, y i ≤ 1 := by
    intro y hy hsy i
    have := Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
    linarith
  have hrho_le_one : ∀ y : Fin k → ℝ, (∀ i, 0 ≤ y i) → (∑ i : Fin k, y i = 1) → rhoVal y ≤ 1 := by
    intro y hy hsy
    have hle : ∑ i : Fin k, y i ^ 2 ≤ ∑ i : Fin k, y i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 := hz_le_one y hy hsy i
      have hi0 := hy i
      nlinarith
    unfold rhoVal
    linarith
  have hz0_rho_lt : rhoVal z0 < ρ0 := by
    by_contra hge
    push Not at hge
    have h1 := sparse_qPoly_le_one_div_27 Q hQ3 hsparse z0 hz0_nn hz0_sum
    have h2 := one_div_27_le_tauFn hge (hrho_le_one z0 hz0_nn hz0_sum)
    linarith
  let g : ℝ → ℝ := fun ρ => (1 - ρ) * (1 - Real.sqrt (1 - ρ)) / 2
  let F : (Fin k → ℝ) → ℝ := fun y => qPoly Q y - g (rhoVal y)
  let K : Set (Fin k → ℝ) :=
    (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) ∩
      ({y | (∑ i : Fin k, y i) = 1} ∩ {y | rhoVal y ≤ ρ0})
  have hcomp_cube : IsCompact (Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_sum : Continuous (fun y : Fin k → ℝ => ∑ i : Fin k, y i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hcont_rho : Continuous (fun y : Fin k → ℝ => rhoVal y) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hcont_q : Continuous (fun y : Fin k → ℝ => qPoly Q y) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => continuous_apply i
  have hcont_F : Continuous F := by
    refine hcont_q.sub ?_
    exact ((continuous_const.sub hcont_rho).mul
      (continuous_const.sub (continuous_const.sub hcont_rho).sqrt)).div_const 2
  have hK_comp : IsCompact K :=
    hcomp_cube.inter_right ((isClosed_eq hcont_sum continuous_const).inter
      (isClosed_le hcont_rho continuous_const))
  have hz0_K : z0 ∈ K := by
    refine ⟨fun i _ => ⟨hz0_nn i, hz_le_one z0 hz0_nn hz0_sum i⟩, hz0_sum, le_of_lt hz0_rho_lt⟩
  obtain ⟨z, hzK, hzmax⟩ := hK_comp.exists_isMaxOn ⟨z0, hz0_K⟩ hcont_F.continuousOn
  have hz_nn : ∀ i, 0 ≤ z i := fun i => (hzK.1 i (Set.mem_univ i)).1
  have hz_sum : ∑ i : Fin k, z i = 1 := hzK.2.1
  have hz_rho_le : rhoVal z ≤ ρ0 := hzK.2.2
  have hFz0_pos : 0 < F z0 := by
    have htau : tauFn (rhoVal z0) = g (rhoVal z0) := by
      rw [tauFn, if_pos (le_trans (le_of_lt hz0_rho_lt) hρ0_le_59)]
    dsimp only [F]
    linarith
  have hFz_pos : 0 < F z := lt_of_lt_of_le hFz0_pos (isMaxOn_iff.mp hzmax z0 hz0_K)
  have hz_rho_lt : rhoVal z < ρ0 := by
    refine lt_of_le_of_ne hz_rho_le fun heq => ?_
    have hq_ub := sparse_qPoly_le_one_div_27 Q hQ3 hsparse z hz_nn hz_sum
    have htau_ρ0 : tauFn ρ0 = g ρ0 := by rw [tauFn, if_pos hρ0_le_59]
    have hg_lb := one_div_27_le_tauFn (le_refl ρ0) (by linarith)
    rw [htau_ρ0] at hg_lb
    dsimp only [F] at hFz_pos
    rw [heq] at hFz_pos
    linarith
  let S : Finset (Fin k) := Finset.univ.filter (fun i => 0 < z i)
  have hzS : ∀ i, i ∉ S → z i = 0 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    linarith [hz_nn i]
  have hsumS : ∑ i ∈ S, z i = 1 := by
    rw [← hz_sum]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzS i hi
  have hrhoS : ∑ i ∈ S, z i ^ 2 = rhoVal z := by
    unfold rhoVal
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hzS i hi]
  have hcs_S : (∑ i ∈ S, (1 : ℝ) * z i) ^ 2 ≤
      (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, z i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => 1) z
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsumS, hrhoS] at hcs_S
  have hrho_pos : 0 < rhoVal z := by
    by_contra hnp
    push Not at hnp
    have hnn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have : (S.card : ℝ) * rhoVal z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnn hnp
    linarith
  have hN_ge5 : 5 ≤ S.card := by
    have hgt4 : (4 : ℝ) < (S.card : ℝ) := by nlinarith [hcs_S, hz_rho_lt, hρ0_lt_quarter, hrho_pos]
    have hgt4_nat : 4 < S.card := by exact_mod_cast hgt4
    omega
  set s : ℝ := Real.sqrt (1 - rhoVal z)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 - rhoVal z := Real.sq_sqrt (by linarith)
  have hs_lt_one : s < 1 := by nlinarith
  have hs_gt : (1 + Real.sqrt 3) / 3 < s := by
    have h1 : ((1 + Real.sqrt 3) / 3) ^ 2 < s ^ 2 := by
      rw [hsq]
      dsimp only [ρ0] at hz_rho_lt
      nlinarith [hsq3]
    nlinarith
  have hs_gt_91 : 91 / 100 < s := by linarith
  set B : ℝ := (3 * s - 2) / 4
  have hkkt_eq : ∀ u ∈ S, ∀ v ∈ S,
      linkVal Q z u - 2 * B * z u = linkVal Q z v - 2 * B * z v := by
    refine fun u huS v hvS => maximizer_kkt_eq Q z hz_nn hz_sum ρ0 (by linarith) hz_rho_lt
      B rfl ?_ u v (Finset.mem_filter.mp huS).2 (Finset.mem_filter.mp hvS).2
    intro y hy_nn hy_sum hy_rho
    have hy_K : y ∈ K :=
      ⟨fun i _ => ⟨hy_nn i, hz_le_one y hy_nn hy_sum i⟩, hy_sum, hy_rho⟩
    exact isMaxOn_iff.mp hzmax y hy_K
  have heuler := euler_linkVal Q hQ3 z
  have heulerS : ∑ v ∈ S, z v * linkVal Q z v = 3 * qPoly Q z := by
    rw [← heuler]
    exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by simp [hzS v hv]
  set A : ℝ := (1 - s) * (2 - s) / 2
  have hA_eq : A = 3 * g (rhoVal z) - 2 * B * rhoVal z := by
    have hg_z : g (rhoVal z) = s ^ 2 * (1 - s) / 2 := by
      change (1 - rhoVal z) * (1 - s) / 2 = s ^ 2 * (1 - s) / 2
      rw [hsq]
    rw [hg_z]
    have hid : A - (3 * (s ^ 2 * (1 - s) / 2) - 2 * B * (1 - s ^ 2)) = 0 := by
      dsimp only [A, B]
      ring
    have hrho_eq : rhoVal z = 1 - s ^ 2 := by linarith [hsq]
    rw [hrho_eq]
    linarith [hid]
  have hdu_gt : ∀ u ∈ S, A + 2 * B * z u < linkVal Q z u := by
    intro u huS
    have hsum_v : ∑ v ∈ S, z v * (linkVal Q z u - 2 * B * z u) =
        ∑ v ∈ S, z v * (linkVal Q z v - 2 * B * z v) := by
      refine Finset.sum_congr rfl fun v hvS => by rw [hkkt_eq u huS v hvS]
    rw [← Finset.sum_mul, hsumS, one_mul] at hsum_v
    have hR : ∑ v ∈ S, z v * (linkVal Q z v - 2 * B * z v) =
        3 * qPoly Q z - 2 * B * rhoVal z := by
      have : ∀ v ∈ S, z v * (linkVal Q z v - 2 * B * z v) =
          z v * linkVal Q z v - 2 * B * z v ^ 2 := fun v _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, heulerS, ← Finset.mul_sum, hrhoS]
    rw [hR] at hsum_v
    dsimp only [F] at hFz_pos
    linarith [hsum_v, hA_eq, hFz_pos]
  have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_du_gt : (S.card : ℝ) * A + 2 * B < ∑ u ∈ S, linkVal Q z u := by
    have hlt := Finset.sum_lt_sum_of_nonempty hneS fun u huS => hdu_gt u huS
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsumS, mul_one] at hlt
    exact hlt
  exact offDiag_cs_contradiction Q hQ3 hsparse hcodeg S z hzS hN_ge5 s hsq hs_lt_one hs_gt_91
    hsum_du_gt

theorem cone_poly_le_four_ninths {k : ℕ}
    (Q : Finset (Finset (Fin k)))
    (hQ3 : ∀ e ∈ Q, e.card = 3)
    (hsparse : ∀ S : Finset (Fin k), 2 ≤ S.card → (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2)
    (hcodeg : ∀ u v : Fin k, u ≠ v → (Q.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (z : Fin k → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hsum : ∑ i : Fin k, z i = 1) :
    3 * (1 - b) * b ^ 2 * (1 - rhoVal z) + 6 * b ^ 3 * qPoly Q z ≤ 4 / 9 := by
  have hρ0 : 0 ≤ rhoVal z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hρ1 : rhoVal z ≤ 1 := by
    have hle : ∑ i : Fin k, z i ^ 2 ≤ ∑ i : Fin k, z i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 := Finset.single_le_sum (fun j _ => hz0 j) (Finset.mem_univ i)
      have hi0 := hz0 i
      nlinarith
    unfold rhoVal
    linarith
  exact cone_threshold_le_four_ninths hb0 hb1 hρ0 hρ1
    (qPoly_le_tauFn Q hQ3 hsparse hcodeg z hz0 hsum)

/-! ## Pillar 4: Exact Hypergraph Blowup Edge-Count Formula -/

lemma blowup_edges_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset (Finset β)) (hG3 : ∀ f ∈ G, f.card = 3)
    (A : Finset α) (π : α → β) :
    ((A.powersetCard 3).filter (fun e => e.image π ∈ G)).card =
      ∑ f ∈ G, ∏ v ∈ f, (A.filter (fun x => π x = v)).card := by
  let fib : Finset β → Finset (Finset α) :=
    fun f => (A.powersetCard 3).filter (fun e => e.image π = f)
  have hdisj : (G : Set (Finset β)).PairwiseDisjoint fib := by
    intro f1 _ f2 _ hne
    change Disjoint (fib f1) (fib f2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_filter] at he1 he2
    exact hne (he1.2.symm.trans he2.2)
  have hbi : (A.powersetCard 3).filter (fun e => e.image π ∈ G) = G.biUnion fib := by
    ext e
    simp only [fib, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨heA, heG⟩ => ⟨e.image π, heG, heA, rfl⟩,
      fun ⟨f, hfG, heA, heq⟩ => ⟨heA, heq ▸ hfG⟩⟩
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨v1, v2, v3, hv12, hv13, hv23, rfl⟩ := Finset.card_eq_three.mp (hG3 f hf)
  let A1 := A.filter (fun x => π x = v1)
  let A2 := A.filter (fun x => π x = v2)
  let A3 := A.filter (fun x => π x = v3)
  have hprod : (∏ v ∈ ({v1, v2, v3} : Finset β), (A.filter (fun x => π x = v)).card) =
      (A1 ×ˢ (A2 ×ˢ A3)).card := by
    simp [A1, A2, A3, hv12, hv13, hv23, Finset.card_product]
  rw [hprod]
  symm
  refine Finset.card_bij (fun p _ => ({p.1, p.2.1, p.2.2} : Finset α)) ?_ ?_ ?_
  · intro p hp
    simp only [A1, A2, A3, Finset.mem_product, Finset.mem_filter] at hp
    simp only [fib, Finset.mem_filter, Finset.mem_powersetCard]
    have hx12 : p.1 ≠ p.2.1 := fun h => hv12 (by rw [← hp.1.2, ← hp.2.1.2, h])
    have hx13 : p.1 ≠ p.2.2 := fun h => hv13 (by rw [← hp.1.2, ← hp.2.2.2, h])
    have hx23 : p.2.1 ≠ p.2.2 := fun h => hv23 (by rw [← hp.2.1.2, ← hp.2.2.2, h])
    refine ⟨⟨?_, by simp [hx12, hx13, hx23]⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp.1.1
      · exact hp.2.1.1
      · exact hp.2.2.1
    · ext w
      simp [hp.1.2, hp.2.1.2, hp.2.2.2]
  · intro p1 hp1 p2 hp2 heq
    simp only [A1, A2, A3, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    have h1 : p1.1 = p2.1 := by
      have hm : p1.1 ∈ ({p2.1, p2.2.1, p2.2.2} : Finset α) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact h
      · exact False.elim (hv12 (by rw [← hp1.1.2, ← hp2.2.1.2, h]))
      · exact False.elim (hv13 (by rw [← hp1.1.2, ← hp2.2.2.2, h]))
    have h2 : p1.2.1 = p2.2.1 := by
      have hm : p1.2.1 ∈ ({p2.1, p2.2.1, p2.2.2} : Finset α) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact False.elim (hv12 (by rw [← hp2.1.2, ← hp1.2.1.2, h]))
      · exact h
      · exact False.elim (hv23 (by rw [← hp1.2.1.2, ← hp2.2.2.2, h]))
    have h3 : p1.2.2 = p2.2.2 := by
      have hm : p1.2.2 ∈ ({p2.1, p2.2.1, p2.2.2} : Finset α) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact False.elim (hv13 (by rw [← hp2.1.2, ← hp1.2.2.2, h]))
      · exact False.elim (hv23 (by rw [← hp2.2.1.2, ← hp1.2.2.2, h]))
      · exact h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro e he
    simp only [fib, Finset.mem_filter, Finset.mem_powersetCard] at he
    have hm1 : v1 ∈ e.image π := by rw [he.2]; simp
    have hm2 : v2 ∈ e.image π := by rw [he.2]; simp
    have hm3 : v3 ∈ e.image π := by rw [he.2]; simp
    obtain ⟨x1, hx1, hπ1⟩ := Finset.mem_image.mp hm1
    obtain ⟨x2, hx2, hπ2⟩ := Finset.mem_image.mp hm2
    obtain ⟨x3, hx3, hπ3⟩ := Finset.mem_image.mp hm3
    have hx12 : x1 ≠ x2 := fun h => hv12 (by rw [← hπ1, ← hπ2, h])
    have hx13 : x1 ≠ x3 := fun h => hv13 (by rw [← hπ1, ← hπ3, h])
    have hx23 : x2 ≠ x3 := fun h => hv23 (by rw [← hπ2, ← hπ3, h])
    refine ⟨(x1, (x2, x3)), ?_, ?_⟩
    · simp only [A1, A2, A3, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨he.1.1 hx1, hπ1⟩, ⟨he.1.1 hx2, hπ2⟩, ⟨he.1.1 hx3, hπ3⟩⟩
    · refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · simp [he.1.2, hx12, hx13, hx23]

/-! ## Pillar 5: High-Cogirth STS Pair to `¬ IsJump (4/9)` (Theorem 1.1 of `arXiv:2605.13567`) -/

lemma sts_six_mul_card {t : ℕ} (ht : 1 ≤ t)
    (S1 : Finset (Finset (Fin t)))
    (h3 : ∀ e ∈ S1, e.card = 3)
    (hpair : ∀ u v : Fin t, u ≠ v → (S1.filter (fun e => u ∈ e ∧ v ∈ e)).card = 1) :
    6 * S1.card = t * (t - 1) := by
  let off := (Finset.univ : Finset (Fin t)).offDiag
  have hsum1 : ∑ p ∈ off, (S1.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card = t * (t - 1) := by
    have h1 : ∀ p ∈ off, (S1.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card = 1 :=
      fun p hp => hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    simpa using this
  have hsum2 : ∑ p ∈ off, (S1.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card = 6 * S1.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h6 : ∀ e ∈ S1, (∑ p ∈ off, if p.1 ∈ e ∧ p.2 ∈ e then 1 else 0) = 6 := by
      intro e he
      rw [← Finset.card_filter]
      have hf : off.filter (fun p => p.1 ∈ e ∧ p.2 ∈ e) = e.offDiag := by
        ext p
        simp only [off, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
        tauto
      rw [hf, Finset.offDiag_card, h3 e he]
    rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma h1_gives_local_sparse_code (h1 : H1) (M : ℕ) :
    ∃ t : ℕ, 5 ≤ t ∧ ∃ Sint : Finset (Finset (Fin t)),
      (∀ e ∈ Sint, e.card = 3) ∧
      3 * Sint.card = t * (t - 1) ∧
      (∀ u v : Fin t, u ≠ v → (Sint.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2) ∧
      (∀ U : Finset (Fin t), 2 ≤ U.card → U.card ≤ M →
        (Sint.filter (fun e => e ⊆ U)).card ≤ U.card - 2) := by
  let g : ℕ := M.choose 3 + 3
  obtain ⟨t, ht5, S1, S2, hdisj, hS1_3, hS1_p, hS2_3, hS2_p, hcog⟩ := h1 g (by omega)
  let Sint := S1 ∪ S2
  refine ⟨t, ht5, Sint, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · exact hS1_3 e he1
    · exact hS2_3 e he2
  · have hc1 := sts_six_mul_card (by omega) S1 hS1_3 hS1_p
    have hc2 := sts_six_mul_card (by omega) S2 hS2_3 hS2_p
    have hc := Finset.card_union_of_disjoint hdisj
    dsimp only [Sint]
    omega
  · intro u v huv
    have hsub : Sint.filter (fun e => u ∈ e ∧ v ∈ e) =
        S1.filter (fun e => u ∈ e ∧ v ∈ e) ∪ S2.filter (fun e => u ∈ e ∧ v ∈ e) :=
      Finset.filter_union _ _ _
    rw [hsub]
    calc
      (S1.filter (fun e => u ∈ e ∧ v ∈ e) ∪ S2.filter (fun e => u ∈ e ∧ v ∈ e)).card
          ≤ (S1.filter (fun e => u ∈ e ∧ v ∈ e)).card +
            (S2.filter (fun e => u ∈ e ∧ v ∈ e)).card := Finset.card_union_le _ _
      _ = 1 + 1 := by rw [hS1_p u v huv, hS2_p u v huv]
  · intro U hU2 hUM
    set F := Sint.filter (fun e => e ⊆ U)
    by_cases hF2 : F.card < 2
    · by_cases hF0 : F.card = 0
      · omega
      · have hF1 : F.card = 1 := by omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hF1
        have he : e ∈ F := he_eq ▸ Finset.mem_singleton_self e
        rw [Finset.mem_filter] at he
        have he3 : e.card = 3 := by
          rcases Finset.mem_union.mp he.1 with he1 | he2
          · exact hS1_3 e he1
          · exact hS2_3 e he2
        have hU3 : 3 ≤ U.card := he3 ▸ Finset.card_le_card he.2
        omega
    · push Not at hF2
      have hF_sub_pow : F ⊆ U.powersetCard 3 := by
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.mem_powersetCard]
        refine ⟨he.2, ?_⟩
        rcases Finset.mem_union.mp he.1 with he1 | he2
        · exact hS1_3 e he1
        · exact hS2_3 e he2
      have hF_lt_g : F.card < g := by
        have hle1 : F.card ≤ U.card.choose 3 :=
          (Finset.card_le_card hF_sub_pow).trans (le_of_eq (Finset.card_powersetCard 3 U))
        have hle2 : U.card.choose 3 ≤ M.choose 3 := Nat.choose_le_choose 3 hUM
        dsimp only [g]
        omega
      have hspan := hcog F (Finset.filter_subset _ _) hF2 hF_lt_g
      have hbi_sub : F.biUnion id ⊆ U := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨e, heF, hxe⟩ := hx
        exact (Finset.mem_filter.mp heF).2 hxe
      have hbi_le := Finset.card_le_card hbi_sub
      omega

lemma card_nat_interval_fin {n L len : ℕ} (hbound : L + len ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => L ≤ x.val ∧ x.val < L + len)).card = len := by
  have hlen : (Finset.univ : Finset (Fin len)).card = len := by simp
  rw [← hlen]
  symm
  refine Finset.card_bij (fun (i : Fin len) _ => (⟨L + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i1 _ i2 _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x.val - L, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only; omega)

private lemma sum_cone_model_prod {t : ℕ}
    (Sint : Finset (Finset (Fin t))) (hS3 : ∀ e ∈ Sint, e.card = 3)
    (m : Fin (t + 1) → ℕ) :
    let upper := ((Finset.univ : Finset (Fin t)).offDiag).filter (fun p => p.1.val < p.2.val)
    let coneEdges : Finset (Finset (Fin (t + 1))) :=
      upper.image (fun p => ({0, p.1.succ, p.2.succ} : Finset (Fin (t + 1))))
    let baseEdges : Finset (Finset (Fin (t + 1))) :=
      Sint.image (fun f => f.image Fin.succ)
    (∀ g ∈ coneEdges ∪ baseEdges, g.card = 3) ∧
      ((∑ g ∈ coneEdges ∪ baseEdges, ∏ v ∈ g, m v : ℕ) : ℝ) =
        (m 0 : ℝ) * (((∑ b : Fin t, (m b.succ : ℝ)) ^ 2 - ∑ b : Fin t, (m b.succ : ℝ) ^ 2) / 2) +
          ∑ f ∈ Sint, ∏ b ∈ f, (m b.succ : ℝ) := by
  intro upper coneEdges baseEdges
  have hG3 : ∀ g ∈ coneEdges ∪ baseEdges, g.card = 3 := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgc | hgb
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgc
      rw [Finset.mem_filter, Finset.mem_offDiag] at hp
      have h01 : (0 : Fin (t + 1)) ≠ p.1.succ := (Fin.succ_ne_zero _).symm
      have h02 : (0 : Fin (t + 1)) ≠ p.2.succ := (Fin.succ_ne_zero _).symm
      have h12 : p.1.succ ≠ p.2.succ := fun h => hp.1.2.2 (Fin.succ_inj.mp h)
      simp [h01, h02, h12]
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hgb
      rw [Finset.card_image_of_injective f (Fin.succ_injective t)]
      exact hS3 f hf
  refine ⟨hG3, ?_⟩
  have hdisj : Disjoint coneEdges baseEdges := by
    rw [Finset.disjoint_left]
    intro g hgc hgb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hgc
    obtain ⟨f, _, heq⟩ := Finset.mem_image.mp hgb
    have h0 : (0 : Fin (t + 1)) ∈ f.image Fin.succ := by rw [heq]; simp
    obtain ⟨b, _, hb0⟩ := Finset.mem_image.mp h0
    exact Fin.succ_ne_zero b hb0
  rw [Finset.sum_union hdisj, Nat.cast_add]
  have hbase_inj : Set.InjOn (fun f : Finset (Fin t) => f.image Fin.succ) Sint := by
    intro f1 _ f2 _ heq
    ext b
    have := congrArg (b.succ ∈ ·) heq
    simpa [Fin.succ_inj] using this
  have hbase_sum : ((∑ g ∈ baseEdges, ∏ v ∈ g, m v : ℕ) : ℝ) =
      ∑ f ∈ Sint, ∏ b ∈ f, (m b.succ : ℝ) := by
    dsimp only [baseEdges]
    rw [Finset.sum_image hbase_inj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_image (fun x _ y _ h => Fin.succ_injective t h), Nat.cast_prod]
  have hcone_inj : Set.InjOn
      (fun p : Fin t × Fin t => ({0, p.1.succ, p.2.succ} : Finset (Fin (t + 1)))) upper := by
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp1 hp2
    change ({0, p1.1.succ, p1.2.succ} : Finset (Fin (t + 1))) = {0, p2.1.succ, p2.2.succ} at heq
    have hm1 : p1.1.succ ∈ ({0, p2.1.succ, p2.2.succ} : Finset (Fin (t + 1))) := by
      rw [← heq]; simp
    have hm2 : p1.2.succ ∈ ({0, p2.1.succ, p2.2.succ} : Finset (Fin (t + 1))) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.succ_ne_zero, false_or,
      Fin.succ_inj] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · exact Prod.ext h1 h2
    · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  have hcone_sum : ((∑ g ∈ coneEdges, ∏ v ∈ g, m v : ℕ) : ℝ) =
      (m 0 : ℝ) * ∑ p ∈ upper, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) := by
    dsimp only [coneEdges]
    rw [Finset.sum_image hcone_inj, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_offDiag] at hp
    have h01 : (0 : Fin (t + 1)) ≠ p.1.succ := (Fin.succ_ne_zero _).symm
    have h02 : (0 : Fin (t + 1)) ≠ p.2.succ := (Fin.succ_ne_zero _).symm
    have h12 : p.1.succ ≠ p.2.succ := fun h => hp.1.2.2 (Fin.succ_inj.mp h)
    simp [h01, h02, h12]
  have hupper_two : 2 * ∑ p ∈ upper, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) =
      (∑ b : Fin t, (m b.succ : ℝ)) ^ 2 - ∑ b : Fin t, (m b.succ : ℝ) ^ 2 := by
    let lower := ((Finset.univ : Finset (Fin t)).offDiag).filter (fun p => p.2.val < p.1.val)
    have hd_ul : Disjoint upper lower := by
      rw [Finset.disjoint_left]
      intro p hpu hpl
      rw [Finset.mem_filter] at hpu hpl
      omega
    have hun_ul : upper ∪ lower = (Finset.univ : Finset (Fin t)).offDiag := by
      ext p
      simp only [upper, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
      · intro hne
        have hv : p.1.val ≠ p.2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact Or.inl ⟨hne, hlt⟩
        · exact Or.inr ⟨hne, hgt⟩
    have hswap : ∑ p ∈ lower, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) =
        ∑ p ∈ upper, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [lower, upper, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
          true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro q hq
        simp only [lower, upper, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
          true_and] at hq ⊢
        exact ⟨(q.2, q.1), ⟨hq.1.symm, hq.2⟩, rfl⟩
      · intro p _
        ring
    have hoff_split : ∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag,
        (m p.1.succ : ℝ) * (m p.2.succ : ℝ) =
        2 * ∑ p ∈ upper, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) := by
      rw [← hun_ul, Finset.sum_union hd_ul, hswap]
      ring
    have hprod_all : (∑ b : Fin t, (m b.succ : ℝ)) ^ 2 =
        (∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag, (m p.1.succ : ℝ) * (m p.2.succ : ℝ)) +
        ∑ b : Fin t, (m b.succ : ℝ) ^ 2 := by
      have hsq1 : (∑ b : Fin t, (m b.succ : ℝ)) ^ 2 =
          ∑ p ∈ (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)),
            (m p.1.succ : ℝ) * (m p.2.succ : ℝ) := by
        have hpr := (Finset.sum_product' (Finset.univ : Finset (Fin t))
          (Finset.univ : Finset (Fin t)) (fun a b => (m a.succ : ℝ) * (m b.succ : ℝ))).symm
        rw [sq, Finset.sum_mul_sum, ← hpr]
      rw [hsq1]
      let diag := (Finset.univ : Finset (Fin t)).image (fun b => (b, b))
      have hd_od : Disjoint (Finset.univ : Finset (Fin t)).offDiag diag := by
        rw [Finset.disjoint_left]
        intro p hpo hpd
        rw [Finset.mem_offDiag] at hpo
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hpd
        exact hpo.2.2 rfl
      have hun_od : (Finset.univ : Finset (Fin t)).offDiag ∪ diag =
          (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) := by
        ext p
        simp only [diag, Finset.mem_union, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ,
          Finset.mem_product, true_and]
        rcases eq_or_ne p.1 p.2 with heq | hne
        · exact iff_of_true (Or.inr ⟨p.2, Prod.ext heq.symm rfl⟩) trivial
        · simp [hne]
      rw [← hun_od, Finset.sum_union hd_od]
      congr 1
      dsimp only [diag]
      rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.injEq x x y y ▸ h).1)]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  rw [hcone_sum, hbase_sum]
  have hdiv : ∑ p ∈ upper, (m p.1.succ : ℝ) * (m p.2.succ : ℝ) =
      ((∑ b : Fin t, (m b.succ : ℝ)) ^ 2 - ∑ b : Fin t, (m b.succ : ℝ) ^ 2) / 2 := by
    linarith
  rw [hdiv]

private lemma local_cone_blowup_ub {t M : ℕ} (hM1 : 1 ≤ M)
    (Sint : Finset (Finset (Fin t)))
    (hS3 : ∀ e ∈ Sint, e.card = 3)
    (hScodeg : ∀ u v : Fin t, u ≠ v → (Sint.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2)
    (hSsparse : ∀ U : Finset (Fin t), 2 ≤ U.card → U.card ≤ M →
      (Sint.filter (fun e => e ⊆ U)).card ≤ U.card - 2)
    (mW : Fin (t + 1) → ℕ)
    (hmW_sum : ∑ v : Fin (t + 1), mW v = M) :
    (mW 0 : ℝ) * (((∑ b : Fin t, (mW b.succ : ℝ)) ^ 2 - ∑ b : Fin t, (mW b.succ : ℝ) ^ 2) / 2) +
      ∑ f ∈ Sint, ∏ b ∈ f, (mW b.succ : ℝ) ≤ (4 / 9 : ℝ) * (M : ℝ) ^ 3 / 6 := by
  set B_nat : ℕ := ∑ b : Fin t, mW b.succ
  have hm0_add : mW 0 + B_nat = M := by
    rw [← hmW_sum, Fin.sum_univ_succ]
  by_cases hB0 : B_nat = 0
  · have hmb0 : ∀ b : Fin t, mW b.succ = 0 := by
      intro b
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (mW i.succ)) (Finset.mem_univ b)
      omega
    have hs1 : (∑ b : Fin t, (mW b.succ : ℝ)) = 0 := by simp [hmb0]
    have hs2 : (∑ b : Fin t, (mW b.succ : ℝ) ^ 2) = 0 := by simp [hmb0]
    have hs3 : (∑ f ∈ Sint, ∏ b ∈ f, (mW b.succ : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      obtain ⟨b, hbf⟩ := Finset.card_pos.mp (by rw [hS3 f hf]; omega)
      exact Finset.prod_eq_zero hbf (by simp [hmb0 b])
    rw [hs1, hs2, hs3]
    have h0_eq : (mW 0 : ℝ) * ((0 ^ 2 - 0) / 2) + 0 = 0 := by ring
    rw [h0_eq]
    positivity
  · have hB_pos_nat : 1 ≤ B_nat := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hB_pos : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hB_pos_nat
    let b_wt : ℝ := (B_nat : ℝ) / (M : ℝ)
    have hb0 : 0 ≤ b_wt := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hb1 : b_wt ≤ 1 := by
      dsimp only [b_wt]
      rw [div_le_one hM_pos]
      have : B_nat ≤ M := by omega
      exact_mod_cast this
    have h1_sub_b : 1 - b_wt = (mW 0 : ℝ) / (M : ℝ) := by
      dsimp only [b_wt]
      have hMR : (mW 0 : ℝ) + (B_nat : ℝ) = (M : ℝ) := by exact_mod_cast hm0_add
      field_simp
      linarith
    let z : Fin t → ℝ := fun b => (mW b.succ : ℝ) / (B_nat : ℝ)
    have hz0 : ∀ b, 0 ≤ z b := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hz_sum : ∑ b : Fin t, z b = 1 := by
      dsimp only [z]
      rw [← Finset.sum_div]
      have hBR : ∑ b : Fin t, (mW b.succ : ℝ) = (B_nat : ℝ) := by
        dsimp only [B_nat]
        push_cast
        rfl
      rw [hBR, div_self (ne_of_gt hB_pos)]
    let U : Finset (Fin t) := Finset.univ.filter (fun b => 1 ≤ mW b.succ)
    have hzU : ∀ b, b ∉ U → z b = 0 := by
      intro b hbU
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        Nat.lt_one_iff] at hbU
      dsimp only [z]
      simp [hbU]
    have hU_le_M : U.card ≤ M := by
      have h1' : U.card = ∑ _b ∈ U, 1 := by simp
      have h2' : ∑ _b ∈ U, 1 ≤ ∑ b ∈ U, mW b.succ :=
        Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      have h3' : ∑ b ∈ U, mW b.succ ≤ ∑ b : Fin t, mW b.succ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ U)
      dsimp only [B_nat] at hm0_add
      omega
    let QU : Finset (Finset (Fin t)) := Sint.filter (fun e => e ⊆ U)
    have hQU3 : ∀ e ∈ QU, e.card = 3 := fun e he => hS3 e (Finset.mem_filter.mp he).1
    have hQU_codeg : ∀ u v : Fin t, u ≠ v →
        (QU.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 2 := by
      intro u v huv
      have hsub : QU.filter (fun e => u ∈ e ∧ v ∈ e) ⊆
          Sint.filter (fun e => u ∈ e ∧ v ∈ e) := by
        intro e he
        simp only [QU, Finset.mem_filter] at he ⊢
        exact ⟨he.1.1, he.2⟩
      exact (Finset.card_le_card hsub).trans (hScodeg u v huv)
    have hQU_sparse : ∀ S' : Finset (Fin t), 2 ≤ S'.card →
        (QU.filter (fun e => e ⊆ S')).card ≤ S'.card - 2 := by
      intro S' hS'2
      have hfilt : QU.filter (fun e => e ⊆ S') = Sint.filter (fun e => e ⊆ U ∩ S') := by
        ext e
        simp only [QU, Finset.mem_filter, Finset.subset_inter_iff]
        tauto
      rw [hfilt]
      by_cases hUS2 : (U ∩ S').card < 2
      · have h0_card : (Sint.filter (fun e => e ⊆ U ∩ S')).card = 0 := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          rw [Finset.mem_filter] at he
          have hc3 := hS3 e he.1
          have hle := Finset.card_le_card he.2
          omega
        omega
      · push Not at hUS2
        have hUS_M : (U ∩ S').card ≤ M :=
          (Finset.card_le_card Finset.inter_subset_left).trans hU_le_M
        have hsp := hSsparse (U ∩ S') hUS2 hUS_M
        have hUS_S' : (U ∩ S').card ≤ S'.card := Finset.card_le_card Finset.inter_subset_right
        omega
    have hcone_est := cone_poly_le_four_ninths QU hQU3 hQU_sparse hQU_codeg
      b_wt hb0 hb1 z hz0 hz_sum
    have hq_eq : qPoly QU z = qPoly Sint z := by
      have h1' := qPoly_eq_filter_subset Sint U z hzU
      have h2' : qPoly QU z = ∑ e ∈ QU, ∏ b ∈ e, z b := rfl
      dsimp only [QU] at h2' ⊢
      linarith
    have hmb_eq : ∀ b : Fin t, (mW b.succ : ℝ) = (b_wt * (M : ℝ)) * z b := by
      intro b
      dsimp only [b_wt, z]
      field_simp
    have hm0_eq : (mW 0 : ℝ) = (1 - b_wt) * (M : ℝ) := by
      rw [h1_sub_b]
      field_simp
    have hs_b1 : ∑ b : Fin t, (mW b.succ : ℝ) = b_wt * (M : ℝ) := by
      simp_rw [hmb_eq, ← Finset.mul_sum, hz_sum, mul_one]
    have hs_b2 : ∑ b : Fin t, (mW b.succ : ℝ) ^ 2 = (b_wt * (M : ℝ)) ^ 2 * rhoVal z := by
      unfold rhoVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hmb_eq b]
      ring
    have hs_b3 : ∑ f ∈ Sint, ∏ b ∈ f, (mW b.succ : ℝ) =
        (b_wt * (M : ℝ)) ^ 3 * qPoly Sint z := by
      unfold qPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfp : (∏ b ∈ f, (mW b.succ : ℝ)) = ∏ b ∈ f, ((b_wt * (M : ℝ)) * z b) :=
        Finset.prod_congr rfl fun b _ => hmb_eq b
      rw [hfp, Finset.prod_mul_distrib, Finset.prod_const, hS3 f hf]
    rw [hm0_eq, hs_b1, hs_b2, hs_b3, ← hq_eq]
    have hid_scale : (1 - b_wt) * (M : ℝ) *
        (((b_wt * (M : ℝ)) ^ 2 - (b_wt * (M : ℝ)) ^ 2 * rhoVal z) / 2) +
        (b_wt * (M : ℝ)) ^ 3 * qPoly QU z =
        ((M : ℝ) ^ 3 / 6) *
          (3 * (1 - b_wt) * b_wt ^ 2 * (1 - rhoVal z) + 6 * b_wt ^ 3 * qPoly QU z) := by ring
    rw [hid_scale]
    have hM3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 / 6 := div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (by norm_num)
    have := mul_le_mul_of_nonneg_left hcone_est hM3_nn
    linarith

set_option maxHeartbeats 400000 in
theorem h1_implies_not_isJump_four_ninths (h1 : H1) :
    ¬ OMA.S_arxiv_2605_13567.IsJump (4 / 9) := by
  rintro ⟨c, hc, hjump⟩
  let M : ℕ := max 6 (Nat.ceil (2 / c) + 3)
  have hM6 : 6 ≤ M := le_max_left _ _
  have hMc_gt : (4 / 9 : ℝ) * (M : ℝ) ^ 3 / 6 < (4 / 9 + c) * (M.choose 3 : ℝ) := by
    have hch3 := six_mul_choose_three M (by omega)
    have hch3R : (6 : ℝ) * (M.choose 3 : ℝ) = (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) := by
      have h1' : ((6 * M.choose 3 : ℕ) : ℝ) = ((M * (M - 1) * (M - 2) : ℕ) : ℝ) := by
        exact_mod_cast hch3
      push_cast [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_sub (show 2 ≤ M by omega)] at h1'
      exact h1'
    have hM_ceil : 2 / c + 3 ≤ (M : ℝ) := by
      have hm2 : Nat.ceil (2 / c) + 3 ≤ M := le_max_right _ _
      have h1' : ((Nat.ceil (2 / c) + 3 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm2
      push_cast at h1'
      have h2' := Nat.le_ceil (2 / c)
      linarith
    have hmul_c : 2 < c * ((M : ℝ) - 2) := by
      have hsub : 2 / c < (M : ℝ) - 2 := by linarith
      have := (div_lt_iff₀ hc).mp hsub
      linarith
    have hM6R : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM6
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have hgt_2M : 2 * ((M : ℝ) - 1) < c * ((M : ℝ) - 1) * ((M : ℝ) - 2) := by
      have := mul_lt_mul_of_pos_right hmul_c hM1_pos
      linarith
    have hid2 : (4 / 9 : ℝ) * (M : ℝ) ^ 3 -
        6 * ((4 / 9 + c) * (M.choose 3 : ℝ)) =
        (M : ℝ) * ((4 / 9) * (3 * (M : ℝ) - 2) - c * ((M : ℝ) - 1) * ((M : ℝ) - 2)) := by
      have h6_rhs : 6 * ((4 / 9 + c) * (M.choose 3 : ℝ)) =
          (4 / 9 + c) * (6 * (M.choose 3 : ℝ)) := by ring
      rw [h6_rhs, hch3R]
      ring
    have hneg_in : (4 / 9) * (3 * (M : ℝ) - 2) - c * ((M : ℝ) - 1) * ((M : ℝ) - 2) < 0 := by
      linarith
    have hprod_neg : (M : ℝ) * ((4 / 9) * (3 * (M : ℝ) - 2) -
        c * ((M : ℝ) - 1) * ((M : ℝ) - 2)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg_in
    linarith
  obtain ⟨t, ht5, Sint, hS3, hScard, hScodeg, hSsparse⟩ := h1_gives_local_sparse_code h1 M
  let ε : ℝ := ((t : ℝ) - 4) / (27 * (t : ℝ) ^ 2)
  have ht5R : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht5
  have hε : ε > 0 := by
    dsimp only [ε]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨n0, hn0⟩ := hjump ε hε M (by omega)
  let q : ℕ := n0 + 1
  have hq1 : 1 ≤ q := by omega
  let n : ℕ := 3 * t * q
  have h3tq : 3 * t * q = t * q + t * (2 * q) := by ring
  have hn_split : n = t * q + t * (2 * q) := h3tq
  have hn_ge : n0 ≤ n := by
    have h1q : 1 * q ≤ (3 * t) * q := Nat.mul_le_mul_right q (by omega)
    dsimp only [n]
    omega
  have hn_ge3 : 3 ≤ n := by
    calc
      3 ≤ 3 * 5 * 1 := by omega
      _ ≤ 3 * t * q := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ht5) hq1
  let π : Fin n → Fin (t + 1) := fun x =>
    if h : x.val < t * q then 0
    else Fin.succ ⟨(x.val - t * q) / (2 * q), by
      have hx_lt : x.val < n := x.isLt
      have hsub_lt : x.val - t * q < t * (2 * q) := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)⟩
  let upper := ((Finset.univ : Finset (Fin t)).offDiag).filter (fun p => p.1.val < p.2.val)
  let coneEdges : Finset (Finset (Fin (t + 1))) :=
    upper.image (fun p => ({0, p.1.succ, p.2.succ} : Finset (Fin (t + 1))))
  let baseEdges : Finset (Finset (Fin (t + 1))) :=
    Sint.image (fun f => f.image Fin.succ)
  let G_model : Finset (Finset (Fin (t + 1))) := coneEdges ∪ baseEdges
  have hG3 : ∀ g ∈ G_model, g.card = 3 := (sum_cone_model_prod Sint hS3 (fun _ => 0)).1
  let E : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e => e.image π ∈ G_model)
  have hE3 : ∀ e ∈ E, e.card = 3 := fun e he =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hm_univ_0 : ((Finset.univ : Finset (Fin n)).filter (fun x => π x = 0)).card = t * q := by
    have hf : (Finset.univ : Finset (Fin n)).filter (fun x => π x = 0) =
        (Finset.univ : Finset (Fin n)).filter (fun x => 0 ≤ x.val ∧ x.val < 0 + t * q) := by
      ext x
      simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, zero_le, zero_add]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    rw [hf]
    exact card_nat_interval_fin (by omega)
  have hm_univ_b : ∀ b : Fin t,
      ((Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ)).card = 2 * q := by
    intro b
    have hf : (Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ) =
        (Finset.univ : Finset (Fin n)).filter
          (fun x => (t * q + b.val * (2 * q)) ≤ x.val ∧
            x.val < (t * q + b.val * (2 * q)) + 2 * q) := by
      ext x
      simp only [π, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hx
      · simp only [(Fin.succ_ne_zero b).symm, false_iff]
        omega
      · simp only [Fin.succ_inj]
        rw [Fin.ext_iff]
        dsimp only
        have hx_ge : t * q ≤ x.val := by omega
        constructor
        · intro hdiv
          have h1' : b.val * (2 * q) ≤ x.val - t * q := by
            rw [← hdiv]
            exact Nat.div_mul_le_self _ _
          have h2' : x.val - t * q < (b.val + 1) * (2 * q) := by
            rw [← hdiv]
            exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
          have hexp : (b.val + 1) * (2 * q) = b.val * (2 * q) + 2 * q := by ring
          omega
        · rintro ⟨hlo, hhi⟩
          have hsub_lo : b.val * (2 * q) ≤ x.val - t * q := by omega
          have hsub_hi : x.val - t * q < (b.val + 1) * (2 * q) := by
            have hexp : (b.val + 1) * (2 * q) = b.val * (2 * q) + 2 * q := by ring
            omega
          have hd1 : b.val ≤ (x.val - t * q) / (2 * q) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr hsub_lo
          have hd2 : (x.val - t * q) / (2 * q) < b.val + 1 :=
            (Nat.div_lt_iff_lt_mul (by omega)).mpr hsub_hi
          omega
    rw [hf]
    refine card_nat_interval_fin ?_
    have hb_lt : b.val + 1 ≤ t := b.isLt
    have hmul_le : (b.val + 1) * (2 * q) ≤ t * (2 * q) := Nat.mul_le_mul_right (2 * q) hb_lt
    linarith [hn_split, hmul_le, (show b.val * (2 * q) + 2 * q = (b.val + 1) * (2 * q) by ring)]
  have hE_card_ge : (E.card : ℝ) ≥ (4 / 9 + ε) * (n.choose 3 : ℝ) := by
    have hblow := blowup_edges_card G_model hG3 (Finset.univ : Finset (Fin n)) π
    have hmod := (sum_cone_model_prod Sint hS3
      (fun v => ((Finset.univ : Finset (Fin n)).filter (fun x => π x = v)).card)).2
    have hE_eq : (E.card : ℝ) =
        (2 * (t : ℝ) ^ 3 + (2 / 3 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3 := by
      dsimp only [E, G_model] at hblow ⊢
      rw [hblow, hmod, hm_univ_0]
      have hsb1 : (∑ b : Fin t,
          ((((Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ)).card : ℕ) : ℝ)) =
          (t : ℝ) * (2 * (q : ℝ)) := by
        simp [hm_univ_b]
      have hsb2 : (∑ b : Fin t,
          ((((Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ)).card : ℕ) : ℝ) ^ 2) =
          (t : ℝ) * (2 * (q : ℝ)) ^ 2 := by
        simp [hm_univ_b]
      have hsb3 : (∑ f ∈ Sint, ∏ b ∈ f,
          ((((Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ)).card : ℕ) : ℝ)) =
          (Sint.card : ℝ) * (2 * (q : ℝ)) ^ 3 := by
        have hfp : ∀ f ∈ Sint, (∏ b ∈ f,
            ((((Finset.univ : Finset (Fin n)).filter (fun x => π x = b.succ)).card : ℕ) : ℝ)) =
            (2 * (q : ℝ)) ^ 3 := by
          intro f hf
          simp [hm_univ_b, Finset.prod_const, hS3 f hf]
        rw [Finset.sum_congr rfl hfp, Finset.sum_const, nsmul_eq_mul]
      rw [hsb1, hsb2, hsb3]
      have hScardR : 3 * (Sint.card : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
        have hc' : ((3 * Sint.card : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
          exact_mod_cast hScard
        push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at hc'
        exact hc'
      push_cast
      have hlin : 3 * ((t : ℝ) * (q : ℝ) * (((t : ℝ) * (2 * (q : ℝ))) ^ 2 -
          (t : ℝ) * (2 * (q : ℝ)) ^ 2) / 2 + (Sint.card : ℝ) * (2 * (q : ℝ)) ^ 3) =
          3 * ((2 * (t : ℝ) ^ 3 + (2 / 3 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3) := by
        calc
          3 * ((t : ℝ) * (q : ℝ) * (((t : ℝ) * (2 * (q : ℝ))) ^ 2 -
              (t : ℝ) * (2 * (q : ℝ)) ^ 2) / 2 + (Sint.card : ℝ) * (2 * (q : ℝ)) ^ 3)
              = 6 * (t : ℝ) ^ 2 * ((t : ℝ) - 1) * (q : ℝ) ^ 3 +
                (3 * (Sint.card : ℝ)) * 8 * (q : ℝ) ^ 3 := by ring
          _ = 6 * (t : ℝ) ^ 2 * ((t : ℝ) - 1) * (q : ℝ) ^ 3 +
                ((t : ℝ) * ((t : ℝ) - 1)) * 8 * (q : ℝ) ^ 3 := by rw [hScardR]
          _ = 3 * ((2 * (t : ℝ) ^ 3 + (2 / 3 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3) := by
                ring
      linarith
    have hn_ch_le : 6 * n.choose 3 ≤ n ^ 3 := by
      have hch := six_mul_choose_three n hn_ge3
      rw [hch]
      calc
        n * (n - 1) * (n - 2) ≤ n * n * n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
        _ = n ^ 3 := by ring
    have hn_chR : (n.choose 3 : ℝ) ≤ (9 / 2 : ℝ) * (t : ℝ) ^ 3 * (q : ℝ) ^ 3 := by
      have hc' : (6 : ℝ) * (n.choose 3 : ℝ) ≤ ((n : ℝ) ^ 3) := by exact_mod_cast hn_ch_le
      have hnR : (n : ℝ) = 3 * (t : ℝ) * (q : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hnR] at hc'
      linarith
    have hpos_coef : 0 ≤ 4 / 9 + ε := by linarith
    have hmul_ub := mul_le_mul_of_nonneg_left hn_chR hpos_coef
    have hexpand : (4 / 9 + ε) * ((9 / 2 : ℝ) * (t : ℝ) ^ 3 * (q : ℝ) ^ 3) =
        (2 * (t : ℝ) ^ 3 + (1 / 6 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3 := by
      dsimp only [ε]
      field_simp
      ring
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      positivity
    have hstrict : (2 * (t : ℝ) ^ 3 + (1 / 6 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3 ≤
        (2 * (t : ℝ) ^ 3 + (2 / 3 : ℝ) * (t : ℝ) * ((t : ℝ) - 4)) * (q : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 4) * (q : ℝ) ^ 3 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hq3_pos)
      linarith
    linarith
  obtain ⟨W, hWcard, hWdens⟩ := hn0 n hn_ge E hE3 hE_card_ge
  have hEW_eq : E.filter (fun e => e ⊆ W) =
      (W.powersetCard 3).filter (fun e => e.image π ∈ G_model) := by
    ext e
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  have hW_blow := blowup_edges_card G_model hG3 W π
  let mW : Fin (t + 1) → ℕ := fun v => (W.filter (fun x => π x = v)).card
  have hmW_sum : ∑ v : Fin (t + 1), mW v = M := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := π) (s := W) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    dsimp only [mW]
    omega
  have hW_mod := (sum_cone_model_prod Sint hS3 mW).2
  have hW_ub : ((E.filter (fun e => e ⊆ W)).card : ℝ) ≤ (4 / 9 : ℝ) * (M : ℝ) ^ 3 / 6 := by
    rw [hEW_eq, hW_blow]
    change ((∑ g ∈ coneEdges ∪ baseEdges, ∏ v ∈ g, mW v : ℕ) : ℝ) ≤
      (4 / 9 : ℝ) * (M : ℝ) ^ 3 / 6
    rw [hW_mod]
    exact local_cone_blowup_ub (by omega) Sint hS3 hScodeg hSsparse mW hmW_sum
  linarith [hWdens, hW_ub, hMc_gt]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2605_13567.main := by
  intro h1 h2 h3
  refine ⟨h1_implies_not_isJump_four_ninths h1, fun α hα0 hα49 => ?_⟩
  rcases lt_trichotomy α (2 / 9) with hlt | rfl | hgt
  · exact erdos_1964_jump α hlt
  · exact h2_iff_isJump_two_ninths.mp h2
  · exact h3_iff_isJump_open_interval.mp h3 α hgt hα49

end OMA.R_arxiv_2605_13567_R1
