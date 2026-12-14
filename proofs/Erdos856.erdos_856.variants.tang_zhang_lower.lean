import FormalConjectures.ErdosProblems.«856»
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Short proof of `Erdos856.erdos_856.variants.tang_zhang_lower` (Tang–Zhang lower bound):
1. Prime harmonic lower bound `log (log X) - 1 ≤ ∑_{p ≤ X} 1/p` via Mathlib's Euler product.
2. Greedy disjoint prime blocks of harmonic weight `≥ x = e · (d!)^(1/d)` (`d = k - 2`).
3. Elementary symmetric polynomial lower bound `e_d(P_r) ≥ (x - dδ)^d / d!`.
4. Block-product construction `A` with co-sunflower exclusion via direct injection `T.erase a₁ → Fr a₁`.
-/

open Filter Finset BigOperators

namespace Erdos856Short

private noncomputable def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

private lemma prime_harmonic_lower {X : ℕ} (hX : 3 ≤ X) :
    Real.log (Real.log (X : ℝ)) - 1 ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ := by
  classical
  let P := Icc 1 X
  have hlt : ∀ {p : ℕ}, Nat.Prime p → ‖recip p‖ < 1 := fun {p} hp => by
    rw [show recip p = (p : ℝ)⁻¹ from rfl, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨hsum, hprod⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f := recip) hlt P
  have hmem (n : ℕ) (hn : n ∈ P) : n ∈ Nat.factoredNumbers P := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) fun p hp => ?_
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans h2⟩
  let emb : ↥P ↪ Nat.factoredNumbers P :=
    ⟨fun n => ⟨n, hmem n n.2⟩, fun _ _ h => Subtype.ext (congrArg (fun q : Nat.factoredNumbers P => (q : ℕ)) h)⟩
  have hlogX : Real.log (X : ℝ) ≤ ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc Real.log (X : ℝ) ≤ ∑ n ∈ P, (n : ℝ)⁻¹ := by
          simpa only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
            Rat.cast_natCast, P] using log_le_harmonic_floor (X : ℝ) (by positivity)
      _ = ∑ n ∈ P.attach.map emb, recip n := by
          rw [sum_map, ← sum_attach P fun n : ℕ => (n : ℝ)⁻¹]; rfl
      _ ≤ ∑' n : Nat.factoredNumbers P, recip n :=
          hsum.of_norm.sum_le_tsum _ fun _ _ => by change 0 ≤ (_ : ℝ)⁻¹; positivity
      _ = ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := hprod.tsum_eq
  have hterm (p : ℕ) (hp : Nat.Prime p) :
      Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤ (p : ℝ)⁻¹ + (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hdiv : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by
      have h1 : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp1).ne'
      have h2 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
      field_simp [h1, h2]; ring
    rw [hdiv, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((p : ℝ) - 1)⁻¹ by positivity)]
  have htel : ∀ m : ℕ,
      ∑ p ∈ Icc 2 (m + 2), (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) = 1 - ((m + 2 : ℕ) : ℝ)⁻¹ := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  have htail : ∑ p ∈ P.filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) ≤ 1 := by
    have hsub : P.filter Nat.Prime ⊆ Icc 2 X := fun p hp => by
      obtain ⟨hI, hpr⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hpr.two_le, (mem_Icc.mp hI).2⟩
    have hnn : ∀ p ∈ Icc 2 X, 0 ≤ (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) := fun p hp => by
      have h2 : 2 ≤ p := (mem_Icc.mp hp).1
      have h1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
      have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (show p - 1 ≤ p by omega)
      linarith [inv_anti₀ h1 hle]
    calc ∑ p ∈ P.filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Icc 2 X, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn p hp
      _ = 1 - ((X : ℕ) : ℝ)⁻¹ := by
          have := htel (X - 2); rwa [show X - 2 + 2 = X by omega] at this
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (X : ℝ)⁻¹ by positivity]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hfac_ne : ∀ p ∈ P.filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ ≠ 0 := fun p hp => by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact inv_ne_zero (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp1).ne')
  have h1 := Real.log_le_log hlogX_pos hlogX
  rw [Real.log_prod hfac_ne] at h1
  have h2 : ∑ p ∈ P.filter Nat.Prime, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      ∑ p ∈ P.filter Nat.Prime, ((p : ℝ)⁻¹ + (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹)) :=
    sum_le_sum fun p hp => hterm p (mem_filter.mp hp).2
  rw [sum_add_distrib] at h2
  linarith

private lemma exists_disjoint_chunks (R : ℕ) {S : Finset ℕ} {f : ℕ → ℝ} {x δ : ℝ}
    (hnn : ∀ p ∈ S, 0 ≤ f p) (hδ : ∀ p ∈ S, f p ≤ δ) (hx : 0 ≤ x) (hδ0 : 0 ≤ δ)
    (hsum : (R : ℝ) * (x + δ) ≤ ∑ p ∈ S, f p) :
    ∃ P : Fin R → Finset ℕ, (∀ r, P r ⊆ S) ∧
      (∀ r1 r2, r1 ≠ r2 → Disjoint (P r1) (P r2)) ∧ (∀ r, x ≤ ∑ p ∈ P r, f p) := by
  classical
  have hmin : ∀ {T : Finset ℕ}, (∀ p ∈ T, 0 ≤ f p) → (∀ p ∈ T, f p ≤ δ) →
      x ≤ ∑ p ∈ T, f p → ∃ Q ⊆ T, x ≤ ∑ p ∈ Q, f p ∧ ∑ p ∈ Q, f p ≤ x + δ := by
    intro T; induction T using Finset.induction with
    | empty => intro _ _ hs; exact ⟨∅, Subset.rfl, hs, by simp at hs ⊢; linarith⟩
    | insert a s ha ih =>
      intro hnn' hδ' hs
      by_cases h : x ≤ ∑ p ∈ s, f p
      · obtain ⟨Q, hQs, h1, h2⟩ := ih (fun p hp => hnn' p (mem_insert_of_mem hp))
          (fun p hp => hδ' p (mem_insert_of_mem hp)) h
        exact ⟨Q, hQs.trans (subset_insert _ _), h1, h2⟩
      · refine ⟨insert a s, Subset.rfl, hs, ?_⟩
        rw [sum_insert ha]; linarith [hδ' a (mem_insert_self _ _)]
  induction R generalizing S with
  | zero => exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  | succ R ih =>
    have hxle : x ≤ ∑ p ∈ S, f p := by
      have : (1 : ℝ) ≤ (R + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ R + 1)
      nlinarith
    obtain ⟨P0, hP0S, hP0lo, hP0hi⟩ := hmin hnn hδ hxle
    have hsum' : (R : ℝ) * (x + δ) ≤ ∑ p ∈ S \ P0, f p := by
      have hpart : ∑ p ∈ S \ P0, f p + ∑ p ∈ P0, f p = ∑ p ∈ S, f p := sum_sdiff hP0S
      push_cast at hsum; linarith
    obtain ⟨P', hP'sub, hP'disj, hP'lo⟩ := ih (fun p hp => hnn p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => hδ p (Finset.mem_sdiff.mp hp).1) hsum'
    refine ⟨Fin.cons P0 P', fun r => Fin.cases hP0S (fun i => (hP'sub i).trans sdiff_subset) r, ?_,
      fun r => Fin.cases hP0lo hP'lo r⟩
    intro r1 r2
    refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => disjoint_left.mpr fun p h0 hj =>
      (Finset.mem_sdiff.mp (hP'sub j hj)).2 h0) r2) (fun i => Fin.cases (fun _ => disjoint_left.mpr
      fun p hi h0 => (Finset.mem_sdiff.mp (hP'sub i hi)).2 h0) (fun j h => hP'disj i j
      fun hij => h (congrArg Fin.succ hij)) r2) r1

private lemma elemSym_lower (P : Finset ℕ) (f : ℕ → ℝ) (δ : ℝ)
    (hnn : ∀ p ∈ P, 0 ≤ f p) (hδ : ∀ p ∈ P, f p ≤ δ) (hδ0 : 0 ≤ δ) :
    ∀ d : ℕ, (d : ℝ) * δ ≤ ∑ p ∈ P, f p →
      (∑ p ∈ P, f p - (d : ℝ) * δ) ^ d / (d.factorial : ℝ) ≤
        ∑ S ∈ P.powersetCard d, ∏ p ∈ S, f p := by
  classical
  have hstep (d : ℕ) :
      ((d + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (d + 1), ∏ p ∈ T, f p =
        ∑ S ∈ P.powersetCard d, (∏ q ∈ S, f q) * ∑ p ∈ P \ S, f p := by
    have h1 : ∑ S ∈ P.powersetCard d, (∏ q ∈ S, f q) * ∑ p ∈ P \ S, f p =
        ∑ x ∈ (P.powersetCard d).sigma (fun S => P \ S), (∏ q ∈ x.1, f q) * f x.2 := by
      rw [sum_sigma]; exact sum_congr rfl fun S _ => mul_sum ..
    have h2 : ((d + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (d + 1), ∏ p ∈ T, f p =
        ∑ y ∈ (P.powersetCard (d + 1)).sigma (fun T => T), ∏ p ∈ y.1, f p := by
      rw [sum_sigma, mul_sum]
      exact sum_congr rfl fun T hT => by dsimp only; rw [sum_const, (mem_powersetCard.mp hT).2, nsmul_eq_mul]
    rw [h1, h2]
    refine sum_bij (fun y _ => ⟨y.1.erase y.2, y.2⟩) ?_ ?_ ?_ ?_
    · intro y hy; simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at hy ⊢
      exact ⟨⟨(erase_subset ..).trans hy.1.1, by rw [card_erase_of_mem hy.2, hy.1.2]; omega⟩,
        hy.1.1 hy.2, notMem_erase y.2 y.1⟩
    · intro y1 hy1 y2 hy2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      simp only [mem_sigma] at hy1 hy2
      exact Sigma.ext (by rw [← insert_erase hy1.2, ← insert_erase hy2.2, heq.1, heq.2])
        (by rw [heq.2])
    · intro x hx; simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at hx
      exact ⟨⟨insert x.2 x.1, x.2⟩, by simp only [mem_sigma, mem_powersetCard]; exact
        ⟨⟨insert_subset hx.2.1 hx.1.1, by rw [card_insert_of_notMem hx.2.2, hx.1.2]⟩,
          mem_insert_self ..⟩, Sigma.ext (erase_insert hx.2.2) HEq.rfl⟩
    · intro y hy; rw [mul_comm, mul_prod_erase y.1 f (mem_sigma.mp hy).2]
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hW
    set W := ∑ p ∈ P, f p
    have hWd : (d : ℝ) * δ ≤ W := by push_cast at hW; nlinarith
    have hih := ih hWd
    have hge1 : (∑ S ∈ P.powersetCard d, ∏ q ∈ S, f q) * (W - (d : ℝ) * δ) ≤
        ((d + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (d + 1), ∏ p ∈ T, f p := by
      rw [hstep d, sum_mul]
      refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun q hq => hnn q ((mem_powersetCard.mp hS).1 hq))
      obtain ⟨hSP, hSc⟩ := mem_powersetCard.mp hS
      have hpart : ∑ p ∈ P \ S, f p + ∑ p ∈ S, f p = W := sum_sdiff hSP
      have hSub : ∑ p ∈ S, f p ≤ (d : ℝ) * δ := by
        calc ∑ p ∈ S, f p ≤ ∑ _p ∈ S, δ := sum_le_sum fun p hp => hδ p (hSP hp)
          _ = (d : ℝ) * δ := by rw [sum_const, hSc, nsmul_eq_mul]
      linarith
    have hbase_le : W - ((d + 1 : ℕ) : ℝ) * δ ≤ W - (d : ℝ) * δ := by push_cast; linarith
    have hbase_nn : 0 ≤ W - ((d + 1 : ℕ) : ℝ) * δ := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((d + 1).factorial : ℝ)),
      Nat.factorial_succ, Nat.cast_mul]
    have hpow : (W - ((d + 1 : ℕ) : ℝ) * δ) ^ (d + 1) ≤ (W - (d : ℝ) * δ) ^ d * (W - (d : ℝ) * δ) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hbase_nn hbase_le d) hbase_le hbase_nn
        (pow_nonneg (by linarith) d)
    have hfac : (W - (d : ℝ) * δ) ^ d ≤ (d.factorial : ℝ) * ∑ S ∈ P.powersetCard d, ∏ p ∈ S, f p := by
      rw [div_le_iff₀ (by positivity)] at hih; linarith
    have h1 : (W - (d : ℝ) * δ) ^ d * (W - (d : ℝ) * δ) ≤
        (d.factorial : ℝ) * ((∑ S ∈ P.powersetCard d, ∏ p ∈ S, f p) * (W - (d : ℝ) * δ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hfac (show 0 ≤ W - (d : ℝ) * δ by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hge1 (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity)]

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hap := hS a (mem_insert_self a s)
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
    have hne : ∏ p ∈ s, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hsp p hp).ne_zero
    rw [prod_insert ha, Nat.primeFactors_mul hap.ne_zero hne, hap.primeFactors, ih hsp]
    ext q; simp

private lemma block_product_construction {k R X N : ℕ} (hk : 3 ≤ k)
    (P : Fin R → Finset ℕ) (hPp : ∀ r, ∀ p ∈ P r, Nat.Prime p)
    (hPle : ∀ r, ∀ p ∈ P r, p ≤ X) (hPdisj : ∀ r1 r2, r1 ≠ r2 → Disjoint (P r1) (P r2))
    (hXN : X ^ (R * (k - 2)) ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ ¬ Erdos856.HasEqualLcmTuple k A ∧
      ∑ n ∈ A, (n : ℝ)⁻¹ = ∏ r : Fin R, ∑ S ∈ (P r).powersetCard (k - 2), ∏ p ∈ S, (p : ℝ)⁻¹ := by
  classical
  set d := k - 2
  let Ω : Finset (Fin R → Finset ℕ) := Fintype.piFinset fun r => (P r).powersetCard d
  let Φ : (Fin R → Finset ℕ) → ℕ := fun g => ∏ r : Fin R, ∏ p ∈ g r, p
  let A : Finset ℕ := Ω.image Φ
  have hΦ_inter : ∀ g ∈ Ω, ∀ r : Fin R, (Φ g).primeFactors ∩ P r = g r := by
    intro g hg r
    rw [Fintype.mem_piFinset] at hg
    have hdisj : ∀ r1 ∈ (Finset.univ : Finset (Fin R)), ∀ r2 ∈ (Finset.univ : Finset (Fin R)),
        r1 ≠ r2 → Disjoint (g r1) (g r2) := fun r1 _ r2 _ hne =>
      (hPdisj r1 r2 hne).mono (mem_powersetCard.mp (hg r1)).1 (mem_powersetCard.mp (hg r2)).1
    have hpf : (Φ g).primeFactors = Finset.univ.biUnion g := by
      rw [show Φ g = ∏ p ∈ Finset.univ.biUnion g, p from (prod_biUnion hdisj).symm]
      exact primeFactors_prod_primes fun p hp => by
        obtain ⟨r', _, hpr'⟩ := mem_biUnion.mp hp
        exact hPp r' p ((mem_powersetCard.mp (hg r')).1 hpr')
    rw [hpf]; ext p; simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨⟨r', hr'⟩, hpr⟩ => ?_, fun h => ⟨⟨r, h⟩, (mem_powersetCard.mp (hg r)).1 h⟩⟩
    by_cases hrr : r' = r
    · rwa [← hrr]
    · exact (disjoint_left.mp (hPdisj r' r hrr) ((mem_powersetCard.mp (hg r')).1 hr') hpr).elim
  have hΦ_inj : Set.InjOn Φ (Ω : Set _) := fun g1 hg1 g2 hg2 h => funext fun r => by
    rw [← hΦ_inter g1 hg1 r, ← hΦ_inter g2 hg2 r, h]
  have hΦ_pos : ∀ g ∈ Ω, 1 ≤ Φ g := fun g hg =>
    one_le_prod' fun r _ => one_le_prod' fun p hp =>
      (hPp r p ((mem_powersetCard.mp (Fintype.mem_piFinset.mp hg r)).1 hp)).pos
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n hn; obtain ⟨g, hg, rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨hΦ_pos g hg, ?_⟩
    rw [Fintype.mem_piFinset] at hg
    calc Φ g ≤ ∏ r : Fin R, ∏ _p ∈ g r, X :=
          prod_le_prod' fun r _ => prod_le_prod' fun p hp =>
            hPle r p ((mem_powersetCard.mp (hg r)).1 hp)
      _ = ∏ _r : Fin R, X ^ d := prod_congr rfl fun r _ => by
          rw [prod_const, (mem_powersetCard.mp (hg r)).2]
      _ = X ^ (R * d) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ N := hXN
  · rintro ⟨T, hTA, hTcard, L, hTlcm⟩
    have hTpos : ∀ a ∈ T, a ≠ 0 := fun a ha => by
      obtain ⟨g, hg, rfl⟩ := mem_image.mp (hTA ha); have := hΦ_pos g hg; omega
    have hcard_r : ∀ a ∈ T, ∀ r : Fin R, (a.primeFactors ∩ P r).card = d := fun a ha r => by
      obtain ⟨g, hg, rfl⟩ := mem_image.mp (hTA ha)
      rw [hΦ_inter g hg r]; exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp hg r)).2
    have hlcm_pf : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
        (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := fun {a b} ha hb => by
      ext p; simp only [Nat.mem_primeFactors, mem_union, Nat.lcm_ne_zero ha hb, ne_eq,
        not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b))).imp
        (fun h => ⟨hp, h, ha⟩) (fun h => ⟨hp, h, hb⟩), fun h => h.elim
        (fun ⟨hp, h, _⟩ => ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩)
        (fun ⟨hp, h, _⟩ => ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩)⟩
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨g1, hg1, rfl⟩ := mem_image.mp (hTA ha1)
    obtain ⟨g2, hg2, rfl⟩ := mem_image.mp (hTA ha2)
    have hex_r : ∃ r : Fin R, (Φ g1).primeFactors ∩ P r ≠ (Φ g2).primeFactors ∩ P r := by
      by_contra! hall
      exact ha12 (congrArg Φ (funext fun r => by rw [← hΦ_inter g1 hg1 r, ← hΦ_inter g2 hg2 r]; exact hall r))
    obtain ⟨r, hrne⟩ := hex_r
    let Fr (a : ℕ) := a.primeFactors ∩ P r
    let Lr := L.primeFactors ∩ P r
    have hunion : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Fr a ∪ Fr b = Lr := fun a ha b hb hab => by
      dsimp only [Fr, Lr]
      rw [← union_inter_distrib_right, ← hlcm_pf (hTpos a ha) (hTpos b hb), hTlcm a ha b hb hab]
    have hsub : ∀ a ∈ T, Fr a ⊆ Lr := fun a ha => by
      by_cases h : a = Φ g1
      · rw [← hunion a ha (Φ g2) ha2 (h ▸ ha12)]; exact subset_union_left
      · rw [← hunion a ha (Φ g1) ha1 h]; exact subset_union_left
    have hCne : ∀ a ∈ T, (Lr \ Fr a).Nonempty := fun a ha =>
      nonempty_of_ne_empty fun hemp => by
        have hEq : Fr a = Lr := Subset.antisymm (hsub a ha) (sdiff_eq_empty_iff_subset.mp hemp)
        have hconst (c : ℕ) (hc : c ∈ T) : Fr c = Fr a :=
          eq_of_subset_of_card_le (hEq ▸ hsub c hc) (by rw [hcard_r c hc r, hcard_r a ha r])
        exact hrne ((hconst _ ha1).trans (hconst _ ha2).symm)
    let pick (b : ℕ) : ℕ := if h : (Lr \ Fr b).Nonempty then h.choose else 0
    have hpick (b : ℕ) (hb : b ∈ T) : pick b ∈ Lr \ Fr b := by
      dsimp only [pick]; rw [dif_pos (hCne b hb)]; exact (hCne b hb).choose_spec
    have hinj : Set.InjOn pick (T.erase (Φ g1) : Set ℕ) := fun b1 hb1 b2 hb2 heq => by
      by_contra hne
      have h1 := Finset.mem_sdiff.mp (hpick b1 (mem_of_mem_erase hb1))
      have h2 := Finset.mem_sdiff.mp (hpick b2 (mem_of_mem_erase hb2))
      rw [← hunion b1 (mem_of_mem_erase hb1) b2 (mem_of_mem_erase hb2) hne, mem_union] at h1
      exact h2.2 (heq ▸ h1.1.resolve_left h1.2)
    have hmaps : Set.MapsTo pick (T.erase (Φ g1) : Set ℕ) (Fr (Φ g1) : Set ℕ) := fun b hb => by
      have h1 := Finset.mem_sdiff.mp (hpick b (mem_of_mem_erase hb))
      rw [← hunion (Φ g1) ha1 b (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm, mem_union] at h1
      exact h1.1.resolve_right h1.2
    have hle := card_le_card_of_injOn pick hmaps hinj
    rw [card_erase_of_mem ha1, hTcard, hcard_r (Φ g1) ha1 r] at hle
    omega
  · calc ∑ n ∈ A, (n : ℝ)⁻¹ = ∑ g ∈ Ω, (Φ g : ℝ)⁻¹ := sum_image hΦ_inj
      _ = ∑ g ∈ Ω, ∏ r : Fin R, ∏ p ∈ g r, (p : ℝ)⁻¹ := sum_congr rfl fun g _ => by
          simp only [Φ, Nat.cast_prod, prod_inv_distrib]
      _ = ∏ r : Fin R, ∑ S ∈ (P r).powersetCard d, ∏ p ∈ S, (p : ℝ)⁻¹ :=
          (prod_univ_sum (fun r => (P r).powersetCard d) fun _ S => ∏ p ∈ S, (p : ℝ)⁻¹).symm

end Erdos856Short

theorem OMA.solution : type_of% @Erdos856.erdos_856.variants.tang_zhang_lower := by
  open Erdos856Short in
  intro k hk ε hε
  set d := k - 2
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_cast : (d : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  set x : ℝ := Real.exp 1 * ((d.factorial : ℕ) : ℝ) ^ (1 / (d : ℝ))
  have hx_pos : 0 < x := by positivity
  have htz_eq : Erdos856.tangZhangExponent k = (d : ℝ) / x := by
    unfold Erdos856.tangZhangExponent; rw [← hd_cast]
  have htz_pos : 0 < Erdos856.tangZhangExponent k := by rw [htz_eq]; positivity
  set ε' := min ε (Erdos856.tangZhangExponent k / 2)
  have hε' : 0 < ε' := by positivity
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ Erdos856.tangZhangExponent k / 2 := min_le_right _ _
  have hxd : x ^ d / (d.factorial : ℝ) = Real.exp (d : ℝ) := by
    have hfac : (0 : ℝ) < d.factorial := by positivity
    rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hfac.le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one, mul_div_cancel_right₀ _ hfac.ne']
  let F : ℝ → ℝ := fun t => Real.log ((x - (d : ℝ) * t) ^ d / (d.factorial : ℝ)) / (x + t)
  have hF0 : F 0 = Erdos856.tangZhangExponent k := by
    simp only [F, mul_zero, sub_zero, add_zero, hxd, Real.log_exp, htz_eq]
  have hFcont : ContinuousAt F 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (x - (d : ℝ) * t) ^ d / (d.factorial : ℝ)) 0 :=
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow d).div_const _
    exact (h1.log (by simp only [mul_zero, sub_zero, hxd]; exact (Real.exp_pos _).ne')).div
      (continuousAt_const.add continuousAt_id) (by simp [hx_pos.ne'])
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hFcont (ε' / 2) (by positivity)
  set δ := min (r / 2) (x / (2 * d))
  have hδ_pos : 0 < δ := by positivity
  have hδ_small : (d : ℝ) * δ < x := by
    have : (d : ℝ) * δ ≤ (d : ℝ) * (x / (2 * d)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hd_pos.le
    have : (d : ℝ) * (x / (2 * d)) = x / 2 := by field_simp
    linarith
  set γ : ℝ := Real.log ((x - (d : ℝ) * δ) ^ d / (d.factorial : ℝ)) with hγ_eq
  have hγ_def : Erdos856.tangZhangExponent k - ε' / 2 < γ / (x + δ) := by
    have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact (min_le_left _ _).trans_lt (by linarith)
    have := hr hdist; rw [Real.dist_eq, hF0] at this; linarith [(abs_lt.mp this).1]
  have hxd_pos : 0 < x + δ := by positivity
  have hγ_ratio_pos : 0 < γ / (x + δ) := by linarith
  have hγ_pos : 0 < γ := (div_pos_iff_of_pos_right hxd_pos).mp hγ_ratio_pos
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
  have hP₀_inv : ∀ p : ℕ, P₀ ≤ p → (p : ℝ)⁻¹ ≤ δ := fun p hp => by
    have h1 : 1 / δ < P₀ := (le_max_right _ _).trans_lt hP₀
    have h2 : (P₀ : ℝ) ≤ p := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < p := by linarith [le_max_left (2 : ℝ) (1 / δ)]
    rw [inv_le_comm₀ hp_pos hδ_pos]; rw [one_div] at h1; linarith
  set η : ℝ := min (1 / 4) ((ε' / 4) / (γ / (x + δ)))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_prod : η * (γ / (x + δ)) ≤ ε' / 4 := (le_div_iff₀ hγ_ratio_pos).mp (min_le_right _ _)
  set C0 : ℝ := 1 + ∑ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)⁻¹ with hC0_eq
  clear_value x ε' δ γ η C0
  clear hF0 hFcont hr hxd hP₀ htz_eq htz_pos hd_cast F r hr_pos
  have hlog_lin : ∀ c > (0 : ℝ), ∀ᶠ t : ℝ in atTop, Real.log t ≤ c * t := fun c hc => by
    filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound hc,
      eventually_ge_atTop (1 : ℝ)] with t ht ht1
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] using ht
  have hL_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_atTop : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_atTop
  have h1 := hLL_atTop.eventually_ge_atTop
    (max 10 (max (4 * (x + δ) / (1 - η)) (max (4 * (C0 + 2) / η) (4 * γ / ε'))))
  have h2 := ((Tendsto.const_mul_atTop (show 0 < 2 * (d : ℝ) / (x + δ) by positivity) hLL_atTop).eventually
    (hlog_lin (η / (4 * (2 * (d : ℝ) / (x + δ)))) (by positivity)))
  have h3 := hL_atTop.eventually (hlog_lin (1 / (4 * (d : ℝ) / (x + δ))) (by positivity))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 20] with N hN1 hN2 hN3 hN20
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLL_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hN1
  have hLL_R : 4 * (x + δ) / (1 - η) ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN1
  have hLL_C : 4 * (C0 + 2) / η ≤ Real.log (Real.log (N : ℝ)) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN1
  have hLL_γ : 4 * γ / ε' ≤ Real.log (Real.log (N : ℝ)) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN1
  have h1mη : 0 < 1 - η := by linarith
  have hLL_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  set R : ℕ := Nat.floor ((1 - η) * Real.log (Real.log (N : ℝ)) / (x + δ))
  have hR_le : (R : ℝ) ≤ (1 - η) * Real.log (Real.log (N : ℝ)) / (x + δ) := Nat.floor_le (by positivity)
  have hR_gt : (1 - η) * Real.log (Real.log (N : ℝ)) / (x + δ) - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
  have hR_pos : 1 ≤ R := by
    have : 4 ≤ (1 - η) * Real.log (Real.log (N : ℝ)) / (x + δ) :=
      (le_div_iff₀ hxd_pos).mpr (by linarith [(div_le_iff₀ h1mη).mp hLL_R])
    exact_mod_cast (show (1 : ℝ) < R by linarith).le
  have hR_simple : (R : ℝ) ≤ Real.log (Real.log (N : ℝ)) / (x + δ) :=
    hR_le.trans (div_le_div_of_nonneg_right (by nlinarith) hxd_pos.le)
  set X : ℕ := Nat.floor (Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)))
  have hXN : X ^ (R * d) ≤ N := by
    have hX_le : (X : ℝ) ≤ Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)) :=
      Nat.floor_le (Real.exp_pos _).le
    have hpow : ((X ^ (R * d) : ℕ) : ℝ) ≤ N := by
      rw [Nat.cast_pow]
      calc (X : ℝ) ^ (R * d) ≤ Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)) ^ (R * d) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le _
        _ = Real.exp (((R * d : ℕ) : ℝ) * (Real.log (N : ℝ) / ((d : ℝ) * R))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (Real.log (N : ℝ)) := by congr 1; rw [Nat.cast_mul]; field_simp
        _ = N := Real.exp_log (by positivity)
    exact_mod_cast hpow
  have hLdR : 2 ≤ Real.log (N : ℝ) / ((d : ℝ) * R) := by
    rw [le_div_iff₀ (by positivity)]
    have h3' : 4 * (d : ℝ) / (x + δ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN3 (show 0 ≤ 4 * (d : ℝ) / (x + δ) by positivity)
      have hc : 4 * (d : ℝ) / (x + δ) * (1 / (4 * (d : ℝ) / (x + δ)) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        field_simp
      linarith
    have h1' : (d : ℝ) * R ≤ (d : ℝ) * (Real.log (Real.log (N : ℝ)) / (x + δ)) :=
      mul_le_mul_of_nonneg_left hR_simple hd_pos.le
    have h4' : 4 * (d : ℝ) / (x + δ) * Real.log (Real.log (N : ℝ)) =
        4 * ((d : ℝ) * (Real.log (Real.log (N : ℝ)) / (x + δ))) := by ring
    have hnn : 0 ≤ (d : ℝ) * (Real.log (Real.log (N : ℝ)) / (x + δ)) := by positivity
    linarith
  have hexp4 : (4 : ℝ) ≤ Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)) := by
    have h2e : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    linarith [Real.exp_le_exp.mpr hLdR]
  have hX3 : 3 ≤ X := by
    have := Nat.sub_one_lt_floor (Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)))
    exact_mod_cast (show (3 : ℝ) < X by linarith).le
  have hlogX : Real.log (N : ℝ) / (2 * (d : ℝ) * R) ≤ Real.log (X : ℝ) := by
    have hgt : Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)) / 2 ≤ X := by
      linarith [Nat.sub_one_lt_floor (Real.exp (Real.log (N : ℝ) / ((d : ℝ) * R)))]
    have h1' := Real.log_le_log (by positivity) hgt
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1'
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have : Real.log (N : ℝ) / (2 * (d : ℝ) * R) = Real.log (N : ℝ) / ((d : ℝ) * R) / 2 := by ring
    linarith
  have hlog2dR : Real.log (2 * (d : ℝ) * R) ≤ (η / 4) * Real.log (Real.log (N : ℝ)) := by
    have hle : 2 * (d : ℝ) * R ≤ (2 * (d : ℝ) / (x + δ)) * Real.log (Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hR_simple (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
      linarith [show 2 * (d : ℝ) * (Real.log (Real.log (N : ℝ)) / (x + δ)) =
        (2 * (d : ℝ) / (x + δ)) * Real.log (Real.log (N : ℝ)) by ring]
    have hα : (2 * (d : ℝ) / (x + δ)) ≠ 0 := by positivity
    have hEq : (η / (4 * (2 * (d : ℝ) / (x + δ)))) * ((2 * (d : ℝ) / (x + δ)) * Real.log (Real.log (N : ℝ))) =
        (η / 4) * Real.log (Real.log (N : ℝ)) := by
      rw [← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hα]
    exact (Real.log_le_log (by positivity) hle).trans (hEq ▸ hN2)
  have hsum_tail : (R : ℝ) * (x + δ) ≤ ∑ p ∈ (Icc P₀ X).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have hfull := prime_harmonic_lower hX3
    have hcov : (Icc 1 X).filter Nat.Prime ⊆ (Icc 1 P₀).filter Nat.Prime ∪ (Icc P₀ X).filter Nat.Prime := by
      intro p hp; simp only [mem_union, mem_filter, mem_Icc] at hp ⊢
      rcases le_or_gt p P₀ with hle | hgt
      · exact Or.inl ⟨⟨hp.1.1, hle⟩, hp.2⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hsplit : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ ≤
        ∑ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)⁻¹ + ∑ p ∈ (Icc P₀ X).filter Nat.Prime, (p : ℝ)⁻¹ := by
      have h1' := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hcov fun _ _ _ => by positivity
      have h2' := sum_union_inter (s₁ := (Icc 1 P₀).filter Nat.Prime) (s₂ := (Icc P₀ X).filter Nat.Prime)
        (f := fun p : ℕ => (p : ℝ)⁻¹)
      have h3' : 0 ≤ ∑ p ∈ (Icc 1 P₀).filter Nat.Prime ∩ (Icc P₀ X).filter Nat.Prime, (p : ℝ)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      linarith
    have hllX : Real.log (Real.log (N : ℝ)) - Real.log (2 * (d : ℝ) * R) ≤ Real.log (Real.log (X : ℝ)) := by
      rw [← Real.log_div hL_pos.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hlogX
    have hC_le : 1 + ∑ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)⁻¹ ≤ (η / 4) * Real.log (Real.log (N : ℝ)) := by
      rw [← hC0_eq]; linarith [(div_le_iff₀ hη_pos).mp hLL_C]
    have hRxd : (R : ℝ) * (x + δ) ≤ (1 - η) * Real.log (Real.log (N : ℝ)) := (le_div_iff₀ hxd_pos).mp hR_le
    have hηLL : 0 ≤ η * Real.log (Real.log (N : ℝ)) := mul_nonneg hη_pos.le hLL_pos.le
    linarith [show (1 - η) * Real.log (Real.log (N : ℝ)) =
      Real.log (Real.log (N : ℝ)) - η * Real.log (Real.log (N : ℝ)) by ring]
  obtain ⟨P, hP_sub, hP_disj, hP_lo⟩ := exists_disjoint_chunks R (f := fun p => (p : ℝ)⁻¹)
    (fun _ _ => by positivity) (fun p hp => hP₀_inv p (mem_Icc.mp (mem_filter.mp hp).1).1)
    hx_pos.le hδ_pos.le hsum_tail
  obtain ⟨A, hA_sub, hA_free, hA_sum⟩ := block_product_construction hk P
    (fun r p hp => (mem_filter.mp (hP_sub r hp)).2)
    (fun r p hp => (mem_Icc.mp (mem_filter.mp (hP_sub r hp)).1).2) hP_disj hXN
  have hprod_lb : Real.exp (γ * R) ≤ Erdos856.f k N := by
    refine le_trans ?_ (Erdos856.sum_le_f hA_sub hA_free)
    rw [hA_sum, mul_comm, Real.exp_nat_mul,
      show Real.exp γ ^ R = ∏ _r : Fin R, Real.exp γ by rw [prod_const, card_univ, Fintype.card_fin]]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun r _ => ?_
    have hW := hP_lo r
    have hbase : 0 < (x - (d : ℝ) * δ) ^ d / (d.factorial : ℝ) := by
      have : 0 < x - (d : ℝ) * δ := by linarith
      positivity
    calc Real.exp γ = (x - (d : ℝ) * δ) ^ d / (d.factorial : ℝ) := by rw [hγ_eq, Real.exp_log hbase]
      _ ≤ (∑ p ∈ P r, (p : ℝ)⁻¹ - (d : ℝ) * δ) ^ d / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) d) (by positivity)
      _ ≤ ∑ S ∈ (P r).powersetCard d, ∏ p ∈ S, (p : ℝ)⁻¹ :=
          elemSym_lower (P r) (fun p => (p : ℝ)⁻¹) δ (fun _ _ => by positivity)
            (fun p hp => hP₀_inv p (mem_Icc.mp (mem_filter.mp (hP_sub r hp)).1).1) hδ_pos.le d
            (by linarith)
  have hexp_ge : (Erdos856.tangZhangExponent k - ε') * Real.log (Real.log (N : ℝ)) ≤ γ * R := by
    have hRlb : (1 - η) * (γ / (x + δ)) * Real.log (Real.log (N : ℝ)) - γ ≤ γ * R := by
      have := mul_le_mul_of_nonneg_left hR_gt.le hγ_pos.le
      linarith [show γ * ((1 - η) * Real.log (Real.log (N : ℝ)) / (x + δ) - 1) =
        (1 - η) * (γ / (x + δ)) * Real.log (Real.log (N : ℝ)) - γ by ring]
    have hγ_le : γ ≤ (ε' / 4) * Real.log (Real.log (N : ℝ)) := by
      linarith [(div_le_iff₀ hε').mp hLL_γ]
    have hcoef : Erdos856.tangZhangExponent k - 3 * ε' / 4 ≤ (1 - η) * (γ / (x + δ)) := by
      linarith [show (1 - η) * (γ / (x + δ)) = γ / (x + δ) - η * (γ / (x + δ)) by ring]
    have hmul := mul_le_mul_of_nonneg_right hcoef hLL_pos.le
    linarith [show (Erdos856.tangZhangExponent k - 3 * ε' / 4) * Real.log (Real.log (N : ℝ)) -
      (ε' / 4) * Real.log (Real.log (N : ℝ)) =
      (Erdos856.tangZhangExponent k - ε') * Real.log (Real.log (N : ℝ)) by ring]
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (20 : ℝ) ≤ N := by exact_mod_cast hN20
    linarith [Real.exp_one_lt_d9]
  calc Real.log (N : ℝ) ^ (Erdos856.tangZhangExponent k - ε)
      ≤ Real.log (N : ℝ) ^ (Erdos856.tangZhangExponent k - ε') :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    _ = Real.exp ((Erdos856.tangZhangExponent k - ε') * Real.log (Real.log (N : ℝ))) := by
        rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    _ ≤ Real.exp (γ * R) := Real.exp_le_exp.mpr hexp_ge
    _ ≤ Erdos856.f k N := hprod_lb
