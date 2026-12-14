import FormalConjectures.ErdosProblems.«856»
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Short proof of `Erdos856.erdos_856.variants.tang_zhang_three_lower`:
1. Prime harmonic lower bound `log (log X) - 1 ≤ ∑_{p ≤ X} 1/p` via Mathlib's Euler product.
2. Greedy disjoint prime buckets of harmonic mass `≥ 1` and prime-product encoding on `range m`.
3. Compact S₅-generated 75-set rigid base family on `range 10` with ports `9` and `8`.
4. Two-port gluing via `addLeftEmbedding` (`36^j` union-rigid subsets of `range (8*j + 1)`).
-/

open Filter Finset BigOperators

namespace Erdos856ThreeLowerShort

/- ### 1. Prime harmonic mass lower bound -/

private noncomputable def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

private lemma prime_harmonic_lower {X : ℕ} (hX : 2 ≤ X) :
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
    calc ∑ p ∈ P.filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Icc 2 X, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) :=
          sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have h2 : 2 ≤ p := (mem_Icc.mp hp).1
            have h1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
            have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (show p - 1 ≤ p by omega)
            linarith [inv_anti₀ h1 hle]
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

/- ### 2. Greedy prime buckets and encoding on `range m` -/

private lemma greedy_buckets (k : ℕ) {S : Finset ℕ} {δ : ℝ}
    (hδ : ∀ p ∈ S, (p : ℝ)⁻¹ ≤ δ) (hδ0 : 0 ≤ δ)
    (hsum : (k : ℝ) * (1 + δ) ≤ ∑ p ∈ S, (p : ℝ)⁻¹) :
    ∃ P : ℕ → Finset ℕ, (∀ i < k, P i ⊆ S) ∧
      (∀ i < k, ∀ j < k, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i < k, 1 ≤ ∑ p ∈ P i, (p : ℝ)⁻¹) := by
  classical
  have hmin : ∀ {T : Finset ℕ}, (∀ p ∈ T, (p : ℝ)⁻¹ ≤ δ) → 1 ≤ ∑ p ∈ T, (p : ℝ)⁻¹ →
      ∃ Q ⊆ T, 1 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧ ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ 1 + δ := by
    intro T; induction T using Finset.induction with
    | empty => intro _ hs; simp at hs; linarith
    | insert a s ha ih =>
      intro hδ' hs
      by_cases h : 1 ≤ ∑ p ∈ s, (p : ℝ)⁻¹
      · obtain ⟨Q, hQs, h1, h2⟩ := ih (fun p hp => hδ' p (mem_insert_of_mem hp)) h
        exact ⟨Q, hQs.trans (subset_insert _ _), h1, h2⟩
      · refine ⟨insert a s, Subset.rfl, hs, ?_⟩
        rw [sum_insert ha]; linarith [hδ' a (mem_insert_self _ _)]
  induction k generalizing S with
  | zero => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ k ih =>
    have h1le : 1 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      nlinarith
    obtain ⟨B, hBS, hBlo, hBhi⟩ := hmin hδ h1le
    have hsum' : (k : ℝ) * (1 + δ) ≤ ∑ p ∈ S \ B, (p : ℝ)⁻¹ := by
      have hpart : ∑ p ∈ S \ B, (p : ℝ)⁻¹ + ∑ p ∈ B, (p : ℝ)⁻¹ = ∑ p ∈ S, (p : ℝ)⁻¹ := sum_sdiff hBS
      push_cast at hsum; linarith
    obtain ⟨Q, hQsub, hQdisj, hQlo⟩ := ih (fun p hp => hδ p (Finset.mem_sdiff.mp hp).1) hsum'
    refine ⟨fun i => if i = k then B else Q i, fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · dsimp only; split_ifs with h
      · exact hBS
      · exact (hQsub i (by omega)).trans sdiff_subset
    · dsimp only; split_ifs with hi' hj'
      · exact (hij (hi'.trans hj'.symm)).elim
      · exact disjoint_left.mpr fun p hpB hpQ => (Finset.mem_sdiff.mp (hQsub j (by omega) hpQ)).2 hpB
      · exact disjoint_left.mpr fun p hpQ hpB => (Finset.mem_sdiff.mp (hQsub i (by omega) hpQ)).2 hpB
      · exact hQdisj i (by omega) j (by omega) hij
    · dsimp only; split_ifs with h
      · exact hBlo
      · exact hQlo i (by omega)

private def Rigid (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∩ B = A ∩ C → A ∩ B = B ∩ C → A = B ∧ B = C

private def UnionRigid (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B = A ∪ C → A ∪ B = B ∪ C → A = B ∧ B = C

private lemma lower_of_buckets {m X N : ℕ} {P : ℕ → Finset ℕ} {F : Finset (Finset ℕ)}
    (hX : 1 ≤ X) (hdisj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j))
    (hp : ∀ i < m, ∀ p ∈ P i, Nat.Prime p ∧ p ≤ X)
    (hmass : ∀ i < m, 1 ≤ ∑ p ∈ P i, (p : ℝ)⁻¹)
    (hN : X ^ m ≤ N) (hFsub : ∀ I ∈ F, I ⊆ range m) (hRigid : UnionRigid F) :
    (F.card : ℝ) ≤ Erdos856.f 3 N := by
  classical
  let val {I : Finset ℕ} (x : ∀ i ∈ I, ℕ) : ℕ := ∏ i ∈ I.attach, x i.1 i.2
  let sup {I : Finset ℕ} (x : ∀ i ∈ I, ℕ) : Finset ℕ := I.attach.image fun i => x i.1 i.2
  let bsup (s : Finset ℕ) : Finset ℕ := (range m).filter fun i => ∃ p ∈ P i, p ∈ s
  have hsup_mem {I : Finset ℕ} {x : ∀ i ∈ I, ℕ} {p : ℕ} :
      p ∈ sup x ↔ ∃ (i : ℕ) (hi : i ∈ I), x i hi = p := by
    simp only [sup, mem_image, mem_attach, true_and, Subtype.exists]
  have hhit {I : Finset ℕ} (hI : I ⊆ range m) {x : ∀ i ∈ I, ℕ} (hx : x ∈ I.pi P)
      {i : ℕ} (hi : i < m) {p : ℕ} (hpP : p ∈ P i) :
      p ∈ sup x ↔ ∃ hiI : i ∈ I, x i hiI = p := by
    rw [hsup_mem]; refine ⟨fun ⟨j, hj, hxp⟩ => ?_, fun ⟨hiI, hxp⟩ => ⟨i, hiI, hxp⟩⟩
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj j (mem_range.mp (hI hj)) i hi hne) (hxp ▸ mem_pi.mp hx j hj) hpP
    subst hji; exact ⟨hj, hxp⟩
  have hpf {I : Finset ℕ} (hI : I ⊆ range m) {x : ∀ i ∈ I, ℕ} (hx : x ∈ I.pi P) :
      (val x).primeFactors = sup x := by
    have hinj : ∀ a ∈ I.attach, ∀ b ∈ I.attach, x a.1 a.2 = x b.1 b.2 → a = b := fun a _ b _ h => by
      apply Subtype.ext; by_contra hne
      exact disjoint_left.mp (hdisj a.1 (mem_range.mp (hI a.2)) b.1 (mem_range.mp (hI b.2)) hne)
        (mem_pi.mp hx a.1 a.2) (h ▸ mem_pi.mp hx b.1 b.2)
    rw [show val x = ∏ p ∈ sup x, p from (prod_image (f := fun p => p) hinj).symm]
    exact Nat.primeFactors_prod fun p hp' => by
      obtain ⟨i, hi, rfl⟩ := hsup_mem.mp hp'
      exact (hp i (mem_range.mp (hI hi)) _ (mem_pi.mp hx i hi)).1
  have hpos {I : Finset ℕ} (hI : I ⊆ range m) {x : ∀ i ∈ I, ℕ} (hx : x ∈ I.pi P) : 0 < val x :=
    prod_pos fun i _ => (hp i.1 (mem_range.mp (hI i.2)) _ (mem_pi.mp hx i.1 i.2)).1.pos
  have hbsup_union (s t : Finset ℕ) : bsup (s ∪ t) = bsup s ∪ bsup t := by
    ext i; simp only [bsup, mem_filter, mem_union]
    exact ⟨fun ⟨hi, p, hpP, h⟩ => h.elim (fun h => Or.inl ⟨hi, p, hpP, h⟩) (fun h => Or.inr ⟨hi, p, hpP, h⟩),
      fun h => h.elim (fun ⟨hi, p, hpP, h⟩ => ⟨hi, p, hpP, Or.inl h⟩)
        (fun ⟨hi, p, hpP, h⟩ => ⟨hi, p, hpP, Or.inr h⟩)⟩
  have hbsup_eq {I : Finset ℕ} (hI : I ⊆ range m) {x : ∀ i ∈ I, ℕ} (hx : x ∈ I.pi P) :
      bsup (sup x) = I := by
    ext i; simp only [bsup, mem_filter]
    refine ⟨fun ⟨hi, p, hpP, hps⟩ => ((hhit hI hx (mem_range.mp hi) hpP).mp hps).1,
      fun hi => ⟨hI hi, x i hi, mem_pi.mp hx i hi, hsup_mem.mpr ⟨i, hi, rfl⟩⟩⟩
  let S := F.sigma fun I => I.pi P
  let A := S.image fun a => val a.2
  have hinj : Set.InjOn (fun a : Sigma (fun I : Finset ℕ => ∀ i ∈ I, ℕ) => val a.2) (S : Set _) := by
    rintro ⟨I, x⟩ hx ⟨J, y⟩ hy h
    obtain ⟨hI, hx'⟩ := mem_sigma.mp hx
    obtain ⟨hJ, hy'⟩ := mem_sigma.mp hy
    have ht := congrArg Nat.primeFactors h
    rw [hpf (hFsub I hI) hx', hpf (hFsub J hJ) hy'] at ht
    have hIJ := congrArg bsup ht
    rw [hbsup_eq (hFsub I hI) hx', hbsup_eq (hFsub J hJ) hy'] at hIJ
    subst hIJ; congr 1; funext i hi
    have hmem : x i hi ∈ sup y := ht ▸ hsup_mem.mpr ⟨i, hi, rfl⟩
    exact ((hhit (hFsub I hI) hy' (mem_range.mp (hFsub I hI hi)) (mem_pi.mp hx' i hi)).mp hmem).2.symm
  have hsubA : A ⊆ Icc 1 N := by
    intro n hn; obtain ⟨⟨I, x⟩, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨hI, hx'⟩ := mem_sigma.mp hx
    refine mem_Icc.mpr ⟨hpos (hFsub I hI) hx', ?_⟩
    calc val x ≤ X ^ I.attach.card :=
          prod_le_pow_card _ _ _ fun i _ => (hp i.1 (mem_range.mp (hFsub I hI i.2)) _ (mem_pi.mp hx' i.1 i.2)).2
      _ = X ^ I.card := by rw [card_attach]
      _ ≤ X ^ m := Nat.pow_le_pow_right hX ((card_le_card (hFsub I hI)).trans (by simp))
      _ ≤ N := hN
  have hfree : ¬ Erdos856.HasEqualLcmTuple 3 A := by
    rintro ⟨T, hTA, hTc, L, hlcm⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
    have hl1 : Nat.lcm a b = Nat.lcm a c :=
      (hlcm a (by simp) b (by simp) hab).trans (hlcm a (by simp) c (by simp) hac).symm
    have hl2 : Nat.lcm a b = Nat.lcm b c :=
      (hlcm a (by simp) b (by simp) hab).trans (hlcm b (by simp) c (by simp) hbc).symm
    have hsa := hTA (by simp : a ∈ ({a, b, c} : Finset ℕ))
    have hsb := hTA (by simp : b ∈ ({a, b, c} : Finset ℕ))
    have hsc := hTA (by simp : c ∈ ({a, b, c} : Finset ℕ))
    obtain ⟨⟨I, x⟩, hIx, rfl⟩ := mem_image.mp hsa
    obtain ⟨⟨J, y⟩, hJy, rfl⟩ := mem_image.mp hsb
    obtain ⟨⟨K, z⟩, hKz, rfl⟩ := mem_image.mp hsc
    obtain ⟨hI, hx⟩ := mem_sigma.mp hIx
    obtain ⟨hJ, hy⟩ := mem_sigma.mp hJy
    obtain ⟨hK, hz⟩ := mem_sigma.mp hKz
    have hlcm_pf {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
        (Nat.lcm u v).primeFactors = u.primeFactors ∪ v.primeFactors := by
      ext p; simp only [Nat.mem_primeFactors, mem_union, Nat.lcm_ne_zero hu hv, ne_eq,
        not_false_eq_true, and_true]
      exact ⟨fun ⟨hpr, hd⟩ => (hpr.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul u v))).imp
        (fun h => ⟨hpr, h, hu⟩) (fun h => ⟨hpr, h, hv⟩), fun h => h.elim
        (fun ⟨hpr, h, _⟩ => ⟨hpr, h.trans (Nat.dvd_lcm_left u v)⟩)
        (fun ⟨hpr, h, _⟩ => ⟨hpr, h.trans (Nat.dvd_lcm_right u v)⟩)⟩
    have hx0 := (hpos (hFsub I hI) hx).ne'
    have hy0 := (hpos (hFsub J hJ) hy).ne'
    have hz0 := (hpos (hFsub K hK) hz).ne'
    have h1 := congrArg Nat.primeFactors hl1
    have h2 := congrArg Nat.primeFactors hl2
    simp only [hlcm_pf hx0 hy0, hlcm_pf hx0 hz0, hlcm_pf hy0 hz0,
      hpf (hFsub I hI) hx, hpf (hFsub J hJ) hy, hpf (hFsub K hK) hz] at h1 h2
    have hb1 := congrArg bsup h1; have hb2 := congrArg bsup h2
    simp only [hbsup_union, hbsup_eq (hFsub I hI) hx, hbsup_eq (hFsub J hJ) hy,
      hbsup_eq (hFsub K hK) hz] at hb1 hb2
    obtain ⟨rfl, rfl⟩ := hRigid I hI J hJ K hK hb1 hb2
    refine hab (congrArg val (funext fun i => funext fun hi => ?_))
    have hxm : x i hi ∈ sup y ∪ sup z := h2 ▸ mem_union.mpr (Or.inl (hsup_mem.mpr ⟨i, hi, rfl⟩))
    have hym : y i hi ∈ sup x ∪ sup z := h1 ▸ mem_union.mpr (Or.inr (hsup_mem.mpr ⟨i, hi, rfl⟩))
    have him := mem_range.mp (hFsub I hI hi)
    rcases mem_union.mp hxm with hxy | hxz
    · exact ((hhit (hFsub I hI) hy him (mem_pi.mp hx i hi)).mp hxy).2.symm
    rcases mem_union.mp hym with hyx | hyz
    · exact ((hhit (hFsub I hI) hx him (mem_pi.mp hy i hi)).mp hyx).2
    · exact ((hhit (hFsub I hI) hz him (mem_pi.mp hx i hi)).mp hxz).2.symm.trans
        ((hhit (hFsub I hI) hz him (mem_pi.mp hy i hi)).mp hyz).2
  refine le_trans ?_ (Erdos856.sum_le_f hsubA hfree)
  rw [sum_image hinj, sum_sigma]
  calc (F.card : ℝ) = ∑ _I ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ I ∈ F, ∏ i ∈ I, ∑ p ∈ P i, (p : ℝ)⁻¹ :=
        sum_le_sum fun I hI => one_le_prod fun i hi => hmass i (mem_range.mp (hFsub I hI hi))
    _ = ∑ I ∈ F, ∑ x ∈ I.pi P, (val x : ℝ)⁻¹ := sum_congr rfl fun I _ => by
        rw [prod_sum]; exact sum_congr rfl fun x _ => by simp only [val, Nat.cast_prod, prod_inv_distrib]

/- ### 3. S₅-generated 75-set rigid base family on `range 10` (ports 9 and 8) -/

private def edges : ℕ → Fin 5 × Fin 5
  | 0 => (3, 4) | 1 => (2, 4) | 2 => (2, 3) | 3 => (1, 4) | 4 => (1, 3)
  | 5 => (1, 2) | 6 => (0, 4) | 7 => (0, 3) | 8 => (0, 2) | _ => (0, 1)

private def hasV (v : Fin 5) (e : ℕ) : Bool := (edges e).1 == v || (edges e).2 == v

private def idxPair (u v : Fin 5) : ℕ :=
  match min u.val v.val, max u.val v.val with
  | 3, 4 => 0 | 2, 4 => 1 | 2, 3 => 2 | 1, 4 => 3 | 1, 3 => 4
  | 1, 2 => 5 | 0, 4 => 6 | 0, 3 => 7 | 0, 2 => 8 | _, _ => 9

private def star (a : Fin 5) : Finset ℕ := (range 10).filter fun e => hasV a e
private def cut (a b : Fin 5) : Finset ℕ := (range 10).filter fun e => hasV a e != hasV b e
private def chair (a b c : Fin 5) : Finset ℕ :=
  (range 10).filter fun e => (hasV a e && hasV c e) || (!hasV a e && !(hasV b e && hasV c e))

private def base : Finset (Finset ℕ) :=
  (univ.image star) ∪
    (((univ ×ˢ univ).filter fun p : Fin 5 × Fin 5 => p.1 < p.2).image fun p => cut p.1 p.2) ∪
    (((univ ×ˢ (univ ×ˢ univ)).filter fun p : Fin 5 × Fin 5 × Fin 5 =>
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2).image fun p => chair p.1 p.2.1 p.2.2)

private lemma base_sub : ∀ A ∈ base, A ⊆ range 10 := by
  intro A hA
  simp only [base, mem_union, mem_image, mem_filter, mem_product, mem_univ, true_and] at hA
  rcases hA with (⟨a, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩ <;> exact filter_subset ..

private lemma base_fiber_card (v w : Bool) :
    (base.filter fun A => decide (9 ∈ A) = v ∧ decide (8 ∈ A) = w).card =
      (match v, w with | false, false => 11 | true, true => 24 | _, _ => 20) := by
  cases v <;> cases w <;> decide +kernel

private def edgeAct (σ : Equiv.Perm (Fin 5)) (e : ℕ) : ℕ :=
  if e < 10 then idxPair (σ (edges e).1) (σ (edges e).2) else e

private lemma edgeAct_spec (σ : Equiv.Perm (Fin 5)) :
    (∀ e, edgeAct σ⁻¹ (edgeAct σ e) = e) ∧
    (∀ e < 10, edgeAct σ e < 10 ∧ ∀ v : Fin 5, hasV (σ v) (edgeAct σ e) = hasV v e) := by
  have h1 : ∀ u v : Fin 5, u ≠ v →
      idxPair u v < 10 ∧ (edges (idxPair u v) = (u, v) ∨ edges (idxPair u v) = (v, u)) ∧
      ∀ w : Fin 5, hasV w (idxPair u v) = (w == u || w == v) := by decide
  have h2 : ∀ e ∈ range 10, (edges e).1 ≠ (edges e).2 ∧ idxPair (edges e).1 (edges e).2 = e ∧
      ∀ v : Fin 5, hasV v e = (v == (edges e).1 || v == (edges e).2) := by decide
  have hsym (u v : Fin 5) : idxPair u v = idxPair v u := by
    simp only [idxPair, min_comm, max_comm]
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · by_cases he : e < 10
    · obtain ⟨hne, hback, _⟩ := h2 e (mem_range.mpr he)
      obtain ⟨hlt, hed, _⟩ := h1 (σ (edges e).1) (σ (edges e).2) (σ.injective.ne hne)
      simp only [edgeAct, if_pos he, if_pos hlt]
      rcases hed with h | h <;> rw [h]
      · simpa using hback
      · rw [hsym]; simpa using hback
    · simp [edgeAct, he]
  · obtain ⟨hne, _, hhas⟩ := h2 e (mem_range.mpr he)
    obtain ⟨hlt, _, hhas'⟩ := h1 (σ (edges e).1) (σ (edges e).2) (σ.injective.ne hne)
    refine ⟨by simp [edgeAct, he, hlt], fun v => ?_⟩
    simp only [edgeAct, if_pos he, hhas' (σ v), hhas v]
    have hbeq (x y : Fin 5) : (σ x == σ y) = (x == y) := by
      by_cases h : x = y <;> simp [h]
    rw [hbeq, hbeq]

private def edgeEquiv (σ : Equiv.Perm (Fin 5)) : Equiv.Perm ℕ :=
  ⟨edgeAct σ, edgeAct σ⁻¹, (edgeAct_spec σ).1,
    fun e => by simpa using (edgeAct_spec σ⁻¹).1 e⟩

private lemma map_filter_edge (σ : Equiv.Perm (Fin 5)) (p q : ℕ → Bool)
    (hpq : ∀ e < 10, q (edgeAct σ e) = p e) :
    ((range 10).filter fun e => p e).map (edgeEquiv σ).toEmbedding = (range 10).filter fun e => q e := by
  ext e; simp only [Finset.mem_map, mem_filter, mem_range, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨x, ⟨hx, hpx⟩, he⟩ => ?_, fun ⟨he, hqe⟩ => ?_⟩
  · subst he
    have hlt := ((edgeAct_spec σ).2 x hx).1
    exact ⟨hlt, by rw [show edgeEquiv σ x = edgeAct σ x from rfl, hpq x hx]; exact hpx⟩
  · refine ⟨edgeAct σ⁻¹ e, ⟨((edgeAct_spec σ⁻¹).2 e he).1, ?_⟩, ?_⟩
    · have hinv : edgeAct σ (edgeAct σ⁻¹ e) = e := by simpa using (edgeAct_spec σ⁻¹).1 e
      rw [← hpq _ ((edgeAct_spec σ⁻¹).2 e he).1, hinv]; exact hqe
    · exact by simpa [edgeEquiv] using (edgeAct_spec σ⁻¹).1 e

private lemma map_base_mem (σ : Equiv.Perm (Fin 5)) {A : Finset ℕ} (hA : A ∈ base) :
    A.map (edgeEquiv σ).toEmbedding ∈ base := by
  have hhas (v : Fin 5) (e : ℕ) (he : e < 10) : hasV (σ v) (edgeAct σ e) = hasV v e :=
    ((edgeAct_spec σ).2 e he).2 v
  simp only [base, mem_union, mem_image, mem_filter, mem_product, mem_univ, true_and] at hA ⊢
  rcases hA with (⟨a, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b, c⟩, hne, rfl⟩
  · left; left; exact ⟨σ a, (map_filter_edge σ _ _ fun e he => hhas a e he).symm⟩
  · left; right
    have heq : (cut a b).map (edgeEquiv σ).toEmbedding = cut (σ a) (σ b) :=
      map_filter_edge σ _ _ fun e he => by simp only [hhas a e he, hhas b e he]
    rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with hlt | hgt
    · exact ⟨(σ a, σ b), hlt, heq.symm⟩
    · refine ⟨(σ b, σ a), hgt, ?_⟩
      rw [heq]; ext e; simp only [cut, mem_filter, bne_iff_ne, ne_comm]
  · right
    refine ⟨(σ a, σ b, σ c), ⟨σ.injective.ne hne.1, σ.injective.ne hne.2.1, σ.injective.ne hne.2.2⟩, ?_⟩
    exact (map_filter_edge σ _ _ fun e he => by simp only [hhas a e he, hhas b e he, hhas c e he]).symm

private def RigidAt (A : Finset ℕ) : Prop :=
  ∀ B ∈ base, ∀ C ∈ base, A ∩ B = A ∩ C → A ∩ B = B ∩ C → A = B ∧ B = C

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma rigid_star : RigidAt (star 0) := by unfold RigidAt; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma rigid_cut : RigidAt (cut 0 1) := by unfold RigidAt; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma rigid_chair : RigidAt (chair 0 1 2) := by unfold RigidAt; decide +kernel

private lemma base_rigid : Rigid base := by
  have hact (σ : Equiv.Perm (Fin 5)) {A : Finset ℕ} (hA : RigidAt A) :
      RigidAt (A.map (edgeEquiv σ).toEmbedding) := by
    intro B hB C hC h1 h2
    have hinv (X : Finset ℕ) :
        (X.map (edgeEquiv σ⁻¹).toEmbedding).map (edgeEquiv σ).toEmbedding = X := by
      ext e; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      have hrl (x : ℕ) : edgeEquiv σ (edgeEquiv σ⁻¹ x) = x := by
        simpa [edgeEquiv] using (edgeAct_spec σ⁻¹).1 x
      have hlr (x : ℕ) : edgeEquiv σ⁻¹ (edgeEquiv σ x) = x := (edgeAct_spec σ).1 x
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, he⟩ => by rw [← he, ← hy, hrl]; exact hz,
        fun he => ⟨edgeEquiv σ⁻¹ e, ⟨e, he, rfl⟩, hrl e⟩⟩
    rw [← hinv B, ← hinv C] at h1 h2 ⊢
    rw [← map_inter, ← map_inter, Finset.map_inj] at h1 h2
    rw [Finset.map_inj, Finset.map_inj]
    exact hA _ (map_base_mem σ⁻¹ hB) _ (map_base_mem σ⁻¹ hC) h1 h2
  have hhas (σ : Equiv.Perm (Fin 5)) (v : Fin 5) (e : ℕ) (he : e < 10) :
      hasV (σ v) (edgeAct σ e) = hasV v e := ((edgeAct_spec σ).2 e he).2 v
  intro A hA
  simp only [base, mem_union, mem_image, mem_filter, mem_product, mem_univ, true_and] at hA
  rcases hA with (⟨a, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨a, b, c⟩, ⟨hab, hac, hbc⟩, rfl⟩
  · let σ := Equiv.swap (0 : Fin 5) a
    have h0 : σ 0 = a := Equiv.swap_apply_left 0 a
    have hEq : (star 0).map (edgeEquiv σ).toEmbedding = star a :=
      map_filter_edge σ _ _ fun e he => by rw [← h0, hhas σ 0 e he]
    exact hEq ▸ hact σ rigid_star
  · let σ₁ := Equiv.swap (0 : Fin 5) a
    let σ := σ₁.trans (Equiv.swap (σ₁ 1) b)
    have h0 : σ 0 = a := by
      have : σ₁ 1 ≠ a := fun h => (by decide : (1 : Fin 5) ≠ 0) (σ₁.injective (h.trans (Equiv.swap_apply_left 0 a).symm))
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne this.symm hab.ne]
    have h1 : σ 1 = b := by simp [σ]
    have hEq : (cut 0 1).map (edgeEquiv σ).toEmbedding = cut a b :=
      map_filter_edge σ _ _ fun e he => by rw [← h0, ← h1, hhas σ 0 e he, hhas σ 1 e he]
    exact hEq ▸ hact σ rigid_cut
  · let σ₁ := Equiv.swap (0 : Fin 5) a
    let σ₂ := σ₁.trans (Equiv.swap (σ₁ 1) b)
    let σ := σ₂.trans (Equiv.swap (σ₂ 2) c)
    have h20 : σ₂ 0 = a := by
      have : σ₁ 1 ≠ a := fun h => (by decide : (1 : Fin 5) ≠ 0) (σ₁.injective (h.trans (Equiv.swap_apply_left 0 a).symm))
      simp [σ₂, σ₁, Equiv.swap_apply_of_ne_of_ne this.symm hab]
    have h21 : σ₂ 1 = b := by simp [σ₂]
    have h0 : σ 0 = a := by
      have : σ₂ 2 ≠ a := fun h => (by decide : (2 : Fin 5) ≠ 0) (σ₂.injective (h.trans h20.symm))
      simp [σ, h20, Equiv.swap_apply_of_ne_of_ne this.symm hac]
    have h1 : σ 1 = b := by
      have : σ₂ 2 ≠ b := fun h => (by decide : (2 : Fin 5) ≠ 1) (σ₂.injective (h.trans h21.symm))
      simp [σ, h21, Equiv.swap_apply_of_ne_of_ne this.symm hbc]
    have h2 : σ 2 = c := by simp [σ]
    have hEq : (chair 0 1 2).map (edgeEquiv σ).toEmbedding = chair a b c :=
      map_filter_edge σ _ _ fun e he => by
        rw [← h0, ← h1, ← h2, hhas σ 0 e he, hhas σ 1 e he, hhas σ 2 e he]
    exact hEq ▸ hact σ rigid_chair

/- ### 4. Two-port gluing via `addLeftEmbedding` -/

private def fiber (F : Finset (Finset ℕ)) (a : ℕ) (b : Bool) : Finset (Finset ℕ) :=
  F.filter fun A => decide (a ∈ A) = b

private def joinSet (a b : ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  p.1.erase a ∪ p.2.erase b

private def glue (F G : Finset (Finset ℕ)) (a b : ℕ) : Finset (Finset ℕ) :=
  ((F ×ˢ G).filter fun p => decide (a ∈ p.1) = !decide (b ∈ p.2)).image (joinSet a b)

private lemma erase_inj {F : Finset (Finset ℕ)} (hr : Rigid F) {A B : Finset ℕ}
    (hA : A ∈ F) (hB : B ∈ F) {a : ℕ} (he : A.erase a = B.erase a) : A = B := by
  have hanti {U V : Finset ℕ} (hU : U ∈ F) (hV : V ∈ F) (h : U ⊆ V) : U = V :=
    (hr U hU U hU V hV (by simp [inter_eq_left.mpr h]) (by simp [inter_eq_left.mpr h])).2
  have hsub {U V : Finset ℕ} (hUV : U.erase a = V.erase a) (ha : a ∉ U ∨ a ∈ V) : U ⊆ V := fun x hx => by
    by_cases hxa : x = a
    · subst hxa; exact ha.resolve_left (not_not_intro hx)
    · exact mem_of_mem_erase (hUV ▸ mem_erase.mpr ⟨hxa, hx⟩)
  by_cases ha : a ∈ A
  · exact (hanti hB hA (hsub he.symm (Or.inr ha))).symm
  · exact hanti hA hB (hsub he (Or.inl ha))

private lemma glue_props {P Q : Finset ℕ} {F G : Finset (Finset ℕ)} (hPQ : Disjoint P Q)
    (a b c : ℕ) (hF : ∀ A ∈ F, A.erase a ⊆ P) (hG : ∀ B ∈ G, B.erase b ⊆ Q)
    (hrF : Rigid F) (hrG : Rigid G) (hcQ : c ∈ Q) (hcb : c ≠ b) :
    Rigid (glue F G a b) ∧
    ∀ v : Bool, (fiber (glue F G a b) c v).card =
      (fiber F a false).card * (fiber (fiber G b true) c v).card +
        (fiber F a true).card * (fiber (fiber G b false) c v).card := by
  have hL {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ G) : joinSet a b (A, B) ∩ P = A.erase a := by
    ext x; simp only [joinSet, mem_inter, mem_union]
    exact ⟨fun ⟨hx, hP⟩ => hx.resolve_right fun h => disjoint_left.mp hPQ hP (hG B hB h),
      fun hx => ⟨Or.inl hx, hF A hA hx⟩⟩
  have hR {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ G) : joinSet a b (A, B) ∩ Q = B.erase b := by
    ext x; simp only [joinSet, mem_inter, mem_union]
    exact ⟨fun ⟨hx, hQ⟩ => hx.resolve_left fun h => disjoint_left.mp hPQ (hF A hA h) hQ,
      fun hx => ⟨Or.inr hx, hG B hB hx⟩⟩
  have hinj : Set.InjOn (joinSet a b) ((F ×ˢ G : Finset _) : Set _) := by
    rintro ⟨A, B⟩ hx ⟨C, D⟩ hy h
    obtain ⟨hA, hB⟩ := mem_product.mp hx; obtain ⟨hC, hD⟩ := mem_product.mp hy
    have hl := congrArg (· ∩ P) h; have hr := congrArg (· ∩ Q) h
    rw [hL hA hB, hL hC hD] at hl; rw [hR hA hB, hR hC hD] at hr
    exact Prod.ext (erase_inj hrF hA hC hl) (erase_inj hrG hB hD hr)
  have hlift {H : Finset (Finset ℕ)} (hrH : Rigid H) {x : ℕ} {A B C : Finset ℕ}
      (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H)
      (h1 : A.erase x ∩ B.erase x = A.erase x ∩ C.erase x)
      (h2 : A.erase x ∩ B.erase x = B.erase x ∩ C.erase x)
      (hb1 : (decide (x ∈ A) && decide (x ∈ B)) = (decide (x ∈ A) && decide (x ∈ C)))
      (hb2 : (decide (x ∈ A) && decide (x ∈ B)) = (decide (x ∈ B) && decide (x ∈ C))) :
      A = B ∧ B = C := by
    have mk (U V W Z : Finset ℕ) (he : U.erase x ∩ V.erase x = W.erase x ∩ Z.erase x)
        (hb : (decide (x ∈ U) && decide (x ∈ V)) = (decide (x ∈ W) && decide (x ∈ Z))) :
        U ∩ V = W ∩ Z := by
      ext y; simp only [mem_inter]
      by_cases hy : y = x
      · subst hy
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using iff_of_eq (congrArg (· = true) hb)
      · have hm : y ∈ U.erase x ∩ V.erase x ↔ y ∈ W.erase x ∩ Z.erase x := by rw [he]
        simpa [mem_erase, hy] using hm
    exact hrH A hA B hB C hC (mk A B A C h1 hb1) (mk A B B C h2 hb2)
  refine ⟨?_, fun v => ?_⟩
  · rintro _ hU _ hV _ hW huv huw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hU
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hV
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hW
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp; obtain ⟨hpA, hpB⟩ := mem_product.mp hp1
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq; obtain ⟨hqA, hqB⟩ := mem_product.mp hq1
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr; obtain ⟨hrA, hrB⟩ := mem_product.mp hr1
    have hproj (X Y T : Finset ℕ) : (X ∩ Y) ∩ T = (X ∩ T) ∩ (Y ∩ T) := by ext; simp only [mem_inter]; tauto
    have hl1 : p.1.erase a ∩ q.1.erase a = p.1.erase a ∩ r.1.erase a := by
      simpa only [hproj, hL hpA hpB, hL hqA hqB, hL hrA hrB] using congrArg (· ∩ P) huv
    have hl2 : p.1.erase a ∩ q.1.erase a = q.1.erase a ∩ r.1.erase a := by
      simpa only [hproj, hL hpA hpB, hL hqA hqB, hL hrA hrB] using congrArg (· ∩ P) huw
    have hr1' : p.2.erase b ∩ q.2.erase b = p.2.erase b ∩ r.2.erase b := by
      simpa only [hproj, hR hpA hpB, hR hqA hqB, hR hrA hrB] using congrArg (· ∩ Q) huv
    have hr2' : p.2.erase b ∩ q.2.erase b = q.2.erase b ∩ r.2.erase b := by
      simpa only [hproj, hR hpA hpB, hR hqA hqB, hR hrA hrB] using congrArg (· ∩ Q) huw
    have hbool : ∀ x y z : Bool, ((x && y) = (x && z) ∧ (x && y) = (y && z)) ∨
        ((!x && !y) = (!x && !z) ∧ (!x && !y) = (!y && !z)) := by decide
    have hboth : (p.1 = q.1 ∧ q.1 = r.1) ∧ (p.2 = q.2 ∧ q.2 = r.2) := by
      rcases hbool (decide (a ∈ p.1)) (decide (a ∈ q.1)) (decide (a ∈ r.1)) with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · obtain ⟨e1, e2⟩ := hlift hrF hpA hqA hrA hl1 hl2 b1 b2
        have hb' : decide (b ∈ p.2) = decide (b ∈ q.2) ∧ decide (b ∈ q.2) = decide (b ∈ r.2) := by
          have hn (x y : Bool) (h : x = !y) : y = !x := by simp [h]
          simp [hn _ _ hp2, hn _ _ hq2, hn _ _ hr2, e1, e2]
        exact ⟨⟨e1, e2⟩, hlift hrG hpB hqB hrB hr1' hr2' (by simp [hb'.1, hb'.2]) (by simp [hb'.1, hb'.2])⟩
      · have hb' (x y : Bool) (h : x = !y) : y = !x := by simp [h]
        obtain ⟨e1, e2⟩ := hlift hrG hpB hqB hrB hr1' hr2'
          (by simpa only [hb' _ _ hp2, hb' _ _ hq2, hb' _ _ hr2] using b1)
          (by simpa only [hb' _ _ hp2, hb' _ _ hq2, hb' _ _ hr2] using b2)
        have ha' : decide (a ∈ p.1) = decide (a ∈ q.1) ∧ decide (a ∈ q.1) = decide (a ∈ r.1) := by
          simp [hp2, hq2, hr2, e1, e2]
        exact ⟨hlift hrF hpA hqA hrA hl1 hl2 (by simp [ha'.1, ha'.2]) (by simp [ha'.1, ha'.2]), ⟨e1, e2⟩⟩
    exact ⟨congrArg (joinSet a b) (Prod.ext hboth.1.1 hboth.2.1),
      congrArg (joinSet a b) (Prod.ext hboth.1.2 hboth.2.2)⟩
  · rw [fiber, glue, filter_image, card_image_of_injOn
      (hinj.mono fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1)]
    have he : ((F ×ˢ G).filter fun p => decide (a ∈ p.1) = !decide (b ∈ p.2)).filter
        (fun p => decide (c ∈ joinSet a b p) = v) =
        (fiber F a false ×ˢ fiber (fiber G b true) c v) ∪
          (fiber F a true ×ˢ fiber (fiber G b false) c v) := by
      ext ⟨A, B⟩; simp only [fiber, mem_filter, mem_product, mem_union]
      by_cases hA : A ∈ F
      · have hca : c ∉ A.erase a := fun hm => disjoint_left.mp hPQ (hF A hA hm) hcQ
        have hm : c ∈ joinSet a b (A, B) ↔ c ∈ B := by
          simp only [joinSet, mem_union, hca, false_or, mem_erase]
          exact ⟨And.right, fun h => ⟨hcb, h⟩⟩
        simp only [hm, hA, true_and]
        cases decide (a ∈ A) <;> cases decide (b ∈ B) <;> simp
      · simp [hA]
    have hd : Disjoint (fiber F a false ×ˢ fiber (fiber G b true) c v)
        (fiber F a true ×ˢ fiber (fiber G b false) c v) :=
      disjoint_left.mpr fun p hp hq =>
        Bool.false_ne_true ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
          (mem_filter.mp (mem_product.mp hq).1).2)
    rw [he, card_union_of_disjoint hd, card_product, card_product]

private lemma exists_family (j : ℕ) :
    ∃ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ range (8 * j + 1)) ∧ 36 ^ j ≤ F.card ∧ UnionRigid F := by
  have hstep : ∀ n (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ range (n + 1)) → Rigid F →
      ∃ G : Finset (Finset ℕ), (∀ A ∈ G, A ⊆ range (n + 8 + 1)) ∧ Rigid G ∧
        (fiber G (n + 8) false).card = 20 * (fiber F n false).card + 11 * (fiber F n true).card ∧
        (fiber G (n + 8) true).card = 24 * (fiber F n false).card + 20 * (fiber F n true).card := by
    intro n F hF hrF
    let e := addLeftEmbedding n
    let B := base.image (Finset.map e)
    let P := range n
    let Q := (range 10).map e
    have hPQ : Disjoint P Q := disjoint_left.mpr fun x hxP hxQ => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxQ; have := mem_range.mp hxP; simp [e] at this
    have hF' (A : Finset ℕ) (hA : A ∈ F) : A.erase n ⊆ P := fun x hx => by
      have hne := (mem_erase.mp hx).1; have hlt := mem_range.mp (hF A hA (mem_of_mem_erase hx))
      exact mem_range.mpr (by omega)
    have hB' (A : Finset ℕ) (hA : A ∈ B) : A.erase (n + 9) ⊆ Q := by
      obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
      exact (erase_subset ..).trans (map_subset_map.mpr (base_sub A' hA'))
    have hrB : Rigid B := by
      rintro _ hU _ hV _ hW h1 h2
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hU; obtain ⟨C, hC, rfl⟩ := mem_image.mp hV
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hW
      simp only [← map_inter, Finset.map_inj] at h1 h2
      obtain ⟨rfl, rfl⟩ := base_rigid A hA C hC D hD h1 h2; exact ⟨rfl, rfl⟩
    have hcnt (v w : Bool) : (fiber (fiber B (n + 9) v) (n + 8) w).card =
        (match v, w with | false, false => 11 | true, true => 24 | _, _ => 20) := by
      have hfeq : fiber (fiber B (n + 9) v) (n + 8) w =
          (base.filter fun A => decide (9 ∈ A) = v ∧ decide (8 ∈ A) = w).image (Finset.map e) := by
        ext U; simp only [B, fiber, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨⟨A, hA, rfl⟩, hv⟩, hw⟩
          have hm9 : n + 9 ∈ A.map e ↔ 9 ∈ A := by simp [e]
          have hm8 : n + 8 ∈ A.map e ↔ 8 ∈ A := by simp [e]
          exact ⟨A, ⟨hA, by simpa only [hm9] using hv, by simpa only [hm8] using hw⟩, rfl⟩
        · rintro ⟨A, ⟨hA, hv, hw⟩, rfl⟩
          have hm9 : n + 9 ∈ A.map e ↔ 9 ∈ A := by simp [e]
          have hm8 : n + 8 ∈ A.map e ↔ 8 ∈ A := by simp [e]
          exact ⟨⟨⟨A, hA, rfl⟩, by simpa only [hm9] using hv⟩, by simpa only [hm8] using hw⟩
      rw [hfeq, card_image_of_injective _ (map_injective e), base_fiber_card]
    have h8Q : n + 8 ∈ Q := Finset.mem_map.mpr ⟨8, by decide, rfl⟩
    obtain ⟨hrG, hfc⟩ := glue_props hPQ n (n + 9) (n + 8) hF' hB' hrF hrB h8Q (by omega)
    refine ⟨glue F B n (n + 9), fun U hU => ?_, hrG, ?_, ?_⟩
    · obtain ⟨⟨X, Y⟩, hp, rfl⟩ := mem_image.mp hU
      obtain ⟨hX, hY⟩ := mem_product.mp (mem_filter.mp hp).1
      intro x hx; rcases mem_union.mp hx with hx | hx
      · exact mem_range.mpr (by have := mem_range.mp (hF' X hX hx); omega)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hB' Y hY hx)
        have hne : n + y ≠ n + 9 := (mem_erase.mp hx).1
        have hlt : y < 10 := mem_range.mp hy
        exact mem_range.mpr (by simp [e]; omega)
    · rw [hfc false, hcnt true false, hcnt false false]; dsimp only; omega
    · rw [hfc true, hcnt true true, hcnt false true]; dsimp only; omega
  have hwt : ∀ j, ∃ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ range (8 * j + 1)) ∧ Rigid F ∧
      3 * 36 ^ j ≤ 3 * (fiber F (8 * j) false).card + 2 * (fiber F (8 * j) true).card := by
    intro j; induction j with
    | zero => exact ⟨{∅}, by simp, fun A hA B hB C hC _ _ => by simp_all, by decide⟩
    | succ j ih =>
      obtain ⟨F, hF, hrF, hW⟩ := ih
      obtain ⟨G, hG, hrG, h0, h1⟩ := hstep (8 * j) F hF hrF
      rw [show 8 * (j + 1) = 8 * j + 8 by omega]
      exact ⟨G, hG, hrG, by rw [h0, h1, pow_succ]; omega⟩
  obtain ⟨F, hF, hrF, hW⟩ := hwt j
  have hcard : 36 ^ j ≤ F.card := by
    have hadd : (fiber F (8 * j) false).card + (fiber F (8 * j) true).card = F.card := by
      simpa [fiber] using card_filter_add_card_filter_not (s := F) (p := fun A => 8 * j ∉ A)
    omega
  let U := range (8 * j + 1)
  have hcomp_inj : Set.InjOn (fun A : Finset ℕ => U \ A) (F : Set _) := fun A hA B hB h => by
    have := congrArg (U \ ·) h
    dsimp only at this
    rwa [Finset.sdiff_sdiff_eq_self (hF A hA), Finset.sdiff_sdiff_eq_self (hF B hB)] at this
  refine ⟨F.image (U \ ·), fun A hA => ?_, by rw [card_image_of_injOn hcomp_inj]; exact hcard, ?_⟩
  · obtain ⟨B, _, rfl⟩ := mem_image.mp hA; exact sdiff_subset
  · rintro _ hA' _ hB' _ hC' h1 h2
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
    have hs (X Y : Finset ℕ) : U \ (X ∩ Y) = (U \ X) ∪ (U \ Y) := by
      ext x; simp only [Finset.mem_sdiff, mem_inter, mem_union]; tauto
    rw [← hs, ← hs] at h1 h2
    have h1' := congrArg (U \ ·) h1; have h2' := congrArg (U \ ·) h2
    rw [Finset.sdiff_sdiff_eq_self (inter_subset_left.trans (hF A hA)),
      Finset.sdiff_sdiff_eq_self (inter_subset_left.trans (hF A hA))] at h1'
    rw [Finset.sdiff_sdiff_eq_self (inter_subset_left.trans (hF A hA)),
      Finset.sdiff_sdiff_eq_self (inter_subset_left.trans (hF B hB))] at h2'
    obtain ⟨rfl, rfl⟩ := hrF A hA B hB C hC h1' h2'
    exact ⟨rfl, rfl⟩

end Erdos856ThreeLowerShort

theorem OMA.solution : type_of% @Erdos856.erdos_856.variants.tang_zhang_three_lower := by
  open Erdos856ThreeLowerShort in
  intro ε hε
  set D : ℝ := (49 / 400 : ℝ) * Real.log 36 - Real.log 1.551
  have hD : 0 < D := by
    have h1 : (1.551 : ℝ) ^ 8 ≤ 33.49 := by norm_num
    have h2 : (33.49 : ℝ) ^ 50 < (36 : ℝ) ^ 49 := by norm_num
    have h : (1.551 : ℝ) ^ (8 * 50 : ℕ) < (36 : ℝ) ^ 49 := by
      rw [pow_mul]; exact (pow_le_pow_left₀ (by norm_num) h1 _).trans_lt h2
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hlog
    have h551 : (1.551 : ℝ) = 1551 / 1000 := by norm_num
    dsimp only [D]; rw [h551]; norm_num at hlog; linarith
  set C : ℝ := 1 + ∑ p ∈ Icc (1 : ℕ) 199, (p : ℝ)⁻¹
  set A : ℝ := (10000 / 51 : ℝ) * (C + Real.log 2 + 201 / 200)
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop (max 20000 (max A (Real.log 36 / D)))]
    with N hN hT
  set t := Real.log (Real.log (N : ℝ))
  have ht : 20000 ≤ t := (le_max_left _ _).trans hT
  have hA : A ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hG : Real.log 36 / D ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hLN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set L := Real.exp ((99 / 100 : ℝ) * t)
  set X := ⌊Real.exp L⌋₊
  have hL : 4 ≤ L := by linarith [Real.add_one_le_exp ((99 / 100 : ℝ) * t)]
  have hHalf : 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
  have hXl : Real.exp (L / 2) ≤ X := by
    have hlt := Nat.lt_floor_add_one (Real.exp L)
    change Real.exp L < (X : ℝ) + 1 at hlt
    have hEq : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [hEq] at hlt
    nlinarith [mul_nonneg (sub_nonneg.mpr hHalf) (show 0 ≤ Real.exp (L / 2) + 1 by positivity)]
  have hX : 2 ≤ X := by exact_mod_cast hHalf.trans hXl
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLogX : Real.log (X : ℝ) ≤ L := by
    simpa [Real.log_exp] using Real.log_le_log hX0 (Nat.floor_le (Real.exp_pos _).le)
  have hLogLogX : (99 / 100 : ℝ) * t - Real.log 2 ≤ Real.log (Real.log (X : ℝ)) := by
    have h1 : L / 2 ≤ Real.log (X : ℝ) := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXl
    have h2 := Real.log_le_log (div_pos (Real.exp_pos _) two_pos) h1
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2; exact h2
  set j := ⌊(49 / 400 : ℝ) * t⌋₊
  set m := 8 * j + 1
  have hjle : (j : ℝ) ≤ (49 / 400 : ℝ) * t := Nat.floor_le (by positivity)
  have hjlt : (49 / 400 : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : (m : ℝ) ≤ (49 / 50 : ℝ) * t + 1 := by simp only [m]; push_cast; linarith
  have hMass : (m : ℝ) * (1 + 1 / 200) ≤ Real.log (Real.log (X : ℝ)) - C := by
    have h1 := mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 1 + 1 / 200)
    linarith [show (10000 / 51 : ℝ) * (C + Real.log 2 + 201 / 200) ≤ t from hA]
  have hPow : X ^ m ≤ N := by
    have hQuad : t ≤ (t / 100) ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ t by linarith)]
    have heQ : (t / 100) ^ 2 / 2 ≤ Real.exp (t / 100) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 100 by linarith) 3
      norm_num [Finset.sum_range_succ] at this; linarith
    have hmExp : (m : ℝ) ≤ Real.exp (t / 100) := (by linarith : (m : ℝ) ≤ t).trans (hQuad.trans heQ)
    have hlogP : (m : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
      calc (m : ℝ) * Real.log (X : ℝ) ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_left hLogX (by positivity)
        _ ≤ Real.exp (t / 100) * L := mul_le_mul_of_nonneg_right hmExp (Real.exp_pos _).le
        _ = Real.exp t := by simp only [L]; rw [← Real.exp_add]; congr 1; ring
        _ = Real.log (N : ℝ) := Real.exp_log hLN
    have hr : (X : ℝ) ^ m ≤ N :=
      (Real.log_le_log_iff (pow_pos hX0 m) (by positivity)).mp (by rw [Real.log_pow]; exact hlogP)
    exact_mod_cast hr
  have hRate : Real.log (N : ℝ) ^ (Real.log 1.551 - ε) ≤ (36 : ℝ) ^ j := by
    have hl36 : 0 < Real.log (36 : ℝ) := Real.log_pos (by norm_num)
    have hTG : Real.log 36 ≤ t * D := (div_le_iff₀ hD).mp hG
    have hfl := (mul_lt_mul_of_pos_right hjlt hl36).le
    have hj36 : t * Real.log 1.551 ≤ (j : ℝ) * Real.log 36 := by dsimp only [D] at hTG; nlinarith
    rw [Real.rpow_def_of_pos hLN, show (36 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 36) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (sub_le_self _ hε.le) (by linarith)).trans hj36)
  let S := ((Icc 1 X).filter Nat.Prime).filter (200 ≤ ·)
  have hSmass : (m : ℝ) * (1 + 1 / 200) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have hfull := prime_harmonic_lower hX
    have hsplit : ∑ p ∈ S, (p : ℝ)⁻¹ + ∑ p ∈ ((Icc 1 X).filter Nat.Prime).filter (fun p => ¬200 ≤ p), (p : ℝ)⁻¹ =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ :=
      sum_filter_add_sum_filter_not _ (200 ≤ ·) _
    have hsm : ∑ p ∈ ((Icc 1 X).filter Nat.Prime).filter (fun p => ¬200 ≤ p), (p : ℝ)⁻¹ ≤
        ∑ p ∈ Icc (1 : ℕ) 199, (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => by
        have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have h2 := (mem_filter.mp hp).2
        exact mem_Icc.mpr ⟨h1, by omega⟩) fun _ _ _ => by positivity
    linarith
  have hSδ : ∀ p ∈ S, (p : ℝ)⁻¹ ≤ (1 / 200 : ℝ) := fun p hp => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2)
  obtain ⟨P, hPsub, hPdisj, hPmass⟩ := greedy_buckets m hSδ (by norm_num) hSmass
  obtain ⟨F, hFsub, hFcard, hFrigid⟩ := exists_family j
  have hFcardR : (36 : ℝ) ^ j ≤ F.card := by exact_mod_cast hFcard
  refine hRate.trans (hFcardR.trans (lower_of_buckets (by omega) hPdisj ?_ hPmass hPow hFsub hFrigid))
  intro i hi p hp
  have hh := mem_filter.mp (mem_filter.mp (hPsub i hi hp)).1
  exact ⟨hh.2, (mem_Icc.mp hh.1).2⟩
