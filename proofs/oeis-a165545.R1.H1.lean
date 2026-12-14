import OMAReductions.R_oeis_a165545_R1

-- Step oeis-a165545.R1.H1: hypothesis H1 of reduction oeis-a165545.R1
-- Credit: @YevhenDiachenko0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a165545.lean (author @muhuuh)
-- The merged proof of the full statement (not D-finite) is copied unchanged below, except that its final
-- theorem is dropped; A165545Proof.not_dfinite is used instead.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a165545.R1.lean (author @tarnhold)
-- The recurrence-to-ODE lemma int_precursive_implies_dfinite and its helpers are copied from the reduction
-- (namespace W23A165545); the tail follows the reduction's own lemma necessity_of_hyps.

/-!
# A165545: the generating function of `Av(2341, 3421)` is not D-finite

Mathematics: Paul Zinn-Justin, *`q`-Difference Equations for two classes of Pattern Avoiding
Permutations*, arXiv:2608.09078v2, Theorem 1.2 (the class `D^(2) = Av(4123, 4312)`), Sections 2 and 4.
`A165545` counts the inverse class `Av(2341, 3421)`.

The insertion-encoding and Taylor-series parts are adapted from the merged proof
`proofs/oeis-a257562.lean` (Michael Siebert; LTS wiki decls 657295 `blocks`, 657297 `taylor`,
657298 `insertion_weights`), which treats the companion class `D^(3)`.

Outline.
* Inserting a new maximum gives a generating tree with states `(k, l)` (Proposition 2.2 of the paper);
  the refined counts satisfy the cleared recurrence `refinedCoeff_cleared` and the kernel equation
  `kernel_equation`.
* With `z = t/(1+t)^2` the kernel method gives a first-order `q`-difference equation (`phi_relation`),
  solved by an infinite product `orbP` and an infinite sum `orbQ`; this gives `genF_formula`:
  near `t = 0`, `D(z) = Efun t W` with `W` the small root of `W^2 + b(t) W + t^3 = 0`.
* The variable `u` with `t = (u^2 + t0)/(1 + t0 u^2)` uniformizes the square root `W` over the unit
  disc (`Tm`, `Wm`); `Eu u = Efun (Tm u) (Wm u)` is meromorphic on the `u`-disc (`orbit_local`).
* At every zero of `F_N(t) = 1 + b(t) t^(2N) + t^(4N+3)` on the other sheet, `Eu` has a pole
  (`Eu_pole`); such zeros exist for infinitely many `N` (`exists_zero_FN`, by the maximum modulus
  principle).
* A linear ODE with polynomial coefficients would hold for `Eu` on the whole `u`-disc and forces the
  leading coefficient to vanish at every such pole (`obstruction`), which is impossible
  (`not_dfinite`).
-/

open scoped BigOperators Topology
open Filter Set

noncomputable section

namespace A165545Proof

open OMA.S_oeis_a165545

/-! ## Inverse symmetry: `A165545` counts `Av(4123, 4312)` -/

theorem contains_symm_of {n : ℕ} (σ : Equiv.Perm (Fin n)) {p q : Fin 4 → Fin 4}
    (hqp : ∀ a, q (p a) = a) (h : Contains σ q) : Contains σ.symm p := by
  obtain ⟨g, hg, hord⟩ := h
  refine ⟨fun c => σ (g (p c)), ?_, ?_⟩
  · intro c d hcd
    have : q (p c) < q (p d) := by rw [hqp, hqp]; exact hcd
    exact (hord (p c) (p d)).2 this
  · intro c d
    simp only [Equiv.symm_apply_apply]
    exact hg.lt_iff_lt

theorem contains_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {p q : Fin 4 → Fin 4}
    (hpq : ∀ a, p (q a) = a) (hqp : ∀ a, q (p a) = a) :
    Contains σ.symm p ↔ Contains σ q := by
  constructor
  · intro h
    have := contains_symm_of σ.symm hpq h
    simpa using this
  · exact contains_symm_of σ hqp

theorem a_eq_inverse_class (n : ℕ) :
    a n = {τ : Equiv.Perm (Fin n) | ¬ Contains τ ![3, 0, 1, 2] ∧ ¬ Contains τ ![3, 2, 0, 1]}.ncard := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), Contains σ ![1, 2, 3, 0] ↔ Contains σ.symm ![3, 0, 1, 2] :=
    fun σ => (contains_symm_iff σ (by decide) (by decide)).symm
  have h2 : ∀ σ : Equiv.Perm (Fin n), Contains σ ![2, 3, 1, 0] ↔ Contains σ.symm ![3, 2, 0, 1] :=
    fun σ => (contains_symm_iff σ (by decide) (by decide)).symm
  unfold a
  rw [← Set.ncard_image_of_injective _ (Equiv.symm_bijective (α := Fin n)).injective]
  congr 1
  ext τ
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨σ, ⟨hσ1, hσ2⟩, rfl⟩
    exact ⟨(h1 σ).not.mp hσ1, (h2 σ).not.mp hσ2⟩
  · rintro ⟨hτ1, hτ2⟩
    refine ⟨τ.symm, ⟨?_, ?_⟩, by simp⟩
    · rw [h1]; simpa using hτ1
    · rw [h2]; simpa using hτ2

/-! ## Avoidance as a property of quadruples -/

def forbiddenTriple {α : Type*} [LT α] (u v w : α) : Prop :=
  (u < v ∧ v < w) ∨ (v < w ∧ w < u)

def forbiddenQuad {α : Type*} [LT α] (x u v w : α) : Prop :=
  u < x ∧ v < x ∧ w < x ∧ forbiddenTriple u v w

def avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ forbiddenQuad (σ i) (σ j) (σ k) (σ l)

def suffixOK {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : ℕ) : Prop :=
  ∀ i j k : Fin n, b ≤ i.val → i < j → j < k → ¬ forbiddenTriple (σ i) (σ j) (σ k)

theorem strictMono_four {n : ℕ} {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    StrictMono ![i, j, k, l] := by
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  intro a
  fin_cases a <;> simpa

theorem contains_4123 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Contains τ ![3, 0, 1, 2] ↔ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
      τ j < τ k ∧ τ k < τ l ∧ τ l < τ i := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide),
      (h 1 2).2 (by decide), (h 2 3).2 (by decide), (h 3 0).2 (by decide)⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, a1, a2, a3⟩
    refine ⟨![i, j, k, l], strictMono_four hij hjk hkl, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.isValue] <;> omega

theorem contains_4312 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Contains τ ![3, 2, 0, 1] ↔ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
      τ k < τ l ∧ τ l < τ j ∧ τ j < τ i := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide),
      (h 2 3).2 (by decide), (h 3 1).2 (by decide), (h 1 0).2 (by decide)⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, a1, a2, a3⟩
    refine ⟨![i, j, k, l], strictMono_four hij hjk hkl, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.isValue] <;> omega

theorem avoids_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    avoids τ ↔ ¬ Contains τ ![3, 0, 1, 2] ∧ ¬ Contains τ ![3, 2, 0, 1] := by
  rw [contains_4123, contains_4312]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, k, l, hij, hjk, hkl, a1, a2, a3⟩
      exact h i j k l hij hjk hkl ⟨a1.trans (a2.trans a3), a2.trans a3, a3, Or.inl ⟨a1, a2⟩⟩
    · rintro ⟨i, j, k, l, hij, hjk, hkl, a1, a2, a3⟩
      exact h i j k l hij hjk hkl ⟨a3, a1.trans (a2.trans a3), a2.trans a3, Or.inr ⟨a1, a2⟩⟩
  · rintro ⟨h1, h2⟩ i j k l hij hjk hkl ⟨hx, hy, hz, hq⟩
    rcases hq with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact h1 ⟨i, j, k, l, hij, hjk, hkl, b1, b2, hz⟩
    · exact h2 ⟨i, j, k, l, hij, hjk, hkl, b1, b2, hx⟩

/-! ## Insertion of a new maximum (after Siebert's `oeis-a257562` proof, LTS wiki) -/

def insertMax {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans (σ.optionCongr.trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] theorem insertMax_at {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    insertMax p σ p = Fin.last n := by simp [insertMax]

@[simp] theorem insertMax_old {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertMax p σ (p.succAbove i) = (σ i).castSucc := by simp [insertMax]

theorem insertMax_injective {n : ℕ} :
    Function.Injective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => insertMax x.1 x.2) := by
  rintro ⟨p,σ⟩ ⟨q,τ⟩ h
  have hpq : p = q := (insertMax q τ).injective (by simpa using congrArg (fun e => e p) h.symm)
  subst q
  congr 1
  ext i
  exact congrArg Fin.val (Fin.castSucc_injective _ (by simpa using congrArg (fun e => e (p.succAbove i)) h))

theorem insertMax_surjective {n : ℕ} :
    Function.Surjective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => insertMax x.1 x.2) := by
  intro θ
  let p := θ.symm (Fin.last n)
  have hp : θ p = Fin.last n := θ.apply_symm_apply _
  let e := (finSuccEquiv' p).symm.trans (θ.trans (finSuccEquiv' (Fin.last n)))
  have he : e none = none := by simp [e, hp]
  refine ⟨(p, e.removeNone), ?_⟩
  apply Equiv.ext
  refine Fin.succAboveCases p ?_ fun i => ?_
  · simp [hp]
  · change insertMax p e.removeNone (p.succAbove i) = θ (p.succAbove i)
    have hsome : ∃ j, e (some i) = some j := by
      cases hj : e (some i) with
      | none => exact (Option.some_ne_none i (e.injective (hj.trans he.symm))).elim
      | some j => exact ⟨j,rfl⟩
    have hi := e.removeNone_some hsome
    have hi' := congrArg (finSuccEquiv' (Fin.last n)).symm hi
    simpa [e] using hi'

theorem insertMax_avoids {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    avoids (insertMax p σ) ↔ avoids σ ∧ suffixOK σ p.val := by
  have htop (i : Fin n) : (σ i).castSucc < Fin.last n := Fin.castSucc_lt_last _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j k l hi hj hk
      simpa only [insertMax_old, forbiddenQuad, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using
        h (p.succAbove i) (p.succAbove j) (p.succAbove k) (p.succAbove l)
          ((Fin.strictMono_succAbove p) hi) ((Fin.strictMono_succAbove p) hj) ((Fin.strictMono_succAbove p) hk)
    · intro i j k hi hj hk
      have hp : p < p.succAbove i := (Fin.lt_succAbove_iff_le_castSucc _ _).2 hi
      simpa only [insertMax_at, insertMax_old, forbiddenQuad, forbiddenTriple,
        Fin.castSucc_lt_castSucc_iff, htop, true_and] using
        h p (p.succAbove i) (p.succAbove j) (p.succAbove k)
          hp ((Fin.strictMono_succAbove p) hj) ((Fin.strictMono_succAbove p) hk)
  · rintro ⟨hσ,hs⟩ i j k l hi hj hk hbad
    have hjp : j ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.1)
    have hkp : k ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.2.1)
    have hlp : l ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.2.2.1)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hkp
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hlp
    rw [Fin.succAbove_lt_succAbove_iff] at hj hk
    by_cases hip : i = p
    · subst i
      have h := hs j k l ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hi) hj hk
      exact h (by simpa only [insertMax_old, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using hbad.2.2.2)
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
      rw [Fin.succAbove_lt_succAbove_iff] at hi
      apply hσ i j k l hi hj hk
      simpa only [insertMax_old, forbiddenQuad, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using hbad

/-! ## The suffix in `Av(123, 312)`: a decreasing block, the peak, a decreasing block -/

/-- The suffix from `s` has its maximum at `m`, decreases before and after `m`, and no value
after the peak lies strictly between two values before it. -/
def blocks {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : ℕ) (m : Fin n) : Prop :=
  s ≤ m.val ∧
  (∀ i j : Fin n, s ≤ i.val → i < j → j < m → σ j < σ i) ∧
  (∀ i j : Fin n, m ≤ i → i < j → σ j < σ i) ∧
  (∀ i : Fin n, s ≤ i.val → i < m → σ i < σ m) ∧
  (∀ i j k : Fin n, s ≤ i.val → i < j → j < m → m < k → ¬ (σ j < σ k ∧ σ k < σ i))

theorem suffixOK_of_blocks {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hb : blocks σ s m) : suffixOK σ s := by
  obtain ⟨hs,hpre,hpost,hmax,hgap⟩ := hb
  intro i j k hi hij hjk hbad
  have hj : s ≤ j.val := hi.trans (Fin.le_iff_val_le_val.mp hij.le)
  rcases le_or_gt m i with hm | hm
  · have H₁ := hpost i j hm hij
    have H₂ := hpost j k (hm.trans hij.le) hjk
    simp only [forbiddenTriple] at hbad
    omega
  · rcases le_or_gt m j with hm' | hm'
    · have H₃ := hpost j k hm' hjk
      simp only [forbiddenTriple] at hbad
      omega
    · rcases le_or_gt m k with hm'' | hm''
      · have H₁ := hpre i j hi hij hm'
        rcases eq_or_lt_of_le hm'' with heq | hlt
        · subst heq
          have H₂ := hmax i hi hm
          simp only [forbiddenTriple] at hbad
          omega
        · have H₂ := hgap i j k hi hij hm' hlt
          simp only [forbiddenTriple] at hbad
          rcases hbad with hb | hb
          · omega
          · exact H₂ hb
      · have H₁ := hpre i j hi hij hm'
        have H₂ := hpre j k hj hjk hm''
        simp only [forbiddenTriple] at hbad
        omega

theorem blocks_of_suffixOK_of_peak {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hs : s ≤ m.val) (hb : suffixOK σ s) (hm : ∀ i : Fin n, s ≤ i.val → σ i ≤ σ m) :
    blocks σ s m := by
  have hlt (i : Fin n) (hi : s ≤ i.val) (hne : i ≠ m) : σ i < σ m :=
    lt_of_le_of_ne (hm i hi) (fun h => hne (σ.injective h))
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · intro i j hi hij hjm
    have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hb i j m hi hij hjm (Or.inl ⟨h,hlt j (hi.trans (Fin.le_iff_val_le_val.mp hij.le)) hjm.ne⟩)).elim
    · exact h
  · intro i j hmi hij
    have hjm : m < j := hmi.trans_lt hij
    rcases eq_or_lt_of_le hmi with rfl | hmi
    · exact hlt j (hs.trans (Fin.le_iff_val_le_val.mp hjm.le)) hjm.ne'
    · have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hb m i j hs hmi hij (Or.inr
          ⟨h,hlt j (hs.trans (Fin.le_iff_val_le_val.mp hjm.le)) hjm.ne'⟩)).elim
      · exact h
  · intro i hi him
    exact hlt i hi him.ne
  · intro i j k hi hij hjm hmk hbad
    exact hb i j k hi hij (hjm.trans hmk) (Or.inr hbad)

theorem blocks_peak {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hb : blocks σ s m) (i : Fin n) (hi : s ≤ i.val) : σ i ≤ σ m := by
  rcases lt_trichotomy i m with h | rfl | h
  · exact (hb.2.2.2.1 i hi h).le
  · rfl
  · exact (hb.2.2.1 m i le_rfl h).le

theorem suffixOK_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) : Monotone (suffixOK σ) := by
  intro s t hst hs i j k hi hij hjk
  exact hs i j k (hst.trans hi) hij hjk

theorem suffixOK_last {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : suffixOK σ n := by
  intro i j k hi hij hjk
  exfalso
  have := i.isLt
  have := k.isLt
  omega

def suffixStart {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ℕ :=
  by classical exact Nat.find ⟨n, suffixOK_last σ⟩

theorem suffixOK_iff {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (s : ℕ) :
    suffixOK σ s ↔ suffixStart σ ≤ s := by
  classical
  unfold suffixStart
  constructor
  · exact Nat.find_min' (p := suffixOK σ) _
  · exact fun h => suffixOK_mono σ h (Nat.find_spec (p := suffixOK σ) _)

theorem suffixStart_le {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : suffixStart σ ≤ n :=
  (suffixOK_iff σ n).mp (suffixOK_last σ)

theorem suffix_peak_exists {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    ∃ m : Fin (n+1), blocks σ (suffixStart σ) m := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => suffixStart σ ≤ i.val)
  have hlast : Fin.last n ∈ S := by simp [S, suffixStart_le]
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun i => σ i) ⟨_, hlast⟩
  have hs : suffixStart σ ≤ m.val := (Finset.mem_filter.mp hm).2
  exact ⟨m, blocks_of_suffixOK_of_peak hs ((suffixOK_iff σ _).mpr le_rfl)
    (fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))⟩

def suffixPeak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) := (suffix_peak_exists σ).choose

def state {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ℕ × ℕ :=
  (n - (suffixPeak σ).val, (suffixPeak σ).val - suffixStart σ)

theorem state_sum {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    (state σ).1 + (state σ).2 = n - suffixStart σ := by
  have hm := (suffix_peak_exists σ).choose_spec.1
  change suffixStart σ ≤ (suffixPeak σ).val at hm
  have hh := (suffixPeak σ).isLt
  dsimp [state]
  omega

theorem state_of_blocks {n : ℕ} {σ : Equiv.Perm (Fin (n+1))} {s : ℕ} {m : Fin (n+1)}
    (hb : blocks σ s m) (hmin : ∀ b < s, ¬ suffixOK σ b) : state σ = (n-m.val,m.val-s) := by
  have hle := (suffixOK_iff σ s).mp (suffixOK_of_blocks hb)
  have he : suffixStart σ = s := by
    apply le_antisymm hle
    by_contra! h
    exact hmin _ h ((suffixOK_iff σ _).mpr le_rfl)
  have hb' : blocks σ s (suffixPeak σ) := he ▸ (suffix_peak_exists σ).choose_spec
  have hm : suffixPeak σ = m := σ.injective (le_antisymm
    (blocks_peak hb _ hb'.1) (blocks_peak hb' _ hb.1))
  simp [state,he,hm]

theorem succAbove_atOrAfter {n : ℕ} {p : Fin (n+1)} {i : Fin n} (h : p.val ≤ i.val) :
    (p.succAbove i).val = i.val+1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  rfl

theorem succAbove_before {n : ℕ} {p : Fin (n+1)} {i : Fin n} (h : i.val < p.val) :
    (p.succAbove i).val = i.val := by
  rw [Fin.succAbove_of_castSucc_lt _ _ h]
  rfl

theorem suffixOK_delete {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (b : ℕ)
    (h : suffixOK (insertMax p σ) b) : suffixOK σ b := by
  intro i j k hi hij hjk
  have hpos : b ≤ (p.succAbove i).val := by
    by_cases H : p.val ≤ i.val
    · rw [succAbove_atOrAfter H]; omega
    · rw [succAbove_before (by omega : i.val < p.val)]; exact hi
  have H := h _ _ _ hpos (Fin.strictMono_succAbove _ hij) (Fin.strictMono_succAbove _ hjk)
  simpa only [forbiddenTriple,insertMax_old,Fin.castSucc_lt_castSucc_iff] using H

/-- Insertion inside the block before the peak. -/
theorem state_insert_before_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hs : suffixStart σ ≤ p.val) (hp : p.val < (suffixPeak σ).val) :
    state (insertMax p σ) = ((state σ).1,(suffixPeak σ).val-p.val) := by
  let m := suffixPeak σ
  have hB : blocks σ (suffixStart σ) m := (suffix_peak_exists σ).choose_spec
  have hm : p.val ≤ m.val := hp.le
  have hmp := succAbove_atOrAfter (p := p) hm
  have hold (i : Fin (n+2)) (hi : p.val+1 ≤ i.val) :
      ∃ j : Fin (n+1), p.val ≤ j.val ∧ p.succAbove j = i := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ p by intro he; simp [he] at hi)
    refine ⟨j, ?_, rfl⟩
    by_contra! h
    rw [succAbove_before h] at hi
    omega
  have hchildOK : suffixOK (insertMax p σ) (p.val+1) := by
    intro i j k hi hij hjk
    obtain ⟨i,hip,rfl⟩ := hold i hi
    have hj : p.val+1 ≤ j.val := by omega
    obtain ⟨j,hjp,rfl⟩ := hold j hj
    have hk : p.val+1 ≤ k.val := by omega
    obtain ⟨k,hkp,rfl⟩ := hold k hk
    simp only [Fin.succAbove_lt_succAbove_iff] at hij hjk
    simp only [insertMax_old,forbiddenTriple,Fin.castSucc_lt_castSucc_iff]
    exact ((suffixOK_iff σ _).mpr hs) i j k hip hij hjk
  have hchildPeak (i : Fin (n+2)) (hi : p.val+1 ≤ i.val) :
      insertMax p σ i ≤ insertMax p σ (p.succAbove m) := by
    obtain ⟨i,hip,rfl⟩ := hold i hi
    simpa only [insertMax_old,Fin.castSucc_le_castSucc_iff] using blocks_peak hB i (hs.trans hip)
  have hcb : blocks (insertMax p σ) (p.val+1) (p.succAbove m) :=
    blocks_of_suffixOK_of_peak (by rw [hmp]; omega) hchildOK hchildPeak
  have hmin (b : ℕ) (hb : b < p.val+1) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    let i : Fin (n+1) := ⟨p.val, hp.trans m.isLt⟩
    have hpi : p < p.succAbove i := (Fin.lt_succAbove_iff_le_castSucc ..).mpr le_rfl
    have him : i < m := hp
    have hless := hB.2.2.2.1 i hs him
    apply H p (p.succAbove i) (p.succAbove m) (by omega) hpi (Fin.strictMono_succAbove _ him)
    simp only [forbiddenTriple, insertMax_at, insertMax_old, Fin.castSucc_lt_castSucc_iff]
    exact Or.inr ⟨hless, Fin.castSucc_lt_last _⟩
  rw [state_of_blocks hcb hmin, hmp]
  change (n+1-(m.val+1),m.val+1-(p.val+1)) = (n-m.val,m.val-p.val)
  congr 1 <;> omega

/-- Insertion immediately before the peak. -/
theorem state_insert_at_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hp : p.val = (suffixPeak σ).val) :
    state (insertMax p σ) = ((state σ).1+1,(state σ).2) := by
  let s := suffixStart σ
  let m := suffixPeak σ
  have hB : blocks σ s m := (suffix_peak_exists σ).choose_spec
  have hp' : p.val = m.val := hp
  have hpre (i : Fin (n+1)) (hi : p.succAbove i < p) : i.val < p.val ∧ (p.succAbove i).val = i.val := by
    have H := (Fin.succAbove_lt_iff_castSucc_lt ..).mp hi
    exact ⟨H, succAbove_before H⟩
  have hpost (i : Fin (n+1)) (hi : p < p.succAbove i) : p.val ≤ i.val :=
    (Fin.lt_succAbove_iff_le_castSucc ..).mp hi
  have hchild : blocks (insertMax p σ) s p := by
    refine ⟨hp'.symm ▸ hB.1, ?_, ?_, ?_, ?_⟩
    · intro i j hi hij hjp
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simp only [insertMax_old, Fin.castSucc_lt_castSucc_iff]
      exact hB.2.1 i j ((hpre i hip).2 ▸ hi) hij (by have := (hpre j hjp).1; omega)
    · intro i j hi hij
      have hj := hi.trans_lt hij
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      rcases eq_or_lt_of_le hi with rfl | hi
      · simp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi.ne'
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simpa only [insertMax_old, Fin.castSucc_lt_castSucc_iff] using hB.2.2.1 i j (by have := hpost i hi; omega) hij
    · intro i hi hip
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      simp
    · intro i j k hi hij hjp hpk hbad
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hpk.ne'
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simp only [insertMax_old, Fin.castSucc_lt_castSucc_iff] at hbad
      have hi' := (hpre i hip)
      have hj' := (hpre j hjp).1
      have hk' := hpost k hpk
      rcases eq_or_lt_of_le (show m.val ≤ k.val by omega) with hkm | hkm
      · have hkm' : k = m := Fin.ext hkm.symm
        subst hkm'
        have := hB.2.2.2.1 i (hi'.2 ▸ hi) (by omega)
        exact absurd (hbad.2.trans this) (lt_irrefl _)
      · exact hB.2.2.2.2 i j k (hi'.2 ▸ hi) hij (by omega) hkm hbad
  have hmin (b : ℕ) (hb : b < s) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    exact hb.not_ge ((suffixOK_iff σ b).mp (suffixOK_delete σ p b H))
  rw [state_of_blocks hchild hmin]
  change (n+1-p.val,p.val-s) = (n-m.val+1,m.val-s)
  have := m.isLt
  congr 1 <;> omega

/-- Insertion inside the decreasing block after the peak. -/
theorem state_insert_after_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hm : (suffixPeak σ).val < p.val) (hp : p.val < n+1) :
    state (insertMax p σ) = (n+1-p.val, p.val - (suffixPeak σ).val) := by
  let s := suffixStart σ
  let m := suffixPeak σ
  have hB : blocks σ s m := (suffix_peak_exists σ).choose_spec
  have hm' : m.val < p.val := hm
  have hmc : p.succAbove m = m.castSucc := Fin.succAbove_of_castSucc_lt _ _ hm
  have hmv : (p.succAbove m).val = m.val := succAbove_before hm
  have hpre (i : Fin (n+1)) (hi : p.succAbove i < p) : i.val < p.val ∧ (p.succAbove i).val = i.val := by
    have H := (Fin.succAbove_lt_iff_castSucc_lt ..).mp hi
    exact ⟨H, succAbove_before H⟩
  have hpost (i : Fin (n+1)) (hi : p < p.succAbove i) : p.val ≤ i.val :=
    (Fin.lt_succAbove_iff_le_castSucc ..).mp hi
  have hchild : blocks (insertMax p σ) m.val p := by
    refine ⟨hm'.le, ?_, ?_, ?_, ?_⟩
    · intro i j hi hij hjp
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simp only [insertMax_old, Fin.castSucc_lt_castSucc_iff]
      have hi' := hpre i hip
      exact hB.2.2.1 i j (by rw [Fin.le_iff_val_le_val]; omega) hij
    · intro i j hi hij
      have hj := hi.trans_lt hij
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      rcases eq_or_lt_of_le hi with rfl | hi
      · simp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi.ne'
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      have hi' := hpost i hi
      simpa only [insertMax_old, Fin.castSucc_lt_castSucc_iff] using
        hB.2.2.1 i j (by rw [Fin.le_iff_val_le_val]; omega) hij
    · intro i hi hip
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      simp
    · intro i j k hi hij hjp hpk hbad
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hpk.ne'
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simp only [insertMax_old, Fin.castSucc_lt_castSucc_iff] at hbad
      have hj' := (hpre j hjp)
      have hk' := hpost k hpk
      have hi' := (hpre i hip).2
      have hjk : j < k := by rw [Fin.lt_iff_val_lt_val]; omega
      have := hB.2.2.1 j k (by rw [Fin.le_iff_val_le_val]; omega) hjk
      exact absurd (hbad.1.trans this) (lt_irrefl _)
  have hmin (b : ℕ) (hb : b < m.val) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    have hb₀ := (suffixOK_iff σ b).mp (suffixOK_delete σ p b H)
    let i : Fin (n+1) := ⟨m.val - 1, by omega⟩
    have him : i < m := by change m.val - 1 < m.val; omega
    have hi0 : s ≤ i.val := by change s ≤ m.val - 1; omega
    have hasc := hB.2.2.2.1 i hi0 him
    have hiv : (p.succAbove i).val = i.val := succAbove_before (by change m.val - 1 < p.val; omega)
    apply H (p.succAbove i) (p.succAbove m) p (by rw [hiv]; change b ≤ m.val - 1; omega)
      (Fin.strictMono_succAbove _ him) ((Fin.succAbove_lt_iff_castSucc_lt ..).mpr hm)
    simp only [forbiddenTriple, insertMax_at, insertMax_old, Fin.castSucc_lt_castSucc_iff]
    exact Or.inl ⟨hasc, Fin.castSucc_lt_last _⟩
  rw [state_of_blocks hchild hmin]

/-- Insertion at the very end. -/
theorem state_insert_last {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    state (insertMax (Fin.last (n+1)) σ) = (0,(state σ).1+1) := by
  let p := Fin.last (n+1)
  let m := suffixPeak σ
  have hB : blocks σ (suffixStart σ) m := (suffix_peak_exists σ).choose_spec
  have hlast (i : Fin (n+2)) (h : p ≤ i) : i = p := le_antisymm (Fin.le_last _) h
  have hmax (i : Fin (n+2)) : insertMax p σ i ≤ insertMax p σ p := by
    rw [insertMax_at]
    exact Fin.le_last _
  have hchild : blocks (insertMax p σ) m.val p := by
    refine ⟨by have := m.isLt; change m.val ≤ n+1; omega, ?_, ?_, ?_, ?_⟩
    · intro i j hi hij hjp
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      have hi' : m ≤ i := by simpa [p] using hi
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simpa only [insertMax_old,Fin.castSucc_lt_castSucc_iff] using hB.2.2.1 i j hi' hij
    · intro i j hi hj
      have hji : j ≤ i := by rw [hlast i hi]; exact Fin.le_last _
      exact (hj.not_ge hji).elim
    · intro i _ hip
      exact lt_of_le_of_ne (hmax _) (fun h => hip.ne ((insertMax p σ).injective h))
    · intro i j k _ _ _ hpk
      exact (hpk.not_ge (Fin.le_last _)).elim
  have hmin (b : ℕ) (hb : b < m.val) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    have hb' : b ≤ p.val := by have := m.isLt; change b ≤ n+1; omega
    have hcb := blocks_of_suffixOK_of_peak hb' H (fun i _ => hmax i)
    have hb₀ := (suffixOK_iff σ b).mp (suffixOK_delete σ p b H)
    let i : Fin (n+1) := ⟨b,hb.trans m.isLt⟩
    have him : i < m := hb
    have asc := hB.2.2.2.1 i hb₀ him
    have des := hcb.2.1 (p.succAbove i) (p.succAbove m) (by simp [p,i])
      (Fin.strictMono_succAbove _ him) (by simp [p])
    simp only [insertMax_old,Fin.castSucc_lt_castSucc_iff] at des
    exact asc.not_ge des.le
  rw [state_of_blocks hchild hmin]
  change (n+1-(n+1),n+1-m.val) = (0,n-m.val+1)
  have := m.isLt
  congr 1 <;> omega

/-! ## Refined counts and their recurrence -/

def avoidingPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ avoids (Classical.decPred _) Finset.univ

theorem avoidingPerms_card (n : ℕ) : (avoidingPerms n).card = a n := by
  rw [a_eq_inverse_class]
  have e : {τ : Equiv.Perm (Fin n) | ¬ Contains τ ![3, 0, 1, 2] ∧ ¬ Contains τ ![3, 2, 0, 1]} =
      ((avoidingPerms n : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
    ext τ
    simp [avoidingPerms, avoids_iff]
  rw [e, Set.ncard_coe_finset]

theorem avoids_small {n : ℕ} (hn : n < 4) (σ : Equiv.Perm (Fin n)) : avoids σ := by
  intro i j k l hij hjk hkl
  exfalso
  have := l.isLt
  have h1 : i.val < j.val := hij
  have h2 : j.val < k.val := hjk
  have h3 : k.val < l.val := hkl
  omega

theorem a_small {n : ℕ} (hn : n < 4) : a n = n.factorial := by
  rw [← avoidingPerms_card]
  have : avoidingPerms n = Finset.univ := by
    ext σ; simp [avoidingPerms, avoids_small hn σ]
  rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem term_zero : a 0 = 1 := by rw [a_small (by norm_num)]; rfl

theorem term_one : a 1 = 1 := by rw [a_small (by norm_num)]; rfl

def refinedCoeff (n : ℕ) (x y : ℂ) : ℂ :=
  ∑ σ ∈ avoidingPerms (n+1), x^(state σ).1 * y^(state σ).2

def childWeight (k l : ℕ) (x y : ℂ) : ℂ :=
  y^(k+1) + (∑ h ∈ Finset.range k, x^(h+1) * y^(k-h)) + x^(k+1)*y^l +
    x^k*(∑ h ∈ Finset.range l, y^(h+1))

theorem sum_Ico_reverse (a b : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ Finset.Ico a b, f (b-p) = ∑ i ∈ Finset.range (b-a), f (i+1) := by
  refine Finset.sum_bij (fun p _ => b-p-1) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hp
    exact Finset.mem_range.mpr (by omega)
  · intro p hp q hq h
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hp
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hq
    omega
  · intro i hi
    have H := Finset.mem_range.mp hi
    exact ⟨b-i-1, Finset.mem_Ico.mpr ⟨by omega,by omega⟩, by omega⟩
  · intro p hp
    have H := (Finset.mem_Ico.mp hp).2
    congr 1
    omega

/-- The four insertion families of a suffix with state `(k,l)`. -/
theorem insertion_weights {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (x y : ℂ) :
    ∑ p : Fin (n+2), (if suffixStart σ ≤ p.val then
      x^(state (insertMax p σ)).1 * y^(state (insertMax p σ)).2 else 0) =
      childWeight (state σ).1 (state σ).2 x y := by
  let s := suffixStart σ
  let m := (suffixPeak σ).val
  let k := (state σ).1
  let l := (state σ).2
  have hsm : s ≤ m := (suffix_peak_exists σ).choose_spec.1
  have hmn : m ≤ n := Nat.le_of_lt_succ (suffixPeak σ).isLt
  have hk : k = n-m := rfl
  have hl : l = m-s := rfl
  let f (p : ℕ) := if p = n+1 then y^(k+1) else if m < p then x^(n+1-p)*y^(p-m)
    else if p = m then x^(k+1)*y^l else if s ≤ p then x^k*y^(m-p) else 0
  have hval (p : Fin (n+2)) : (if s ≤ p.val then
      x^(state (insertMax p σ)).1 * y^(state (insertMax p σ)).2 else 0) = f p.val := by
    have hp := p.isLt
    by_cases h : p.val = n+1
    · have hlast : p = Fin.last (n+1) := Fin.ext h
      rw [hlast, state_insert_last]
      simp [f,k,show s ≤ n+1 by omega]
    · rcases lt_trichotomy p.val m with hlt | heq | hgt
      · by_cases hsp : s ≤ p.val
        · rw [if_pos hsp, state_insert_before_peak σ p hsp hlt]
          simp [f,h,show ¬m < p.val by omega,hlt.ne,hsp,k,m]
        · simp [f,h,show ¬m < p.val by omega,hlt.ne,hsp]
      · rw [if_pos (show s ≤ p.val by omega), state_insert_at_peak σ p heq]
        simp [f,heq,k,l,show m ≠ n+1 by omega]
      · rw [if_pos (show s ≤ p.val by omega), state_insert_after_peak σ p hgt (by omega)]
        simp [f,h,hgt,m]
  calc
    _ = ∑ p : Fin (n+2), f p.val := Finset.sum_congr rfl (fun p _ => hval p)
    _ = _ := ?_
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_succ f (n+1),
    ← Finset.sum_range_add_sum_Ico f (show m+1 ≤ n+1 by omega), Finset.sum_range_succ f m,
    ← Finset.sum_range_add_sum_Ico f hsm]
  have hz : (∑ p ∈ Finset.range s, f p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_range.mp hp
    simp [f,show p ≠ n+1 by omega,show ¬m<p by omega,show p≠m by omega,show ¬s≤p by omega]
  have ha : (∑ p ∈ Finset.Ico s m, f p) = x^k*∑ h ∈ Finset.range l, y^(h+1) := by
    rw [hl,Finset.mul_sum, ← sum_Ico_reverse s m (fun h => x^k*y^h)]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hp
    simp [f,show p≠n+1 by omega,show ¬m<p by omega,hhi.ne,hlo]
  have hb : (∑ p ∈ Finset.Ico (m+1) (n+1), f p) = ∑ h ∈ Finset.range k, x^(h+1)*y^(k-h) := by
    have hk' : k = n+1-(m+1) := by omega
    have e : ∑ h ∈ Finset.range k, x^(h+1)*y^(k-h) =
        ∑ i ∈ Finset.range (n+1-(m+1)), (fun h => x^h*y^(k+1-h)) (i+1) := by
      rw [← hk']
      apply Finset.sum_congr rfl
      intro i hi
      simp only
      congr 2
      omega
    rw [e, ← sum_Ico_reverse (m+1) (n+1) (fun h => x^h*y^(k+1-h))]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hp
    simp only [f, hhi.ne, show m < p by omega, if_true, if_false]
    congr 2
    omega
  rw [hz,ha,hb]
  dsimp [f,childWeight,k,l]
  simp only [show m ≠ n+1 by omega, lt_irrefl, if_false, if_true, zero_add]
  ring

theorem refinedCoeff_succ (n : ℕ) (x y : ℂ) :
    refinedCoeff (n+1) x y =
      ∑ σ ∈ avoidingPerms (n+1), childWeight (state σ).1 (state σ).2 x y := by
  classical
  let e : (Fin (n+2) × Equiv.Perm (Fin (n+1))) ≃ Equiv.Perm (Fin (n+2)) :=
    Equiv.ofBijective (fun p => insertMax p.1 p.2) ⟨insertMax_injective, insertMax_surjective⟩
  unfold refinedCoeff avoidingPerms
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Fintype.sum_equiv e (fun p => if avoids (e p) then x^(state (e p)).1*y^(state (e p)).2 else 0)
    _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : avoids σ
  · simp only [h, if_true]
    rw [← insertion_weights σ x y]
    apply Finset.sum_congr rfl
    intro p _
    change (if avoids (insertMax p σ) then _ else _) = _
    simp [e, insertMax_avoids, h, suffixOK_iff]
    rfl
  · simp only [h, if_false]
    have he (p : Fin (n+2)) : ¬ avoids (e (p, σ)) := fun hp => h ((insertMax_avoids p σ).mp hp).1
    simp [he]

theorem geom_succ_mul (x : ℂ) (k : ℕ) :
    (1-x) * (∑ h ∈ Finset.range k, x^(h+1)) = x - x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ x (k+1)]
    ring

theorem mixed_sum (x y : ℂ) (k : ℕ) :
    (x - y) * (∑ h ∈ Finset.range k, x^(h+1)*y^(k-h)) = x^(k+1)*y - x*y^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∑ h ∈ Finset.range k, x^(h+1)*y^(k+1-h) =
        y * ∑ h ∈ Finset.range k, x^(h+1)*y^(k-h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have := Finset.mem_range.mp hh
      rw [show k+1-h = (k-h)+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, e, show k+1-k = 1 by omega, mul_add, ← mul_assoc, mul_comm (x-y) y,
      mul_assoc, ih]
    ring

/-- The cleared one-step recurrence of a single child family. -/
theorem childWeight_cleared (k l : ℕ) (x y : ℂ) :
    (x-y)*(1-y)*childWeight k l x y =
      (x-y)*(x-x*y-y)*(x^k*y^l) + y*(2*x-y-x*y)*x^k - y^2*(1-y)*y^k := by
  have hx := mixed_sum x y k
  have hy := geom_succ_mul y l
  unfold childWeight
  calc
    _ = (x-y)*(1-y)*(y^(k+1)+x^(k+1)*y^l) +
        (1-y)*((x-y)*∑ h ∈ Finset.range k, x^(h+1)*y^(k-h)) +
        (x-y)*x^k*((1-y)*∑ h ∈ Finset.range l, y^(h+1)) := by ring
    _ = _ := by rw [hx, hy]; simp only [pow_succ]; ring

theorem refinedCoeff_cleared (n : ℕ) (x y : ℂ) :
    (x-y)*(1-y)*refinedCoeff (n+1) x y =
      (x-y)*(x-x*y-y)*refinedCoeff n x y + y*(2*x-y-x*y)*refinedCoeff n x 1 -
        y^2*(1-y)*refinedCoeff n y 1 := by
  rw [refinedCoeff_succ, Finset.mul_sum]
  simp_rw [childWeight_cleared]
  simp only [refinedCoeff, one_pow, mul_one, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem refinedCoeff_zero (x y : ℂ) : refinedCoeff 0 x y = 1 := by
  have hcard : (avoidingPerms 1).card = 1 := by
    rw [avoidingPerms_card, term_one]
  obtain ⟨σ,hσ⟩ := Finset.card_eq_one.mp hcard
  have hs := state_sum σ
  have h₁ : (state σ).1 = 0 := by omega
  have h₂ : (state σ).2 = 0 := by omega
  unfold refinedCoeff
  rw [hσ]
  simp [h₁,h₂]

theorem refinedCoeff_at_one (n : ℕ) : refinedCoeff n 1 1 = (a (n+1) : ℂ) := by
  simp [refinedCoeff, avoidingPerms_card]

/-! ## Exponential growth -/

def massN (n : ℕ) : ℕ := ∑ σ ∈ avoidingPerms (n+1), 4^(state σ).1 * 2^(state σ).2
def massA (n : ℕ) : ℕ := ∑ σ ∈ avoidingPerms (n+1), 4^(state σ).1
def massB (n : ℕ) : ℕ := ∑ σ ∈ avoidingPerms (n+1), 2^(state σ).1

theorem mass_rec (n : ℕ) : 2*massN (n+1) + 4*massB n = 12*massN n + 4*massA n := by
  have h := refinedCoeff_cleared n 4 2
  have c1 : refinedCoeff (n+1) 4 2 = (massN (n+1) : ℂ) := by simp [refinedCoeff, massN]
  have c2 : refinedCoeff n 4 2 = (massN n : ℂ) := by simp [refinedCoeff, massN]
  have c3 : refinedCoeff n 4 1 = (massA n : ℂ) := by simp [refinedCoeff, massA]
  have c4 : refinedCoeff n 2 1 = (massB n : ℂ) := by simp [refinedCoeff, massB]
  rw [c1, c2, c3, c4] at h
  have h' : ((2*massN (n+1) + 4*massB n : ℕ) : ℂ) = ((12*massN n + 4*massA n : ℕ) : ℂ) := by
    push_cast; linear_combination -h
  exact_mod_cast h'

theorem massA_le (n : ℕ) : massA n ≤ massN n := by
  unfold massA massN
  exact Finset.sum_le_sum (fun σ _ => Nat.le_mul_of_pos_right _ (by positivity))

theorem massN_bound (n : ℕ) : massN n ≤ 8^n := by
  induction n with
  | zero =>
    have h : refinedCoeff 0 4 2 = (massN 0 : ℂ) := by simp [refinedCoeff, massN]
    rw [refinedCoeff_zero] at h
    have : massN 0 = 1 := by exact_mod_cast h.symm
    simp [this]
  | succ n ih =>
    have h1 := mass_rec n
    have h2 := massA_le n
    rw [pow_succ]
    omega

theorem a_growth (n : ℕ) : (a n : ℝ) ≤ 8^n := by
  cases n with
  | zero => simp [term_zero]
  | succ n =>
    have h : a (n+1) ≤ massN n := by
      rw [← avoidingPerms_card]
      unfold massN
      calc
        _ = ∑ σ ∈ avoidingPerms (n+1), (1:ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun σ _ => Nat.one_le_iff_ne_zero.mpr (by positivity))
    have h' := (h.trans (massN_bound n)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    exact_mod_cast h'

/-! ## Generating functions and the functional equation -/

def refinedSeries (z x y : ℂ) : ℂ := ∑' n, refinedCoeff n x y * z^n
def nonemptySeries (z : ℂ) : ℂ := ∑' n : ℕ, (a (n+1) : ℂ) * z^n
def genF (z : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * z^n

theorem refinedSeries_one (z : ℂ) : refinedSeries z 1 1 = nonemptySeries z := by
  simp [refinedSeries, refinedCoeff_at_one, nonemptySeries]

theorem refinedCoeff_bound (n : ℕ) {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖refinedCoeff n x y‖ ≤ (a (n+1) : ℝ) * 2^n := by
  unfold refinedCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ ∈ avoidingPerms (n+1), (2:ℝ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, norm_pow, norm_pow]
      calc
        _ ≤ (2:ℝ)^(state σ).1 * 2^(state σ).2 := by gcongr
        _ ≤ _ := by rw [← pow_add, state_sum]; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = _ := by simp [avoidingPerms_card]

theorem refined_summable {z x y : ℂ} (hz : ‖z‖ < 1/32)
    (hx : ‖x‖ < 2) (hy : ‖y‖ < 2) : Summable (fun n => refinedCoeff n x y * z^n) := by
  have hs : Summable (fun n : ℕ => 8 * (1/2 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 8
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  have hZ : (8:ℝ)*2*‖z‖ ≤ 1/2 := by linarith
  calc
    _ ≤ ((a (n+1) : ℝ)*2^n)*‖z‖^n :=
      mul_le_mul_of_nonneg_right (refinedCoeff_bound n hx.le hy.le) (by positivity)
    _ ≤ (8:ℝ)^(n+1)*2^n*‖z‖^n := by gcongr; exact a_growth (n+1)
    _ = 8*(8*2*‖z‖)^n := by rw [pow_succ, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- The kernel form of the functional equation (Zinn-Justin, arXiv:2608.09078, Section 2). -/
theorem kernel_equation {z x y : ℂ} (hz : ‖z‖ < 1/32) (hx : ‖x‖ < 2) (hy : ‖y‖ < 2) :
    (x-y)*((1-y)*(1-z*x)+z*y)*refinedSeries z x y =
      (x-y)*(1-y) + z*y*(2*x-y-x*y)*refinedSeries z x 1 - z*y^2*(1-y)*refinedSeries z y 1 := by
  have h1 : ‖(1:ℂ)‖ < 2 := by norm_num
  have hXY := (refined_summable hz hx hy).hasSum
  have hX1 := (refined_summable hz hx h1).hasSum
  have hY1 := (refined_summable hz hy h1).hasSum
  have hshift : HasSum (fun n : ℕ => refinedCoeff (n+1) x y * z^(n+1)) (refinedSeries z x y - 1) := by
    have hs := (refined_summable hz hx hy).sum_add_tsum_nat_add 1
    have ht := ((summable_nat_add_iff 1).2 (refined_summable hz hx hy)).hasSum
    simp only [Finset.sum_range_one, refinedCoeff_zero, pow_zero, mul_one] at hs
    have heq : refinedSeries z x y - 1 = ∑' n, refinedCoeff (n+1) x y * z^(n+1) := by
      change (∑' n, refinedCoeff n x y * z^n) - 1 = ∑' n, refinedCoeff (n+1) x y * z^(n+1)
      rw [← hs]
      ring
    rw [heq]
    exact ht
  have hL := hshift.mul_left ((x-y)*(1-y))
  have hR := (((hXY.mul_left (z*((x-y)*(x-x*y-y)))).add (hX1.mul_left (z*(y*(2*x-y-x*y))))).sub
      (hY1.mul_left (z*(y^2*(1-y)))))
  have he := hL.unique (hR.congr_fun (fun n => by
    simp only [pow_succ z n]
    linear_combination (z^n*z) * refinedCoeff_cleared n x y))
  change (x-y)*(1-y)*(refinedSeries z x y - 1) =
    z*((x-y)*(x-x*y-y))*refinedSeries z x y + z*(y*(2*x-y-x*y))*refinedSeries z x 1 -
      z*(y^2*(1-y))*refinedSeries z y 1 at he
  linear_combination he

theorem analytic_refined_one {z x : ℂ} (hz : ‖z‖ < 1/32) (hx : ‖x‖ < 2) :
    AnalyticAt ℂ (fun u => refinedSeries z u 1) x := by
  let B := Metric.ball (0:ℂ) 2
  have hB : x ∈ B := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
  apply (Complex.differentiableOn_tsum_of_summable_norm (U := B)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 8)
    (F := fun n u => refinedCoeff n u 1 * z^n) ?_ Metric.isOpen_ball ?_).analyticOnNhd
      Metric.isOpen_ball x hB
  · intro n
    unfold refinedCoeff
    fun_prop
  · intro n u hu
    have hu' : ‖u‖ < 2 := by simpa [B,Metric.mem_ball,dist_zero_right] using hu
    have hm : (8:ℝ) * 2 * ‖z‖ ≤ 1/2 := by linarith
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ((a (n+1) : ℝ)*2^n)*‖z‖^n := mul_le_mul_of_nonneg_right
        (refinedCoeff_bound n hu'.le (by norm_num)) (by positivity)
      _ ≤ (8:ℝ)^(n+1)*2^n*‖z‖^n := by gcongr; exact a_growth (n+1)
      _ = 8*(8*2*‖z‖)^n := by rw [pow_succ, mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr

theorem genF_eq {z : ℂ} (hz : ‖z‖ < 1/32) : genF z = 1 + z * nonemptySeries z := by
  have hw : Summable (fun n : ℕ => (a n : ℂ) * z^n) := by
    have hs : Summable (fun n : ℕ => (1/4 : ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply hs.of_norm_bounded
    intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h8 : (8:ℝ)*‖z‖ ≤ 1/4 := by linarith
    calc (a n : ℝ) * ‖z‖^n ≤ 8^n * ‖z‖^n := by gcongr; exact a_growth n
      _ = (8*‖z‖)^n := by rw [mul_pow]
      _ ≤ (1/4)^n := by gcongr
  have hs := hw.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, term_zero, Nat.cast_one, pow_zero, mul_one] at hs
  simp only [genF, nonemptySeries, ← hs, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  ring

/-! ## Orbit products and sums -/

def bq (t : ℂ) : ℂ := (1+t)*(1-3*t+t^2)
def Hf (t y : ℂ) : ℂ := 1 + bq t * y + t^3*y^2
def Lf (t y : ℂ) : ℂ := (1 - t^2*y)*(1 - t^3*y)
def Kf (t y : ℂ) : ℂ := (1-t^2)^2*y/(1 - t^3*y)
def αf (t y : ℂ) : ℂ := Lf t y / Hf t y
def βf (t y : ℂ) : ℂ := Kf t y / Hf t y

def orbP (t y : ℂ) : ℂ := ∏' i : ℕ, αf t (t^(2*i)*y)
def orbQ (t y : ℂ) : ℂ := ∑' j : ℕ, βf t (t^(2*j)*y) * ∏ i ∈ Finset.range j, αf t (t^(2*i)*y)

theorem norm_bq_le {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖bq t‖ ≤ 10 := by
  have h0 := norm_nonneg t
  have h1 : ‖1 + t‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : ‖1 - 3*t + t^2‖ ≤ 5 := by
    have e1 : ‖(1:ℂ) - 3*t‖ ≤ 1 + 3*‖t‖ := (norm_sub_le _ _).trans (by simp)
    have e2 : ‖t^2‖ = ‖t‖^2 := norm_pow _ _
    calc ‖1 - 3*t + t^2‖ ≤ ‖(1:ℂ) - 3*t‖ + ‖t^2‖ := norm_add_le _ _
      _ ≤ 5 := by rw [e2]; nlinarith
  unfold bq
  rw [norm_mul]
  calc ‖1 + t‖ * ‖1 - 3*t + t^2‖ ≤ 2 * 5 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 10 := by norm_num

theorem Hf_sub_one_le {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖Hf t y - 1‖ ≤ 11*‖y‖ := by
  have hb := norm_bq_le ht
  have h0 := norm_nonneg y
  have ht3 : ‖t‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
  have e : Hf t y - 1 = bq t * y + t^3*y^2 := by unfold Hf; ring
  rw [e]
  have hy2 : ‖t‖^3*‖y‖^2 ≤ ‖y‖ := by
    calc ‖t‖^3*‖y‖^2 ≤ 1*‖y‖^2 := mul_le_mul_of_nonneg_right ht3 (by positivity)
      _ ≤ ‖y‖ := by nlinarith
  calc ‖bq t * y + t^3*y^2‖ ≤ ‖bq t * y‖ + ‖t^3*y^2‖ := norm_add_le _ _
    _ = ‖bq t‖*‖y‖ + ‖t‖^3*‖y‖^2 := by rw [norm_mul, norm_mul, norm_pow, norm_pow]
    _ ≤ 10*‖y‖ + ‖y‖ := by gcongr
    _ = 11*‖y‖ := by ring

theorem Hf_norm_ge {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1/40) : 1/2 ≤ ‖Hf t y‖ := by
  have h := Hf_sub_one_le ht (hy.trans (by norm_num))
  have h2 : ‖(1:ℂ)‖ ≤ ‖Hf t y‖ + ‖Hf t y - 1‖ := by
    calc ‖(1:ℂ)‖ = ‖Hf t y - (Hf t y - 1)‖ := by ring_nf
      _ ≤ ‖Hf t y‖ + ‖Hf t y - 1‖ := norm_sub_le _ _
  rw [norm_one] at h2
  linarith

theorem Hf_ne_zero_of_small {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1/40) : Hf t y ≠ 0 := by
  intro h
  have := Hf_norm_ge ht hy
  rw [h, norm_zero] at this
  norm_num at this

theorem αf_sub_one_le {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1/40) : ‖αf t y - 1‖ ≤ 25*‖y‖ := by
  have hH := Hf_norm_ge ht hy
  have hH0 := Hf_ne_zero_of_small ht hy
  have hb := norm_bq_le ht
  have h0 := norm_nonneg y
  have hn := norm_nonneg t
  have e : αf t y - 1 = (-(y*(t^2+t^3+bq t)) + y^2*(t^5-t^3)) / Hf t y := by
    rw [αf, div_sub_one hH0]
    congr 1
    unfold Lf Hf
    ring
  have a1 : ‖t^2+t^3+bq t‖ ≤ 12 := by
    have p2 : ‖t‖^2 ≤ 1 := pow_le_one₀ hn ht
    have p3 : ‖t‖^3 ≤ 1 := pow_le_one₀ hn ht
    calc ‖t^2+t^3+bq t‖ ≤ ‖t^2‖+‖t^3‖+‖bq t‖ := norm_add₃_le
      _ = ‖t‖^2+‖t‖^3+‖bq t‖ := by rw [norm_pow, norm_pow]
      _ ≤ 12 := by linarith
  have a2 : ‖t^5-t^3‖ ≤ 2 := by
    have p5 : ‖t‖^5 ≤ 1 := pow_le_one₀ hn ht
    have p3 : ‖t‖^3 ≤ 1 := pow_le_one₀ hn ht
    calc ‖t^5-t^3‖ ≤ ‖t^5‖+‖t^3‖ := norm_sub_le _ _
      _ = ‖t‖^5+‖t‖^3 := by rw [norm_pow, norm_pow]
      _ ≤ 2 := by linarith
  have hnum : ‖-(y*(t^2+t^3+bq t)) + y^2*(t^5-t^3)‖ ≤ 25/2*‖y‖ := by
    calc ‖-(y*(t^2+t^3+bq t)) + y^2*(t^5-t^3)‖
        ≤ ‖-(y*(t^2+t^3+bq t))‖ + ‖y^2*(t^5-t^3)‖ := norm_add_le _ _
      _ = ‖y‖*‖t^2+t^3+bq t‖ + ‖y‖^2*‖t^5-t^3‖ := by rw [norm_neg, norm_mul, norm_mul, norm_pow]
      _ ≤ ‖y‖*12 + ‖y‖^2*2 := by gcongr
      _ ≤ 25/2*‖y‖ := by nlinarith
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  nlinarith

theorem αf_ne_zero_of_small {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1/40) : αf t y ≠ 0 := by
  intro h
  have := αf_sub_one_le ht hy
  rw [h, zero_sub, norm_neg, norm_one] at this
  have h0 := norm_nonneg y
  linarith

theorem βf_le {t y : ℂ} (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1/40) : ‖βf t y‖ ≤ 10*‖y‖ := by
  have hH := Hf_norm_ge ht hy
  have hn := norm_nonneg t
  have h0 := norm_nonneg y
  have hd : 39/40 ≤ ‖1 - t^3*y‖ := by
    have h3 : ‖t^3*y‖ ≤ 1/40 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖^3*‖y‖ ≤ 1*(1/40) := mul_le_mul (pow_le_one₀ hn ht) hy h0 zero_le_one
        _ = 1/40 := by norm_num
    have := norm_sub_norm_le (1:ℂ) (t^3*y)
    rw [norm_one] at this
    linarith
  have hk : ‖(1-t^2)^2‖ ≤ 4 := by
    rw [norm_pow]
    have p2 : ‖t‖^2 ≤ 1 := pow_le_one₀ hn ht
    have : ‖1 - t^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_pow]; linarith)
    nlinarith [norm_nonneg (1-t^2)]
  unfold βf Kf
  rw [norm_div, norm_div, norm_mul, div_div, div_le_iff₀ (by positivity)]
  have hprod : 39/80 ≤ ‖1 - t^3*y‖ * ‖Hf t y‖ := by nlinarith
  nlinarith

/-- Analyticity of a factor where the denominator does not vanish. -/
theorem analyticAt_αf {T y : ℂ → ℂ} {u : ℂ} (hT : AnalyticAt ℂ T u) (hy : AnalyticAt ℂ y u)
    (hH : Hf (T u) (y u) ≠ 0) : AnalyticAt ℂ (fun u => αf (T u) (y u)) u := by
  have hL : AnalyticAt ℂ (fun u => Lf (T u) (y u)) u := by unfold Lf; fun_prop
  have hHa : AnalyticAt ℂ (fun u => Hf (T u) (y u)) u := by unfold Hf bq; fun_prop
  exact hL.div hHa hH

theorem analyticAt_βf {T y : ℂ → ℂ} {u : ℂ} (hT : AnalyticAt ℂ T u) (hy : AnalyticAt ℂ y u)
    (hH : Hf (T u) (y u) ≠ 0) (hK : 1 - T u^3 * y u ≠ 0) :
    AnalyticAt ℂ (fun u => βf (T u) (y u)) u := by
  have hK' : AnalyticAt ℂ (fun u => Kf (T u) (y u)) u := by
    unfold Kf
    have hn : AnalyticAt ℂ (fun u => (1 - T u^2)^2 * y u) u := by fun_prop
    have hd : AnalyticAt ℂ (fun u => 1 - T u^3 * y u) u := by fun_prop
    exact hn.div hd hK
  have hHa : AnalyticAt ℂ (fun u => Hf (T u) (y u)) u := by unfold Hf bq; fun_prop
  exact hK'.div hHa hH

theorem meromorphicAt_αf {T y : ℂ → ℂ} {u : ℂ} (hT : AnalyticAt ℂ T u) (hy : AnalyticAt ℂ y u) :
    MeromorphicAt (fun u => αf (T u) (y u)) u := by
  have hL : AnalyticAt ℂ (fun u => Lf (T u) (y u)) u := by unfold Lf; fun_prop
  have hHa : AnalyticAt ℂ (fun u => Hf (T u) (y u)) u := by unfold Hf bq; fun_prop
  exact hL.meromorphicAt.div hHa.meromorphicAt

theorem meromorphicAt_βf {T y : ℂ → ℂ} {u : ℂ} (hT : AnalyticAt ℂ T u) (hy : AnalyticAt ℂ y u) :
    MeromorphicAt (fun u => βf (T u) (y u)) u := by
  have hn : AnalyticAt ℂ (fun u => (1 - T u^2)^2 * y u) u := by fun_prop
  have hd : AnalyticAt ℂ (fun u => 1 - T u^3 * y u) u := by fun_prop
  have hHa : AnalyticAt ℂ (fun u => Hf (T u) (y u)) u := by unfold Hf bq; fun_prop
  exact (hn.meromorphicAt.div hd.meromorphicAt).div hHa.meromorphicAt

set_option maxHeartbeats 1000000 in
/-- Local structure of an orbit: a finite part times an analytic nonvanishing tail. -/
theorem orbit_local {U : Set ℂ} (hU : IsOpen U) {T Y : ℂ → ℂ}
    (hT : AnalyticOnNhd ℂ T U) (hY : AnalyticOnNhd ℂ Y U) (hT1 : ∀ u ∈ U, ‖T u‖ < 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ Pt Rt : ℂ → ℂ, AnalyticAt ℂ Pt u₀ ∧ AnalyticAt ℂ Rt u₀ ∧ Pt u₀ ≠ 0 ∧
      ∀ᶠ u in 𝓝 u₀,
        orbP (T u) (Y u) = (∏ i ∈ Finset.range M, αf (T u) (T u^(2*i)*Y u)) * Pt u ∧
        orbQ (T u) (Y u) = (∑ j ∈ Finset.range M, βf (T u) (T u^(2*j)*Y u) *
            ∏ i ∈ Finset.range j, αf (T u) (T u^(2*i)*Y u)) +
          (∏ i ∈ Finset.range M, αf (T u) (T u^(2*i)*Y u)) * Rt u := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  set K := Metric.closedBall u₀ (r/2) with hK
  set B := Metric.ball u₀ (r/2) with hB
  have hKU : K ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hrU
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hu₀K : u₀ ∈ K := Metric.mem_closedBall_self (by linarith)
  have hu₀B : u₀ ∈ B := Metric.mem_ball_self (by linarith)
  have hKne : K.Nonempty := ⟨u₀, hu₀K⟩
  obtain ⟨um, hum, hmax⟩ := hKc.exists_isMaxOn hKne (f := fun u => ‖T u‖)
      ((hT.continuousOn.mono hKU).norm)
  set θ := ‖T um‖ with hθdef
  have hθ1 : θ < 1 := hT1 um (hKU hum)
  have hθ : ∀ u ∈ K, ‖T u‖ ≤ θ := fun u hu => hmax hu
  obtain ⟨C, hC⟩ : ∃ C, ∀ u ∈ K, ‖Y u‖ ≤ C := by
    obtain ⟨C, hC⟩ := hKc.bddAbove_image ((hY.continuousOn.mono hKU).norm)
    exact ⟨C, fun u hu => hC (mem_image_of_mem _ hu)⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC u₀ hu₀K)
  have hθ0 : 0 ≤ θ := norm_nonneg _
  have hθ2 : θ^2 < 1 := by nlinarith
  have htend : Tendsto (fun i : ℕ => C * (θ^2)^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ2).const_mul C
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/40)))
  refine ⟨M₀, fun M hM => ?_⟩
  have hy (u : ℂ) (hu : u ∈ K) (i : ℕ) : ‖T u^(2*i)*Y u‖ ≤ C*(θ^2)^i := by
    rw [norm_mul, norm_pow, pow_mul]
    calc (‖T u‖^2)^i * ‖Y u‖ ≤ (θ^2)^i * C := by
          gcongr
          · exact hθ u hu
          · exact hC u hu
      _ = C*(θ^2)^i := mul_comm _ _
  have hsmall (u : ℂ) (hu : u ∈ K) (i : ℕ) (hi : M₀ ≤ i) : ‖T u^(2*i)*Y u‖ ≤ 1/40 :=
    (hy u hu i).trans (hM₀ i hi)
  have hTle (u : ℂ) (hu : u ∈ K) : ‖T u‖ ≤ 1 := (hθ u hu).trans hθ1.le
  -- the tail factors
  let y (j : ℕ) (u : ℂ) : ℂ := T u^(2*(j+M))*Y u
  let f (j : ℕ) (u : ℂ) : ℂ := αf (T u) (y j u) - 1
  let v (j : ℕ) : ℝ := 25*(C*(θ^2)^(j+M))
  have hv : Summable v := by
    have := (summable_geometric_of_lt_one (by positivity) hθ2).mul_left (25*C*(θ^2)^M)
    refine this.congr (fun j => ?_)
    simp only [v, pow_add]
    ring
  have hyK (u : ℂ) (hu : u ∈ K) (j : ℕ) : ‖y j u‖ ≤ 1/40 := hsmall u hu (j+M) (by omega)
  have hf (u : ℂ) (hu : u ∈ K) (j : ℕ) : ‖f j u‖ ≤ v j :=
    (αf_sub_one_le (hTle u hu) (hyK u hu j)).trans
      (mul_le_mul_of_nonneg_left (hy u hu (j+M)) (by norm_num))
  have hHK (u : ℂ) (hu : u ∈ K) (j : ℕ) : Hf (T u) (y j u) ≠ 0 :=
    Hf_ne_zero_of_small (hTle u hu) (hyK u hu j)
  have hyan (j : ℕ) (u : ℂ) (hu : u ∈ K) : AnalyticAt ℂ (y j) u := by
    have h1 := hT u (hKU hu)
    have h2 := hY u (hKU hu)
    change AnalyticAt ℂ (fun u => T u^(2*(j+M))*Y u) u
    fun_prop
  have hαan (j : ℕ) (u : ℂ) (hu : u ∈ K) : AnalyticAt ℂ (fun u => αf (T u) (y j u)) u :=
    analyticAt_αf (hT u (hKU hu)) (hyan j u hu) (hHK u hu j)
  have hfc (j : ℕ) : ContinuousOn (f j) B := fun u hu =>
    ((hαan j u (hBK hu)).sub analyticAt_const).continuousAt.continuousWithinAt
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball hv
    (Eventually.of_forall (fun j u hu => hf u (hBK hu) j)) hfc
  let Pt : ℂ → ℂ := fun u => ∏' j, αf (T u) (y j u)
  have hPt_eq : Pt = fun u => ∏' j, (1 + f j u) := by
    funext u
    simp only [Pt, f, add_sub_cancel]
  have hPtd : DifferentiableOn ℂ Pt B := by
    rw [hPt_eq]
    refine hprod.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
      (Eventually.of_forall fun N => ?_) Metric.isOpen_ball
    intro u hu
    have : AnalyticAt ℂ (fun b => ∏ i ∈ Finset.range N, (1 + f i b)) u := by
      have hfa : ∀ i ∈ Finset.range N, AnalyticAt ℂ (fun b => 1 + f i b) u := fun i _ =>
        analyticAt_const.add ((hαan i u (hBK hu)).sub analyticAt_const)
      exact Finset.analyticAt_fun_prod _ hfa
    exact this.differentiableAt.differentiableWithinAt
  have hPta : AnalyticAt ℂ Pt u₀ :=
    hPtd.analyticAt (Metric.isOpen_ball.mem_nhds hu₀B)
  have hPt0 : Pt u₀ ≠ 0 := by
    rw [hPt_eq]
    refine tprod_one_add_ne_zero_of_summable (fun j => ?_) ?_
    · simp only [f, add_sub_cancel]
      exact αf_ne_zero_of_small (hTle u₀ hu₀K) (hyK u₀ hu₀K j)
    · exact hv.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hf u₀ hu₀K j)
  -- the tail sum
  let E : ℝ := Real.exp (∑' j, v j)
  let w (j : ℕ) : ℝ := 10*(C*(θ^2)^(j+M)) * E
  have hw : Summable w := by
    have := (summable_geometric_of_lt_one (by positivity) hθ2).mul_left (10*C*(θ^2)^M*E)
    refine this.congr (fun j => ?_)
    simp only [w, pow_add]
    ring
  have hprodle (u : ℂ) (hu : u ∈ K) (j : ℕ) :
      ‖∏ i ∈ Finset.range j, αf (T u) (y i u)‖ ≤ E := by
    have h1 : ∏ i ∈ Finset.range j, αf (T u) (y i u) = ∏ i ∈ Finset.range j, (1 + f i u) := by
      simp only [f, add_sub_cancel]
    have h2 := Finset.norm_prod_one_add_sub_one_le (Finset.range j) (fun i => f i u)
    have h3 : ∑ i ∈ Finset.range j, ‖f i u‖ ≤ ∑' i, v i :=
      (Finset.sum_le_sum (fun i _ => hf u hu i)).trans
        (hv.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (hf u hu i)))
    rw [h1]
    calc ‖∏ i ∈ Finset.range j, (1 + f i u)‖
        ≤ ‖∏ i ∈ Finset.range j, (1 + f i u) - 1‖ + ‖(1:ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ (Real.exp (∑ i ∈ Finset.range j, ‖f i u‖) - 1) + 1 := by rw [norm_one]; linarith
      _ ≤ E := by simp only [sub_add_cancel, E]; exact Real.exp_le_exp.mpr h3
  let g (j : ℕ) (u : ℂ) : ℂ := βf (T u) (y j u) * ∏ i ∈ Finset.range j, αf (T u) (y i u)
  have hg (u : ℂ) (hu : u ∈ K) (j : ℕ) : ‖g j u‖ ≤ w j := by
    simp only [g, w, norm_mul]
    exact mul_le_mul ((βf_le (hTle u hu) (hyK u hu j)).trans
      (mul_le_mul_of_nonneg_left (hy u hu (j+M)) (by norm_num))) (hprodle u hu j)
      (norm_nonneg _) (by positivity)
  have hK3 (u : ℂ) (hu : u ∈ K) (j : ℕ) : 1 - T u^3 * y j u ≠ 0 := by
    intro h
    have h3 : ‖T u^3 * y j u‖ ≤ 1/40 := by
      rw [norm_mul, norm_pow]
      calc ‖T u‖^3*‖y j u‖ ≤ 1*(1/40) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) (hTle u hu)) (hyK u hu j) (norm_nonneg _)
              zero_le_one
        _ = 1/40 := by norm_num
    have : T u^3 * y j u = 1 := by linear_combination -h
    rw [this, norm_one] at h3
    norm_num at h3
  let Rt : ℂ → ℂ := fun u => ∑' j, g j u
  have hRtd : DifferentiableOn ℂ Rt B := by
    refine Complex.differentiableOn_tsum_of_summable_norm hw (fun j u hu => ?_) Metric.isOpen_ball
      (fun j u hu => hg u (hBK hu) j)
    have hβ := analyticAt_βf (hT u (hKU (hBK hu))) (hyan j u (hBK hu)) (hHK u (hBK hu) j)
      (hK3 u (hBK hu) j)
    have hpa : AnalyticAt ℂ (fun b => ∏ i ∈ Finset.range j, αf (T b) (y i b)) u :=
      Finset.analyticAt_fun_prod _ (fun i _ => hαan i u (hBK hu))
    exact (hβ.mul hpa).differentiableAt.differentiableWithinAt
  have hRta : AnalyticAt ℂ Rt u₀ := hRtd.analyticAt (Metric.isOpen_ball.mem_nhds hu₀B)
  refine ⟨Pt, Rt, hPta, hRta, hPt0, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hu₀B] with u hu
  have huK := hBK hu
  let F : ℕ → ℂ := fun n => αf (T u) (T u^(2*n)*Y u)
  constructor
  · -- product
    have hmult : Multipliable fun n => F (n + M) := by
      have := multipliable_one_add_of_summable (f := fun j => f j u)
        (hv.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hf u huK j))
      simpa only [f, add_sub_cancel] using this
    have h := Multipliable.prod_mul_tprod_nat_mul' (f := F) hmult
    show ∏' i, F i = (∏ i ∈ Finset.range M, F i) * Pt u
    rw [← h]
  · -- sum
    let Gf : ℕ → ℂ := fun j => βf (T u) (T u^(2*j)*Y u) * ∏ i ∈ Finset.range j, F i
    have hsumtail : Summable fun j => g j u :=
      hw.of_norm_bounded (fun j => hg u huK j)
    have hterm (j : ℕ) : Gf (j + M) = (∏ i ∈ Finset.range M, F i) * g j u := by
      show βf (T u) (T u^(2*(j+M))*Y u) * ∏ i ∈ Finset.range (j+M), F i = _
      rw [show j + M = M + j from add_comm j M, Finset.prod_range_add]
      have h1 : ∏ x ∈ Finset.range j, F (M + x) =
          ∏ i ∈ Finset.range j, αf (T u) (y i u) :=
        Finset.prod_congr rfl (fun x _ => by simp only [F, y, add_comm M x])
      have h2 : βf (T u) (T u^(2*(M+j))*Y u) = βf (T u) (y j u) := by simp only [y, add_comm M j]
      rw [h1, h2]
      simp only [g]
      ring
    have hs : Summable fun j => Gf (j + M) :=
      (hsumtail.mul_left (∏ i ∈ Finset.range M, F i)).congr (fun j => (hterm j).symm)
    have hfull : Summable Gf := (summable_nat_add_iff M).mp hs
    have h := hfull.sum_add_tsum_nat_add M
    show ∑' j, Gf j = (∑ j ∈ Finset.range M, Gf j) + (∏ i ∈ Finset.range M, F i) * Rt u
    rw [← h]
    congr 1
    simp only [hterm, Rt]
    rw [tsum_mul_left]

/-- The continued generating function in the variables `(t, W)`. -/
def ηf (t W : ℂ) : ℂ := -(1-t^2)^2*W/(t^2*(t-W)*(1-W)^2)
def P2 (t W : ℂ) : ℂ := αf t (W/t) * orbP t (t*W)
def Q2 (t W : ℂ) : ℂ := βf t (W/t) + αf t (W/t) * orbQ t (t*W)
def Efun (t W : ℂ) : ℂ := 1 + t*(1-t)/(1+t) * ((ηf t W - Q2 t W)/P2 t W * orbP t 1 + orbQ t 1)


/-! ## The uniformizing variable -/

/-- `p = 1 + 2√2`; the branch point is the root `t0 ∈ (0,1)` of `t^2 - p t + 1`. -/
def pp : ℝ := 1 + 2*Real.sqrt 2
def t0 : ℝ := (pp - Real.sqrt (pp^2 - 4))/2

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrt2_bounds : 1.41 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem pp_bounds : 3.82 < pp ∧ pp < 3.84 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  unfold pp
  constructor <;> linarith

theorem t0_quad : t0^2 - pp*t0 + 1 = 0 := by
  have hp := pp_bounds
  have hD : 0 ≤ pp^2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hD
  unfold t0
  nlinarith [hs]

theorem t0_bounds : 0.25 < t0 ∧ t0 < 0.3 := by
  obtain ⟨hp1, hp2⟩ := pp_bounds
  have hD : 0 ≤ pp^2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (pp^2 - 4)
  unfold t0
  constructor
  · -- sqrt(pp^2-4) < pp - 0.5
    have : Real.sqrt (pp^2-4) < pp - 0.5 := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  · have : pp - 0.6 < Real.sqrt (pp^2-4) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith

theorem t0_pos : 0 < t0 := by have := t0_bounds; linarith
theorem t0_lt_one : t0 < 1 := by have := t0_bounds; linarith

def τ : ℂ := (t0 : ℂ)

theorem τ_ne_zero : τ ≠ 0 := by
  unfold τ; exact_mod_cast t0_pos.ne'

theorem τ_quad : τ^2 - (pp:ℂ)*τ + 1 = 0 := by
  unfold τ; exact_mod_cast t0_quad

theorem norm_τ : ‖τ‖ = t0 := by
  unfold τ; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0_pos]

/-- The two quadratic factors of `Δ(t) = t^4 - 2t^3 - 5t^2 - 2t + 1`. -/
def Apoly (t : ℂ) : ℂ := t^2 - (pp:ℂ)*t + 1
def Bpoly (t : ℂ) : ℂ := t^2 + ((pp:ℂ) - 2)*t + 1
def Δp (t : ℂ) : ℂ := t^4 - 2*t^3 - 5*t^2 - 2*t + 1

theorem pp_rel : (pp:ℂ) * ((pp:ℂ) - 2) = 7 := by
  have h : pp * (pp - 2) = 7 := by
    unfold pp; nlinarith [sqrt2_sq]
  exact_mod_cast h

theorem Δp_factor (t : ℂ) : Δp t = Apoly t * Bpoly t := by
  unfold Δp Apoly Bpoly
  linear_combination t^2 * pp_rel

theorem disc_identity (t : ℂ) : bq t ^ 2 - 4*t^3 = (1-t)^2 * Δp t := by
  unfold bq Δp; ring

/-- `B(t)` stays in the slit plane on the unit disc (its roots lie on the unit circle). -/
theorem Bpoly_slitPlane {t : ℂ} (ht : ‖t‖ < 1) : Bpoly t ∈ Complex.slitPlane := by
  obtain ⟨hp1, hp2⟩ := pp_bounds
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push_neg at h
  obtain ⟨hre, him⟩ := h
  set c : ℝ := pp - 2
  have hc1 : 1.8 < c := by simp only [c]; linarith
  have hc2 : c < 1.9 := by simp only [c]; linarith
  have hB : Bpoly t = t^2 + (c:ℂ)*t + 1 := by
    simp only [Bpoly, c]; push_cast; ring
  rw [hB] at hre him
  have ht2 : t.re^2 + t.im^2 < 1 := by
    have := Complex.sq_norm t
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg t]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, pow_two] at hre him
  -- imaginary part: t.im * (2 t.re + c) = 0
  have him' : t.im * (2*t.re + c) = 0 := by linarith
  have hcc : c^2 < 4 := by nlinarith
  rcases mul_eq_zero.mp him' with h0 | h0
  · rw [h0] at hre
    nlinarith [sq_nonneg (2*t.re + c)]
  · have hr : t.re = -c/2 := by linarith
    rw [hr] at hre ht2
    nlinarith

def u0 : ℂ := Complex.I * (Real.sqrt t0 : ℂ)

theorem u0_sq : u0^2 = -τ := by
  unfold u0 τ
  rw [mul_pow, Complex.I_sq]
  have : ((Real.sqrt t0 : ℂ))^2 = (t0 : ℂ) := by
    exact_mod_cast Real.sq_sqrt t0_pos.le
  rw [this]; ring

theorem u0_ne_zero : u0 ≠ 0 := by
  intro h
  have := u0_sq
  rw [h] at this
  have h2 : τ = 0 := by linear_combination this
  exact τ_ne_zero h2

theorem norm_u0 : ‖u0‖ < 1 := by
  have h : ‖u0‖^2 = t0 := by
    rw [← norm_pow, u0_sq, norm_neg, norm_τ]
  have h1 := t0_lt_one
  nlinarith [norm_nonneg u0]

def Tm (u : ℂ) : ℂ := (u^2 + τ)/(1 + τ*u^2)

theorem den_ne {u : ℂ} (hu : ‖u‖ < 1) : 1 + τ*u^2 ≠ 0 := by
  intro h
  have h1 : ‖τ*u^2‖ = 1 := by
    have : τ*u^2 = -1 := by linear_combination h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, norm_pow, norm_τ] at h1
  have := t0_lt_one
  have h2 : ‖u‖^2 < 1 := by nlinarith [norm_nonneg u]
  nlinarith [t0_pos, sq_nonneg ‖u‖]

theorem norm_Tm_lt {u : ℂ} (hu : ‖u‖ < 1) : ‖Tm u‖ < 1 := by
  have hd := den_ne hu
  have hτ := norm_τ
  set m := u^2 with hm
  have hm1 : ‖m‖ < 1 := by rw [hm, norm_pow]; nlinarith [norm_nonneg u]
  unfold Tm
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  -- |m + τ|^2 < |1 + τ m|^2  ⟺  (1-τ^2)(1-|m|^2) > 0
  have key : ‖m + τ‖^2 < ‖1 + τ*m‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hτr : τ.re = t0 := by simp [τ]
    have hτi : τ.im = 0 := by simp [τ]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hτr, hτi,
      Complex.one_re, Complex.one_im]
    have hmn : m.re^2 + m.im^2 < 1 := by
      have := Complex.sq_norm m
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg m]
    have h0 := t0_pos
    have h1 := t0_lt_one
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hmn), mul_pos h0 h0]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

theorem Tm_u0 : Tm u0 = 0 := by
  unfold Tm; rw [u0_sq]; simp

theorem Tm_neg (u : ℂ) : Tm (-u) = Tm u := by unfold Tm; ring

theorem analyticAt_Tm {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ Tm u := by
  have hd := den_ne hu
  unfold Tm
  fun_prop (disch := exact hd)

/-- Analytic square root of `B(T u)` (principal branch). -/
def sqB (u : ℂ) : ℂ := (Bpoly (Tm u)) ^ ((2:ℂ)⁻¹)

theorem sqB_sq (u : ℂ) : sqB u ^ 2 = Bpoly (Tm u) := by
  have := Complex.cpow_nat_inv_pow (Bpoly (Tm u)) (n := 2) two_ne_zero
  simpa [sqB] using this

theorem analyticAt_sqB {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ sqB u := by
  have hT := analyticAt_Tm hu
  have hB : AnalyticAt ℂ (fun u => Bpoly (Tm u)) u := by unfold Bpoly; fun_prop
  exact hB.cpow analyticAt_const (Bpoly_slitPlane (norm_Tm_lt hu))

theorem Apoly_Tm {u : ℂ} (hu : ‖u‖ < 1) :
    Apoly (Tm u) = (u/u0 * (1-τ^2)/(1+τ*u^2))^2 := by
  have hd := den_ne hu
  have hτ := τ_ne_zero
  have hu0 := u0_ne_zero
  have hq := τ_quad
  have hpp : (pp:ℂ) = (τ^2 + 1)/τ := by
    rw [eq_div_iff hτ]
    linear_combination -hq
  have hpτ : (pp:ℂ)*τ = τ^2 + 1 := by linear_combination -hq
  have e1 : (u^2 + τ)/(1 + τ*u^2) * (1 + τ*u^2) = u^2 + τ := div_mul_cancel₀ _ hd
  have key0 : Apoly (Tm u) * (τ*(1+τ*u^2)^2) = -(u^2*(1-τ^2)^2) := by
    unfold Apoly Tm
    calc (((u^2 + τ)/(1 + τ*u^2))^2 - (pp:ℂ) * ((u^2 + τ)/(1 + τ*u^2)) + 1) * (τ*(1+τ*u^2)^2)
        = τ*((u^2 + τ)/(1 + τ*u^2) * (1 + τ*u^2))^2
          - ((pp:ℂ)*τ)*((u^2 + τ)/(1 + τ*u^2) * (1 + τ*u^2))*(1+τ*u^2) + τ*(1+τ*u^2)^2 := by ring
      _ = -(u^2*(1-τ^2)^2) := by rw [e1, hpτ]; ring
  have key : Apoly (Tm u) = -(u^2*(1-τ^2)^2)/(τ*(1+τ*u^2)^2) :=
    eq_div_of_mul_eq (mul_ne_zero hτ (pow_ne_zero 2 hd)) key0
  have key2 : (u/u0 * (1-τ^2)/(1+τ*u^2))^2 = -(u^2*(1-τ^2)^2)/(τ*(1+τ*u^2)^2) := by
    rw [div_pow, mul_pow, div_pow, u0_sq]
    field_simp
  rw [key, key2]

def Sm (u : ℂ) : ℂ := u/u0 * (1-τ^2)/(1+τ*u^2) * sqB u

theorem Sm_sq {u : ℂ} (hu : ‖u‖ < 1) : Sm u ^ 2 = Δp (Tm u) := by
  rw [Δp_factor, Apoly_Tm hu, ← sqB_sq, Sm, mul_pow]

theorem analyticAt_Sm {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ Sm u := by
  have hd := den_ne hu
  have hs := analyticAt_sqB hu
  have hu0 := u0_ne_zero
  unfold Sm
  fun_prop (disch := assumption)

theorem Sm_neg {u : ℂ} : Sm (-u) = -Sm u := by
  unfold Sm sqB; rw [Tm_neg]; ring

theorem Sm_u0 : Sm u0 = 1 := by
  have hu0 := u0_ne_zero
  have h1 : 1 + τ*u0^2 = 1 - τ^2 := by rw [u0_sq]; ring
  have h2 : (1:ℂ) - τ^2 ≠ 0 := by
    intro h
    have : τ^2 = 1 := by linear_combination -h
    have h3 : ‖τ‖^2 = 1 := by rw [← norm_pow, this, norm_one]
    rw [norm_τ] at h3
    have := t0_lt_one; have := t0_pos
    nlinarith
  unfold Sm sqB
  rw [Tm_u0, h1]
  simp [Bpoly]
  field_simp

def Wm (u : ℂ) : ℂ := ((1 - Tm u) * Sm u - bq (Tm u))/2

theorem Wm_quad {u : ℂ} (hu : ‖u‖ < 1) : Wm u ^ 2 + bq (Tm u) * Wm u + Tm u ^ 3 = 0 := by
  have h := Sm_sq hu
  have hd := disc_identity (Tm u)
  unfold Wm
  linear_combination (1/4 * (1 - Tm u)^2) * h - 1/4 * hd

theorem Wm_neg {u : ℂ} : Wm (-u) = -bq (Tm u) - Wm u := by
  unfold Wm; rw [Sm_neg, Tm_neg]; ring

theorem Wm_u0 : Wm u0 = 0 := by
  unfold Wm; rw [Sm_u0, Tm_u0]; simp [bq]

theorem analyticAt_Wm {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ Wm u := by
  have h1 := analyticAt_Tm hu
  have h2 := analyticAt_Sm hu
  unfold Wm bq
  fun_prop

/-- Every point of the disc is a value of `Tm` (two preimages `±u`). -/
theorem exists_Tm_eq {t : ℂ} (ht : ‖t‖ < 1) : ∃ u : ℂ, ‖u‖ < 1 ∧ Tm u = t := by
  have hτn := norm_τ
  have h0 := t0_pos
  have h1 := t0_lt_one
  have hd : 1 - τ*t ≠ 0 := by
    intro h
    have : ‖τ*t‖ = 1 := by
      have e : τ*t = 1 := by linear_combination -h
      rw [e, norm_one]
    rw [norm_mul, hτn] at this
    nlinarith [norm_nonneg t]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((t - τ)/(1 - τ*t)) (n := 2) two_pos
  -- |m| < 1 for the Möbius image
  have hm : ‖(t - τ)/(1 - τ*t)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
    have key : ‖t - τ‖^2 < ‖1 - τ*t‖^2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hτr : τ.re = t0 := by simp [τ]
      have hτi : τ.im = 0 := by simp [τ]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, hτr, hτi,
        Complex.one_re, Complex.one_im]
      have hmn : t.re^2 + t.im^2 < 1 := by
        have := Complex.sq_norm t
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg t]
      nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hmn), mul_pos h0 h0]
    nlinarith [norm_nonneg (t-τ), norm_nonneg (1-τ*t)]
  have hun : ‖u‖ < 1 := by
    have : ‖u‖^2 < 1 := by rw [← norm_pow, hu]; exact hm
    nlinarith [norm_nonneg u]
  refine ⟨u, hun, ?_⟩
  have hden := den_ne hun
  rw [hu] at hden
  unfold Tm
  have hd' : 1 - t*τ ≠ 0 := by rwa [mul_comm]
  rw [hu, div_eq_iff hden]
  field_simp
  ring


/-! ## Zeros of `F_N(t) = 1 + b(t) t^(2N) + t^(4N+3)` inside the unit disc -/

def FN (N : ℕ) (t : ℂ) : ℂ := 1 + bq t * t^(2*N) + t^(4*N+3)

def r7 : ℂ := (Real.sqrt 7 : ℂ)
theorem r7_sq : r7^2 = 7 := by
  unfold r7; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)

def ys : ℂ := -(3 - r7) * (1 + Complex.I) / 2
def yss : ℂ := -(3 + r7) * (1 + Complex.I) / 2
def flim (s : ℂ) : ℂ := 1 + (3 - 3*Complex.I) * Complex.exp (2*s) - Complex.I * Complex.exp (4*s)

theorem exp_four (s : ℂ) : Complex.exp (4*s) = Complex.exp (2*s)^2 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem flim_factor (s : ℂ) :
    flim s = -Complex.I * (Complex.exp (2*s) - ys) * (Complex.exp (2*s) - yss) := by
  unfold flim ys yss
  rw [exp_four]
  linear_combination (3*Complex.exp (2*s) + Complex.I*(9 - r7^2)/4 + (9 - r7^2)/2) * Complex.I_sq
    + (1/2 : ℂ) * r7_sq

theorem sqrt7_bounds : 2.64 < Real.sqrt 7 ∧ Real.sqrt 7 < 2.65 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem norm_one_add_I : ‖(1:ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; norm_num

theorem norm_ys : ‖ys‖ < 1/2 := by
  obtain ⟨h1, h2⟩ := sqrt7_bounds
  have e : ys = (((-(3 - Real.sqrt 7)/2 : ℝ)) : ℂ) * (1 + Complex.I) := by
    unfold ys r7; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, norm_one_add_I, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  have hs2 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 := Real.sqrt_nonneg 2
  nlinarith

theorem norm_yss : 1 < ‖yss‖ := by
  obtain ⟨h1, h2⟩ := sqrt7_bounds
  have e : yss = (((-(3 + Real.sqrt 7)/2 : ℝ)) : ℂ) * (1 + Complex.I) := by
    unfold yss r7; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, norm_one_add_I, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  have hs2 : 1.4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

theorem ys_mul_yss : ys * yss = Complex.I := by
  unfold ys yss
  linear_combination (-(1 + 2*Complex.I + Complex.I^2)/4) * r7_sq + (1/2:ℂ) * Complex.I_sq

theorem ys_ne_zero : ys ≠ 0 := by
  intro h
  have := ys_mul_yss
  rw [h, zero_mul] at this
  exact Complex.I_ne_zero this.symm

def sStar : ℂ := Complex.log ys / 2

theorem exp_sStar : Complex.exp (2*sStar) = ys := by
  unfold sStar
  rw [show 2 * (Complex.log ys / 2) = Complex.log ys by ring, Complex.exp_log ys_ne_zero]

theorem re_sStar : sStar.re < -1/5 := by
  unfold sStar
  rw [Complex.div_ofNat_re, Complex.log_re]
  have h1 := norm_ys
  have h0 : 0 < ‖ys‖ := norm_pos_iff.mpr ys_ne_zero
  have : Real.log ‖ys‖ < -2/5 := by
    rw [Real.log_lt_iff_lt_exp h0]
    have := Real.add_one_le_exp (-2/5 : ℝ)
    linarith
  linarith

theorem flim_sStar : flim sStar = 0 := by
  rw [flim_factor, exp_sStar]; ring

def ρs : ℝ := 1/10

theorem flim_ne_on_sphere {s : ℂ} (hs : s ∈ Metric.sphere sStar ρs) : flim s ≠ 0 := by
  have hd : ‖s - sStar‖ = 1/10 := by simpa [ρs, dist_eq_norm] using hs
  rw [flim_factor]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_) ?_
  · intro h
    have h1 : Complex.exp (2*s - 2*sStar) = 1 := by
      rw [Complex.exp_sub, sub_eq_zero.mp h, exp_sStar, div_self ys_ne_zero]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2 : ‖2*s - 2*sStar‖ = 1/5 := by
      rw [show 2*s - 2*sStar = 2*(s - sStar) by ring, norm_mul, hd]; norm_num
    rw [hn, norm_mul, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h2
    rcases eq_or_ne n 0 with hn0 | hn0
    · rw [hn0] at h2; simp at h2
    · have : (1:ℝ) ≤ |(n:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_gt_three]
  · intro h
    have h1 : ‖Complex.exp (2*s)‖ < 1 := by
      rw [Complex.norm_exp]
      have : (2*s).re < 0 := by
        have hre : |s.re - sStar.re| ≤ 1/10 := by
          rw [← hd, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have := re_sStar
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        rw [abs_le] at hre
        linarith
      exact (Real.exp_lt_exp.mpr this).trans_eq Real.exp_zero
    rw [sub_eq_zero.mp h] at h1
    linarith [norm_yss]

theorem bq_I : bq Complex.I = 3 - 3*Complex.I := by
  unfold bq; linear_combination (Complex.I - 2) * Complex.I_sq

theorem bq_lip {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 1) : ‖bq x - bq y‖ ≤ 15*‖x - y‖ := by
  have e : bq x - bq y = (x - y) * (-2 - 2*(x+y) + (x^2 + x*y + y^2)) := by unfold bq; ring
  rw [e, norm_mul, mul_comm]
  gcongr
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  calc ‖-2 - 2*(x+y) + (x^2 + x*y + y^2)‖
      ≤ ‖(-2:ℂ) - 2*(x+y)‖ + ‖x^2 + x*y + y^2‖ := norm_add_le _ _
    _ ≤ (2 + 2*(‖x‖+‖y‖)) + (‖x‖^2 + ‖x‖*‖y‖ + ‖y‖^2) := by
        gcongr
        · calc ‖(-2:ℂ) - 2*(x+y)‖ ≤ ‖(-2:ℂ)‖ + ‖2*(x+y)‖ := norm_sub_le _ _
            _ ≤ 2 + 2*(‖x‖+‖y‖) := by
              rw [norm_neg, norm_mul, Complex.norm_ofNat]
              gcongr
              exact norm_add_le _ _
        · calc ‖x^2 + x*y + y^2‖ ≤ ‖x^2‖ + ‖x*y‖ + ‖y^2‖ := norm_add₃_le
            _ = ‖x‖^2 + ‖x‖*‖y‖ + ‖y‖^2 := by rw [norm_pow, norm_mul, norm_pow]
    _ ≤ 15 := by nlinarith

/-- The rescaled polynomial `F_N(i e^{s/N})` for even `N`. -/
theorem FN_rescaled (k : ℕ) (hk : 0 < k) (s : ℂ) :
    FN (2*k) (Complex.I * Complex.exp (s/(2*k : ℕ))) =
      1 + bq (Complex.I * Complex.exp (s/(2*k : ℕ))) * Complex.exp (2*s) -
        Complex.I * Complex.exp (4*s) * Complex.exp (3*(s/(2*k : ℕ))) := by
  have hN : ((2*k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2*k ≠ 0)
  have h1 : Complex.exp (s/(2*k : ℕ))^(2*(2*k)) = Complex.exp (2*s) := by
    rw [← Complex.exp_nat_mul]; congr 1; field_simp; push_cast; ring
  have h2 : Complex.exp (s/(2*k : ℕ))^(4*(2*k)+3) = Complex.exp (4*s) * Complex.exp (3*(s/(2*k : ℕ))) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; field_simp; push_cast; ring
  have hI1 : Complex.I^(2*(2*k)) = 1 := by
    rw [pow_mul, pow_mul, Complex.I_sq]; norm_num
  have hI2 : Complex.I^(4*(2*k)+3) = -Complex.I := by
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [pow_succ, Complex.I_sq]; ring
  unfold FN
  rw [mul_pow, mul_pow, h1, h2, hI1, hI2]
  ring

theorem FN_approx (k : ℕ) (hk : 0 < k) {s : ℂ} (hs : s.re ≤ 0) (hsk : 2*‖s‖ ≤ k) :
    ‖FN (2*k) (Complex.I * Complex.exp (s/(2*k : ℕ))) - flim s‖ ≤ 36*‖s‖/(2*k) := by
  have hN : (0:ℝ) < (2*k : ℕ) := by exact_mod_cast (by omega : 0 < 2*k)
  set h := s/(2*k : ℕ) with hh
  have hhn : ‖h‖ = ‖s‖/(2*k) := by
    rw [hh, norm_div, Complex.norm_natCast]; push_cast; ring
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hhle : ‖h‖ ≤ 1/4 := by
    rw [hhn, div_le_iff₀ (by positivity)]; linarith
  have he1 : ‖Complex.exp h - 1‖ ≤ 2*‖h‖ := Complex.norm_exp_sub_one_le (by linarith)
  have he3 : ‖Complex.exp (3*h) - 1‖ ≤ 2*‖3*h‖ := Complex.norm_exp_sub_one_le (by
    rw [norm_mul, Complex.norm_ofNat]; linarith)
  have htI : ‖Complex.I * Complex.exp h - Complex.I‖ ≤ 2*‖h‖ := by
    rw [show Complex.I * Complex.exp h - Complex.I = Complex.I * (Complex.exp h - 1) by ring,
      norm_mul, Complex.norm_I, one_mul]; exact he1
  have ht2 : ‖Complex.I * Complex.exp h‖ ≤ 2 := by
    have := norm_le_norm_sub_add (Complex.I * Complex.exp h) Complex.I
    rw [Complex.norm_I] at this; linarith
  have hb := bq_lip ht2 (by rw [Complex.norm_I])
  rw [bq_I] at hb
  have hE2 : ‖Complex.exp (2*s)‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith
  have hE4 : ‖Complex.exp (4*s)‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith
  rw [FN_rescaled k hk s]
  have e : 1 + bq (Complex.I * Complex.exp h) * Complex.exp (2*s) -
        Complex.I * Complex.exp (4*s) * Complex.exp (3*h) - flim s =
      (bq (Complex.I * Complex.exp h) - (3 - 3*Complex.I)) * Complex.exp (2*s) -
        Complex.I * Complex.exp (4*s) * (Complex.exp (3*h) - 1) := by
    unfold flim; ring
  rw [e]
  calc ‖(bq (Complex.I * Complex.exp h) - (3 - 3*Complex.I)) * Complex.exp (2*s) -
        Complex.I * Complex.exp (4*s) * (Complex.exp (3*h) - 1)‖
      ≤ ‖bq (Complex.I * Complex.exp h) - (3 - 3*Complex.I)‖ * ‖Complex.exp (2*s)‖ +
        ‖Complex.exp (4*s)‖ * ‖Complex.exp (3*h) - 1‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
    _ ≤ (15*(2*‖h‖)) * 1 + 1 * (2*(3*‖h‖)) := by
        gcongr
        · exact hb.trans (by gcongr)
        · rw [norm_mul, Complex.norm_ofNat] at he3; exact he3
    _ = 36*‖h‖ := by ring
    _ = 36*‖s‖/(2*k) := by rw [hhn]; ring

/-- Infinitely many `F_N` have a zero in the punctured unit disc. -/
theorem exists_zero_FN (N₀ : ℕ) : ∃ N ≥ N₀, ∃ t : ℂ, ‖t‖ < 1 ∧ t ≠ 0 ∧ FN N t = 0 := by
  -- minimum of |flim| on the sphere
  have hsph : IsCompact (Metric.sphere sStar ρs) := isCompact_sphere _ _
  have hne : (Metric.sphere sStar ρs).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num [ρs])
  have hcont : Continuous flim := by unfold flim; fun_prop
  obtain ⟨s₁, hs₁, hmin⟩ := hsph.exists_isMinOn hne (f := fun s => ‖flim s‖)
    hcont.norm.continuousOn
  set m := ‖flim s₁‖ with hm
  have hm0 : 0 < m := norm_pos_iff.mpr (flim_ne_on_sphere hs₁)
  set R := ‖sStar‖ + ρs with hR
  have hR0 : 0 ≤ R := by rw [hR]; unfold ρs; positivity
  -- choose k large
  obtain ⟨k, hk⟩ := exists_nat_gt (N₀ + 2*R + 144*R/m)
  have hk0 : 0 < k := by
    have : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  have hkR : 2*R ≤ k := by
    have : 0 ≤ 144*R/m := by positivity
    have : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have hkm : 36*R/(2*k) < m/4 := by
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk0
    rw [div_lt_iff₀ (by positivity)]
    have : 144*R/m < k := by
      have : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hm0] at this
    nlinarith
  refine ⟨2*k, by have : (N₀:ℝ) < k := by linarith [hR0, show 0 ≤ 144*R/m by positivity]
                  have : N₀ < k := by exact_mod_cast this
                  omega, ?_⟩
  set G : ℂ → ℂ := fun s => FN (2*k) (Complex.I * Complex.exp (s/(2*k : ℕ))) with hG
  have hball (s : ℂ) (hs : s ∈ Metric.closedBall sStar ρs) : s.re ≤ 0 ∧ ‖s‖ ≤ R := by
    have hd : ‖s - sStar‖ ≤ ρs := by simpa [dist_eq_norm] using hs
    constructor
    · have hre : |s.re - sStar.re| ≤ ρs := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hd
      rw [abs_le] at hre
      have := re_sStar
      simp only [ρs] at hre
      linarith
    · have := norm_le_norm_sub_add s sStar
      linarith
  have happrox (s : ℂ) (hs : s ∈ Metric.closedBall sStar ρs) : ‖G s - flim s‖ < m/4 := by
    obtain ⟨hre, hn⟩ := hball s hs
    have := FN_approx k hk0 hre (by linarith)
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk0
    calc ‖G s - flim s‖ ≤ 36*‖s‖/(2*k) := this
      _ ≤ 36*R/(2*k) := by gcongr
      _ < m/4 := hkm
  by_contra hno
  push_neg at hno
  have hG0 (s : ℂ) (hs : s ∈ Metric.closedBall sStar ρs) : G s ≠ 0 := by
    intro h0
    obtain ⟨hre, _⟩ := hball s hs
    have hre' : s.re < 0 := by
      have hd : ‖s - sStar‖ ≤ ρs := by simpa [dist_eq_norm] using hs
      have hre2 : |s.re - sStar.re| ≤ ρs := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hd
      rw [abs_le] at hre2
      have := re_sStar
      simp only [ρs] at hre2
      linarith
    have ht1 : ‖Complex.I * Complex.exp (s/(2*k : ℕ))‖ < 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      rw [Complex.div_natCast_re]
      apply div_neg_of_neg_of_pos hre'
      exact_mod_cast (by omega : 0 < 2*k)
    exact hno _ ht1 (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) h0
  have hGd : Differentiable ℂ G := by
    intro s
    simp only [hG, FN, bq]
    fun_prop
  have hdc : DiffContOnCl ℂ (fun s => (G s)⁻¹) (Metric.ball sStar ρs) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num [ρs])]
    intro s hs
    exact ((hGd s).inv (hG0 s hs)).differentiableWithinAt
  have hfront : ∀ z ∈ frontier (Metric.ball sStar ρs), ‖(G z)⁻¹‖ ≤ (3*m/4)⁻¹ := by
    intro z hz
    rw [frontier_ball _ (by norm_num [ρs])] at hz
    have hzc : z ∈ Metric.closedBall sStar ρs := Metric.sphere_subset_closedBall hz
    have hlow : 3*m/4 ≤ ‖G z‖ := by
      have h1 : m ≤ ‖flim z‖ := hmin hz
      have h2 := happrox z hzc
      have h3 := norm_sub_norm_le (flim z) (G z)
      rw [norm_sub_rev] at h2
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by positivity) hlow
  have hcen := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfront
    (subset_closure (Metric.mem_ball_self (by norm_num [ρs])))
  have hup : ‖G sStar‖ < m/4 := by
    have := happrox sStar (Metric.mem_closedBall_self (by norm_num [ρs]))
    rwa [flim_sStar, sub_zero] at this
  have hGs0 := hG0 sStar (Metric.mem_closedBall_self (by norm_num [ρs]))
  rw [norm_inv] at hcen
  have hpos : 0 < ‖G sStar‖ := norm_pos_iff.mpr hGs0
  have : 3*m/4 ≤ ‖G sStar‖ := by
    have := (inv_le_inv₀ hpos (by positivity)).mp hcen
    linarith
  linarith

/-! ## The continued generating function on the `u`-disc and its poles -/

def Eu (u : ℂ) : ℂ := Efun (Tm u) (Wm u)

def uDisc : Set ℂ := Metric.ball 0 1

theorem mem_uDisc {u : ℂ} : u ∈ uDisc ↔ ‖u‖ < 1 := by
  simp [uDisc, Metric.mem_ball, dist_zero_right]

theorem isOpen_uDisc : IsOpen uDisc := Metric.isOpen_ball

theorem analyticOnNhd_Tm : AnalyticOnNhd ℂ Tm uDisc := fun u hu => analyticAt_Tm (mem_uDisc.mp hu)
theorem analyticOnNhd_Wm : AnalyticOnNhd ℂ Wm uDisc := fun u hu => analyticAt_Wm (mem_uDisc.mp hu)
theorem Tm_lt_one : ∀ u ∈ uDisc, ‖Tm u‖ < 1 := fun u hu => norm_Tm_lt (mem_uDisc.mp hu)

/-- Orbit functions along analytic data are meromorphic. -/
theorem meromorphicAt_orbit {T Y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hT : AnalyticOnNhd ℂ T U) (hY : AnalyticOnNhd ℂ Y U) (hT1 : ∀ u ∈ U, ‖T u‖ < 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) :
    MeromorphicAt (fun u => orbP (T u) (Y u)) u₀ ∧ MeromorphicAt (fun u => orbQ (T u) (Y u)) u₀ := by
  obtain ⟨M₀, hM₀⟩ := orbit_local hU hT hY hT1 hu₀
  obtain ⟨Pt, Rt, hPt, hRt, -, hev⟩ := hM₀ M₀ le_rfl
  have hTa := hT u₀ hu₀
  have hYa := hY u₀ hu₀
  have hyi (i : ℕ) : AnalyticAt ℂ (fun u => T u^(2*i)*Y u) u₀ := by fun_prop
  have hα (i : ℕ) : MeromorphicAt (fun u => αf (T u) (T u^(2*i)*Y u)) u₀ :=
    meromorphicAt_αf hTa (hyi i)
  have hβ (i : ℕ) : MeromorphicAt (fun u => βf (T u) (T u^(2*i)*Y u)) u₀ :=
    meromorphicAt_βf hTa (hyi i)
  have hprod (j : ℕ) : MeromorphicAt
      (fun u => ∏ i ∈ Finset.range j, αf (T u) (T u^(2*i)*Y u)) u₀ :=
    MeromorphicAt.fun_prod (fun i _ => hα i)
  constructor
  · apply ((hprod M₀).mul hPt.meromorphicAt).congr
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with u hu
    exact hu.1.symm
  · have hsum : MeromorphicAt (fun u => ∑ j ∈ Finset.range M₀, βf (T u) (T u^(2*j)*Y u) *
        ∏ i ∈ Finset.range j, αf (T u) (T u^(2*i)*Y u)) u₀ :=
      MeromorphicAt.fun_sum (fun j _ => (hβ j).mul (hprod j))
    apply (hsum.add ((hprod M₀).mul hRt.meromorphicAt)).congr
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with u hu
    exact hu.2.symm

/-! ### Order bookkeeping -/

theorem ord_zero_of_analytic {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h : f x ≠ 0) :
    meromorphicOrderAt f x = 0 := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr h]; rfl

theorem ord_top_zero (x : ℂ) : meromorphicOrderAt (fun _ : ℂ => (0:ℂ)) x = ⊤ :=
  meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)

theorem ord_sum_ge {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ} {c : WithTop ℤ}
    (hf : ∀ j ∈ s, MeromorphicAt (f j) x) (hc : ∀ j ∈ s, c ≤ meromorphicOrderAt (f j) x) :
    c ≤ meromorphicOrderAt (fun u => ∑ j ∈ s, f j u) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [ord_top_zero]; exact le_top
  | insert a s ha ih =>
    have hs : MeromorphicAt (fun u => ∑ j ∈ s, f j u) x :=
      MeromorphicAt.fun_sum (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have e : (fun u => ∑ j ∈ insert a s, f j u) = f a + fun u => ∑ j ∈ s, f j u := by
      funext u; simp [Finset.sum_insert ha]
    rw [e]
    exact le_trans (le_min (hc a (Finset.mem_insert_self a s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hc j (Finset.mem_insert_of_mem hj))))
      (meromorphicOrderAt_add (hf a (Finset.mem_insert_self a s)) hs)

theorem ord_prod_range {f : ℕ → ℂ → ℂ} {x : ℂ} {k : ℕ}
    (hf : ∀ i, MeromorphicAt (f i) x) (h0 : ∀ i, i ≠ k → meromorphicOrderAt (f i) x = 0) (j : ℕ) :
    meromorphicOrderAt (fun u => ∏ i ∈ Finset.range j, f i u) x =
      if k < j then meromorphicOrderAt (f k) x else 0 := by
  have e : (fun u => ∏ i ∈ Finset.range j, f i u) = ∏ i ∈ Finset.range j, f i := by
    funext u; simp [Finset.prod_apply]
  rw [e, meromorphicOrderAt_prod (fun i _ => hf i)]
  split_ifs with hkj
  · rw [Finset.sum_eq_single k (fun i _ hik => h0 i hik)
      (fun h => absurd (Finset.mem_range.mpr hkj) h)]
  · exact Finset.sum_eq_zero (fun i hi => h0 i (by
      intro h; subst h; exact hkj (Finset.mem_range.mp hi)))

/-! ### Powers of a point of the punctured unit disc -/

theorem pow_inj_of_lt_one {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < 1) {a b : ℕ} (h : t^a = t^b) : a = b := by
  have hn : ‖t‖^a = ‖t‖^b := by rw [← norm_pow, h, norm_pow]
  exact (pow_right_strictAnti₀ (norm_pos_iff.mpr h0) h1).injective hn

theorem pow_ne_one_of_lt_one {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < 1) {a : ℕ} (ha : a ≠ 0) :
    t^a ≠ 1 := by
  intro h
  exact ha (pow_inj_of_lt_one h0 h1 (h.trans (pow_zero t).symm))

/-- `H·W` factors through the two roots of the quadratic. -/
theorem Hf_mul_W {t W y : ℂ} (hq : W^2 + bq t * W + t^3 = 0) :
    Hf t y * W = (t^3*y - W)*(W*y - 1) := by
  unfold Hf; linear_combination y * hq

/-! ### Values at a pole point `T^(2N) W = 1` -/

section PolePoint

variable {N : ℕ} {t W : ℂ} (hN : 2 ≤ N) (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1)
  (hq : W^2 + bq t * W + t^3 = 0) (hp : t^(2*N) * W = 1)

include ht0 ht1 hp in
theorem pole_W_ne : W ≠ 0 := by
  rintro rfl; simp at hp

include hN ht0 ht1 hp in
theorem pole_norm_W : 1 < ‖W‖ := by
  have h1 : ‖t‖^(2*N) * ‖W‖ = 1 := by rw [← norm_pow, ← norm_mul, hp, norm_one]
  have hN0 : 2*N ≠ 0 := by omega
  have : ‖t‖^(2*N) < 1 := pow_lt_one₀ (norm_nonneg _) ht1 hN0
  have hpos : 0 < ‖t‖^(2*N) := pow_pos (norm_pos_iff.mpr ht0) _
  nlinarith [norm_nonneg W]

include ht0 ht1 hp in
/-- `t^k W = 1` only for `k = 2N`. -/
theorem pole_powW_eq_one {k : ℕ} (h : t^k * W = 1) : k = 2*N := by
  have hW := pole_W_ne ht0 ht1 hp
  have : t^k = t^(2*N) := mul_right_cancel₀ hW (h.trans hp.symm)
  exact pow_inj_of_lt_one ht0 ht1 this

include ht0 ht1 hq hp in
theorem pole_H1 {i : ℕ} (hi : i ≠ N) : Hf t (t^(2*i)*1) ≠ 0 := by
  have hW := pole_W_ne ht0 ht1 hp
  intro h
  have e := Hf_mul_W (y := t^(2*i)*1) hq
  rw [h, zero_mul] at e
  rcases mul_eq_zero.mp e.symm with h1 | h1
  · have : t^(2*i+3+2*N) = 1 := by
      have h2 : t^3*(t^(2*i)*1) = W := by linear_combination h1
      calc t^(2*i+3+2*N) = (t^3*(t^(2*i)*1)) * t^(2*N) := by ring
        _ = 1 := by rw [h2, mul_comm]; exact hp
    exact pow_ne_one_of_lt_one ht0 ht1 (by omega) this
  · have h2 : t^(2*i) * W = 1 := by linear_combination h1
    have := pole_powW_eq_one ht0 ht1 hp h2
    omega

include ht0 ht1 in
theorem pole_L1 (i : ℕ) : Lf t (t^(2*i)*1) ≠ 0 := by
  unfold Lf
  have e1 : t^2*(t^(2*i)*1) = t^(2*i+2) := by ring
  have e2 : t^3*(t^(2*i)*1) = t^(2*i+3) := by ring
  rw [e1, e2]
  exact mul_ne_zero (sub_ne_zero.mpr (pow_ne_one_of_lt_one ht0 ht1 (by omega)).symm)
    (sub_ne_zero.mpr (pow_ne_one_of_lt_one ht0 ht1 (by omega)).symm)

include ht0 ht1 in
theorem pole_K1 (i : ℕ) : 1 - t^3*(t^(2*i)*1) ≠ 0 := by
  have e2 : t^3*(t^(2*i)*1) = t^(2*i+3) := by ring
  rw [e2]
  exact sub_ne_zero.mpr (pow_ne_one_of_lt_one ht0 ht1 (by omega)).symm

include ht0 ht1 hq hp in
theorem pole_H2 (i : ℕ) : Hf t (t^(2*i)*(t*W)) ≠ 0 := by
  have hW := pole_W_ne ht0 ht1 hp
  intro h
  have e := Hf_mul_W (y := t^(2*i)*(t*W)) hq
  rw [h, zero_mul] at e
  rcases mul_eq_zero.mp e.symm with h1 | h1
  · have h2 : W * (t^(2*i+4) - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hW h3
    · exact pow_ne_one_of_lt_one ht0 ht1 (by omega) (sub_eq_zero.mp h3)
  · -- W^2 t^(2i+1) = 1 forces t^(2i+1) = t^(4N)
    have h2 : W^2 * t^(2*i+1) = 1 := by linear_combination h1
    have h3 : W^2 * t^(4*N) = 1 := by
      calc W^2 * t^(4*N) = (t^(2*N)*W)^2 := by ring
        _ = 1 := by rw [hp]; ring
    have h4 : t^(2*i+1) = t^(4*N) :=
      mul_left_cancel₀ (pow_ne_zero 2 hW) (h2.trans h3.symm)
    have := pow_inj_of_lt_one ht0 ht1 h4
    omega

include ht0 ht1 hp in
theorem pole_L2 {i : ℕ} (hi : i + 2 ≠ N) : Lf t (t^(2*i)*(t*W)) ≠ 0 := by
  unfold Lf
  have e1 : t^2*(t^(2*i)*(t*W)) = t^(2*i+3)*W := by ring
  have e2 : t^3*(t^(2*i)*(t*W)) = t^(2*i+4)*W := by ring
  rw [e1, e2]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := pole_powW_eq_one ht0 ht1 hp (k := 2*i+3) (by linear_combination -h)
    omega
  · intro h
    have := pole_powW_eq_one ht0 ht1 hp (k := 2*i+4) (by linear_combination -h)
    omega

include ht0 ht1 hp in
theorem pole_K2 {i : ℕ} (hi : i + 2 ≠ N) : 1 - t^3*(t^(2*i)*(t*W)) ≠ 0 := by
  have e2 : t^3*(t^(2*i)*(t*W)) = t^(2*i+4)*W := by ring
  rw [e2]
  intro h
  have := pole_powW_eq_one ht0 ht1 hp (k := 2*i+4) (by linear_combination -h)
  omega

include hN ht0 ht1 hq hp in
theorem pole_H0 : Hf t (W/t) ≠ 0 := by
  have hW := pole_W_ne ht0 ht1 hp
  intro h
  have e := Hf_mul_W (y := W/t) hq
  rw [h, zero_mul] at e
  rcases mul_eq_zero.mp e.symm with h1 | h1
  · have h2 : W * (t^2 - 1) = 0 := by
      have : t^3*(W/t) = t^2*W := by field_simp
      rw [this] at h1; linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hW h3
    · exact pow_ne_one_of_lt_one ht0 ht1 (by omega) (sub_eq_zero.mp h3)
  · have h2 : W^2 = t := by
      have : W*(W/t) = W^2/t := by ring
      rw [this, sub_eq_zero, div_eq_one_iff_eq ht0] at h1; exact h1
    have h3 : t^(4*N+1) = 1 := by
      calc t^(4*N+1) = (t^(2*N)*W)^2 * t / W^2 := by field_simp; ring
        _ = 1 := by rw [hp, h2]; field_simp
    exact pow_ne_one_of_lt_one ht0 ht1 (by omega) h3

include hN ht0 ht1 hp in
theorem pole_L0 : Lf t (W/t) ≠ 0 := by
  unfold Lf
  have e1 : t^2*(W/t) = t^1*W := by field_simp
  have e2 : t^3*(W/t) = t^2*W := by field_simp
  rw [e1, e2]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := pole_powW_eq_one ht0 ht1 hp (k := 1) (by linear_combination -h)
    omega
  · intro h
    have := pole_powW_eq_one ht0 ht1 hp (k := 2) (by linear_combination -h)
    omega

include hN ht0 ht1 hp in
theorem pole_K0 : 1 - t^3*(W/t) ≠ 0 := by
  have e2 : t^3*(W/t) = t^2*W := by field_simp
  rw [e2]
  intro h
  have := pole_powW_eq_one ht0 ht1 hp (k := 2) (by linear_combination -h)
  omega

end PolePoint


/-! ### Order arithmetic -/

theorem ord_mul_eq {f g : ℂ → ℂ} {x : ℂ} {a b : ℤ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (ha : meromorphicOrderAt f x = a) (hb : meromorphicOrderAt g x = b) :
    meromorphicOrderAt (fun u => f u * g u) x = ((a + b : ℤ) : WithTop ℤ) := by
  show meromorphicOrderAt (f * g) x = _
  rw [meromorphicOrderAt_mul hf hg, ha, hb]; norm_cast

theorem ord_div_eq {f g : ℂ → ℂ} {x : ℂ} {a b : ℤ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (ha : meromorphicOrderAt f x = a) (hb : meromorphicOrderAt g x = b) :
    meromorphicOrderAt (fun u => f u / g u) x = ((a - b : ℤ) : WithTop ℤ) := by
  show meromorphicOrderAt (f / g) x = _
  rw [meromorphicOrderAt_div hf hg, ha, hb]; norm_cast

theorem ord_mul_ge {f g : ℂ → ℂ} {x : ℂ} {a b : ℤ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (ha : (a : WithTop ℤ) ≤ meromorphicOrderAt f x) (hb : (b : WithTop ℤ) ≤ meromorphicOrderAt g x) :
    ((a + b : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun u => f u * g u) x := by
  show _ ≤ meromorphicOrderAt (f * g) x
  rw [meromorphicOrderAt_mul hf hg]
  push_cast
  exact add_le_add ha hb

theorem ord_div_ge {f g : ℂ → ℂ} {x : ℂ} {a b : ℤ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (ha : (a : WithTop ℤ) ≤ meromorphicOrderAt f x) (hb : meromorphicOrderAt g x = b) :
    ((a - b : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun u => f u / g u) x := by
  show _ ≤ meromorphicOrderAt (f / g) x
  rw [meromorphicOrderAt_div hf hg, hb]
  generalize meromorphicOrderAt f x = o at ha ⊢
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    have : a ≤ k := by exact_mod_cast ha
    have e : ((k : WithTop ℤ) - (b : WithTop ℤ)) = ((k - b : ℤ) : WithTop ℤ) := by norm_cast
    rw [e]; exact_mod_cast (by omega : a - b ≤ k - b)

theorem ord_add_eq {f g : ℂ → ℂ} {x : ℂ} {a b : ℤ} (hg : MeromorphicAt g x)
    (ha : meromorphicOrderAt f x = a) (hb : (b : WithTop ℤ) ≤ meromorphicOrderAt g x) (hab : a < b) :
    meromorphicOrderAt (fun u => f u + g u) x = a := by
  show meromorphicOrderAt (f + g) x = _
  rw [meromorphicOrderAt_add_eq_left_of_lt hg (by
    rw [ha]; exact lt_of_lt_of_le (by exact_mod_cast hab) hb), ha]

theorem ord_add_ge {f g : ℂ → ℂ} {x : ℂ} {a : ℤ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (ha : (a : WithTop ℤ) ≤ meromorphicOrderAt f x) (hb : (a : WithTop ℤ) ≤ meromorphicOrderAt g x) :
    (a : WithTop ℤ) ≤ meromorphicOrderAt (fun u => f u + g u) x := by
  show _ ≤ meromorphicOrderAt (f + g) x
  exact le_trans (le_min ha hb) (meromorphicOrderAt_add hf hg)

theorem ord_nonneg_of_analytic {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    ((0:ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x := by
  have := hf.meromorphicOrderAt_nonneg
  exact_mod_cast this

/-! ### The factors along the two orbits near a pole point -/

def gf (n : ℕ) (u : ℂ) : ℂ := 1 - Tm u^(2*(n+2)) * Wm u
def Y1 : ℂ → ℂ := fun _ => 1
def Y2 : ℂ → ℂ := fun u => Tm u * Wm u
def fα (Y : ℂ → ℂ) (i : ℕ) (u : ℂ) : ℂ := αf (Tm u) (Tm u^(2*i) * Y u)
def fβ (Y : ℂ → ℂ) (i : ℕ) (u : ℂ) : ℂ := βf (Tm u) (Tm u^(2*i) * Y u)

theorem analyticOnNhd_Y1 : AnalyticOnNhd ℂ Y1 uDisc := fun _ _ => analyticAt_const
theorem analyticOnNhd_Y2 : AnalyticOnNhd ℂ Y2 uDisc := fun u hu =>
  (analyticOnNhd_Tm u hu).mul (analyticOnNhd_Wm u hu)

section PoleOrders

variable {n : ℕ} {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (hT0 : Tm u₁ ≠ 0)
  (hpole : Tm u₁^(2*(n+2)) * Wm u₁ = 1) {m : ℤ} (hm : meromorphicOrderAt (gf n) u₁ = m)

include hu₁ in
theorem an_y {Y : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y uDisc) (i : ℕ) :
    AnalyticAt ℂ (fun u => Tm u^(2*i) * Y u) u₁ := by
  have h1 := analyticOnNhd_Tm u₁ hu₁
  have h2 := hY u₁ hu₁
  fun_prop

include hu₁ in
theorem mer_fα {Y : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y uDisc) (i : ℕ) : MeromorphicAt (fα Y i) u₁ :=
  meromorphicAt_αf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ hY i)

include hu₁ in
theorem mer_fβ {Y : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y uDisc) (i : ℕ) : MeromorphicAt (fβ Y i) u₁ :=
  meromorphicAt_βf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ hY i)

include hu₁ hT0 hpole in
theorem fα1_ne {i : ℕ} (hi : i ≠ n+2) : meromorphicOrderAt (fα Y1 i) u₁ = ((0:ℤ) : WithTop ℤ) := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hH := pole_H1 hT0 ht1 hq hpole hi
  have hL := pole_L1 hT0 ht1 i
  have han := analyticAt_αf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ analyticOnNhd_Y1 i) hH
  have := ord_zero_of_analytic han (div_ne_zero hL hH)
  exact_mod_cast this

include hu₁ hT0 hpole in
theorem fβ1_ne {j : ℕ} (hj : j ≠ n+2) : ((0:ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fβ Y1 j) u₁ := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  exact ord_nonneg_of_analytic (analyticAt_βf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ analyticOnNhd_Y1 j)
    (pole_H1 hT0 ht1 hq hpole hj) (pole_K1 hT0 ht1 j))

include hu₁ hT0 hpole hm in
theorem H1_ord : meromorphicOrderAt (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ = m := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hW0 := pole_W_ne hT0 ht1 hpole
  have hWn := pole_norm_W (N := n+2) (by omega) hT0 ht1 hpole
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hWa := analyticOnNhd_Wm u₁ hu₁
  have hHa : AnalyticAt ℂ (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    simp only [Y1, Hf, bq]; fun_prop
  have hga : AnalyticAt ℂ (gf n) u₁ := by unfold gf; fun_prop
  have hAa : AnalyticAt ℂ (fun u => Tm u^(2*(n+2)+3) - Wm u) u₁ := by fun_prop
  have hA0 : Tm u₁^(2*(n+2)+3) - Wm u₁ ≠ 0 := by
    intro h
    have h1 : ‖Tm u₁^(2*(n+2)+3)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht1 (by omega)
    rw [sub_eq_zero.mp h] at h1
    linarith
  have e : (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u) * Wm u) =ᶠ[𝓝 u₁]
      (fun u => (Tm u^(2*(n+2)+3) - Wm u) * (-(gf n u))) := by
    filter_upwards [isOpen_uDisc.mem_nhds hu₁] with u hu
    have := Hf_mul_W (y := Tm u^(2*(n+2)) * 1) (Wm_quad (mem_uDisc.mp hu))
    simp only [Y1, gf]
    rw [this]; ring
  have hL : meromorphicOrderAt (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u) * Wm u) u₁ =
      meromorphicOrderAt (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    show meromorphicOrderAt ((fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) * Wm) u₁ = _
    rw [meromorphicOrderAt_mul hHa.meromorphicAt hWa.meromorphicAt,
      ord_zero_of_analytic hWa hW0, add_zero]
  have hR : meromorphicOrderAt (fun u => (Tm u^(2*(n+2)+3) - Wm u) * (-(gf n u))) u₁ = m := by
    have hneg : meromorphicOrderAt (fun u => -(gf n u)) u₁ = m := by
      rw [show (fun u => -(gf n u)) = -(gf n) from rfl, ← meromorphicOrderAt_neg, hm]
    have := ord_mul_eq hAa.meromorphicAt hga.meromorphicAt.neg
      (by exact_mod_cast ord_zero_of_analytic hAa hA0) hneg (a := 0)
    simpa using this
  rw [← hL, meromorphicOrderAt_congr (e.filter_mono nhdsWithin_le_nhds), hR]

include hu₁ hT0 hpole hm in
theorem fα1_N : meromorphicOrderAt (fα Y1 (n+2)) u₁ = ((-m : ℤ) : WithTop ℤ) := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hLa : AnalyticAt ℂ (fun u => Lf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    simp only [Y1, Lf]; fun_prop
  have hHa : AnalyticAt ℂ (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    simp only [Y1, Hf, bq]; fun_prop
  have hL0 := ord_zero_of_analytic hLa (pole_L1 hT0 ht1 (n+2))
  have := ord_div_eq hLa.meromorphicAt hHa.meromorphicAt (by exact_mod_cast hL0)
    (H1_ord hu₁ hT0 hpole hm) (a := 0)
  have e : fα Y1 (n+2) = fun u => Lf (Tm u) (Tm u^(2*(n+2)) * Y1 u) /
      Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u) := rfl
  rw [e]; simpa using this

include hu₁ hT0 hpole hm in
theorem fβ1_N : ((-m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fβ Y1 (n+2)) u₁ := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hK0 := pole_K1 hT0 ht1 (n+2)
  have hKa : AnalyticAt ℂ (fun u => Kf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    simp only [Y1, Kf]
    have hn : AnalyticAt ℂ (fun u => (1 - Tm u^2)^2 * (Tm u^(2*(n+2)) * 1)) u₁ := by fun_prop
    have hd : AnalyticAt ℂ (fun u => 1 - Tm u^3 * (Tm u^(2*(n+2)) * 1)) u₁ := by fun_prop
    exact hn.div hd hK0
  have hHa : AnalyticAt ℂ (fun u => Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u)) u₁ := by
    simp only [Y1, Hf, bq]; fun_prop
  have := ord_div_ge hKa.meromorphicAt hHa.meromorphicAt (ord_nonneg_of_analytic hKa)
    (H1_ord hu₁ hT0 hpole hm) (a := 0)
  have e : fβ Y1 (n+2) = fun u => Kf (Tm u) (Tm u^(2*(n+2)) * Y1 u) /
      Hf (Tm u) (Tm u^(2*(n+2)) * Y1 u) := rfl
  rw [e]; simpa using this

include hu₁ hT0 hpole in
theorem fα2_ne {i : ℕ} (hi : i ≠ n) : meromorphicOrderAt (fα Y2 i) u₁ = ((0:ℤ) : WithTop ℤ) := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hH := pole_H2 hT0 ht1 hq hpole i
  have hL := pole_L2 hT0 ht1 hpole (i := i) (by omega)
  have han := analyticAt_αf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ analyticOnNhd_Y2 i) hH
  have := ord_zero_of_analytic han (div_ne_zero hL hH)
  exact_mod_cast this

include hu₁ hT0 hpole in
theorem fβ2_ne {j : ℕ} (hj : j ≠ n) : ((0:ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fβ Y2 j) u₁ := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  exact ord_nonneg_of_analytic (analyticAt_βf (analyticOnNhd_Tm u₁ hu₁) (an_y hu₁ analyticOnNhd_Y2 j)
    (pole_H2 hT0 ht1 hq hpole j) (pole_K2 hT0 ht1 hpole (i := j) (by omega)))

include hu₁ hT0 hpole hm in
theorem fα2_n : meromorphicOrderAt (fα Y2 n) u₁ = ((m : ℤ) : WithTop ℤ) := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hWa := analyticOnNhd_Wm u₁ hu₁
  have hH := pole_H2 hT0 ht1 hq hpole n
  have hHa : AnalyticAt ℂ (fun u => Hf (Tm u) (Tm u^(2*n) * Y2 u)) u₁ := by
    simp only [Y2, Hf, bq]; fun_prop
  have hga : AnalyticAt ℂ (gf n) u₁ := by unfold gf; fun_prop
  have hAa : AnalyticAt ℂ (fun u => 1 - Tm u^(2*n+3) * Wm u) u₁ := by fun_prop
  have hA0 : 1 - Tm u₁^(2*n+3) * Wm u₁ ≠ 0 := by
    intro h
    have := pole_powW_eq_one hT0 ht1 hpole (k := 2*n+3) (by linear_combination -h)
    omega
  have e : fα Y2 n = fun u => ((1 - Tm u^(2*n+3) * Wm u) * gf n u) / Hf (Tm u) (Tm u^(2*n) * Y2 u) := by
    funext u
    simp only [fα, αf, Lf, Y2, gf]
    congr 1
    ring
  have hnum := ord_mul_eq hAa.meromorphicAt hga.meromorphicAt
    (by exact_mod_cast ord_zero_of_analytic hAa hA0) hm (a := 0)
  have := ord_div_eq (hAa.mul hga).meromorphicAt hHa.meromorphicAt hnum
    (by exact_mod_cast ord_zero_of_analytic hHa hH) (b := 0)
  rw [e]; simpa using this

include hu₁ hT0 hpole hm in
theorem fβ2_n : meromorphicOrderAt (fβ Y2 n) u₁ = ((-m : ℤ) : WithTop ℤ) := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hWa := analyticOnNhd_Wm u₁ hu₁
  have hW0 := pole_W_ne hT0 ht1 hpole
  have hH := pole_H2 hT0 ht1 hq hpole n
  have hHa : AnalyticAt ℂ (fun u => Hf (Tm u) (Tm u^(2*n) * Y2 u)) u₁ := by
    simp only [Y2, Hf, bq]; fun_prop
  have hga : AnalyticAt ℂ (gf n) u₁ := by unfold gf; fun_prop
  have hBa : AnalyticAt ℂ (fun u => (1 - Tm u^2)^2 * (Tm u^(2*n) * Y2 u)) u₁ := by
    simp only [Y2]; fun_prop
  have hB0 : (1 - Tm u₁^2)^2 * (Tm u₁^(2*n) * Y2 u₁) ≠ 0 := by
    simp only [Y2]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mul_ne_zero (pow_ne_zero _ hT0) (mul_ne_zero hT0 hW0))
    exact sub_ne_zero.mpr (pow_ne_one_of_lt_one hT0 ht1 (by norm_num)).symm
  have e : fβ Y2 n = fun u => ((1 - Tm u^2)^2 * (Tm u^(2*n) * Y2 u) / gf n u) /
      Hf (Tm u) (Tm u^(2*n) * Y2 u) := by
    funext u
    simp only [fβ, βf, Kf, Y2, gf]
    congr 2
    ring
  have hK := ord_div_eq hBa.meromorphicAt hga.meromorphicAt
    (by exact_mod_cast ord_zero_of_analytic hBa hB0) hm (a := 0)
  have := ord_div_eq (hBa.meromorphicAt.div hga.meromorphicAt) hHa.meromorphicAt hK
    (by exact_mod_cast ord_zero_of_analytic hHa hH) (b := 0)
  rw [e]; simpa using this

end PoleOrders

/-! ### Orders of the orbit functions and of the continued function -/

theorem orbit_split {Y : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y uDisc) {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (M₁ : ℕ) :
    ∃ M ≥ M₁, ∃ Pt Rt : ℂ → ℂ, AnalyticAt ℂ Pt u₁ ∧ AnalyticAt ℂ Rt u₁ ∧ Pt u₁ ≠ 0 ∧
      ∀ᶠ u in 𝓝 u₁,
        orbP (Tm u) (Y u) = (∏ i ∈ Finset.range M, fα Y i u) * Pt u ∧
        orbQ (Tm u) (Y u) = (∑ j ∈ Finset.range M, fβ Y j u * ∏ i ∈ Finset.range j, fα Y i u) +
          (∏ i ∈ Finset.range M, fα Y i u) * Rt u := by
  obtain ⟨M₀, hM₀⟩ := orbit_local isOpen_uDisc analyticOnNhd_Tm hY Tm_lt_one hu₁
  obtain ⟨Pt, Rt, h1, h2, h3, h4⟩ := hM₀ (max M₀ M₁) (le_max_left _ _)
  exact ⟨max M₀ M₁, le_max_right _ _, Pt, Rt, h1, h2, h3, h4⟩

section PoleOrbits

variable {n : ℕ} {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (hT0 : Tm u₁ ≠ 0)
  (hpole : Tm u₁^(2*(n+2)) * Wm u₁ = 1) {m : ℤ} (hm : meromorphicOrderAt (gf n) u₁ = m)
  (hm1 : 1 ≤ m)

include hu₁ hT0 hpole hm in
theorem prod1_ord (j : ℕ) : meromorphicOrderAt (fun u => ∏ i ∈ Finset.range j, fα Y1 i u) u₁ =
    if n+2 < j then ((-m:ℤ):WithTop ℤ) else ((0:ℤ):WithTop ℤ) := by
  rw [ord_prod_range (k := n+2) (fun i => mer_fα hu₁ analyticOnNhd_Y1 i)
    (fun i hi => by rw [fα1_ne hu₁ hT0 hpole hi]; rfl) j]
  split_ifs
  · exact fα1_N hu₁ hT0 hpole hm
  · rfl

include hu₁ hT0 hpole hm in
theorem prod2_ord (j : ℕ) : meromorphicOrderAt (fun u => ∏ i ∈ Finset.range j, fα Y2 i u) u₁ =
    if n < j then ((m:ℤ):WithTop ℤ) else ((0:ℤ):WithTop ℤ) := by
  rw [ord_prod_range (k := n) (fun i => mer_fα hu₁ analyticOnNhd_Y2 i)
    (fun i hi => by rw [fα2_ne hu₁ hT0 hpole hi]; rfl) j]
  split_ifs
  · exact fα2_n hu₁ hT0 hpole hm
  · rfl

include hu₁ hT0 hpole hm in
theorem P1_ord : meromorphicOrderAt (fun u => orbP (Tm u) (Y1 u)) u₁ = ((-m : ℤ) : WithTop ℤ) := by
  obtain ⟨M, hM, Pt, Rt, hPt, -, hPt0, hev⟩ := orbit_split analyticOnNhd_Y1 hu₁ (n+3)
  have hprod := prod1_ord hu₁ hT0 hpole hm M
  rw [if_pos (by omega)] at hprod
  have hmer : MeromorphicAt (fun u => ∏ i ∈ Finset.range M, fα Y1 i u) u₁ :=
    MeromorphicAt.fun_prod (fun i _ => mer_fα hu₁ analyticOnNhd_Y1 i)
  rw [meromorphicOrderAt_congr ((hev.mono fun u hu => hu.1).filter_mono nhdsWithin_le_nhds)]
  have := ord_mul_eq hmer hPt.meromorphicAt hprod
    (by exact_mod_cast ord_zero_of_analytic hPt hPt0) (b := 0)
  simpa using this

include hu₁ hT0 hpole hm hm1 in
theorem Q1_ord : ((-m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun u => orbQ (Tm u) (Y1 u)) u₁ := by
  obtain ⟨M, hM, Pt, Rt, hPt, hRt, hPt0, hev⟩ := orbit_split analyticOnNhd_Y1 hu₁ (n+3)
  have hmerP (j : ℕ) : MeromorphicAt (fun u => ∏ i ∈ Finset.range j, fα Y1 i u) u₁ :=
    MeromorphicAt.fun_prod (fun i _ => mer_fα hu₁ analyticOnNhd_Y1 i)
  have hterm (j : ℕ) : ((-m:ℤ):WithTop ℤ) ≤
      meromorphicOrderAt (fun u => fβ Y1 j u * ∏ i ∈ Finset.range j, fα Y1 i u) u₁ := by
    have hp := prod1_ord hu₁ hT0 hpole hm j
    by_cases hj : j = n+2
    · subst hj
      rw [if_neg (lt_irrefl _)] at hp
      have := ord_mul_ge (mer_fβ hu₁ analyticOnNhd_Y1 _) (hmerP _) (fβ1_N hu₁ hT0 hpole hm)
        hp.symm.le
      simpa using this
    · have hb := fβ1_ne hu₁ hT0 hpole hj
      by_cases hlt : n+2 < j
      · rw [if_pos hlt] at hp
        have := ord_mul_ge (mer_fβ hu₁ analyticOnNhd_Y1 _) (hmerP _) hb hp.symm.le
        simpa using this
      · rw [if_neg hlt] at hp
        have := ord_mul_ge (mer_fβ hu₁ analyticOnNhd_Y1 _) (hmerP _) hb hp.symm.le
        exact le_trans (by exact_mod_cast (by omega : -m ≤ 0 + 0)) this
  have hS := ord_sum_ge (Finset.range M) (x := u₁)
    (f := fun j u => fβ Y1 j u * ∏ i ∈ Finset.range j, fα Y1 i u)
    (fun j _ => (mer_fβ hu₁ analyticOnNhd_Y1 j).mul (hmerP j)) (fun j _ => hterm j)
  have htail : ((-m:ℤ):WithTop ℤ) ≤
      meromorphicOrderAt (fun u => (∏ i ∈ Finset.range M, fα Y1 i u) * Rt u) u₁ := by
    have hp := prod1_ord hu₁ hT0 hpole hm M
    rw [if_pos (by omega)] at hp
    have := ord_mul_ge (hmerP M) hRt.meromorphicAt hp.symm.le (ord_nonneg_of_analytic hRt)
    simpa using this
  rw [meromorphicOrderAt_congr ((hev.mono fun u hu => hu.2).filter_mono nhdsWithin_le_nhds)]
  exact ord_add_ge (MeromorphicAt.fun_sum (fun j _ => (mer_fβ hu₁ analyticOnNhd_Y1 j).mul (hmerP j)))
    ((hmerP M).mul hRt.meromorphicAt) hS htail

include hu₁ hT0 hpole hm in
theorem P2_ord : meromorphicOrderAt (fun u => orbP (Tm u) (Y2 u)) u₁ = ((m : ℤ) : WithTop ℤ) := by
  obtain ⟨M, hM, Pt, Rt, hPt, -, hPt0, hev⟩ := orbit_split analyticOnNhd_Y2 hu₁ (n+1)
  have hprod := prod2_ord hu₁ hT0 hpole hm M
  rw [if_pos (by omega)] at hprod
  have hmer : MeromorphicAt (fun u => ∏ i ∈ Finset.range M, fα Y2 i u) u₁ :=
    MeromorphicAt.fun_prod (fun i _ => mer_fα hu₁ analyticOnNhd_Y2 i)
  rw [meromorphicOrderAt_congr ((hev.mono fun u hu => hu.1).filter_mono nhdsWithin_le_nhds)]
  have := ord_mul_eq hmer hPt.meromorphicAt hprod
    (by exact_mod_cast ord_zero_of_analytic hPt hPt0) (b := 0)
  simpa using this

include hu₁ hT0 hpole hm hm1 in
theorem Q2_ord : meromorphicOrderAt (fun u => orbQ (Tm u) (Y2 u)) u₁ = ((-m : ℤ) : WithTop ℤ) := by
  obtain ⟨M, hM, Pt, Rt, hPt, hRt, hPt0, hev⟩ := orbit_split analyticOnNhd_Y2 hu₁ (n+1)
  have hmerP (j : ℕ) : MeromorphicAt (fun u => ∏ i ∈ Finset.range j, fα Y2 i u) u₁ :=
    MeromorphicAt.fun_prod (fun i _ => mer_fα hu₁ analyticOnNhd_Y2 i)
  let F : ℕ → ℂ → ℂ := fun j u => fβ Y2 j u * ∏ i ∈ Finset.range j, fα Y2 i u
  have hmerF (j : ℕ) : MeromorphicAt (F j) u₁ := (mer_fβ hu₁ analyticOnNhd_Y2 j).mul (hmerP j)
  have hFn : meromorphicOrderAt (F n) u₁ = ((-m:ℤ):WithTop ℤ) := by
    have hp := prod2_ord hu₁ hT0 hpole hm n
    rw [if_neg (lt_irrefl _)] at hp
    have := ord_mul_eq (mer_fβ hu₁ analyticOnNhd_Y2 n) (hmerP n) (fβ2_n hu₁ hT0 hpole hm) hp
    simpa using this
  have hFj (j : ℕ) (hj : j ≠ n) : ((0:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (F j) u₁ := by
    have hp := prod2_ord hu₁ hT0 hpole hm j
    have hb := fβ2_ne hu₁ hT0 hpole hj
    by_cases hlt : n < j
    · rw [if_pos hlt] at hp
      have := ord_mul_ge (mer_fβ hu₁ analyticOnNhd_Y2 _) (hmerP _) hb hp.symm.le
      exact le_trans (by exact_mod_cast (by omega : (0:ℤ) ≤ 0 + m)) this
    · rw [if_neg hlt] at hp
      have := ord_mul_ge (mer_fβ hu₁ analyticOnNhd_Y2 _) (hmerP _) hb hp.symm.le
      simpa using this
  have hrest : ((0:ℤ):WithTop ℤ) ≤
      meromorphicOrderAt (fun u => ∑ j ∈ (Finset.range M).erase n, F j u) u₁ :=
    ord_sum_ge _ (fun j _ => hmerF j) (fun j hj => hFj j (Finset.ne_of_mem_erase hj))
  have htail : ((0:ℤ):WithTop ℤ) ≤
      meromorphicOrderAt (fun u => (∏ i ∈ Finset.range M, fα Y2 i u) * Rt u) u₁ := by
    have hp := prod2_ord hu₁ hT0 hpole hm M
    rw [if_pos (by omega)] at hp
    have := ord_mul_ge (hmerP M) hRt.meromorphicAt hp.symm.le (ord_nonneg_of_analytic hRt)
    exact le_trans (by exact_mod_cast (by omega : (0:ℤ) ≤ m + 0)) this
  have hsplit : ∀ u, (∑ j ∈ Finset.range M, F j u) + (∏ i ∈ Finset.range M, fα Y2 i u) * Rt u =
      F n u + ((∑ j ∈ (Finset.range M).erase n, F j u) + (∏ i ∈ Finset.range M, fα Y2 i u) * Rt u) := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : n < M))]
    ring
  rw [meromorphicOrderAt_congr ((hev.mono fun u hu => hu.2.trans (hsplit u)).filter_mono
    nhdsWithin_le_nhds)]
  exact ord_add_eq ((MeromorphicAt.fun_sum (fun j _ => hmerF j)).add ((hmerP M).mul hRt.meromorphicAt))
    hFn (ord_add_ge (MeromorphicAt.fun_sum (fun j _ => hmerF j)) ((hmerP M).mul hRt.meromorphicAt)
      hrest htail) (by omega)

end PoleOrbits

/-- The continued function has a genuine pole at every pole point. -/
theorem Eu_pole {n : ℕ} {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (hT0 : Tm u₁ ≠ 0)
    (hpole : Tm u₁^(2*(n+2)) * Wm u₁ = 1) :
    ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt Eu u₁ = k := by
  have ht1 := Tm_lt_one u₁ hu₁
  have hq := Wm_quad (mem_uDisc.mp hu₁)
  have hTa := analyticOnNhd_Tm u₁ hu₁
  have hWa := analyticOnNhd_Wm u₁ hu₁
  have hW0 := pole_W_ne hT0 ht1 hpole
  have hWn := pole_norm_W (N := n+2) (by omega) hT0 ht1 hpole
  -- the order of `g`
  have hga : AnalyticOnNhd ℂ (gf n) uDisc := fun u hu => by
    have := analyticOnNhd_Tm u hu; have := analyticOnNhd_Wm u hu; unfold gf; fun_prop
  have hg1 : gf n u₁ = 0 := by unfold gf; rw [hpole]; ring
  have hu0D : u0 ∈ uDisc := mem_uDisc.mpr norm_u0
  have hgu0 : gf n u0 = 1 := by unfold gf; rw [Tm_u0, Wm_u0]; ring
  have hfin : analyticOrderAt (gf n) u₁ ≠ ⊤ := by
    apply hga.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0:ℂ) 1).isPreconnected hu0D hu₁
    rw [(hga u0 hu0D).analyticOrderAt_eq_zero.mpr (by rw [hgu0]; exact one_ne_zero)]
    exact ENat.zero_ne_top
  obtain ⟨m, hmeq⟩ := ENat.ne_top_iff_exists.mp hfin
  have hm1 : 1 ≤ m := by
    by_contra h
    have h0 : analyticOrderAt (gf n) u₁ = 0 := by rw [← hmeq]; norm_cast; omega
    exact ((hga u₁ hu₁).analyticOrderAt_eq_zero.mp h0) hg1
  have hm : meromorphicOrderAt (gf n) u₁ = ((m:ℤ) : WithTop ℤ) := by
    rw [(hga u₁ hu₁).meromorphicOrderAt_eq, ← hmeq]; rfl
  have hm1' : (1:ℤ) ≤ m := by exact_mod_cast hm1
  -- the pieces
  have hy0 : AnalyticAt ℂ (fun u => Wm u / Tm u) u₁ := hWa.div hTa hT0
  have hH0 := pole_H0 (N := n+2) (by omega) hT0 ht1 hq hpole
  have hL0 := pole_L0 (N := n+2) (by omega) hT0 ht1 hpole
  have hK0 := pole_K0 (N := n+2) (by omega) hT0 ht1 hpole
  let α0 : ℂ → ℂ := fun u => αf (Tm u) (Wm u / Tm u)
  let β0 : ℂ → ℂ := fun u => βf (Tm u) (Wm u / Tm u)
  have hα0a : AnalyticAt ℂ α0 u₁ := analyticAt_αf hTa hy0 hH0
  have hα0 : meromorphicOrderAt α0 u₁ = ((0:ℤ):WithTop ℤ) := by
    exact_mod_cast ord_zero_of_analytic hα0a (div_ne_zero hL0 hH0)
  have hβ0a : AnalyticAt ℂ β0 u₁ := analyticAt_βf hTa hy0 hH0 hK0
  let ηu : ℂ → ℂ := fun u => ηf (Tm u) (Wm u)
  have hηa : AnalyticAt ℂ ηu u₁ := by
    have hd : Tm u₁^2 * (Tm u₁ - Wm u₁) * (1 - Wm u₁)^2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hT0) ?_) (pow_ne_zero _ ?_)
      · intro h; rw [sub_eq_zero] at h; rw [← h] at hWn; linarith
      · intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hWn; linarith
    have hn : AnalyticAt ℂ (fun u => -(1 - Tm u^2)^2 * Wm u) u₁ := by fun_prop
    have hdd : AnalyticAt ℂ (fun u => Tm u^2 * (Tm u - Wm u) * (1 - Wm u)^2) u₁ := by fun_prop
    exact hn.div hdd hd
  let pre : ℂ → ℂ := fun u => Tm u * (1 - Tm u) / (1 + Tm u)
  have hpa : AnalyticAt ℂ pre u₁ := by
    have h1 : 1 + Tm u₁ ≠ 0 := by
      intro h
      have : Tm u₁ = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht1; linarith
    exact (hTa.mul (analyticAt_const.sub hTa)).div (analyticAt_const.add hTa) h1
  have hp0 : pre u₁ ≠ 0 := by
    have h1 : 1 - Tm u₁ ≠ 0 := by
      intro h
      have : Tm u₁ = 1 := by linear_combination -h
      rw [this, norm_one] at ht1; linarith
    have h2 : 1 + Tm u₁ ≠ 0 := by
      intro h
      have : Tm u₁ = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht1; linarith
    exact div_ne_zero (mul_ne_zero hT0 h1) h2
  have hpre : meromorphicOrderAt pre u₁ = ((0:ℤ):WithTop ℤ) := by
    exact_mod_cast ord_zero_of_analytic hpa hp0
  -- orbit functions
  obtain ⟨hP1m, hQ1m⟩ := meromorphicAt_orbit isOpen_uDisc analyticOnNhd_Tm analyticOnNhd_Y1 Tm_lt_one hu₁
  obtain ⟨hP2m, hQ2m⟩ := meromorphicAt_orbit isOpen_uDisc analyticOnNhd_Tm analyticOnNhd_Y2 Tm_lt_one hu₁
  have hP1 := P1_ord hu₁ hT0 hpole hm
  have hQ1 := Q1_ord hu₁ hT0 hpole hm hm1'
  have hP2 := P2_ord hu₁ hT0 hpole hm
  have hQ2 := Q2_ord hu₁ hT0 hpole hm hm1'
  -- assembling
  let P1u : ℂ → ℂ := fun u => orbP (Tm u) (Y1 u)
  let Q1u : ℂ → ℂ := fun u => orbQ (Tm u) (Y1 u)
  let Pu : ℂ → ℂ := fun u => orbP (Tm u) (Y2 u)
  let Qu : ℂ → ℂ := fun u => orbQ (Tm u) (Y2 u)
  have hE : Eu = fun u => (pre u * (((-(β0 u + α0 u * Qu u)) + ηu u) / (α0 u * Pu u) * P1u u
      + Q1u u)) + 1 := by
    funext u
    simp only [Eu, Efun, P2, Q2, pre, α0, β0, ηu, P1u, Q1u, Pu, Qu, Y1, Y2]
    ring
  have hP2u := ord_mul_eq hα0a.meromorphicAt hP2m hα0 hP2
  have hαQ := ord_mul_eq hα0a.meromorphicAt hQ2m hα0 hQ2
  have hαQ' : meromorphicOrderAt (fun u => α0 u * Qu u) u₁ = ((-m:ℤ):WithTop ℤ) := by
    rw [show (0:ℤ) + -m = -m by ring] at hαQ; exact hαQ
  have hQ2u : meromorphicOrderAt (fun u => α0 u * Qu u + β0 u) u₁ = ((-m:ℤ):WithTop ℤ) :=
    ord_add_eq (f := fun u => α0 u * Qu u) (g := β0) (a := -m) (b := 0) hβ0a.meromorphicAt hαQ'
      (ord_nonneg_of_analytic hβ0a) (by omega)
  have hQ2u' : meromorphicOrderAt (fun u => β0 u + α0 u * Qu u) u₁ = ((-m:ℤ):WithTop ℤ) := by
    rw [← hQ2u]; congr 1; funext u; ring
  have hmerQ2u : MeromorphicAt (fun u => β0 u + α0 u * Qu u) u₁ :=
    hβ0a.meromorphicAt.add (hα0a.meromorphicAt.mul hQ2m)
  have hneg : meromorphicOrderAt (fun u => -(β0 u + α0 u * Qu u)) u₁ = ((-m:ℤ):WithTop ℤ) := by
    rw [show (fun u => -(β0 u + α0 u * Qu u)) = -(fun u => β0 u + α0 u * Qu u) from rfl,
      ← meromorphicOrderAt_neg, hQ2u']
  have hnum := ord_add_eq (f := fun u => -(β0 u + α0 u * Qu u)) hηa.meromorphicAt hneg
    (ord_nonneg_of_analytic hηa) (by omega)
  have hmernum : MeromorphicAt (fun u => -(β0 u + α0 u * Qu u) + ηu u) u₁ :=
    hmerQ2u.neg.add hηa.meromorphicAt
  have hc := ord_div_eq hmernum (hα0a.meromorphicAt.mul hP2m) hnum hP2u
  have hmerc : MeromorphicAt (fun u => (-(β0 u + α0 u * Qu u) + ηu u) / (α0 u * Pu u)) u₁ :=
    hmernum.div (hα0a.meromorphicAt.mul hP2m)
  have hcP := ord_mul_eq hmerc hP1m hc hP1
  have hinner := ord_add_eq (f := fun u => (-(β0 u + α0 u * Qu u) + ηu u) / (α0 u * Pu u) * P1u u)
    hQ1m hcP hQ1 (by omega)
  have hmerinner : MeromorphicAt (fun u => (-(β0 u + α0 u * Qu u) + ηu u) / (α0 u * Pu u) * P1u u
      + Q1u u) u₁ := (hmerc.mul hP1m).add hQ1m
  have hall := ord_mul_eq hpa.meromorphicAt hmerinner hpre hinner
  have hfin' := ord_add_eq (f := fun u => pre u * ((-(β0 u + α0 u * Qu u) + ηu u) / (α0 u * Pu u)
      * P1u u + Q1u u)) (g := fun _ => (1:ℂ)) (MeromorphicAt.const 1 u₁) hall
      (ord_nonneg_of_analytic analyticAt_const) (by omega)
  refine ⟨-(3*(m:ℤ)), by omega, ?_⟩
  rw [hE, hfin']
  congr 1
  ring

/-! ## The kernel method for small `t` (Zinn-Justin, arXiv:2608.09078, Sections 2 and 4) -/

def zpar (t : ℂ) : ℂ := t/(1+t)^2
def Xf (t w : ℂ) : ℂ := (1+t)*(1-t*w)/(1-t^2*w)
def φf (t w : ℂ) : ℂ := refinedSeries (zpar t) (Xf t w) 1 / (1 - t^2*w)

theorem one_sub_ne {a : ℂ} (h : ‖a‖ < 1) : 1 - a ≠ 0 := by
  intro h0
  have : a = 1 := by linear_combination -h0
  rw [this, norm_one] at h
  exact lt_irrefl _ h

section SmallT

variable {t : ℂ} (ht : ‖t‖ ≤ 1/100)

include ht in
theorem tw_small {w : ℂ} (hw : ‖w‖ ≤ 3) {k : ℕ} (hk : 1 ≤ k) : ‖t^k*w‖ ≤ 3/100 := by
  rw [norm_mul, norm_pow]
  have h1 : ‖t‖^k ≤ ‖t‖^1 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hk
  rw [pow_one] at h1
  calc ‖t‖^k * ‖w‖ ≤ (1/100) * 3 := mul_le_mul (h1.trans ht) hw (norm_nonneg _) (by norm_num)
    _ = 3/100 := by norm_num

include ht in
theorem den_k_ne {w : ℂ} (hw : ‖w‖ ≤ 3) {k : ℕ} (hk : 1 ≤ k) : 1 - t^k*w ≠ 0 :=
  one_sub_ne ((tw_small ht hw hk).trans_lt (by norm_num))

include ht in
theorem one_add_t_ne : 1 + t ≠ 0 := by
  intro h
  have : t = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at ht
  norm_num at ht

include ht in
theorem norm_Xf_lt {w : ℂ} (hw : ‖w‖ ≤ 3) : ‖Xf t w‖ < 2 := by
  have h1 : ‖1 + t‖ ≤ 101/100 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : ‖1 - t^1*w‖ ≤ 103/100 := (norm_sub_le _ _).trans (by
    rw [norm_one]; linarith [tw_small ht hw (k := 1) le_rfl])
  have h3 : 97/100 ≤ ‖1 - t^2*w‖ := by
    have := norm_sub_norm_le (1:ℂ) (t^2*w)
    rw [norm_one] at this
    linarith [tw_small ht hw (k := 2) (by norm_num)]
  unfold Xf
  rw [norm_div, norm_mul, div_lt_iff₀ (by linarith)]
  rw [pow_one] at h2
  nlinarith [norm_nonneg (1+t), norm_nonneg (1-t*w)]

include ht in
theorem norm_zpar_lt : ‖zpar t‖ < 1/32 := by
  have h1 : 99/100 ≤ ‖1 + t‖ := by
    have := norm_sub_norm_le (1:ℂ) (-t)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  unfold zpar
  rw [norm_div, norm_pow, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg t]

theorem kernel_zero {t w : ℂ} (h1 : 1+t ≠ 0) (h2 : 1 - t^2*w ≠ 0) (h4 : 1 - t^4*w ≠ 0) :
    (1 - Xf t (t^2*w))*(1 - zpar t * Xf t w) + zpar t * Xf t (t^2*w) = 0 := by
  unfold Xf zpar
  rw [show t*(t^2*w) = t^3*w by ring, show t^2*(t^2*w) = t^4*w by ring]
  field_simp
  ring

theorem relation_identity {t w A B : ℂ} (h1 : 1+t ≠ 0) (h2 : 1 - t^2*w ≠ 0)
    (h3 : 1 - t^3*w ≠ 0) (h4 : 1 - t^4*w ≠ 0) :
    ((Xf t w - Xf t (t^2*w))*(1 - Xf t (t^2*w)) +
      zpar t * Xf t (t^2*w) * (2*Xf t w - Xf t (t^2*w) - Xf t w * Xf t (t^2*w)) * ((1-t^2*w)*A) -
      zpar t * Xf t (t^2*w)^2 * (1 - Xf t (t^2*w)) * ((1-t^4*w)*B)) * (1-t^4*w)^2 =
    t^2*(1-t^3*w)*(Lf t w * B - Hf t w * A + Kf t w) := by
  unfold Xf zpar Lf Hf Kf bq
  rw [show t*(t^2*w) = t^3*w by ring, show t^2*(t^2*w) = t^4*w by ring]
  field_simp
  ring

include ht in
/-- The `q`-difference relation `L(w) φ(t²w) = H(w) φ(w) - K(w)`. -/
theorem phi_relation (ht0 : t ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    Lf t w * φf t (t^2*w) = Hf t w * φf t w - Kf t w := by
  have h1 := one_add_t_ne ht
  have h2 := den_k_ne ht hw (k := 2) (by norm_num)
  have h3 := den_k_ne ht hw (k := 3) (by norm_num)
  have h4 := den_k_ne ht hw (k := 4) (by norm_num)
  have hw2 : ‖t^2*w‖ ≤ 3 := (tw_small ht hw (k := 2) (by norm_num)).trans (by norm_num)
  have hx := norm_Xf_lt ht hw
  have hy := norm_Xf_lt ht hw2
  have hz := norm_zpar_lt ht
  have hk := kernel_equation hz hx hy
  rw [kernel_zero h1 h2 h4, mul_zero, zero_mul] at hk
  have hA : refinedSeries (zpar t) (Xf t w) 1 = (1 - t^2*w) * φf t w := by
    unfold φf; field_simp
  have hB : refinedSeries (zpar t) (Xf t (t^2*w)) 1 = (1 - t^4*w) * φf t (t^2*w) := by
    unfold φf; rw [show t^2*(t^2*w) = t^4*w by ring]; field_simp
  rw [hA, hB] at hk
  have key := relation_identity (A := φf t w) (B := φf t (t^2*w)) h1 h2 h3 h4
  have hE1 : ((Xf t w - Xf t (t^2*w))*(1 - Xf t (t^2*w)) +
      zpar t * Xf t (t^2*w) * (2*Xf t w - Xf t (t^2*w) - Xf t w * Xf t (t^2*w)) *
        ((1-t^2*w)*φf t w) -
      zpar t * Xf t (t^2*w)^2 * (1 - Xf t (t^2*w)) * ((1-t^4*w)*φf t (t^2*w))) = 0 := by
    linear_combination -hk
  rw [hE1, zero_mul] at key
  have hc : t^2*(1-t^3*w) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) h3
  have := (mul_eq_zero.mp key.symm).resolve_left hc
  linear_combination this

include ht in
theorem phi_continuous : ContinuousAt (φf t) 0 := by
  have h1 := one_add_t_ne ht
  have hx0 : Xf t 0 = 1 + t := by simp [Xf]
  have hXa : AnalyticAt ℂ (Xf t) 0 := by
    unfold Xf
    have : (1:ℂ) - t^2*0 ≠ 0 := by simp
    fun_prop (disch := assumption)
  have hGa : AnalyticAt ℂ (fun u => refinedSeries (zpar t) u 1) (Xf t 0) :=
    analytic_refined_one (norm_zpar_lt ht) (norm_Xf_lt ht (by simp))
  have hcomp : AnalyticAt ℂ (fun w => refinedSeries (zpar t) (Xf t w) 1) 0 := hGa.comp hXa
  unfold φf
  exact (hcomp.div (by fun_prop) (by simp)).continuousAt

end SmallT

/-! ### Convergence of the orbits for a fixed `t` -/

theorem orbit_conv {t y : ℂ} (ht : ‖t‖ < 1) :
    Multipliable (fun i => αf t (t^(2*i)*y)) ∧
    Summable (fun j => βf t (t^(2*j)*y) * ∏ i ∈ Finset.range j, αf t (t^(2*i)*y)) ∧
    (Summable fun i => ‖αf t (t^(2*i)*y) - 1‖) := by
  have hθ2 : ‖t‖^2 < 1 := by nlinarith [norm_nonneg t]
  have htend : Tendsto (fun i : ℕ => ‖y‖ * (‖t‖^2)^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ2).const_mul ‖y‖
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/40)))
  have hy (i : ℕ) : ‖t^(2*i)*y‖ = ‖y‖ * (‖t‖^2)^i := by
    rw [norm_mul, norm_pow, pow_mul]; ring
  have hsm (i : ℕ) (hi : M₀ ≤ i) : ‖t^(2*i)*y‖ ≤ 1/40 := by rw [hy]; exact hM₀ i hi
  have hsum1 : Summable (fun i => ‖αf t (t^(2*i)*y) - 1‖) := by
    have hg : Summable (fun i : ℕ => 25 * (‖y‖ * (‖t‖^2)^i)) :=
      ((summable_geometric_of_lt_one (by positivity) hθ2).mul_left ‖y‖).mul_left 25
    refine hg.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop M₀] with i hi
    rw [norm_norm, ← hy]
    exact αf_sub_one_le ht.le (hsm i hi)
  have hmult : Multipliable (fun i => αf t (t^(2*i)*y)) := by
    have := multipliable_one_add_of_summable (f := fun i => αf t (t^(2*i)*y) - 1) hsum1
    simpa using this
  refine ⟨hmult, ?_, hsum1⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, ‖∏ i ∈ Finset.range j, αf t (t^(2*i)*y)‖ ≤ B := by
    have hb := Metric.isBounded_range_of_tendsto _ hmult.hasProd.tendsto_prod_nat
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
    exact ⟨B, fun j => hB _ (Set.mem_range_self j)⟩
  have hg : Summable (fun j : ℕ => 10 * (‖y‖ * (‖t‖^2)^j) * B) :=
    (((summable_geometric_of_lt_one (by positivity) hθ2).mul_left ‖y‖).mul_left 10).mul_right B
  refine hg.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop M₀] with j hj
  rw [norm_mul, ← hy]
  exact mul_le_mul (βf_le ht.le (hsm j hj)) (hB j) (norm_nonneg _) (by positivity)

theorem orbP_ne_zero {t y : ℂ} (ht : ‖t‖ < 1) (h : ∀ i, αf t (t^(2*i)*y) ≠ 0) : orbP t y ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i => αf t (t^(2*i)*y) - 1)
    (fun i => by simpa using h i) (orbit_conv ht).2.2
  simpa [orbP] using this

section SmallT2

variable {t : ℂ} (ht : ‖t‖ ≤ 1/100) (ht0 : t ≠ 0)

include ht ht0 in
/-- Iterating the relation along an orbit. -/
theorem phi_orbit {w₀ : ℂ} (hw : ‖w₀‖ ≤ 3) (hH : ∀ i, Hf t (t^(2*i)*w₀) ≠ 0) :
    φf t w₀ = orbQ t w₀ + orbP t w₀ * φf t 0 := by
  have ht1 : ‖t‖ < 1 := ht.trans_lt (by norm_num)
  have hwi (i : ℕ) : ‖t^(2*i)*w₀‖ ≤ 3 := by
    rw [norm_mul, norm_pow]
    calc ‖t‖^(2*i) * ‖w₀‖ ≤ 1 * 3 := mul_le_mul (pow_le_one₀ (norm_nonneg _) ht1.le) hw
          (norm_nonneg _) zero_le_one
      _ = 3 := one_mul _
  have hstep (i : ℕ) : φf t (t^(2*i)*w₀) =
      αf t (t^(2*i)*w₀) * φf t (t^(2*(i+1))*w₀) + βf t (t^(2*i)*w₀) := by
    have h := phi_relation ht ht0 (hwi i)
    rw [show t^2*(t^(2*i)*w₀) = t^(2*(i+1))*w₀ by ring] at h
    generalize φf t (t^(2*(i+1))*w₀) = B at h ⊢
    generalize φf t (t^(2*i)*w₀) = A at h ⊢
    rw [αf, βf, div_mul_eq_mul_div, ← add_div, eq_div_iff (hH i)]
    linear_combination -h
  have hiter (k : ℕ) : φf t w₀ = (∑ j ∈ Finset.range k, βf t (t^(2*j)*w₀) *
      ∏ i ∈ Finset.range j, αf t (t^(2*i)*w₀)) +
      (∏ i ∈ Finset.range k, αf t (t^(2*i)*w₀)) * φf t (t^(2*k)*w₀) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hstep k, Finset.sum_range_succ, Finset.prod_range_succ]
      ring
  obtain ⟨hmult, hsum, -⟩ := orbit_conv (y := w₀) ht1
  have hP := hmult.hasProd.tendsto_prod_nat
  have hQ := hsum.hasSum.tendsto_sum_nat
  have hz : Tendsto (fun k : ℕ => t^(2*k)*w₀) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (t^2)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg t])
    simpa [pow_mul] using this.mul_const w₀
  have hφ : Tendsto (fun k : ℕ => φf t (t^(2*k)*w₀)) atTop (𝓝 (φf t 0)) :=
    (phi_continuous ht).tendsto.comp hz
  have hlim := hQ.add (hP.mul hφ)
  have hconst : Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, βf t (t^(2*j)*w₀) *
      ∏ i ∈ Finset.range j, αf t (t^(2*i)*w₀)) +
      (∏ i ∈ Finset.range k, αf t (t^(2*i)*w₀)) * φf t (t^(2*k)*w₀)) atTop (𝓝 (φf t w₀)) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

end SmallT2

/-- The analytic identity near `t = 0` along the small root `W`. -/
theorem genF_formula {t W : ℂ} (ht : ‖t‖ ≤ 1/100) (ht0 : t ≠ 0)
    (hq : W^2 + bq t * W + t^3 = 0) (hW : ‖W‖ ≤ 2*‖t‖^3) :
    genF (zpar t) = Efun t W := by
  have ht1 : ‖t‖ < 1 := ht.trans_lt (by norm_num)
  have htn := norm_pos_iff.mpr ht0
  have ht2 : ‖t‖^2 ≤ 1/10000 := by nlinarith [norm_nonneg t]
  have h1t := one_add_t_ne ht
  have hsmall (y : ℂ) (hy : ‖y‖ ≤ 1/40) : Hf t y ≠ 0 := Hf_ne_zero_of_small ht1.le hy
  -- norms of the special points
  have hWt : ‖W/t‖ ≤ 2*‖t‖^2 := by
    rw [norm_div, div_le_iff₀ htn]; nlinarith
  have hWt3 : ‖W/t^3‖ ≤ 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]; linarith
  have htW : ‖t*W‖ ≤ 1/40 := by
    rw [norm_mul]
    have : ‖t‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1.le
    nlinarith [norm_nonneg W]
  have hWt' : ‖W/t‖ ≤ 1/40 := by nlinarith
  -- orbit 1 and orbit 2 have no vanishing denominators
  have hH1 (i : ℕ) : Hf t (t^(2*i)*1) ≠ 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have e : Hf t (t^(2*0)*1) = 2*(1-t)^2*(1+t) := by unfold Hf bq; ring
      rw [e]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (one_sub_ne (by simpa using ht1))))
        h1t
    · apply hsmall
      rw [mul_one, norm_pow]
      have : ‖t‖^(2*i) ≤ ‖t‖^2 := pow_le_pow_of_le_one (norm_nonneg _) ht1.le (by omega)
      linarith
  have hH2 (i : ℕ) : Hf t (t^(2*i)*(t*W)) ≠ 0 := by
    apply hsmall
    rw [norm_mul, norm_pow]
    calc ‖t‖^(2*i) * ‖t*W‖ ≤ 1 * (1/40) := mul_le_mul (pow_le_one₀ (norm_nonneg _) ht1.le) htW
          (norm_nonneg _) zero_le_one
      _ = 1/40 := one_mul _
  -- the constant c = φ(0)
  have hφ1 := phi_orbit ht ht0 (w₀ := 1) (by simp) hH1
  have hφ2 := phi_orbit ht ht0 (w₀ := t*W) (by linarith) hH2
  -- one step at W/t
  have hstep : φf t (W/t) = αf t (W/t) * φf t (t*W) + βf t (W/t) := by
    have h := phi_relation ht ht0 (w := W/t) (by linarith)
    rw [show t^2*(W/t) = t*W by field_simp] at h
    generalize φf t (t*W) = B at h ⊢
    generalize φf t (W/t) = A at h ⊢
    rw [αf, βf, div_mul_eq_mul_div, ← add_div, eq_div_iff (hsmall _ hWt')]
    linear_combination -h
  -- the root step at ρ = W/t^3
  have hHρ : Hf t (W/t^3) = 0 := by
    have e : Hf t (W/t^3) = (W^2 + bq t * W + t^3)/t^3 := by
      unfold Hf; field_simp; ring
    rw [e, hq, zero_div]
  have h1W : 1 - W ≠ 0 := one_sub_ne (by nlinarith)
  have htW' : t - W ≠ 0 := by
    intro h0
    have : W = t := by linear_combination -h0
    rw [this] at hW
    nlinarith [norm_nonneg t]
  have hWt1 : 1 - W/t ≠ 0 := one_sub_ne (by linarith)
  have hL : Lf t (W/t^3) = (1 - W/t)*(1 - W) := by
    unfold Lf
    rw [show t^2*(W/t^3) = W/t by field_simp, show t^3*(W/t^3) = W by field_simp]
  have hLρ : Lf t (W/t^3) ≠ 0 := by rw [hL]; exact mul_ne_zero hWt1 h1W
  have hK : Kf t (W/t^3) = (1-t^2)^2*(W/t^3)/(1 - W) := by
    unfold Kf
    rw [show t^3*(W/t^3) = W by field_simp]
  have hroot : φf t (W/t) = ηf t W := by
    have h := phi_relation ht ht0 (w := W/t^3) (by linarith)
    rw [hHρ, zero_mul, zero_sub, show t^2*(W/t^3) = W/t by field_simp] at h
    have h' : φf t (W/t) = -Kf t (W/t^3) / Lf t (W/t^3) := by
      rw [eq_div_iff hLρ]; linear_combination h
    rw [h', hL, hK]
    unfold ηf
    field_simp <;> ring
  -- solving for c
  have hα0 : αf t (W/t) ≠ 0 := αf_ne_zero_of_small ht1.le hWt'
  have hP2 : orbP t (t*W) ≠ 0 := orbP_ne_zero ht1 (fun i => αf_ne_zero_of_small ht1.le (by
    rw [norm_mul, norm_pow]
    calc ‖t‖^(2*i) * ‖t*W‖ ≤ 1 * (1/40) := mul_le_mul (pow_le_one₀ (norm_nonneg _) ht1.le) htW
          (norm_nonneg _) zero_le_one
      _ = 1/40 := one_mul _))
  have hPne : P2 t W ≠ 0 := mul_ne_zero hα0 hP2
  have hceq : φf t 0 = (ηf t W - Q2 t W) / P2 t W := by
    rw [eq_div_iff hPne]
    unfold Q2 P2
    rw [← hroot, hstep, hφ2]
    ring
  -- assembling
  have hz := norm_zpar_lt ht
  have hX1 : Xf t 1 = 1 := by
    unfold Xf
    have : (1:ℂ) - t^2*1 ≠ 0 := den_k_ne ht (w := 1) (by simp) (k := 2) (by norm_num)
    rw [div_eq_one_iff_eq this]
    ring
  have hg : nonemptySeries (zpar t) = (1 - t^2) * φf t 1 := by
    rw [← refinedSeries_one]
    unfold φf
    rw [hX1]
    have : (1:ℂ) - t^2 ≠ 0 := by simpa using den_k_ne ht (w := 1) (by simp) (k := 2) (by norm_num)
    simp only [mul_one]
    field_simp
  rw [genF_eq hz, hg, hφ1, hceq]
  unfold Efun zpar
  field_simp
  ring

/-! ## From a linear ODE to a contradiction -/

def Zm (u : ℂ) : ℂ := zpar (Tm u)

theorem one_sub_τsq_ne : (1:ℂ) - τ^2 ≠ 0 := by
  intro h
  have : τ^2 = 1 := by linear_combination -h
  have h3 : ‖τ‖^2 = 1 := by rw [← norm_pow, this, norm_one]
  rw [norm_τ] at h3
  have := t0_lt_one; have := t0_pos
  nlinarith

theorem hasDerivAt_Tm {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt Tm (2*u*(1-τ^2)/(1+τ*u^2)^2) u := by
  have hd := den_ne hu
  have h1 : HasDerivAt (fun u : ℂ => u^2 + τ) (2*u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const τ
  have h2 : HasDerivAt (fun u : ℂ => 1 + τ*u^2) (τ*(2*u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul τ).const_add 1
  refine (h1.div h2 hd).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_zpar {t : ℂ} (ht : 1 + t ≠ 0) : HasDerivAt zpar ((1-t)/(1+t)^3) t := by
  have h₀ : HasDerivAt (fun z : ℂ => 1+z) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hd := (hasDerivAt_id t).div (h₀.pow 2) (pow_ne_zero 2 ht)
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

theorem one_add_Tm_ne {u : ℂ} (hu : ‖u‖ < 1) : 1 + Tm u ≠ 0 := by
  intro h
  have : Tm u = -1 := by linear_combination h
  have h2 := norm_Tm_lt hu
  rw [this, norm_neg, norm_one] at h2
  exact lt_irrefl _ h2

theorem hasDerivAt_Zm {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt Zm ((1 - Tm u)/(1 + Tm u)^3 * (2*u*(1-τ^2)/(1+τ*u^2)^2)) u :=
  (hasDerivAt_zpar (one_add_Tm_ne hu)).comp u (hasDerivAt_Tm hu)

theorem deriv_Zm_ne {u : ℂ} (hu : ‖u‖ < 1) (hu0 : u ≠ 0) : deriv Zm u ≠ 0 := by
  rw [(hasDerivAt_Zm hu).deriv]
  have h1 : 1 - Tm u ≠ 0 := one_sub_ne (norm_Tm_lt hu)
  exact mul_ne_zero (div_ne_zero h1 (pow_ne_zero 3 (one_add_Tm_ne hu)))
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu0) one_sub_τsq_ne)
      (pow_ne_zero 2 (den_ne hu)))

theorem analyticAt_Zm {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ Zm u := by
  have hT := analyticAt_Tm hu
  have h1 := one_add_Tm_ne hu
  unfold Zm zpar
  exact hT.div (by fun_prop) (pow_ne_zero 2 h1)

theorem Zm_u0 : Zm u0 = 0 := by simp [Zm, zpar, Tm_u0]

/-! ### The Taylor series at the origin (after Siebert's `oeis-a257562` proof, LTS wiki) -/

def taylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f+g) = taylor f + taylor g := by
  ext n
  simp [taylor, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, mul_add]

theorem taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f*g) = taylor f * taylor g := by
  ext n
  simp only [taylor, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by have := Finset.mem_range.mp hi; omega)]
  field_simp [Nat.factorial_ne_zero]

theorem taylor_monomial (c : ℂ) (k : ℕ) :
    taylor (fun w => c * w^k) = PowerSeries.C c * PowerSeries.X^k := by
  ext n
  simp only [taylor, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul_X_pow,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases h : n = k
  · subst n
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp only [if_true]
    rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp [h]

theorem taylor_coeff {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (n : ℕ) : (PowerSeries.coeff n) (taylor f) = p.coeff n := by
  obtain ⟨r, hr⟩ := hf
  rw [taylor, PowerSeries.coeff_mk, iteratedDeriv_eq_iteratedFDeriv,
    hr.iteratedFDeriv_eq_sum_of_completeSpace]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [FormalMultilinearSeries.coeff, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rfl

/-- Formal derivative over `ℂ`. -/
def dC (g : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) g

theorem taylor_deriv (f : ℂ → ℂ) : taylor (deriv f) = dC (taylor f) := by
  ext n
  simp only [taylor, dC, PowerSeries.coeff_mk]
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  field_simp

theorem taylor_iter_deriv (f : ℂ → ℂ) (k : ℕ) : taylor (deriv^[k] f) = dC^[k] (taylor f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← taylor_deriv, ih]

theorem map_deriv' (g : PowerSeries ℚ) :
    PowerSeries.map (algebraMap ℚ ℂ) (deriv' g) = dC (PowerSeries.map (algebraMap ℚ ℂ) g) := by
  ext n
  simp [deriv', dC]

theorem map_iter_deriv' (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.map (algebraMap ℚ ℂ) (deriv'^[k] g) = dC^[k] (PowerSeries.map (algebraMap ℚ ℂ) g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_deriv']

theorem taylor_poly (q : Polynomial ℂ) :
    taylor (fun z => q.eval z) = (q : PowerSeries ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun z => (p + q).eval z) = (fun z => p.eval z) + (fun z => q.eval z) := by
      funext z; simp
    rw [e, taylor_add ((Polynomial.differentiable _).analyticAt _) ((Polynomial.differentiable _).analyticAt _), hp, hq,
      Polynomial.coe_add]
  | monomial k c =>
    have e : (fun z => (Polynomial.monomial k c).eval z) = fun z => c * z^k := by
      funext z; simp
    rw [e, taylor_monomial, Polynomial.coe_monomial]
    ext n
    simp [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]

/-- An analytic germ with vanishing Taylor series vanishes near the origin. -/
theorem eventually_zero_of_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : taylor f = 0) :
    f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hd⟩ : ∃ r > 0, DifferentiableOn ℂ f (Metric.ball 0 r) := by
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ f) 0 hf
    exact ⟨ε, hε, fun z hz => (hεs hz).differentiableAt.differentiableWithinAt⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hd]
  have hc (n : ℕ) : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = 0 := by
    have := congrArg (PowerSeries.coeff n) h
    simpa [taylor] using this
  simp [hc]

theorem taylor_zero : taylor (fun _ => (0:ℂ)) = 0 := by
  ext n; simp [taylor]

theorem taylor_finsum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    taylor (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, taylor (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylor_zero
  | insert a s ha ih =>
    have e : (fun z => ∑ i ∈ insert a s, g i z) = g a + fun z => ∑ i ∈ s, g i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [e, taylor_add (hg a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum _ (fun i hi => hg i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ### The generating function as a convergent power series -/

def cA : ℕ → ℂ := fun n => (a n : ℂ)

theorem genF_eq_sum (z : ℂ) : genF z = FormalMultilinearSeries.ofScalarsSum cA z := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [genF, cA, smul_eq_mul]

theorem radius_ge : ((1/16 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ cA).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 (fun n => ?_)
  rw [FormalMultilinearSeries.ofScalars_norm]
  simp only [cA, Complex.norm_natCast]
  have h16 : ((1/16 : NNReal) : ℝ) = 1/16 := by norm_num
  rw [h16]
  calc (a n : ℝ) * (1/16)^n ≤ 8^n * (1/16)^n := by gcongr; exact a_growth n
    _ = (1/2)^n := by rw [← mul_pow]; norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem radius_pos : (0 : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ cA).radius :=
  lt_of_lt_of_le (by simp) radius_ge

theorem genF_hasFPS : HasFPowerSeriesOnBall genF (FormalMultilinearSeries.ofScalars ℂ cA) 0
    (FormalMultilinearSeries.ofScalars ℂ cA).radius := by
  have := (FormalMultilinearSeries.ofScalars ℂ cA).hasFPowerSeriesOnBall radius_pos
  convert this using 1
  funext z
  rw [genF_eq_sum]
  rfl

theorem genF_analyticAt {z : ℂ} (hz : ‖z‖ < 1/16) : AnalyticAt ℂ genF z := by
  apply genF_hasFPS.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ radius_ge
  rw [show ‖z‖ₑ = ((‖z‖₊ : NNReal) : ENNReal) from rfl, ENNReal.coe_lt_coe]
  rw [← NNReal.coe_lt_coe]
  simpa using hz

theorem iter_deriv_analyticAt {z : ℂ} (hz : ‖z‖ < 1/16) (i : ℕ) : AnalyticAt ℂ (deriv^[i] genF) z := by
  induction i with
  | zero => exact genF_analyticAt hz
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.deriv

theorem taylor_genF : taylor genF = PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.mk fun n => (a n : ℚ)) := by
  ext n
  rw [taylor_coeff genF_hasFPS.hasFPowerSeriesAt n]
  have h := FormalMultilinearSeries.ofScalars_apply_eq (E := ℂ) cA (1:ℂ) n
  simp only [one_pow, smul_eq_mul, mul_one] at h
  rw [FormalMultilinearSeries.coeff]
  refine (show (FormalMultilinearSeries.ofScalars ℂ cA n) 1 = cA n from h).trans ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp [cA]

/-- A linear ODE with polynomial coefficients for the analytic generating function. -/
theorem ode_near_zero (hD : DFinite (PowerSeries.mk fun n => (a n : ℚ))) :
    ∃ (I : ℕ) (e : ℕ → Polynomial ℂ), e I ≠ 0 ∧
      (fun z => ∑ i ∈ Finset.range (I+1), (e i).eval z * deriv^[i] genF z) =ᶠ[𝓝 0] 0 := by
  obtain ⟨d, p, ⟨i₀, hi₀⟩, hsum⟩ := hD
  set f := PowerSeries.mk fun n => (a n : ℚ) with hf
  let e' : ℕ → Polynomial ℚ := fun i => if h : i < d+1 then p ⟨i, h⟩ else 0
  have hsum' : ∑ i ∈ Finset.range (d+1), ((e' i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i] f = 0 := by
    have e : ∑ i ∈ Finset.range (d+1), ((e' i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i] f =
        ∑ i : Fin (d+1), ((p i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i.val] f := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((e' i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i] f)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [e']
      rw [dif_pos i.isLt]
    rw [e]
    exact hsum
  let S := (Finset.range (d+1)).filter (fun i => e' i ≠ 0)
  have hS : S.Nonempty := ⟨i₀.val, by
    simp only [S, Finset.mem_filter, Finset.mem_range, e', dif_pos i₀.isLt]
    exact ⟨i₀.isLt, hi₀⟩⟩
  set I := S.max' hS with hIdef
  have hI : I ∈ S := S.max'_mem hS
  have hIe : e' I ≠ 0 := (Finset.mem_filter.mp hI).2
  have hId : I < d+1 := Finset.mem_range.mp (Finset.mem_filter.mp hI).1
  have hzero (i : ℕ) (hi : I < i) : e' i = 0 := by
    by_contra h
    by_cases hid : i < d+1
    · have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hid, h⟩
      exact absurd (S.le_max' i this) (not_le.mpr hi)
    · exact h (by simp only [e']; rw [dif_neg hid])
  have hsumI : ∑ i ∈ Finset.range (I+1), ((e' i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i] f = 0 := by
    rw [← hsum']
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i hi hni
    have : I < i := by simp at hi hni; omega
    simp [hzero i this]
  let e : ℕ → Polynomial ℂ := fun i => (e' i).map (algebraMap ℚ ℂ)
  refine ⟨I, e, ?_, ?_⟩
  · intro h
    exact hIe ((Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).mp h)
  · have han (i : ℕ) : AnalyticAt ℂ (deriv^[i] genF) 0 := iter_deriv_analyticAt (by simp) i
    have hterm (i : ℕ) : AnalyticAt ℂ (fun z => (e i).eval z * deriv^[i] genF z) 0 :=
      ((Polynomial.differentiable _).analyticAt 0).mul (han i)
    apply eventually_zero_of_taylor (Finset.analyticAt_fun_sum _ (fun i _ => hterm i))
    rw [taylor_finsum _ (fun i _ => hterm i)]
    have hmul (i : ℕ) : taylor (fun z => (e i).eval z * deriv^[i] genF z) =
        PowerSeries.map (algebraMap ℚ ℂ) (((e' i : Polynomial ℚ) : PowerSeries ℚ) * deriv'^[i] f) := by
      rw [show (fun z => (e i).eval z * deriv^[i] genF z) =
          (fun z => (e i).eval z) * deriv^[i] genF from rfl,
        taylor_mul ((Polynomial.differentiable _).analyticAt 0) (han i), taylor_poly,
        taylor_iter_deriv, taylor_genF, ← map_iter_deriv', map_mul]
      simp only [e, Polynomial.polynomial_map_coe]
      rfl
    simp_rw [hmul, ← map_sum, hsumI, map_zero]

/-! ### The equation on the `u`-disc -/

def δ (h : ℂ → ℂ) (u : ℂ) : ℂ := (deriv Zm u)⁻¹ * deriv h u

theorem deriv_congr_punctured {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) :
    deriv f =ᶠ[𝓝[≠] x] deriv g := by
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with y hy hyx
  have : f =ᶠ[𝓝 y] g := by
    filter_upwards [hy, isOpen_ne.mem_nhds hyx] with z hz hzx using hz hzx
  exact this.deriv_eq

theorem δ_congr_punctured {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) :
    δ f =ᶠ[𝓝[≠] x] δ g := by
  filter_upwards [deriv_congr_punctured h] with y hy
  simp only [δ, hy]

theorem δ_iter_congr {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) (i : ℕ) :
    δ^[i] f =ᶠ[𝓝[≠] x] δ^[i] g := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact δ_congr_punctured ih

theorem u0_mem : u0 ∈ uDisc := mem_uDisc.mpr norm_u0

theorem Zm_tendsto : Tendsto Zm (𝓝 u0) (𝓝 0) := by
  have := (analyticAt_Zm norm_u0).continuousAt.tendsto
  rwa [Zm_u0] at this

theorem deriv_Zm_ne_near : ∀ᶠ u in 𝓝 u0, deriv Zm u ≠ 0 :=
  ((analyticAt_Zm norm_u0).deriv.continuousAt).eventually_ne (deriv_Zm_ne norm_u0 u0_ne_zero)

theorem δ_iter_comp (i : ℕ) : δ^[i] (genF ∘ Zm) =ᶠ[𝓝 u0] (deriv^[i] genF) ∘ Zm := by
  have hball : ∀ᶠ u in 𝓝 u0, ‖Zm u‖ < 1/16 :=
    Zm_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/16)) |>.mono
      (fun u hu => by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hdisc : ∀ᶠ u in 𝓝 u0, ‖u‖ < 1 :=
    Filter.eventually_of_mem (isOpen_uDisc.mem_nhds u0_mem) (fun u hu => mem_uDisc.mp hu)
  induction i with
  | zero => exact EventuallyEq.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [ih.deriv, hball, hdisc, deriv_Zm_ne_near] with u hu hz hd hne
    simp only [δ, hu, Function.comp_apply]
    rw [deriv_comp u ((iter_deriv_analyticAt hz i).differentiableAt) (analyticAt_Zm hd).differentiableAt,
      ← Function.iterate_succ_apply' deriv]
    field_simp

theorem Tm_ne_zero_near : ∀ᶠ u in 𝓝[≠] u0, Tm u ≠ 0 := by
  have hu0 : 0 < ‖u0‖ := norm_pos_iff.mpr u0_ne_zero
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds u0 hu0, isOpen_uDisc.mem_nhds u0_mem] with u hu hD hne
  intro h0
  have hd := den_ne (mem_uDisc.mp hD)
  have h1 : u^2 + τ = 0 := by
    unfold Tm at h0
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hd
  have h2 : (u - u0) * (u + u0) = 0 := by linear_combination h1 - u0_sq
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hne (sub_eq_zero.mp h3)
  · have : u = -u0 := by linear_combination h3
    rw [Metric.mem_ball, dist_eq_norm, this] at hu
    have : ‖-u0 - u0‖ = 2*‖u0‖ := by
      rw [show -u0 - u0 = -(2*u0) by ring, norm_neg, norm_mul, Complex.norm_ofNat]
    linarith

theorem Eu_near_u0 : Eu =ᶠ[𝓝[≠] u0] genF ∘ Zm := by
  have hT : ∀ᶠ u in 𝓝 u0, ‖Tm u‖ < 1/100 := by
    have := (analyticAt_Tm norm_u0).continuousAt.tendsto
    rw [Tm_u0] at this
    exact (this.eventually (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/100))).mono
      (fun u hu => by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hWb : ∀ᶠ u in 𝓝 u0, (1/2 : ℝ) ≤ ‖Wm u + bq (Tm u)‖ := by
    have hc : ContinuousAt (fun u => Wm u + bq (Tm u)) u0 := by
      have h1 := (analyticAt_Wm norm_u0).continuousAt
      have h2 := (analyticAt_Tm norm_u0).continuousAt
      unfold bq
      fun_prop
    have hv : Wm u0 + bq (Tm u0) = 1 := by rw [Wm_u0, Tm_u0]; simp [bq]
    have := hc.tendsto
    rw [hv] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0:ℝ) < 1/2))] with u hu
    rw [dist_eq_norm] at hu
    have := norm_sub_norm_le (1:ℂ) (1 - (Wm u + bq (Tm u)))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hD : ∀ᶠ u in 𝓝 u0, ‖u‖ < 1 :=
    Filter.eventually_of_mem (isOpen_uDisc.mem_nhds u0_mem) (fun u hu => mem_uDisc.mp hu)
  filter_upwards [Tm_ne_zero_near, nhdsWithin_le_nhds hT, nhdsWithin_le_nhds hWb,
    nhdsWithin_le_nhds hD] with u hT0 hTs hWs hDu
  have hq := Wm_quad hDu
  have hW : ‖Wm u‖ ≤ 2*‖Tm u‖^3 := by
    have e : Wm u * (Wm u + bq (Tm u)) = -(Tm u^3) := by linear_combination hq
    have hn : ‖Wm u‖ * ‖Wm u + bq (Tm u)‖ = ‖Tm u‖^3 := by
      rw [← norm_mul, e, norm_neg, norm_pow]
    nlinarith [norm_nonneg (Wm u), norm_nonneg (Tm u)]
  simp only [Function.comp_apply, Zm]
  exact (genF_formula hTs.le hT0 hq hW).symm

/-! ### Meromorphy on the whole disc -/

theorem meromorphicAt_rat_αf {T y : ℂ → ℂ} {u : ℂ} (hT : AnalyticAt ℂ T u) (hy : MeromorphicAt y u) :
    MeromorphicAt (fun u => αf (T u) (y u)) u ∧ MeromorphicAt (fun u => βf (T u) (y u)) u := by
  have hT' := hT.meromorphicAt
  have c1 : MeromorphicAt (fun _ : ℂ => (1:ℂ)) u := MeromorphicAt.const 1 u
  have c3 : MeromorphicAt (fun _ : ℂ => (3:ℂ)) u := MeromorphicAt.const 3 u
  have hb : MeromorphicAt (fun u => bq (T u)) u := by
    unfold bq
    exact (c1.add hT').mul ((c1.sub (c3.mul hT')).add (hT'.pow 2))
  have hH : MeromorphicAt (fun u => Hf (T u) (y u)) u := by
    unfold Hf
    exact (c1.add (hb.mul hy)).add ((hT'.pow 3).mul (hy.pow 2))
  have hL : MeromorphicAt (fun u => Lf (T u) (y u)) u := by
    unfold Lf
    exact (c1.sub ((hT'.pow 2).mul hy)).mul (c1.sub ((hT'.pow 3).mul hy))
  have hK : MeromorphicAt (fun u => Kf (T u) (y u)) u := by
    unfold Kf
    exact (((c1.sub (hT'.pow 2)).pow 2).mul hy).div (c1.sub ((hT'.pow 3).mul hy))
  exact ⟨hL.div hH, hK.div hH⟩

theorem meromorphicAt_Eu {u : ℂ} (hu : u ∈ uDisc) : MeromorphicAt Eu u := by
  have hTa := analyticOnNhd_Tm u hu
  have hWa := analyticOnNhd_Wm u hu
  have hT' := hTa.meromorphicAt
  have hW' := hWa.meromorphicAt
  have c1 : MeromorphicAt (fun _ : ℂ => (1:ℂ)) u := MeromorphicAt.const 1 u
  have hy0 : MeromorphicAt (fun u => Wm u / Tm u) u := hW'.div hT'
  obtain ⟨hα0, hβ0⟩ := meromorphicAt_rat_αf hTa hy0
  obtain ⟨hP1, hQ1⟩ := meromorphicAt_orbit isOpen_uDisc analyticOnNhd_Tm analyticOnNhd_Y1 Tm_lt_one hu
  obtain ⟨hP2, hQ2⟩ := meromorphicAt_orbit isOpen_uDisc analyticOnNhd_Tm analyticOnNhd_Y2 Tm_lt_one hu
  have hη : MeromorphicAt (fun u => ηf (Tm u) (Wm u)) u := by
    unfold ηf
    exact ((((c1.sub (hT'.pow 2)).pow 2).neg).mul hW').div
      (((hT'.pow 2).mul (hT'.sub hW')).mul ((c1.sub hW').pow 2))
  have hpre : MeromorphicAt (fun u => Tm u * (1 - Tm u) / (1 + Tm u)) u :=
    (hT'.mul (c1.sub hT')).div (c1.add hT')
  have hE : Eu = fun u => 1 + Tm u * (1 - Tm u) / (1 + Tm u) *
      ((ηf (Tm u) (Wm u) - (βf (Tm u) (Wm u / Tm u) + αf (Tm u) (Wm u / Tm u) * orbQ (Tm u) (Y2 u))) /
        (αf (Tm u) (Wm u / Tm u) * orbP (Tm u) (Y2 u)) * orbP (Tm u) (Y1 u) + orbQ (Tm u) (Y1 u)) := by
    funext u; rfl
  rw [hE]
  exact c1.add (hpre.mul (((hη.sub (hβ0.add (hα0.mul hQ2))).div (hα0.mul hP2)).mul hP1 |>.add hQ1))

theorem meromorphicAt_δ_iter {u : ℂ} (hu : u ∈ uDisc) (i : ℕ) : MeromorphicAt (δ^[i] Eu) u := by
  have hball : ∀ v ∈ uDisc, MeromorphicAt Eu v := fun v hv => meromorphicAt_Eu hv
  induction i generalizing u with
  | zero => exact meromorphicAt_Eu hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hZ := (analyticAt_Zm (mem_uDisc.mp hu)).deriv.meromorphicAt
    exact hZ.inv.mul (ih hu).deriv

theorem δ_iter_pole {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (hu0 : u₁ ≠ 0) {k : ℤ} (hk : k < 0)
    (h : meromorphicOrderAt Eu u₁ = k) (i : ℕ) :
    meromorphicOrderAt (δ^[i] Eu) u₁ = ((k - i : ℤ) : WithTop ℤ) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have hd := (analyticAt_Zm (mem_uDisc.mp hu₁)).deriv
    have hne := deriv_Zm_ne (mem_uDisc.mp hu₁) hu0
    have hne' : ((k - i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [Function.iterate_succ_apply']
    show meromorphicOrderAt ((deriv Zm)⁻¹ * deriv (δ^[i] Eu)) u₁ = _
    rw [meromorphicOrderAt_mul_of_ne_zero (hd.inv hne) (inv_ne_zero hne),
      meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast (by omega : k - (i:ℤ) ≠ 0)) ih]
    congr 1
    push_cast
    ring

/-- The leading coefficient of the equation vanishes at every pole of `Eu`. -/
theorem obstruction (I : ℕ) (e : ℕ → Polynomial ℂ)
    (hΦ : (fun u => ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * (δ^[i] Eu) u) =ᶠ[𝓝[≠] u0] 0)
    {u₁ : ℂ} (hu₁ : u₁ ∈ uDisc) (hu0 : u₁ ≠ 0) {k : ℤ} (hk : k < 0)
    (h : meromorphicOrderAt Eu u₁ = k) : (e I).eval (Zm u₁) = 0 := by
  let C : ℕ → ℂ → ℂ := fun i u => (e i).eval (Zm u)
  have hC (i : ℕ) (u : ℂ) (hu : u ∈ uDisc) : AnalyticAt ℂ (C i) u :=
    ((Polynomial.differentiable _).analyticAt _).comp (analyticAt_Zm (mem_uDisc.mp hu))
  let F : ℕ → ℂ → ℂ := fun i u => C i u * (δ^[i] Eu) u
  have hF (i : ℕ) : MeromorphicOn (F i) uDisc := fun u hu =>
    (hC i u hu).meromorphicAt.mul (meromorphicAt_δ_iter hu i)
  let G (N : ℕ) (u : ℂ) := ∑ i ∈ Finset.range N, F i u
  have hG (N : ℕ) : MeromorphicOn (G N) uDisc := fun u hu =>
    MeromorphicAt.fun_sum (fun i _ => hF i u hu)
  have htop : meromorphicOrderAt (G (I+1)) u₁ = ⊤ := by
    by_contra hne
    have hne' := (hG (I+1)).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_ball (0:ℂ) 1).isPreconnected hu₁ u0_mem hne
    exact hne' (meromorphicOrderAt_eq_top_iff.mpr hΦ)
  by_contra hc
  have hFI : meromorphicOrderAt (F I) u₁ = ((k - I : ℤ) : WithTop ℤ) := by
    show meromorphicOrderAt (C I * δ^[I] Eu) u₁ = _
    rw [meromorphicOrderAt_mul_of_ne_zero (hC I u₁ hu₁) hc, δ_iter_pole hu₁ hu0 hk h]
  have hterm (j : ℕ) (hj : j < I) : ((k - I : ℤ) : WithTop ℤ) < meromorphicOrderAt (F j) u₁ := by
    show _ < meromorphicOrderAt (C j * δ^[j] Eu) u₁
    rw [meromorphicOrderAt_mul (hC j u₁ hu₁).meromorphicAt (meromorphicAt_δ_iter hu₁ j),
      δ_iter_pole hu₁ hu0 hk h]
    have hb : ((k - I : ℤ) : WithTop ℤ) < ((k - j : ℤ) : WithTop ℤ) := by
      exact_mod_cast (show k - (I:ℤ) < k - (j:ℤ) by omega)
    exact hb.trans_le (le_add_of_nonneg_left (hC j u₁ hu₁).meromorphicOrderAt_nonneg)
  have hsum (N : ℕ) (hN : N ≤ I) : ((k - I : ℤ) : WithTop ℤ) < meromorphicOrderAt (G N) u₁ := by
    induction N with
    | zero =>
      have hz : G 0 = fun _ => 0 := by funext u; simp [G]
      rw [hz, ord_top_zero]
      exact WithTop.coe_lt_top _
    | succ N ih =>
      have hGs : G (N+1) = G N + F N := by funext u; simp [G, Finset.sum_range_succ]
      rw [hGs]
      exact (lt_min (ih (by omega)) (hterm N (by omega))).trans_le
        (meromorphicOrderAt_add (hG N u₁ hu₁) (hF N u₁ hu₁))
  have hGs : G (I+1) = F I + G I := by funext u; simp [G, Finset.sum_range_succ, add_comm]
  rw [hGs, meromorphicOrderAt_add_eq_left_of_lt (hG I u₁ hu₁) (hFI ▸ hsum I le_rfl), hFI] at htop
  exact WithTop.coe_ne_top htop

theorem Phi_near_u0 (I : ℕ) (e : ℕ → Polynomial ℂ)
    (hode : (fun z => ∑ i ∈ Finset.range (I+1), (e i).eval z * deriv^[i] genF z) =ᶠ[𝓝 0] 0) :
    (fun u => ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * (δ^[i] Eu) u) =ᶠ[𝓝[≠] u0] 0 := by
  have h1 : ∀ i, δ^[i] Eu =ᶠ[𝓝[≠] u0] (deriv^[i] genF) ∘ Zm := fun i =>
    (δ_iter_congr Eu_near_u0 i).trans ((δ_iter_comp i).filter_mono nhdsWithin_le_nhds)
  have h2 := (Finset.eventually_all (Finset.range (I+1))).2 (fun i _ => h1 i)
  have h3 : (fun u => ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * deriv^[i] genF (Zm u))
      =ᶠ[𝓝 u0] 0 := by
    have := hode.comp_tendsto Zm_tendsto
    exact this
  filter_upwards [h2, h3.filter_mono nhdsWithin_le_nhds] with u hu hu'
  have hsum_eq : ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * (δ^[i] Eu) u =
      ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * deriv^[i] genF (Zm u) :=
    Finset.sum_congr rfl (fun i hi => by rw [hu i hi]; rfl)
  show ∑ i ∈ Finset.range (I+1), (e i).eval (Zm u) * (δ^[i] Eu) u = 0
  rw [hsum_eq]
  simpa using hu'

/-! ### Pole points from zeros of `F_N` -/

theorem Wm_zero : Wm 0 = -bq τ / 2 := by
  unfold Wm Sm Tm; simp

theorem bq_τ_pos : 0 < (1 + t0) * (1 - 3*t0 + t0^2) := by
  obtain ⟨h1, h2⟩ := t0_bounds
  have : 0 < 1 - 3*t0 + t0^2 := by nlinarith
  exact mul_pos (by linarith) this

theorem pole_points (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hF : FN (n+2) t = 0) :
    ∃ u ∈ uDisc, u ≠ 0 ∧ Tm u = t ∧ Tm u^(2*(n+2)) * Wm u = 1 := by
  obtain ⟨u, hu, hTu⟩ := exists_Tm_eq ht
  have hX : ((t^(2*(n+2)))⁻¹)^2 + bq t * (t^(2*(n+2)))⁻¹ + t^3 = 0 := by
    have hp : t^(2*(n+2)) ≠ 0 := pow_ne_zero _ ht0
    have hX1 : (t^(2*(n+2)))⁻¹ * t^(2*(n+2)) = 1 := inv_mul_cancel₀ hp
    unfold FN at hF
    set X := (t^(2*(n+2)))⁻¹
    have e4 : t^(4*(n+2)+3) = t^3 * (t^(2*(n+2)))^2 := by ring
    rw [e4] at hF
    linear_combination X^2 * hF - (bq t * X + t^3 * (1 + X * t^(2*(n+2)))) * hX1
  have hq := Wm_quad hu
  rw [hTu] at hq
  have hneg : Wm (-u) = -bq t - Wm u := by rw [Wm_neg, hTu]
  have hfac : ((t^(2*(n+2)))⁻¹ - Wm u) * ((t^(2*(n+2)))⁻¹ - Wm (-u)) = 0 := by
    rw [hneg]; linear_combination hX - hq
  have hnot0 (v : ℂ) (hv : Tm v = t) (hp : Tm v^(2*(n+2)) * Wm v = 1) : v ≠ 0 := by
    rintro rfl
    rw [Wm_zero] at hp
    have hT0 : Tm 0 = τ := by simp [Tm]
    rw [hT0] at hp
    have hre := congrArg Complex.re hp
    have e : τ^(2*(n+2)) * (-bq τ / 2) = (((t0:ℝ)^(2*(n+2)) * (-((1 + t0) * (1 - 3*t0 + t0^2)) / 2) : ℝ) : ℂ) := by
      simp only [τ, bq]; push_cast; ring
    rw [e, Complex.ofReal_re, Complex.one_re] at hre
    have hpos := bq_τ_pos
    have : 0 < (t0:ℝ)^(2*(n+2)) := pow_pos t0_pos _
    nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · have hp : Tm u^(2*(n+2)) * Wm u = 1 := by
      rw [hTu, ← sub_eq_zero.mp h]; exact mul_inv_cancel₀ (pow_ne_zero _ ht0)
    exact ⟨u, mem_uDisc.mpr hu, hnot0 u hTu hp, hTu, hp⟩
  · have hu' : ‖-u‖ < 1 := by rwa [norm_neg]
    have hTu' : Tm (-u) = t := by rw [Tm_neg, hTu]
    have hp : Tm (-u)^(2*(n+2)) * Wm (-u) = 1 := by
      rw [hTu', ← sub_eq_zero.mp h]; exact mul_inv_cancel₀ (pow_ne_zero _ ht0)
    exact ⟨-u, mem_uDisc.mpr hu', hnot0 (-u) hTu' hp, hTu', hp⟩

theorem zpar_injOn {t t' : ℂ} (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1) (h : zpar t = zpar t') : t = t' := by
  have h1 : 1 + t ≠ 0 := by
    intro h0; have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have h1' : 1 + t' ≠ 0 := by
    intro h0; have : t' = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht'; exact lt_irrefl _ ht'
  unfold zpar at h
  rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h1')] at h
  have hf : (t - t') * (1 - t*t') = 0 := by linear_combination h
  have hn : 1 - t*t' ≠ 0 := one_sub_ne (by
    rw [norm_mul]; nlinarith [norm_nonneg t, norm_nonneg t'])
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn)

theorem finite_bound {T : Set ℂ} (hT : T.Finite) (h1 : ∀ t ∈ T, ‖t‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t ∈ T, ‖t‖ ≤ ρ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, by norm_num, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih (fun t ht => h1 t (Set.mem_insert_of_mem a ht))
    refine ⟨max ρ ‖a‖, le_max_of_le_left hρ0, max_lt hρ1 (h1 a (Set.mem_insert a s)), ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact le_max_right _ _
    · exact (hρ t ht).trans (le_max_left _ _)

/-- The generating function of `A165545` is not D-finite. -/
theorem not_dfinite : ¬ DFinite (PowerSeries.mk fun n => (a n : ℚ)) := by
  intro hD
  obtain ⟨I, e, heI, hode⟩ := ode_near_zero hD
  have hΦ := Phi_near_u0 I e hode
  have hroot (n : ℕ) (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hF : FN (n+2) t = 0) :
      (e I).eval (zpar t) = 0 := by
    obtain ⟨u, hu, hu0, hTu, hp⟩ := pole_points n ht ht0 hF
    obtain ⟨k, hk, hord⟩ := Eu_pole (n := n) hu (by rw [hTu]; exact ht0) hp
    have := obstruction I e hΦ hu hu0 hk hord
    simpa [Zm, hTu] using this
  have hfin : {z : ℂ | (e I).IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot heI
  let T := {t : ℂ | ‖t‖ < 1 ∧ (e I).eval (zpar t) = 0}
  have hTfin : T.Finite := by
    refine Set.Finite.of_finite_image (f := zpar) (hfin.subset ?_) ?_
    · rintro z ⟨t, ht, rfl⟩; exact ht.2
    · intro t ht t' ht' h; exact zpar_injOn ht.1 ht'.1 h
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := finite_bound hTfin (fun t ht => ht.1)
  have hρ2 : ρ^2 < 1 := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 11 * (ρ^2)^N < 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ2).const_mul 11
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  obtain ⟨N', hN', t, ht, ht0, hF⟩ := exists_zero_FN (N + 2)
  obtain ⟨n, rfl⟩ : ∃ n, N' = n + 2 := ⟨N' - 2, by omega⟩
  have htT : t ∈ T := ⟨ht, hroot n t ht ht0 hF⟩
  have htρ := hρ t htT
  have hb := norm_bq_le ht.le
  unfold FN at hF
  have h1 : (1:ℂ) = -(bq t * t^(2*(n+2)) + t^(4*(n+2)+3)) := by linear_combination hF
  have h2 : (1:ℝ) ≤ ‖bq t‖ * ‖t‖^(2*(n+2)) + ‖t‖^(4*(n+2)+3) := by
    have := congrArg norm h1
    rw [norm_one, norm_neg] at this
    rw [this]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_pow, norm_pow])
  have h3 : ‖t‖^(2*(n+2)) ≤ (ρ^2)^N := by
    rw [← pow_mul]
    calc ‖t‖^(2*(n+2)) ≤ ρ^(2*(n+2)) := pow_le_pow_left₀ (norm_nonneg _) htρ _
      _ ≤ ρ^(2*N) := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  have h4 : ‖t‖^(4*(n+2)+3) ≤ ‖t‖^(2*(n+2)) :=
    pow_le_pow_of_le_one (norm_nonneg _) ht.le (by omega)
  have h5 : 0 ≤ ‖t‖^(2*(n+2)) := by positivity
  nlinarith

end A165545Proof

namespace W23A165545

lemma coeff_iterate_deriv' (k : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a165545.deriv'^[k] f) =
      (∏ m ∈ Finset.range k, ((n : ℚ) + 1 + (m : ℚ))) * PowerSeries.coeff (n + k) f := by
  induction k generalizing f n with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (OMA.S_oeis_a165545.deriv' f) n]
    unfold OMA.S_oeis_a165545.deriv'
    rw [PowerSeries.coeff_mk, Finset.prod_range_succ]
    have hn : n + k + 1 = n + (k + 1) := by omega
    rw [hn]
    push_cast
    ring

lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    (((∑ x ∈ s, f x : Polynomial ℚ)) : PowerSeries ℚ) =
      ∑ x ∈ s, ((f x : Polynomial ℚ) : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

lemma monic_rising_poly (c : ℚ) (k : ℕ) :
    (∏ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ)))).Monic ∧
    (∏ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ)))).natDegree = k := by
  have hmon : ∀ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ))).Monic :=
    fun m _ => Polynomial.monic_X_add_C (c + (m : ℚ))
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  trans ∑ _i ∈ Finset.range k, 1
  · refine Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_add_C (c + (m : ℚ))
  · simp

lemma deriv'_add (g₁ g₂ : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (g₁ + g₂) =
      OMA.S_oeis_a165545.deriv' g₁ + OMA.S_oeis_a165545.deriv' g₂ := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp [mul_add]

lemma deriv'_zero : OMA.S_oeis_a165545.deriv' 0 = 0 := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp

lemma deriv'_C_mul (c : ℚ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (PowerSeries.C c * g) =
      PowerSeries.C c * OMA.S_oeis_a165545.deriv' g := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp [mul_left_comm]

lemma deriv'_X_pow_mul (k : ℕ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (PowerSeries.X ^ k * g) =
      PowerSeries.C (k : ℚ) * PowerSeries.X ^ (k - 1) * g +
        PowerSeries.X ^ k * OMA.S_oeis_a165545.deriv' g := by
  rcases k with _ | k
  · simp
  · ext n
    unfold OMA.S_oeis_a165545.deriv'
    rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', Nat.add_sub_cancel]
    by_cases hkn : k + 1 ≤ n
    · rw [if_pos (by omega : k + 1 ≤ n + 1), if_pos (by omega : k ≤ n), if_pos hkn]
      have h1 : n + 1 - (k + 1) = n - k := by omega
      have h2 : n - (k + 1) + 1 = n - k := by omega
      have hcast : ((n - (k + 1) : ℕ) : ℚ) + 1 = (n : ℚ) - (k : ℚ) := by
        have hsub : n - (k + 1) = n - k - 1 := by omega
        have hk1 : 1 ≤ n - k := by omega
        rw [hsub, Nat.cast_sub hk1, Nat.cast_sub (by omega : k ≤ n)]
        push_cast
        ring
      rw [h1, h2, hcast]
      push_cast
      ring
    · by_cases hkeq : n = k
      · subst hkeq
        simp
      · have hlt : n < k := by omega
        rw [if_neg (by omega : ¬ k + 1 ≤ n + 1), if_neg (by omega : ¬ k ≤ n), if_neg hkn]
        ring

lemma deriv'_poly_mul (P : Polynomial ℚ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' ((P : PowerSeries ℚ) * g) =
      ((Polynomial.derivative P : Polynomial ℚ) : PowerSeries ℚ) * g +
        (P : PowerSeries ℚ) * OMA.S_oeis_a165545.deriv' g := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    push_cast
    rw [add_mul, deriv'_add, ih₁, ih₂, Polynomial.derivative_add]
    push_cast
    ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    push_cast
    rw [mul_assoc, deriv'_C_mul, deriv'_X_pow_mul]
    ring

def IsDiffOp (D : ℕ) (L : PowerSeries ℚ → PowerSeries ℚ) : Prop :=
  ∃ p : Fin (D + 1) → Polynomial ℚ,
    ∀ h : PowerSeries ℚ,
      L h = ∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] h)

lemma isDiffOp_id : IsDiffOp 0 id := by
  refine ⟨fun _ => 1, fun h => ?_⟩
  simp

lemma isDiffOp_zero (D : ℕ) : IsDiffOp D (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => ?_⟩
  simp

lemma isDiffOp_mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D₁ L) : IsDiffOp D₂ L := by
  induction hD with
  | refl => exact hL
  | @step m _ ih =>
    rcases ih with ⟨p, hp⟩
    refine ⟨fun i => if hi : i.val ≤ m then p ⟨i.val, by omega⟩ else 0, fun h => ?_⟩
    rw [hp h]
    symm
    rw [Fin.sum_univ_castSucc]
    dsimp only
    rw [dif_neg (by rw [Fin.val_last]; omega)]
    simp only [Polynomial.coe_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.castSucc j).val ≤ m := by rw [Fin.val_castSucc]; omega
    rw [dif_pos hj]
    rfl

lemma isDiffOp_add {D : ℕ} {L₁ L₂ : PowerSeries ℚ → PowerSeries ℚ}
    (h₁ : IsDiffOp D L₁) (h₂ : IsDiffOp D L₂) :
    IsDiffOp D (fun h => L₁ h + L₂ h) := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  refine ⟨fun i => p₁ i + p₂ i, fun h => ?_⟩
  dsimp only
  rw [hp₁ h, hp₂ h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma isDiffOp_poly_mul {D : ℕ} (Q : Polynomial ℚ) {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp D (fun h => (Q : PowerSeries ℚ) * L h) := by
  rcases hL with ⟨p, hp⟩
  refine ⟨fun i => Q * p i, fun h => ?_⟩
  dsimp only
  rw [hp h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma isDiffOp_deriv' {D : ℕ} {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp (D + 1) (fun h => OMA.S_oeis_a165545.deriv' (L h)) := by
  rcases hL with ⟨p, hp⟩
  have hsum : ∀ (k : ℕ) (F : Fin k → PowerSeries ℚ),
      OMA.S_oeis_a165545.deriv' (∑ i : Fin k, F i) = ∑ i : Fin k, OMA.S_oeis_a165545.deriv' (F i) := by
    intro k F
    induction k with
    | zero => simp [deriv'_zero]
    | succ k ih => rw [Fin.sum_univ_castSucc, deriv'_add, ih, Fin.sum_univ_castSucc]
  let q₁ : Fin (D + 2) → Polynomial ℚ :=
    fun i => if hi : i.val ≤ D then Polynomial.derivative (p ⟨i.val, by omega⟩) else 0
  let q₂ : Fin (D + 2) → Polynomial ℚ :=
    fun i => if hi : 1 ≤ i.val then p ⟨i.val - 1, by omega⟩ else 0
  refine ⟨fun i => q₁ i + q₂ i, fun h => ?_⟩
  dsimp only
  rw [hp h, hsum]
  have hstep :
      ∑ i : Fin (D + 1),
        OMA.S_oeis_a165545.deriv' (((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h)) =
      (∑ i : Fin (D + 1),
        ((Polynomial.derivative (p i) : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h)) +
      (∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val + 1] h)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv'_poly_mul, Function.iterate_succ_apply']
  rw [hstep]
  have hs1 :
      ∑ j : Fin (D + 2),
        ((q₁ j : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[j.val] h) =
      ∑ i : Fin (D + 1),
        ((Polynomial.derivative (p i) : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : q₁ (Fin.last (D + 1)) = 0 := by
      simp [q₁]
    rw [hlast]
    simp only [Polynomial.coe_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hqi : q₁ (Fin.castSucc i) = Polynomial.derivative (p i) := by
      dsimp [q₁]
      rw [if_pos (by omega)]
    rw [hqi, Fin.val_castSucc]
  have hs2 :
      ∑ j : Fin (D + 2),
        ((q₂ j : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[j.val] h) =
      ∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val + 1] h) := by
    rw [Fin.sum_univ_succ]
    have h0 : q₂ 0 = 0 := by simp [q₂]
    rw [h0]
    simp only [Polynomial.coe_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [q₂]
  rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma isDiffOp_iterate_deriv' (r : ℕ) {D : ℕ} {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp (D + r) (fun h => OMA.S_oeis_a165545.deriv'^[r] (L h)) := by
  induction r with
  | zero => simpa using hL
  | succ r ih =>
    have hstep := isDiffOp_deriv' ih
    have heq : (fun h => OMA.S_oeis_a165545.deriv' (OMA.S_oeis_a165545.deriv'^[r] (L h))) =
        (fun h => OMA.S_oeis_a165545.deriv'^[r + 1] (L h)) := by
      ext h
      rw [Function.iterate_succ_apply']
    rw [heq] at hstep
    exact hstep

noncomputable def eulerOp (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * OMA.S_oeis_a165545.deriv' g

lemma coeff_eulerOp (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (eulerOp g) = (m : ℚ) * PowerSeries.coeff m g := by
  unfold eulerOp OMA.S_oeis_a165545.deriv'
  have hX : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [hX, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm
  · have hm1 : m - 1 + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
      rw [Nat.cast_sub hm]
      push_cast
      ring
    rw [hm1, hcast]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

lemma coeff_iterate_eulerOp (k : ℕ) (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (eulerOp^[k] g) = (m : ℚ) ^ k * PowerSeries.coeff m g := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (eulerOp g), coeff_eulerOp, pow_succ]
    ring

lemma isDiffOp_iterate_eulerOp (k : ℕ) : IsDiffOp k (eulerOp^[k]) := by
  induction k with
  | zero => exact isDiffOp_id
  | succ k ih =>
    have h1 := isDiffOp_deriv' ih
    have h2 := isDiffOp_poly_mul Polynomial.X h1
    have heq : (fun h => ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
        OMA.S_oeis_a165545.deriv' (eulerOp^[k] h)) = eulerOp^[k + 1] := by
      ext h
      rw [Function.iterate_succ_apply', Polynomial.coe_X]
      rfl
    rwa [heq] at h2

noncomputable def evalEuler (P : Polynomial ℚ) (g : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    PowerSeries.C (P.coeff k) * (eulerOp^[k] g)

lemma coeff_evalEuler (P : Polynomial ℚ) (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (evalEuler P g) = P.eval (m : ℚ) * PowerSeries.coeff m g := by
  unfold evalEuler
  rw [map_sum]
  have hp_sum : P = ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)
  conv_rhs => rw [hp_sum, Polynomial.eval_finsetSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_iterate_eulerOp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]

lemma isDiffOp_finset_sum {ι : Type*} (s : Finset ι) (D : ℕ)
    (F : ι → PowerSeries ℚ → PowerSeries ℚ) (hF : ∀ x ∈ s, IsDiffOp D (F x)) :
    IsDiffOp D (fun h => ∑ x ∈ s, F x h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiffOp_zero D
  | @insert a s ha ih =>
    have ha_op := hF a (Finset.mem_insert_self a s)
    have hs_op := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    have hadd := isDiffOp_add ha_op hs_op
    have heq : (fun h => F a h + ∑ x ∈ s, F x h) = (fun h => ∑ x ∈ insert a s, F x h) := by
      ext h
      rw [Finset.sum_insert ha]
    rwa [heq] at hadd

lemma isDiffOp_evalEuler (P : Polynomial ℚ) : IsDiffOp P.natDegree (evalEuler P) := by
  unfold evalEuler
  refine isDiffOp_finset_sum (Finset.range (P.natDegree + 1)) P.natDegree _ ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hk_op := isDiffOp_mono (by omega : k ≤ P.natDegree) (isDiffOp_iterate_eulerOp k)
  simpa using isDiffOp_poly_mul (Polynomial.C (P.coeff k)) hk_op

lemma exists_nat_eval_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    ∃ n : ℕ, P.eval (n : ℤ) ≠ 0 := by
  by_contra hall
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.range (fun n : ℕ => (n : ℤ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  refine hinf.mono ?_
  rintro x ⟨n, rfl⟩
  change P.eval (n : ℤ) = 0
  by_contra hne
  exact hall ⟨n, hne⟩

lemma int_precursive_implies_dfinite {u : ℕ → ℤ} {r : ℕ}
    {qZ : Fin (r + 1) → Polynomial ℤ} (hq_nz : ∃ j, qZ j ≠ 0)
    (hrec : ∀ n : ℕ, ∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) = 0) :
    OMA.S_oeis_a165545.DFinite (PowerSeries.mk fun n => (u n : ℚ)) := by
  let qQ : Fin (r + 1) → Polynomial ℚ := fun j => Polynomial.map (Int.castRingHom ℚ) (qZ j)
  let P : Fin (r + 1) → Polynomial ℚ := fun j =>
    (qQ j).comp (Polynomial.X - Polynomial.C (j.val : ℚ))
  let M : ℕ := Finset.univ.sup fun j : Fin (r + 1) => (P j).natDegree
  let G : PowerSeries ℚ → PowerSeries ℚ := fun h =>
    ∑ j : Fin (r + 1), PowerSeries.X ^ (r - j.val) * evalEuler (P j) h
  let L : PowerSeries ℚ → PowerSeries ℚ := fun h => OMA.S_oeis_a165545.deriv'^[r] (G h)
  have hG_op : IsDiffOp M G := by
    refine isDiffOp_finset_sum Finset.univ M _ ?_
    intro j _
    have hj_deg : (P j).natDegree ≤ M :=
      Finset.le_sup (f := fun j : Fin (r + 1) => (P j).natDegree) (Finset.mem_univ j)
    have hP_op := isDiffOp_mono hj_deg (isDiffOp_evalEuler (P j))
    have hX_op := isDiffOp_poly_mul (Polynomial.X ^ (r - j.val)) hP_op
    simpa using hX_op
  obtain ⟨p, hp⟩ := isDiffOp_iterate_deriv' r hG_op
  let f : PowerSeries ℚ := PowerSeries.mk fun n => (u n : ℚ)
  have hcoeff_G : ∀ h : PowerSeries ℚ, ∀ n : ℕ,
      PowerSeries.coeff (n + r) (G h) =
        ∑ j : Fin (r + 1), (((qZ j).eval (n : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n + j.val) h := by
    intro h n
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjle : r - j.val ≤ n + r := by omega
    have hsub : n + r - (r - j.val) = n + j.val := by have := j.isLt; omega
    rw [PowerSeries.coeff_X_pow_mul', if_pos hjle, hsub, coeff_evalEuler]
    have hevalP : (P j).eval ((n + j.val : ℕ) : ℚ) = (((qZ j).eval (n : ℤ) : ℤ) : ℚ) := by
      dsimp only [P, qQ]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hnj : (((n + j.val : ℕ) : ℚ) - (j.val : ℚ)) = (n : ℚ) := by
        push_cast
        ring
      rw [hnj]
      simp
    rw [hevalP]
  have hLf : L f = 0 := by
    ext n
    dsimp only [L]
    rw [coeff_iterate_deriv', hcoeff_G f n, map_zero]
    have hsum0 : ∑ j : Fin (r + 1), (((qZ j).eval (n : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n + j.val) f = 0 := by
      dsimp only [f]
      simp only [PowerSeries.coeff_mk]
      have hz : ((∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) : ℤ) : ℚ) = 0 := by
        rw [hrec n, Int.cast_zero]
      simpa using hz
    rw [hsum0, mul_zero]
  have hp_nz : ∃ i, p i ≠ 0 := by
    rcases hq_nz with ⟨j₀, hj₀⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_eval_ne_zero hj₀
    let htest : PowerSeries ℚ := PowerSeries.X ^ (n₀ + j₀.val)
    have hL_ne : L htest ≠ 0 := by
      intro hL0
      have hc : PowerSeries.coeff n₀ (L htest) = 0 := by rw [hL0, map_zero]
      dsimp only [L] at hc
      rw [coeff_iterate_deriv', hcoeff_G htest n₀] at hc
      have hsingle :
          ∑ j : Fin (r + 1), (((qZ j).eval (n₀ : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n₀ + j.val) htest =
            (((qZ j₀).eval (n₀ : ℤ) : ℤ) : ℚ) := by
        rw [Finset.sum_eq_single j₀]
        · dsimp only [htest]
          have h1 : PowerSeries.X ^ (n₀ + j₀.val) = (PowerSeries.X : PowerSeries ℚ) ^ (n₀ + j₀.val) * 1 :=
            (mul_one _).symm
          rw [h1, PowerSeries.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
              PowerSeries.coeff_one, if_pos rfl, mul_one]
        · intro j _ hj_ne
          dsimp only [htest]
          have h1 : PowerSeries.X ^ (n₀ + j₀.val) = (PowerSeries.X : PowerSeries ℚ) ^ (n₀ + j₀.val) * 1 :=
            (mul_one _).symm
          rw [h1, PowerSeries.coeff_X_pow_mul']
          split_ifs with hle
          · have hne_sub : n₀ + j.val - (n₀ + j₀.val) ≠ 0 := by
              have hval_ne : j.val ≠ j₀.val := fun hv => hj_ne (Fin.ext hv)
              omega
            rw [PowerSeries.coeff_one, if_neg hne_sub, mul_zero]
          · rw [mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j₀))
      rw [hsingle] at hc
      have hprod_pos : 0 < ∏ m ∈ Finset.range r, ((n₀ : ℚ) + 1 + (m : ℚ)) :=
        Finset.prod_pos fun m _ => by positivity
      have heval_nz : (((qZ j₀).eval (n₀ : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hn₀
      exact mul_ne_zero (ne_of_gt hprod_pos) heval_nz hc
    by_contra hall_zero
    apply hL_ne
    have hp_test : L htest = ∑ i : Fin (M + r + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] htest) :=
      hp htest
    rw [hp_test]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi0 : p i = 0 := by
      by_contra hpi
      exact hall_zero ⟨i, hpi⟩
    rw [hi0, Polynomial.coe_zero, zero_mul]
  refine ⟨M + r, p, hp_nz, ?_⟩
  have hp_f : L f = ∑ i : Fin (M + r + 1),
      ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] f) :=
    hp f
  exact hp_f.symm.trans hLf
end W23A165545

theorem OMA.solution : OMA.R_oeis_a165545_R1.H1 := by
  rintro ⟨q, hq_nz, hrec⟩
  apply A165545Proof.not_dfinite
  have hdf := W23A165545.int_precursive_implies_dfinite (r := 1) hq_nz
    (u := fun n => (OMA.S_oeis_a165545.a n : ℤ))
    (fun n => by rw [Fin.sum_univ_two]; simpa using hrec n)
  simpa using hdf
