-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_67673
import Mathlib

open Filter SimpleGraph
open scoped Topology BigOperators Nat Classical

namespace MO67673

noncomputable section

private lemma walk_snd_transfer {V : Type*} {G G' : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : ∀ e ∈ p.edges, e ∈ G'.edgeSet) :
    (p.transfer G' h).snd = p.snd := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [Walk.transfer, Walk.snd, Walk.getVert]

private lemma orderEmbOfFin_apply_eq {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) (i : Fin k) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst; rfl

/-! ## Section 1: Sample cardinality, double factorials, and Stirling bounds -/

lemma card_sample (c : ℝ) (n : ℕ) :
    (OMA.S_mo_67673.sample c n).card = (n.choose 2).choose ⌊c * n⌋₊ := by
  classical
  unfold OMA.S_mo_67673.sample
  let E : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hE : E.card = n.choose 2 := by
    simpa [E] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [← hE, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hG⟩
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono le_top he
  · intro G₁ _ G₂ _ h
    exact SimpleGraph.edgeFinset_inj.mp h
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hsub : ∀ e ∈ s, e ∉ Sym2.diagSet (α := Fin n) := by
      intro e he
      have hmem := hs.1 he
      rw [SimpleGraph.mem_edgeFinset] at hmem
      have hnd := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet hmem
      simpa [Sym2.mem_diagSet] using hnd
    have heq : (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeFinset = s := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, hsub e h⟩⟩
    refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n))), ?_, by convert heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert hs.2 using 2
    convert heq

lemma log_factorial_lower (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  rcases n with _ | m
  · simp
  · have h := Stirling.le_log_factorial_stirling (Nat.succ_ne_zero m)
    have h1 : (0 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) / 2 := by
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have := Real.log_nonneg hm
      linarith
    have h2 : (0 : ℝ) ≤ Real.log (2 * Real.pi) / 2 := by
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have := Real.log_nonneg hpi
      linarith
    change (m + 1 : ℕ) * Real.log (m + 1 : ℕ) - (m + 1 : ℕ) ≤ Real.log ((m + 1).factorial : ℝ)
    have h' : ((m + 1 : ℕ) : ℝ) * Real.log (m + 1 : ℕ) - (m + 1 : ℕ) +
        Real.log (m + 1 : ℕ) / 2 + Real.log (2 * Real.pi) / 2 ≤
        Real.log ((m + 1).factorial : ℝ) := by
      simpa using h
    linarith

lemma log_factorial_upper (n : ℕ) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log (n + 1 : ℝ) + 1 := by
  rcases n with _ | m
  · simp
  · have hant : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    have hf := Stirling.log_stirlingSeq_formula (m + 1)
    have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
      rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_ne_zero 1) (by positivity),
        Real.log_exp, Real.log_sqrt (by positivity)]
    have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hdiv : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log (m + 1 : ℕ) - 1 := by
      rw [Real.log_div hn_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
    have h2n : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log (m + 1 : ℕ) :=
      Real.log_mul (by positivity) hn_pos.ne'
    rw [hf, h1, hdiv, h2n] at hant
    have hlog_nonneg : (0 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    have hlog_mono : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) + 1 : ℝ) :=
      Real.log_le_log hn_pos (by linarith)
    push_cast at hant hlog_nonneg hlog_mono ⊢
    linarith

lemma log_choose_upper {n k : ℕ} (hk : k ≤ n) :
    Real.log ((n.choose k : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log n - (k : ℝ) * Real.log k - ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ)
        + Real.log (n + 1 : ℝ) + 1 := by
  have hmul : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpos1 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hpos2 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpos3 : (0 : ℝ) < ((n - k) ! : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
  have hlog : Real.log (n.choose k : ℝ) =
      Real.log (n ! : ℝ) - Real.log (k ! : ℝ) - Real.log ((n - k) ! : ℝ) := by
    have := congrArg Real.log hmul
    rw [Real.log_mul (by positivity) hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne'] at this
    linarith
  have hu := log_factorial_upper n
  have hl1 := log_factorial_lower k
  have hl2 := log_factorial_lower (n - k)
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  linarith

lemma log_choose_lower {n k : ℕ} (hk : k ≤ n) :
    (n : ℝ) * Real.log n - (k : ℝ) * Real.log k - ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ)
      - 2 * Real.log (n + 1 : ℝ) - 2 ≤ Real.log ((n.choose k : ℕ) : ℝ) := by
  have hmul : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpos1 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hpos2 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpos3 : (0 : ℝ) < ((n - k) ! : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
  have hlog : Real.log (n.choose k : ℝ) =
      Real.log (n ! : ℝ) - Real.log (k ! : ℝ) - Real.log ((n - k) ! : ℝ) := by
    have := congrArg Real.log hmul
    rw [Real.log_mul (by positivity) hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne'] at this
    linarith
  have hl := log_factorial_lower n
  have hu1 := log_factorial_upper k
  have hu2 := log_factorial_upper (n - k)
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hm1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hm2 : Real.log (((n - k : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1)
  linarith

def doubleFact (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, (2 * i + 1)

lemma doubleFact_zero : doubleFact 0 = 1 := rfl

lemma doubleFact_succ (m : ℕ) : doubleFact (m + 1) = (2 * m + 1) * doubleFact m := by
  simp [doubleFact, Finset.prod_range_succ, mul_comm]

lemma doubleFact_pos (m : ℕ) : 0 < doubleFact m := by
  induction m with
  | zero => simp [doubleFact_zero]
  | succ m ih => rw [doubleFact_succ]; positivity

lemma doubleFact_mul_two_pow_mul_factorial (m : ℕ) :
    doubleFact m * (2 ^ m * m !) = (2 * m) ! := by
  induction m with
  | zero => simp [doubleFact_zero]
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, doubleFact_succ, pow_succ, Nat.factorial_succ]
    calc (2 * m + 1) * doubleFact m * (2 ^ m * 2 * ((m + 1) * m !))
        = ((2 * m + 1) + 1) * (2 * m + 1) * (doubleFact m * (2 ^ m * m !)) := by ring
      _ = ((2 * m + 1) + 1) * ((2 * m + 1) * (2 * m) !) := by rw [ih]; ring

lemma doubleFact_le_two_pow_mul_factorial (m : ℕ) :
    doubleFact m ≤ 2 ^ m * m ! := by
  induction m with
  | zero => simp [doubleFact_zero]
  | succ m ih =>
    rw [doubleFact_succ, pow_succ, Nat.factorial_succ]
    calc (2 * m + 1) * doubleFact m
        ≤ (2 * (m + 1)) * (2 ^ m * m !) := Nat.mul_le_mul (by omega) ih
      _ = 2 ^ m * 2 * ((m + 1) * m !) := by ring

lemma doubleFact_le_factorial_two_mul (m : ℕ) :
    doubleFact m ≤ (2 * m) ! := by
  rw [← doubleFact_mul_two_pow_mul_factorial]
  exact Nat.le_mul_of_pos_right _ (by positivity)

lemma log_doubleFact_upper {m : ℕ} (hm : 1 ≤ m) :
    Real.log (doubleFact m : ℝ) ≤
      (m : ℝ) * Real.log (2 * m : ℝ) - m + Real.log (2 * m + 1 : ℝ) + 1 := by
  have heq : (doubleFact m : ℝ) * ((2 : ℝ) ^ m * (m ! : ℝ)) = ((2 * m) ! : ℝ) := by
    exact_mod_cast doubleFact_mul_two_pow_mul_factorial m
  have hlog : Real.log (doubleFact m : ℝ) =
      Real.log ((2 * m) ! : ℝ) - (m : ℝ) * Real.log 2 - Real.log (m ! : ℝ) := by
    have h1 := congrArg Real.log heq
    have hp1 : (0 : ℝ) < (doubleFact m : ℝ) := by exact_mod_cast doubleFact_pos m
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hp3 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Real.log_mul hp1.ne' (by positivity), Real.log_mul hp2.ne' hp3.ne', Real.log_pow] at h1
    linarith
  have hu := log_factorial_upper (2 * m)
  have hl := log_factorial_lower m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast at hu ⊢
  rw [Real.log_mul (by positivity) hm_pos.ne'] at hu ⊢
  linarith

lemma log_doubleFact_lower {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (2 * m : ℝ) - m - Real.log (m + 1 : ℝ) - 1 ≤
      Real.log (doubleFact m : ℝ) := by
  have heq : (doubleFact m : ℝ) * ((2 : ℝ) ^ m * (m ! : ℝ)) = ((2 * m) ! : ℝ) := by
    exact_mod_cast doubleFact_mul_two_pow_mul_factorial m
  have hlog : Real.log (doubleFact m : ℝ) =
      Real.log ((2 * m) ! : ℝ) - (m : ℝ) * Real.log 2 - Real.log (m ! : ℝ) := by
    have h1 := congrArg Real.log heq
    have hp1 : (0 : ℝ) < (doubleFact m : ℝ) := by exact_mod_cast doubleFact_pos m
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hp3 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Real.log_mul hp1.ne' (by positivity), Real.log_mul hp2.ne' hp3.ne', Real.log_pow] at h1
    linarith
  have hl := log_factorial_lower (2 * m)
  have hu := log_factorial_upper m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast at hl ⊢
  rw [Real.log_mul (by positivity) hm_pos.ne'] at hl ⊢
  linarith

/-! ## Section 2: Pitman's Directed Forest Count and Cayley's Formula -/

def iterateParent {n : ℕ} (p : Fin n → Option (Fin n)) : ℕ → Fin n → Option (Fin n)
  | 0, v => some v
  | t + 1, v => (iterateParent p t v).bind p

lemma iterateParent_add {n : ℕ} (p : Fin n → Option (Fin n)) (a b : ℕ) (v : Fin n) :
    iterateParent p (a + b) v = (iterateParent p a v).bind (iterateParent p b) := by
  induction b with
  | zero =>
    simp [iterateParent]
  | succ b ih =>
    rw [← Nat.add_assoc, iterateParent, ih, Option.bind_assoc]
    rfl

def isAcyclicParent {n : ℕ} (p : Fin n → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ t ≤ n, iterateParent p t v = none

lemma isAcyclicParent_of_forall_exists {n : ℕ} (p : Fin n → Option (Fin n))
    (h : ∀ v : Fin n, ∃ t, iterateParent p t v = none) : isAcyclicParent p := by
  classical
  intro v
  let t0 := Nat.find (h v)
  have ht0 : iterateParent p t0 v = none := Nat.find_spec (h v)
  by_cases hle : t0 ≤ n
  · exact ⟨t0, hle, ht0⟩
  · exfalso
    have hgt : n < t0 := Nat.lt_of_not_ge hle
    have hsome : ∀ i : Fin (n + 1), ∃ w : Fin n, iterateParent p i.1 v = some w := by
      intro i
      have hi : i.1 < Nat.find (h v) := by omega
      have hne : iterateParent p i.1 v ≠ none := Nat.find_min (h v) hi
      exact Option.ne_none_iff_exists'.mp hne
    choose f hf using hsome
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hfeq.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
    let d := j.1 - i.1
    have hd : 0 < d := Nat.sub_pos_of_lt hlt
    have hper : ∀ m : ℕ, iterateParent p (i.1 + m * d) v = some (f i) := by
      intro m
      induction m with
      | zero => simpa using hf i
      | succ m ihm =>
        have hstep : i.1 + (m + 1) * d = (i.1 + m * d) + d := by ring
        rw [hstep, iterateParent_add, ihm]
        have hj : iterateParent p (i.1 + d) v = some (f i) := by
          have : i.1 + d = j.1 := Nat.add_sub_of_le hlt.le
          rw [this, hf j, ← hfeq]
        rw [iterateParent_add, hf i] at hj
        exact hj
    have hnone_of_ge : ∀ s, t0 ≤ s → iterateParent p s v = none := by
      intro s hs
      have : s = t0 + (s - t0) := (Nat.add_sub_of_le hs).symm
      rw [this, iterateParent_add, ht0]
      rfl
    have hge := hnone_of_ge (i.1 + t0 * d) (by
      have : t0 ≤ t0 * d := Nat.le_mul_of_pos_right t0 hd
      omega)
    rw [hper t0] at hge
    simp at hge

def DF (n j : ℕ) : Finset (Fin n → Option (Fin n)) := by
  classical
  exact Finset.univ.filter fun p =>
    (Finset.univ.filter fun v => (p v).isSome).card = j ∧ isAcyclicParent p

lemma df_exists_succ_none {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    (v : Fin n) : ∃ t, iterateParent p (t + 1) v = none := by
  obtain ⟨t, _, ht⟩ := hp v
  rcases t with _ | t
  · simp [iterateParent] at ht
  · exact ⟨t, ht⟩

def dfDepth {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p) (v : Fin n) : ℕ := by
  classical
  exact Nat.find (df_exists_succ_none p hp v)

def dfRoot {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p) (v : Fin n) : Fin n := by
  classical
  have hne : iterateParent p (dfDepth p hp v) v ≠ none := by
    unfold dfDepth
    cases h0 : Nat.find (df_exists_succ_none p hp v) with
    | zero => simp [iterateParent]
    | succ t' => exact Nat.find_min (df_exists_succ_none p hp v) (by omega)
  exact (Option.ne_none_iff_exists'.mp hne).choose

lemma dfDepth_spec {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p) (v : Fin n) :
    iterateParent p (dfDepth p hp v) v = some (dfRoot p hp v) ∧
    iterateParent p (dfDepth p hp v + 1) v = none := by
  classical
  have h1 : iterateParent p (dfDepth p hp v + 1) v = none :=
    Nat.find_spec (df_exists_succ_none p hp v)
  have hne : iterateParent p (dfDepth p hp v) v ≠ none := by
    unfold dfDepth
    cases h0 : Nat.find (df_exists_succ_none p hp v) with
    | zero => simp [iterateParent]
    | succ t' => exact Nat.find_min (df_exists_succ_none p hp v) (by omega)
  have h2 : iterateParent p (dfDepth p hp v) v = some (dfRoot p hp v) :=
    (Option.ne_none_iff_exists'.mp hne).choose_spec
  exact ⟨h2, h1⟩

lemma dfRoot_eq_none {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p) (v : Fin n) :
    p (dfRoot p hp v) = none := by
  obtain ⟨h1, h2⟩ := dfDepth_spec p hp v
  rw [iterateParent, h1, Option.bind_some] at h2
  exact h2

lemma dfRoot_eq_of_iterateParent {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    {v r : Fin n} {t : ℕ} (ht : iterateParent p t v = some r) (hr : p r = none) :
    dfRoot p hp v = r := by
  obtain ⟨ht', _⟩ := dfDepth_spec p hp v
  have hr' : p (dfRoot p hp v) = none := dfRoot_eq_none p hp v
  have hstay : ∀ {w : Fin n}, p w = none → ∀ k, iterateParent p (k + 1) w = none := by
    intro w hw k
    induction k with
    | zero => simpa [iterateParent] using hw
    | succ k ih => rw [iterateParent, ih]; rfl
  rcases lt_trichotomy t (dfDepth p hp v) with hlt | heq | hgt
  · have : dfDepth p hp v = t + ((dfDepth p hp v - t - 1) + 1) := by omega
    rw [this, iterateParent_add, ht, Option.bind_some, hstay hr] at ht'
    simp at ht'
  · rw [heq] at ht
    rw [ht] at ht'
    exact Option.some.inj ht'.symm
  · have : t = dfDepth p hp v + ((t - dfDepth p hp v - 1) + 1) := by omega
    rw [this, iterateParent_add, ht', Option.bind_some, hstay hr'] at ht
    simp at ht

lemma dfRoot_of_none {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    {r : Fin n} (hr : p r = none) : dfRoot p hp r = r :=
  dfRoot_eq_of_iterateParent p hp (t := 0) rfl hr

lemma dfRoot_of_some {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    {v u : Fin n} (hvu : p v = some u) : dfRoot p hp v = dfRoot p hp u := by
  obtain ⟨ht, _⟩ := dfDepth_spec p hp u
  refine dfRoot_eq_of_iterateParent p hp (t := 1 + dfDepth p hp u) ?_ (dfRoot_eq_none p hp u)
  rw [iterateParent_add]
  simpa [iterateParent, hvu] using ht

lemma dfDepth_eq_zero_iff {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    (v : Fin n) : dfDepth p hp v = 0 ↔ p v = none := by
  constructor
  · intro h
    have h2 := (dfDepth_spec p hp v).2
    rw [h] at h2
    simpa [iterateParent] using h2
  · intro h
    by_contra hne
    have hpos : 0 < dfDepth p hp v := Nat.pos_of_ne_zero hne
    have h1 := (dfDepth_spec p hp v).1
    have hsplit : dfDepth p hp v = 1 + (dfDepth p hp v - 1) := by omega
    rw [hsplit, iterateParent_add] at h1
    simp [iterateParent, h] at h1

lemma dfDepth_of_some {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    {v u : Fin n} (hvu : p v = some u) : dfDepth p hp v = dfDepth p hp u + 1 := by
  have h1 := (dfDepth_spec p hp u).1
  have h2 := (dfDepth_spec p hp u).2
  have hv1 : iterateParent p (dfDepth p hp u + 1) v = some (dfRoot p hp u) := by
    have : dfDepth p hp u + 1 = 1 + dfDepth p hp u := by omega
    rw [this, iterateParent_add]
    simpa [iterateParent, hvu] using h1
  have hv2 : iterateParent p (dfDepth p hp u + 1 + 1) v = none := by
    rw [iterateParent, hv1, Option.bind_some]
    exact dfRoot_eq_none p hp u
  have hstay : ∀ {w : Fin n} {a b : ℕ}, iterateParent p a w = none → a ≤ b →
      iterateParent p b w = none := by
    intro w a b ha hab
    have : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    rw [this, iterateParent_add, ha]
    rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnone := hstay (dfDepth_spec p hp v).2 (Nat.succ_le_of_lt hlt)
    rw [hv1] at hnone
    simp at hnone
  · have hnone := hstay hv2 (Nat.succ_le_of_lt hgt)
    rw [(dfDepth_spec p hp v).1] at hnone
    simp at hnone

lemma isAcyclicParent_update_some {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    {r u : Fin n} (hr : p r = none) (hneq : dfRoot p hp u ≠ r) :
    isAcyclicParent (Function.update p r (some u)) := by
  apply isAcyclicParent_of_forall_exists
  have hagree : ∀ (w : Fin n) (t : ℕ) (z : Fin n),
      dfRoot p hp w ≠ r → iterateParent p t w = some z →
      iterateParent (Function.update p r (some u)) t w = some z := by
    intro w t
    induction t with
    | zero => intro z _ hz; exact hz
    | succ t ih =>
      intro z hwr hz
      rw [iterateParent] at hz ⊢
      obtain ⟨y, hy⟩ : ∃ y, iterateParent p t w = some y := by
        cases h0 : iterateParent p t w with
        | none => rw [h0] at hz; simp at hz
        | some y => exact ⟨y, rfl⟩
      rw [hy, Option.bind_some] at hz
      have hyr : y ≠ r := by
        intro h
        subst h
        rw [hr] at hz
        simp at hz
      rw [ih y hwr hy, Option.bind_some, Function.update_of_ne hyr]
      exact hz
  have hnone_of_ne : ∀ w : Fin n, dfRoot p hp w ≠ r →
      ∃ t, iterateParent (Function.update p r (some u)) t w = none := by
    intro w hwr
    obtain ⟨ht, _⟩ := dfDepth_spec p hp w
    refine ⟨dfDepth p hp w + 1, ?_⟩
    rw [iterateParent, hagree w (dfDepth p hp w) (dfRoot p hp w) hwr ht, Option.bind_some,
      Function.update_of_ne hwr, dfRoot_eq_none p hp w]
  intro v
  by_cases hvr : dfRoot p hp v = r
  · have ht : iterateParent p (dfDepth p hp v) v = some r := by
      rw [← hvr]; exact (dfDepth_spec p hp v).1
    have hreach_r : iterateParent (Function.update p r (some u)) (dfDepth p hp v) v = some r := by
      have hgen : ∀ (t : ℕ), iterateParent p t v = some r →
          iterateParent (Function.update p r (some u)) t v = some r := by
        intro t
        induction t with
        | zero => intro h; exact h
        | succ t _ =>
          intro h
          rw [iterateParent] at h ⊢
          obtain ⟨y, hy⟩ : ∃ y, iterateParent p t v = some y := by
            cases h0 : iterateParent p t v with
            | none => rw [h0] at h; simp at h
            | some y => exact ⟨y, rfl⟩
          rw [hy, Option.bind_some] at h
          have hyr : y ≠ r := by
            intro heq; subst heq; rw [hr] at h; simp at h
          have hall : ∀ s ≤ t, ∀ z, iterateParent p s v = some z → z ≠ r := by
            intro s hs z hsz hzr
            subst hzr
            have : t = s + (t - s) := (Nat.add_sub_of_le hs).symm
            rw [this, iterateParent_add, hsz, Option.bind_some] at hy
            rcases Nat.eq_zero_or_pos (t - s) with h0 | hpos
            · rw [h0] at hy; simp [iterateParent] at hy; exact hyr hy.symm
            · have : t - s = 1 + (t - s - 1) := by omega
              rw [this, iterateParent_add] at hy
              simp [iterateParent, hr] at hy
          have hstep : ∀ s ≤ t, iterateParent (Function.update p r (some u)) s v = iterateParent p s v := by
            intro s hs
            induction s with
            | zero => rfl
            | succ s ihs =>
              rw [iterateParent, iterateParent, ihs (Nat.le_of_succ_le hs)]
              cases h0 : iterateParent p s v with
              | none => rfl
              | some z =>
                have hzr : z ≠ r := hall s (Nat.le_of_succ_le hs) z h0
                simp [Function.update_of_ne hzr]
          rw [hstep t le_rfl, hy, Option.bind_some, Function.update_of_ne hyr]
          exact h
      exact hgen (dfDepth p hp v) ht
    obtain ⟨tu, htu⟩ := hnone_of_ne u hneq
    refine ⟨dfDepth p hp v + 1 + tu, ?_⟩
    rw [iterateParent_add, iterateParent, hreach_r, Option.bind_some, Function.update_self,
      Option.bind_some]
    exact htu
  · exact hnone_of_ne v hvr

lemma isAcyclicParent_update_none {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    (r : Fin n) : isAcyclicParent (Function.update p r none) := by
  apply isAcyclicParent_of_forall_exists
  intro v
  obtain ⟨t, _, ht⟩ := hp v
  refine ⟨t, ?_⟩
  have hdiff : ∀ k, iterateParent (Function.update p r none) k v = iterateParent p k v ∨
      iterateParent (Function.update p r none) k v = none := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ihk =>
      rcases ihk with heqk | hnonek
      · rw [iterateParent, iterateParent, heqk]
        cases h0 : iterateParent p k v with
        | none => left; rfl
        | some w =>
          by_cases hwr : w = r
          · right; subst hwr; simp
          · left; simp [Function.update_of_ne hwr]
      · right; rw [iterateParent, hnonek]; rfl
  rcases hdiff t with h1 | h2
  · rw [h1, ht]
  · exact h2

lemma dfRoot_update_none_ne {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    {r u : Fin n} (hru : p r = some u) :
    dfRoot (Function.update p r none) (isAcyclicParent_update_none hp r) u ≠ r := by
  intro heq
  let p0 := Function.update p r none
  have hp0 := isAcyclicParent_update_none hp r
  let t := dfDepth p0 hp0 u
  have ht : iterateParent p0 t u = some r := by
    rw [← heq]; exact (dfDepth_spec p0 hp0 u).1
  have hagree : iterateParent p t u = some r := by
    have hall : ∀ s < t, iterateParent p0 s u ≠ some r := by
      intro s hs hsr
      have : t = s + 1 + (t - s - 1) := by omega
      rw [this, iterateParent_add, iterateParent, hsr] at ht
      simp [p0] at ht
    have : ∀ s ≤ t, iterateParent p s u = iterateParent p0 s u := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ihs =>
        rw [iterateParent, iterateParent, ihs (Nat.le_of_succ_le hs)]
        cases h0 : iterateParent p0 s u with
        | none => rfl
        | some w =>
          have hwr : w ≠ r := by
            intro h; subst h; exact hall s (Nat.lt_of_succ_le hs) h0
          simp [p0, Function.update_of_ne hwr]
    rw [this t le_rfl, ht]
  have hcyc : ∀ m : ℕ, iterateParent p (m * (t + 1)) r = some r := by
    intro m
    induction m with
    | zero => simp [iterateParent]
    | succ m ihm =>
      have : (m + 1) * (t + 1) = m * (t + 1) + (1 + t) := by ring
      rw [this, iterateParent_add, ihm, Option.bind_some, iterateParent_add]
      simpa [iterateParent, hru] using hagree
  obtain ⟨s, _, hs⟩ := hp r
  have hnone_ge : iterateParent p (s * (t + 1)) r = none := by
    have hle : s ≤ s * (t + 1) := Nat.le_mul_of_pos_right s (Nat.succ_pos t)
    have : s * (t + 1) = s + (s * (t + 1) - s) := (Nat.add_sub_of_le hle).symm
    rw [this, iterateParent_add, hs]
    rfl
  rw [hcyc s] at hnone_ge
  simp at hnone_ge

lemma card_DF_succ {n j : ℕ} (hj : j + 1 < n) :
    (j + 1) * (DF n (j + 1)).card = n * (n - j - 1) * (DF n j).card := by
  classical
  let S₁ := (DF n j).sigma fun p =>
    (Finset.univ ×ˢ Finset.univ).filter fun ur : Fin n × Fin n =>
      p ur.2 = none ∧ ∀ hp : isAcyclicParent p, dfRoot p hp ur.1 ≠ ur.2
  let S₂ := (DF n (j + 1)).sigma fun p' =>
    Finset.univ.filter fun r : Fin n => (p' r).isSome
  have hS₁ : S₁.card = n * (n - j - 1) * (DF n j).card := by
    rw [Finset.card_sigma]
    have hterm : ∀ p ∈ DF n j,
        ((Finset.univ ×ˢ Finset.univ).filter fun ur : Fin n × Fin n =>
          p ur.2 = none ∧ ∀ hp : isAcyclicParent p, dfRoot p hp ur.1 ≠ ur.2).card
          = n * (n - j - 1) := by
      intro p hp
      simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hcard, hacyc⟩
      let roots := Finset.univ.filter fun r : Fin n => p r = none
      have hroots : roots.card = n - j := by
        have hdisj : Disjoint roots (Finset.univ.filter fun v : Fin n => (p v).isSome) := by
          rw [Finset.disjoint_filter]
          intro v _ h1 h2
          rw [h1] at h2
          simp at h2
        have hunion : roots ∪ (Finset.univ.filter fun v : Fin n => (p v).isSome) = Finset.univ := by
          ext v; simp [roots]; cases p v <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hcard] at hsum
        omega
      have heq : ((Finset.univ ×ˢ Finset.univ).filter fun ur : Fin n × Fin n =>
          p ur.2 = none ∧ ∀ hp : isAcyclicParent p, dfRoot p hp ur.1 ≠ ur.2).card =
          (Finset.univ.sigma fun u : Fin n => roots.erase (dfRoot p hacyc u)).card := by
        refine Finset.card_bij (fun ur _ => ⟨ur.1, ur.2⟩) ?_ ?_ ?_
        · rintro ⟨u, r⟩ hur
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hur
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, roots,
            Finset.mem_filter, true_and]
          exact ⟨(hur.2 hacyc).symm, hur.1⟩
        · rintro ⟨u₁, r₁⟩ _ ⟨u₂, r₂⟩ _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · rintro ⟨u, r⟩ hur
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, roots,
            Finset.mem_filter, true_and] at hur
          refine ⟨(u, r), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
          exact ⟨hur.2, fun _ => hur.1.symm⟩
      rw [heq, Finset.card_sigma]
      have hinner : ∀ u : Fin n, (roots.erase (dfRoot p hacyc u)).card = n - j - 1 := by
        intro u
        have hmem : dfRoot p hacyc u ∈ roots := by
          simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
          exact dfRoot_eq_none p hacyc u
        rw [Finset.card_erase_of_mem hmem, hroots]
      simp [hinner]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS₂ : S₂.card = (j + 1) * (DF n (j + 1)).card := by
    rw [Finset.card_sigma]
    have hterm : ∀ p' ∈ DF n (j + 1),
        (Finset.univ.filter fun r : Fin n => (p' r).isSome).card = j + 1 := by
      intro p' hp'
      simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact hp'.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hS₁, ← hS₂]
  refine (Finset.card_bij (fun x _ => ⟨Function.update x.1 x.2.2 (some x.2.1), x.2.2⟩) ?_ ?_ ?_).symm
  · rintro ⟨p, u, r⟩ hx
    simp only [S₁, Finset.mem_sigma, DF, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at hx
    rcases hx with ⟨⟨hcard, hacyc⟩, hr, hne⟩
    simp only [S₂, Finset.mem_sigma, DF, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, isAcyclicParent_update_some hacyc hr (hne hacyc)⟩, by simp⟩
    have hset : (Finset.univ.filter fun v : Fin n => (Function.update p r (some u) v).isSome) =
        insert r (Finset.univ.filter fun v : Fin n => (p v).isSome) := by
      ext v
      by_cases hvr : v = r
      · subst hvr; simp
      · simp [hvr]
    have hnotmem : r ∉ Finset.univ.filter fun v : Fin n => (p v).isSome := by
      simp [hr]
    rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
  · rintro ⟨p₁, u₁, r₁⟩ hx₁ ⟨p₂, u₂, r₂⟩ hx₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hupd, hr_heq⟩
    have hr_eq : r₁ = r₂ := eq_of_heq hr_heq
    subst hr_eq
    simp only [S₁, Finset.mem_sigma, DF, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at hx₁ hx₂
    have hu_eq : u₁ = u₂ := by
      have := congrFun hupd r₁
      simp at this
      exact this
    subst hu_eq
    have hp_eq : p₁ = p₂ := by
      funext v
      by_cases hv : v = r₁
      · subst hv; rw [hx₁.2.1, hx₂.2.1]
      · have := congrFun hupd v
        simpa [Function.update_of_ne hv] using this
    subst hp_eq
    rfl
  · rintro ⟨p', r⟩ hy
    simp only [S₂, Finset.mem_sigma, DF, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨⟨hcard, hacyc⟩, hsome⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨⟨Function.update p' r none, u, r⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_sigma, DF, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and]
      refine ⟨⟨?_, isAcyclicParent_update_none hacyc r⟩, by simp, fun _ =>
        dfRoot_update_none_ne hacyc hu⟩
      have hset : (Finset.univ.filter fun v : Fin n => (Function.update p' r none v).isSome) =
          (Finset.univ.filter fun v : Fin n => (p' v).isSome).erase r := by
        ext v
        by_cases hvr : v = r
        · subst hvr; simp
        · simp [hvr]
      have hmem : r ∈ Finset.univ.filter fun v : Fin n => (p' v).isSome := by simp [hu]
      rw [hset, Finset.card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      funext v
      by_cases hv : v = r
      · subst hv; simp [hu]
      · simp [hv]

lemma card_DF_zero (n : ℕ) : (DF n 0).card = 1 := by
  classical
  have h : DF n 0 = {fun _ => none} := by
    ext p
    simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _⟩
      funext v
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have := hcard (Finset.mem_univ v)
      cases hp : p v with
      | none => rfl
      | some _ => simp [hp] at this
    · rintro rfl
      refine ⟨by simp, fun v => ⟨1, ?_, by simp [iterateParent]⟩⟩
      exact Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 v)
  rw [h, Finset.card_singleton]

lemma card_DF_mul_factorial {n j : ℕ} (hj : j < n) :
    j ! * (DF n j).card * (n - 1 - j) ! = n ^ j * (n - 1) ! := by
  induction j with
  | zero =>
    simp [card_DF_zero]
  | succ j ih =>
    have hj' : j < n := Nat.lt_of_succ_lt hj
    have ih' := ih hj'
    have hrec := card_DF_succ hj
    have hsub : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
    have hsub2 : n - j - 1 = n - 1 - j := by omega
    rw [Nat.factorial_succ, pow_succ]
    calc (j + 1) * j ! * (DF n (j + 1)).card * (n - 1 - (j + 1)) !
        = j ! * ((j + 1) * (DF n (j + 1)).card) * (n - 1 - (j + 1)) ! := by ring
      _ = j ! * (n * (n - j - 1) * (DF n j).card) * (n - 1 - (j + 1)) ! := by rw [hrec]
      _ = n * (j ! * (DF n j).card * ((n - 1 - j) * (n - 1 - (j + 1)) !)) := by rw [hsub2]; ring
      _ = n * (j ! * (DF n j).card * (n - 1 - j) !) := by
          rw [hsub, Nat.factorial_succ]
      _ = n * (n ^ j * (n - 1) !) := by rw [ih']
      _ = n ^ j * n * (n - 1) ! := by ring

lemma card_DF_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (DF n (n - k)).card * n = n ^ (n - k) * k * n.choose k := by
  have hlt : n - k < n := by omega
  have h1 := card_DF_mul_factorial hlt
  have hsub : n - 1 - (n - k) = k - 1 := by omega
  rw [hsub] at h1
  have hchoose := Nat.choose_mul_factorial_mul_factorial hkn
  have hk_fac : k ! = k * (k - 1) ! := by
    cases k with
    | zero => omega
    | succ k' => exact Nat.factorial_succ k'
  have hn_fac : n ! = n * (n - 1) ! := by
    cases n with
    | zero => omega
    | succ n' => exact Nat.factorial_succ n'
  have hpos : 0 < (k - 1) ! * (n - k) ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (DF n (n - k)).card * n * ((k - 1) ! * (n - k) !)
      = n * ((n - k) ! * (DF n (n - k)).card * (k - 1) !) := by ring
    _ = n * (n ^ (n - k) * (n - 1) !) := by rw [h1]
    _ = n ^ (n - k) * (n * (n - 1) !) := by ring
    _ = n ^ (n - k) * n ! := by rw [← hn_fac]
    _ = n ^ (n - k) * (n.choose k * k ! * (n - k) !) := by rw [← hchoose]
    _ = n ^ (n - k) * (n.choose k * (k * (k - 1) !) * (n - k) !) := by rw [hk_fac]
    _ = n ^ (n - k) * k * n.choose k * ((k - 1) ! * (n - k) !) := by ring

lemma card_DF_real {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((DF n (n - k)).card : ℝ) = (n : ℝ) ^ (n - k) * (k : ℝ) * (n.choose k : ℝ) / (n : ℝ) := by
  have hn_pos : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  rw [eq_div_iff hn_pos]
  exact_mod_cast card_DF_eq hk1 hkn

def dfGraph {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p) : SimpleGraph (Fin n) where
  Adj u v := p u = some v ∨ p v = some u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    have hpu : p u = some u := Or.elim h id id
    have hcyc : ∀ t, iterateParent p t u = some u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [iterateParent, ih, Option.bind_some, hpu]
    obtain ⟨t, _, ht⟩ := hp u
    rw [hcyc t] at ht
    simp at ht⟩

lemma dfGraph_no_two_cycle {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    {u v : Fin n} (h1 : p u = some v) (h2 : p v = some u) : False := by
  have hcyc : ∀ m, iterateParent p (2 * m) u = some u := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [this, iterateParent, iterateParent, ih, Option.bind_some, h1, Option.bind_some, h2]
  obtain ⟨t, _, ht⟩ := hp u
  have hnone : iterateParent p (2 * t) u = none := by
    have : 2 * t = t + t := by ring
    rw [this, iterateParent_add, ht]
    rfl
  rw [hcyc t] at hnone
  simp at hnone

lemma card_edgeFinset_dfGraph {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p) :
    (dfGraph p hp).edgeFinset.card = (Finset.univ.filter fun v : Fin n => (p v).isSome).card := by
  refine (Finset.card_bij (fun v hv => s(v, (p v).get (Finset.mem_filter.mp hv).2)) ?_ ?_ ?_).symm
  · intro v hv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl (Option.some_get (Finset.mem_filter.mp hv).2).symm
  · intro v₁ hv₁ v₂ hv₂ heq
    have hs1 : p v₁ = some ((p v₁).get (Finset.mem_filter.mp hv₁).2) :=
      (Option.some_get _).symm
    have hs2 : p v₂ = some ((p v₂).get (Finset.mem_filter.mp hv₂).2) :=
      (Option.some_get _).symm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      rw [h2] at hs1
      rw [← h1] at hs2
      exact dfGraph_no_two_cycle hp hs1 hs2
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with hpu | hpv
      · refine ⟨u, by simp [hpu], ?_⟩
        simp [hpu]
      · refine ⟨v, by simp [hpv], ?_⟩
        simp [hpv, Sym2.eq_swap]

lemma dfGraph_reachable_dfRoot {n : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    (v : Fin n) : (dfGraph p hp).Reachable v (dfRoot p hp v) := by
  have ht := (dfDepth_spec p hp v).1
  have hstep : ∀ (t : ℕ) (u w : Fin n), iterateParent p t u = some w →
      (dfGraph p hp).Reachable u w := by
    intro t
    induction t with
    | zero =>
      intro u w h
      simp [iterateParent] at h
      subst h
      exact Reachable.refl u
    | succ t ih =>
      intro u w h
      rw [iterateParent] at h
      cases h0 : iterateParent p t u with
      | none => rw [h0] at h; simp at h
      | some z =>
        rw [h0, Option.bind_some] at h
        have hadj : (dfGraph p hp).Adj z w := Or.inl h
        exact (ih u z h0).trans hadj.reachable
  exact hstep (dfDepth p hp v) v (dfRoot p hp v) ht

lemma exists_dfWalk_isPath {n : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    (v : Fin n) :
    ∃ q : (dfGraph p hp).Walk v (dfRoot p hp v), q.IsPath ∧
      (∀ w ∈ q.support, dfDepth p hp w ≤ dfDepth p hp v) ∧
      (∀ u, p v = some u → q.snd = u) := by
  have hmain : ∀ (d : ℕ) (v : Fin n), dfDepth p hp v = d →
      ∃ q : (dfGraph p hp).Walk v (dfRoot p hp v), q.IsPath ∧
        (∀ w ∈ q.support, dfDepth p hp w ≤ d) ∧
        (∀ u, p v = some u → q.snd = u) := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hnone : p v = none := (dfDepth_eq_zero_iff p hp v).mp hv
      have hr : dfRoot p hp v = v := dfRoot_of_none p hp hnone
      refine ⟨Walk.nil.copy rfl hr.symm, by simp, ?_, fun u hu => by rw [hnone] at hu; simp at hu⟩
      intro w hw
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact hv.le
    | succ d ih =>
      intro v hv
      have hne : p v ≠ none := by
        intro h; have := (dfDepth_eq_zero_iff p hp v).mpr h; omega
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
      have hdu : dfDepth p hp u = d := by
        have := dfDepth_of_some p hp hu; omega
      obtain ⟨q, hq_path, hq_dep, _⟩ := ih u hdu
      have hroot : dfRoot p hp v = dfRoot p hp u := dfRoot_of_some p hp hu
      have hadj : (dfGraph p hp).Adj v u := Or.inl hu
      have hv_notmem : v ∉ q.support := by
        intro hmem
        have := hq_dep v hmem
        omega
      refine ⟨(Walk.cons hadj q).copy rfl hroot.symm, ?_, ?_, ?_⟩
      · rw [Walk.isPath_copy]
        exact (Walk.cons_isPath_iff hadj q).2 ⟨hq_path, hv_notmem⟩
      · intro w hw
        rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hv.le
        · exact Nat.le_succ_of_le (hq_dep w hw)
      · intro u' hu'
        have huu : u' = u := Option.some.inj (hu'.symm.trans hu)
        subst huu
        simp
  exact hmain (dfDepth p hp v) v rfl

def Trees (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter SimpleGraph.IsTree

lemma card_trees {n : ℕ} (hn : 2 ≤ n) : (Trees n).card = n ^ (n - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hDF := card_DF_eq (n := n) (k := 1) le_rfl hn1
  simp only [Nat.choose_one_right, mul_one] at hDF
  have hDF' : (DF n (n - 1)).card = n ^ (n - 1) := Nat.eq_of_mul_eq_mul_right (by omega) hDF
  have huniq_of_DF : ∀ {p : Fin n → Option (Fin n)} (hp : p ∈ DF n (n - 1))
      {r0 v : Fin n}, p r0 = none → p v = none → v = r0 := by
    intro p hp r0 v hr0 hv
    simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let roots := Finset.univ.filter fun w : Fin n => p w = none
    have hrc : roots.card = 1 := by
      have hdisj : Disjoint roots (Finset.univ.filter fun w : Fin n => (p w).isSome) := by
        rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; simp at h2
      have hunion : roots ∪ (Finset.univ.filter fun w : Fin n => (p w).isSome) = Finset.univ := by
        ext w; simp [roots]; cases p w <;> simp
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hp.1] at hsum
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hrc
    have hv' : v ∈ roots := by simp [roots, hv]
    have hr' : r0 ∈ roots := by simp [roots, hr0]
    rw [ha, Finset.mem_singleton] at hv' hr'
    rw [hv', hr']
  have htree_of_DF : ∀ {p : Fin n → Option (Fin n)} (hp : p ∈ DF n (n - 1))
      (hacyc : isAcyclicParent p), (dfGraph p hacyc).IsTree := by
    intro p hp hacyc
    rw [SimpleGraph.isTree_iff_connected_and_card]
    let r0 := dfRoot p hacyc ⟨0, by omega⟩
    have hr0 : p r0 = none := dfRoot_eq_none p hacyc _
    refine ⟨Connected.mk fun u v => ?_, ?_⟩
    · have hu := dfGraph_reachable_dfRoot hacyc u
      have hv := dfGraph_reachable_dfRoot hacyc v
      rw [huniq_of_DF hp hr0 (dfRoot_eq_none p hacyc u)] at hu
      rw [huniq_of_DF hp hr0 (dfRoot_eq_none p hacyc v)] at hv
      exact hu.trans hv.symm
    · have hc := (Finset.mem_filter.mp hp).2.1
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, card_edgeFinset_dfGraph,
        hc, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  have hbij : (DF n (n - 1)).card = (Trees n ×ˢ (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij
      (fun p hp =>
        have hacyc : isAcyclicParent p := (Finset.mem_filter.mp hp).2.2
        (dfGraph p hacyc, dfRoot p hacyc ⟨0, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Trees, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact htree_of_DF hp (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hG, hr⟩
      have ha₁ : isAcyclicParent p₁ := (Finset.mem_filter.mp hp₁).2.2
      have ha₂ : isAcyclicParent p₂ := (Finset.mem_filter.mp hp₂).2.2
      let r0 := dfRoot p₁ ha₁ ⟨0, by omega⟩
      have hr₁ : p₁ r0 = none := dfRoot_eq_none p₁ ha₁ _
      have hr₂ : p₂ r0 = none := by dsimp [r0]; rw [hr]; exact dfRoot_eq_none p₂ ha₂ _
      have hT : (dfGraph p₁ ha₁).IsTree := htree_of_DF hp₁ ha₁
      funext v
      by_cases hv : v = r0
      · subst hv; rw [hr₁, hr₂]
      · have hv₁ : p₁ v ≠ none := fun h => hv (huniq_of_DF hp₁ hr₁ h)
        have hv₂ : p₂ v ≠ none := fun h => hv (huniq_of_DF hp₂ hr₂ h)
        obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp hv₁
        obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hv₂
        obtain ⟨q₁, hq₁_path, _, hq₁_snd⟩ := exists_dfWalk_isPath p₁ ha₁ v
        obtain ⟨q₂, hq₂_path, _, hq₂_snd⟩ := exists_dfWalk_isPath p₂ ha₂ v
        have hroot₁ : dfRoot p₁ ha₁ v = r0 := huniq_of_DF hp₁ hr₁ (dfRoot_eq_none p₁ ha₁ v)
        have hroot₂ : dfRoot p₂ ha₂ v = r0 := huniq_of_DF hp₂ hr₂ (dfRoot_eq_none p₂ ha₂ v)
        let q₁' : (dfGraph p₁ ha₁).Walk v r0 := q₁.copy rfl hroot₁
        let q₂' : (dfGraph p₁ ha₁).Walk v r0 := (q₂.copy rfl hroot₂).transfer (dfGraph p₁ ha₁)
          (by intro e he; rw [hG]; exact Walk.edges_subset_edgeSet _ he)
        have hq₁'_path : q₁'.IsPath := by simpa [q₁'] using hq₁_path
        have hq₂'_path : q₂'.IsPath := by
          have : (q₂.copy rfl hroot₂).IsPath := by simpa using hq₂_path
          exact this.transfer _
        have hqeq : q₁' = q₂' := (hT.existsUnique_path v r0).unique hq₁'_path hq₂'_path
        have hsnd : q₁'.snd = q₂'.snd := congrArg Walk.snd hqeq
        have hs1 : q₁'.snd = u₁ := by simpa [q₁'] using hq₁_snd u₁ hu₁
        have hs2 : q₂'.snd = u₂ := by
          have : q₂'.snd = (q₂.copy rfl hroot₂).snd := walk_snd_transfer _ _
          rw [this]
          simpa using hq₂_snd u₂ hu₂
        rw [hu₁, hu₂, ← hs1, ← hs2, hsnd]
    · rintro ⟨T, r0⟩ hTr
      simp only [Finset.mem_product, Trees, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hTr
      let pathTo : ∀ v : Fin n, T.Walk v r0 := fun v => (hTr.existsUnique_path v r0).choose
      have hpathTo : ∀ v : Fin n, (pathTo v).IsPath := fun v =>
        (hTr.existsUnique_path v r0).choose_spec.1
      let p : Fin n → Option (Fin n) := fun v =>
        if v = r0 then none else some (pathTo v).snd
      have hp_step : ∀ v : Fin n, v ≠ r0 →
          p v = some (pathTo v).snd ∧ T.Adj v (pathTo v).snd ∧
          (pathTo (pathTo v).snd).length + 1 = (pathTo v).length := by
        intro v hv
        have hnotnil : ¬ (pathTo v).Nil := Walk.not_nil_of_ne hv
        have htail_path : (pathTo v).tail.IsPath := (hpathTo v).tail
        have htail_eq : pathTo (pathTo v).snd = (pathTo v).tail :=
          (hTr.existsUnique_path _ r0).unique (hpathTo _) htail_path
        refine ⟨by simp [p, hv], (pathTo v).adj_snd hnotnil, ?_⟩
        rw [htail_eq, Walk.length_tail_add_one hnotnil]
      have hacyc : isAcyclicParent p := by
        apply isAcyclicParent_of_forall_exists
        have hlen : ∀ (L : ℕ) (v : Fin n), (pathTo v).length = L →
            ∃ t, iterateParent p t v = none := by
          intro L
          induction L with
          | zero =>
            intro v hv
            have hvr : v = r0 := Walk.eq_of_length_eq_zero hv
            refine ⟨1, ?_⟩
            simp [iterateParent, p, hvr]
          | succ L ih =>
            intro v hv
            have hne : v ≠ r0 := by
              intro h
              have hnil : pathTo r0 = Walk.nil :=
                (hTr.existsUnique_path r0 r0).unique (hpathTo r0) Walk.IsPath.nil
              rw [h, hnil] at hv; simp at hv
            obtain ⟨hpv, _, hlen'⟩ := hp_step v hne
            obtain ⟨t, ht⟩ := ih (pathTo v).snd (by omega)
            refine ⟨1 + t, ?_⟩
            rw [iterateParent_add]
            simpa [iterateParent, hpv] using ht
        intro v
        exact hlen (pathTo v).length v rfl
      have hcard : (Finset.univ.filter fun v : Fin n => (p v).isSome).card = n - 1 := by
        have hset : (Finset.univ.filter fun v : Fin n => (p v).isSome) = Finset.univ.erase r0 := by
          ext v; by_cases hv : v = r0 <;> simp [p, hv]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
      have hp_mem : p ∈ DF n (n - 1) := by
        simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcard, hacyc⟩
      refine ⟨p, hp_mem, ?_⟩
      simp only [Prod.mk.injEq]
      constructor
      · ext u v
        change (p u = some v ∨ p v = some u) ↔ T.Adj u v
        constructor
        · rintro (hpu | hpv)
          · have hu : u ≠ r0 := by intro h; rw [h] at hpu; simp [p] at hpu
            obtain ⟨hpu', hadj, _⟩ := hp_step u hu
            rw [hpu'] at hpu
            have hv : (pathTo u).snd = v := Option.some.inj hpu
            rw [← hv]
            exact hadj
          · have hv : v ≠ r0 := by intro h; rw [h] at hpv; simp [p] at hpv
            obtain ⟨hpv', hadj, _⟩ := hp_step v hv
            rw [hpv'] at hpv
            have hu : (pathTo v).snd = u := Option.some.inj hpv
            rw [← hu]
            exact hadj.symm
        · intro hadj
          by_cases hu : u ∈ (pathTo v).support
          · right
            have hv : v ≠ r0 := by
              intro h
              have hnil : pathTo r0 = Walk.nil :=
                (hTr.existsUnique_path r0 r0).unique (hpathTo r0) Walk.IsPath.nil
              rw [h, hnil] at hu; simp at hu; exact hadj.ne (hu.trans h.symm)
            have hsnd := hTr.isAcyclic.eq_snd_of_adj_start (hpathTo v) hadj.symm hu
            simp [p, hv, hsnd]
          · left
            have hv_mem : v ∈ (pathTo u).support := by
              have hcat : (Walk.cons hadj (pathTo v)).IsPath :=
                (Walk.cons_isPath_iff hadj (pathTo v)).2 ⟨hpathTo v, hu⟩
              have heq := (hTr.existsUnique_path u r0).unique (hpathTo u) hcat
              rw [heq]
              simp
            have hu_ne : u ≠ r0 := by
              intro h
              have hnil : pathTo r0 = Walk.nil :=
                (hTr.existsUnique_path r0 r0).unique (hpathTo r0) Walk.IsPath.nil
              rw [h, hnil] at hv_mem; simp at hv_mem; exact hadj.ne (h.trans hv_mem.symm)
            have hsnd := hTr.isAcyclic.eq_snd_of_adj_start (hpathTo u) hadj hv_mem
            simp [p, hu_ne, hsnd]
      · exact huniq_of_DF hp_mem (by simp [p]) (dfRoot_eq_none p hacyc _)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hDF'] at hbij
  have hpow : n ^ (n - 1) = n ^ (n - 2) * n := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  rw [hpow] at hbij
  exact Nat.eq_of_mul_eq_mul_right (by omega) hbij.symm

/-! ## Section 3: 2-Core, Forest, and Bridge Decomposition -/

def twoCore {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ S : Finset (Fin n), v ∈ S ∧ ∀ u ∈ S, 2 ≤ (S.filter (G.Adj u)).card

lemma twoCore_minDeg {n : ℕ} (G : SimpleGraph (Fin n)) {v : Fin n} (hv : v ∈ twoCore G) :
    2 ≤ ((twoCore G).filter (G.Adj v)).card := by
  classical
  simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨S, hvS, hS⟩ := hv
  have hsub : S ⊆ twoCore G := by
    intro w hw
    simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S, hw, hS⟩
  exact (hS v hvS).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

lemma twoCore_card_ge_three_of_nonempty {n : ℕ} (G : SimpleGraph (Fin n))
    (hne : (twoCore G).Nonempty) : 3 ≤ (twoCore G).card := by
  classical
  obtain ⟨v, hv⟩ := hne
  have hdeg := twoCore_minDeg G hv
  let N := (twoCore G).filter (G.Adj v)
  have hsub : insert v N ⊆ twoCore G := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hv
    · exact (Finset.mem_filter.mp hw).1
  have hv_notmem : v ∉ N := by
    intro h
    exact G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_notmem] at hcard
  dsimp only [N] at hcard
  omega

lemma cycle_support_subset_twoCore {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {p : G.Walk v v} (hp : p.IsCycle) : ∀ w ∈ p.support, w ∈ twoCore G := by
  classical
  let S : Finset (Fin n) := p.support.toFinset
  have hS : ∀ u ∈ S, 2 ≤ (S.filter (G.Adj u)).card := by
    intro u hu
    have hu_supp : u ∈ p.support := List.mem_toFinset.mp hu
    let q := p.rotate u hu_supp
    have hq : q.IsCycle := hp.rotate hu_supp
    have hnotnil : ¬ q.Nil := hq.not_nil
    have hadj1 : G.Adj u q.snd := q.adj_snd hnotnil
    have hadj2 : G.Adj u q.penultimate := (q.adj_penultimate hnotnil).symm
    have hne : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
    have hmem1 : q.snd ∈ S := by
      rw [List.mem_toFinset]
      have h1 : q.snd ∈ q.support := Walk.getVert_mem_support q 1
      exact (Walk.mem_support_rotate_iff p u hu_supp).mp h1
    have hmem2 : q.penultimate ∈ S := by
      rw [List.mem_toFinset]
      have h2 : q.penultimate ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
      exact (Walk.mem_support_rotate_iff p u hu_supp).mp h2
    have hpair : ({q.snd, q.penultimate} : Finset (Fin n)) ⊆ S.filter (G.Adj u) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hmem1, hadj1⟩
      · exact ⟨hmem2, hadj2⟩
    have h2 := Finset.card_le_card hpair
    rwa [Finset.card_pair hne] at h2
  intro w hw
  simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨S, List.mem_toFinset.mpr hw, hS⟩

lemma isBridge_of_not_both_mem_twoCore {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hadj : G.Adj x y) (hnot : ¬ (x ∈ twoCore G ∧ y ∈ twoCore G)) : G.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hadj)]
  intro v p hp hmem
  have hx : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p hmem
  have hy : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p hmem
  exact hnot ⟨cycle_support_subset_twoCore hp x hx, cycle_support_subset_twoCore hp y hy⟩

def coreForest {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ twoCore G ∧ v ∈ twoCore G)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨hv, hu⟩ => h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

lemma coreForest_le {n : ℕ} (G : SimpleGraph (Fin n)) : coreForest G ≤ G :=
  fun _ _ h => h.1

lemma coreForest_isAcyclic {n : ℕ} (G : SimpleGraph (Fin n)) : (coreForest G).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  exact (isBridge_of_not_both_mem_twoCore huv.1 huv.2).anti (coreForest_le G)

lemma coreForest_not_reachable_of_mem_twoCore {n : ℕ} (G : SimpleGraph (Fin n))
    {a b : Fin n} (ha : a ∈ twoCore G) (hb : b ∈ twoCore G) (hab : a ≠ b) :
    ¬ (coreForest G).Reachable a b := by
  intro hreach
  obtain ⟨q, hq_path⟩ := hreach.exists_isPath
  let S : Finset (Fin n) := twoCore G ∪ q.support.toFinset
  have hS : ∀ w ∈ S, 2 ≤ (S.filter (G.Adj w)).card := by
    intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hwK | hwq
    · exact (twoCore_minDeg G hwK).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    · by_cases hwK : w ∈ twoCore G
      · exact (twoCore_minDeg G hwK).trans
          (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
      · have hw_supp : w ∈ q.support := List.mem_toFinset.mp hwq
        have hwa : w ≠ a := fun h => hwK (h ▸ ha)
        have hwb : w ≠ b := fun h => hwK (h ▸ hb)
        let qL := q.takeUntil w hw_supp
        let qR := q.dropUntil w hw_supp
        have hspec : qL.append qR = q := Walk.take_spec q hw_supp
        have hL_notnil : ¬ qL.Nil := Walk.not_nil_of_ne hwa.symm
        have hR_notnil : ¬ qR.Nil := Walk.not_nil_of_ne hwb
        let u₁ := qL.penultimate
        let u₂ := qR.snd
        have hadj1 : G.Adj w u₁ := (coreForest_le G) (qL.adj_penultimate hL_notnil).symm
        have hadj2 : G.Adj w u₂ := (coreForest_le G) (qR.adj_snd hR_notnil)
        have hu1_in : u₁ ∈ qL.support := Walk.getVert_mem_support qL (qL.length - 1)
        have hu2_in : u₂ ∈ qR.support.tail := qR.snd_mem_tail_support hR_notnil
        have hu1_mem : u₁ ∈ S := by
          rw [Finset.mem_union]; right; rw [List.mem_toFinset, ← hspec, Walk.support_append]
          exact List.mem_append_left _ hu1_in
        have hu2_mem : u₂ ∈ S := by
          rw [Finset.mem_union]; right; rw [List.mem_toFinset, ← hspec, Walk.support_append]
          exact List.mem_append_right _ hu2_in
        have hne : u₁ ≠ u₂ := by
          have hnodup : (qL.support ++ qR.support.tail).Nodup := by
            rw [← Walk.support_append, hspec]; exact hq_path.support_nodup
          exact (List.nodup_append.mp hnodup).2.2 u₁ hu1_in u₂ hu2_in
        have hpair : ({u₁, u₂} : Finset (Fin n)) ⊆ S.filter (G.Adj w) := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_filter]
          rcases hx with rfl | rfl
          · exact ⟨hu1_mem, hadj1⟩
          · exact ⟨hu2_mem, hadj2⟩
        have h2 := Finset.card_le_card hpair
        rwa [Finset.card_pair hne] at h2
  have hnotnil : ¬ q.Nil := Walk.not_nil_of_ne hab
  have hsnd_mem : q.snd ∈ twoCore G := by
    simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨S, ?_, hS⟩
    rw [Finset.mem_union]; right; rw [List.mem_toFinset]
    exact Walk.getVert_mem_support q 1
  have hadj : (coreForest G).Adj a q.snd := q.adj_snd hnotnil
  exact hadj.2 ⟨ha, hsnd_mem⟩

lemma twoCore_nonempty_of_connected_ge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hm : n ≤ G.edgeFinset.card) : (twoCore G).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have heq : coreForest G = G := by
    ext u v
    change (G.Adj u v ∧ ¬ (u ∈ twoCore G ∧ v ∈ twoCore G)) ↔ G.Adj u v
    simp [hempty]
  have htree : G.IsTree := ⟨hconn, heq ▸ coreForest_isAcyclic G⟩
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  omega

lemma existsUnique_twoCore_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hne : (twoCore G).Nonempty) (v : Fin n) :
    ∃! r : Fin n, r ∈ twoCore G ∧ (coreForest G).Reachable v r := by
  obtain ⟨r0, hr0⟩ := hne
  have hwalk : ∀ {a b : Fin n}, G.Walk a b → b ∈ twoCore G →
      ∃ r : Fin n, r ∈ twoCore G ∧ (coreForest G).Reachable a r := by
    intro a b q
    induction q with
    | nil => intro hb; exact ⟨_, hb, Reachable.refl _⟩
    | @cons u w _ hadj _ ih =>
      intro hb
      by_cases hu : u ∈ twoCore G
      · exact ⟨u, hu, Reachable.refl u⟩
      · obtain ⟨r, hr, hwr⟩ := ih hb
        have hcf : (coreForest G).Adj u w := ⟨hadj, fun h => hu h.1⟩
        exact ⟨r, hr, hcf.reachable.trans hwr⟩
  obtain ⟨q⟩ := hconn v r0
  obtain ⟨r, hr, hvr⟩ := hwalk q hr0
  refine ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', hvr'⟩ => ?_⟩
  by_contra hne'
  exact coreForest_not_reachable_of_mem_twoCore G hr' hr hne' (hvr'.symm.trans hvr)

def coreParent {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hne : (twoCore G).Nonempty) : Fin n → Option (Fin n) := by
  classical
  exact fun v =>
    if v ∈ twoCore G then none
    else
      let r := (existsUnique_twoCore_reachable hconn hne v).choose
      let hreach := (existsUnique_twoCore_reachable hconn hne v).choose_spec.1.2
      some hreach.exists_isPath.choose.snd

lemma coreParent_spec {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hne : (twoCore G).Nonempty) :
    let p := coreParent G hconn hne
    (∃ hp : isAcyclicParent p, dfGraph p hp = coreForest G) ∧
    p ∈ DF n (n - (twoCore G).card) := by
  classical
  let p := coreParent G hconn hne
  let rootOf : Fin n → Fin n := fun v => (existsUnique_twoCore_reachable hconn hne v).choose
  have hroot_mem : ∀ v, rootOf v ∈ twoCore G := fun v =>
    (existsUnique_twoCore_reachable hconn hne v).choose_spec.1.1
  have hroot_reach : ∀ v, (coreForest G).Reachable v (rootOf v) := fun v =>
    (existsUnique_twoCore_reachable hconn hne v).choose_spec.1.2
  have hroot_uniq : ∀ v r, r ∈ twoCore G → (coreForest G).Reachable v r → r = rootOf v :=
    fun v r hr hvr => (existsUnique_twoCore_reachable hconn hne v).choose_spec.2 r ⟨hr, hvr⟩
  let pathOf : ∀ v, (coreForest G).Walk v (rootOf v) := fun v =>
    (hroot_reach v).exists_isPath.choose
  have hpath_isPath : ∀ v, (pathOf v).IsPath := fun v =>
    (hroot_reach v).exists_isPath.choose_spec
  have hpath_uniq : ∀ v (q : (coreForest G).Walk v (rootOf v)), q.IsPath → q = pathOf v := by
    intro v q hq
    exact Subtype.ext_iff.mp <|
      ((coreForest_isAcyclic G).subsingleton_path v (rootOf v)).elim ⟨q, hq⟩ ⟨pathOf v, hpath_isPath v⟩
  have hp_eq : ∀ v, p v = if v ∈ twoCore G then none else some (pathOf v).snd := fun _ => rfl
  have hp_step : ∀ v, v ∉ twoCore G →
      p v = some (pathOf v).snd ∧ (coreForest G).Adj v (pathOf v).snd ∧
      rootOf (pathOf v).snd = rootOf v ∧
      (pathOf (pathOf v).snd).length + 1 = (pathOf v).length := by
    intro v hv
    have hvr : v ≠ rootOf v := fun h => hv (h ▸ hroot_mem v)
    have hnotnil : ¬ (pathOf v).Nil := Walk.not_nil_of_ne hvr
    have hadj : (coreForest G).Adj v (pathOf v).snd := (pathOf v).adj_snd hnotnil
    have hroot_eq : rootOf (pathOf v).snd = rootOf v :=
      (hroot_uniq (pathOf v).snd (rootOf v) (hroot_mem v) (hadj.symm.reachable.trans (hroot_reach v))).symm
    let qtail : (coreForest G).Walk (pathOf v).snd (rootOf (pathOf v).snd) :=
      (pathOf v).tail.copy rfl hroot_eq.symm
    have hqtail_path : qtail.IsPath := by simpa [qtail] using (hpath_isPath v).tail
    have hqeq : qtail = pathOf (pathOf v).snd := hpath_uniq _ qtail hqtail_path
    refine ⟨by simp [hp_eq, hv], hadj, hroot_eq, ?_⟩
    rw [← hqeq]
    simp only [qtail, Walk.length_copy]
    exact Walk.length_tail_add_one hnotnil
  have hacyc : isAcyclicParent p := by
    apply isAcyclicParent_of_forall_exists
    have hlen : ∀ (L : ℕ) (v : Fin n), (pathOf v).length = L →
        ∃ t, iterateParent p t v = none := by
      intro L
      induction L with
      | zero =>
        intro v hv
        have hvr : v = rootOf v := Walk.eq_of_length_eq_zero hv
        have hvK : v ∈ twoCore G := hvr ▸ hroot_mem v
        exact ⟨1, by simp [iterateParent, hp_eq, hvK]⟩
      | succ L ih =>
        intro v hv
        have hv_notK : v ∉ twoCore G := by
          intro hvK
          have hreq : v = rootOf v := hroot_uniq v v hvK (Reachable.refl v)
          have hnil : (Walk.nil.copy rfl hreq : (coreForest G).Walk v (rootOf v)) = pathOf v :=
            hpath_uniq v _ (by simp)
          rw [← hnil] at hv
          simp at hv
        obtain ⟨hpv, _, _, hlen'⟩ := hp_step v hv_notK
        obtain ⟨t, ht⟩ := ih (pathOf v).snd (by omega)
        refine ⟨1 + t, ?_⟩
        rw [iterateParent_add]
        simpa [iterateParent, hpv] using ht
    intro v
    exact hlen (pathOf v).length v rfl
  have hgraph : dfGraph p hacyc = coreForest G := by
    ext u v
    change (p u = some v ∨ p v = some u) ↔ (coreForest G).Adj u v
    constructor
    · rintro (hpu | hpv)
      · have hu : u ∉ twoCore G := by intro h; simp [hp_eq, h] at hpu
        obtain ⟨hpu', hadj, _, _⟩ := hp_step u hu
        rw [hpu'] at hpu
        rw [← Option.some.inj hpu]
        exact hadj
      · have hv : v ∉ twoCore G := by intro h; simp [hp_eq, h] at hpv
        obtain ⟨hpv', hadj, _, _⟩ := hp_step v hv
        rw [hpv'] at hpv
        rw [← Option.some.inj hpv]
        exact hadj.symm
    · intro hadj
      have hroot_eq : rootOf u = rootOf v :=
        (hroot_uniq u (rootOf v) (hroot_mem v) (hadj.reachable.trans (hroot_reach v))).symm
      let qv : (coreForest G).Walk v (rootOf u) := (pathOf v).copy rfl hroot_eq.symm
      have hqv_path : qv.IsPath := by simpa [qv] using hpath_isPath v
      by_cases hu : u ∈ qv.support
      · right
        have hv : v ∉ twoCore G := by
          intro hvK
          have hreq : v = rootOf u := hroot_uniq u v hvK hadj.reachable
          have hnil : (Walk.nil.copy rfl hreq : (coreForest G).Walk v (rootOf u)) = qv := by
            have := Subtype.ext_iff.mp <|
              ((coreForest_isAcyclic G).subsingleton_path v (rootOf u)).elim
                ⟨Walk.nil.copy rfl hreq, by simp⟩ ⟨qv, hqv_path⟩
            exact this
          rw [← hnil] at hu
          simp at hu
          exact hadj.ne hu
        have hsnd := (coreForest_isAcyclic G).eq_snd_of_adj_start hqv_path hadj.symm hu
        have hsnd' : u = (pathOf v).snd := by simpa [qv] using hsnd
        simp [hp_eq, hv, hsnd']
      · left
        have hv_mem : v ∈ (pathOf u).support := by
          have hcat : (Walk.cons hadj qv).IsPath :=
            (Walk.cons_isPath_iff hadj qv).2 ⟨hqv_path, hu⟩
          have heq := hpath_uniq u (Walk.cons hadj qv) hcat
          rw [← heq]
          simp
        have hu_notK : u ∉ twoCore G := by
          intro huK
          have hreq : u = rootOf u := hroot_uniq u u huK (Reachable.refl u)
          have hnil : (Walk.nil.copy rfl hreq : (coreForest G).Walk u (rootOf u)) = pathOf u :=
            hpath_uniq u _ (by simp)
          rw [← hnil] at hv_mem
          simp at hv_mem
          exact hadj.ne hv_mem.symm
        have hsnd := (coreForest_isAcyclic G).eq_snd_of_adj_start (hpath_isPath u) hadj hv_mem
        simp [hp_eq, hu_notK, hsnd]
  have hcard : (Finset.univ.filter fun v : Fin n => (p v).isSome).card = n - (twoCore G).card := by
    have hset : (Finset.univ.filter fun v : Fin n => (p v).isSome) = Finset.univ \ twoCore G := by
      ext v; by_cases hv : v ∈ twoCore G <;> simp [hp_eq, hv]
    rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨hacyc, hgraph⟩, ?_⟩
  simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hcard, hacyc⟩

lemma card_coreForest_edges {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hne : (twoCore G).Nonempty) :
    (coreForest G).edgeFinset.card = n - (twoCore G).card := by
  obtain ⟨⟨hp, hgraph⟩, hmem⟩ := coreParent_spec G hconn hne
  have hc := (Finset.mem_filter.mp hmem).2.1
  rw [← hgraph, card_edgeFinset_dfGraph hp, hc]

lemma sub_twoCore_card_le_bridgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hne : (twoCore G).Nonempty) :
    n - (twoCore G).card ≤ OMA.S_mo_67673.bridgeCount G := by
  unfold OMA.S_mo_67673.bridgeCount
  rw [← card_coreForest_edges G hconn hne]
  refine Finset.card_le_card ?_
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he ⊢
    exact ⟨he.1, isBridge_of_not_both_mem_twoCore he.1 he.2⟩

def minDeg2Graphs (k m : ℕ) : Finset (SimpleGraph (Fin k)) :=
  Finset.univ.filter fun H => H.edgeFinset.card = m ∧ ∀ v : Fin k, 2 ≤ H.degree v

def connMinDeg2Graphs (k m : ℕ) : Finset (SimpleGraph (Fin k)) :=
  (minDeg2Graphs k m).filter SimpleGraph.Connected

def coreInduced {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : (twoCore G).card = k) :
    SimpleGraph (Fin k) :=
  G.comap ((twoCore G).orderEmbOfFin hk)

lemma coreInduced_mem_minDeg2 {n k : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hk1 : 1 ≤ k) (hk : (twoCore G).card = k) :
    coreInduced G hk ∈ minDeg2Graphs k (G.edgeFinset.card - (n - k)) := by
  have hne : (twoCore G).Nonempty := Finset.card_pos.mp (by omega)
  let emb : Fin k ↪o Fin n := (twoCore G).orderEmbOfFin hk
  simp only [minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard_core : (coreInduced G hk).edgeFinset.card + (n - k) = G.edgeFinset.card := by
    have hcf : (coreForest G).edgeFinset.card = n - k := by
      rw [← hk]; exact card_coreForest_edges G hconn hne
    rw [← hcf]
    let insideE : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ twoCore G
    have hdisj : Disjoint insideE (coreForest G).edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_filter] at he1
      rw [SimpleGraph.mem_edgeFinset] at he2
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he2
        exact he2.2 ⟨he1.2 u (by simp), he1.2 v (by simp)⟩
    have hunion : insideE ∪ (coreForest G).edgeFinset = G.edgeFinset := by
      ext e
      simp only [Finset.mem_union, insideE, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        change (G.Adj u v ∧ u ∈ twoCore G ∧ v ∈ twoCore G) ∨
          (G.Adj u v ∧ ¬ (u ∈ twoCore G ∧ v ∈ twoCore G)) ↔ G.Adj u v
        tauto
    have hbij : (coreInduced G hk).edgeFinset.card = insideE.card := by
      refine Finset.card_bij (fun e _ => Sym2.map emb e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ i j =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [insideE, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk,
            SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          exact ⟨he, Finset.orderEmbOfFin_mem (twoCore G) hk i,
            Finset.orderEmbOfFin_mem (twoCore G) hk j⟩
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective emb.injective h
      · intro e he
        simp only [insideE, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
          have hrange : Set.range emb = (twoCore G : Set (Fin n)) :=
            Finset.range_orderEmbOfFin (twoCore G) hk
          obtain ⟨i, hi⟩ : ∃ i, emb i = u := by
            have : u ∈ Set.range emb := by rw [hrange]; exact he.2.1
            exact this
          obtain ⟨j, hj⟩ : ∃ j, emb j = v := by
            have : v ∈ Set.range emb := by rw [hrange]; exact he.2.2
            exact this
          refine ⟨s(i, j), ?_, by simp [hi, hj]⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          show G.Adj (emb i) (emb j)
          rw [hi, hj]
          exact he.1
    rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨by omega, ?_⟩
  intro i
  have hdeg := twoCore_minDeg G (Finset.orderEmbOfFin_mem (twoCore G) hk i)
  have hbij_nbr : ((twoCore G).filter (G.Adj (emb i))).card = (coreInduced G hk).degree i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_).symm
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.orderEmbOfFin_mem (twoCore G) hk j, hj⟩
    · intro j₁ _ j₂ _ h
      exact emb.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hrange : Set.range emb = (twoCore G : Set (Fin n)) :=
        Finset.range_orderEmbOfFin (twoCore G) hk
      obtain ⟨j, hj⟩ : ∃ j, emb j = w := by rw [← Set.mem_range, hrange]; exact hw.1
      refine ⟨j, ?_, hj⟩
      rw [SimpleGraph.mem_neighborFinset]
      show G.Adj (emb i) (emb j)
      rw [hj]
      exact hw.2
  dsimp only [emb] at hbij_nbr
  omega

lemma card_connectedSample_twoCore_eq_le (c : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((OMA.S_mo_67673.connectedSample c n).filter fun G => (twoCore G).card = k).card ≤
      (DF n (n - k)).card * (minDeg2Graphs k (⌊c * n⌋₊ - (n - k))).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun G =>
      if h : G.Connected ∧ (twoCore G).card = k then
        (coreParent G h.1 (Finset.card_pos.mp (by omega)), coreInduced G h.2)
      else
        (fun _ => none, ⊥)) ?_ ?_
  · intro G hG
    simp only [Finset.mem_coe, Finset.mem_filter, OMA.S_mo_67673.connectedSample,
      OMA.S_mo_67673.sample, Finset.mem_univ, true_and] at hG
    rcases hG with ⟨⟨hE, hconn⟩, hk⟩
    have hcond : G.Connected ∧ (twoCore G).card = k := ⟨hconn, hk⟩
    simp only [hcond, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · have hne : (twoCore G).Nonempty := Finset.card_pos.mp (by omega)
      have hspec := (coreParent_spec G hconn hne).2
      convert hspec using 2
      omega
    · have := coreInduced_mem_minDeg2 G hconn hk1 hk
      rwa [hE] at this
  · intro G₁ hG₁ G₂ hG₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, OMA.S_mo_67673.connectedSample,
      OMA.S_mo_67673.sample, Finset.mem_univ, true_and] at hG₁ hG₂
    have hc₁ : G₁.Connected ∧ (twoCore G₁).card = k := ⟨hG₁.1.2, hG₁.2⟩
    have hc₂ : G₂.Connected ∧ (twoCore G₂).card = k := ⟨hG₂.1.2, hG₂.2⟩
    simp only [hc₁, hc₂, and_self, ↓reduceDIte, Prod.mk.injEq] at heq
    rcases heq with ⟨hp_eq, hind_eq⟩
    have hne₁ : (twoCore G₁).Nonempty := Finset.card_pos.mp (by omega)
    have hne₂ : (twoCore G₂).Nonempty := Finset.card_pos.mp (by omega)
    have hcore_eq : twoCore G₁ = twoCore G₂ := by
      ext v
      have hv1 : v ∈ twoCore G₁ ↔ coreParent G₁ hc₁.1 hne₁ v = none := by
        unfold coreParent; by_cases hv : v ∈ twoCore G₁ <;> simp [hv]
      have hv2 : v ∈ twoCore G₂ ↔ coreParent G₂ hc₂.1 hne₂ v = none := by
        unfold coreParent; by_cases hv : v ∈ twoCore G₂ <;> simp [hv]
      rw [hv1, hv2, hp_eq]
    obtain ⟨⟨ha₁, hcf₁⟩, _⟩ := coreParent_spec G₁ hc₁.1 hne₁
    obtain ⟨⟨ha₂, hcf₂⟩, _⟩ := coreParent_spec G₂ hc₂.1 hne₂
    have hcf_eq : coreForest G₁ = coreForest G₂ := by
      rw [← hcf₁, ← hcf₂]
      ext u v
      change (coreParent G₁ hc₁.1 hne₁ u = some v ∨ coreParent G₁ hc₁.1 hne₁ v = some u) ↔
        (coreParent G₂ hc₂.1 hne₂ u = some v ∨ coreParent G₂ hc₂.1 hne₂ v = some u)
      rw [hp_eq]
    ext u v
    by_cases hboth : u ∈ twoCore G₁ ∧ v ∈ twoCore G₁
    · have hboth2 : u ∈ twoCore G₂ ∧ v ∈ twoCore G₂ := hcore_eq ▸ hboth
      let e₁ := (twoCore G₁).orderEmbOfFin hc₁.2
      let e₂ := (twoCore G₂).orderEmbOfFin hc₂.2
      have he_eq : ∀ i, e₁ i = e₂ i := fun i => orderEmbOfFin_apply_eq hc₁.2 hc₂.2 hcore_eq i
      have hrange₁ : Set.range e₁ = (twoCore G₁ : Set (Fin n)) :=
        Finset.range_orderEmbOfFin (twoCore G₁) hc₁.2
      obtain ⟨i, hi⟩ : ∃ i, e₁ i = u := by rw [← Set.mem_range, hrange₁]; exact hboth.1
      obtain ⟨j, hj⟩ : ∃ j, e₁ j = v := by rw [← Set.mem_range, hrange₁]; exact hboth.2
      have hi₂ : e₂ i = u := (he_eq i).symm.trans hi
      have hj₂ : e₂ j = v := (he_eq j).symm.trans hj
      have h1 : G₁.Adj u v ↔ (coreInduced G₁ hc₁.2).Adj i j := by
        simp [coreInduced, e₁, hi, hj]
      have h2 : G₂.Adj u v ↔ (coreInduced G₂ hc₂.2).Adj i j := by
        simp [coreInduced, e₂, hi₂, hj₂]
      rw [h1, h2, hind_eq]
    · have hboth2 : ¬ (u ∈ twoCore G₂ ∧ v ∈ twoCore G₂) := hcore_eq ▸ hboth
      have h1 : G₁.Adj u v ↔ (coreForest G₁).Adj u v := by
        change G₁.Adj u v ↔ (G₁.Adj u v ∧ ¬ (u ∈ twoCore G₁ ∧ v ∈ twoCore G₁))
        tauto
      have h2 : G₂.Adj u v ↔ (coreForest G₂).Adj u v := by
        change G₂.Adj u v ↔ (G₂.Adj u v ∧ ¬ (u ∈ twoCore G₂ ∧ v ∈ twoCore G₂))
        tauto
      rw [h1, h2, hcf_eq]

/-! ### Reverse construction: (p ∈ DF n (n - k), H ∈ connMinDeg2Graphs k m') ↪ connectedSample -/

def dfRootSet {n : ℕ} (p : Fin n → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => p v = none

lemma card_dfRootSet {n k : ℕ} {p : Fin n → Option (Fin n)} (hp : p ∈ DF n (n - k)) (hkn : k ≤ n) :
    (dfRootSet p).card = k := by
  simp only [DF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hdisj : Disjoint (dfRootSet p) (Finset.univ.filter fun v : Fin n => (p v).isSome) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [dfRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    simp at h2
  have hunion : dfRootSet p ∪ (Finset.univ.filter fun v : Fin n => (p v).isSome) = Finset.univ := by
    ext v; simp [dfRootSet]; cases p v <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, hp.1] at hsum
  omega

def combineGraphs {n k : ℕ} (p : Fin n → Option (Fin n)) (hp : isAcyclicParent p)
    (hK : (dfRootSet p).card = k) (H : SimpleGraph (Fin k)) : SimpleGraph (Fin n) where
  Adj u v := (dfGraph p hp).Adj u v ∨
    ∃ i j : Fin k, (dfRootSet p).orderEmbOfFin hK i = u ∧
      (dfRootSet p).orderEmbOfFin hK j = v ∧ H.Adj i j
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨i, j, hi, hj, hadj⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨j, i, hj, hi, hadj.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h1 | ⟨i, j, hi, hj, hadj⟩
    · exact (dfGraph p hp).loopless.irrefl u h1
    · have hij : i = j := ((dfRootSet p).orderEmbOfFin hK).injective (hi.trans hj.symm)
      subst hij
      exact H.loopless.irrefl i hadj⟩

lemma twoCore_combineGraphs {n k : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    (hK : (dfRootSet p).card = k) {H : SimpleGraph (Fin k)} (hmin : ∀ i, 2 ≤ H.degree i) :
    twoCore (combineGraphs p hp hK H) = dfRootSet p := by
  let G := combineGraphs p hp hK H
  let emb := (dfRootSet p).orderEmbOfFin hK
  ext v
  constructor
  · intro hv
    simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨S, hvS, hS⟩ := hv
    by_contra hv_notK
    let T := S \ dfRootSet p
    have hTne : T.Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hv_notK⟩⟩
    obtain ⟨w, hwT, hwmax⟩ := T.exists_max_image (dfDepth p hp) hTne
    have hwS : w ∈ S := (Finset.mem_sdiff.mp hwT).1
    have hw_notK : w ∉ dfRootSet p := (Finset.mem_sdiff.mp hwT).2
    have hpw_ne : p w ≠ none := by simpa [dfRootSet] using hw_notK
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hpw_ne
    have hsub : S.filter (G.Adj w) ⊆ {u} := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_singleton]
      rcases hz.2 with (hpw | hpz) | ⟨i, j, hi, _, _⟩
      · rw [hu] at hpw; exact (Option.some.inj hpw).symm
      · exfalso
        have hz_notK : z ∉ dfRootSet p := by simp [dfRootSet, hpz]
        have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨hz.1, hz_notK⟩
        have hle := hwmax z hzT
        have hdep := dfDepth_of_some p hp hpz
        omega
      · exfalso
        exact hw_notK (hi ▸ Finset.orderEmbOfFin_mem (dfRootSet p) hK i)
    have h2 := hS w hwS
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h1
    dsimp only [G] at h1
    omega
  · intro hv
    simp only [twoCore, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨dfRootSet p, hv, ?_⟩
    intro u hu
    have hrange : Set.range emb = (dfRootSet p : Set (Fin n)) :=
      Finset.range_orderEmbOfFin (dfRootSet p) hK
    obtain ⟨i, hi⟩ : ∃ i, emb i = u := by rw [← Set.mem_range, hrange]; exact hu
    have hdeg : 2 ≤ (H.neighborFinset i).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin i
    have hinj : (H.neighborFinset i).card ≤ ((dfRootSet p).filter (G.Adj u)).card := by
      refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => emb.injective h)
      intro j hj
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.orderEmbOfFin_mem (dfRootSet p) hK j, Or.inr ⟨i, j, hi, rfl, hj⟩⟩
    dsimp only [G] at hinj
    omega

lemma combineGraphs_connected {n k : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    (hK : (dfRootSet p).card = k) {H : SimpleGraph (Fin k)} (hH : H.Connected) :
    (combineGraphs p hp hK H).Connected := by
  let G := combineGraphs p hp hK H
  let emb := (dfRootSet p).orderEmbOfFin hK
  have : Nonempty (Fin n) := ⟨emb hH.nonempty.some⟩
  have hle_df : dfGraph p hp ≤ G := fun _ _ h => Or.inl h
  have hreach_K : ∀ a b : Fin n, a ∈ dfRootSet p → b ∈ dfRootSet p → G.Reachable a b := by
    intro a b ha hb
    have hrange : Set.range emb = (dfRootSet p : Set (Fin n)) :=
      Finset.range_orderEmbOfFin (dfRootSet p) hK
    obtain ⟨i, hi⟩ : ∃ i, emb i = a := by rw [← Set.mem_range, hrange]; exact ha
    obtain ⟨j, hj⟩ : ∃ j, emb j = b := by rw [← Set.mem_range, hrange]; exact hb
    obtain ⟨q⟩ := hH i j
    let hhom : H →g G := ⟨emb, fun hadj => Or.inr ⟨_, _, rfl, rfl, hadj⟩⟩
    rw [← hi, ← hj]
    exact (q.map hhom).reachable
  refine Connected.mk fun u v => ?_
  have hu : G.Reachable u (dfRoot p hp u) := (dfGraph_reachable_dfRoot hp u).mono hle_df
  have hv : G.Reachable v (dfRoot p hp v) := (dfGraph_reachable_dfRoot hp v).mono hle_df
  have hru : dfRoot p hp u ∈ dfRootSet p := by simp [dfRootSet, dfRoot_eq_none]
  have hrv : dfRoot p hp v ∈ dfRootSet p := by simp [dfRootSet, dfRoot_eq_none]
  exact hu.trans ((hreach_K _ _ hru hrv).trans hv.symm)

lemma card_edgeFinset_combineGraphs {n k : ℕ} {p : Fin n → Option (Fin n)} (hp : isAcyclicParent p)
    (hK : (dfRootSet p).card = k) (hp_mem : p ∈ DF n (n - k)) (H : SimpleGraph (Fin k)) :
    (combineGraphs p hp hK H).edgeFinset.card = H.edgeFinset.card + (n - k) := by
  let G := combineGraphs p hp hK H
  let emb := (dfRootSet p).orderEmbOfFin hK
  let coreE : Finset (Sym2 (Fin n)) := H.edgeFinset.map ⟨Sym2.map emb, Sym2.map.injective emb.injective⟩
  have hdisj : Disjoint coreE (dfGraph p hp).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_map] at he1
    obtain ⟨e', _, rfl⟩ := he1
    rw [SimpleGraph.mem_edgeFinset] at he2
    induction e' using Sym2.ind with
    | _ i j =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, SimpleGraph.mem_edgeSet] at he2
      have hi : p (emb i) = none :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p) hK i)).2
      have hj : p (emb j) = none :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p) hK j)).2
      rcases he2 with h1 | h2
      · rw [hi] at h1; simp at h1
      · rw [hj] at h2; simp at h2
  have hunion : G.edgeFinset = coreE ∪ (dfGraph p hp).edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, coreE, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        rcases h with h1 | ⟨i, j, hi, hj, hadj⟩
        · exact Or.inr h1
        · left
          refine ⟨s(i, j), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeSet]; exact hadj
          · dsimp only [emb]; simp [hi, hj]
      · rintro (⟨e', he', heq⟩ | h2)
        · right
          induction e' using Sym2.ind with
          | _ i j =>
            rw [SimpleGraph.mem_edgeSet] at he'
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact ⟨i, j, hi, hj, he'⟩
            · exact ⟨j, i, hj, hi, he'.symm⟩
        · exact Or.inl h2
  have h1 : G.edgeFinset.card = coreE.card + (dfGraph p hp).edgeFinset.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h2 : coreE.card = H.edgeFinset.card := Finset.card_map _
  have h3 : (dfGraph p hp).edgeFinset.card = n - k := by
    rw [card_edgeFinset_dfGraph]
    exact (Finset.mem_filter.mp hp_mem).2.1
  dsimp only [G] at h1
  omega

lemma card_connectedSample_ge_of_connMinDeg2 (c : ℝ) {n k : ℕ} (hkn : k ≤ n)
    (hm : n - k ≤ ⌊c * n⌋₊) :
    (DF n (n - k)).card * (connMinDeg2Graphs k (⌊c * n⌋₊ - (n - k))).card ≤
      (OMA.S_mo_67673.connectedSample c n).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun x =>
      if h : x.1 ∈ DF n (n - k) then
        combineGraphs x.1 (Finset.mem_filter.mp h).2.2 (card_dfRootSet h hkn) x.2
      else ⊥) ?_ ?_
  · rintro ⟨p, H⟩ hx
    simp only [Finset.mem_coe, Finset.mem_product, connMinDeg2Graphs, minDeg2Graphs,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hp_df, ⟨hHE, _⟩, hHconn⟩
    simp only [hp_df, ↓reduceDIte, Finset.mem_coe, OMA.S_mo_67673.connectedSample,
      OMA.S_mo_67673.sample, Finset.mem_filter, Finset.mem_univ, true_and]
    have hacyc := (Finset.mem_filter.mp hp_df).2.2
    have hK := card_dfRootSet hp_df hkn
    refine ⟨?_, combineGraphs_connected hacyc hK hHconn⟩
    have hcard := card_edgeFinset_combineGraphs hacyc hK hp_df H
    have : H.edgeFinset.card + (n - k) = ⌊c * n⌋₊ := by omega
    convert hcard.trans this
  · rintro ⟨p₁, H₁⟩ hx₁ ⟨p₂, H₂⟩ hx₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, connMinDeg2Graphs, minDeg2Graphs,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨hp₁, ⟨_, hmin₁⟩, _⟩
    rcases hx₂ with ⟨hp₂, ⟨_, hmin₂⟩, _⟩
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    have ha₁ := (Finset.mem_filter.mp hp₁).2.2
    have ha₂ := (Finset.mem_filter.mp hp₂).2.2
    have hK₁ := card_dfRootSet hp₁ hkn
    have hK₂ := card_dfRootSet hp₂ hkn
    have hroots : dfRootSet p₁ = dfRootSet p₂ := by
      rw [← twoCore_combineGraphs ha₁ hK₁ hmin₁, ← twoCore_combineGraphs ha₂ hK₂ hmin₂, heq]
    let emb₁ := (dfRootSet p₁).orderEmbOfFin hK₁
    let emb₂ := (dfRootSet p₂).orderEmbOfFin hK₂
    have hemb : ∀ i, emb₁ i = emb₂ i := fun i => orderEmbOfFin_apply_eq hK₁ hK₂ hroots i
    have hH_eq : H₁ = H₂ := by
      ext i j
      have h1 : (combineGraphs p₁ ha₁ hK₁ H₁).Adj (emb₁ i) (emb₁ j) ↔ H₁.Adj i j := by
        constructor
        · rintro (hdf | ⟨i', j', hi', hj', hadj⟩)
          · exfalso
            have hi0 : p₁ (emb₁ i) = none :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p₁) hK₁ i)).2
            have hj0 : p₁ (emb₁ j) = none :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p₁) hK₁ j)).2
            rcases hdf with h | h <;> [rw [hi0] at h; rw [hj0] at h] <;> simp at h
          · rw [← emb₁.injective hi', ← emb₁.injective hj']
            exact hadj
        · intro hadj; exact Or.inr ⟨i, j, rfl, rfl, hadj⟩
      have h2 : (combineGraphs p₂ ha₂ hK₂ H₂).Adj (emb₂ i) (emb₂ j) ↔ H₂.Adj i j := by
        constructor
        · rintro (hdf | ⟨i', j', hi', hj', hadj⟩)
          · exfalso
            have hi0 : p₂ (emb₂ i) = none :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p₂) hK₂ i)).2
            have hj0 : p₂ (emb₂ j) = none :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dfRootSet p₂) hK₂ j)).2
            rcases hdf with h | h <;> [rw [hi0] at h; rw [hj0] at h] <;> simp at h
          · rw [← emb₂.injective hi', ← emb₂.injective hj']
            exact hadj
        · intro hadj; exact Or.inr ⟨i, j, rfl, rfl, hadj⟩
      rw [← h1, ← h2, hemb i, hemb j, heq]
    have hp_eq : p₁ = p₂ := by
      have hcf : ∀ {p : Fin n → Option (Fin n)} (ha : isAcyclicParent p)
          (hK : (dfRootSet p).card = k) {H : SimpleGraph (Fin k)} (hmin : ∀ i, 2 ≤ H.degree i),
          coreForest (combineGraphs p ha hK H) = dfGraph p ha := by
        intro p ha hK H hmin
        ext u v
        change ((combineGraphs p ha hK H).Adj u v ∧
          ¬ (u ∈ twoCore (combineGraphs p ha hK H) ∧ v ∈ twoCore (combineGraphs p ha hK H))) ↔
          (dfGraph p ha).Adj u v
        rw [twoCore_combineGraphs ha hK hmin]
        constructor
        · rintro ⟨hdf | ⟨i, j, hi, hj, _⟩, hnot⟩
          · exact hdf
          · exact (hnot ⟨hi ▸ Finset.orderEmbOfFin_mem (dfRootSet p) hK i,
              hj ▸ Finset.orderEmbOfFin_mem (dfRootSet p) hK j⟩).elim
        · intro hdf
          refine ⟨Or.inl hdf, fun ⟨hu, hv⟩ => ?_⟩
          simp only [dfRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          rcases hdf with h | h <;> [rw [hu] at h; rw [hv] at h] <;> simp at h
      have hdf_eq : dfGraph p₁ ha₁ = dfGraph p₂ ha₂ := by
        rw [← hcf ha₁ hK₁ hmin₁, ← hcf ha₂ hK₂ hmin₂, heq]
      have hG₁_acyc : (dfGraph p₁ ha₁).IsAcyclic := by
        rw [← hcf ha₁ hK₁ hmin₁]
        exact coreForest_isAcyclic _
      have hno_root_reach : ∀ r₁ r₂ : Fin n, r₁ ∈ dfRootSet p₁ → r₂ ∈ dfRootSet p₁ → r₁ ≠ r₂ →
          ¬ (dfGraph p₁ ha₁).Reachable r₁ r₂ := by
        intro r₁ r₂ hr₁ hr₂ hne
        rw [← hcf ha₁ hK₁ hmin₁]
        exact coreForest_not_reachable_of_mem_twoCore _
          ((twoCore_combineGraphs ha₁ hK₁ hmin₁).symm ▸ hr₁)
          ((twoCore_combineGraphs ha₁ hK₁ hmin₁).symm ▸ hr₂) hne
      funext v
      by_cases hv : v ∈ dfRootSet p₁
      · have hv1 : p₁ v = none := by simpa [dfRootSet] using hv
        have hv2 : p₂ v = none := by have := hroots ▸ hv; simpa [dfRootSet] using this
        rw [hv1, hv2]
      · have hv1 : p₁ v ≠ none := by simpa [dfRootSet] using hv
        have hv2 : p₂ v ≠ none := by have : v ∉ dfRootSet p₂ := hroots ▸ hv; simpa [dfRootSet] using this
        obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp hv1
        obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hv2
        obtain ⟨q₁, hq₁_path, _, hq₁_snd⟩ := exists_dfWalk_isPath p₁ ha₁ v
        obtain ⟨q₂, hq₂_path, _, hq₂_snd⟩ := exists_dfWalk_isPath p₂ ha₂ v
        have hroot_eq : dfRoot p₁ ha₁ v = dfRoot p₂ ha₂ v := by
          by_contra hne
          have hr1 : dfRoot p₁ ha₁ v ∈ dfRootSet p₁ := by simp [dfRootSet, dfRoot_eq_none]
          have hr2 : dfRoot p₂ ha₂ v ∈ dfRootSet p₁ := by
            rw [hroots]; simp [dfRootSet, dfRoot_eq_none]
          have hreach1 : (dfGraph p₁ ha₁).Reachable v (dfRoot p₁ ha₁ v) := dfGraph_reachable_dfRoot ha₁ v
          have hreach2 : (dfGraph p₁ ha₁).Reachable v (dfRoot p₂ ha₂ v) := by
            rw [hdf_eq]; exact dfGraph_reachable_dfRoot ha₂ v
          exact hno_root_reach _ _ hr1 hr2 hne (hreach1.symm.trans hreach2)
        let q₂' : (dfGraph p₁ ha₁).Walk v (dfRoot p₁ ha₁ v) :=
          (q₂.copy rfl hroot_eq.symm).transfer (dfGraph p₁ ha₁)
            (by intro e he; rw [hdf_eq]; exact Walk.edges_subset_edgeSet _ he)
        have hq₂'_path : q₂'.IsPath := by
          have : (q₂.copy rfl hroot_eq.symm).IsPath := by simpa using hq₂_path
          exact this.transfer _
        have hqeq : q₁ = q₂' := Subtype.ext_iff.mp <|
          (hG₁_acyc.subsingleton_path v (dfRoot p₁ ha₁ v)).elim ⟨q₁, hq₁_path⟩ ⟨q₂', hq₂'_path⟩
        have hsnd : q₁.snd = q₂'.snd := congrArg Walk.snd hqeq
        have hs1 : q₁.snd = u₁ := hq₁_snd u₁ hu₁
        have hs2 : q₂'.snd = u₂ := by
          have : q₂'.snd = (q₂.copy rfl hroot_eq.symm).snd := walk_snd_transfer _ _
          rw [this]
          simpa using hq₂_snd u₂ hu₂
        rw [hu₁, hu₂, ← hs1, ← hs2, hsnd]
    exact Prod.ext hp_eq hH_eq

/-! ## Section 4: Stub Pairings, Upper Bounds, Parts 1 & 2, and Analytic Rate Function -/

def Pairings (α : Type*) [Fintype α] [DecidableEq α] : Finset (α → α) :=
  Finset.univ.filter fun σ => (∀ a, σ (σ a) = a) ∧ (∀ a, σ a ≠ a)

lemma card_Pairings_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : (Pairings α).card = (Pairings β).card := by
  refine Finset.card_bij (fun σ _ b => e (σ (e.symm b))) ?_ ?_ ?_
  · intro σ hσ
    simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨fun b => by simp [hσ.1], fun b h => ?_⟩
    have h' : e (σ (e.symm b)) = e (e.symm b) := by simpa using h
    exact hσ.2 (e.symm b) (e.injective h')
  · intro σ₁ _ σ₂ _ heq
    funext a
    have := congrFun heq (e a)
    simp only [Equiv.symm_apply_apply] at this
    exact e.injective this
  · intro τ hτ
    simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨fun a => e.symm (τ (e a)), ?_, ?_⟩
    · simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a => by simp [hτ.1], fun a h => ?_⟩
      have h' : e.symm (τ (e a)) = e.symm (e a) := by simpa using h
      exact hτ.2 (e a) (e.symm.injective h')
    · funext b; simp

lemma card_Pairings_fin_two_mul (m : ℕ) : (Pairings (Fin (2 * m))).card = doubleFact m := by
  induction m with
  | zero =>
    have h : Pairings (Fin 0) = {Fin.elim0} := by
      ext σ
      simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => funext fun a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0⟩⟩
    rw [Nat.mul_zero, h, Finset.card_singleton, doubleFact_zero]
  | succ m ih =>
    let a0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let rest : Finset (Fin (2 * (m + 1))) := Finset.univ.erase a0
    have hpart : (Pairings (Fin (2 * (m + 1)))).card =
        ∑ b ∈ rest, ((Pairings (Fin (2 * (m + 1)))).filter fun σ => σ a0 = b).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter, rest, Finset.mem_erase, Finset.mem_univ,
          and_true]
        constructor
        · intro hσ
          have hσ' := hσ
          simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
          exact ⟨σ a0, hσ'.2 a0, hσ, rfl⟩
        · rintro ⟨_, _, hσ, _⟩; exact hσ
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hfiber : ∀ b ∈ rest,
        ((Pairings (Fin (2 * (m + 1)))).filter fun σ => σ a0 = b).card = doubleFact m := by
      intro b hb
      have hba : b ≠ a0 := (Finset.mem_erase.mp hb).1
      let Sub := {x : Fin (2 * (m + 1)) // x ≠ a0 ∧ x ≠ b}
      have hcard_sub : Fintype.card Sub = 2 * m := by
        have h1 : Fintype.card Sub = (Finset.univ.filter fun x : Fin (2 * (m + 1)) => x ≠ a0 ∧ x ≠ b).card :=
          Fintype.card_subtype _
        have h2 : (Finset.univ.filter fun x : Fin (2 * (m + 1)) => x ≠ a0 ∧ x ≠ b) =
            (Finset.univ.erase a0).erase b := by
          ext x; simp [and_comm]
        rw [h1, h2, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a0),
          Finset.card_univ, Fintype.card_fin]
        omega
      let eSub : Sub ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hcard_sub
      rw [← ih, ← card_Pairings_congr eSub]
      refine Finset.card_bij
        (fun σ hσ x =>
          have hσ' : ((∀ a, σ (σ a) = a) ∧ ∀ a, σ a ≠ a) ∧ σ a0 = b := by
            simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
          ⟨σ x.1,
            fun h1 => x.2.2 (by
              have h2 := congrArg σ h1
              rw [hσ'.1.1, hσ'.2] at h2
              exact h2),
            fun h1 => x.2.1 (by
              have h2 := congrArg σ h1
              rw [hσ'.1.1] at h2
              have h3 : σ b = a0 := by rw [← hσ'.2, hσ'.1.1]
              rw [h3] at h2
              exact h2)⟩) ?_ ?_ ?_
      · intro σ hσ
        simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨fun x => Subtype.ext (hσ.1.1 x.1), fun x hx => ?_⟩
        exact hσ.1.2 x.1 (congrArg Subtype.val hx)
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
        funext x
        by_cases hx1 : x = a0
        · subst hx1; rw [hσ₁.2, hσ₂.2]
        · by_cases hx2 : x = b
          · rw [hx2]
            have h1 : σ₁ b = a0 := by rw [← hσ₁.2, hσ₁.1.1]
            have h2 : σ₂ b = a0 := by rw [← hσ₂.2, hσ₂.1.1]
            rw [h1, h2]
          · exact congrArg Subtype.val (congrFun heq ⟨x, hx1, hx2⟩)
      · intro τ hτ
        simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        let σ : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) := fun x =>
          if h1 : x = a0 then b
          else if h2 : x = b then a0
          else (τ ⟨x, h1, h2⟩).1
        refine ⟨σ, ?_, ?_⟩
        · simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, by simp [σ]⟩
          · intro x
            by_cases h1 : x = a0
            · subst h1; simp [σ, hba]
            · by_cases h2 : x = b
              · subst h2; simp [σ]
              · have hτx := (τ ⟨x, h1, h2⟩).2
                simp [σ, h1, h2, hτx.1, hτx.2, hτ.1]
          · intro x
            by_cases h1 : x = a0
            · subst h1; simp [σ, hba]
            · by_cases h2 : x = b
              · subst h2; simp [σ, hba, hba.symm]
              · simp only [σ, h1, h2, ↓reduceDIte]
                intro heq
                exact hτ.2 ⟨x, h1, h2⟩ (Subtype.ext heq)
        · funext ⟨x, hx1, hx2⟩
          apply Subtype.ext
          simp [σ, hx1, hx2]
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hrest : rest.card = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hrest, doubleFact_succ]

lemma card_Pairings_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (h : Fintype.card α = 2 * m) : (Pairings α).card = doubleFact m := by
  rw [card_Pairings_congr (Fintype.equivFinOfCardEq h), card_Pairings_fin_two_mul]

abbrev Stub {k : ℕ} (d : Fin k → ℕ) := (v : Fin k) × Fin (d v)

lemma card_Stub {k : ℕ} (d : Fin k → ℕ) : Fintype.card (Stub d) = ∑ v : Fin k, d v := by
  simp [Stub]

def SimplePairings {k : ℕ} (d : Fin k → ℕ) : Finset (Stub d → Stub d) :=
  (Pairings (Stub d)).filter fun σ =>
    (∀ a, (σ a).1 ≠ a.1) ∧ (∀ a b, a.1 = b.1 → (σ a).1 = (σ b).1 → a = b)

def pairingGraph {k : ℕ} {d : Fin k → ℕ} (σ : Stub d → Stub d)
    (hinv : ∀ a, σ (σ a) = a) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ∃ (i : Fin (d u)) (j : Fin (d v)), σ ⟨u, i⟩ = ⟨v, j⟩
  symm := ⟨fun _ _ ⟨hne, i, j, h⟩ => ⟨hne.symm, j, i, by rw [← h, hinv]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pairingGraph_degree_of_simple {k : ℕ} {d : Fin k → ℕ} {σ : Stub d → Stub d}
    (hσ : σ ∈ SimplePairings d) (hinv : ∀ a, σ (σ a) = a) (v : Fin k) :
    (pairingGraph σ hinv).degree v = d v := by
  simp only [SimplePairings, Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : (Finset.univ : Finset (Fin (d v))).card = ((pairingGraph σ hinv).neighborFinset v).card := by
    refine Finset.card_bij (fun i _ => (σ ⟨v, i⟩).1) ?_ ?_ ?_
    · intro i _
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨(hσ.2.1 ⟨v, i⟩).symm, i, (σ ⟨v, i⟩).2, ?_⟩
      cases h : σ ⟨v, i⟩; rfl
    · intro i₁ _ i₂ _ heq
      have h := hσ.2.2 ⟨v, i₁⟩ ⟨v, i₂⟩ rfl heq
      exact eq_of_heq (Sigma.mk.inj h).2
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, i, j, hij⟩ := hw
      exact ⟨i, Finset.mem_univ i, by rw [hij]⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

lemma card_graphs_with_degSeq_mul_prod_fac {k : ℕ} (d : Fin k → ℕ)
    (P : SimpleGraph (Fin k) → Prop) :
    (Finset.univ.filter fun H : SimpleGraph (Fin k) => (∀ v, H.degree v = d v) ∧ P H).card *
      (∏ v : Fin k, (d v)!) =
    ((SimplePairings d).filter fun σ =>
      ∃ hinv : ∀ a, σ (σ a) = a, P (pairingGraph σ hinv)).card := by
  let GSet := Finset.univ.filter fun H : SimpleGraph (Fin k) => (∀ v, H.degree v = d v) ∧ P H
  let S := GSet.sigma fun H => (Finset.univ : Finset (∀ v : Fin k, Fin (d v) ≃ H.neighborFinset v))
  have hS : S.card = GSet.card * (∏ v : Fin k, (d v)!) := by
    rw [Finset.card_sigma]
    have hterm : ∀ H ∈ GSet,
        (Finset.univ : Finset (∀ v : Fin k, Fin (d v) ≃ H.neighborFinset v)).card =
          ∏ v : Fin k, (d v)! := by
      intro H hH
      have hdeg := (Finset.mem_filter.mp hH).2.1
      rw [Finset.card_univ, Fintype.card_pi]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hcard : Fintype.card (H.neighborFinset v) = d v := by
        rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
      let eN : H.neighborFinset v ≃ Fin (d v) := Fintype.equivFinOfCardEq hcard
      have hce : Fintype.card (Fin (d v) ≃ H.neighborFinset v) = Fintype.card (Equiv.Perm (Fin (d v))) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eN)
      rw [hce, Fintype.card_perm, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [← hS]
  refine Finset.card_bij
    (fun x _ a =>
      let w := (x.2 a.1 a.2).1
      have hw : a.1 ∈ x.1.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset]
        exact (SimpleGraph.mem_neighborFinset x.1 a.1 w).mp (x.2 a.1 a.2).2 |>.symm
      ⟨w, (x.2 w).symm ⟨a.1, hw⟩⟩) ?_ ?_ ?_
  · rintro ⟨H, nb⟩ hx
    simp only [S, Finset.mem_sigma, GSet, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx
    let σ : Stub d → Stub d := fun a =>
      let w := (nb a.1 a.2).1
      have hw : a.1 ∈ H.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset]
        exact ((SimpleGraph.mem_neighborFinset H a.1 w).mp (nb a.1 a.2).2).symm
      ⟨w, (nb w).symm ⟨a.1, hw⟩⟩
    have hstep : ∀ (u : Fin k) (i : Fin (d u)) (w : Fin k) (j : Fin (d w)),
        σ ⟨u, i⟩ = ⟨w, j⟩ ↔ (nb u i).1 = w ∧ (nb w j).1 = u := by
      intro u i w j
      constructor
      · intro h
        have h1 : (nb u i).1 = w := congrArg Sigma.fst h
        refine ⟨h1, ?_⟩
        subst h1
        have hj : (nb (nb u i).1).symm ⟨u, by
            rw [SimpleGraph.mem_neighborFinset]
            exact ((SimpleGraph.mem_neighborFinset H u _).mp (nb u i).2).symm⟩ = j :=
          eq_of_heq (Sigma.mk.inj h).2
        rw [← hj]
        simp
      · rintro ⟨h1, h2⟩
        subst h1
        dsimp only [σ]
        congr 1
        apply (nb (nb u i).1).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext h2.symm
    have hinv : ∀ a, σ (σ a) = a := by
      intro ⟨u, i⟩
      rcases h : σ ⟨u, i⟩ with ⟨w, j⟩
      have h' := (hstep u i w j).mp h
      exact (hstep w j u i).mpr ⟨h'.2, h'.1⟩
    have hne : ∀ a, (σ a).1 ≠ a.1 := by
      intro ⟨u, i⟩
      have hadj : H.Adj u (nb u i).1 := (SimpleGraph.mem_neighborFinset H u _).mp (nb u i).2
      exact hadj.ne.symm
    have hsimp : ∀ a b, a.1 = b.1 → (σ a).1 = (σ b).1 → a = b := by
      rintro ⟨u, i⟩ ⟨u', j⟩ hu hw
      dsimp only at hu
      subst hu
      dsimp only [σ] at hw
      have hij : i = j := (nb u).injective (Subtype.ext hw)
      subst hij
      rfl
    have hGeq : pairingGraph σ hinv = H := by
      ext u v
      change (u ≠ v ∧ ∃ i j, σ ⟨u, i⟩ = ⟨v, j⟩) ↔ H.Adj u v
      constructor
      · rintro ⟨_, i, j, hij⟩
        have hv : (nb u i).1 = v := ((hstep u i v j).mp hij).1
        rw [← hv]
        exact (SimpleGraph.mem_neighborFinset H u _).mp (nb u i).2
      · intro hadj
        have hv : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr hadj
        have hu : u ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v u).mpr hadj.symm
        let i := (nb u).symm ⟨v, hv⟩
        let j := (nb v).symm ⟨u, hu⟩
        refine ⟨hadj.ne, i, j, (hstep u i v j).mpr ⟨by simp [i], by simp [j]⟩⟩
    simp only [SimplePairings, Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨⟨hinv, fun a h => hne a (congrArg Sigma.fst h)⟩, hne, hsimp⟩, hinv, hGeq.symm ▸ hx.2⟩
  · rintro ⟨H₁, nb₁⟩ hx₁ ⟨H₂, nb₂⟩ hx₂ heq
    have hH_eq : H₁ = H₂ := by
      ext u v
      constructor
      · intro hadj
        have hv : v ∈ H₁.neighborFinset u := (SimpleGraph.mem_neighborFinset H₁ u v).mpr hadj
        let i := (nb₁ u).symm ⟨v, hv⟩
        have h1 := congrArg Sigma.fst (congrFun heq ⟨u, i⟩)
        dsimp only at h1
        have hv1 : (nb₁ u i).1 = v := by simp [i]
        rw [hv1] at h1
        rw [h1]
        exact (SimpleGraph.mem_neighborFinset H₂ u _).mp (nb₂ u i).2
      · intro hadj
        have hv : v ∈ H₂.neighborFinset u := (SimpleGraph.mem_neighborFinset H₂ u v).mpr hadj
        let i := (nb₂ u).symm ⟨v, hv⟩
        have h1 := congrArg Sigma.fst (congrFun heq ⟨u, i⟩)
        dsimp only at h1
        have hv2 : (nb₂ u i).1 = v := by simp [i]
        rw [hv2] at h1
        rw [← h1]
        exact (SimpleGraph.mem_neighborFinset H₁ u _).mp (nb₁ u i).2
    subst hH_eq
    have hnb_eq : nb₁ = nb₂ := by
      funext u
      ext i
      exact congrArg Fin.val (congrArg Sigma.fst (congrFun heq ⟨u, i⟩))
    rw [hnb_eq]
  · intro σ hσ
    simp only [Finset.mem_filter] at hσ
    rcases hσ with ⟨hσ_simp, hinv, hP⟩
    have hσ_mem := hσ_simp
    simp only [SimplePairings, Pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ_simp
    let H := pairingGraph σ hinv
    have hdeg : ∀ v, H.degree v = d v := pairingGraph_degree_of_simple hσ_mem hinv
    let nb : ∀ v : Fin k, Fin (d v) ≃ H.neighborFinset v := fun v =>
      Equiv.ofBijective
        (fun i => ⟨(σ ⟨v, i⟩).1, by
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨(hσ_simp.2.1 ⟨v, i⟩).symm, i, (σ ⟨v, i⟩).2, rfl⟩⟩)
        ⟨fun i₁ i₂ h => by
          have h1 : (σ ⟨v, i₁⟩).1 = (σ ⟨v, i₂⟩).1 := congrArg Subtype.val h
          exact eq_of_heq (Sigma.mk.inj (hσ_simp.2.2 ⟨v, i₁⟩ ⟨v, i₂⟩ rfl h1)).2,
         fun ⟨w, hw⟩ => by
          rw [SimpleGraph.mem_neighborFinset] at hw
          obtain ⟨_, i, j, hij⟩ := hw
          exact ⟨i, Subtype.ext (congrArg Sigma.fst hij)⟩⟩
    have hnb_val : ∀ v i, (nb v i).1 = (σ ⟨v, i⟩).1 := fun _ _ => rfl
    refine ⟨⟨H, nb⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, GSet, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨hdeg, hP⟩
    · funext ⟨u, i⟩
      dsimp only
      refine Sigma.ext (hnb_val u i) (heq_of_eq ?_)
      dsimp only
      change (nb (σ ⟨u, i⟩).1).symm ⟨u, _⟩ = (σ ⟨u, i⟩).2
      apply (nb (σ ⟨u, i⟩).1).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change u = (nb (σ ⟨u, i⟩).1 (σ ⟨u, i⟩).2).1
      rw [hnb_val]
      have hback : σ ⟨(σ ⟨u, i⟩).1, (σ ⟨u, i⟩).2⟩ = ⟨u, i⟩ := hinv ⟨u, i⟩
      exact (congrArg Sigma.fst hback).symm

lemma card_graphs_with_degSeq_le {k m' : ℕ} (d : Fin k → ℕ) (hsum : ∑ v : Fin k, d v = 2 * m') :
    ((Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = d v).card : ℝ) *
      (∏ v : Fin k, ((d v) ! : ℝ)) ≤ (doubleFact m' : ℝ) := by
  have h1 := card_graphs_with_degSeq_mul_prod_fac d (fun _ => True)
  have h2 : ((SimplePairings d).filter fun σ => ∃ hinv : ∀ a, σ (σ a) = a, True).card ≤
      (Pairings (Stub d)).card := by
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have h3 : (Pairings (Stub d)).card = doubleFact m' :=
    card_Pairings_of_card_eq (by rw [card_Stub, hsum])
  have h4 : (Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = d v).card *
      (∏ v : Fin k, (d v)!) ≤ doubleFact m' := by
    have heq : (Finset.univ.filter fun H : SimpleGraph (Fin k) => (∀ v, H.degree v = d v) ∧ True) =
        (Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = d v) := by
      ext H; simp
    have h1' : (Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = d v).card *
        (∏ v : Fin k, (d v)!) =
        ((SimplePairings d).filter fun σ => ∃ hinv : ∀ a, σ (σ a) = a, True).card := by
      rw [← heq]; convert h1
    omega
  exact_mod_cast h4

lemma card_minDeg2Graphs_le {k m' : ℕ} {x : ℝ} (hx : 0 < x) :
    ((minDeg2Graphs k m').card : ℝ) ≤
      (doubleFact m' : ℝ) * (Real.exp x - 1 - x) ^ k / x ^ (2 * m') := by
  have hxpow : (0 : ℝ) < x ^ (2 * m') := pow_pos hx (2 * m')
  rw [le_div_iff₀ hxpow]
  let DSet : Finset (Fin k → Fin (2 * m' + 1)) :=
    Finset.univ.filter fun d => (∀ v, 2 ≤ (d v).1) ∧ ∑ v : Fin k, (d v).1 = 2 * m'
  have hpart : (minDeg2Graphs k m').card =
      ∑ d ∈ DSet, (Finset.univ.filter fun H : SimpleGraph (Fin k) =>
        ∀ v, H.degree v = (d v).1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext H
      simp only [minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        DSet]
      constructor
      · rintro ⟨hE, hmin⟩
        have hsum : ∑ v : Fin k, H.degree v = 2 * m' := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hE]
        have hle : ∀ v : Fin k, H.degree v < 2 * m' + 1 := fun v => by
          have : H.degree v ≤ ∑ u : Fin k, H.degree u :=
            Finset.single_le_sum (f := fun u => H.degree u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          omega
        refine ⟨fun v => ⟨H.degree v, hle v⟩, ⟨hmin, hsum⟩, fun _ => rfl⟩
      · rintro ⟨d, ⟨hmin, hsum⟩, hdeg⟩
        refine ⟨?_, fun v => by rw [hdeg v]; exact hmin v⟩
        have h2 : ∑ v : Fin k, H.degree v = 2 * m' := by
          simpa [hdeg] using hsum
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at h2
        omega
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro H h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne
      funext v
      exact Fin.ext ((h1 v).symm.trans (h2 v))
  have hsum_le : ((minDeg2Graphs k m').card : ℝ) * x ^ (2 * m') ≤
      (doubleFact m' : ℝ) * ∑ d ∈ DSet, ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) := by
    rw [hpart, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [DSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hprod_pos : (0 : ℝ) < ∏ v : Fin k, (((d v).1) ! : ℝ) :=
      Finset.prod_pos fun v _ => by exact_mod_cast Nat.factorial_pos (d v).1
    have h1 := card_graphs_with_degSeq_le (fun v => (d v).1) hd.2
    have h2 : ((Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = (d v).1).card : ℝ) ≤
        (doubleFact m' : ℝ) / (∏ v : Fin k, (((d v).1) ! : ℝ)) :=
      (le_div_iff₀ hprod_pos).mpr h1
    have hpow : x ^ (2 * m') = ∏ v : Fin k, x ^ (d v).1 := by
      rw [Finset.prod_pow_eq_pow_sum, hd.2]
    calc ((Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v, H.degree v = (d v).1).card : ℝ) *
          x ^ (2 * m')
        ≤ ((doubleFact m' : ℝ) / (∏ v : Fin k, (((d v).1) ! : ℝ))) * x ^ (2 * m') := by
          gcongr
      _ = (doubleFact m' : ℝ) * ((∏ v : Fin k, x ^ (d v).1) / (∏ v : Fin k, (((d v).1) ! : ℝ))) := by
          rw [hpow]; ring
      _ = (doubleFact m' : ℝ) * ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) := by
          rw [Finset.prod_div_distrib]
  let S2 : Finset (Fin (2 * m' + 1)) := Finset.univ.filter fun r => 2 ≤ r.1
  have hdrop : ∑ d ∈ DSet, ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) ≤
      (∑ r ∈ S2, x ^ r.1 / ((r.1) ! : ℝ)) ^ k := by
    have hsub : DSet ⊆ Fintype.piFinset (fun _ : Fin k => S2) := by
      intro d hd
      simp only [DSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [Fintype.mem_piFinset]
      intro v
      simp [S2, hd.1 v]
    have hle1 : ∑ d ∈ DSet, ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) ≤
        ∑ d ∈ Fintype.piFinset (fun _ : Fin k => S2), ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => by positivity
    rw [← Finset.prod_univ_sum (t := fun _ : Fin k => S2) (f := fun _ r => x ^ r.1 / ((r.1) ! : ℝ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle1
    exact hle1
  have htail : ∑ r ∈ S2, x ^ r.1 / ((r.1) ! : ℝ) ≤ Real.exp x - 1 - x := by
    have hsum_all : ∑ r ∈ Finset.range (2 * m' + 1), x ^ r / (r ! : ℝ) ≤ Real.exp x :=
      Real.sum_le_exp_of_nonneg hx.le (2 * m' + 1)
    have hbij : ∑ r ∈ S2, x ^ r.1 / ((r.1) ! : ℝ) =
        ∑ r ∈ (Finset.range (2 * m' + 1)).filter (fun r => 2 ≤ r), x ^ r / (r ! : ℝ) := by
      refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.2, hr⟩
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨⟨r, hr.1⟩, by simp [S2, hr.2], rfl⟩
    rw [hbij]
    rcases m' with _ | m'
    · have hemp : ((Finset.range 1).filter fun r => 2 ≤ r) = ∅ := by
        ext r; simp; omega
      rw [hemp, Finset.sum_empty]
      linarith [Real.add_one_le_exp x]
    · have hsplit : ∑ r ∈ Finset.range (2 * (m' + 1) + 1), x ^ r / (r ! : ℝ) =
          1 + x + ∑ r ∈ (Finset.range (2 * (m' + 1) + 1)).filter (fun r => 2 ≤ r), x ^ r / (r ! : ℝ) := by
        have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (2 * (m' + 1) + 1)).filter (fun r => 2 ≤ r)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2; simp at hr1 hr2; omega
        have hunion : ({0, 1} : Finset ℕ) ∪ (Finset.range (2 * (m' + 1) + 1)).filter (fun r => 2 ≤ r) =
            Finset.range (2 * (m' + 1) + 1) := by
          ext r; simp; omega
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj, Finset.sum_pair (by omega)]
        simp
      linarith
  have hnonneg : (0 : ℝ) ≤ ∑ r ∈ S2, x ^ r.1 / ((r.1) ! : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ((minDeg2Graphs k m').card : ℝ) * x ^ (2 * m')
      ≤ (doubleFact m' : ℝ) * ∑ d ∈ DSet, ∏ v : Fin k, x ^ (d v).1 / (((d v).1) ! : ℝ) := hsum_le
    _ ≤ (doubleFact m' : ℝ) * (∑ r ∈ S2, x ^ r.1 / ((r.1) ! : ℝ)) ^ k := by gcongr
    _ ≤ (doubleFact m' : ℝ) * (Real.exp x - 1 - x) ^ k := by gcongr

lemma card_minDeg2Graphs_diag_le (k : ℕ) : (minDeg2Graphs k k).card ≤ k ! := by
  have hsub : minDeg2Graphs k k ⊆
      Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v : Fin k, H.degree v = 2 := by
    intro H hH
    simp only [minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    have hsum : ∑ v : Fin k, H.degree v = ∑ _ : Fin k, 2 := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hH.1, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    have hge : ∀ v ∈ (Finset.univ : Finset (Fin k)), 2 ≤ H.degree v := fun v _ => hH.2 v
    by_contra hnot
    push Not at hnot
    obtain ⟨v0, hv0⟩ := hnot
    have hgt : 2 < H.degree v0 := lt_of_le_of_ne (hH.2 v0) hv0.symm
    have hlt := Finset.sum_lt_sum hge ⟨v0, Finset.mem_univ v0, hgt⟩
    omega
  have h1 := card_graphs_with_degSeq_le (m' := k) (fun _ : Fin k => 2) (by simp [mul_comm])
  simp only [Nat.factorial_two, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 : (doubleFact k : ℝ) ≤ (2 : ℝ) ^ k * (k ! : ℝ) := by
    exact_mod_cast doubleFact_le_two_pow_mul_factorial k
  have h3 : ((Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v : Fin k, H.degree v = 2).card : ℝ) *
      (2 : ℝ) ^ k ≤ (k ! : ℝ) * (2 : ℝ) ^ k := by linarith
  have h4 : ((Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v : Fin k, H.degree v = 2).card : ℝ) ≤
      (k ! : ℝ) := le_of_mul_le_mul_right h3 (by positivity)
  have h5 : (Finset.univ.filter fun H : SimpleGraph (Fin k) => ∀ v : Fin k, H.degree v = 2).card ≤ k ! := by
    exact_mod_cast h4
  exact (Finset.card_le_card hsub).trans h5

/-! ### Part 1: c ∈ [0, 1) -/

lemma part1 (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∀ᶠ n : ℕ in atTop, OMA.S_mo_67673.connectivityProbability c n = 0 := by
  have hpos : 0 < 1 - c := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - c))
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : ⌊c * (n : ℝ)⌋₊ < n - 1 := by
    have h1 : 1 / (1 - c) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    have h2 : 1 < (n : ℝ) * (1 - c) := (div_lt_iff₀ hpos).mp h1
    have h3 : c * (n : ℝ) < (n - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    exact (Nat.floor_lt (by positivity)).mpr h3
  have hemp : OMA.S_mo_67673.connectedSample c n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro G hG
    simp only [OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
      Finset.mem_univ, true_and] at hG
    have hge := hG.2.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, hG.1] at hge
    omega
  simp [OMA.S_mo_67673.connectivityProbability, hemp]

/-! ### Binomial tail & sample-card bounds for c ≥ 1 -/

lemma descFactorial_ge_pow_sub {N m : ℕ} : (N - m) ^ m ≤ N.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : (N - (m + 1)) ^ m ≤ (N - m) ^ m := Nat.pow_le_pow_left (by omega) m
    have h2 : N - (m + 1) ≤ N - m := by omega
    calc (N - (m + 1)) ^ m * (N - (m + 1))
        ≤ (N - m) ^ m * (N - m) := Nat.mul_le_mul h1 h2
      _ ≤ N.descFactorial m * (N - m) := Nat.mul_le_mul_right _ ih
      _ = (N - m) * N.descFactorial m := mul_comm _ _

lemma descFactorial_le_pow {N m : ℕ} : N.descFactorial m ≤ N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le N m) ih

lemma log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
  rw [one_div, Real.log_inv] at hlog
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [← one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

lemma log_sample_card_upper {c : ℝ} {n : ℕ} (hc : 1 ≤ c) (hn : 4 ≤ n)
    (hmN : ⌊c * (n : ℝ)⌋₊ ≤ n.choose 2) :
    Real.log ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
      (⌊c * (n : ℝ)⌋₊ : ℝ) * Real.log n +
      (⌊c * (n : ℝ)⌋₊ : ℝ) * (1 - Real.log (2 * (⌊c * (n : ℝ)⌋₊ : ℝ) / n)) := by
  rw [card_sample]
  let N := n.choose 2
  let m := ⌊c * (n : ℝ)⌋₊
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ c * (n : ℝ) := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact Nat.le_floor (by simpa using this)
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hmN
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have : N = n * (n - 1) / 2 := Nat.choose_two_right n
    have hmul : (2 * N : ℕ) ≤ n * (n - 1) := by rw [this]; exact Nat.mul_div_le _ 2
    have h1 : (2 : ℝ) * N ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * N : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      simpa using hcast
    have hn_pos : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hchoose_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
  have hfac_pos : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hchoose_le : (N.choose m : ℝ) * (m ! : ℝ) ≤ (N : ℝ) ^ m := by
    have h1 : N.choose m * m ! = N.descFactorial m := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N m).symm
    have h2 : N.choose m * m ! ≤ N ^ m := h1 ▸ descFactorial_le_pow
    exact_mod_cast h2
  have hlog1 : Real.log (N.choose m : ℝ) + Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log (N : ℝ) := by
    have := Real.log_le_log (by positivity) hchoose_le
    rwa [Real.log_mul hchoose_pos.ne' hfac_pos.ne', Real.log_pow] at this
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ 2 / 2) :=
    Real.log_le_log (by exact_mod_cast hN_pos) hN_le
  have hlog_fac := log_factorial_lower m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hlog_n2 : Real.log ((n : ℝ) ^ 2 / 2) = 2 * Real.log n - Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
  have hlog_ratio : Real.log (2 * (m : ℝ) / n) = Real.log 2 + Real.log m - Real.log n := by
    rw [Real.log_div (by positivity) hn_pos.ne', Real.log_mul (by positivity) hm_rpos.ne']
  have hmul_le : (m : ℝ) * Real.log (N : ℝ) ≤ (m : ℝ) * (2 * Real.log n - Real.log 2) := by
    rw [← hlog_n2]; exact mul_le_mul_of_nonneg_left hlogN (by positivity)
  rw [hlog_ratio]
  linarith

lemma log_sample_card_lower {c : ℝ} {n : ℕ} (hc : 1 ≤ c) (hn : 4 ≤ n)
    (hbig : 4 * (c + 1) ≤ (n : ℝ)) :
    (⌊c * (n : ℝ)⌋₊ : ℝ) * Real.log n +
      (⌊c * (n : ℝ)⌋₊ : ℝ) * (1 - Real.log (2 * (⌊c * (n : ℝ)⌋₊ : ℝ) / n)) -
      2 * c * (2 * c + 2) - Real.log ((⌊c * (n : ℝ)⌋₊ : ℝ) + 1) - 1 ≤
    Real.log ((OMA.S_mo_67673.sample c n).card : ℝ) := by
  rw [card_sample]
  let N := n.choose 2
  let m := ⌊c * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ c * (n : ℝ) := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact Nat.le_floor (by simpa using this)
  have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hm_le_cn : (m : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  have hN_eq : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * N = n * (n - 1) := by
      rw [show N = n * (n - 1) / 2 from Nat.choose_two_right n]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2r : (2 : ℝ) * N = (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
      simpa using this
    linarith
  have ht_le : (2 * c + 2) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    linarith
  have hNm_ge : (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) ≤ ((N - m : ℕ) : ℝ) := by
    have hsub_ge : (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) ≤ (N : ℝ) - (m : ℝ) := by
      rw [hN_eq]
      have : (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) =
          (n : ℝ) ^ 2 / 2 - (c + 1) * (n : ℝ) := by
        rw [mul_sub, mul_one]
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hterm : (n : ℝ) ^ 2 / 2 * ((2 * c + 2) / (n : ℝ)) = (c + 1) * (n : ℝ) := by
          field_simp
        linarith
      rw [this]
      nlinarith
    have hmN : m ≤ N := by
      have hpos_lhs : (0 : ℝ) < (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) := by
        have : (0 : ℝ) < 1 - (2 * c + 2) / n := by linarith
        positivity
      have : (m : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hmN]
    exact hsub_ge
  have hmN : m ≤ N := by
    have hpos_lhs : (0 : ℝ) < (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) := by
      have : (0 : ℝ) < 1 - (2 * c + 2) / n := by linarith
      positivity
    have : (0 : ℝ) < ((N - m : ℕ) : ℝ) := lt_of_lt_of_le hpos_lhs hNm_ge
    have hNm_pos : 0 < N - m := by exact_mod_cast this
    omega
  have hchoose_ge : ((N - m : ℕ) : ℝ) ^ m ≤ (N.choose m : ℝ) * (m ! : ℝ) := by
    have h1 : N.choose m * m ! = N.descFactorial m := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N m).symm
    have h2 : (N - m) ^ m ≤ N.choose m * m ! := h1 ▸ descFactorial_ge_pow_sub
    exact_mod_cast h2
  have hchoose_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
  have hfac_pos : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
    have : (0 : ℝ) < 1 - (2 * c + 2) / n := by linarith
    have : (0 : ℝ) < (n : ℝ) ^ 2 / 2 * (1 - (2 * c + 2) / n) := by positivity
    linarith
  have hlog1 : (m : ℝ) * Real.log ((N - m : ℕ) : ℝ) ≤
      Real.log (N.choose m : ℝ) + Real.log (m ! : ℝ) := by
    have := Real.log_le_log (by positivity) hchoose_ge
    rwa [Real.log_pow, Real.log_mul hchoose_pos.ne' hfac_pos.ne'] at this
  have hlog_Nm : Real.log ((n : ℝ) ^ 2 / 2) + Real.log (1 - (2 * c + 2) / n) ≤
      Real.log ((N - m : ℕ) : ℝ) := by
    have h1p : (0 : ℝ) < 1 - (2 * c + 2) / n := by linarith
    rw [← Real.log_mul (by positivity) h1p.ne']
    exact Real.log_le_log (by positivity) hNm_ge
  have hlog_1sub : -2 * ((2 * c + 2) / n) ≤ Real.log (1 - (2 * c + 2) / n) :=
    log_one_sub_ge (by positivity) ht_le
  have hmul_err : -2 * c * (2 * c + 2) ≤ (m : ℝ) * Real.log (1 - (2 * c + 2) / n) := by
    have h1 : (m : ℝ) * (-2 * ((2 * c + 2) / n)) ≤ (m : ℝ) * Real.log (1 - (2 * c + 2) / n) :=
      mul_le_mul_of_nonneg_left hlog_1sub (by positivity)
    have h2 : -2 * c * (2 * c + 2) ≤ (m : ℝ) * (-2 * ((2 * c + 2) / n)) := by
      have : (m : ℝ) * ((2 * c + 2) / n) ≤ c * (2 * c + 2) := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        have : (0 : ℝ) ≤ 2 * c + 2 := by positivity
        nlinarith
      linarith
    linarith
  have hlog_fac := log_factorial_upper m
  have hlog_n2 : Real.log ((n : ℝ) ^ 2 / 2) = 2 * Real.log n - Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
  have hlog_ratio : Real.log (2 * (m : ℝ) / n) = Real.log 2 + Real.log m - Real.log n := by
    rw [Real.log_div (by positivity) hn_pos.ne', Real.log_mul (by positivity) hm_rpos.ne']
  have hmul_ge : (m : ℝ) * (2 * Real.log n - Real.log 2) + (m : ℝ) * Real.log (1 - (2 * c + 2) / n) ≤
      (m : ℝ) * Real.log ((N - m : ℕ) : ℝ) := by
    rw [← hlog_n2, ← mul_add]
    exact mul_le_mul_of_nonneg_left hlog_Nm (by positivity)
  rw [hlog_ratio]
  linarith

/-! ### Part 2: c = 1 -/

private lemma card_le_mul_card_of_fibers {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β} {m : ℕ}
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hfiber : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ m) :
    s.card ≤ m * t.card := by
  calc s.card
      = ∑ y ∈ t, (s.filter fun x => f x = y).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ t, m := Finset.sum_le_sum hfiber
    _ = m * t.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_connectedSample_one_bounds {n : ℕ} (hn : 5 ≤ n) :
    n ^ (n - 3) ≤ (OMA.S_mo_67673.connectedSample 1 n).card ∧
    (OMA.S_mo_67673.connectedSample 1 n).card ≤ n ^ n := by
  have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
  constructor
  · -- Lower bound: (T ∈ Trees n, e ∉ T.edgeFinset) maps at-most-n-to-1 into connectedSample 1 n
    let P := (Trees n).sigma fun T => (⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset
    have hP_card : P.card = n ^ (n - 2) * (n.choose 2 - (n - 1)) := by
      rw [Finset.card_sigma]
      have hterm : ∀ T ∈ Trees n,
          ((⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset).card = n.choose 2 - (n - 1) := by
        intro T hT
        have htree : T.IsTree := (Finset.mem_filter.mp hT).2
        have hsub : T.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
          intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono le_top he
        have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
          simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
        have hTcard : T.edgeFinset.card = n - 1 := by
          have := htree.card_edgeFinset; rw [Fintype.card_fin] at this; omega
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, htop, hTcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_trees (by omega)]
    -- Map (T, e) ↦ T ⊔ fromEdgeSet {e} into connectedSample 1 n; fiber size ≤ n!
    let f : ((_ : SimpleGraph (Fin n)) × Sym2 (Fin n)) → SimpleGraph (Fin n) :=
      fun x => x.1 ⊔ SimpleGraph.fromEdgeSet {x.2}
    have hf_maps : ∀ x ∈ P, f x ∈ OMA.S_mo_67673.connectedSample 1 n := by
      rintro ⟨T, e⟩ hx
      simp only [P, Finset.mem_sigma, Trees, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at hx
      rcases hx with ⟨hT, he_top, he_notT⟩
      simp only [OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
        Finset.mem_univ, true_and, hfloor]
      have hnd : ¬ e.IsDiag := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet he_top
      have hE : (f ⟨T, e⟩).edgeFinset = insert e T.edgeFinset := by
        ext e'
        simp only [f, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union,
          SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert]
        constructor
        · rintro (h | ⟨rfl, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, by simpa [Sym2.mem_diagSet] using hnd⟩
          · exact Or.inl h
      have hTcard : T.edgeFinset.card = n - 1 := by
        have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
      refine ⟨?_, hT.connected.mono le_sup_left⟩
      have hEcard : (f ⟨T, e⟩).edgeFinset.card = n := by
        have hc1 : (f ⟨T, e⟩).edgeFinset.card = (insert e T.edgeFinset).card :=
          congrArg Finset.card hE
        rw [hc1, Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_edgeFinset] using he_notT),
          hTcard]
        omega
      convert hEcard
    have hfiber : ∀ G ∈ OMA.S_mo_67673.connectedSample 1 n,
        (P.filter fun x => f x = G).card ≤ n := by
      intro G hG
      simp only [OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
        Finset.mem_univ, true_and, hfloor] at hG
      have hle_G : (P.filter fun x => f x = G).card ≤ G.edgeFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
        · rintro ⟨T, e⟩ hx
          simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_sigma, Finset.mem_sdiff,
            SimpleGraph.mem_edgeFinset] at hx
          rcases hx with ⟨⟨_, he_top, _⟩, hfG⟩
          rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, ← hfG]
          have hnd : ¬ e.IsDiag := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet he_top
          simp only [f, SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
            Set.mem_sdiff, Set.mem_singleton_iff]
          right
          exact ⟨trivial, by simpa [Sym2.mem_diagSet] using hnd⟩
        · rintro ⟨T₁, e₁⟩ hx₁ ⟨T₂, e₂⟩ hx₂ heq
          dsimp only at heq
          subst heq
          simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_sigma, Finset.mem_sdiff,
            SimpleGraph.mem_edgeFinset] at hx₁ hx₂
          have hT_eq : T₁ = T₂ := by
            apply SimpleGraph.edgeSet_inj.mp
            have h1 : T₁.edgeSet = G.edgeSet \ {e₁} := by
              rw [← hx₁.2]
              ext e'
              simp only [f, SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
                Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · intro h; exact ⟨Or.inl h, fun heq' => hx₁.1.2.2 (heq' ▸ h)⟩
              · rintro ⟨h | ⟨h1, _⟩, h2⟩
                · exact h
                · exact (h2 h1).elim
            have h2 : T₂.edgeSet = G.edgeSet \ {e₁} := by
              rw [← hx₂.2]
              ext e'
              simp only [f, SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
                Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · intro h; exact ⟨Or.inl h, fun heq' => hx₂.1.2.2 (heq' ▸ h)⟩
              · rintro ⟨h | ⟨h1, _⟩, h2⟩
                · exact h
                · exact (h2 h1).elim
            rw [h1, h2]
          subst hT_eq
          rfl
      have hGcard : G.edgeFinset.card = n := by convert hG.1
      omega
    have hle := card_le_mul_card_of_fibers hf_maps hfiber
    rw [hP_card] at hle
    have hch : n ≤ n.choose 2 - (n - 1) := by
      have : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
      have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hmul : 2 * (2 * n - 1) ≤ n * (n - 1) := by
        cases n with
        | zero => omega
        | succ m =>
          have hm4 : 4 ≤ m := by omega
          have h1 : 2 * (2 * (m + 1) - 1) = 4 * m + 2 := by omega
          have h2' : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
          rw [h1, h2']
          nlinarith
      omega
    have hpow : n ^ (n - 3) * n ≤ n ^ (n - 2) * (n.choose 2 - (n - 1)) := by
      have h1 : n ^ (n - 3) * n = n ^ (n - 2) := by
        conv_rhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
      rw [h1]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hpow2 : n ^ (n - 3) * n ≤ (OMA.S_mo_67673.connectedSample 1 n).card * n := by
      calc n ^ (n - 3) * n
          ≤ n ^ (n - 2) * (n.choose 2 - (n - 1)) := hpow
        _ ≤ n * (OMA.S_mo_67673.connectedSample 1 n).card := hle
        _ = (OMA.S_mo_67673.connectedSample 1 n).card * n := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hpow2 (by omega)
  · -- Upper bound: every G ∈ connectedSample 1 n contains a spanning tree T + 1 extra edge
    let P := (Trees n).sigma fun T => (⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset
    let f : ((_ : SimpleGraph (Fin n)) × Sym2 (Fin n)) → SimpleGraph (Fin n) :=
      fun x => x.1 ⊔ SimpleGraph.fromEdgeSet {x.2}
    have hsurj : OMA.S_mo_67673.connectedSample 1 n ⊆ P.image f := by
      intro G hG
      simp only [OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
        Finset.mem_univ, true_and, hfloor] at hG
      obtain ⟨T, hTG, hT⟩ := hG.2.exists_isTree_le
      have hTcard : T.edgeFinset.card = n - 1 := by
        have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
      have hsub : T.edgeFinset ⊆ G.edgeFinset := by
        intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hTG he
      have hdiff_card : (G.edgeFinset \ T.edgeFinset).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hG.1, hTcard]
        omega
      obtain ⟨e, he_sing⟩ := Finset.card_eq_one.mp hdiff_card
      have he_mem : e ∈ G.edgeFinset \ T.edgeFinset := by rw [he_sing]; exact Finset.mem_singleton_self e
      rw [Finset.mem_sdiff] at he_mem
      rw [Finset.mem_image]
      refine ⟨⟨T, e⟩, ?_, ?_⟩
      · simp only [P, Finset.mem_sigma, Trees, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        refine ⟨hT, ?_, he_mem.2⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact SimpleGraph.edgeSet_mono le_top (SimpleGraph.mem_edgeFinset.mp he_mem.1)
      · apply SimpleGraph.edgeFinset_inj.mp
        have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he_mem.1)
        ext e'
        simp only [f, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union,
          SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨rfl, _⟩)
          · exact SimpleGraph.edgeSet_mono hTG h
          · exact SimpleGraph.mem_edgeFinset.mp he_mem.1
        · intro h
          by_cases hT' : e' ∈ T.edgeFinset
          · exact Or.inl (SimpleGraph.mem_edgeFinset.mp hT')
          · have hmem' : e' ∈ G.edgeFinset \ T.edgeFinset :=
              Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h, hT'⟩
            rw [he_sing, Finset.mem_singleton] at hmem'
            exact Or.inr ⟨hmem', by simpa [Sym2.mem_diagSet, hmem'] using hnd⟩
    have hcard1 := (Finset.card_le_card hsurj).trans Finset.card_image_le
    have hP_le : P.card ≤ n ^ (n - 2) * n ^ 2 := by
      rw [Finset.card_sigma]
      have hterm : ∀ T ∈ Trees n,
          ((⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset).card ≤ n ^ 2 := by
        intro T _
        have h1 : ((⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset).card ≤
            (⊤ : SimpleGraph (Fin n)).edgeFinset.card := Finset.card_le_card Finset.sdiff_subset
        have h2 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
          simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
        have h3 : n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
            _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
            _ = n ^ 2 := (sq n).symm
        omega
      calc ∑ T ∈ Trees n, ((⊤ : SimpleGraph (Fin n)).edgeFinset \ T.edgeFinset).card
          ≤ ∑ _ ∈ Trees n, n ^ 2 := Finset.sum_le_sum hterm
        _ = (Trees n).card * n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = n ^ (n - 2) * n ^ 2 := by rw [card_trees (by omega)]
    have hpow : n ^ (n - 2) * n ^ 2 = n ^ n := by
      rw [← pow_add]; congr 1; omega
    omega

lemma part2 :
    Tendsto (fun n : ℕ => Real.log (OMA.S_mo_67673.connectivityProbability 1 n) / n)
      atTop (𝓝 (Real.log 2 - 1)) := by
  have hlog_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h3 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h1.comp h2
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have : (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ => 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [tendsto_congr' this]
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h5 := h3.mul h4
    simp only [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hlogn_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  -- Squeeze between lower and upper bounds
  let lo : ℕ → ℝ := fun n =>
    (Real.log 2 - 1) - 3 * (Real.log (n : ℝ) / n)
  let hi : ℕ → ℝ := fun n =>
    (Real.log 2 - 1) + 9 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n
  have hlo_lim : Tendsto lo atTop (𝓝 (Real.log 2 - 1)) := by
    have := tendsto_const_nhds (x := Real.log 2 - 1) |>.sub (tendsto_const_nhds (x := (3 : ℝ)) |>.mul hlogn_div)
    simpa [lo] using this
  have hhi_lim : Tendsto hi atTop (𝓝 (Real.log 2 - 1)) := by
    have h9 : Tendsto (fun n : ℕ => (9 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h := tendsto_const_nhds (x := (9 : ℝ)) |>.mul hinv
      simp only [mul_zero] at h
      exact h.congr fun n => by ring
    have := (tendsto_const_nhds (x := Real.log 2 - 1) |>.add h9).add hlog_div
    simpa [hi] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
    have hconn := card_connectedSample_one_bounds (by omega : 5 ≤ n)
    have hmN : ⌊(1 : ℝ) * (n : ℝ)⌋₊ ≤ n.choose 2 := by
      rw [hfloor, Nat.choose_two_right]
      have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have : 2 * n ≤ n * (n - 1) := by
        cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      omega
    have hup := log_sample_card_upper (c := 1) (n := n) le_rfl (by omega) hmN
    rw [hfloor] at hup
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2n : 2 * (n : ℝ) / (n : ℝ) = 2 := by field_simp
    rw [h2n] at hup
    have hc_pos : (0 : ℝ) < ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) := by
      have : 0 < n ^ (n - 3) := pow_pos (by omega) _
      exact_mod_cast lt_of_lt_of_le this hconn.1
    have hs_pos : (0 : ℝ) < ((OMA.S_mo_67673.sample 1 n).card : ℝ) := by
      rw [card_sample]; exact_mod_cast Nat.choose_pos hmN
    have hlog_prob : Real.log (OMA.S_mo_67673.connectivityProbability 1 n) =
        Real.log ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) -
        Real.log ((OMA.S_mo_67673.sample 1 n).card : ℝ) := by
      unfold OMA.S_mo_67673.connectivityProbability
      exact Real.log_div hc_pos.ne' hs_pos.ne'
    have hlog_c : ((n - 3 : ℕ) : ℝ) * Real.log n ≤
        Real.log ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) := by
      have h1 : ((n : ℝ) ^ (n - 3)) ≤ ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) := by
        exact_mod_cast hconn.1
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub (by omega : 3 ≤ n)
    rw [hsub3] at hlog_c
    rw [hlog_prob, le_div_iff₀ hn_pos]
    dsimp only [lo]
    have hmul : (Real.log 2 - 1 - 3 * (Real.log (n : ℝ) / n)) * (n : ℝ) =
        (n : ℝ) * (Real.log 2 - 1) - 3 * Real.log (n : ℝ) := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn_pos.ne']; ring
    rw [hmul]
    linarith
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
    have hconn := card_connectedSample_one_bounds (by omega : 5 ≤ n)
    have hbig : 4 * ((1 : ℝ) + 1) ≤ (n : ℝ) := by
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlo_s := log_sample_card_lower (c := 1) (n := n) le_rfl (by omega) hbig
    rw [hfloor] at hlo_s
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2n : 2 * (n : ℝ) / (n : ℝ) = 2 := by field_simp
    rw [h2n] at hlo_s
    have hc_pos : (0 : ℝ) < ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) := by
      have : 0 < n ^ (n - 3) := pow_pos (by omega) _
      exact_mod_cast lt_of_lt_of_le this hconn.1
    have hs_pos : (0 : ℝ) < ((OMA.S_mo_67673.sample 1 n).card : ℝ) := by
      rw [card_sample, hfloor]
      have hmN : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have : 2 * n ≤ n * (n - 1) := by
          cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
        omega
      exact_mod_cast Nat.choose_pos hmN
    have hlog_prob : Real.log (OMA.S_mo_67673.connectivityProbability 1 n) =
        Real.log ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) -
        Real.log ((OMA.S_mo_67673.sample 1 n).card : ℝ) := by
      unfold OMA.S_mo_67673.connectivityProbability
      exact Real.log_div hc_pos.ne' hs_pos.ne'
    have hlog_c : Real.log ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) ≤ (n : ℝ) * Real.log n := by
      have h1 : ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) ≤ (n : ℝ) ^ n := by
        exact_mod_cast hconn.2
      have h2 := Real.log_le_log hc_pos h1
      rwa [Real.log_pow] at h2
    rw [hlog_prob, div_le_iff₀ hn_pos]
    dsimp only [hi]
    have hmul : (Real.log 2 - 1 + 9 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n) * (n : ℝ) =
        (n : ℝ) * (Real.log 2 - 1) + 9 + Real.log ((n : ℝ) + 1) := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne']; ring
    rw [hmul]
    linarith

/-! ### Part 4 for c = 1 -/

private lemma part4_eq_one_term_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hk_half : (n : ℝ) / 2 ≤ (k : ℝ)) :
    ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k k).card : ℝ) ≤
      (n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) := by
  have hDF_r := card_DF_real hk1 hkn
  have hmd : ((minDeg2Graphs k k).card : ℝ) ≤ (k ! : ℝ) := by
    exact_mod_cast card_minDeg2Graphs_diag_le k
  have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnk_fac_pos : (0 : ℝ) < ((n - k) ! : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hprod_le : ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k k).card : ℝ) ≤
      ((n ! : ℝ) / ((n - k) ! : ℝ)) * (n : ℝ) ^ (n - k) := by
    rw [hDF_r]
    have h1 : (n : ℝ) ^ (n - k) * (k : ℝ) * (n.choose k : ℝ) / (n : ℝ) *
        ((minDeg2Graphs k k).card : ℝ) ≤
        (n : ℝ) ^ (n - k) * (k : ℝ) * (n.choose k : ℝ) / (n : ℝ) * (k ! : ℝ) :=
      mul_le_mul_of_nonneg_left hmd (by positivity)
    have h2 : (n.choose k : ℝ) * (k ! : ℝ) = (n ! : ℝ) / ((n - k) ! : ℝ) := by
      rw [eq_div_iff hnk_fac_pos.ne']; linarith
    have hkn_r : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    calc ((n : ℝ) ^ (n - k) * (k : ℝ) * (n.choose k : ℝ) / (n : ℝ)) *
          ((minDeg2Graphs k k).card : ℝ)
        ≤ ((n : ℝ) ^ (n - k) * (k : ℝ) * (n.choose k : ℝ) / (n : ℝ)) * (k ! : ℝ) := h1
      _ = ((k : ℝ) / (n : ℝ)) * (((n.choose k : ℝ) * (k ! : ℝ)) * (n : ℝ) ^ (n - k)) := by ring
      _ ≤ 1 * (((n.choose k : ℝ) * (k ! : ℝ)) * (n : ℝ) ^ (n - k)) :=
          mul_le_mul_of_nonneg_right hkn_r (by positivity)
      _ = ((n ! : ℝ) / ((n - k) ! : ℝ)) * (n : ℝ) ^ (n - k) := by rw [one_mul, h2]
  have hpos_lhs : (0 : ℝ) < ((n ! : ℝ) / ((n - k) ! : ℝ)) * (n : ℝ) ^ (n - k) := by positivity
  have hlog_bound : Real.log (((n ! : ℝ) / ((n - k) ! : ℝ)) * (n : ℝ) ^ (n - k)) ≤
      Real.log ((n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hnk_fac_pos.ne',
      Real.log_pow, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]
    have hu := log_factorial_upper n
    have hl := log_factorial_lower (n - k)
    have hsub_r : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hcore : -((k : ℝ)) + ((n - k : ℕ) : ℝ) * (Real.log n - Real.log ((n - k : ℕ) : ℝ)) ≤
        -(1 / 10 : ℝ) * (n : ℝ) := by
      by_cases hkn_eq : k = n
      · subst hkn_eq; simp; linarith
      · have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
          have : 0 < n - k := by omega
          exact_mod_cast this
        let t : ℝ := ((n - k : ℕ) : ℝ) / (n : ℝ)
        have ht_pos : 0 < t := div_pos hnk_pos hn_pos
        have ht_le : t ≤ 1 / 2 := by
          dsimp only [t]; rw [div_le_iff₀ hn_pos, hsub_r]; linarith
        have hlog_inv : Real.log (n : ℝ) - Real.log ((n - k : ℕ) : ℝ) = Real.log (1 / t) := by
          rw [one_div, Real.log_inv, show Real.log t = Real.log ((n - k : ℕ) : ℝ) - Real.log n from
            Real.log_div hnk_pos.ne' hn_pos.ne']
          ring
        have h1t : Real.log (1 / t) ≤ Real.log 2 + 1 / (2 * t) - 1 := by
          have h2t_pos : 0 < 1 / (2 * t) := by positivity
          have hle := Real.log_le_sub_one_of_pos h2t_pos
          have heq : 1 / t = 2 * (1 / (2 * t)) := by field_simp
          rw [heq, Real.log_mul (by positivity) h2t_pos.ne']
          linarith
        have hmul_t : t * Real.log (1 / t) ≤ t * Real.log 2 + 1 / 2 - t := by
          have h1 := mul_le_mul_of_nonneg_left h1t ht_pos.le
          have h2 : t * (Real.log 2 + 1 / (2 * t) - 1) = t * Real.log 2 + 1 / 2 - t := by
            rw [mul_sub, mul_add]
            have : t * (1 / (2 * t)) = 1 / 2 := by field_simp
            linarith
          linarith
        have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hrate : -(1 - t) + t * Real.log (1 / t) ≤ -(1 / 10 : ℝ) := by nlinarith
        have hlhs : -((k : ℝ)) + ((n - k : ℕ) : ℝ) * (Real.log n - Real.log ((n - k : ℕ) : ℝ)) =
            (n : ℝ) * (-(1 - t) + t * Real.log (1 / t)) := by
          rw [hlog_inv]
          have htn : t * (n : ℝ) = ((n - k : ℕ) : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
          have h1tn : (1 - t) * (n : ℝ) = (k : ℝ) := by linarith
          nlinarith
        rw [hlhs]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hrate hn_pos.le
    linarith
  exact hprod_le.trans ((Real.log_le_log_iff hpos_lhs (by positivity)).mp hlog_bound)

lemma part4_eq_one : ∃ b : ℝ, 0 < b ∧ Tendsto (OMA.S_mo_67673.bridgeProbability 1 b) atTop (𝓝 1) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  -- For n ≥ 10, connected graphs with ≤ n/2 bridges have 2-core size k ≥ n/2
  have hbad_tendsto : Tendsto (fun n : ℕ =>
      1 - OMA.S_mo_67673.bridgeProbability 1 (1 / 2) n) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun n : ℕ =>
        Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ 5 * Real.exp 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 5 * Real.exp (-(1 / 10 : ℝ) * x)) atTop (𝓝 0) := by
        have hpos : (0 : ℝ) < 1 / 10 := by norm_num
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
        have hcomp := h.comp (tendsto_id.const_mul_atTop hpos)
        have heq : (fun x : ℝ => x ^ 5 * Real.exp (-(1 / 10 : ℝ) * x)) =
            fun x : ℝ => (10 : ℝ) ^ 5 * (((1 / 10 : ℝ) * x) ^ 5 * Real.exp (-((1 / 10 : ℝ) * x))) := by
          ext x; ring_nf
        rw [heq]
        simpa using (tendsto_const_nhds (x := (10 : ℝ) ^ 5)).mul hcomp
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).mul (tendsto_const_nhds (x := 2 * Real.exp 1))
      simp only [zero_mul] at h2
      refine h2.congr fun n => by dsimp only [Function.comp_apply]; ring
    refine squeeze_zero' ?_ ?_ h_exp
    · filter_upwards [eventually_ge_atTop 5] with n hn
      unfold OMA.S_mo_67673.bridgeProbability
      have hle : ((OMA.S_mo_67673.connectedSample 1 n).filter
          fun G => (1 / 2 : ℝ) * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card ≤
          (OMA.S_mo_67673.connectedSample 1 n).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hpos : (0 : ℝ) < ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) := by
        have := (card_connectedSample_one_bounds hn).1
        have h0 : 0 < n ^ (n - 3) := pow_pos (by omega) _
        exact_mod_cast lt_of_lt_of_le h0 this
      have hdiv : (((OMA.S_mo_67673.connectedSample 1 n).filter
          fun G => (1 / 2 : ℝ) * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card : ℝ) /
          ((OMA.S_mo_67673.connectedSample 1 n).card : ℝ) ≤ 1 := by
        rw [div_le_one hpos]
        exact_mod_cast hle
      linarith
    · filter_upwards [eventually_ge_atTop 10] with n hn
      have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
      let graphs := OMA.S_mo_67673.connectedSample 1 n
      let bad := graphs.filter fun G => ¬ ((1 / 2 : ℝ) * n < (OMA.S_mo_67673.bridgeCount G : ℝ))
      have hpos : (0 : ℝ) < (graphs.card : ℝ) := by
        have := (card_connectedSample_one_bounds (by omega : 5 ≤ n)).1
        have h0 : 0 < n ^ (n - 3) := pow_pos (by omega) _
        exact_mod_cast lt_of_lt_of_le h0 this
      have h1sub : 1 - OMA.S_mo_67673.bridgeProbability 1 (1 / 2) n =
          (bad.card : ℝ) / (graphs.card : ℝ) := by
        unfold OMA.S_mo_67673.bridgeProbability
        have hsum : ((graphs.filter fun G => (1 / 2 : ℝ) * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card : ℝ) +
            (bad.card : ℝ) = (graphs.card : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := graphs)
            (fun G => (1 / 2 : ℝ) * n < (OMA.S_mo_67673.bridgeCount G : ℝ))
        rw [eq_div_iff hpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        linarith
      rw [h1sub]
      let KRange : Finset ℕ := (Finset.range (n + 1)).filter fun k : ℕ => 1 ≤ k ∧ (n : ℝ) / 2 ≤ (k : ℝ)
      have hbad_sub : bad ⊆ KRange.biUnion fun k => graphs.filter fun G => (twoCore G).card = k := by
        intro G hG
        simp only [bad, Finset.mem_filter] at hG
        have hG_mem := hG.1
        simp only [graphs, OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
          Finset.mem_univ, true_and, hfloor] at hG_mem
        have hne : (twoCore G).Nonempty := twoCore_nonempty_of_connected_ge hG_mem.2 (by omega)
        have hbr := sub_twoCore_card_le_bridgeCount G hG_mem.2 hne
        have hkle : (twoCore G).card ≤ n := by
          calc (twoCore G).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        have hbr_le : (OMA.S_mo_67673.bridgeCount G : ℝ) ≤ (1 / 2 : ℝ) * n := le_of_not_gt hG.2
        have hk_ge : (n : ℝ) / 2 ≤ ((twoCore G).card : ℝ) := by
          have hsub_r : ((n - (twoCore G).card : ℕ) : ℝ) = (n : ℝ) - ((twoCore G).card : ℝ) :=
            Nat.cast_sub hkle
          have hbr_r : ((n - (twoCore G).card : ℕ) : ℝ) ≤ (OMA.S_mo_67673.bridgeCount G : ℝ) := by
            exact_mod_cast hbr
          linarith
        rw [Finset.mem_biUnion]
        refine ⟨(twoCore G).card, ?_, Finset.mem_filter.mpr ⟨hG.1, rfl⟩⟩
        simp only [KRange, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Finset.card_pos.mpr hne, hk_ge⟩
      have hbad_le : (bad.card : ℝ) ≤ ∑ k ∈ KRange,
          ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k k).card : ℝ) := by
        have h1 : bad.card ≤ ∑ k ∈ KRange, (graphs.filter fun G => (twoCore G).card = k).card :=
          (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
        have h2 : ∑ k ∈ KRange, (graphs.filter fun G => (twoCore G).card = k).card ≤
            ∑ k ∈ KRange, (DF n (n - k)).card * (minDeg2Graphs k k).card := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [KRange, Finset.mem_filter, Finset.mem_range] at hk
          have hle := card_connectedSample_twoCore_eq_le (1 : ℝ) (n := n) (k := k) hk.2.1 (by omega)
          rw [hfloor, show n - (n - k) = k by omega] at hle
          exact hle
        exact_mod_cast h1.trans h2
      have hterm_le : ∀ k ∈ KRange,
          ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k k).card : ℝ) ≤
            (n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) := by
        intro k hk
        simp only [KRange, Finset.mem_filter, Finset.mem_range] at hk
        exact part4_eq_one_term_bound hk.2.1 (by omega) hk.2.2
      have hKcard : (KRange.card : ℝ) ≤ (n : ℝ) := by
        have hsub : KRange ⊆ (Finset.range (n + 1)).erase 0 := by
          intro k hk
          simp only [KRange, Finset.mem_filter, Finset.mem_range] at hk
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hk.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hle
        exact_mod_cast hle
      have hsum_le : (bad.card : ℝ) ≤
          (n : ℝ) * ((n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by
        have hM_nn : (0 : ℝ) ≤ (n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) := by
          positivity
        calc (bad.card : ℝ)
            ≤ ∑ k ∈ KRange, ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k k).card : ℝ) := hbad_le
          _ ≤ ∑ _ ∈ KRange, ((n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) :=
              Finset.sum_le_sum hterm_le
          _ = (KRange.card : ℝ) * ((n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((n : ℝ) ^ n * ((n : ℝ) + 1) * Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hKcard hM_nn
      have hgraphs_ge : ((n : ℝ) ^ (n - 3)) ≤ (graphs.card : ℝ) := by
        exact_mod_cast (card_connectedSample_one_bounds (by omega : 5 ≤ n)).1
      have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3 := by
        rw [← pow_add]; congr 1; omega
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      rw [div_le_iff₀ hpos]
      have hstep1 : (n : ℝ) * ((n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * Real.exp 1 *
            Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) ≤
          (n : ℝ) * ((n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3 * (2 * (n : ℝ)) * Real.exp 1 *
            Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by
        have hA : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3) * (Real.exp 1 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hn1_le hA
        linarith
      have hcoeff_nn : (0 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ 5 * Real.exp 1) := by
        positivity
      calc (bad.card : ℝ)
          ≤ (n : ℝ) * ((n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * Real.exp 1 *
              Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := by rw [← hpow_n]; exact hsum_le
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (n - 3) * (n : ℝ) ^ 3 * (2 * (n : ℝ)) * Real.exp 1 *
              Real.exp (-(1 / 10 : ℝ) * (n : ℝ))) := hstep1
        _ = (Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ 5 * Real.exp 1)) * (n : ℝ) ^ (n - 3) := by
            ring
        _ ≤ (Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) * (2 * (n : ℝ) ^ 5 * Real.exp 1)) * (graphs.card : ℝ) :=
            mul_le_mul_of_nonneg_left hgraphs_ge hcoeff_nn
  have h1 : Tendsto (fun n : ℕ => 1 - (1 - OMA.S_mo_67673.bridgeProbability 1 (1 / 2) n))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hbad_tendsto
  simpa using h1

/-! ### Analytic setup for c > 1: existence of y, rate function g(α), and Part 3 Upper Bound -/

lemma exists_y_spec {c : ℝ} (hc : 1 < c) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ 2 * c * y = Real.log ((1 + y) / (1 - y)) := by
  let psi : ℝ → ℝ := fun t => 2 * c * t - Real.log ((1 + t) / (1 - t))
  let t1 : ℝ := (c - 1) / (2 * c)
  let t2 : ℝ := (Real.exp (2 * c) - 1) / (Real.exp (2 * c) + 1)
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have ht1_lt : t1 < 1 := by
    dsimp [t1]; rw [div_lt_one (by positivity)]; linarith
  have hexp_gt : 1 < Real.exp (2 * c) := Real.one_lt_exp_iff.mpr (by positivity)
  have ht2_pos : 0 < t2 := by dsimp [t2]; apply div_pos <;> linarith
  have ht2_lt : t2 < 1 := by
    dsimp [t2]; rw [div_lt_one (by positivity)]; linarith
  have hpsi1 : 0 < psi t1 := by
    dsimp only [psi]
    have h1sub : 1 - t1 = (c + 1) / (2 * c) := by dsimp [t1]; field_simp; ring
    have hpos : 0 < (1 + t1) / (1 - t1) := div_pos (by linarith) (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : (1 + t1) / (1 - t1) - 1 = 2 * t1 / (1 - t1) := by
      have : 1 - t1 ≠ 0 := by linarith
      field_simp; ring
    have hlt : 2 * t1 / (1 - t1) < 2 * c * t1 := by
      rw [h1sub]
      have h1 : 2 * t1 / ((c + 1) / (2 * c)) = 4 * c * t1 / (c + 1) := by field_simp; ring
      rw [h1, div_lt_iff₀ (by positivity)]
      have : 0 < c * t1 := by positivity
      nlinarith
    linarith
  have hpsi2 : psi t2 < 0 := by
    dsimp only [psi]
    have hratio : (1 + t2) / (1 - t2) = Real.exp (2 * c) := by
      dsimp only [t2]
      have hd : Real.exp (2 * c) + 1 ≠ 0 := by positivity
      have h1 : 1 + (Real.exp (2 * c) - 1) / (Real.exp (2 * c) + 1) =
          2 * Real.exp (2 * c) / (Real.exp (2 * c) + 1) := by field_simp; ring
      have h2 : 1 - (Real.exp (2 * c) - 1) / (Real.exp (2 * c) + 1) =
          2 / (Real.exp (2 * c) + 1) := by field_simp; ring
      rw [h1, h2]
      field_simp
    rw [hratio, Real.log_exp]
    nlinarith
  have hcont : ContinuousOn psi (Set.uIcc t1 t2) := by
    have hsub : Set.uIcc t1 t2 ⊆ Set.Ioo 0 1 := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    refine (continuousOn_const.mul continuousOn_id).sub ?_
    refine ContinuousOn.log ?_ (fun t ht => ?_)
    · exact (continuousOn_const.add continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) (fun t ht => by
          have := hsub ht; linarith [this.2])
    · have := hsub ht
      exact (div_pos (by linarith [this.1]) (by linarith [this.2])).ne'
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (psi t1) (psi t2) := by
    rw [Set.mem_uIcc]; right; exact ⟨le_of_lt hpsi2, le_of_lt hpsi1⟩
  obtain ⟨y, hy_mem, hpsiy⟩ := intermediate_value_uIcc hcont h0_mem
  have hy_oo : y ∈ Set.Ioo 0 1 := by
    rw [Set.mem_uIcc] at hy_mem
    rcases hy_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨y, hy_oo.1, hy_oo.2, sub_eq_zero.mp hpsiy⟩

def alphaStar (c y : ℝ) : ℝ := 1 - c * (1 - y)

lemma exp_two_c_y {c y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    Real.exp (2 * c * y) = (1 + y) / (1 - y) := by
  rw [heq, Real.exp_log (div_pos (by linarith) (by linarith))]

lemma exp_sub_one_sub_eq {c y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    Real.exp (2 * c * y) - 1 - 2 * c * y = 2 * y * alphaStar c y / (1 - y) := by
  rw [exp_two_c_y hy0 hy1 heq, alphaStar]
  have h1y : 1 - y ≠ 0 := by linarith
  field_simp
  ring

lemma alphaStar_mem_Ioo {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    0 < alphaStar c y ∧ alphaStar c y < 1 := by
  constructor
  · have hx_pos : 0 < 2 * c * y := by positivity
    have hsum : 1 + 2 * c * y + (2 * c * y) ^ 2 / 2 < Real.exp (2 * c * y) := by
      have h3 := Real.sum_le_exp_of_nonneg hx_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      have h4 := Real.sum_le_exp_of_nonneg hx_pos.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      have hcube : 0 < (2 * c * y) ^ 3 / 6 := by positivity
      linarith
    have hpos : 0 < Real.exp (2 * c * y) - 1 - 2 * c * y := by nlinarith
    rw [exp_sub_one_sub_eq hy0 hy1 heq] at hpos
    have h1y : 0 < 1 - y := by linarith
    have h2y : 0 < 2 * y := by positivity
    have hmul : 0 < 2 * y * alphaStar c y := (div_pos_iff_of_pos_right h1y).mp hpos
    exact pos_of_mul_pos_right hmul h2y.le
  · unfold alphaStar
    nlinarith

def rateG (c y α : ℝ) : ℝ :=
  -α * Real.log α - (1 - α) * Real.log (1 - α) +
  (c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) +
  α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) -
  2 * (c - 1 + α) * Real.log (2 * c * y) +
  c * Real.log (2 * c) - c

lemma rateG_alphaStar_eq {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    rateG c y (alphaStar c y) = Real.log (OMA.S_mo_67673.connectivityBase c y) := by
  have ha := alphaStar_mem_Ioo hc hy0 hy1 heq
  have ha0 : 0 < alphaStar c y := ha.1
  have ha1 : alphaStar c y < 1 := ha.2
  have h1y : 0 < 1 - y := by linarith
  have h1py : 0 < 1 + y := by linarith
  have hsub : 1 - alphaStar c y = c * (1 - y) := by unfold alphaStar; ring
  have hmp : c - 1 + alphaStar c y = c * y := by unfold alphaStar; ring
  have hexp := exp_sub_one_sub_eq hy0 hy1 heq
  unfold rateG OMA.S_mo_67673.connectivityBase
  rw [hsub, hmp, hexp]
  have hlog_exp : Real.log (2 * y * alphaStar c y / (1 - y)) =
      Real.log 2 + Real.log y + Real.log (alphaStar c y) - Real.log (1 - y) := by
    rw [Real.log_div (by positivity) h1y.ne', Real.log_mul (by positivity) ha0.ne',
      Real.log_mul (by positivity) hy0.ne']
  have hlog_c1y : Real.log (c * (1 - y)) = Real.log c + Real.log (1 - y) :=
    Real.log_mul (by positivity) h1y.ne'
  have hlog_2cy : Real.log (2 * (c * y)) = Real.log 2 + Real.log c + Real.log y := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hy0.ne']; ring
  have hlog_2cy' : Real.log (2 * c * y) = Real.log 2 + Real.log c + Real.log y := by
    rw [mul_assoc]; exact hlog_2cy
  have hlog_2c : Real.log (2 * c) = Real.log 2 + Real.log c :=
    Real.log_mul (by positivity) (by positivity)
  have hlog_rhs : Real.log (2 * Real.exp (-c * (1 - y)) * Real.rpow y (1 - c) / (1 + y)) =
      Real.log 2 - c * (1 - y) + (1 - c) * Real.log y - Real.log (1 + y) := by
    have hrp_pos : 0 < Real.rpow y (1 - c) := Real.rpow_pos_of_pos hy0 (1 - c)
    have hnum_pos : 0 < 2 * Real.exp (-c * (1 - y)) * Real.rpow y (1 - c) := by positivity
    rw [Real.log_div hnum_pos.ne' h1py.ne',
      Real.log_mul (by positivity) hrp_pos.ne',
      Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_exp, show Real.rpow y (1 - c) = y ^ (1 - c) from rfl, Real.log_rpow hy0]
    ring
  have hlog_1y : -Real.log (1 - y) = 2 * c * y - Real.log (1 + y) := by
    have := heq
    rw [Real.log_div h1py.ne' h1y.ne'] at this
    linarith
  rw [hlog_exp, hlog_c1y, hlog_2cy, hlog_2cy', hlog_2c, hlog_rhs]
  unfold alphaStar
  linarith

lemma continuousOn_rateG {c y : ℝ} (hc : 1 < c) :
    ContinuousOn (rateG c y) (Set.Icc 0 1) := by
  unfold rateG
  have h1 : ContinuousOn (fun α : ℝ => -α * Real.log α) (Set.Icc 0 1) := by
    have := Real.continuous_mul_log.neg.continuousOn (s := Set.Icc 0 1)
    refine this.congr fun α _ => by simp [Pi.neg_apply]
  have h2 : ContinuousOn (fun α : ℝ => (1 - α) * Real.log (1 - α)) (Set.Icc 0 1) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn (s := Set.Icc 0 1)
  have h3 : ContinuousOn (fun α : ℝ => (c - 1 + α) * Real.log (2 * (c - 1 + α))) (Set.Icc 0 1) := by
    refine (continuousOn_const.add continuousOn_id).mul ?_
    refine ContinuousOn.log (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
    intro α hα
    have : 0 ≤ α := hα.1
    linarith
  have h4 : ContinuousOn (fun α : ℝ => c - 1 + α) (Set.Icc 0 1) :=
    continuousOn_const.add continuousOn_id
  have h5 : ContinuousOn (fun α : ℝ => α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y)) (Set.Icc 0 1) :=
    continuousOn_id.mul continuousOn_const
  have h6 : ContinuousOn (fun α : ℝ => 2 * (c - 1 + α) * Real.log (2 * c * y)) (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul continuousOn_const
  exact ((((((h1.sub h2).add h3).sub h4).add h5).sub h6).add continuousOn_const).sub continuousOn_const

lemma hasDerivAt_rateG {c y α : ℝ} (hc : 1 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (rateG c y)
      (-Real.log α + Real.log (1 - α) + Real.log (2 * (c - 1 + α)) +
        Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) - 2 * Real.log (2 * c * y)) α := by
  have h1a : 0 < 1 - α := by linarith
  have hmp : 0 < c - 1 + α := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log α - 1) α := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) α := (hasDerivAt_id α).neg
    refine (hneg.mul (Real.hasDerivAt_log hα0.ne')).congr_deriv ?_
    rw [neg_mul, one_mul, neg_mul, mul_inv_cancel₀ hα0.ne']; ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - α) - 1) α := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) α :=
      ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - α)⁻¹ * (-1)) α :=
      (Real.hasDerivAt_log h1a.ne').comp α hsub
    refine (hsub.mul hlog).congr_deriv ?_
    rw [neg_mul, one_mul, mul_neg, mul_one, mul_neg, mul_inv_cancel₀ h1a.ne']; ring
  have hd3 : HasDerivAt (fun t : ℝ => (c - 1 + t) * Real.log (2 * (c - 1 + t)))
      (Real.log (2 * (c - 1 + α)) + 1) α := by
    have hlin : HasDerivAt (fun t : ℝ => c - 1 + t) 1 α :=
      ((hasDerivAt_const α (c - 1)).add (hasDerivAt_id α)).congr_deriv (by ring)
    have h2lin : HasDerivAt (fun t : ℝ => 2 * (c - 1 + t)) 2 α :=
      (hlin.const_mul (2 : ℝ)).congr_deriv (by ring)
    have h2mp_ne : (2 * (c - 1 + α) : ℝ) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun t : ℝ => Real.log (2 * (c - 1 + t))) (2 / (2 * (c - 1 + α))) α :=
      h2lin.log h2mp_ne
    refine (hlin.mul hlog).congr_deriv ?_
    rw [one_mul, mul_div_assoc', mul_comm (c - 1 + α) 2,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_self hmp.ne']
  have hd4 : HasDerivAt (fun t : ℝ => c - 1 + t) 1 α :=
    ((hasDerivAt_const α (c - 1)).add (hasDerivAt_id α)).congr_deriv (by ring)
  have hd5 : HasDerivAt (fun t : ℝ => t * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y))
      (Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y)) α :=
    ((hasDerivAt_id α).mul_const (Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y))).congr_deriv (by ring)
  have hd6 : HasDerivAt (fun t : ℝ => 2 * (c - 1 + t) * Real.log (2 * c * y))
      (2 * Real.log (2 * c * y)) α := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * (c - 1 + t)) 2 α :=
      (((hasDerivAt_const α (c - 1)).add (hasDerivAt_id α)).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact hlin.mul_const _
  have hd := ((((((hd1.sub hd2).add hd3).sub hd4).add hd5).sub hd6).add
    (hasDerivAt_const α (c * Real.log (2 * c)))).sub (hasDerivAt_const α c)
  exact hd.congr_deriv (by ring)

lemma rateG_strictMono_and_strictAnti {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    StrictMonoOn (rateG c y) (Set.Icc 0 (alphaStar c y)) ∧
    StrictAntiOn (rateG c y) (Set.Icc (alphaStar c y) 1) := by
  have ha := alphaStar_mem_Ioo hc hy0 hy1 heq
  have ha0 : 0 < alphaStar c y := ha.1
  have ha1 : alphaStar c y < 1 := ha.2
  have h1y : 0 < 1 - y := by linarith
  have hE_eq := exp_sub_one_sub_eq hy0 hy1 heq
  have hE_pos : 0 < Real.exp (2 * c * y) - 1 - 2 * c * y := by rw [hE_eq]; positivity
  -- Helper: expression for derivative at α ∈ (0, 1)
  have hderiv_eq : ∀ α : ℝ, 0 < α → α < 1 →
      deriv (rateG c y) α =
        Real.log (((1 - α) * ((c - 1) / α + 1)) / ((1 - alphaStar c y) * ((c - 1) / alphaStar c y + 1))) := by
    intro α hα0 hα1
    rw [(hasDerivAt_rateG hc hα0 hα1).deriv]
    have h1a : 0 < 1 - α := by linarith
    have hmp : 0 < c - 1 + α := by linarith
    have hlhs_eq : -Real.log α + Real.log (1 - α) + Real.log (2 * (c - 1 + α)) +
        Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) - 2 * Real.log (2 * c * y) =
        Real.log (((1 - α) * (2 * (c - 1 + α)) * (Real.exp (2 * c * y) - 1 - 2 * c * y)) /
          (α * (2 * c * y) ^ 2)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hE_pos.ne',
        Real.log_mul h1a.ne' (by positivity),
        Real.log_mul hα0.ne' (by positivity),
        Real.log_pow]
      ring
    rw [hlhs_eq]
    congr 1
    rw [hE_eq]
    have h1as : 1 - alphaStar c y = c * (1 - y) := by unfold alphaStar; ring
    have hmp_s : c - 1 + alphaStar c y = c * y := by unfold alphaStar; ring
    have hdenom : (1 - alphaStar c y) * ((c - 1) / alphaStar c y + 1) =
        c * (1 - y) * (c * y) / alphaStar c y := by
      rw [h1as]
      have : (c - 1) / alphaStar c y + 1 = (c - 1 + alphaStar c y) / alphaStar c y := by
        field_simp
      rw [this, hmp_s]
      ring
    rw [hdenom]
    have hnum : (1 - α) * ((c - 1) / α + 1) = (1 - α) * (c - 1 + α) / α := by field_simp
    rw [hnum]
    field_simp
  have hc1_pos : 0 < c - 1 := by linarith
  have hdec : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (1 - b) * ((c - 1) / b + 1) < (1 - a) * ((c - 1) / a + 1) := by
    intro a b ha0 hab hb1
    have hb0 : 0 < b := lt_trans ha0 hab
    have h1 : 0 < 1 - b := by linarith
    have h2 : 1 - b < 1 - a := by linarith
    have h3 : 0 < (c - 1) / b + 1 := by positivity
    have h4 : (c - 1) / b + 1 < (c - 1) / a + 1 := by
      have : (c - 1) / b < (c - 1) / a := div_lt_div_of_pos_left hc1_pos ha0 hab
      linarith
    exact mul_lt_mul'' h2 h4 h1.le h3.le
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (alphaStar c y))
      ((continuousOn_rateG hc).mono (Set.Icc_subset_Icc_right ha1.le)) ?_
    intro α hα
    rw [interior_Icc] at hα
    rw [hderiv_eq α hα.1 (lt_trans hα.2 ha1)]
    refine Real.log_pos ?_
    rw [one_lt_div (by
      have : 0 < 1 - alphaStar c y := by linarith
      have : 0 < (c - 1) / alphaStar c y + 1 := by positivity
      positivity)]
    exact hdec hα.1 hα.2 ha1
  · refine strictAntiOn_of_deriv_neg (convex_Icc (alphaStar c y) 1)
      ((continuousOn_rateG hc).mono (Set.Icc_subset_Icc_left ha0.le)) ?_
    intro α hα
    rw [interior_Icc] at hα
    have hα0 : 0 < α := lt_trans ha0 hα.1
    have hα1 : α < 1 := hα.2
    rw [hderiv_eq α hα0 hα1]
    refine Real.log_neg ?_ ?_
    · have : 0 < 1 - α := by linarith
      have : 0 < 1 - alphaStar c y := by linarith
      have : 0 < (c - 1) / α + 1 := by positivity
      have : 0 < (c - 1) / alphaStar c y + 1 := by positivity
      positivity
    · rw [div_lt_one (by
        have : 0 < 1 - alphaStar c y := by linarith
        have : 0 < (c - 1) / alphaStar c y + 1 := by positivity
        positivity)]
      exact hdec ha0 hα.1 hα.2

lemma rateG_le_alphaStar {c y α : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    rateG c y α ≤ rateG c y (alphaStar c y) := by
  have ha := alphaStar_mem_Ioo hc hy0 hy1 heq
  have ⟨hmono, hanti⟩ := rateG_strictMono_and_strictAnti hc hy0 hy1 heq
  rcases le_or_gt α (alphaStar c y) with hle | hgt
  · exact hmono.monotoneOn ⟨hα0, hle⟩ ⟨ha.1.le, le_rfl⟩ hle
  · exact hanti.antitoneOn ⟨le_rfl, ha.2.le⟩ ⟨hgt.le, hα1⟩ hgt.le

/-! ### Uniform term-by-term upper bound for c > 1 -/

lemma log_choose_rate_id {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (k : ℝ) * Real.log k - ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ) =
      (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have h1sub : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [hsub]; field_simp
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkn : k = n
    · subst hkn; simp [div_self hn_pos.ne']
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
        have : 0 < n - k := by omega
        exact_mod_cast this
      rw [h1sub, Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hnk_pos.ne' hn_pos.ne']
      field_simp
      rw [hsub]
      ring

lemma abs_mul_log_sub_le {a b t1 t2 : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (ht1 : t1 ∈ Set.Icc a b) (ht2 : t2 ∈ Set.Icc a b) :
    |t1 * Real.log (2 * t1) - t2 * Real.log (2 * t2)| ≤
      (max |Real.log (2 * a) + 1| |Real.log (2 * b) + 1|) * |t1 - t2| := by
  let f : ℝ → ℝ := fun t => t * Real.log (2 * t)
  let C : ℝ := max |Real.log (2 * a) + 1| |Real.log (2 * b) + 1|
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (Real.log (2 * t) + 1) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t :=
      ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
    have h2t_ne : (2 * t : ℝ) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun x : ℝ => Real.log (2 * x)) ((2 * t)⁻¹ * 2) t :=
      (Real.hasDerivAt_log h2t_ne).comp t h2t
    refine ((hasDerivAt_id t).mul hlog).congr_deriv ?_
    dsimp only [id_eq]
    rw [one_mul, mul_inv_rev, mul_assoc, mul_comm (2 : ℝ)⁻¹, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      mul_one, mul_inv_cancel₀ ht_pos.ne']
  have hbound : ∀ t ∈ Set.Icc a b, ‖Real.log (2 * t) + 1‖ ≤ C := by
    intro t ht
    rw [Real.norm_eq_abs]
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hlo : Real.log (2 * a) + 1 ≤ Real.log (2 * t) + 1 := by
      have := Real.log_le_log (by positivity) (by linarith [ht.1] : 2 * a ≤ 2 * t)
      linarith
    have hhi : Real.log (2 * t) + 1 ≤ Real.log (2 * b) + 1 := by
      have := Real.log_le_log (by positivity) (by linarith [ht.2] : 2 * t ≤ 2 * b)
      linarith
    rw [abs_le]
    constructor
    · have : -|Real.log (2 * a) + 1| ≤ Real.log (2 * a) + 1 := neg_abs_le _
      have : -C ≤ -|Real.log (2 * a) + 1| := neg_le_neg (le_max_left _ _)
      linarith
    · have : Real.log (2 * b) + 1 ≤ |Real.log (2 * b) + 1| := le_abs_self _
      have : |Real.log (2 * b) + 1| ≤ C := le_max_right _ _
      linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc a b) ht2 ht1
  simpa [f, Real.norm_eq_abs] using hlip

private lemma part3_gamma_diff_bound {c x n_r γ α μ : ℝ}
    (hc : 1 < c) (hn_pos : 0 < n_r)
    (hn_gt1 : 2 / (c - 1) < n_r)
    (hγ_diff : |γ - c| ≤ 1 / n_r)
    (hγ_le : γ ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ_eq : μ = γ - 1 + α) :
    n_r * (μ * Real.log (2 * μ) - μ - 2 * μ * Real.log x + γ * Real.log (2 * γ) - γ) -
      n_r * ((c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) -
        2 * (c - 1 + α) * Real.log x + c * Real.log (2 * c) - c) ≤
      2 * (max |Real.log (2 * ((c - 1) / 2)) + 1| |Real.log (2 * (c + 1)) + 1|) +
        2 + 2 * |Real.log x| := by
  let a0 : ℝ := (c - 1) / 2
  let b0 : ℝ := c + 1
  let L1 : ℝ := max |Real.log (2 * a0) + 1| |Real.log (2 * b0) + 1|
  have ha0 : 0 < a0 := by dsimp [a0]; linarith
  have hab0 : a0 ≤ b0 := by dsimp [a0, b0]; linarith
  have h1 : 1 / n_r < (c - 1) / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    have : 2 < n_r * (c - 1) := (div_lt_iff₀ (by linarith)).mp hn_gt1
    linarith
  have hγ_lo : c - 1 / n_r ≤ γ := by have := (abs_le.mp hγ_diff).1; linarith
  have hγ_in : γ ∈ Set.Icc a0 b0 := ⟨by dsimp [a0]; linarith, by dsimp [b0]; linarith⟩
  have hμ_in : μ ∈ Set.Icc a0 b0 := by
    rw [hμ_eq]; dsimp only [a0, b0]; exact ⟨by linarith, by linarith⟩
  have hmp_in : c - 1 + α ∈ Set.Icc a0 b0 := by dsimp only [a0, b0]; exact ⟨by linarith, by linarith⟩
  have hc_in : c ∈ Set.Icc a0 b0 := by dsimp only [a0, b0]; exact ⟨by linarith, by linarith⟩
  have hlip1 := abs_mul_log_sub_le ha0 hab0 hμ_in hmp_in
  have hlip2 := abs_mul_log_sub_le ha0 hab0 hγ_in hc_in
  have hμ_diff : |μ - (c - 1 + α)| ≤ 1 / n_r := by
    rw [hμ_eq, show γ - 1 + α - (c - 1 + α) = γ - c by ring]; exact hγ_diff
  have hL1_nn : 0 ≤ L1 := le_trans (abs_nonneg _) (le_max_left _ _)
  have hd1 : μ * Real.log (2 * μ) - (c - 1 + α) * Real.log (2 * (c - 1 + α)) ≤ L1 / n_r := by
    have h1' := (abs_le.mp hlip1).2
    have h2' : L1 * |μ - (c - 1 + α)| ≤ L1 * (1 / n_r) := mul_le_mul_of_nonneg_left hμ_diff hL1_nn
    linarith [show L1 * (1 / n_r) = L1 / n_r by ring]
  have hd2 : γ * Real.log (2 * γ) - c * Real.log (2 * c) ≤ L1 / n_r := by
    have h1' := (abs_le.mp hlip2).2
    have h2' : L1 * |γ - c| ≤ L1 * (1 / n_r) := mul_le_mul_of_nonneg_left hγ_diff hL1_nn
    linarith [show L1 * (1 / n_r) = L1 / n_r by ring]
  have hd3 : -μ + (c - 1 + α) ≤ 1 / n_r := by have := (abs_le.mp hμ_diff).1; linarith
  have hd4 : -γ + c ≤ 1 / n_r := by have := (abs_le.mp hγ_diff).1; linarith
  have hd5 : -2 * μ * Real.log x + 2 * (c - 1 + α) * Real.log x ≤ 2 * |Real.log x| / n_r := by
    have h1' : -(2 * (μ - (c - 1 + α)) * Real.log x) ≤ |2 * (μ - (c - 1 + α)) * Real.log x| :=
      neg_le_abs _
    have h2' : |2 * (μ - (c - 1 + α)) * Real.log x| = 2 * |μ - (c - 1 + α)| * |Real.log x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have h3' : 2 * |μ - (c - 1 + α)| * |Real.log x| ≤ 2 * (1 / n_r) * |Real.log x| := by gcongr
    linarith [show 2 * (1 / n_r) * |Real.log x| = 2 * |Real.log x| / n_r by ring]
  have hsum_d : (μ * Real.log (2 * μ) - μ - 2 * μ * Real.log x + γ * Real.log (2 * γ) - γ) -
      ((c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) -
        2 * (c - 1 + α) * Real.log x + c * Real.log (2 * c) - c) ≤
      (2 * L1 + 2 + 2 * |Real.log x|) / n_r := by
    have : (2 * L1 + 2 + 2 * |Real.log x|) / n_r =
        L1 / n_r + L1 / n_r + 1 / n_r + 1 / n_r + 2 * |Real.log x| / n_r := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_d hn_pos.le
  rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
  linarith

private lemma part3_combine_logs {c y n_r k_r nk_r m_r m'_r γ α μ L1 lDF ldf ls E_log : ℝ}
    (hDF : lDF ≤ nk_r * Real.log n_r + n_r * (-α * Real.log α - (1 - α) * Real.log (1 - α)) +
      Real.log (n_r + 1) + 1)
    (hdf : ldf ≤ m'_r * Real.log n_r + n_r * (μ * Real.log (2 * μ)) - m'_r + Real.log (2 * m'_r + 1) + 2)
    (hs : m_r * Real.log n_r + m_r * (1 - Real.log (2 * γ)) -
      2 * c * (2 * c + 2) - Real.log (m_r + 1) - 1 ≤ ls)
    (hsum_logn : nk_r * Real.log n_r + m'_r * Real.log n_r - m_r * Real.log n_r = 0)
    (hm_eq : m_r = n_r * γ) (hm'_eq : m'_r = n_r * μ) (hk_eq : k_r = n_r * α)
    (hdiff_n : n_r * (μ * Real.log (2 * μ) - μ - 2 * μ * Real.log (2 * c * y) + γ * Real.log (2 * γ) - γ) -
      n_r * ((c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) -
        2 * (c - 1 + α) * Real.log (2 * c * y) + c * Real.log (2 * c) - c) ≤
      2 * L1 + 2 + 2 * |Real.log (2 * c * y)|)
    (hlog_n1 : Real.log (n_r + 1) ≤ E_log)
    (hlog_2m'1 : Real.log (2 * m'_r + 1) ≤ E_log)
    (hlog_m1 : Real.log (m_r + 1) ≤ E_log)
    (hlog_nn : 0 ≤ E_log) :
    lDF + ldf + k_r * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) -
      2 * m'_r * Real.log (2 * c * y) - ls ≤
    n_r * rateG c y α +
      (2 * L1 + 2 + 2 * |Real.log (2 * c * y)| + 2 * c * (2 * c + 2) + 5) + 4 * E_log := by
  unfold rateG
  have hrew1 : n_r * (γ * Real.log (2 * γ) - γ) = -m_r * (1 - Real.log (2 * γ)) := by rw [hm_eq]; ring
  have hrew2 : k_r * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) =
      n_r * (α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y)) := by rw [hk_eq]; ring
  have hrew3 : 2 * m'_r * Real.log (2 * c * y) = n_r * (2 * μ * Real.log (2 * c * y)) := by
    rw [hm'_eq]; ring
  have hstep1 : lDF + ldf + k_r * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) -
      2 * m'_r * Real.log (2 * c * y) - ls ≤
      n_r * (-α * Real.log α - (1 - α) * Real.log (1 - α) +
        α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y)) +
      n_r * (μ * Real.log (2 * μ) - μ - 2 * μ * Real.log (2 * c * y) + γ * Real.log (2 * γ) - γ) +
      (Real.log (n_r + 1) + 1 + Real.log (2 * m'_r + 1) + 2 +
        2 * c * (2 * c + 2) + Real.log (m_r + 1) + 1) := by
    linarith [hDF, hdf, hs, hsum_logn, hrew1, hrew2, hrew3, hm'_eq]
  have herr_sum : Real.log (n_r + 1) + 1 + Real.log (2 * m'_r + 1) + 2 +
      2 * c * (2 * c + 2) + Real.log (m_r + 1) + 1 ≤
      2 * c * (2 * c + 2) + 5 + 4 * E_log := by
    linarith [hlog_n1, hlog_2m'1, hlog_m1, hlog_nn]
  have hrate_split : n_r * (-α * Real.log α - (1 - α) * Real.log (1 - α) +
      (c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) +
      α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y) -
      2 * (c - 1 + α) * Real.log (2 * c * y) + c * Real.log (2 * c) - c) =
      n_r * (-α * Real.log α - (1 - α) * Real.log (1 - α) +
        α * Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y)) +
      n_r * ((c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) -
        2 * (c - 1 + α) * Real.log (2 * c * y) + c * Real.log (2 * c) - c) := by ring
  rw [hrate_split]
  linarith [hstep1, herr_sum, hdiff_n]

lemma part3_term_upper_bound {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    ∃ (C : ℝ) (N0 : ℕ), 0 ≤ C ∧
      ∀ n ≥ N0, ∀ k : ℕ, 3 ≤ k → k ≤ n →
        ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) /
          ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
        Real.exp ((n : ℝ) * rateG c y ((k : ℝ) / n) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
  let L1 : ℝ := max |Real.log (2 * ((c - 1) / 2)) + 1| |Real.log (2 * (c + 1)) + 1|
  let x := 2 * c * y
  have hx : 0 < x := by positivity
  let C : ℝ := 2 * L1 + 2 + 2 * |Real.log x| + 2 * c * (2 * c + 2) + 5
  have hC_nonneg : 0 ≤ C := by
    have hL1 : 0 ≤ L1 := le_trans (abs_nonneg _) (le_max_left _ _)
    have : 0 ≤ 2 * c * (2 * c + 2) := by positivity
    have : 0 ≤ |Real.log x| := abs_nonneg _
    dsimp only [C]; linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (max (2 / (c - 1)) (4 * (c + 1)))
  refine ⟨C, max N1 10, hC_nonneg, fun n hn k hk3 hkn => ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : 2 / (c - 1) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN1 (by exact_mod_cast hnN1))
  have hn_gt2 : 4 * (c + 1) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN1 (by exact_mod_cast hnN1))
  let m := ⌊c * (n : ℝ)⌋₊
  have hm_gt : (c * (n : ℝ)) - 1 < (m : ℝ) := Nat.sub_one_lt_floor (c * (n : ℝ))
  have hm_le : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_ge_n : n + 1 ≤ m := by
    have h1 : 2 < (n : ℝ) * (c - 1) := (div_lt_iff₀ (by linarith)).mp hn_gt1
    have h2 : (n : ℝ) + 1 < (m : ℝ) := by linarith
    have : (n + 1 : ℕ) < m := by exact_mod_cast h2
    omega
  let m' := m - (n - k)
  have hm'_pos : 1 ≤ m' := by omega
  have hm'_r : (m' : ℝ) = (m : ℝ) - ((n - k : ℕ) : ℝ) := Nat.cast_sub (by omega)
  have hsample_pos : (0 : ℝ) < ((OMA.S_mo_67673.sample c n).card : ℝ) := by
    rw [card_sample]
    have hmN : m ≤ n.choose 2 := by
      have hN_eq : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h1 : (m : ℝ) ≤ (n.choose 2 : ℝ) := by
        have hNr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have := congrArg (Nat.cast (R := ℝ)) hN_eq
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
          simpa using this
        have h1_mul : 2 * c * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
          have : 2 * c ≤ (n : ℝ) - 1 := by linarith
          exact (mul_le_mul_of_nonneg_right this hn_pos.le).trans_eq (mul_comm _ _)
        linarith
      exact_mod_cast h1
    exact_mod_cast Nat.choose_pos hmN
  have hDF_r := card_DF_real (by omega : 1 ≤ k) hkn
  have hmd := card_minDeg2Graphs_le (k := k) (m' := m') hx
  have hE_pos : 0 < Real.exp x - 1 - x := by
    have ha0_pos : 0 < alphaStar c y := (alphaStar_mem_Ioo hc hy0 hy1 heq).1
    rw [show x = 2 * c * y from rfl, exp_sub_one_sub_eq hy0 hy1 heq]
    have : 0 < 1 - y := by linarith
    positivity
  have hDF_pos : (0 : ℝ) < ((DF n (n - k)).card : ℝ) := by
    rw [hDF_r]
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    positivity
  have hdf_pos : (0 : ℝ) < (doubleFact m' : ℝ) := by exact_mod_cast doubleFact_pos m'
  have hEk_pos : 0 < (Real.exp x - 1 - x) ^ k := pow_pos hE_pos k
  have hx2m_pos : 0 < x ^ (2 * m') := pow_pos hx (2 * m')
  have hmd_rhs_pos : 0 < (doubleFact m' : ℝ) * (Real.exp x - 1 - x) ^ k / x ^ (2 * m') :=
    div_pos (mul_pos hdf_pos hEk_pos) hx2m_pos
  let U : ℝ := ((DF n (n - k)).card : ℝ) *
    ((doubleFact m' : ℝ) * (Real.exp x - 1 - x) ^ k / x ^ (2 * m')) /
    ((OMA.S_mo_67673.sample c n).card : ℝ)
  have hU_ge : ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k m').card : ℝ) /
      ((OMA.S_mo_67673.sample c n).card : ℝ) ≤ U :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmd hDF_pos.le) hsample_pos.le
  have hU_pos : 0 < U := div_pos (mul_pos hDF_pos hmd_rhs_pos) hsample_pos
  refine hU_ge.trans ((Real.log_le_log_iff hU_pos (Real.exp_pos _)).mp ?_)
  rw [Real.log_exp]
  have hlogU : Real.log U =
      Real.log ((DF n (n - k)).card : ℝ) +
      Real.log (doubleFact m' : ℝ) + (k : ℝ) * Real.log (Real.exp x - 1 - x) -
      (2 * (m' : ℝ)) * Real.log x - Real.log ((OMA.S_mo_67673.sample c n).card : ℝ) := by
    dsimp only [U]
    rw [Real.log_div (mul_pos hDF_pos hmd_rhs_pos).ne' hsample_pos.ne',
      Real.log_mul hDF_pos.ne' hmd_rhs_pos.ne',
      Real.log_div (mul_pos hdf_pos hEk_pos).ne' hx2m_pos.ne',
      Real.log_mul hdf_pos.ne' hEk_pos.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogU]
  have hlogDF : Real.log ((DF n (n - k)).card : ℝ) ≤
      ((n - k : ℕ) : ℝ) * Real.log n +
      (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) +
      Real.log ((n : ℝ) + 1) + 1 := by
    rw [hDF_r]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hnp_pos : (0 : ℝ) < (n : ℝ) ^ (n - k) := pow_pos hn_pos (n - k)
    rw [Real.log_div (mul_pos (mul_pos hnp_pos hk_pos) hch_pos).ne' hn_pos.ne',
      Real.log_mul (mul_pos hnp_pos hk_pos).ne' hch_pos.ne',
      Real.log_mul hnp_pos.ne' hk_pos.ne', Real.log_pow]
    have hkn_log : Real.log (k : ℝ) - Real.log n ≤ 0 := by
      have := Real.log_le_log hk_pos (by exact_mod_cast hkn : (k : ℝ) ≤ n)
      linarith
    have hch := log_choose_upper hkn
    rw [log_choose_rate_id hkn (by omega)] at hch
    linarith
  have hlogdf := log_doubleFact_upper hm'_pos
  have hlogs := log_sample_card_lower hc.le (by omega) hn_gt2.le
  let γ : ℝ := (m : ℝ) / n
  let α : ℝ := (k : ℝ) / n
  let μ : ℝ := (m' : ℝ) / n
  have hm'_rpos : (0 : ℝ) < m' := by exact_mod_cast hm'_pos
  have hμ_eq : μ = γ - 1 + α := by
    dsimp only [μ, γ, α]
    rw [hm'_r, Nat.cast_sub hkn]
    field_simp; ring
  have hlog2m' : (m' : ℝ) * Real.log (2 * (m' : ℝ)) =
      (m' : ℝ) * Real.log n + (n : ℝ) * (μ * Real.log (2 * μ)) := by
    have h1 : 2 * (m' : ℝ) = (n : ℝ) * (2 * μ) := by dsimp only [μ]; field_simp
    have hμ_pos : 0 < μ := div_pos hm'_rpos hn_pos
    have hm'n : (m' : ℝ) = (n : ℝ) * μ := by dsimp only [μ]; field_simp
    calc (m' : ℝ) * Real.log (2 * (m' : ℝ))
        = (m' : ℝ) * (Real.log n + Real.log (2 * μ)) := by
          rw [h1, Real.log_mul hn_pos.ne' (by positivity)]
      _ = (m' : ℝ) * Real.log n + (m' : ℝ) * Real.log (2 * μ) := by ring
      _ = (m' : ℝ) * Real.log n + (n : ℝ) * (μ * Real.log (2 * μ)) := by rw [hm'n]; ring
  rw [hlog2m'] at hlogdf
  have hsum_logn : ((n - k : ℕ) : ℝ) * Real.log n + (m' : ℝ) * Real.log n - (m : ℝ) * Real.log n = 0 := by
    rw [hm'_r]; ring
  have hγ_diff : |γ - c| ≤ 1 / (n : ℝ) := by
    dsimp only [γ]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← neg_div, le_div_iff₀ hn_pos]
      have hmul : (-(1 : ℝ) / (n : ℝ) + c) * (n : ℝ) = c * (n : ℝ) - 1 := by
        rw [add_mul, div_mul_cancel₀ _ hn_pos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
      have hmul : (1 / (n : ℝ) + c) * (n : ℝ) = c * (n : ℝ) + 1 := by
        rw [add_mul, div_mul_cancel₀ _ hn_pos.ne']; ring
      linarith
  have hγ_le_c : γ ≤ c := by dsimp only [γ]; rw [div_le_iff₀ hn_pos]; linarith
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one hn_pos]; exact_mod_cast hkn
  have hdiff_n := part3_gamma_diff_bound (x := 2 * c * y) hc hn_pos hn_gt1 hγ_diff hγ_le_c hα0 hα1 hμ_eq
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * c * (n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by
      have : (n : ℝ) ≤ c * (n : ℝ) := le_mul_of_one_le_left hn_pos.le hc.le
      linarith)
  have hlog_2m'1 : Real.log (2 * (m' : ℝ) + 1) ≤ Real.log (2 * c * (n : ℝ) + 2) := by
    have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (n - k)
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ Real.log (2 * c * (n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_big_nn : 0 ≤ Real.log (2 * c * (n : ℝ) + 2) :=
    Real.log_nonneg (by
      have : (0 : ℝ) ≤ 2 * c * (n : ℝ) := by positivity
      linarith)
  have hm_eq : (m : ℝ) = (n : ℝ) * γ := by dsimp only [γ]; field_simp
  have hm'_eq : (m' : ℝ) = (n : ℝ) * μ := by dsimp only [μ]; field_simp
  have hk_eq : (k : ℝ) = (n : ℝ) * α := by dsimp only [α]; field_simp
  have hgamma_2 : 2 * (m : ℝ) / (n : ℝ) = 2 * γ := by dsimp only [γ]; ring
  rw [hgamma_2] at hlogs
  dsimp only [C, x]
  exact part3_combine_logs (L1 := L1) (c := c) (y := y) (α := α) (γ := γ) (μ := μ)
    hlogDF (hlogdf.trans (by linarith)) hlogs hsum_logn hm_eq hm'_eq hk_eq hdiff_n
    hlog_n1 hlog_2m'1 hlog_m1 hlog_big_nn

lemma part3_prob_upper {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      OMA.S_mo_67673.connectivityProbability c n ≤
        (n : ℝ) * Real.exp ((n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) +
          C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
  obtain ⟨C, N0, hC_nn, hterm⟩ := part3_term_upper_bound hc hy0 hy1 heq
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (c - 1))
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (max N0 (max N1 4))] with n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_ge_n : n ≤ ⌊c * (n : ℝ)⌋₊ := by
    have h1 : 1 / (c - 1) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
    have h2 : 1 < (n : ℝ) * (c - 1) := (div_lt_iff₀ (by linarith)).mp h1
    have h3 : (n : ℝ) ≤ c * (n : ℝ) := by linarith
    exact Nat.le_floor h3
  let graphs := OMA.S_mo_67673.connectedSample c n
  have hpart : graphs ⊆ (Finset.Icc 3 n).biUnion fun k => graphs.filter fun G => (twoCore G).card = k := by
    intro G hG
    have hG' := hG
    simp only [graphs, OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
      Finset.mem_univ, true_and] at hG'
    have hne := twoCore_nonempty_of_connected_ge hG'.2 (by omega)
    have hge3 := twoCore_card_ge_three_of_nonempty G hne
    have hle : (twoCore G).card ≤ n := by
      calc (twoCore G).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact Finset.mem_biUnion.mpr ⟨(twoCore G).card, Finset.mem_Icc.mpr ⟨hge3, hle⟩,
      Finset.mem_filter.mpr ⟨hG, rfl⟩⟩
  unfold OMA.S_mo_67673.connectivityProbability
  have hcard_le : (graphs.card : ℝ) ≤ ∑ k ∈ Finset.Icc 3 n,
      ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) := by
    have h1 := (Finset.card_le_card hpart).trans Finset.card_biUnion_le
    have h2 : ∑ k ∈ Finset.Icc 3 n, (graphs.filter fun G => (twoCore G).card = k).card ≤
        ∑ k ∈ Finset.Icc 3 n, (DF n (n - k)).card * (minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card :=
      Finset.sum_le_sum fun k hk =>
        card_connectedSample_twoCore_eq_le c (by have := (Finset.mem_Icc.mp hk).1; omega)
          (Finset.mem_Icc.mp hk).2
    exact_mod_cast h1.trans h2
  have hdiv_le : (graphs.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 3 n,
        ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) /
          ((OMA.S_mo_67673.sample c n).card : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcard_le (by positivity)
  have hsum_exp : ∑ k ∈ Finset.Icc 3 n,
        ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) /
          ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
      ∑ _ ∈ Finset.Icc 3 n,
        Real.exp ((n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) +
          C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    refine (hterm n hn0 k hk.1 hk.2).trans (Real.exp_le_exp.mpr ?_)
    have hα0 : 0 ≤ (k : ℝ) / n := by positivity
    have hα1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk.2)
    have hrg := rateG_le_alphaStar hc hy0 hy1 heq hα0 hα1
    rw [rateG_alphaStar_eq hc hy0 hy1 heq] at hrg
    have : (n : ℝ) * rateG c y ((k : ℝ) / n) ≤
        (n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) :=
      mul_le_mul_of_nonneg_left hrg hn_pos.le
    linarith
  have hcard_Icc : ((Finset.Icc 3 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 3 ≤ n)
  calc (graphs.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ)
      ≤ ∑ _ ∈ Finset.Icc 3 n, Real.exp ((n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) +
          C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := hdiv_le.trans hsum_exp
    _ = ((Finset.Icc 3 n).card : ℝ) * Real.exp ((n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) +
          C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * Real.exp ((n : ℝ) * Real.log (OMA.S_mo_67673.connectivityBase c y) +
          C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by gcongr

lemma tendsto_err_div_nat (c C : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog_x : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog_x.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := C) |>.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [mul_zero] at h
    exact h.congr fun n => by ring
  have h3 : Tendsto (fun n : ℕ => 4 * Real.log (2 * c * (n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => 2 * c * (n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
    have h3a := hlog_x.comp harg
    have h3b : Tendsto (fun n : ℕ => 4 * (2 * c * (n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 (8 * c)) := by
      have hrew : (fun n : ℕ => 4 * (2 * c * (n : ℝ) + 2) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ => 8 * c + 8 * (1 / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [tendsto_congr' hrew]
      simpa using tendsto_const_nhds (x := 8 * c) |>.add
        (tendsto_const_nhds (x := (8 : ℝ)) |>.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have h3c := h3a.mul h3b
    simp only [zero_mul] at h3c
    refine h3c.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden : 2 * c * (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  refine hsum.congr fun n => by ring

lemma part4_gt_one_of_lower {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y)))
    (hlower : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * (Real.log (OMA.S_mo_67673.connectivityBase c y) - ε)) ≤
        OMA.S_mo_67673.connectivityProbability c n) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (OMA.S_mo_67673.bridgeProbability c b) atTop (𝓝 1) := by
  have ha := alphaStar_mem_Ioo hc hy0 hy1 heq
  let b : ℝ := (1 - alphaStar c y) / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith [ha.2]
  have h1mb_gt : alphaStar c y < 1 - b := by dsimp [b]; linarith [ha.2]
  have h1mb_lt : 1 - b < 1 := by linarith
  have hanti := (rateG_strictMono_and_strictAnti hc hy0 hy1 heq).2
  have hgap_lt : rateG c y (1 - b) < rateG c y (alphaStar c y) :=
    hanti ⟨le_rfl, ha.2.le⟩ ⟨h1mb_gt.le, h1mb_lt.le⟩ h1mb_gt
  rw [rateG_alphaStar_eq hc hy0 hy1 heq] at hgap_lt
  let δ : ℝ := (Real.log (OMA.S_mo_67673.connectivityBase c y) - rateG c y (1 - b)) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, N0, hC_nn, hterm⟩ := part3_term_upper_bound hc hy0 hy1 heq
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (c - 1))
  refine ⟨b, hb_pos, ?_⟩
  have hbad_tendsto : Tendsto (fun n : ℕ => 1 - OMA.S_mo_67673.bridgeProbability c b n) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun n : ℕ => Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ_pos)
      refine h2.congr fun n => by dsimp only [Function.comp_apply]; congr 1; ring
    refine squeeze_zero' ?_ ?_ h_exp
    · filter_upwards [hlower δ hδ_pos] with n hn
      have hprob_pos : 0 < OMA.S_mo_67673.connectivityProbability c n :=
        lt_of_lt_of_le (Real.exp_pos _) hn
      unfold OMA.S_mo_67673.connectivityProbability at hprob_pos
      have hc_pos : (0 : ℝ) < ((OMA.S_mo_67673.connectedSample c n).card : ℝ) := by
        by_contra hle
        push Not at hle
        have h0 : ((OMA.S_mo_67673.connectedSample c n).card : ℝ) = 0 :=
          le_antisymm hle (by positivity)
        rw [h0, zero_div] at hprob_pos
        linarith
      unfold OMA.S_mo_67673.bridgeProbability
      have hle : ((OMA.S_mo_67673.connectedSample c n).filter
          fun G => b * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card ≤
          (OMA.S_mo_67673.connectedSample c n).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hdiv : (((OMA.S_mo_67673.connectedSample c n).filter
          fun G => b * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card : ℝ) /
          ((OMA.S_mo_67673.connectedSample c n).card : ℝ) ≤ 1 := by
        rw [div_le_one hc_pos]; exact_mod_cast hle
      linarith
    · filter_upwards [eventually_ge_atTop (max N0 (max N1 4)), hlower δ hδ_pos,
        (tendsto_err_div_nat c C (by linarith)).eventually (gt_mem_nhds hδ_pos)] with n hn hlo herr
      have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm_ge_n : n ≤ ⌊c * (n : ℝ)⌋₊ := by
        have h1 : 1 / (c - 1) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
        have h2 : 1 < (n : ℝ) * (c - 1) := (div_lt_iff₀ (by linarith)).mp h1
        exact Nat.le_floor (by linarith)
      have hprob_pos : 0 < OMA.S_mo_67673.connectivityProbability c n :=
        lt_of_lt_of_le (Real.exp_pos _) hlo
      have hs_pos : (0 : ℝ) < ((OMA.S_mo_67673.sample c n).card : ℝ) := by
        unfold OMA.S_mo_67673.connectivityProbability at hprob_pos
        by_contra hle; push Not at hle
        have h0 : ((OMA.S_mo_67673.sample c n).card : ℝ) = 0 := le_antisymm hle (by positivity)
        rw [h0, div_zero] at hprob_pos; linarith
      let graphs := OMA.S_mo_67673.connectedSample c n
      have hc_pos : (0 : ℝ) < (graphs.card : ℝ) := by
        unfold OMA.S_mo_67673.connectivityProbability at hprob_pos
        exact (div_pos_iff_of_pos_right hs_pos).mp hprob_pos
      let bad := graphs.filter fun G => ¬ (b * n < (OMA.S_mo_67673.bridgeCount G : ℝ))
      have h1sub : 1 - OMA.S_mo_67673.bridgeProbability c b n =
          ((bad.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ)) /
            OMA.S_mo_67673.connectivityProbability c n := by
        unfold OMA.S_mo_67673.bridgeProbability OMA.S_mo_67673.connectivityProbability
        have hsum : ((graphs.filter fun G => b * n < (OMA.S_mo_67673.bridgeCount G : ℝ)).card : ℝ) +
            (bad.card : ℝ) = (graphs.card : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := graphs)
            (fun G => b * n < (OMA.S_mo_67673.bridgeCount G : ℝ))
        rw [div_div_div_cancel_right₀ hs_pos.ne']
        rw [eq_div_iff hc_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hc_pos.ne']
        linarith
      rw [h1sub]
      let KBad : Finset ℕ := (Finset.Icc 3 n).filter fun k : ℕ => (1 - b) * (n : ℝ) ≤ (k : ℝ)
      have hbad_sub : bad ⊆ KBad.biUnion fun k => graphs.filter fun G => (twoCore G).card = k := by
        intro G hG
        simp only [bad, Finset.mem_filter] at hG
        have hG' := hG.1
        simp only [graphs, OMA.S_mo_67673.connectedSample, OMA.S_mo_67673.sample, Finset.mem_filter,
          Finset.mem_univ, true_and] at hG'
        have hne := twoCore_nonempty_of_connected_ge hG'.2 (by omega)
        have hge3 := twoCore_card_ge_three_of_nonempty G hne
        have hle : (twoCore G).card ≤ n := by
          calc (twoCore G).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        have hbr := sub_twoCore_card_le_bridgeCount G hG'.2 hne
        have hbr_le : (OMA.S_mo_67673.bridgeCount G : ℝ) ≤ b * n := le_of_not_gt hG.2
        have hk_ge : (1 - b) * (n : ℝ) ≤ ((twoCore G).card : ℝ) := by
          have hsub_r : ((n - (twoCore G).card : ℕ) : ℝ) = (n : ℝ) - ((twoCore G).card : ℝ) :=
            Nat.cast_sub hle
          have hbr_r : ((n - (twoCore G).card : ℕ) : ℝ) ≤ (OMA.S_mo_67673.bridgeCount G : ℝ) := by
            exact_mod_cast hbr
          linarith
        exact Finset.mem_biUnion.mpr ⟨(twoCore G).card,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge3, hle⟩, hk_ge⟩,
          Finset.mem_filter.mpr ⟨hG.1, rfl⟩⟩
      have hbad_div : (bad.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
          (n : ℝ) * Real.exp ((n : ℝ) * rateG c y (1 - b) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
        have h1 : (bad.card : ℝ) ≤ ∑ k ∈ KBad,
            ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) := by
          have ha1 := (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
          have ha2 : ∑ k ∈ KBad, (graphs.filter fun G => (twoCore G).card = k).card ≤
              ∑ k ∈ KBad, (DF n (n - k)).card * (minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card :=
            Finset.sum_le_sum fun k hk => by
              have hmem := (Finset.mem_filter.mp hk).1
              rw [Finset.mem_Icc] at hmem
              exact card_connectedSample_twoCore_eq_le c (by omega) hmem.2
          exact_mod_cast ha1.trans ha2
        have h2 : (bad.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
            ∑ k ∈ KBad,
              ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) /
                ((OMA.S_mo_67673.sample c n).card : ℝ) := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right h1 hs_pos.le
        have h3 : ∑ k ∈ KBad,
              ((DF n (n - k)).card : ℝ) * ((minDeg2Graphs k (⌊c * (n : ℝ)⌋₊ - (n - k))).card : ℝ) /
                ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
            ∑ _ ∈ KBad, Real.exp ((n : ℝ) * rateG c y (1 - b) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          refine (hterm n hn0 k hk.1.1 hk.1.2).trans (Real.exp_le_exp.mpr ?_)
          have hα_ge : 1 - b ≤ (k : ℝ) / n := (le_div_iff₀ hn_pos).mpr hk.2
          have hα_le : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk.1.2)
          have hrg : rateG c y ((k : ℝ) / n) ≤ rateG c y (1 - b) :=
            hanti.antitoneOn ⟨h1mb_gt.le, h1mb_lt.le⟩ ⟨le_trans h1mb_gt.le hα_ge, hα_le⟩ hα_ge
          have : (n : ℝ) * rateG c y ((k : ℝ) / n) ≤ (n : ℝ) * rateG c y (1 - b) :=
            mul_le_mul_of_nonneg_left hrg hn_pos.le
          linarith
        have hKcard : (KBad.card : ℝ) ≤ (n : ℝ) := by
          have hsub : KBad ⊆ Finset.Icc 3 n := Finset.filter_subset _ _
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hle
          exact_mod_cast hle.trans (by omega : n + 1 - 3 ≤ n)
        calc (bad.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ)
            ≤ ∑ _ ∈ KBad, Real.exp ((n : ℝ) * rateG c y (1 - b) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) :=
              h2.trans h3
          _ = (KBad.card : ℝ) * Real.exp ((n : ℝ) * rateG c y (1 - b) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * Real.exp ((n : ℝ) * rateG c y (1 - b) + C + 4 * Real.log (2 * c * (n : ℝ) + 2)) := by
              gcongr
      have herr_mul : Real.log (n : ℝ) + C + 4 * Real.log (2 * c * (n : ℝ) + 2) < δ * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp herr
      rw [div_le_iff₀ hprob_pos]
      have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      calc (bad.card : ℝ) / ((OMA.S_mo_67673.sample c n).card : ℝ)
          ≤ Real.exp (Real.log (n : ℝ)) * Real.exp ((n : ℝ) * rateG c y (1 - b) + C +
              4 * Real.log (2 * c * (n : ℝ) + 2)) := by rw [← hn_exp]; exact hbad_div
        _ = Real.exp ((n : ℝ) * rateG c y (1 - b) +
              (Real.log (n : ℝ) + C + 4 * Real.log (2 * c * (n : ℝ) + 2))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-δ * (n : ℝ) + (n : ℝ) * (Real.log (OMA.S_mo_67673.connectivityBase c y) - δ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hδ_eq : rateG c y (1 - b) = Real.log (OMA.S_mo_67673.connectivityBase c y) - 3 * δ := by
              dsimp only [δ]; ring
            rw [hδ_eq]
            nlinarith
        _ = Real.exp (-δ * (n : ℝ)) *
              Real.exp ((n : ℝ) * (Real.log (OMA.S_mo_67673.connectivityBase c y) - δ)) :=
            Real.exp_add _ _
        _ ≤ Real.exp (-δ * (n : ℝ)) * OMA.S_mo_67673.connectivityProbability c n := by gcongr
  have h1 : Tendsto (fun n : ℕ => 1 - (1 - OMA.S_mo_67673.bridgeProbability c b n))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hbad_tendsto
  simpa using h1

/-! ### Section 5A: Greedy lower bound on simple pairings -/

lemma doubleFact_add_le (a j : ℕ) :
    doubleFact (a + j) ≤ doubleFact a * (2 * (a + j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a + (j + 1) = (a + j) + 1 by omega, doubleFact_succ, pow_succ]
    have h1 : doubleFact (a + j) ≤ doubleFact a * (2 * (a + j + 1)) ^ j :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j))
    have h2 : 2 * (a + j) + 1 ≤ 2 * (a + j + 1) := by omega
    calc (2 * (a + j) + 1) * doubleFact (a + j)
        ≤ (2 * (a + j + 1)) * (doubleFact a * (2 * (a + j + 1)) ^ j) :=
          Nat.mul_le_mul h2 h1
      _ = doubleFact a * ((2 * (a + j + 1)) ^ j * (2 * (a + j + 1))) := by ring

private def swapPair {α : Type*} [DecidableEq α] (a b : α) (τ : α → α) : α → α :=
  fun x => if x = a then b else if x = b then a else τ x

private def validPartners {k : ℕ} {d : Fin k → ℕ}
    (U : Finset (Stub d)) (G : Finset (Sym2 (Fin k))) (s : Stub d) : Finset (Stub d) :=
  U.filter fun y => y.1 ≠ s.1 ∧ s(s.1, y.1) ∉ G

private def pickMinStub {k : ℕ} {d : Fin k → ℕ}
    (e : Stub d ≃ Fin (Fintype.card (Stub d))) (U : Finset (Stub d)) (hU : U.Nonempty) : Stub d :=
  e.symm ((U.image e).min' (hU.image e))

private lemma pickMinStub_mem {k : ℕ} {d : Fin k → ℕ}
    (e : Stub d ≃ Fin (Fintype.card (Stub d))) (U : Finset (Stub d)) (hU : U.Nonempty) :
    pickMinStub e U hU ∈ U := by
  have hm : (U.image e).min' (hU.image e) ∈ U.image e := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hm with ⟨x, hxU, hxe⟩
  unfold pickMinStub
  rw [← hxe, Equiv.symm_apply_apply]
  exact hxU

private def greedyMatch {k : ℕ} {d : Fin k → ℕ}
    (e : Stub d ≃ Fin (Fintype.card (Stub d))) :
    ℕ → Finset (Stub d) → Finset (Sym2 (Fin k)) → Finset (Stub d → Stub d)
  | 0, _, _ => {id}
  | t + 1, U, G =>
    if hU : U.Nonempty then
      let s := pickMinStub e U hU
      (validPartners U G s).biUnion fun y =>
        (greedyMatch e t ((U.erase s).erase y) (insert s(s.1, y.1) G)).image (swapPair s y)
    else ∅

private lemma card_validPartners_ge {k D : ℕ} {d : Fin k → ℕ}
    (hd : ∀ v : Fin k, d v ≤ D)
    {U : Finset (Stub d)} {G : Finset (Sym2 (Fin k))} {s : Stub d}
    (hs : s ∈ U)
    (hG_deg : ∀ v : Fin k, (G.filter fun e => v ∈ e).card + (U.filter fun x => x.1 = v).card ≤ d v) :
    U.card ≤ (validPartners U G s).card + D ^ 2 := by
  have hsub : U \ validPartners U G s ⊆
      (U.filter fun y => y.1 = s.1) ∪ (U.filter fun y => y.1 ≠ s.1 ∧ s(s.1, y.1) ∈ G) := by
    intro y hy
    simp only [Finset.mem_sdiff, validPartners, Finset.mem_filter] at hy
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : y.1 = s.1
    · exact Or.inl ⟨hy.1, h1⟩
    · exact Or.inr ⟨hy.1, h1, by by_contra hnot; exact hy.2 ⟨hy.1, h1, hnot⟩⟩
  have hc1 : (U.filter fun y => y.1 = s.1).card ≤ d s.1 := by
    calc (U.filter fun y => y.1 = s.1).card
        ≤ (Finset.univ.filter fun y : Stub d => y.1 = s.1).card :=
          Finset.card_le_card (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      _ = d s.1 := by
          have hbij : (Finset.univ.filter fun y : Stub d => y.1 = s.1).card =
              (Finset.univ : Finset (Fin (d s.1))).card := by
            refine Finset.card_bij (fun y hy => (Finset.mem_filter.mp hy).2 ▸ y.2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · rintro ⟨v₁, i₁⟩ h₁ ⟨v₂, i₂⟩ h₂ heq
              have hv1 : v₁ = s.1 := (Finset.mem_filter.mp h₁).2
              have hv2 : v₂ = s.1 := (Finset.mem_filter.mp h₂).2
              subst hv1; subst hv2
              exact congrArg (Sigma.mk _) heq
            · intro i _
              exact ⟨⟨s.1, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hs_cnt : 1 ≤ (U.filter fun x => x.1 = s.1).card :=
    Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
  have hGs : (G.filter fun e => s.1 ∈ e).card ≤ d s.1 - 1 := by
    have := hG_deg s.1; omega
  have hc2 : (U.filter fun y => y.1 ≠ s.1 ∧ s(s.1, y.1) ∈ G).card ≤ (d s.1 - 1) * D := by
    let E_s := G.filter fun e => s.1 ∈ e
    have hbi : (U.filter fun y => y.1 ≠ s.1 ∧ s(s.1, y.1) ∈ G) ⊆
        E_s.biUnion fun e => Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      exact Finset.mem_biUnion.mpr ⟨s(s.1, y.1),
        Finset.mem_filter.mpr ⟨hy.2.2, Sym2.mem_mk_left _ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2.1, rfl⟩⟩
    have hterm : ∀ e ∈ E_s,
        (Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e).card ≤ D := by
      intro e he
      have hmem : s.1 ∈ e := (Finset.mem_filter.mp he).2
      let w := Sym2.Mem.other hmem
      have hew : s(s.1, w) = e := Sym2.other_spec hmem
      have hsubw : (Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e) ⊆
          Finset.univ.filter fun y : Stub d => y.1 = w := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hpair : s(s.1, y.1) = s(s.1, w) := hy.2.trans hew.symm
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact (hy.1 h2).elim
      have hcw : (Finset.univ.filter fun y : Stub d => y.1 = w).card = d w := by
        have hbij : (Finset.univ.filter fun y : Stub d => y.1 = w).card =
            (Finset.univ : Finset (Fin (d w))).card := by
          refine Finset.card_bij (fun y hy => (Finset.mem_filter.mp hy).2 ▸ y.2)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · rintro ⟨v₁, i₁⟩ h₁ ⟨v₂, i₂⟩ h₂ heq
            have hv1 : v₁ = w := (Finset.mem_filter.mp h₁).2
            have hv2 : v₂ = w := (Finset.mem_filter.mp h₂).2
            subst hv1; subst hv2
            exact congrArg (Sigma.mk _) heq
          · intro i _
            exact ⟨⟨w, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      calc (Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e).card
          ≤ (Finset.univ.filter fun y : Stub d => y.1 = w).card := Finset.card_le_card hsubw
        _ = d w := hcw
        _ ≤ D := hd w
    calc (U.filter fun y => y.1 ≠ s.1 ∧ s(s.1, y.1) ∈ G).card
        ≤ (E_s.biUnion fun e => Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e).card :=
          Finset.card_le_card hbi
      _ ≤ ∑ e ∈ E_s, (Finset.univ.filter fun y : Stub d => y.1 ≠ s.1 ∧ s(s.1, y.1) = e).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E_s, D := Finset.sum_le_sum hterm
      _ = E_s.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d s.1 - 1) * D := Nat.mul_le_mul_right D hGs
  have hbad : (U \ validPartners U G s).card ≤ D ^ 2 := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hds : d s.1 ≤ D := hd s.1
    have hds1 : 1 ≤ d s.1 := by
      have : 0 < d s.1 := Fin.pos s.2
      omega
    have hmul : (d s.1 - 1) * D ≤ (D - 1) * D := Nat.mul_le_mul_right D (by omega)
    have hsq : D + (D - 1) * D = D ^ 2 := by
      cases D with
      | zero => omega
      | succ n => simp [sq]; ring
    omega
  have hvp_sub : validPartners U G s ⊆ U := Finset.filter_subset _ _
  have hsdiff := Finset.card_sdiff_add_card_eq_card hvp_sub
  omega

private lemma greedyMatch_props {k : ℕ} {d : Fin k → ℕ}
    (e : Stub d ≃ Fin (Fintype.card (Stub d))) :
    ∀ (t : ℕ) (U : Finset (Stub d)) (G : Finset (Sym2 (Fin k))) (τ : Stub d → Stub d),
      τ ∈ greedyMatch e t U G →
      (∀ x, τ (τ x) = x) ∧
      (∀ x, x ∉ U → τ x = x) ∧
      (U.filter fun x => τ x ≠ x).card = 2 * t ∧
      (∀ x, τ x ≠ x → (τ x).1 ≠ x.1) ∧
      (∀ x, τ x ≠ x → s(x.1, (τ x).1) ∉ G) ∧
      (∀ a b, τ a ≠ a → τ b ≠ b → a.1 = b.1 → (τ a).1 = (τ b).1 → a = b) := by
  intro t
  induction t with
  | zero =>
    intro U G τ hτ
    simp only [greedyMatch, Finset.mem_singleton] at hτ
    subst hτ
    refine ⟨fun _ => rfl, fun _ _ => rfl, ?_, fun _ h => (h rfl).elim,
      fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
    simp
  | succ t ih =>
    intro U G τ' hτ'
    simp only [greedyMatch] at hτ'
    split_ifs at hτ' with hU
    · set s := pickMinStub e U hU
      have hs : s ∈ U := pickMinStub_mem e U hU
      rcases Finset.mem_biUnion.mp hτ' with ⟨y, hy_vp, hτ'_img⟩
      rcases Finset.mem_image.mp hτ'_img with ⟨τ, hτ_mem, rfl⟩
      have hy_mem : y ∈ U := (Finset.mem_filter.mp hy_vp).1
      have hys_v : y.1 ≠ s.1 := (Finset.mem_filter.mp hy_vp).2.1
      have hys_G : s(s.1, y.1) ∉ G := (Finset.mem_filter.mp hy_vp).2.2
      have hys : y ≠ s := fun h => hys_v (congrArg Sigma.fst h)
      let U' := (U.erase s).erase y
      let G' := insert s(s.1, y.1) G
      rcases ih U' G' τ hτ_mem with ⟨hinv, hfix, hcard, hloop, havoid, hsimp⟩
      have hs_notU' : s ∉ U' := by simp [U']
      have hy_notU' : y ∉ U' := by simp [U']
      have hτs : τ s = s := hfix s hs_notU'
      have hτy : τ y = y := hfix y hy_notU'
      have hτ_ne_sy : ∀ x, x ≠ s → x ≠ y → τ x ≠ s ∧ τ x ≠ y := by
        intro x hxs hxy
        constructor
        · intro h; apply hxs; rw [← hinv x, h, hτs]
        · intro h; apply hxy; rw [← hinv x, h, hτy]
      have hinv' : ∀ x, swapPair s y τ (swapPair s y τ x) = x := by
        intro x
        unfold swapPair
        by_cases h1 : x = s
        · subst h1; simp [hys]
        · by_cases h2 : x = y
          · subst h2; simp [hys]
          · have hne := hτ_ne_sy x h1 h2
            simp [h1, h2, hne.1, hne.2, hinv x]
      have hfix' : ∀ x, x ∉ U → swapPair s y τ x = x := by
        intro x hx
        have hxs : x ≠ s := fun h => hx (h ▸ hs)
        have hxy : x ≠ y := fun h => hx (h ▸ hy_mem)
        have hxU' : x ∉ U' := fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        simp [swapPair, hxs, hxy, hfix x hxU']
      have hcard' : (U.filter fun x => swapPair s y τ x ≠ x).card = 2 * (t + 1) := by
        have hfilt : (U.filter fun x => swapPair s y τ x ≠ x) =
            insert s (insert y (U'.filter fun x => τ x ≠ x)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, U', Finset.mem_erase]
          by_cases h1 : x = s
          · subst h1; simp [swapPair, hys, hys.symm, hs]
          · by_cases h2 : x = y
            · subst h2; simp [swapPair, hys, hys.symm, hy_mem]
            · simp [swapPair, h1, h2]
        rw [hfilt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hcard]
        · omega
        · simp [U']
        · simp [U', hys.symm]
      have hloop' : ∀ x, swapPair s y τ x ≠ x → (swapPair s y τ x).1 ≠ x.1 := by
        intro x hx
        unfold swapPair at hx ⊢
        by_cases h1 : x = s
        · subst h1; simp [hys_v]
        · by_cases h2 : x = y
          · subst h2; simp [hys, hys_v.symm]
          · simp only [h1, h2, ↓reduceIte] at hx ⊢
            exact hloop x hx
      have havoid' : ∀ x, swapPair s y τ x ≠ x → s(x.1, (swapPair s y τ x).1) ∉ G := by
        intro x hx
        unfold swapPair at hx ⊢
        by_cases h1 : x = s
        · subst h1; simp [hys_G]
        · by_cases h2 : x = y
          · subst h2
            simp only [hys, ↓reduceIte]
            rw [Sym2.eq_swap]; exact hys_G
          · simp only [h1, h2, ↓reduceIte] at hx ⊢
            have hnotG' := havoid x hx
            intro hmemG
            exact hnotG' (Finset.mem_insert_of_mem hmemG)
      have hsimp' : ∀ a b, swapPair s y τ a ≠ a → swapPair s y τ b ≠ b →
          a.1 = b.1 → (swapPair s y τ a).1 = (swapPair s y τ b).1 → a = b := by
        intro a b ha hb hv1 hv2
        by_cases ha1 : a = s
        · subst ha1
          simp only [swapPair, ↓reduceIte] at hv2
          by_cases hb1 : b = s
          · exact hb1.symm
          · by_cases hb2 : b = y
            · subst hb2; exact (hys_v hv1.symm).elim
            · simp only [swapPair, hb1, hb2, ↓reduceIte] at hb hv2
              exfalso
              have hnot := havoid b hb
              apply hnot
              rw [← hv1, ← hv2]
              exact Finset.mem_insert_self _ _
        · by_cases ha2 : a = y
          · rw [ha2] at hv1 hv2 ⊢
            simp only [swapPair, hys, ↓reduceIte] at hv2
            by_cases hb1 : b = s
            · subst hb1; exact (hys_v hv1).elim
            · by_cases hb2 : b = y
              · exact hb2.symm
              · simp only [swapPair, hb1, hb2, ↓reduceIte] at hb hv2
                exfalso
                have hnot := havoid b hb
                apply hnot
                rw [← hv1, ← hv2, Sym2.eq_swap]
                exact Finset.mem_insert_self _ _
          · simp only [swapPair, ha1, ha2, ↓reduceIte] at ha hv2
            by_cases hb1 : b = s
            · subst hb1
              simp only [↓reduceIte] at hv2
              exfalso
              have hnot := havoid a ha
              apply hnot
              rw [hv1, hv2]
              exact Finset.mem_insert_self _ _
            · by_cases hb2 : b = y
              · rw [hb2] at hv1 hv2
                simp only [hys, ↓reduceIte] at hv2
                exfalso
                have hnot := havoid a ha
                apply hnot
                rw [hv1, hv2, Sym2.eq_swap]
                exact Finset.mem_insert_self _ _
              · simp only [swapPair, hb1, hb2, ↓reduceIte] at hb hv2
                exact hsimp a b ha hb hv1 hv2
      exact ⟨hinv', hfix', hcard', hloop', havoid', hsimp'⟩
    · simp at hτ'

private lemma card_greedyMatch_ge {k D : ℕ} {d : Fin k → ℕ}
    (e : Stub d ≃ Fin (Fintype.card (Stub d)))
    (hd : ∀ v : Fin k, d v ≤ D) :
    ∀ (t : ℕ) (U : Finset (Stub d)) (G : Finset (Sym2 (Fin k))),
      U.card = 2 * t + 2 * D ^ 2 →
      (∀ v : Fin k, (G.filter fun e => v ∈ e).card + (U.filter fun x => x.1 = v).card ≤ d v) →
      doubleFact t ≤ (greedyMatch e t U G).card := by
  intro t
  induction t with
  | zero =>
    intro U G _ _
    simp [greedyMatch, doubleFact]
  | succ t ih =>
    intro U G hUcard hG_deg
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    simp only [greedyMatch, hU, ↓reduceDIte]
    set s := pickMinStub e U hU
    have hs : s ∈ U := pickMinStub_mem e U hU
    rw [Finset.card_biUnion]
    · have hterm : ∀ y ∈ validPartners U G s,
          doubleFact t ≤ ((greedyMatch e t ((U.erase s).erase y)
            (insert s(s.1, y.1) G)).image (swapPair s y)).card := by
        intro y hy
        have hy_mem : y ∈ U := (Finset.mem_filter.mp hy).1
        have hys_v : y.1 ≠ s.1 := (Finset.mem_filter.mp hy).2.1
        have hys_G : s(s.1, y.1) ∉ G := (Finset.mem_filter.mp hy).2.2
        have hys : y ≠ s := fun h => hys_v (congrArg Sigma.fst h)
        let U' := (U.erase s).erase y
        let G' := insert s(s.1, y.1) G
        have hinj : Set.InjOn (swapPair s y) (greedyMatch e t U' G') := by
          intro τ₁ h₁ τ₂ h₂ heq
          have hp1 := greedyMatch_props e t U' G' τ₁ h₁
          have hp2 := greedyMatch_props e t U' G' τ₂ h₂
          funext x
          by_cases hx1 : x = s
          · subst hx1; rw [hp1.2.1 s (by simp [U']), hp2.2.1 s (by simp [U'])]
          · by_cases hx2 : x = y
            · rw [hx2, hp1.2.1 y (by simp [U']), hp2.2.1 y (by simp [U'])]
            · have := congrFun heq x
              simpa [swapPair, hx1, hx2] using this
        rw [Finset.card_image_of_injOn hinj]
        refine ih U' G' ?_ ?_
        · have hy_er : y ∈ U.erase s := Finset.mem_erase.mpr ⟨hys, hy_mem⟩
          rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hs]
          omega
        · intro v
          have hG' : (G'.filter fun e => v ∈ e).card ≤
              (G.filter fun e => v ∈ e).card + if v = s.1 ∨ v = y.1 then 1 else 0 := by
            have hfilt : G'.filter (fun e => v ∈ e) =
                if v ∈ s(s.1, y.1) then insert s(s.1, y.1) (G.filter fun e => v ∈ e)
                else G.filter fun e => v ∈ e := by
              ext e'; simp only [G', Finset.mem_filter, Finset.mem_insert]
              split_ifs with hv
              · simp only [Finset.mem_insert, Finset.mem_filter]
                constructor
                · rintro ⟨rfl | hG, hve⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hG, hve⟩
                · rintro (rfl | ⟨hG, hve⟩)
                  · exact ⟨Or.inl rfl, hv⟩
                  · exact ⟨Or.inr hG, hve⟩
              · simp only [Finset.mem_filter]
                constructor
                · rintro ⟨rfl | hG, hve⟩
                  · exact (hv hve).elim
                  · exact ⟨hG, hve⟩
                · rintro ⟨hG, hve⟩
                  exact ⟨Or.inr hG, hve⟩
            rw [hfilt]
            split_ifs with hv1 hv2
            · exact (Finset.card_insert_le _ _).trans (by omega)
            · exfalso; rw [Sym2.mem_iff] at hv1; exact hv2 hv1
            · omega
            · omega
          have hU' : (U'.filter fun x => x.1 = v).card + (if v = s.1 ∨ v = y.1 then 1 else 0) ≤
              (U.filter fun x => x.1 = v).card := by
            by_cases hvs : v = s.1
            · subst hvs
              have hsub : U'.filter (fun x => x.1 = s.1) ⊆ (U.filter fun x => x.1 = s.1).erase s := by
                intro x hx
                simp only [U', Finset.mem_filter, Finset.mem_erase] at hx ⊢
                exact ⟨hx.1.2.1, hx.1.2.2, hx.2⟩
              have hs_in : s ∈ U.filter (fun x => x.1 = s.1) := Finset.mem_filter.mpr ⟨hs, rfl⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hs_in] at hle
              have hpos : 1 ≤ (U.filter fun x => x.1 = s.1).card := Finset.card_pos.mpr ⟨s, hs_in⟩
              simp; omega
            · by_cases hvy : v = y.1
              · subst hvy
                have hsub : U'.filter (fun x => x.1 = y.1) ⊆ (U.filter fun x => x.1 = y.1).erase y := by
                  intro x hx
                  simp only [U', Finset.mem_filter, Finset.mem_erase] at hx ⊢
                  exact ⟨hx.1.1, hx.1.2.2, hx.2⟩
                have hy_in : y ∈ U.filter (fun x => x.1 = y.1) := Finset.mem_filter.mpr ⟨hy_mem, rfl⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hy_in] at hle
                have hpos : 1 ≤ (U.filter fun x => x.1 = y.1).card := Finset.card_pos.mpr ⟨y, hy_in⟩
                simp [hvs]; omega
              · have hsub : U'.filter (fun x => x.1 = v) ⊆ U.filter fun x => x.1 = v := by
                  intro x hx
                  simp only [U', Finset.mem_filter, Finset.mem_erase] at hx ⊢
                  exact ⟨hx.1.2.2, hx.2⟩
                have hle := Finset.card_le_card hsub
                simp [hvs, hvy]; exact hle
          have h0 := hG_deg v
          omega
      have hvp := card_validPartners_ge hd hs hG_deg
      have hvp_ge : 2 * t + 1 ≤ (validPartners U G s).card := by omega
      calc doubleFact (t + 1)
          = (2 * t + 1) * doubleFact t := doubleFact_succ t
        _ ≤ (validPartners U G s).card * doubleFact t := Nat.mul_le_mul_right _ hvp_ge
        _ = ∑ _ ∈ validPartners U G s, doubleFact t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ validPartners U G s,
              ((greedyMatch e t ((U.erase s).erase y) (insert s(s.1, y.1) G)).image (swapPair s y)).card :=
            Finset.sum_le_sum hterm
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨τ₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨τ₂, _, heq⟩
      have hval := congrFun heq s
      simp only [swapPair, ↓reduceIte] at hval
      exact hne hval.symm

lemma card_SimplePairings_ge {k m' D : ℕ} (d : Fin k → ℕ)
    (hd : ∀ v : Fin k, 2 ≤ d v ∧ d v ≤ D)
    (hsum : ∑ v : Fin k, d v = 2 * m')
    (hdeg2 : 2 * D ^ 2 ≤ (Finset.univ.filter fun v : Fin k => d v = 2).card)
    (hm' : 3 * D ^ 2 < m') :
    doubleFact m' ≤ (SimplePairings d).card * (2 * m') ^ (3 * D ^ 2) := by
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq hdeg2
  have hS0_deg : ∀ v ∈ S0, d v = 2 := fun v hv => (Finset.mem_filter.mp (hS0_sub hv)).2
  let eS0 : Fin (2 * D ^ 2) ≃ S0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS0_card])).symm
  let U0 : Finset (Stub d) := Finset.univ.filter fun x => x.1 ∉ S0
  have hU0_card : U0.card = 2 * (m' - 3 * D ^ 2) + 2 * D ^ 2 := by
    have hcomp : (Finset.univ.filter fun x : Stub d => x.1 ∈ S0).card = 4 * D ^ 2 := by
      have hbij : (Finset.univ.filter fun x : Stub d => x.1 ∈ S0).card = ∑ v ∈ S0, d v := by
        have hsum_img : ∑ v ∈ S0, d v =
            ∑ v ∈ S0, ((Finset.univ : Finset (Fin (d v))).image fun i => (⟨v, i⟩ : Stub d)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_image_of_injective _ (fun i j h => eq_of_heq (Sigma.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin]
        rw [hsum_img, ← Finset.card_biUnion]
        · congr 1
          ext ⟨v, i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hv; exact ⟨v, hv, i, rfl⟩
          · rintro ⟨w, hw, j, heq⟩
            cases heq; exact hw
        · intro u _ v _ huv
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
          exact huv (congrArg Sigma.fst heq).symm
      rw [hbij, Finset.sum_congr rfl hS0_deg, Finset.sum_const, smul_eq_mul, hS0_card]
      ring
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Stub d)))
      (fun x => x.1 ∈ S0)
    have huniv : (Finset.univ : Finset (Stub d)).card = 2 * m' := by
      rw [Finset.card_univ]; simpa [Stub] using hsum
    change (Finset.univ.filter fun x : Stub d => x.1 ∈ S0).card + U0.card =
        (Finset.univ : Finset (Stub d)).card at htot
    omega
  let eStub : Stub d ≃ Fin (Fintype.card (Stub d)) := Fintype.equivFin (Stub d)
  let t0 := m' - 3 * D ^ 2
  let GM := greedyMatch eStub t0 U0 ∅
  have hGM_ge : doubleFact t0 ≤ GM.card := by
    refine card_greedyMatch_ge eStub (fun v => (hd v).2) t0 U0 ∅ hU0_card ?_
    intro v
    simp only [Finset.filter_empty, Finset.card_empty, zero_add]
    calc (U0.filter fun x => x.1 = v).card
        ≤ (Finset.univ.filter fun x : Stub d => x.1 = v).card :=
          Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      _ = d v := by
          have hbij : (Finset.univ.filter fun x : Stub d => x.1 = v).card =
              (Finset.univ : Finset (Fin (d v))).card := by
            refine Finset.card_bij (fun y hy => (Finset.mem_filter.mp hy).2 ▸ y.2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · rintro ⟨v₁, i₁⟩ h₁ ⟨v₂, i₂⟩ h₂ heq
              have hv1 : v₁ = v := (Finset.mem_filter.mp h₁).2
              have hv2 : v₂ = v := (Finset.mem_filter.mp h₂).2
              subst hv1; subst hv2
              exact congrArg (Sigma.mk _) heq
            · intro i _
              exact ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
  -- Deterministic completion of τ ∈ GM into SimplePairings d
  let aStub (i : Fin (2 * D ^ 2)) : Stub d :=
    ⟨(eS0 i).1, ⟨0, by rw [hS0_deg _ (eS0 i).2]; omega⟩⟩
  let bStub (i : Fin (2 * D ^ 2)) : Stub d :=
    ⟨(eS0 i).1, ⟨1, by rw [hS0_deg _ (eS0 i).2]; omega⟩⟩
  let partnerIdx (i : Fin (2 * D ^ 2)) : Fin (2 * D ^ 2) :=
    if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hpartner_inv : ∀ i, partnerIdx (partnerIdx i) = i := by
    intro ⟨j, hj⟩
    unfold partnerIdx
    by_cases h1 : j % 2 = 0
    · have h2 : ¬ (j + 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp)
    · have h2 : (j - 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp; omega)
  have hpartner_ne : ∀ i, partnerIdx i ≠ i := by
    intro i; unfold partnerIdx; split_ifs with h1 <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  have hstub_eq : ∀ {a b : Fin k} (hab : a = b) {m : ℕ} (p : m < d a) (q : m < d b),
      (⟨a, ⟨m, p⟩⟩ : Stub d) = ⟨b, ⟨m, q⟩⟩ := by
    rintro a _ rfl _ _ _; rfl
  have hS0_stub_cases : ∀ (x : Stub d) (hS : x.1 ∈ S0),
      (x.2.1 = 0 ∧ x = aStub (eS0.symm ⟨x.1, hS⟩)) ∨
      (x.2.1 = 1 ∧ x = bStub (eS0.symm ⟨x.1, hS⟩)) := by
    intro ⟨v, ⟨j, hj⟩⟩ hv
    have hdv : d v = 2 := hS0_deg v hv
    have hj2 : j = 0 ∨ j = 1 := by omega
    have hv' : v = (eS0 (eS0.symm ⟨v, hv⟩)).1 := by simp
    rcases hj2 with rfl | rfl
    · exact Or.inl ⟨rfl, hstub_eq hv' _ _⟩
    · exact Or.inr ⟨rfl, hstub_eq hv' _ _⟩
  have hU0_t0 : U0.card = 2 * t0 + 2 * D ^ 2 := hU0_card
  let complete : (τ : Stub d → Stub d) → τ ∈ GM → (Stub d → Stub d) := fun τ hτ =>
    let R := U0.filter fun x => τ x = x
    have hRcard : R.card = 2 * D ^ 2 := by
      have hp := greedyMatch_props eStub t0 U0 ∅ τ hτ
      have htot := Finset.card_filter_add_card_filter_not (s := U0) (fun x => τ x = x)
      have hne : (U0.filter fun x => ¬ τ x = x).card = 2 * t0 := hp.2.2.1
      change R.card + (U0.filter fun x => ¬ τ x = x).card = U0.card at htot
      omega
    let eR : Fin (2 * D ^ 2) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
    fun x =>
      if hS : x.1 ∈ S0 then
        let i := eS0.symm ⟨x.1, hS⟩
        if x.2.1 = 0 then (eR i).1 else bStub (partnerIdx i)
      else if hR : x ∈ R then
        aStub (eR.symm ⟨x, hR⟩)
      else τ x
  have hGM_le : GM.card ≤ (SimplePairings d).card := by
    refine Finset.card_le_card_of_injOn (fun τ => if h : τ ∈ GM then complete τ h else id) ?_ ?_
    · intro τ hτ
      rw [Finset.mem_coe] at hτ ⊢
      simp only [hτ, ↓reduceDIte]
      have hp := greedyMatch_props eStub t0 U0 ∅ τ hτ
      set R := U0.filter fun x => τ x = x
      have hRcard : R.card = 2 * D ^ 2 := by
        have htot := Finset.card_filter_add_card_filter_not (s := U0) (fun x => τ x = x)
        have hne : (U0.filter fun x => ¬ τ x = x).card = 2 * t0 := hp.2.2.1
        change R.card + (U0.filter fun x => ¬ τ x = x).card = U0.card at htot
        omega
      let eR : Fin (2 * D ^ 2) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
      set σ := complete τ hτ
      have hσ_a : ∀ i, σ (aStub i) = (eR i).1 := by
        intro i
        have hmem : (aStub i).1 ∈ S0 := (eS0 i).2
        simp only [σ, complete, hmem, ↓reduceDIte, aStub, ↓reduceIte]
        have hi : eS0.symm ⟨(eS0 i).1, hmem⟩ = i := by
          have : (⟨(eS0 i).1, hmem⟩ : S0) = eS0 i := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hi]
      have hσ_b : ∀ i, σ (bStub i) = bStub (partnerIdx i) := by
        intro i
        have hmem : (bStub i).1 ∈ S0 := (eS0 i).2
        simp only [σ, complete, hmem, ↓reduceDIte, bStub]
        have hi : eS0.symm ⟨(eS0 i).1, hmem⟩ = i := by
          have : (⟨(eS0 i).1, hmem⟩ : S0) = eS0 i := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hi]
        simp only [Nat.one_ne_zero, ↓reduceIte]
      have hσ_R : ∀ i, σ (eR i).1 = aStub i := by
        intro i
        have hxR : (eR i).1 ∈ R := (eR i).2
        have hxU : (eR i).1 ∈ U0 := (Finset.mem_filter.mp hxR).1
        have hnotS : (eR i).1.1 ∉ S0 := (Finset.mem_filter.mp hxU).2
        simp only [σ, complete, hnotS, ↓reduceDIte]
        have hxR' : (eR i).1 ∈ U0.filter (fun x => τ x = x) := hxR
        rw [dif_pos hxR']
        congr 1
        have : (⟨(eR i).1, hxR'⟩ : R) = eR i := Subtype.ext rfl
        rw [this]
        exact Equiv.symm_apply_apply eR i
      have hσ_M : ∀ x, x.1 ∉ S0 → x ∉ R → σ x = τ x := by
        intro x hS hR
        simp only [σ, complete, hS, ↓reduceDIte]
        exact dif_neg hR
      have hM_closed : ∀ x, x.1 ∉ S0 → x ∉ R → (τ x).1 ∉ S0 ∧ τ x ∉ R := by
        intro x hS hR
        have hxU : x ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
        have hne : τ x ≠ x := fun h => hR (Finset.mem_filter.mpr ⟨hxU, h⟩)
        have hτxU : τ x ∈ U0 := by
          by_contra hnot
          have hfix := hp.2.1 (τ x) hnot
          rw [hp.1 x] at hfix
          exact hne hfix.symm
        refine ⟨(Finset.mem_filter.mp hτxU).2, fun hmem => ?_⟩
        have := (Finset.mem_filter.mp hmem).2
        rw [hp.1 x] at this
        exact hne this.symm
      have hinv : ∀ x, σ (σ x) = x := by
        intro x
        by_cases hS : x.1 ∈ S0
        · rcases hS0_stub_cases x hS with ⟨_, hx⟩ | ⟨_, hx⟩
          · rw [hx, hσ_a, hσ_R]
          · rw [hx, hσ_b, hσ_b, hpartner_inv]
        · by_cases hR : x ∈ R
          · have hx : x = (eR (eR.symm ⟨x, hR⟩)).1 := by simp
            rw [hx, hσ_R, hσ_a]
          · have hcl := hM_closed x hS hR
            rw [hσ_M x hS hR, hσ_M (τ x) hcl.1 hcl.2, hp.1 x]
      have hloop : ∀ x, (σ x).1 ≠ x.1 := by
        intro x
        by_cases hS : x.1 ∈ S0
        · rcases hS0_stub_cases x hS with ⟨_, hx⟩ | ⟨_, hx⟩
          · rw [hx, hσ_a]
            have hnotS : (eR (eS0.symm ⟨x.1, hS⟩)).1.1 ∉ S0 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (eR _).2).1).2
            intro heq; exact hnotS (heq.symm ▸ (eS0 _).2)
          · rw [hx, hσ_b]
            dsimp only [bStub]
            intro heq
            exact hpartner_ne _ (eS0.injective (Subtype.ext heq))
        · by_cases hR : x ∈ R
          · have hx : x = (eR (eR.symm ⟨x, hR⟩)).1 := by simp
            rw [hx, hσ_R]
            intro heq
            exact hS (hx ▸ heq ▸ (eS0 _).2)
          · rw [hσ_M x hS hR]
            have hxU : x ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
            exact hp.2.2.2.1 x (fun h => hR (Finset.mem_filter.mpr ⟨hxU, h⟩))
      have hsimp : ∀ x y, x.1 = y.1 → (σ x).1 = (σ y).1 → x = y := by
        intro x y hxy hσxy
        by_cases hS : x.1 ∈ S0
        · have hSy : y.1 ∈ S0 := hxy ▸ hS
          rcases hS0_stub_cases x hS with ⟨_, hx⟩ | ⟨_, hx⟩ <;>
            rcases hS0_stub_cases y hSy with ⟨_, hy⟩ | ⟨_, hy⟩
          · rw [hx, hy]; congr 1; exact congrArg eS0.symm (Subtype.ext hxy)
          · rw [hx, hy, hσ_a, hσ_b] at hσxy
            exfalso
            have hnotS : (eR (eS0.symm ⟨x.1, hS⟩)).1.1 ∉ S0 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (eR _).2).1).2
            exact hnotS (hσxy ▸ (eS0 (partnerIdx (eS0.symm ⟨y.1, hSy⟩))).2)
          · rw [hx, hy, hσ_b, hσ_a] at hσxy
            exfalso
            have hnotS : (eR (eS0.symm ⟨y.1, hSy⟩)).1.1 ∉ S0 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (eR _).2).1).2
            exact hnotS (hσxy.symm ▸ (eS0 (partnerIdx (eS0.symm ⟨x.1, hS⟩))).2)
          · rw [hx, hy]; congr 1; exact congrArg eS0.symm (Subtype.ext hxy)
        · have hSy : y.1 ∉ S0 := hxy ▸ hS
          by_cases hxR : x ∈ R
          · by_cases hyR : y ∈ R
            · have hx : x = (eR (eR.symm ⟨x, hxR⟩)).1 := by simp
              have hy : y = (eR (eR.symm ⟨y, hyR⟩)).1 := by simp
              rw [hx, hy, hσ_R, hσ_R] at hσxy
              have hi := eS0.injective (Subtype.ext hσxy)
              have hval := congrArg (fun i => (eR i).1) hi
              rw [hx, hy]
              exact hval
            · have hx : x = (eR (eR.symm ⟨x, hxR⟩)).1 := by simp
              rw [hx, hσ_R, hσ_M y hSy hyR] at hσxy
              exfalso
              exact (hM_closed y hSy hyR).1 (hσxy ▸ (eS0 _).2)
          · by_cases hyR : y ∈ R
            · have hy : y = (eR (eR.symm ⟨y, hyR⟩)).1 := by simp
              rw [hσ_M x hS hxR, hy, hσ_R] at hσxy
              exfalso
              exact (hM_closed x hS hxR).1 (hσxy.symm ▸ (eS0 _).2)
            · rw [hσ_M x hS hxR, hσ_M y hSy hyR] at hσxy
              have hxU : x ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
              have hyU : y ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSy⟩
              exact hp.2.2.2.2.2 x y
                (fun h => hxR (Finset.mem_filter.mpr ⟨hxU, h⟩))
                (fun h => hyR (Finset.mem_filter.mpr ⟨hyU, h⟩)) hxy hσxy
      simp only [SimplePairings, Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hinv, fun x h => hloop x (congrArg Sigma.fst h)⟩, hloop, hsimp⟩
    · intro τ₁ h₁ τ₂ h₂ heq
      simp only [Finset.mem_coe] at h₁ h₂
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hp1 := greedyMatch_props eStub t0 U0 ∅ τ₁ h₁
      have hp2 := greedyMatch_props eStub t0 U0 ∅ τ₂ h₂
      funext x
      by_cases hS : x.1 ∈ S0
      · have hxnot : x ∉ U0 := by simp [U0, hS]
        rw [hp1.2.1 x hxnot, hp2.2.1 x hxnot]
      · have hxU : x ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
        have hval := congrFun heq x
        by_cases h1f : τ₁ x = x
        · have hS1 : (complete τ₁ h₁ x).1 ∈ S0 := by
            have hxR : x ∈ U0.filter fun z => τ₁ z = z := Finset.mem_filter.mpr ⟨hxU, h1f⟩
            simp only [complete, hS, hxR, ↓reduceDIte, aStub]
            exact (eS0 _).2
          have h2f : τ₂ x = x := by
            by_contra hne
            have hxnotR : x ∉ U0.filter fun z => τ₂ z = z := by simp [hne]
            have hval2 : complete τ₂ h₂ x = τ₂ x := by simp only [complete, hS, hxnotR, ↓reduceDIte]
            have hnotS2 : (τ₂ x).1 ∉ S0 := by
              by_contra hmemS
              have hnotU : τ₂ x ∉ U0 := by simp [U0, hmemS]
              have := hp2.2.1 (τ₂ x) hnotU
              rw [hp2.1 x] at this
              exact hne this.symm
            rw [hval, hval2] at hS1
            exact hnotS2 hS1
          rw [h1f, h2f]
        · have hxnotR1 : x ∉ U0.filter fun z => τ₁ z = z := by simp [h1f]
          have hval1 : complete τ₁ h₁ x = τ₁ x := by simp only [complete, hS, hxnotR1, ↓reduceDIte]
          have hnotS1 : (τ₁ x).1 ∉ S0 := by
            by_contra hmemS
            have hnotU : τ₁ x ∉ U0 := by simp [U0, hmemS]
            have := hp1.2.1 (τ₁ x) hnotU
            rw [hp1.1 x] at this
            exact h1f this.symm
          have h2f : τ₂ x ≠ x := by
            intro heq2
            have hxR2 : x ∈ U0.filter fun z => τ₂ z = z := Finset.mem_filter.mpr ⟨hxU, heq2⟩
            have hS2 : (complete τ₂ h₂ x).1 ∈ S0 := by
              simp only [complete, hS, hxR2, ↓reduceDIte, aStub]
              exact (eS0 _).2
            rw [← hval, hval1] at hS2
            exact hnotS1 hS2
          have hxnotR2 : x ∉ U0.filter fun z => τ₂ z = z := by simp [h2f]
          have hval2 : complete τ₂ h₂ x = τ₂ x := by simp only [complete, hS, hxnotR2, ↓reduceDIte]
          rw [← hval1, hval, hval2]
  have h1 := doubleFact_add_le t0 (3 * D ^ 2)
  rw [show t0 + 3 * D ^ 2 = m' by omega] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (hGM_ge.trans hGM_le))

/-! ### Section 5B: Many-components super-exponential upper bound on pairings -/

private lemma even_card_of_pairing {α : Type*} [Fintype α] [DecidableEq α]
    {σ : α → α} (hinv : ∀ a, σ (σ a) = a) (hne : ∀ a, σ a ≠ a) :
    Even (Fintype.card α) := by
  -- Every orbit {a, σ a} has size 2; use unordered pairs {s(a, σ a)}
  let E : Finset (Sym2 α) := Finset.univ.image fun a => s(a, σ a)
  have hcard : Fintype.card α = 2 * E.card := by
    have hsum : (Finset.univ : Finset α).card =
        ∑ e ∈ E, (Finset.univ.filter fun a : α => s(a, σ a) = e).card :=
      Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have h2 : ∀ e ∈ E, (Finset.univ.filter fun a : α => s(a, σ a) = e).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
      have hset : (Finset.univ.filter fun x : α => s(x, σ x) = s(a, σ a)) = {a, σ a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, hinv a⟩
      rw [hset, Finset.card_pair (hne a).symm]
    rw [← Finset.card_univ, hsum, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨E.card, by omega⟩

private lemma descFactorial_mul_doubleFact_le (a b : ℕ) (hb : b ≤ a) :
    a.descFactorial b * doubleFact (a - b) ≤ doubleFact a := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := ih (by omega)
    rw [Nat.descFactorial_succ]
    have hsub : a - b = (a - (b + 1)) + 1 := by omega
    have hdf : doubleFact (a - b) = (2 * (a - (b + 1)) + 1) * doubleFact (a - (b + 1)) := by
      rw [hsub, doubleFact_succ]
    have hle : a - b ≤ 2 * (a - (b + 1)) + 1 := by omega
    calc (a - b) * a.descFactorial b * doubleFact (a - (b + 1))
        ≤ (2 * (a - (b + 1)) + 1) * a.descFactorial b * doubleFact (a - (b + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
      _ = a.descFactorial b * ((2 * (a - (b + 1)) + 1) * doubleFact (a - (b + 1))) := by ring
      _ = a.descFactorial b * doubleFact (a - b) := by rw [hdf]
      _ ≤ doubleFact a := h1

private lemma pow_le_descFactorial_mul_exp (a b : ℕ) (hb : b ≤ a) :
    (a : ℝ) ^ b ≤ (a.descFactorial b : ℝ) * Real.exp (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    obtain rfl : b = 0 := by omega
    simp
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  let g : ℕ → ℝ := fun j => (a.descFactorial j : ℝ) * Real.exp (j : ℝ) / (a : ℝ) ^ j
  have hg_step : ∀ j < a, g (j + 1) = g j * (((a - j : ℕ) : ℝ) * Real.exp 1 / (a : ℝ)) := by
    intro j hj
    dsimp only [g]
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add, pow_succ]
    have hne : (a : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hg0 : 1 ≤ g 0 := by simp [g]
  have hga : 1 ≤ g a := by
    dsimp only [g]
    rw [Nat.descFactorial_self, one_le_div (by positivity)]
    have hterm : (a : ℝ) ^ a / (a ! : ℝ) ≤ Real.exp (a : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg ha_pos.le (a + 1)
      have hmem : a ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => (a : ℝ) ^ j / (j ! : ℝ))
        (fun j _ => by positivity) hmem
      exact hle.trans hsum
    have hfac_pos : (0 : ℝ) < (a ! : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have := (div_le_iff₀ hfac_pos).mp hterm
    linarith
  have hg_ge : 1 ≤ g b := by
    by_cases hcase : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) * Real.exp 1
    · have hup : ∀ j ≤ b, 1 ≤ g j := by
        intro j
        induction j with
        | zero => intro _; exact hg0
        | succ j ih =>
          intro hjb
          have h1 : 1 ≤ g j := ih (by omega)
          rw [hg_step j (by omega)]
          have hge1 : 1 ≤ ((a - j : ℕ) : ℝ) * Real.exp 1 / (a : ℝ) := by
            rw [one_le_div ha_pos]
            have hle_nat : a - b ≤ a - j := by omega
            have hle_r : ((a - b : ℕ) : ℝ) ≤ ((a - j : ℕ) : ℝ) := by exact_mod_cast hle_nat
            have hmul := mul_le_mul_of_nonneg_right hle_r (Real.exp_pos 1).le
            exact hcase.trans hmul
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ g j * (((a - j : ℕ) : ℝ) * Real.exp 1 / (a : ℝ)) :=
              mul_le_mul h1 hge1 zero_le_one (by linarith)
      exact hup b le_rfl
    · push Not at hcase
      have hdown : ∀ d : ℕ, d ≤ a - b → 1 ≤ g (a - d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hga
        | succ d ih =>
          intro hd_le
          have h1 : 1 ≤ g (a - d) := ih (by omega)
          have hstep_eq : a - d = (a - (d + 1)) + 1 := by omega
          rw [hstep_eq, hg_step (a - (d + 1)) (by omega)] at h1
          have hle1 : ((a - (a - (d + 1)) : ℕ) : ℝ) * Real.exp 1 / (a : ℝ) ≤ 1 := by
            rw [div_le_one ha_pos]
            have hle_nat : a - (a - (d + 1)) ≤ a - b := by omega
            have hle_r : ((a - (a - (d + 1)) : ℕ) : ℝ) ≤ ((a - b : ℕ) : ℝ) := by exact_mod_cast hle_nat
            have hmul := mul_le_mul_of_nonneg_right hle_r (Real.exp_pos 1).le
            exact hmul.trans hcase.le
          have hgnn : 0 ≤ g (a - (d + 1)) := by dsimp only [g]; positivity
          have h2 : g (a - (d + 1)) * (((a - (a - (d + 1)) : ℕ) : ℝ) * Real.exp 1 / (a : ℝ)) ≤
              g (a - (d + 1)) * 1 := mul_le_mul_of_nonneg_left hle1 hgnn
          linarith
      have := hdown (a - b) le_rfl
      rwa [Nat.sub_sub_self hb] at this
  dsimp only [g] at hg_ge
  exact (one_le_div (by positivity)).mp hg_ge

private lemma card_closedPairings_eq {k m' : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ v : Fin k, d v = 2 * m')
    (𝒞 : Finset (Finset (Fin k)))
    (hdisj : Set.Pairwise (𝒞 : Set (Finset (Fin k))) Disjoint)
    (heven : ∀ U ∈ 𝒞, Even (∑ v ∈ U, d v)) :
    let E_U : Finset (Fin k) → ℕ := fun U => (∑ v ∈ U, d v) / 2
    let E := ∑ U ∈ 𝒞, E_U U
    ((Pairings (Stub d)).filter fun σ =>
      ∀ U ∈ 𝒞, ∀ a : Stub d, a.1 ∈ U → (σ a).1 ∈ U).card =
    (∏ U ∈ 𝒞, doubleFact (E_U U)) * doubleFact (m' - E) := by
  intro E_U E
  let StubIn (U : Finset (Fin k)) := {a : Stub d // a.1 ∈ U}
  let StubOut := {a : Stub d // ∀ U ∈ 𝒞, a.1 ∉ U}
  have hcard_in : ∀ U ∈ 𝒞, Fintype.card (StubIn U) = 2 * E_U U := by
    intro U hU
    have hcard_eq : Fintype.card (StubIn U) = ∑ v ∈ U, d v := by
      rw [Fintype.card_subtype]
      have hsum_img : ∑ v ∈ U, d v =
          ∑ v ∈ U, ((Finset.univ : Finset (Fin (d v))).image fun i => (⟨v, i⟩ : Stub d)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ (fun i j h => eq_of_heq (Sigma.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      rw [hsum_img, ← Finset.card_biUnion]
      · congr 1; ext ⟨v, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro hv; exact ⟨v, hv, i, rfl⟩
        · rintro ⟨w, hw, j, heq⟩; cases heq; exact hw
      · intro u _ v _ huv
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
        exact huv (congrArg Sigma.fst heq).symm
    rw [hcard_eq]
    rcases heven U hU with ⟨r, hr⟩
    dsimp only [E_U]; omega
  have hcard_out : Fintype.card StubOut = 2 * (m' - E) := by
    let InAll := 𝒞.biUnion fun U => Finset.univ.filter fun a : Stub d => a.1 ∈ U
    have hIn_card : InAll.card = 2 * E := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ U ∈ 𝒞, (Finset.univ.filter fun a : Stub d => a.1 ∈ U).card = 2 * E_U U := by
          intro U hU; rw [← Fintype.card_subtype]; exact hcard_in U hU
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      · intro U₁ hU₁ U₂ hU₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact Finset.disjoint_left.mp (hdisj hU₁ hU₂ hne)
          (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
    have htot : InAll.card + Fintype.card StubOut = 2 * m' := by
      rw [Fintype.card_subtype]
      have hcomp : (Finset.univ.filter fun a : Stub d => ∀ U ∈ 𝒞, a.1 ∉ U) =
          Finset.univ \ InAll := by
        ext a; simp [InAll]
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hcard_all : Fintype.card (Stub d) = 2 * m' := by simpa [Stub] using hsum
      have hle : InAll.card ≤ Fintype.card (Stub d) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      omega
    omega
  -- Bijection between ClosedPairings and ((∀ U : 𝒞, Pairings (StubIn U.1)) × Pairings StubOut)
  let RHS := (Fintype.piFinset fun U : 𝒞 => Pairings (StubIn U.1)) ×ˢ Pairings StubOut
  have hRHS_card : RHS.card = (∏ U ∈ 𝒞, doubleFact (E_U U)) * doubleFact (m' - E) := by
    rw [Finset.card_product, Fintype.card_piFinset, card_Pairings_of_card_eq hcard_out]
    congr 1
    rw [← Finset.prod_coe_sort 𝒞]
    refine Finset.prod_congr rfl fun U _ => card_Pairings_of_card_eq (hcard_in U.1 U.2)
  rw [← hRHS_card]
  refine Finset.card_bij
    (fun σ hσ =>
      (fun U a => ⟨σ a.1, (Finset.mem_filter.mp hσ).2 U.1 U.2 a.1 a.2⟩,
       fun a => ⟨σ a.1, fun U hU hmem => by
         have hinv := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1
         have hcl := (Finset.mem_filter.mp hσ).2 U hU (σ a.1) hmem
         rw [hinv] at hcl
         exact a.2 U hU hcl⟩)) ?_ ?_ ?_
  · intro σ hσ
    simp only [RHS, Finset.mem_product, Fintype.mem_piFinset, Pairings, Finset.mem_filter,
      Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨fun U => ⟨fun a => Subtype.ext (hσ.1.1 a.1), fun a h => hσ.1.2 a.1 (congrArg Subtype.val h)⟩,
      ⟨fun a => Subtype.ext (hσ.1.1 a.1), fun a h => hσ.1.2 a.1 (congrArg Subtype.val h)⟩⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
    funext a
    by_cases h : ∃ U ∈ 𝒞, a.1 ∈ U
    · rcases h with ⟨U, hU, haU⟩
      exact congrArg Subtype.val (congrFun (congrFun heq1 ⟨U, hU⟩) ⟨a, haU⟩)
    · push Not at h
      exact congrArg Subtype.val (congrFun heq2 ⟨a, h⟩)
  · rintro ⟨fIn, fOut⟩ hf
    simp only [RHS, Finset.mem_product, Fintype.mem_piFinset, Pairings, Finset.mem_filter,
      Finset.mem_univ, true_and] at hf
    let σ : Stub d → Stub d := fun a =>
      if h : ∃ U ∈ 𝒞, a.1 ∈ U then
        (fIn ⟨Classical.choose h, (Classical.choose_spec h).1⟩ ⟨a, (Classical.choose_spec h).2⟩).1
      else
        (fOut ⟨a, fun U hU ha => h ⟨U, hU, ha⟩⟩).1
    have hσ_in : ∀ (U : Finset (Fin k)) (hU : U ∈ 𝒞) (a : Stub d) (ha : a.1 ∈ U),
        σ a = (fIn ⟨U, hU⟩ ⟨a, ha⟩).1 := by
      intro U hU a ha
      have hex : ∃ V ∈ 𝒞, a.1 ∈ V := ⟨U, hU, ha⟩
      simp only [σ, hex, ↓reduceDIte]
      have huniq : Classical.choose hex = U := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Classical.choose_spec hex).1 hU hne)
          (Classical.choose_spec hex).2 ha
      generalize_proofs h1 h2
      revert h1 h2
      rw [huniq]
      intro h1 h2
      rfl
    have hσ_out : ∀ (a : Stub d) (ha : ∀ U ∈ 𝒞, a.1 ∉ U), σ a = (fOut ⟨a, ha⟩).1 := by
      intro a ha
      have hnex : ¬ ∃ U ∈ 𝒞, a.1 ∈ U := fun ⟨U, hU, hmem⟩ => ha U hU hmem
      simp only [σ, hnex, ↓reduceDIte]
    refine ⟨σ, ?_, ?_⟩
    · simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a
        by_cases h : ∃ U ∈ 𝒞, a.1 ∈ U
        · rcases h with ⟨U, hU, haU⟩
          rw [hσ_in U hU a haU]
          have hmem' : (fIn ⟨U, hU⟩ ⟨a, haU⟩).1.1 ∈ U := (fIn ⟨U, hU⟩ ⟨a, haU⟩).2
          rw [hσ_in U hU _ hmem']
          exact congrArg Subtype.val ((hf.1 ⟨U, hU⟩).1 ⟨a, haU⟩)
        · push Not at h
          rw [hσ_out a h]
          have hmem' : ∀ U ∈ 𝒞, (fOut ⟨a, h⟩).1.1 ∉ U := (fOut ⟨a, h⟩).2
          rw [hσ_out _ hmem']
          exact congrArg Subtype.val (hf.2.1 ⟨a, h⟩)
      · intro a heq
        by_cases h : ∃ U ∈ 𝒞, a.1 ∈ U
        · rcases h with ⟨U, hU, haU⟩
          rw [hσ_in U hU a haU] at heq
          exact (hf.1 ⟨U, hU⟩).2 ⟨a, haU⟩ (Subtype.ext heq)
        · push Not at h
          rw [hσ_out a h] at heq
          exact hf.2.2 ⟨a, h⟩ (Subtype.ext heq)
      · intro U hU a haU
        rw [hσ_in U hU a haU]
        exact (fIn ⟨U, hU⟩ ⟨a, haU⟩).2
    · apply Prod.ext
      · funext U a
        exact Subtype.ext (hσ_in U.1 U.2 a.1 a.2)
      · funext a
        exact Subtype.ext (hσ_out a.1 a.2)

private lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (A : Finset α) (s : ℕ) (w : α → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    (s ! : ℝ) * ∑ B ∈ A.powersetCard s, ∏ a ∈ B, w a ≤ (∑ a ∈ A, w a) ^ s := by
  let Tuples := Fintype.piFinset (fun _ : Fin s => A)
  let InjTuples := Tuples.filter fun f => Function.Injective f
  have h1 : (s ! : ℝ) * ∑ B ∈ A.powersetCard s, ∏ a ∈ B, w a =
      ∑ f ∈ InjTuples, ∏ i : Fin s, w (f i) := by
    have hmaps : ∀ f ∈ InjTuples, Finset.univ.image f ∈ A.powersetCard s := by
      intro f hf
      simp only [InjTuples, Tuples, Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Finset.mem_powersetCard]
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact hf.1 i
      · rw [Finset.card_image_of_injective _ hf.2, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB_sub := (Finset.mem_powersetCard.mp hB).1
    have hB_card := (Finset.mem_powersetCard.mp hB).2
    have hterm : ∀ f ∈ InjTuples.filter (fun f => Finset.univ.image f = B),
        ∏ i : Fin s, w (f i) = ∏ a ∈ B, w a := by
      intro f hf
      simp only [Finset.mem_filter, InjTuples] at hf
      rw [← hf.2, Finset.prod_image (fun i _ j _ h => hf.1.2 h)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count fiber = s!
    have hfib : (InjTuples.filter fun f => Finset.univ.image f = B).card = s ! := by
      have hcard_B : Fintype.card B = s := by rw [Fintype.card_coe, hB_card]
      let eB : B ≃ Fin s := Fintype.equivFinOfCardEq hcard_B
      have hbij : (InjTuples.filter fun f => Finset.univ.image f = B).card =
          (Finset.univ : Finset (Equiv.Perm (Fin s))).card := by
        refine Finset.card_bij
          (fun f hf =>
            Equiv.ofBijective
              (fun i => eB ⟨f i, by
                have himg := (Finset.mem_filter.mp hf).2
                rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
              ⟨fun i j h => by
                have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                exact hinj (congrArg Subtype.val (eB.injective h)),
               fun j => by
                have himg := (Finset.mem_filter.mp hf).2
                have hmem : (eB.symm j).1 ∈ Finset.univ.image f := himg.symm ▸ (eB.symm j).2
                rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
                exact ⟨i, by
                  dsimp only
                  have hsub : (⟨f i, by rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : B) =
                      eB.symm j := Subtype.ext hi
                  rw [hsub, Equiv.apply_symm_apply]⟩⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro f₁ hf₁ f₂ hf₂ heq
          funext i
          have h := Equiv.congr_fun heq i
          exact congrArg Subtype.val (eB.injective h)
        · intro π _
          refine ⟨fun i => (eB.symm (π i)).1, ?_, ?_⟩
          · simp only [Finset.mem_filter, InjTuples, Tuples, Fintype.mem_piFinset]
            refine ⟨⟨fun i => hB_sub (eB.symm (π i)).2,
              fun i j h => π.injective (eB.symm.injective (Subtype.ext h))⟩, ?_⟩
            ext a
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (eB.symm (π i)).2
            · intro ha
              refine ⟨π.symm (eB ⟨a, ha⟩), ?_⟩
              simp
          · ext i
            simp
      rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hfib.symm
  rw [h1]
  have h2 : ∑ f ∈ InjTuples, ∏ i : Fin s, w (f i) ≤ ∑ f ∈ Tuples, ∏ i : Fin s, w (f i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f hf _ => ?_
    rw [Fintype.mem_piFinset] at hf
    exact Finset.prod_nonneg fun i _ => hw (f i) (hf i)
  have h3 : ∑ f ∈ Tuples, ∏ i : Fin s, w (f i) = (∑ a ∈ A, w a) ^ s := by
    dsimp only [Tuples]
    rw [← Finset.prod_univ_sum]
    simp
  exact h2.trans_eq h3

lemma card_manyComp_pairings_le {k m' D : ℕ} (d : Fin k → ℕ) {δ : ℝ}
    (hd : ∀ v : Fin k, 2 ≤ d v ∧ d v ≤ D)
    (hsum : ∑ v : Fin k, d v = 2 * m')
    (hk : 3 ≤ k) (hkm : k ≤ m')
    (hδ0 : 0 < δ) :
    let L := ⌈2 / δ⌉₊ + 1
    let s := ⌈(δ / 2) * (k : ℝ)⌉₊
    (((Pairings (Stub d)).filter fun σ =>
      ∃ hinv : ∀ a, σ (σ a) = a,
        δ * (k : ℝ) < (Fintype.card (pairingGraph σ hinv).ConnectedComponent : ℝ)).card : ℝ) ≤
      ((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ) * (doubleFact m' : ℝ) := by
  intro L s
  let ManyComp := (Pairings (Stub d)).filter fun σ =>
    ∃ hinv : ∀ a, σ (σ a) = a,
      δ * (k : ℝ) < (Fintype.card (pairingGraph σ hinv).ConnectedComponent : ℝ)
  let SmallSets : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun U => 1 ≤ U.card ∧ U.card ≤ L
  let GoodFam : Finset (Finset (Finset (Fin k))) :=
    (SmallSets.powersetCard s).filter fun 𝒞 =>
      Set.Pairwise (𝒞 : Set (Finset (Fin k))) Disjoint ∧ ∀ U ∈ 𝒞, Even (∑ v ∈ U, d v)
  let Closed (𝒞 : Finset (Finset (Fin k))) :=
    (Pairings (Stub d)).filter fun σ => ∀ U ∈ 𝒞, ∀ a : Stub d, a.1 ∈ U → (σ a).1 ∈ U
  -- Step 1: Every σ ∈ ManyComp belongs to Closed 𝒞 for some 𝒞 ∈ GoodFam
  have hcover : ManyComp ⊆ GoodFam.biUnion Closed := by
    intro σ hσ
    simp only [ManyComp, Finset.mem_filter] at hσ
    rcases hσ with ⟨hσ_pair, hinv, hcc_gt⟩
    let G := pairingGraph σ hinv
    let verts : G.ConnectedComponent → Finset (Fin k) :=
      fun c => Finset.univ.filter fun v => G.connectedComponentMk v = c
    have hverts_ne : ∀ c, (verts c).Nonempty := fun c => by
      rcases c.exists_rep with ⟨v, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hverts_disj : Set.Pairwise (Set.univ : Set G.ConnectedComponent) (fun c₁ c₂ => Disjoint (verts c₁) (verts c₂)) := by
      intro c₁ _ c₂ _ hne
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hverts_sum : ∑ c : G.ConnectedComponent, (verts c).card = k := by
      have h1 : (Finset.univ : Finset (Fin k)).card =
          ∑ c ∈ (Finset.univ : Finset G.ConnectedComponent), (verts c).card :=
        Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ _)
      simpa using h1.symm
    let Small := (Finset.univ : Finset G.ConnectedComponent).filter fun c => (verts c).card ≤ L
    let Large := (Finset.univ : Finset G.ConnectedComponent).filter fun c => ¬ ((verts c).card ≤ L)
    have hLarge_le : (Large.card : ℝ) ≤ (δ / 2) * (k : ℝ) := by
      have h1 : Large.card * L ≤ k := by
        calc Large.card * L
            = ∑ _ ∈ Large, L := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ Large, (verts c).card := Finset.sum_le_sum fun c hc => by
              have := (Finset.mem_filter.mp hc).2; omega
          _ ≤ ∑ c : G.ConnectedComponent, (verts c).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = k := hverts_sum
      have h1r : (Large.card : ℝ) * (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hL_gt : 2 / δ ≤ (L : ℝ) := by
        have : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
        have : (L : ℝ) = (⌈2 / δ⌉₊ : ℝ) + 1 := by simp [L]
        linarith
      have h2 : (Large.card : ℝ) * (2 / δ) ≤ (k : ℝ) :=
        (mul_le_mul_of_nonneg_left hL_gt (Nat.cast_nonneg _)).trans h1r
      have h3 : (Large.card : ℝ) * 2 ≤ δ * (k : ℝ) := by
        have := (div_le_iff₀ hδ0).mp (by simpa [mul_div_assoc] using h2 : (Large.card : ℝ) * 2 / δ ≤ (k : ℝ))
        linarith
      linarith
    have hSmall_ge : s ≤ Small.card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G.ConnectedComponent)) (fun c => (verts c).card ≤ L)
      have htot_r : (Small.card : ℝ) + (Large.card : ℝ) =
          (Fintype.card G.ConnectedComponent : ℝ) := by
        exact_mod_cast (by simpa [Small, Large] using htot)
      have hgt : (δ / 2) * (k : ℝ) < (Small.card : ℝ) := by linarith
      exact Nat.ceil_le.mpr hgt.le
    obtain ⟨C0, hC0_sub, hC0_card⟩ := Finset.exists_subset_card_eq hSmall_ge
    let 𝒞 : Finset (Finset (Fin k)) := C0.image verts
    have hinj_v : Function.Injective verts := by
      intro c₁ c₂ heq
      by_contra hne
      obtain ⟨v, hv⟩ := hverts_ne c₁
      exact Finset.disjoint_left.mp (hverts_disj trivial trivial hne) hv (heq ▸ hv)
    have hclosed_c : ∀ c : G.ConnectedComponent, ∀ a : Stub d, a.1 ∈ verts c → (σ a).1 ∈ verts c := by
      intro c ⟨u, i⟩ hu
      simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases heqv : (σ ⟨u, i⟩).1 = u
      · rwa [heqv]
      · have hadj : G.Adj u (σ ⟨u, i⟩).1 :=
          ⟨Ne.symm heqv, i, (σ ⟨u, i⟩).2, rfl⟩
        rw [← hu]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
    have hpair_props := (Finset.mem_filter.mp hσ_pair).2
    rw [Finset.mem_biUnion]
    refine ⟨𝒞, ?_, ?_⟩
    · simp only [GoodFam, Finset.mem_filter, Finset.mem_powersetCard, SmallSets]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro U hU
        rcases Finset.mem_image.mp hU with ⟨c, hc, rfl⟩
        have hcS := Finset.mem_filter.mp (hC0_sub hc)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr (hverts_ne c), hcS.2⟩
      · rw [Finset.card_image_of_injective _ hinj_v, hC0_card]
      · intro U₁ hU₁ U₂ hU₂ hne
        rcases Finset.mem_image.mp hU₁ with ⟨c₁, _, rfl⟩
        rcases Finset.mem_image.mp hU₂ with ⟨c₂, _, rfl⟩
        exact hverts_disj trivial trivial (fun h => hne (congrArg verts h))
      · intro U hU
        rcases Finset.mem_image.mp hU with ⟨c, _, rfl⟩
        have hcard_eq : Fintype.card {a : Stub d // a.1 ∈ verts c} = ∑ v ∈ verts c, d v := by
          rw [Fintype.card_subtype]
          have hsum_img : ∑ v ∈ verts c, d v =
              ∑ v ∈ verts c, ((Finset.univ : Finset (Fin (d v))).image fun i => (⟨v, i⟩ : Stub d)).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_image_of_injective _ (fun i j h => eq_of_heq (Sigma.mk.inj h).2),
              Finset.card_univ, Fintype.card_fin]
          rw [hsum_img, ← Finset.card_biUnion]
          · congr 1; ext ⟨v, i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro hv; exact ⟨v, hv, i, rfl⟩
            · rintro ⟨w, hw, j, heq⟩; cases heq; exact hw
          · intro u _ v _ huv
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
            exact huv (congrArg Sigma.fst heq).symm
        rw [← hcard_eq]
        exact even_card_of_pairing
          (σ := fun a : {a : Stub d // a.1 ∈ verts c} => ⟨σ a.1, hclosed_c c a.1 a.2⟩)
          (fun a => Subtype.ext (hpair_props.1 a.1))
          (fun a h => hpair_props.2 a.1 (congrArg Subtype.val h))
    · simp only [Closed, Finset.mem_filter]
      refine ⟨hσ_pair, fun U hU a ha => ?_⟩
      rcases Finset.mem_image.mp hU with ⟨c, _, rfl⟩
      exact hclosed_c c a ha
  -- Step 2: Bound each (Closed 𝒞).card
  let w : Finset (Fin k) → ℝ := fun U => (((D * L) ! : ℝ) * Real.exp (L : ℝ)) / (k : ℝ) ^ U.card
  have hterm_le : ∀ 𝒞 ∈ GoodFam,
      ((Closed 𝒞).card : ℝ) ≤ (doubleFact m' : ℝ) * ∏ U ∈ 𝒞, w U := by
    intro 𝒞 h𝒞
    simp only [GoodFam, Finset.mem_filter, Finset.mem_powersetCard, SmallSets] at h𝒞
    rcases h𝒞 with ⟨⟨hsub, hcard_𝒞⟩, hdisj, heven⟩
    have hcl := card_closedPairings_eq d hsum 𝒞 hdisj heven
    dsimp only at hcl
    let E_U : Finset (Fin k) → ℕ := fun U => (∑ v ∈ U, d v) / 2
    let E := ∑ U ∈ 𝒞, E_U U
    let R := ∑ U ∈ 𝒞, U.card
    have hR_le_E : R ≤ E := by
      refine Finset.sum_le_sum fun U hU => ?_
      have h2 : 2 * U.card ≤ ∑ v ∈ U, d v := by
        calc 2 * U.card = ∑ _ ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ U, d v := Finset.sum_le_sum fun v _ => (hd v).1
      rcases heven U hU with ⟨r, hr⟩
      dsimp only [E_U]; omega
    have hE_le_m' : E ≤ m' := by
      have h2E : 2 * E = ∑ U ∈ 𝒞, ∑ v ∈ U, d v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        rcases heven U hU with ⟨r, hr⟩
        dsimp only [E_U]; omega
      have hle_tot : ∑ U ∈ 𝒞, ∑ v ∈ U, d v ≤ ∑ v : Fin k, d v := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hprod_df : (∏ U ∈ 𝒞, (doubleFact (E_U U) : ℝ)) ≤ ∏ _ ∈ 𝒞, (((D * L) ! : ℝ)) := by
      refine Finset.prod_le_prod (fun U _ => Nat.cast_nonneg _) fun U hU => ?_
      have hU_leL : U.card ≤ L := (Finset.mem_filter.mp (hsub hU)).2.2
      have h2EU : 2 * E_U U ≤ D * L := by
        have h1 : 2 * E_U U ≤ ∑ v ∈ U, d v := Nat.mul_div_le _ 2
        have h2 : ∑ v ∈ U, d v ≤ U.card * D := by
          calc ∑ v ∈ U, d v ≤ ∑ _ ∈ U, D := Finset.sum_le_sum fun v _ => (hd v).2
            _ = U.card * D := by rw [Finset.sum_const, smul_eq_mul]
        have h3 : U.card * D ≤ L * D := Nat.mul_le_mul_right D hU_leL
        nlinarith
      have hle_fac : doubleFact (E_U U) ≤ (D * L)! :=
        (doubleFact_le_factorial_two_mul (E_U U)).trans (Nat.factorial_le h2EU)
      exact_mod_cast hle_fac
    -- Bound doubleFact (m' - E) ≤ (exp R / k^R) * doubleFact m'
    have htail : (doubleFact (m' - E) : ℝ) ≤ (Real.exp (R : ℝ) / (k : ℝ) ^ R) * (doubleFact m' : ℝ) := by
      have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have he_lt_k : Real.exp 1 < (k : ℝ) := by
        have h1 := Real.exp_one_lt_d9
        have h2 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hk_div_e : 1 ≤ (k : ℝ) / Real.exp 1 := (one_le_div (Real.exp_pos 1)).mpr he_lt_k.le
      have hke_le_me : (k : ℝ) / Real.exp 1 ≤ (m' : ℝ) / Real.exp 1 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkm) (Real.exp_pos 1).le
      have hpow_le : ((k : ℝ) / Real.exp 1) ^ R ≤ ((m' : ℝ) / Real.exp 1) ^ E := by
        calc ((k : ℝ) / Real.exp 1) ^ R
            ≤ ((m' : ℝ) / Real.exp 1) ^ R := pow_le_pow_left₀ (by positivity) hke_le_me R
          _ ≤ ((m' : ℝ) / Real.exp 1) ^ E := pow_le_pow_right₀ (hk_div_e.trans hke_le_me) hR_le_E
      have h1 : (m' : ℝ) ^ E * (doubleFact (m' - E) : ℝ) ≤ (doubleFact m' : ℝ) * Real.exp (E : ℝ) := by
        have ha := pow_le_descFactorial_mul_exp m' E hE_le_m'
        have hb : (m'.descFactorial E : ℝ) * (doubleFact (m' - E) : ℝ) ≤ (doubleFact m' : ℝ) := by
          exact_mod_cast descFactorial_mul_doubleFact_le m' E hE_le_m'
        calc (m' : ℝ) ^ E * (doubleFact (m' - E) : ℝ)
            ≤ ((m'.descFactorial E : ℝ) * Real.exp (E : ℝ)) * (doubleFact (m' - E) : ℝ) :=
              mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
          _ = ((m'.descFactorial E : ℝ) * (doubleFact (m' - E) : ℝ)) * Real.exp (E : ℝ) := by ring
          _ ≤ (doubleFact m' : ℝ) * Real.exp (E : ℝ) :=
              mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      have hpow_exp : ∀ t : ℕ, (Real.exp 1) ^ t = Real.exp (t : ℝ) := fun t => by
        rw [← Real.exp_nat_mul, mul_one]
      have h2 : ((k : ℝ) ^ R / Real.exp (R : ℝ)) * (doubleFact (m' - E) : ℝ) ≤ (doubleFact m' : ℝ) := by
        rw [div_pow, div_pow, hpow_exp, hpow_exp] at hpow_le
        calc ((k : ℝ) ^ R / Real.exp (R : ℝ)) * (doubleFact (m' - E) : ℝ)
            ≤ ((m' : ℝ) ^ E / Real.exp (E : ℝ)) * (doubleFact (m' - E) : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
          _ = ((m' : ℝ) ^ E * (doubleFact (m' - E) : ℝ)) / Real.exp (E : ℝ) := by ring
          _ ≤ ((doubleFact m' : ℝ) * Real.exp (E : ℝ)) / Real.exp (E : ℝ) :=
              div_le_div_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (doubleFact m' : ℝ) := mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
      have hkr_pos : (0 : ℝ) < (k : ℝ) ^ R / Real.exp (R : ℝ) := by positivity
      have h3 := (le_div_iff₀' hkr_pos).mpr h2
      have h4 : (doubleFact m' : ℝ) / ((k : ℝ) ^ R / Real.exp (R : ℝ)) =
          Real.exp (R : ℝ) / (k : ℝ) ^ R * (doubleFact m' : ℝ) := by
        rw [div_div_eq_mul_div]; ring
      exact h3.trans_eq h4
    have hexp_R : Real.exp (R : ℝ) / (k : ℝ) ^ R ≤ ∏ U ∈ 𝒞, (Real.exp (L : ℝ) / (k : ℝ) ^ U.card) := by
      have heq1 : Real.exp (R : ℝ) = ∏ U ∈ 𝒞, Real.exp (U.card : ℝ) := by
        dsimp only [R]; rw [Nat.cast_sum, Real.exp_sum]
      have heq2 : (k : ℝ) ^ R = ∏ U ∈ 𝒞, (k : ℝ) ^ U.card := by
        dsimp only [R]; rw [Finset.prod_pow_eq_pow_sum]
      rw [heq1, heq2, ← Finset.prod_div_distrib]
      refine Finset.prod_le_prod (fun U _ => by positivity) fun U hU => ?_
      have hU_leL : U.card ≤ L := (Finset.mem_filter.mp (hsub hU)).2.2
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by exact_mod_cast hU_leL)) (by positivity)
    have hcl_r : ((Closed 𝒞).card : ℝ) = (∏ U ∈ 𝒞, (doubleFact (E_U U) : ℝ)) * (doubleFact (m' - E) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hcl
      simpa [Closed, Nat.cast_mul, Nat.cast_prod] using this
    rw [hcl_r]
    calc (∏ U ∈ 𝒞, (doubleFact (E_U U) : ℝ)) * (doubleFact (m' - E) : ℝ)
        ≤ (∏ _ ∈ 𝒞, (((D * L) ! : ℝ))) * ((Real.exp (R : ℝ) / (k : ℝ) ^ R) * (doubleFact m' : ℝ)) :=
          mul_le_mul hprod_df htail (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ ≤ (∏ _ ∈ 𝒞, (((D * L) ! : ℝ))) * ((∏ U ∈ 𝒞, (Real.exp (L : ℝ) / (k : ℝ) ^ U.card)) * (doubleFact m' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_R (Nat.cast_nonneg _))
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = (doubleFact m' : ℝ) * ∏ U ∈ 𝒞, (((D * L) ! : ℝ) * (Real.exp (L : ℝ) / (k : ℝ) ^ U.card)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (doubleFact m' : ℝ) * ∏ U ∈ 𝒞, w U := by
          congr 1; refine Finset.prod_congr rfl fun U _ => by dsimp only [w]; ring
  -- Step 3: Sum over GoodFam ⊆ SmallSets.powersetCard s and apply factorial_mul_sum_powersetCard_prod_le
  have hsum_Small : ∑ U ∈ SmallSets, w U ≤ (L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ) := by
    have hpart : ∑ U ∈ SmallSets, w U =
        ∑ r ∈ Finset.Icc 1 L, ∑ U ∈ SmallSets.filter (fun U => U.card = r), w U := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 L)]
      intro U hU
      have := (Finset.mem_filter.mp hU).2
      exact Finset.mem_Icc.mpr this
    rw [hpart]
    have hinner : ∀ r ∈ Finset.Icc 1 L,
        ∑ U ∈ SmallSets.filter (fun U => U.card = r), w U ≤ (((D * L) ! : ℝ)) * Real.exp (L : ℝ) := by
      intro r hr
      have hr_in := Finset.mem_Icc.mp hr
      have hfilt_eq : SmallSets.filter (fun U => U.card = r) =
          (Finset.univ : Finset (Fin k)).powersetCard r := by
        ext U; simp [SmallSets, Finset.mem_powersetCard]
        intro h; exact ⟨Finset.card_pos.mp (by omega), by omega⟩
      rw [hfilt_eq]
      have hterm_r : ∀ U ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          w U = (((D * L) ! : ℝ) * Real.exp (L : ℝ)) / (k : ℝ) ^ r := fun U hU => by
        dsimp only [w]; rw [(Finset.mem_powersetCard.mp hU).2]
      rw [Finset.sum_congr rfl hterm_r, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hch_le : (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by
        have h1 : k.choose r ≤ k.descFactorial r := by
          have := Nat.descFactorial_eq_factorial_mul_choose k r
          have hpos : 0 < r ! := Nat.factorial_pos r
          nlinarith
        have h2 : k.descFactorial r ≤ k ^ r := Nat.descFactorial_le_pow k r
        exact_mod_cast h1.trans h2
      have hk_rpos : (0 : ℝ) < (k : ℝ) ^ r := by positivity
      calc (k.choose r : ℝ) * ((((D * L) ! : ℝ) * Real.exp (L : ℝ)) / (k : ℝ) ^ r)
          ≤ (k : ℝ) ^ r * ((((D * L) ! : ℝ) * Real.exp (L : ℝ)) / (k : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = (((D * L) ! : ℝ)) * Real.exp (L : ℝ) := mul_div_cancel₀ _ hk_rpos.ne'
    calc ∑ r ∈ Finset.Icc 1 L, ∑ U ∈ SmallSets.filter (fun U => U.card = r), w U
        ≤ ∑ _ ∈ Finset.Icc 1 L, ((((D * L) ! : ℝ)) * Real.exp (L : ℝ)) := Finset.sum_le_sum hinner
      _ = ((Finset.Icc 1 L).card : ℝ) * ((((D * L) ! : ℝ)) * Real.exp (L : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ) := by
          rw [Nat.card_Icc]; simp [mul_assoc]
  have hmc_le : (ManyComp.card : ℝ) ≤
      (doubleFact m' : ℝ) * ∑ 𝒞 ∈ SmallSets.powersetCard s, ∏ U ∈ 𝒞, w U := by
    have h1 : (ManyComp.card : ℝ) ≤ ∑ 𝒞 ∈ GoodFam, ((Closed 𝒞).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 : ∑ 𝒞 ∈ GoodFam, ((Closed 𝒞).card : ℝ) ≤
        ∑ 𝒞 ∈ GoodFam, (doubleFact m' : ℝ) * ∏ U ∈ 𝒞, w U := Finset.sum_le_sum hterm_le
    have h3 : ∑ 𝒞 ∈ GoodFam, ∏ U ∈ 𝒞, w U ≤ ∑ 𝒞 ∈ SmallSets.powersetCard s, ∏ U ∈ 𝒞, w U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.prod_nonneg fun _ _ => by dsimp only [w]; positivity
    calc (ManyComp.card : ℝ)
        ≤ ∑ 𝒞 ∈ GoodFam, (doubleFact m' : ℝ) * ∏ U ∈ 𝒞, w U := h1.trans h2
      _ = (doubleFact m' : ℝ) * ∑ 𝒞 ∈ GoodFam, ∏ U ∈ 𝒞, w U := (Finset.mul_sum _ _ _).symm
      _ ≤ (doubleFact m' : ℝ) * ∑ 𝒞 ∈ SmallSets.powersetCard s, ∏ U ∈ 𝒞, w U :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hfac_s : (0 : ℝ) < (s ! : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hps := factorial_mul_sum_powersetCard_prod_le SmallSets s w (fun _ _ => by dsimp only [w]; positivity)
  have hps2 : ∑ 𝒞 ∈ SmallSets.powersetCard s, ∏ U ∈ 𝒞, w U ≤
      ((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ) := by
    rw [le_div_iff₀' hfac_s]
    exact hps.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by dsimp only [w]; positivity) hsum_Small s)
  calc (ManyComp.card : ℝ)
      ≤ (doubleFact m' : ℝ) * ∑ 𝒞 ∈ SmallSets.powersetCard s, ∏ U ∈ 𝒞, w U := hmc_le
    _ ≤ (doubleFact m' : ℝ) * (((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ)) :=
        mul_le_mul_of_nonneg_left hps2 (Nat.cast_nonneg _)
    _ = ((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ) * (doubleFact m' : ℝ) :=
        mul_comm _ _

/-! ### Section 6: Component-Stitching Lemma and Binomial Tail Bound -/

private lemma exists_nonbridge_in_component {k : ℕ} (H : SimpleGraph (Fin k))
    (hmin : ∀ v : Fin k, 2 ≤ H.degree v) (c : H.ConnectedComponent) :
    ∃ u v : Fin k, H.connectedComponentMk u = c ∧ H.connectedComponentMk v = c ∧
      H.Adj u v ∧ ¬ H.IsBridge s(u, v) := by
  let S : Finset (Fin k) := Finset.univ.filter fun w => H.connectedComponentMk w = c
  let Hc : SimpleGraph S := H.induce (S : Set (Fin k))
  have hS_ne : Nonempty S := by
    rcases c.exists_rep with ⟨w, rfl⟩
    exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hHc_conn : Hc.Connected := by
    refine ⟨fun x y => ?_⟩
    have hreach : H.Reachable x.1 y.1 :=
      SimpleGraph.ConnectedComponent.eq.mp ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)
    obtain ⟨p⟩ := hreach
    have hmem : ∀ w ∈ p.support, w ∈ S := fun w hw => by
      have hr : H.Reachable x.1 w := (p.takeUntil w hw).reachable
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.eq.mpr hr).symm.trans (Finset.mem_filter.mp x.2).2⟩
    have lift : ∀ {a b : Fin k} (q : H.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        (∀ w ∈ q.support, w ∈ S) → Hc.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
      | @cons a b' d hab q' ih =>
        intro ha hd hsup
        have hb' : b' ∈ S := hsup b' (by simp)
        have hstep : Hc.Adj ⟨a, ha⟩ ⟨b', hb'⟩ := hab
        have hrest := ih hb' hd (fun w hw => hsup w (by simp [hw]))
        exact hstep.reachable.trans hrest
    exact lift p x.2 y.2 hmem
  have hHc_deg : ∀ x : S, 2 ≤ Hc.degree x := by
    intro x
    have hbij : (Hc.neighborFinset x).card = (H.neighborFinset x.1).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (SimpleGraph.ConnectedComponent.eq.mpr hw.reachable).symm.trans (Finset.mem_filter.mp x.2).2⟩
        exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij, SimpleGraph.card_neighborFinset_eq_degree]
    exact hmin x.1
  have hnot_acyc : ¬ Hc.IsAcyclic := by
    intro hacyc
    have htree : Hc.IsTree := ⟨hHc_conn, hacyc⟩
    have hcard_e := htree.card_edgeFinset
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges Hc
    have hge : 2 * Fintype.card S ≤ ∑ x : S, Hc.degree x := by
      calc 2 * Fintype.card S = ∑ _ : S, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ x : S, Hc.degree x := Finset.sum_le_sum fun x _ => hHc_deg x
    have hpos : 1 ≤ Fintype.card S := Fintype.card_pos
    omega
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨e, he_mem, hnot_br⟩ := hnot_acyc
  induction e using Sym2.ind with
  | _ x y =>
    have hadj_c : Hc.Adj x y := he_mem
    have hadj : H.Adj x.1 y.1 := hadj_c
    refine ⟨x.1, y.1, (Finset.mem_filter.mp x.2).2, (Finset.mem_filter.mp y.2).2, hadj, ?_⟩
    intro hbr
    apply hnot_br
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (by exact hadj_c)]
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (by exact hadj)] at hbr
    intro w p hp hmem
    let fHom := (SimpleGraph.Embedding.induce (G := H) (S : Set (Fin k))).toHom
    let q := p.map fHom
    have hq_cyc : q.IsCycle := hp.map (SimpleGraph.Embedding.induce (G := H) (S : Set (Fin k))).injective
    have hq_mem : s(x.1, y.1) ∈ q.edges := by
      dsimp only [q]
      rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨s(x, y), hmem, rfl⟩
    exact hbr q hq_cyc hq_mem

private lemma reachable_deleteEdges_nonbridge_per_comp {k : ℕ} (H : SimpleGraph (Fin k))
    (E_del : Finset (Sym2 (Fin k)))
    (hnb : ∀ e ∈ E_del, ¬ H.IsBridge e)
    (huniq : ∀ e₁ ∈ E_del, ∀ e₂ ∈ E_del, ∀ u₁ v₁ u₂ v₂,
      e₁ = s(u₁, v₁) → e₂ = s(u₂, v₂) →
      H.connectedComponentMk u₁ = H.connectedComponentMk u₂ → e₁ = e₂)
    {x y : Fin k} :
    (H.deleteEdges (E_del : Set (Sym2 (Fin k)))).Reachable x y ↔ H.Reachable x y := by
  constructor
  · exact SimpleGraph.Reachable.mono (SimpleGraph.deleteEdges_le _)
  · intro hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w huv q ih =>
      have hstep : (H.deleteEdges (E_del : Set (Sym2 (Fin k)))).Reachable u v := by
        by_cases hmem : s(u, v) ∈ E_del
        · have hnotbr : ¬ H.IsBridge s(u, v) := hnb _ hmem
          rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges] at hnotbr
          push Not at hnotbr
          obtain ⟨r, hr_notmem⟩ := hnotbr
          refine ⟨r.transfer (H.deleteEdges (E_del : Set (Sym2 (Fin k)))) ?_⟩
          intro e he_r
          have he_H : e ∈ H.edgeSet := r.edges_subset_edgeSet he_r
          rw [SimpleGraph.edgeSet_deleteEdges]
          refine ⟨he_H, fun he_del => ?_⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha_sup : a ∈ r.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges r he_r
            have hreach_ua : H.Reachable u a := (r.takeUntil a ha_sup).reachable
            have hcc : H.connectedComponentMk u = H.connectedComponentMk a :=
              SimpleGraph.ConnectedComponent.eq.mpr hreach_ua
            have heq : s(u, v) = s(a, b) := huniq _ hmem _ he_del u v a b rfl rfl hcc
            exact hr_notmem (heq ▸ he_r)
        · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hmem⟩)
      exact hstep.trans ih

lemma card_minDeg2Graphs_fewComp_le {k m' t0 : ℕ} (hk : 1 ≤ k) :
    ((minDeg2Graphs k m').filter fun H => Fintype.card H.ConnectedComponent ≤ t0).card ≤
      (connMinDeg2Graphs k m').card * (∑ t ∈ Finset.range (t0 + 1), m'.choose t) := by
  let LHS := (minDeg2Graphs k m').filter fun H => Fintype.card H.ConnectedComponent ≤ t0
  let RHS := (connMinDeg2Graphs k m').sigma fun G =>
    G.edgeFinset.powerset.filter fun F => F.card ≤ t0
  have hRHS_card : RHS.card =
      (connMinDeg2Graphs k m').card * (∑ t ∈ Finset.range (t0 + 1), m'.choose t) := by
    rw [Finset.card_sigma]
    have hterm : ∀ H' ∈ connMinDeg2Graphs k m',
        (H'.edgeFinset.powerset.filter fun F => F.card ≤ t0).card =
          ∑ t ∈ Finset.range (t0 + 1), m'.choose t := by
      intro H' hH'
      have hcardE : H'.edgeFinset.card = m' :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hH').1).2.1
      have hpart : (H'.edgeFinset.powerset.filter fun F => F.card ≤ t0).card =
          ∑ t ∈ Finset.range (t0 + 1),
            ((H'.edgeFinset.powerset.filter fun F => F.card ≤ t0).filter fun F => F.card = t).card :=
        Finset.card_eq_sum_card_fiberwise (fun F hF => Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hF).2; omega))
      rw [hpart]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ t0 := by rw [Finset.mem_range] at ht; omega
      have hfilt : (H'.edgeFinset.powerset.filter fun F => F.card ≤ t0).filter (fun F => F.card = t) =
          H'.edgeFinset.powersetCard t := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
        · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, ht_le⟩, rfl⟩
      rw [hfilt, Finset.card_powersetCard, hcardE]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [← hRHS_card]
  -- Construct stitching pair (H', E_add) for each H ∈ LHS
  have hstitch : ∀ H ∈ LHS,
      ∃ (H' : SimpleGraph (Fin k)) (E_add : Finset (Sym2 (Fin k))),
        ⟨H', E_add⟩ ∈ RHS ∧
        ∀ x y : Fin k,
          H.Adj x y ↔
            (H'.deleteEdges (E_add : Set (Sym2 (Fin k)))).Adj x y ∨
            (x ≠ y ∧ (H'.deleteEdges (E_add : Set (Sym2 (Fin k)))).Reachable x y ∧
              (∃ e ∈ E_add, x ∈ e) ∧ (∃ e ∈ E_add, y ∈ e)) := by
    intro H hH
    simp only [LHS, minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    rcases hH with ⟨⟨hEcard, hmin⟩, hcc_le⟩
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let t := Fintype.card H.ConnectedComponent
    have ht_pos : 1 ≤ t := Fintype.card_pos
    by_cases ht1 : t = 1
    · -- Already connected! Map H ↦ (H, ∅)
      have hconn : H.Connected := by
        refine ⟨fun u v => ?_⟩
        have hsub : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)
      refine ⟨H, ∅, ?_, ?_⟩
      · simp only [RHS, Finset.mem_sigma, connMinDeg2Graphs, minDeg2Graphs, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_powerset, Finset.empty_subset, Finset.card_empty,
          Nat.zero_le, and_self, and_true]
        exact ⟨⟨hEcard, hmin⟩, hconn⟩
      · intro x y
        simp
    · -- t ≥ 2: pick one non-bridge edge e_i = s(u_i, v_i) in each component C_i and rewire in a cycle!
      have ht2 : 2 ≤ t := by omega
      let eC : Fin t ≃ H.ConnectedComponent := (Fintype.equivFinOfCardEq (rfl : Fintype.card H.ConnectedComponent = t)).symm
      have hpick : ∀ i : Fin t, ∃ uv : Fin k × Fin k,
          H.connectedComponentMk uv.1 = eC i ∧ H.connectedComponentMk uv.2 = eC i ∧
          H.Adj uv.1 uv.2 ∧ ¬ H.IsBridge s(uv.1, uv.2) := fun i => by
        obtain ⟨u, v, hu, hv, hadj, hnb⟩ := exists_nonbridge_in_component H hmin (eC i)
        exact ⟨(u, v), hu, hv, hadj, hnb⟩
      let u : Fin t → Fin k := fun i => (Classical.choose (hpick i)).1
      let v : Fin t → Fin k := fun i => (Classical.choose (hpick i)).2
      have hu_cc : ∀ i, H.connectedComponentMk (u i) = eC i := fun i => (Classical.choose_spec (hpick i)).1
      have hv_cc : ∀ i, H.connectedComponentMk (v i) = eC i := fun i => (Classical.choose_spec (hpick i)).2.1
      have huv_adj : ∀ i, H.Adj (u i) (v i) := fun i => (Classical.choose_spec (hpick i)).2.2.1
      have huv_nb : ∀ i, ¬ H.IsBridge s(u i, v i) := fun i => (Classical.choose_spec (hpick i)).2.2.2
      have huv_ne : ∀ i, u i ≠ v i := fun i => (huv_adj i).ne
      let nxt : Fin t → Fin t := fun i => ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩
      let prv : Fin t → Fin t := fun i => ⟨(i.1 + t - 1) % t, Nat.mod_lt _ (by omega)⟩
      have hnxt_ne : ∀ i, nxt i ≠ i := by
        intro ⟨j, hj⟩ h
        have hv' := congrArg Fin.val h
        dsimp only [nxt] at hv'
        by_cases hj1 : j + 1 < t
        · rw [Nat.mod_eq_of_lt hj1] at hv'; omega
        · have hj_eq : j + 1 = t := by omega
          rw [hj_eq, Nat.mod_self] at hv'; omega
      have hnxt_prv : ∀ i, nxt (prv i) = i := by
        intro ⟨j, hj⟩; apply Fin.ext; dsimp only [nxt, prv]
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : 0 + t - 1 = t - 1 := by omega
          have h2 : t - 1 < t := by omega
          have h3 : t - 1 + 1 = t := by omega
          rw [h1, Nat.mod_eq_of_lt h2, h3, Nat.mod_self]
        · have h1 : j + t - 1 = t + (j - 1) := by omega
          have h2 : j - 1 < t := by omega
          have h3 : j - 1 + 1 = j := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt hj]
      have hprv_nxt : ∀ i, prv (nxt i) = i := by
        intro ⟨j, hj⟩; apply Fin.ext; dsimp only [nxt, prv]
        by_cases hj1 : j + 1 < t
        · have h1 : j + 1 + t - 1 = t + j := by omega
          rw [Nat.mod_eq_of_lt hj1, h1, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        · have hj_eq : j + 1 = t := by omega
          have h1 : 0 + t - 1 = t - 1 := by omega
          have h2 : t - 1 < t := by omega
          rw [hj_eq, Nat.mod_self, h1, Nat.mod_eq_of_lt h2]; omega
      have hnxt_inj : Function.Injective nxt := fun i j h => by
        rw [← hprv_nxt i, ← hprv_nxt j, h]
      let E_del : Finset (Sym2 (Fin k)) := Finset.univ.image fun i => s(u i, v i)
      let E_add : Finset (Sym2 (Fin k)) := Finset.univ.image fun i => s(v i, u (nxt i))
      have hE_del_sub : E_del ⊆ H.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mpr (huv_adj i)
      have hE_del_card : E_del.card = t := by
        rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro i j heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact eC.injective (by rw [← hu_cc i, ← hu_cc j, h1])
        · exact eC.injective (by rw [← hu_cc i, ← hv_cc j, h1])
      have hE_add_card : E_add.card = t := by
        rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro i j heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact eC.injective (by rw [← hv_cc i, ← hv_cc j, h1])
        · exfalso
          have hi : i = nxt j := eC.injective (by rw [← hv_cc i, ← hu_cc (nxt j), h1])
          have hj : nxt i = j := eC.injective (by rw [← hu_cc (nxt i), ← hv_cc j, h2])
          subst hi
          exact huv_ne (nxt j) h1.symm
      have hE_add_nd : ∀ e ∈ E_add, ¬ e.IsDiag := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        intro h
        exact hnxt_ne i (eC.injective (by rw [← hu_cc (nxt i), ← hv_cc i, h])).symm
      have hE_add_disj_H : Disjoint E_add H.edgeFinset := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at he2
        have hadj : H.Adj (v i) (u (nxt i)) := he2
        have hcc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        rw [hv_cc i, hu_cc (nxt i)] at hcc
        exact hnxt_ne i (eC.injective hcc).symm
      let H_base := H.deleteEdges (E_del : Set (Sym2 (Fin k)))
      let H' := H_base ⊔ SimpleGraph.fromEdgeSet (E_add : Set (Sym2 (Fin k)))
      have hH'_edges : H'.edgeFinset = (H.edgeFinset \ E_del) ∪ E_add := by
        ext e
        simp only [H', H_base, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup,
          SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_union,
          Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h1
        · rintro (⟨h1, h2⟩ | h1)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, by simpa [Sym2.mem_diagSet] using hE_add_nd e h1⟩
      have hH'_del : H'.deleteEdges (E_add : Set (Sym2 (Fin k))) = H_base := by
        apply SimpleGraph.edgeFinset_inj.mp
        ext e
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
          Finset.mem_coe]
        rw [← SimpleGraph.mem_edgeFinset, hH'_edges, Finset.mem_union, Finset.mem_sdiff]
        simp only [H_base, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
          Finset.mem_coe]
        constructor
        · rintro ⟨⟨h1, h2⟩ | h1, hnot⟩
          · exact ⟨h1, h2⟩
          · exact (hnot h1).elim
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl ⟨h1, h2⟩, fun hmem => Finset.disjoint_left.mp hE_add_disj_H hmem
            (SimpleGraph.mem_edgeFinset.mpr h1)⟩
      have hH'_card : H'.edgeFinset.card = m' := by
        rw [hH'_edges, Finset.card_union_of_disjoint, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hE_del_sub, hEcard, hE_del_card, hE_add_card]
        · have : t ≤ m' := by
            have := Finset.card_le_card hE_del_sub; omega
          omega
        · exact Disjoint.mono_left Finset.sdiff_subset hE_add_disj_H.symm
      -- Reachability of H_base equals reachability of H
      have hbase_reach : ∀ x y : Fin k, H_base.Reachable x y ↔ H.Reachable x y := fun x y => by
        refine reachable_deleteEdges_nonbridge_per_comp H E_del ?_ ?_
        · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact huv_nb i
        · intro e₁ h₁ e₂ h₂ a₁ b₁ a₂ b₂ he1 he2 hcc
          rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          have hi : H.connectedComponentMk a₁ = eC i := by
            rw [Sym2.eq_iff] at he1
            rcases he1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [← h1]; exact hu_cc i
            · rw [← h2]; exact hv_cc i
          have hj : H.connectedComponentMk a₂ = eC j := by
            rw [Sym2.eq_iff] at he2
            rcases he2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [← h1]; exact hu_cc j
            · rw [← h2]; exact hv_cc j
          have hij : i = j := eC.injective (hi.symm.trans (hcc.trans hj))
          subst hij; rfl
      -- H' is connected!
      have hH'_conn : H'.Connected := by
        have hstep : ∀ i : Fin t, H'.Reachable (u i) (u (nxt i)) := fun i => by
          have hr1 : H'.Reachable (u i) (v i) :=
            ((hbase_reach (u i) (v i)).mpr (huv_adj i).reachable).mono le_sup_left
          have hadj : H'.Adj (v i) (u (nxt i)) := by
            rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hH'_edges]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          exact hr1.trans hadj.reachable
        have hchain : ∀ m : ℕ, H'.Reachable (u ⟨0, by omega⟩) (u ⟨m % t, Nat.mod_lt _ (by omega)⟩) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hnxt_eq : nxt ⟨m % t, Nat.mod_lt _ (by omega)⟩ = ⟨(m + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [nxt]; exact Nat.mod_add_mod m t 1
            rw [← hnxt_eq]
            exact ih.trans (hstep _)
        have hall_u : ∀ i : Fin t, H'.Reachable (u ⟨0, by omega⟩) (u i) := fun ⟨j, hj⟩ => by
          have hch := hchain j
          have hfin : (⟨j % t, Nat.mod_lt j (by omega)⟩ : Fin t) = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
          rwa [hfin] at hch
        have hall : ∀ x : Fin k, H'.Reachable (u ⟨0, by omega⟩) x := fun x => by
          let i := eC.symm (H.connectedComponentMk x)
          have hcc : H.connectedComponentMk (u i) = H.connectedComponentMk x := by
            rw [hu_cc i]; simp [i]
          have hrx : H'.Reachable (u i) x :=
            ((hbase_reach (u i) x).mpr (SimpleGraph.ConnectedComponent.eq.mp hcc)).mono le_sup_left
          exact (hall_u i).trans hrx
        exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
      -- Every vertex keeps its exact degree in H' (hence ≥ 2)
      have hH'_deg : ∀ w : Fin k, 2 ≤ H'.degree w := by
        intro w
        have hdeg_eq : H'.degree w = H.degree w := by
          -- Incidence edges at w: H' = (H \ E_del) ∪ E_add; compare card of incident edges in E_del vs E_add
          have hinc_eq : ∀ (G : SimpleGraph (Fin k)) [Fintype G.edgeSet] [Fintype (G.neighborSet w)],
              G.degree w = (G.edgeFinset.filter fun e => w ∈ e).card := by
            intro G _ _
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y _ => s(w, y)) ?_ ?_ ?_
            · intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left _ _⟩
            · intro y₁ _ y₂ _ h
              rw [Sym2.eq_iff] at h
              rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
            · intro e he
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
              let y := Sym2.Mem.other he.2
              have hey : s(w, y) = e := Sym2.other_spec he.2
              have hadj_wy : G.Adj w y := by rw [← SimpleGraph.mem_edgeSet, hey]; exact he.1
              exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_wy, hey⟩
          rw [hinc_eq H', hinc_eq H, hH'_edges]
          have hfilt_union : (((H.edgeFinset \ E_del) ∪ E_add).filter fun e => w ∈ e) =
              ((H.edgeFinset.filter fun e => w ∈ e) \ (E_del.filter fun e => w ∈ e)) ∪
                (E_add.filter fun e => w ∈ e) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
          rw [hfilt_union, Finset.card_union_of_disjoint, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hE_del_sub)]
          · have hmatch : (E_del.filter fun e => w ∈ e).card = (E_add.filter fun e => w ∈ e).card := by
              -- Count incident edges in E_del vs E_add for w ∈ C_i
              let i := eC.symm (H.connectedComponentMk w)
              have hw_cc : H.connectedComponentMk w = eC i := by simp [i]
              by_cases hwu : w = u i
              · rw [hwu]
                have h1 : E_del.filter (fun e => u i ∈ e) = {s(u i, v i)} := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_singleton, E_del, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨⟨j, rfl⟩, hmem⟩
                    rw [Sym2.mem_iff] at hmem
                    rcases hmem with h | h
                    · have hij : i = j := eC.injective (by rw [← hu_cc i, ← hu_cc j, h])
                      rw [hij]
                    · have hij : i = j := eC.injective (by rw [← hu_cc i, ← hv_cc j, h])
                      rw [hij]
                  · rintro rfl; exact ⟨⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
                have h2 : E_add.filter (fun e => u i ∈ e) = {s(v (prv i), u i)} := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_singleton, E_add, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨⟨j, rfl⟩, hmem⟩
                    rw [Sym2.mem_iff] at hmem
                    rcases hmem with h | h
                    · exfalso
                      have hij : i = j := eC.injective (by rw [← hu_cc i, ← hv_cc j, h])
                      rw [hij] at h; exact huv_ne j h
                    · have hij : i = nxt j := eC.injective (by rw [← hu_cc i, ← hu_cc (nxt j), h])
                      have hj : j = prv i := by rw [hij, hprv_nxt]
                      rw [hj, hnxt_prv]
                  · rintro rfl; exact ⟨⟨prv i, by rw [hnxt_prv]⟩, Sym2.mem_mk_right _ _⟩
                rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
              · by_cases hwv : w = v i
                · rw [hwv]
                  have h1 : E_del.filter (fun e => v i ∈ e) = {s(u i, v i)} := by
                    ext e; simp only [Finset.mem_filter, Finset.mem_singleton, E_del, Finset.mem_image,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨⟨j, rfl⟩, hmem⟩
                      rw [Sym2.mem_iff] at hmem
                      rcases hmem with h | h
                      · have hij : i = j := eC.injective (by rw [← hv_cc i, ← hu_cc j, h])
                        rw [hij]
                      · have hij : i = j := eC.injective (by rw [← hv_cc i, ← hv_cc j, h])
                        rw [hij]
                    · rintro rfl; exact ⟨⟨i, rfl⟩, Sym2.mem_mk_right _ _⟩
                  have h2 : E_add.filter (fun e => v i ∈ e) = {s(v i, u (nxt i))} := by
                    ext e; simp only [Finset.mem_filter, Finset.mem_singleton, E_add, Finset.mem_image,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨⟨j, rfl⟩, hmem⟩
                      rw [Sym2.mem_iff] at hmem
                      rcases hmem with h | h
                      · have hij : i = j := eC.injective (by rw [← hv_cc i, ← hv_cc j, h])
                        rw [hij]
                      · exfalso
                        have hij : i = nxt j := eC.injective (by rw [← hv_cc i, ← hu_cc (nxt j), h])
                        rw [hij] at h; exact huv_ne (nxt j) h.symm
                    · rintro rfl; exact ⟨⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
                  rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
                · have h1 : E_del.filter (fun e => w ∈ e) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro e he hmem
                    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
                    rw [Sym2.mem_iff] at hmem
                    rcases hmem with h | h
                    · have hij : i = j := eC.injective (by rw [← hw_cc, ← hu_cc j, h])
                      rw [hij] at hwu; exact hwu h
                    · have hij : i = j := eC.injective (by rw [← hw_cc, ← hv_cc j, h])
                      rw [hij] at hwv; exact hwv h
                  have h2 : E_add.filter (fun e => w ∈ e) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro e he hmem
                    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
                    rw [Sym2.mem_iff] at hmem
                    rcases hmem with h | h
                    · have hij : i = j := eC.injective (by rw [← hw_cc, ← hv_cc j, h])
                      rw [hij] at hwv; exact hwv h
                    · have hij : i = nxt j := eC.injective (by rw [← hw_cc, ← hu_cc (nxt j), h])
                      rw [hij] at hwu; exact hwu h
                  rw [h1, h2]
            have hle_sub : (E_del.filter fun e => w ∈ e).card ≤ (H.edgeFinset.filter fun e => w ∈ e).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hE_del_sub)
            omega
          · exact Disjoint.mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
              (Finset.filter_subset _ _) hE_add_disj_H.symm
        rw [hdeg_eq]; exact hmin w
      -- Reconstruction formula!
      have hH'_mem_conn : H' ∈ connMinDeg2Graphs k m' := by
        simp only [connMinDeg2Graphs, minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, hH'_conn⟩
        · convert hH'_card
        · intro v; have := hH'_deg v; convert this
      have hE_add_edgeSet : ∀ e ∈ E_add, e ∈ H'.edgeSet := by
        intro e he
        have hmem := Finset.subset_union_right (s₁ := H.edgeFinset \ E_del) he
        rw [← hH'_edges, SimpleGraph.mem_edgeFinset] at hmem
        exact hmem
      have hE_add_sub : ∀ (inst : Fintype H'.edgeSet), E_add ⊆ @SimpleGraph.edgeFinset (Fin k) H' inst := by
        intro inst e he
        exact (@SimpleGraph.mem_edgeFinset (Fin k) H' e inst).mpr (hE_add_edgeSet e he)
      have hpair_mem : (⟨H', E_add⟩ : Σ _ : SimpleGraph (Fin k), Finset (Sym2 (Fin k))) ∈ RHS := by
        dsimp only [RHS]
        rw [Finset.mem_sigma]
        refine ⟨hH'_mem_conn, ?_⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, by rw [hE_add_card]; exact hcc_le⟩
        exact hE_add_sub _
      refine ⟨H', E_add, hpair_mem, ?_⟩
      · intro x y
        rw [hH'_del]
        constructor
        · intro hadj
          by_cases hmem : s(x, y) ∈ E_del
          · right
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            refine ⟨hadj.ne, (hbase_reach x y).mpr hadj.reachable, ?_, ?_⟩
            · rw [Sym2.eq_iff] at hi
              rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨s(v (prv i), u i), Finset.mem_image.mpr ⟨prv i, Finset.mem_univ _, by rw [hnxt_prv]⟩,
                  Sym2.mem_mk_right _ _⟩
              · exact ⟨s(v i, u (nxt i)), Finset.mem_image_of_mem _ (Finset.mem_univ i),
                  Sym2.mem_mk_left _ _⟩
            · rw [Sym2.eq_iff] at hi
              rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨s(v i, u (nxt i)), Finset.mem_image_of_mem _ (Finset.mem_univ i),
                  Sym2.mem_mk_left _ _⟩
              · exact ⟨s(v (prv i), u i), Finset.mem_image.mpr ⟨prv i, Finset.mem_univ _, by rw [hnxt_prv]⟩,
                  Sym2.mem_mk_right _ _⟩
          · exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hmem⟩)
        · rintro (⟨hadj, _⟩ | ⟨hne, hreach, ⟨e₁, he1, hx1⟩, ⟨e₂, he2, hy2⟩⟩)
          · exact hadj
          · have hreachH : H.Reachable x y := (hbase_reach x y).mp hreach
            have hcc_xy : H.connectedComponentMk x = H.connectedComponentMk y :=
              SimpleGraph.ConnectedComponent.eq.mpr hreachH
            let i := eC.symm (H.connectedComponentMk x)
            have hx_cc : H.connectedComponentMk x = eC i := by simp [i]
            have hy_cc : H.connectedComponentMk y = eC i := hcc_xy.symm.trans hx_cc
            have hinc_mem : ∀ z : Fin k, H.connectedComponentMk z = eC i →
                (∃ e ∈ E_add, z ∈ e) → z = u i ∨ z = v i := by
              intro z hz ⟨e, he, hze⟩
              rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
              rw [Sym2.mem_iff] at hze
              rcases hze with rfl | rfl
              · have hij : i = j := eC.injective (hz.symm.trans (hv_cc j))
                rw [hij]; exact Or.inr rfl
              · have hij : i = nxt j := eC.injective (hz.symm.trans (hu_cc (nxt j)))
                rw [hij]; exact Or.inl rfl
            rcases hinc_mem x hx_cc ⟨e₁, he1, hx1⟩ with hxu | hxv <;>
              rcases hinc_mem y hy_cc ⟨e₂, he2, hy2⟩ with hyu | hyv
            · exact (hne (hxu.trans hyu.symm)).elim
            · rw [hxu, hyv]; exact huv_adj i
            · rw [hxv, hyu]; exact (huv_adj i).symm
            · exact (hne (hxv.trans hyv.symm)).elim
  -- Extract injective map LHS → RHS from hstitch!
  let f : SimpleGraph (Fin k) → ((_ : SimpleGraph (Fin k)) × Finset (Sym2 (Fin k))) :=
    fun H => if h : H ∈ LHS then ⟨Classical.choose (hstitch H h), Classical.choose (Classical.choose_spec (hstitch H h))⟩
      else ⟨⊥, ∅⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro H hH
    have hH' : H ∈ LHS := Finset.mem_coe.mp hH
    rw [Finset.mem_coe]
    dsimp only [f]
    rw [dif_pos hH']
    exact (Classical.choose_spec (Classical.choose_spec (hstitch H hH'))).1
  · intro H₁ h₁ H₂ h₂ heq
    have h₁' : H₁ ∈ LHS := Finset.mem_coe.mp h₁
    have h₂' : H₂ ∈ LHS := Finset.mem_coe.mp h₂
    dsimp only [f] at heq
    rw [dif_pos h₁', dif_pos h₂'] at heq
    let G₁ := Classical.choose (hstitch H₁ h₁')
    let E₁ := Classical.choose (Classical.choose_spec (hstitch H₁ h₁'))
    let G₂ := Classical.choose (hstitch H₂ h₂')
    let E₂ := Classical.choose (Classical.choose_spec (hstitch H₂ h₂'))
    have hrec1 : ∀ x y : Fin k, H₁.Adj x y ↔
        (G₁.deleteEdges (E₁ : Set (Sym2 (Fin k)))).Adj x y ∨
          (x ≠ y ∧ (G₁.deleteEdges (E₁ : Set (Sym2 (Fin k)))).Reachable x y ∧
            (∃ e ∈ E₁, x ∈ e) ∧ (∃ e ∈ E₁, y ∈ e)) :=
      (Classical.choose_spec (Classical.choose_spec (hstitch H₁ h₁'))).2
    have hrec2 : ∀ x y : Fin k, H₂.Adj x y ↔
        (G₂.deleteEdges (E₂ : Set (Sym2 (Fin k)))).Adj x y ∨
          (x ≠ y ∧ (G₂.deleteEdges (E₂ : Set (Sym2 (Fin k)))).Reachable x y ∧
            (∃ e ∈ E₂, x ∈ e) ∧ (∃ e ∈ E₂, y ∈ e)) :=
      (Classical.choose_spec (Classical.choose_spec (hstitch H₂ h₂'))).2
    have h1 : G₁ = G₂ := congrArg Sigma.fst heq
    have h2 : E₁ = E₂ := eq_of_heq (Sigma.mk.inj heq).2
    ext x y
    rw [hrec1 x y, hrec2 x y, h1, h2]

/-- Binomial tail bound: for `0 < u ≤ 1`, `(∑ t ≤ T, m.choose t) * u^T ≤ (1 + u)^m`. -/
lemma sum_choose_le_chernoff (m T : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ)) * u ^ T ≤ (1 + u) ^ m := by
  have h1 : (∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ)) * u ^ T =
      ∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ) * u ^ T := Finset.sum_mul _ _ _
  rw [h1]
  have h2 : ∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ) * u ^ T ≤
      ∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ) * u ^ t := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_le : t ≤ T := by rw [Finset.mem_range] at ht; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le hu1 ht_le) (Nat.cast_nonneg _)
  have h3 : ∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ) * u ^ t ≤
      ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) * u ^ t := by
    by_cases hTm : T ≤ m
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => by positivity)
    · have hsub : Finset.range (m + 1) ⊆ Finset.range (T + 1) := Finset.range_mono (by omega)
      have heq : ∑ t ∈ Finset.range (T + 1), (m.choose t : ℝ) * u ^ t =
          ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) * u ^ t := by
        symm
        refine Finset.sum_subset hsub fun t _ ht_not => ?_
        have hgt : m < t := by rw [Finset.mem_range] at ht_not; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
      exact le_of_eq heq
  have h4 : ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) * u ^ t = (1 + u) ^ m := by
    rw [add_comm (1 : ℝ) u, add_pow]
    refine Finset.sum_congr rfl fun t _ => by ring
  exact (h2.trans h3).trans_eq h4

/-! ### Section 7A: Multinomial count of degree sequences with fixed profile -/

def DegSeqOfProfile (k D : ℕ) (cnt : ℕ → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.Icc 2 D).filter fun d =>
    ∀ r ∈ Finset.Icc 2 D, (Finset.univ.filter fun v : Fin k => d v = r).card = cnt r

lemma card_degSeq_with_profile_mul_prod_fac {k D : ℕ} (cnt : ℕ → ℕ)
    (hsum : ∑ r ∈ Finset.Icc 2 D, cnt r = k) :
    (DegSeqOfProfile k D cnt).card * (∏ r ∈ Finset.Icc 2 D, (cnt r)!) = k ! := by
  let S := Finset.Icc 2 D
  let Idx := (r : S) × Fin (cnt r.1)
  have hcard_idx : Fintype.card Idx = k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S]
    exact hsum
  let e : Idx ≃ Fin k := Fintype.equivFinOfCardEq hcard_idx
  let d0 : Fin k → ℕ := fun v => (e.symm v).1.1
  have hcast_heq : ∀ {a b : ℕ} (h : a = b) (x : Fin (cnt a)), (h ▸ x : Fin (cnt b)) ≍ x := by
    rintro a _ rfl x; exact HEq.rfl
  let act : Equiv.Perm (Fin k) → (Fin k → ℕ) := fun π v => d0 (π v)
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), act π ∈ DegSeqOfProfile k D cnt := by
    intro π _
    simp only [DegSeqOfProfile, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun v => (e.symm (π v)).1.2, fun r hr => ?_⟩
    have hbij : (Finset.univ.filter fun v : Fin k => d0 (π v) = r).card =
        (Finset.univ : Finset (Fin (cnt r))).card := by
      refine Finset.card_bij
        (fun v hv => by
          have hr' : (e.symm (π v)).1.1 = r := (Finset.mem_filter.mp hv).2
          exact hr' ▸ (e.symm (π v)).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : (e.symm (π v₁)).1.1 = r := (Finset.mem_filter.mp hv₁).2
        have h2 : (e.symm (π v₂)).1.1 = r := (Finset.mem_filter.mp hv₂).2
        have hs1 : (e.symm (π v₁)).1 = ⟨r, hr⟩ := Subtype.ext h1
        have hs2 : (e.symm (π v₂)).1 = ⟨r, hr⟩ := Subtype.ext h2
        have hidx : e.symm (π v₁) = e.symm (π v₂) := by
          refine Sigma.ext (hs1.trans hs2.symm) ?_
          have heq1 : (h1 ▸ (e.symm (π v₁)).2 : Fin (cnt r)) ≍ (e.symm (π v₁)).2 := by
            generalize h1 = h1'; revert h1'
            cases (e.symm (π v₁)) with | mk a b => dsimp only; rintro rfl; exact HEq.rfl
          have heq2 : (h2 ▸ (e.symm (π v₂)).2 : Fin (cnt r)) ≍ (e.symm (π v₂)).2 := by
            generalize h2 = h2'; revert h2'
            cases (e.symm (π v₂)) with | mk a b => dsimp only; rintro rfl; exact HEq.rfl
          exact heq1.symm.trans ((heq_of_eq heq).trans heq2)
        exact π.injective (e.symm.injective hidx)
      · intro i _
        refine ⟨π.symm (e ⟨⟨r, hr⟩, i⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, d0, Equiv.apply_symm_apply,
            Equiv.symm_apply_apply]
        · generalize_proofs hp
          have happly : e.symm (π (π.symm (e ⟨⟨r, hr⟩, i⟩))) = ⟨⟨r, hr⟩, i⟩ := by simp
          revert hp
          rw [happly]
          intro _; rfl
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hfib : ∀ d ∈ DegSeqOfProfile k D cnt,
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => act π = d).card =
        ∏ r ∈ S, (cnt r)! := by
    intro d hd
    simp only [DegSeqOfProfile, Finset.mem_filter, Fintype.mem_piFinset] at hd
    let Fiber (r : S) := Finset.univ.filter fun v : Fin k => d v = r.1
    let PSet := (Finset.univ : Finset (∀ r : S, Fiber r ≃ Fin (cnt r.1)))
    have hPSet_card : PSet.card = ∏ r ∈ S, (cnt r)! := by
      rw [Finset.card_univ, Fintype.card_pi, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hc : Fintype.card (Fiber r) = cnt r.1 := by rw [Fintype.card_coe]; exact hd.2 r.1 r.2
      let ef : Fiber r ≃ Fin (cnt r.1) := Fintype.equivFinOfCardEq hc
      have hce : Fintype.card (Fiber r ≃ Fin (cnt r.1)) = Fintype.card (Equiv.Perm (Fin (cnt r.1))) :=
        Fintype.card_congr (Equiv.equivCongr ef (Equiv.refl _))
      rw [hce, Fintype.card_perm, Fintype.card_fin]
    rw [← hPSet_card]
    refine Finset.card_bij
      (fun π hπ r =>
        Equiv.ofBijective
          (fun v => by
            have hact : d0 (π v.1) = r.1 := by
              have h1 := congrFun (Finset.mem_filter.mp hπ).2 v.1
              have h2 := (Finset.mem_filter.mp v.2).2
              exact h1.trans h2
            exact hact ▸ (e.symm (π v.1)).2)
          ⟨fun v₁ v₂ heq => by
            have h1 : (e.symm (π v₁.1)).1.1 = r.1 :=
              (congrFun (Finset.mem_filter.mp hπ).2 v₁.1).trans (Finset.mem_filter.mp v₁.2).2
            have h2 : (e.symm (π v₂.1)).1.1 = r.1 :=
              (congrFun (Finset.mem_filter.mp hπ).2 v₂.1).trans (Finset.mem_filter.mp v₂.2).2
            have hs1 : (e.symm (π v₁.1)).1 = r := Subtype.ext h1
            have hs2 : (e.symm (π v₂.1)).1 = r := Subtype.ext h2
            have hidx : e.symm (π v₁.1) = e.symm (π v₂.1) := by
              refine Sigma.ext (hs1.trans hs2.symm) ?_
              exact (hcast_heq h1 _).symm.trans ((heq_of_eq heq).trans (hcast_heq h2 _))
            exact Subtype.ext (π.injective (e.symm.injective hidx)),
           fun i => by
            let v : Fin k := π.symm (e ⟨r, i⟩)
            have hv : v ∈ Fiber r := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have h1 := congrFun (Finset.mem_filter.mp hπ).2 v
              dsimp only [act, d0, v] at h1
              simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
              exact h1.symm
            refine ⟨⟨v, hv⟩, ?_⟩
            dsimp only
            generalize_proofs hp
            have happly : e.symm (π v) = ⟨r, i⟩ := by simp [v]
            have haux : ∀ (t : Idx) (ht : t = ⟨r, i⟩) (hp' : t.1.1 = r.1), (hp' ▸ t.2 : Fin (cnt r.1)) = i := by
              rintro _ rfl _; rfl
            exact haux (e.symm (π v)) happly hp⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro π₁ h₁ π₂ h₂ heq
      ext v
      have hr : d v ∈ S := hd.1 v
      let r : S := ⟨d v, hr⟩
      have hv : v ∈ Fiber r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hval := Equiv.congr_fun (congrFun heq r) ⟨v, hv⟩
      have h1 : (e.symm (π₁ v)).1.1 = r.1 := congrFun (Finset.mem_filter.mp h₁).2 v
      have h2 : (e.symm (π₂ v)).1.1 = r.1 := congrFun (Finset.mem_filter.mp h₂).2 v
      have hs1 : (e.symm (π₁ v)).1 = r := Subtype.ext h1
      have hs2 : (e.symm (π₂ v)).1 = r := Subtype.ext h2
      have hidx : e.symm (π₁ v) = e.symm (π₂ v) := by
        refine Sigma.ext (hs1.trans hs2.symm) ?_
        exact (hcast_heq h1 _).symm.trans ((heq_of_eq hval).trans (hcast_heq h2 _))
      exact congrArg Fin.val (e.symm.injective hidx)
    · intro g _
      let π : Equiv.Perm (Fin k) :=
        Equiv.ofBijective
          (fun v => e ⟨⟨d v, hd.1 v⟩, g ⟨d v, hd.1 v⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
          ⟨fun v₁ v₂ heq => by
            have hidx := e.injective heq
            have hdv : d v₁ = d v₂ := congrArg Subtype.val (congrArg Sigma.fst hidx)
            let r : S := ⟨d v₁, hd.1 v₁⟩
            have hv1 : v₁ ∈ Fiber r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            have hv2 : v₂ ∈ Fiber r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv.symm⟩
            have hge : g r ⟨v₁, hv1⟩ = g r ⟨v₂, hv2⟩ := by
              have h2 := (Sigma.mk.inj hidx).2
              have hsubst : ∀ (a b : S) (hab : a = b) (x : Fiber a) (y : Fiber b),
                  g a x ≍ g b y → (hab ▸ x : Fiber b) = y := by
                rintro a _ rfl x y h; rw [heq_eq_eq] at h; exact (g a).injective h
              have := hsubst ⟨d v₁, hd.1 v₁⟩ ⟨d v₂, hd.1 v₂⟩ (Subtype.ext hdv) _ _ h2
              have hv_eq : v₁ = v₂ := by
                have := congrArg Subtype.val this
                have hcast : ∀ (a b : S) (hab : a = b) (x : Fiber a), ((hab ▸ x : Fiber b) : Fin k) = x.1 := by
                  rintro a _ rfl x; rfl
                rw [hcast] at this; exact this
              subst hv_eq; rfl
            exact congrArg Subtype.val ((g r).injective hge),
           fun w => by
            let r := (e.symm w).1
            let i := (e.symm w).2
            let v := ((g r).symm i).1
            have hdv : d v = r.1 := (Finset.mem_filter.mp ((g r).symm i).2).2
            refine ⟨v, ?_⟩
            dsimp only
            have hr_eq : (⟨d v, hd.1 v⟩ : S) = r := Subtype.ext hdv
            have hidx : (⟨⟨d v, hd.1 v⟩, g ⟨d v, hd.1 v⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩ : Idx) =
                e.symm w := by
              refine Sigma.ext hr_eq ?_
              have htrans : ∀ (a b : S) (hab : a = b) (x : Fiber a) (y : Fiber b),
                  x.1 = y.1 → g a x ≍ g b y := by
                rintro a _ rfl x y hxy; rw [Subtype.ext hxy]
              have h1 := htrans ⟨d v, hd.1 v⟩ r hr_eq
                ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ((g r).symm i) rfl
              rw [Equiv.apply_symm_apply] at h1
              exact h1
            rw [hidx, Equiv.apply_symm_apply]⟩
      have hπ_app : ∀ v : Fin k, π v = e ⟨⟨d v, hd.1 v⟩, g ⟨d v, hd.1 v⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩ :=
        fun _ => rfl
      refine ⟨π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext v
        dsimp only [act, d0]
        rw [hπ_app, Equiv.symm_apply_apply]
      · funext r
        ext ⟨v, hv⟩
        dsimp only
        have hdv : d v = r.1 := (Finset.mem_filter.mp hv).2
        generalize_proofs hp
        have hπv : e.symm (π v) = ⟨⟨d v, hd.1 v⟩, g ⟨d v, hd.1 v⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩ := by
          rw [hπ_app, Equiv.symm_apply_apply]
        have hcast_eq : ∀ (a b : S) (hab : a.1 = b.1) (x : Fiber a) (y : Fiber b),
            x.1 = y.1 → (hab ▸ g a x : Fin (cnt b.1)) = g b y := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hab x y hxy
          dsimp only at hab; subst hab
          have : ha = hb := rfl
          have : x = y := Subtype.ext hxy
          subst this; rfl
        have haux : ∀ (t : Idx) (ht : t = ⟨⟨d v, hd.1 v⟩, g ⟨d v, hd.1 v⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
            (hp' : t.1.1 = r.1), (hp' ▸ t.2 : Fin (cnt r.1)) = g r ⟨v, hv⟩ := by
          rintro _ rfl hp'
          exact hcast_eq ⟨d v, hd.1 v⟩ r hp' _ ⟨v, hv⟩ rfl
        exact congrArg Fin.val (haux (e.symm (π v)) hπv (hp ⟨v, hv⟩))
  have hsum_all := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hsum_all
  exact hsum_all.symm

/-! ### Section 7B: Truncated Poisson parameters and convergence -/

def truncZ (x : ℝ) (D : ℕ) : ℝ := ∑ r ∈ Finset.Icc 2 D, x ^ r / (r ! : ℝ)

def truncS (x : ℝ) (D : ℕ) : ℝ := ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * (x ^ r / (r ! : ℝ))

def truncP (x : ℝ) (D r : ℕ) : ℝ := (x ^ r / (r ! : ℝ)) / truncZ x D

def truncMu (x : ℝ) (D : ℕ) : ℝ := truncS x D / truncZ x D

def truncAlpha (c y : ℝ) (D : ℕ) : ℝ := 2 * (c - 1) / (truncMu (2 * c * y) D - 2)

lemma truncZ_pos {x : ℝ} {D : ℕ} (hx : 0 < x) (hD : 2 ≤ D) : 0 < truncZ x D := by
  unfold truncZ
  have hmem : 2 ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  have hterm : 0 < x ^ 2 / ((2 : ℕ) ! : ℝ) := by positivity
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun r => x ^ r / (r ! : ℝ))
    (fun r _ => by positivity) hmem)

lemma truncP_pos {x : ℝ} {D r : ℕ} (hx : 0 < x) (hD : 2 ≤ D) (_hr : r ∈ Finset.Icc 2 D) :
    0 < truncP x D r := by
  unfold truncP
  exact div_pos (by positivity) (truncZ_pos hx hD)

lemma sum_truncP {x : ℝ} {D : ℕ} (hx : 0 < x) (hD : 2 ≤ D) :
    ∑ r ∈ Finset.Icc 2 D, truncP x D r = 1 := by
  unfold truncP
  rw [← Finset.sum_div]
  exact div_self (truncZ_pos hx hD).ne'

lemma sum_mul_truncP {x : ℝ} {D : ℕ} :
    ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * truncP x D r = truncMu x D := by
  unfold truncMu truncS truncP
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma truncMu_gt_two {x : ℝ} {D : ℕ} (hx : 0 < x) (hD : 3 ≤ D) : 2 < truncMu x D := by
  rw [← sum_mul_truncP]
  have hsub : ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * truncP x D r - 2 =
      ∑ r ∈ Finset.Icc 2 D, ((r : ℝ) - 2) * truncP x D r := by
    have h2 : (2 : ℝ) = ∑ r ∈ Finset.Icc 2 D, 2 * truncP x D r := by
      rw [← Finset.mul_sum, sum_truncP hx (by omega), mul_one]
    calc ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * truncP x D r - 2
        = ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * truncP x D r - ∑ r ∈ Finset.Icc 2 D, 2 * truncP x D r := by
          conv_lhs => rw [h2]
      _ = ∑ r ∈ Finset.Icc 2 D, ((r : ℝ) - 2) * truncP x D r := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
  have h3_mem : 3 ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨by omega, hD⟩
  have h3_pos : 0 < ((3 : ℕ) : ℝ) - 2 := by norm_num
  have hp3 : 0 < truncP x D 3 := truncP_pos hx (by omega) h3_mem
  have hle := Finset.single_le_sum (f := fun r : ℕ => ((r : ℝ) - 2) * truncP x D r)
    (fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have hp : 0 < truncP x D r := truncP_pos hx (by omega) hr
      exact mul_nonneg (by linarith) hp.le) h3_mem
  linarith [mul_pos h3_pos hp3]

lemma truncMu_le_D {x : ℝ} {D : ℕ} (hx : 0 < x) (hD : 2 ≤ D) : truncMu x D ≤ (D : ℝ) := by
  rw [← sum_mul_truncP]
  calc ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * truncP x D r
      ≤ ∑ r ∈ Finset.Icc 2 D, (D : ℝ) * truncP x D r := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrD : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        exact mul_le_mul_of_nonneg_right hrD (truncP_pos hx hD hr).le
    _ = (D : ℝ) * ∑ r ∈ Finset.Icc 2 D, truncP x D r := (Finset.mul_sum _ _ _).symm
    _ = (D : ℝ) := by rw [sum_truncP hx hD, mul_one]

lemma tendsto_truncZ (x : ℝ) :
    Tendsto (truncZ x) atTop (𝓝 (Real.exp x - 1 - x)) := by
  have hsum : Tendsto (fun n : ℕ => ∑ r ∈ Finset.range n, x ^ r / (r ! : ℝ)) atTop (𝓝 (Real.exp x)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).tendsto_sum_nat
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hshift : Tendsto (fun D : ℕ => ∑ r ∈ Finset.range (D + 1), x ^ r / (r ! : ℝ)) atTop (𝓝 (Real.exp x)) :=
    hsum.comp (tendsto_add_atTop_nat 1)
  have hsub := hshift.sub (tendsto_const_nhds (x := (1 : ℝ) + x))
  have heq : (fun D : ℕ => truncZ x D) =ᶠ[atTop]
      fun D : ℕ => (∑ r ∈ Finset.range (D + 1), x ^ r / (r ! : ℝ)) - (1 + x) := by
    filter_upwards [eventually_ge_atTop 2] with D hD
    unfold truncZ
    have hsplit : Finset.range (D + 1) = insert 0 (insert 1 (Finset.Icc 2 D)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Nat.factorial]
  rw [tendsto_congr' heq]
  simpa [sub_sub] using hsub

lemma tendsto_truncS (x : ℝ) :
    Tendsto (truncS x) atTop (𝓝 (x * (Real.exp x - 1))) := by
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ)) atTop (𝓝 (Real.exp x)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).tendsto_sum_nat
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hsub := tendsto_const_nhds (x := x) |>.mul (hsum.sub (tendsto_const_nhds (x := (1 : ℝ))))
  have heq : (fun D : ℕ => truncS x D) =ᶠ[atTop]
      fun D : ℕ => x * ((∑ j ∈ Finset.range D, x ^ j / (j ! : ℝ)) - 1) := by
    filter_upwards [eventually_ge_atTop 2] with D hD
    unfold truncS
    have hsplit : Finset.range D = insert 0 (Finset.Icc 1 (D - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ h₁ r₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hjf : ((j ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      field_simp
  rw [tendsto_congr' heq]
  exact hsub

/-! ### Section 7C: Exact integer degree profile & KL-divergence lower bound -/

private lemma exact_profile_of_bounds {D k m' : ℕ} {p : ℕ → ℝ} {μ : ℝ}
    (hD : 3 ≤ D)
    (hp_pos : ∀ r ∈ Finset.Icc 2 D, 0 < p r)
    (hp_sum : ∑ r ∈ Finset.Icc 2 D, p r = 1)
    (hμ_sum : ∑ r ∈ Finset.Icc 2 D, (r : ℝ) * p r = μ)
    (hdiff_2m : |(2 * m' : ℝ) - (k : ℝ) * μ| ≤ (D : ℝ) + 2)
    (hkp_big : ∀ r ∈ Finset.Icc 2 D, 3 * (D : ℝ) ^ 2 + ((D : ℝ) ^ 2 + (D : ℝ) + 2) + 3 ≤ (k : ℝ) * p r) :
    ∃ cnt : ℕ → ℕ,
      ∑ r ∈ Finset.Icc 2 D, cnt r = k ∧
      ∑ r ∈ Finset.Icc 2 D, r * cnt r = 2 * m' ∧
      2 * D ^ 2 ≤ cnt 2 ∧
      ∀ r ∈ Finset.Icc 2 D,
        1 ≤ cnt r ∧ |(cnt r : ℝ) - (k : ℝ) * p r| ≤ (D : ℝ) ^ 2 + (D : ℝ) + 2 := by
  let B : ℝ := (D : ℝ) ^ 2 + (D : ℝ) + 2
  let I4 := Finset.Icc 4 D
  let c0 : ℕ → ℕ := fun r => ⌊(k : ℝ) * p r⌋₊
  let S4k := ∑ r ∈ I4, c0 r
  let S4e := ∑ r ∈ I4, r * c0 r
  have hIcc_split : Finset.Icc 2 D = insert 2 (insert 3 I4) := by
    ext r; simp only [I4, Finset.mem_Icc, Finset.mem_insert]; omega
  have hp_sp : p 2 + p 3 + ∑ r ∈ I4, p r = 1 := by
    rw [hIcc_split, Finset.sum_insert (by simp [I4]), Finset.sum_insert (by simp [I4])] at hp_sum
    linarith
  have hμ_sp : 2 * p 2 + 3 * p 3 + ∑ r ∈ I4, (r : ℝ) * p r = μ := by
    rw [hIcc_split, Finset.sum_insert (by simp [I4]), Finset.sum_insert (by simp [I4])] at hμ_sum
    push_cast at hμ_sum; linarith
  have hfrac_nn : ∀ r ∈ I4, 0 ≤ (k : ℝ) * p r - (c0 r : ℝ) ∧ (k : ℝ) * p r - (c0 r : ℝ) ≤ 1 := by
    intro r hr
    have hpr : 0 ≤ (k : ℝ) * p r := mul_nonneg (Nat.cast_nonneg _) (hp_pos r (by rw [hIcc_split]; simp [hr])).le
    exact ⟨by linarith [Nat.floor_le hpr], by linarith [Nat.sub_one_lt_floor ((k : ℝ) * p r)]⟩
  have hS4k_le : S4k ≤ k := by
    have h1 : (S4k : ℝ) ≤ (k : ℝ) * ∑ r ∈ I4, p r := by
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr => by linarith [(hfrac_nn r hr).1]
    have h2 : ∑ r ∈ I4, p r ≤ 1 := by
      have hp2 := hp_pos 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hp3 := hp_pos 3 (Finset.mem_Icc.mpr ⟨by omega, hD⟩)
      linarith
    exact_mod_cast h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
  have hI4c : (I4.card : ℝ) ≤ (D : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : D + 1 - 4 ≤ D)
  have hsum_err2 : 0 ≤ ∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ)) ∧
      ∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ)) ≤ (D : ℝ) ^ 2 := by
    constructor
    · refine Finset.sum_nonneg fun r hr => ?_
      have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      exact mul_nonneg (by linarith) (hfrac_nn r hr).1
    · calc ∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ))
          ≤ ∑ _ ∈ I4, (D : ℝ) := Finset.sum_le_sum fun r hr => by
            have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
            have hrD : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
            nlinarith [(hfrac_nn r hr).1, (hfrac_nn r hr).2]
        _ = (I4.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hI4c (Nat.cast_nonneg _)
        _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
  have hsum_err3 : 0 ≤ ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)) ∧
      ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)) ≤ (D : ℝ) ^ 2 := by
    constructor
    · refine Finset.sum_nonneg fun r hr => ?_
      have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      exact mul_nonneg (by linarith) (hfrac_nn r hr).1
    · calc ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ))
          ≤ ∑ _ ∈ I4, (D : ℝ) := Finset.sum_le_sum fun r hr => by
            have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
            have hrD : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
            nlinarith [(hfrac_nn r hr).1, (hfrac_nn r hr).2]
        _ = (I4.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hI4c (Nat.cast_nonneg _)
        _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
  let cnt3_r : ℝ := ((2 * m' : ℝ) - (S4e : ℝ)) - 2 * ((k : ℝ) - (S4k : ℝ))
  let cnt2_r : ℝ := 3 * ((k : ℝ) - (S4k : ℝ)) - ((2 * m' : ℝ) - (S4e : ℝ))
  have hS4e_r : (S4e : ℝ) = ∑ r ∈ I4, (r : ℝ) * (c0 r : ℝ) := by simp [S4e]
  have hS4k_r : (S4k : ℝ) = ∑ r ∈ I4, (c0 r : ℝ) := by simp [S4k]
  have hcnt3_id : cnt3_r - (k : ℝ) * p 3 =
      ((2 * m' : ℝ) - (k : ℝ) * μ) + ∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ)) := by
    have hsum_exp : ∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ)) =
        (k : ℝ) * (∑ r ∈ I4, (r : ℝ) * p r) - 2 * (k : ℝ) * (∑ r ∈ I4, p r) - (S4e : ℝ) + 2 * (S4k : ℝ) := by
      rw [hS4e_r, hS4k_r, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    dsimp only [cnt3_r]; rw [hsum_exp]
    have h3 : (k : ℝ) * (μ - 2) = (k : ℝ) * p 3 + (k : ℝ) * (∑ r ∈ I4, (r : ℝ) * p r) -
        2 * (k : ℝ) * (∑ r ∈ I4, p r) := by
      have : μ - 2 = p 3 + (∑ r ∈ I4, (r : ℝ) * p r) - 2 * (∑ r ∈ I4, p r) := by linarith
      rw [this]; ring
    linarith
  have hcnt2_id : cnt2_r - (k : ℝ) * p 2 =
      -((2 * m' : ℝ) - (k : ℝ) * μ) - ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)) := by
    have hsum_exp : ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)) =
        (k : ℝ) * (∑ r ∈ I4, (r : ℝ) * p r) - 3 * (k : ℝ) * (∑ r ∈ I4, p r) - (S4e : ℝ) + 3 * (S4k : ℝ) := by
      rw [hS4e_r, hS4k_r, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    dsimp only [cnt2_r]; rw [hsum_exp]
    have h3 : (k : ℝ) * (3 - μ) = (k : ℝ) * p 2 - (k : ℝ) * (∑ r ∈ I4, (r : ℝ) * p r) +
        3 * (k : ℝ) * (∑ r ∈ I4, p r) := by
      have : 3 - μ = p 2 - (∑ r ∈ I4, (r : ℝ) * p r) + 3 * (∑ r ∈ I4, p r) := by linarith
      rw [this]; ring
    linarith
  have hcnt3_abs : |cnt3_r - (k : ℝ) * p 3| ≤ B := by
    rw [hcnt3_id]
    have := abs_add_le ((2 * m' : ℝ) - (k : ℝ) * μ) (∑ r ∈ I4, ((r : ℝ) - 2) * ((k : ℝ) * p r - (c0 r : ℝ)))
    rw [abs_of_nonneg hsum_err2.1] at this
    dsimp only [B]; linarith
  have hcnt2_abs : |cnt2_r - (k : ℝ) * p 2| ≤ B := by
    rw [hcnt2_id]
    have h1 : |-((2 * m' : ℝ) - (k : ℝ) * μ) - ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ))| =
        |((2 * m' : ℝ) - (k : ℝ) * μ) + ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ))| := by
      rw [show -((2 * m' : ℝ) - (k : ℝ) * μ) - ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)) =
        -(((2 * m' : ℝ) - (k : ℝ) * μ) + ∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ))) by ring, abs_neg]
    rw [h1]
    have := abs_add_le ((2 * m' : ℝ) - (k : ℝ) * μ) (∑ r ∈ I4, ((r : ℝ) - 3) * ((k : ℝ) * p r - (c0 r : ℝ)))
    rw [abs_of_nonneg hsum_err3.1] at this
    dsimp only [B]; linarith
  have hcnt3_ge : 1 ≤ cnt3_r := by
    have h1 := (abs_le.mp hcnt3_abs).1
    have h2 := hkp_big 3 (Finset.mem_Icc.mpr ⟨by omega, hD⟩)
    dsimp only [B] at h1; nlinarith
  have hcnt2_ge : 2 * (D : ℝ) ^ 2 + 1 ≤ cnt2_r := by
    have h1 := (abs_le.mp hcnt2_abs).1
    have h2 := hkp_big 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    dsimp only [B] at h1; nlinarith
  have hS4e_le : S4e ≤ 2 * m' := by
    have hremk_nn : (0 : ℝ) ≤ (k : ℝ) - (S4k : ℝ) := by
      have : (S4k : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS4k_le
      linarith
    have h1 : (S4e : ℝ) ≤ (2 * m' : ℝ) := by dsimp only [cnt3_r] at hcnt3_ge; linarith
    exact_mod_cast h1
  have h2k_le : 2 * (k - S4k) + 1 ≤ 2 * m' - S4e := by
    have h1 : 2 * ((k - S4k : ℕ) : ℝ) + 1 ≤ ((2 * m' - S4e : ℕ) : ℝ) := by
      rw [Nat.cast_sub hS4k_le, Nat.cast_sub hS4e_le]
      dsimp only [cnt3_r] at hcnt3_ge; push_cast at hcnt3_ge ⊢; linarith
    exact_mod_cast h1
  have h3k_ge : (2 * m' - S4e) + (2 * D ^ 2 + 1) ≤ 3 * (k - S4k) := by
    have h1 : ((2 * m' - S4e : ℕ) : ℝ) + (2 * (D : ℝ) ^ 2 + 1) ≤ 3 * ((k - S4k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hS4k_le, Nat.cast_sub hS4e_le]
      dsimp only [cnt2_r] at hcnt2_ge; push_cast at hcnt2_ge ⊢; linarith
    exact_mod_cast h1
  let cnt : ℕ → ℕ := fun r =>
    if r = 2 then 3 * (k - S4k) - (2 * m' - S4e)
    else if r = 3 then (2 * m' - S4e) - 2 * (k - S4k)
    else c0 r
  refine ⟨cnt, ?_, ?_, ?_, ?_⟩
  · rw [hIcc_split, Finset.sum_insert (by simp [I4]), Finset.sum_insert (by simp [I4])]
    have h4eq : ∑ r ∈ I4, cnt r = S4k := Finset.sum_congr rfl fun r hr => by
      have hr4 := (Finset.mem_Icc.mp hr).1
      simp [cnt, show r ≠ 2 by omega, show r ≠ 3 by omega]
    rw [h4eq]
    simp only [cnt, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega]
    omega
  · rw [hIcc_split, Finset.sum_insert (by simp [I4]), Finset.sum_insert (by simp [I4])]
    have h4eq : ∑ r ∈ I4, r * cnt r = S4e := Finset.sum_congr rfl fun r hr => by
      have hr4 := (Finset.mem_Icc.mp hr).1
      simp [cnt, show r ≠ 2 by omega, show r ≠ 3 by omega]
    rw [h4eq]
    simp only [cnt, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega]
    omega
  · simp only [cnt, ↓reduceIte]; omega
  · intro r hr
    by_cases hr2 : r = 2
    · subst hr2
      have hcast : (cnt 2 : ℝ) = cnt2_r := by
        simp only [cnt, ↓reduceIte]
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hS4k_le, Nat.cast_sub hS4e_le]
        dsimp only [cnt2_r]; push_cast; ring
      exact ⟨by simp only [cnt, ↓reduceIte]; omega, hcast.symm ▸ hcnt2_abs⟩
    · by_cases hr3 : r = 3
      · subst hr3
        have hcast : (cnt 3 : ℝ) = cnt3_r := by
          simp only [cnt, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hS4k_le, Nat.cast_sub hS4e_le]
          dsimp only [cnt3_r]; push_cast; ring
        exact ⟨by simp only [cnt, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; omega, hcast.symm ▸ hcnt3_abs⟩
      · have hrI4 : r ∈ I4 := by rw [Finset.mem_Icc] at hr ⊢; omega
        have hcr : cnt r = c0 r := by simp [cnt, hr2, hr3]
        rw [hcr]
        have h1 : 1 ≤ c0 r := by
          have hbig := hkp_big r hr
          have hDsq : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
          have hDn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
          exact Nat.le_floor (by simpa using (by linarith [hbig, hDsq, hDn] : (1 : ℝ) ≤ (k : ℝ) * p r))
        have h2 : |(c0 r : ℝ) - (k : ℝ) * p r| ≤ (D : ℝ) ^ 2 + (D : ℝ) + 2 := by
          rw [abs_le]
          have hf := hfrac_nn r hrI4
          have hDsq : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
          have hDn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith [hf.1, hf.2, hDsq, hDn], by linarith [hf.1, hf.2, hDsq, hDn]⟩
        exact ⟨h1, h2⟩

lemma exists_exact_profile {c y : ℝ} {D : ℕ}
    (hc : 1 < c) (hy0 : 0 < y) (hD : 3 ≤ D)
    (hα0 : 0 < truncAlpha c y D) (hα1 : truncAlpha c y D < 1) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌊truncAlpha c y D * (n : ℝ)⌋₊
      let m' := ⌊c * (n : ℝ)⌋₊ - (n - k)
      3 ≤ k ∧ k ≤ n ∧ n - k ≤ ⌊c * (n : ℝ)⌋₊ ∧ k ≤ m' ∧ 3 * D ^ 2 < m' ∧
      ∃ cnt : ℕ → ℕ,
        ∑ r ∈ Finset.Icc 2 D, cnt r = k ∧
        ∑ r ∈ Finset.Icc 2 D, r * cnt r = 2 * m' ∧
        2 * D ^ 2 ≤ cnt 2 ∧
        ∀ r ∈ Finset.Icc 2 D,
          1 ≤ cnt r ∧ |(cnt r : ℝ) - (k : ℝ) * truncP (2 * c * y) D r| ≤ (D : ℝ) ^ 2 + (D : ℝ) + 2 := by
  let x := 2 * c * y
  have hx : 0 < x := by positivity
  let p := truncP x D
  let μ := truncMu x D
  let α := truncAlpha c y D
  have hμ_gt2 : 2 < μ := truncMu_gt_two hx hD
  have hμ_leD : μ ≤ (D : ℝ) := truncMu_le_D hx (by omega)
  have hp_pos : ∀ r ∈ Finset.Icc 2 D, 0 < p r := fun r hr => truncP_pos hx (by omega) hr
  have hp_min_ex : ∃ pmin : ℝ, 0 < pmin ∧ ∀ r ∈ Finset.Icc 2 D, pmin ≤ p r := by
    have hne : (Finset.Icc 2 D).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image (Finset.Icc 2 D) p hne
    exact ⟨p r0, hp_pos r0 hr0, hmin⟩
  obtain ⟨pmin, hpmin_pos, hpmin_le⟩ := hp_min_ex
  let B : ℝ := (D : ℝ) ^ 2 + (D : ℝ) + 2
  let Kmin : ℝ := max 10 (max ((3 * (D : ℝ) ^ 2 + B + 3) / pmin) (3 * (D : ℝ) ^ 2 + 10))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max ((Kmin + 2) / α) (max (2 / (c - 1)) (2 / (1 - α))))
  filter_upwards [eventually_ge_atTop (max N0 10)] with n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_gt : max ((Kmin + 2) / α) (max (2 / (c - 1)) (2 / (1 - α))) < (n : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast hn0)
  have hn_K : (Kmin + 2) / α < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_c : 2 / (c - 1) < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt
  have hn_1a : 2 / (1 - α) < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
  let k := ⌊α * (n : ℝ)⌋₊
  let m := ⌊c * (n : ℝ)⌋₊
  let m' := m - (n - k)
  have hk_gt : α * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_le : (k : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_gt : c * (n : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hm_le : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_ge_K : Kmin < (k : ℝ) := by
    have h1 : Kmin + 2 < (n : ℝ) * α := (div_lt_iff₀ hα0).mp hn_K
    linarith
  have hk3 : 3 ≤ k := by
    have : (10 : ℝ) ≤ Kmin := le_max_left _ _
    have : (3 : ℝ) < (k : ℝ) := by linarith
    have : 3 < k := by exact_mod_cast this
    omega
  have hkn : k ≤ n := by
    have h1 : 2 < (n : ℝ) * (1 - α) := (div_lt_iff₀ (by linarith)).mp hn_1a
    have h2 : (k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hm_ge_n : n ≤ m := by
    have h1 : 2 < (n : ℝ) * (c - 1) := (div_lt_iff₀ (by linarith)).mp hn_c
    have h2 : (n : ℝ) < (m : ℝ) := by linarith
    have : n < m := by exact_mod_cast h2
    omega
  have hnk_le_m : n - k ≤ m := by omega
  have hkm' : k ≤ m' := by omega
  have hm'_big : 3 * D ^ 2 < m' := by
    have : 3 * (D : ℝ) ^ 2 + 10 ≤ Kmin := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : ((3 * D ^ 2 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have h2 : 3 * D ^ 2 < k := by exact_mod_cast h1
    omega
  have h2m'_r : (2 * m' : ℝ) = 2 * (m : ℝ) - 2 * (n : ℝ) + 2 * (k : ℝ) := by
    have hm'_r : (m' : ℝ) = (m : ℝ) - ((n - k : ℕ) : ℝ) := Nat.cast_sub hnk_le_m
    rw [hm'_r, Nat.cast_sub hkn]; ring
  have hα_rel : α * (μ - 2) = 2 * (c - 1) := div_mul_cancel₀ _ (by linarith)
  have hdiff_2m : |(2 * m' : ℝ) - (k : ℝ) * μ| ≤ (D : ℝ) + 2 := by
    have hid : (2 * m' : ℝ) - (k : ℝ) * μ =
        2 * ((m : ℝ) - c * (n : ℝ)) - (μ - 2) * ((k : ℝ) - α * (n : ℝ)) := by
      rw [h2m'_r]
      have : (μ - 2) * (α * (n : ℝ)) = 2 * (c - 1) * (n : ℝ) := by
        rw [← mul_assoc, mul_comm (μ - 2) α, hα_rel]
      linarith
    rw [hid]
    have hm_abs : |(m : ℝ) - c * (n : ℝ)| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hk_abs : |(k : ℝ) - α * (n : ℝ)| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h1 := abs_sub (2 * ((m : ℝ) - c * (n : ℝ))) ((μ - 2) * ((k : ℝ) - α * (n : ℝ)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < μ - 2)] at h1
    nlinarith
  have hkp_big : ∀ r ∈ Finset.Icc 2 D, 3 * (D : ℝ) ^ 2 + B + 3 ≤ (k : ℝ) * p r := by
    intro r hr
    have hK_p : (3 * (D : ℝ) ^ 2 + B + 3) / pmin ≤ Kmin :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : 3 * (D : ℝ) ^ 2 + B + 3 < (k : ℝ) * pmin := by
      have := (div_lt_iff₀ hpmin_pos).mp (lt_of_le_of_lt hK_p hk_ge_K)
      linarith
    have h2 : (k : ℝ) * pmin ≤ (k : ℝ) * p r :=
      mul_le_mul_of_nonneg_left (hpmin_le r hr) (Nat.cast_nonneg _)
    linarith
  exact ⟨hk3, hkn, hnk_le_m, hkm', hm'_big,
    exact_profile_of_bounds hD hp_pos (sum_truncP hx (by omega)) sum_mul_truncP hdiff_2m hkp_big⟩

/-! ### Section 7D: Choice of D, choice of δ, KL lower bound, and super-exponential decay -/

def rateG_trunc (c y : ℝ) (D : ℕ) : ℝ :=
  rateG c y (truncAlpha c y D) +
    truncAlpha c y D * (Real.log (truncZ (2 * c * y) D) - Real.log (Real.exp (2 * c * y) - 1 - 2 * c * y))

lemma exists_truncPoisson_params {c y ε : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) (hε : 0 < ε) :
    ∃ D : ℕ, 3 ≤ D ∧ 0 < truncAlpha c y D ∧ truncAlpha c y D < 1 ∧
      Real.log (OMA.S_mo_67673.connectivityBase c y) - ε / 3 < rateG_trunc c y D := by
  let x := 2 * c * y
  have hx : 0 < x := by positivity
  have ha := alphaStar_mem_Ioo hc hy0 hy1 heq
  have ha0 : 0 < alphaStar c y := ha.1
  have ha1 : alphaStar c y < 1 := ha.2
  have h1y : 0 < 1 - y := by linarith
  have hZinf_eq : Real.exp x - 1 - x = 2 * y * alphaStar c y / (1 - y) :=
    exp_sub_one_sub_eq hy0 hy1 heq
  have hZinf_pos : 0 < Real.exp x - 1 - x := by rw [hZinf_eq]; positivity
  have hSinf_eq : x * (Real.exp x - 1) = x * (2 * y / (1 - y)) := by
    rw [show x = 2 * c * y from rfl, exp_two_c_y hy0 hy1 heq]
    have h1 : (1 + y) / (1 - y) - 1 = 2 * y / (1 - y) := by field_simp; ring
    rw [h1]
  have hmu_lim_val : x * (Real.exp x - 1) / (Real.exp x - 1 - x) = 2 * (c - 1) / alphaStar c y + 2 := by
    rw [hSinf_eq, hZinf_eq]
    have hα_def : 2 * (c - 1) + 2 * alphaStar c y = 2 * c * y := by
      unfold alphaStar; ring
    have hne1 : 1 - y ≠ 0 := h1y.ne'
    have hne2 : alphaStar c y ≠ 0 := ha0.ne'
    have hne3 : y ≠ 0 := hy0.ne'
    dsimp only [x]
    field_simp
    linarith
  have hmu_tendsto : Tendsto (truncMu x) atTop (𝓝 (2 * (c - 1) / alphaStar c y + 2)) := by
    have h := (tendsto_truncS x).div (tendsto_truncZ x) hZinf_pos.ne'
    rw [hmu_lim_val] at h
    exact h
  have hmu_sub_pos : 0 < 2 * (c - 1) / alphaStar c y := by positivity
  have hα_tendsto : Tendsto (truncAlpha c y) atTop (𝓝 (alphaStar c y)) := by
    have hsub : Tendsto (fun D => truncMu x D - 2) atTop (𝓝 (2 * (c - 1) / alphaStar c y)) := by
      simpa using hmu_tendsto.sub (tendsto_const_nhds (x := (2 : ℝ)))
    have hdiv := (tendsto_const_nhds (x := 2 * (c - 1))).div hsub hmu_sub_pos.ne'
    have hval : 2 * (c - 1) / (2 * (c - 1) / alphaStar c y) = alphaStar c y := by
      have hc1 : c - 1 ≠ 0 := by linarith
      field_simp
    rw [hval] at hdiv
    exact hdiv
  have hα_ev : ∀ᶠ D : ℕ in atTop, 0 < truncAlpha c y D ∧ truncAlpha c y D < 1 :=
    (hα_tendsto.eventually (lt_mem_nhds ha0)).and (hα_tendsto.eventually (gt_mem_nhds ha1))
  have hrate_tendsto : Tendsto (rateG_trunc c y) atTop
      (𝓝 (Real.log (OMA.S_mo_67673.connectivityBase c y))) := by
    have hcont_at : ContinuousWithinAt (rateG c y) (Set.Icc 0 1) (alphaStar c y) :=
      continuousOn_rateG hc _ ⟨ha0.le, ha1.le⟩
    have hmem_Icc : ∀ᶠ D : ℕ in atTop, truncAlpha c y D ∈ Set.Icc 0 1 := by
      filter_upwards [hα_ev] with D hD; exact ⟨hD.1.le, hD.2.le⟩
    have h1 : Tendsto (fun D => rateG c y (truncAlpha c y D)) atTop
        (𝓝 (rateG c y (alphaStar c y))) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_tendsto hmem_Icc)
    have hlogZ : Tendsto (fun D => Real.log (truncZ x D)) atTop (𝓝 (Real.log (Real.exp x - 1 - x))) :=
      (Real.continuousAt_log hZinf_pos.ne').tendsto.comp (tendsto_truncZ x)
    have h2 : Tendsto (fun D => truncAlpha c y D *
        (Real.log (truncZ x D) - Real.log (Real.exp x - 1 - x))) atTop (𝓝 0) := by
      have := hα_tendsto.mul (hlogZ.sub (tendsto_const_nhds (x := Real.log (Real.exp x - 1 - x))))
      simpa using this
    have h3 := h1.add h2
    rw [add_zero, rateG_alphaStar_eq hc hy0 hy1 heq] at h3
    exact h3
  have hrate_ev : ∀ᶠ D : ℕ in atTop,
      Real.log (OMA.S_mo_67673.connectivityBase c y) - ε / 3 < rateG_trunc c y D :=
    hrate_tendsto.eventually (lt_mem_nhds (by linarith))
  obtain ⟨D, hD3, ⟨hD0, hD1⟩, hDr⟩ := ((eventually_ge_atTop 3).and (hα_ev.and hrate_ev)).exists
  exact ⟨D, hD3, hD0, hD1, hDr⟩

lemma exists_small_delta {c ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ -(1 / 2 : ℝ) * δ * Real.log δ + c * Real.sqrt δ < ε / 3 := by
  have hcont : ContinuousAt (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.log t) + c * Real.sqrt t) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.log t)) 0 :=
      continuousAt_const.mul Real.continuous_mul_log.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => c * Real.sqrt t) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    exact h1.add h2
  have h0 : (-(1 / 2 : ℝ) * ((0 : ℝ) * Real.log 0) + c * Real.sqrt 0) = 0 := by simp
  have htend : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.log t) + c * Real.sqrt t) (𝓝 0) (𝓝 0) := by
    simpa [h0] using hcont.tendsto
  have hev := htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_spec⟩ := hev
  let δ := min (r / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_dist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  have hspec := hr_spec hδ_dist
  linarith [show -(1 / 2 : ℝ) * δ * Real.log δ = -(1 / 2 : ℝ) * (δ * Real.log δ) by ring]

lemma log_multinomial_truncP_lower {k D : ℕ} {cnt : ℕ → ℕ} {p : ℕ → ℝ} {B : ℝ}
    (hk : 1 ≤ k) (hD : 2 ≤ D)
    (hsum_cnt : ∑ r ∈ Finset.Icc 2 D, cnt r = k)
    (hsum_p : ∑ r ∈ Finset.Icc 2 D, p r = 1)
    (hp_pos : ∀ r ∈ Finset.Icc 2 D, 0 < p r)
    (hcnt : ∀ r ∈ Finset.Icc 2 D, 1 ≤ cnt r ∧ |(cnt r : ℝ) - (k : ℝ) * p r| ≤ B) :
    -((D : ℝ) * (Real.log ((k : ℝ) + 1) + 1) +
        B ^ 2 * (∑ r ∈ Finset.Icc 2 D, 1 / p r) / (k : ℝ)) ≤
      Real.log (k ! : ℝ) - ∑ r ∈ Finset.Icc 2 D, Real.log ((cnt r) ! : ℝ) +
        ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (p r) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac_lo := log_factorial_lower k
  have hsum_cnt_r : ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) = (k : ℝ) := by exact_mod_cast hsum_cnt
  have hsum_fac_hi : ∑ r ∈ Finset.Icc 2 D, Real.log ((cnt r) ! : ℝ) ≤
      ∑ r ∈ Finset.Icc 2 D, ((cnt r : ℝ) * Real.log (cnt r : ℝ) - (cnt r : ℝ) +
        (Real.log ((k : ℝ) + 1) + 1)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hu := log_factorial_upper (cnt r)
    have hcr_le : cnt r ≤ k := by
      rw [← hsum_cnt]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
    have hlog_le : Real.log ((cnt r : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hcr_le 1)
    linarith
  have hkl_le : ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log ((cnt r : ℝ) / ((k : ℝ) * p r)) ≤
      B ^ 2 * (∑ r ∈ Finset.Icc 2 D, 1 / p r) / (k : ℝ) := by
    have hterm : ∀ r ∈ Finset.Icc 2 D,
        (cnt r : ℝ) * Real.log ((cnt r : ℝ) / ((k : ℝ) * p r)) ≤
          B ^ 2 / ((k : ℝ) * p r) + ((cnt r : ℝ) - (k : ℝ) * p r) := by
      intro r hr
      have hpr := hp_pos r hr
      have hcr_pos : (0 : ℝ) < cnt r := by exact_mod_cast (hcnt r hr).1
      have hu_pos : 0 < (cnt r : ℝ) / ((k : ℝ) * p r) := div_pos hcr_pos (mul_pos hk_pos hpr)
      have hlog := Real.log_le_sub_one_of_pos hu_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hcr_pos.le
      have halg : (cnt r : ℝ) * ((cnt r : ℝ) / ((k : ℝ) * p r) - 1) =
          ((cnt r : ℝ) - (k : ℝ) * p r) ^ 2 / ((k : ℝ) * p r) + ((cnt r : ℝ) - (k : ℝ) * p r) := by
        have hden : (k : ℝ) * p r ≠ 0 := (mul_pos hk_pos hpr).ne'
        field_simp; ring
      have hsq : ((cnt r : ℝ) - (k : ℝ) * p r) ^ 2 ≤ B ^ 2 := by
        have habs := (hcnt r hr).2
        have h1 : |((cnt r : ℝ) - (k : ℝ) * p r)| ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at h1
      have hdiv : ((cnt r : ℝ) - (k : ℝ) * p r) ^ 2 / ((k : ℝ) * p r) ≤ B ^ 2 / ((k : ℝ) * p r) :=
        div_le_div_of_nonneg_right hsq (mul_pos hk_pos hpr).le
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hzero : ∑ r ∈ Finset.Icc 2 D, ((cnt r : ℝ) - (k : ℝ) * p r) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_cnt_r, hsum_p, mul_one, sub_self]
    have hsum2 : ∑ r ∈ Finset.Icc 2 D, B ^ 2 / ((k : ℝ) * p r) =
        B ^ 2 * (∑ r ∈ Finset.Icc 2 D, 1 / p r) / (k : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  have hkl_id : ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log ((cnt r : ℝ) / ((k : ℝ) * p r)) =
      (∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (cnt r : ℝ)) -
        (k : ℝ) * Real.log k - ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (p r) := by
    have hterm : ∀ r ∈ Finset.Icc 2 D,
        (cnt r : ℝ) * Real.log ((cnt r : ℝ) / ((k : ℝ) * p r)) =
          (cnt r : ℝ) * Real.log (cnt r : ℝ) - (cnt r : ℝ) * Real.log k - (cnt r : ℝ) * Real.log (p r) := by
      intro r hr
      have hpr := hp_pos r hr
      have hcr_pos : (0 : ℝ) < cnt r := by exact_mod_cast (hcnt r hr).1
      rw [Real.log_div hcr_pos.ne' (mul_pos hk_pos hpr).ne', Real.log_mul hk_pos.ne' hpr.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum_cnt_r]
  have hsum_split : ∑ r ∈ Finset.Icc 2 D, ((cnt r : ℝ) * Real.log (cnt r : ℝ) - (cnt r : ℝ) +
      (Real.log ((k : ℝ) + 1) + 1)) =
      (∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (cnt r : ℝ)) - (k : ℝ) +
        ((Finset.Icc 2 D).card : ℝ) * (Real.log ((k : ℝ) + 1) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_cnt_r, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.Icc 2 D).card : ℝ) ≤ (D : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : D + 1 - 2 ≤ D)
  have hlogk_nn : 0 ≤ Real.log ((k : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith
  have hcard_mul := mul_le_mul_of_nonneg_right hcard_le hlogk_nn
  linarith

lemma poly_mul_pow_div_factorial_eventually_le {A c α δ : ℝ} (M : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌊α * (n : ℝ)⌋₊
      let m' := ⌊c * (n : ℝ)⌋₊ - (n - k)
      let s := ⌈(δ / 2) * (k : ℝ)⌉₊
      (A ^ s / (s ! : ℝ)) * (2 * (m' : ℝ)) ^ M ≤ 1 / 2 := by
  let β : ℝ := (δ * α / 4) * Real.log 2
  have hβ_pos : 0 < β := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [β]; positivity
  have htend : Tendsto (fun n : ℕ => (2 * c * (n : ℝ)) ^ M * Real.exp (-β * (n : ℝ))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hβ_pos)
    have h2 := (tendsto_const_nhds (x := (2 * c / β) ^ M)).mul h1
    simp only [mul_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hpow : (2 * c / β) ^ M * (β * (n : ℝ)) ^ M = (2 * c * (n : ℝ)) ^ M := by
      rw [← mul_pow]; congr 1; field_simp
    rw [← mul_assoc, hpow]
    congr 2; ring
  have hev_small := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N1, hN1⟩ := exists_nat_gt (max (2 / α) ((8 * (A * Real.exp 1) + 4) / (δ * α)))
  filter_upwards [eventually_ge_atTop (max N1 2), hev_small] with n hn hsmall
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_gt : max (2 / α) ((8 * (A * Real.exp 1) + 4) / (δ * α)) < (n : ℝ) :=
    lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
  let k := ⌊α * (n : ℝ)⌋₊
  let m' := ⌊c * (n : ℝ)⌋₊ - (n - k)
  let s := ⌈(δ / 2) * (k : ℝ)⌉₊
  have hk_ge : (α / 2) * (n : ℝ) ≤ (k : ℝ) := by
    have h1 : 2 / α < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    have h2 : 2 < (n : ℝ) * α := (div_lt_iff₀ hα).mp h1
    have h3 : α * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hs_ge : (δ * α / 4) * (n : ℝ) ≤ (s : ℝ) := by
    have h1 : (δ / 2) * (k : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    nlinarith
  have hs_big : 2 * (A * Real.exp 1) ≤ (s : ℝ) := by
    have h1 : (8 * (A * Real.exp 1) + 4) / (δ * α) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hn_gt
    have h2 : 8 * (A * Real.exp 1) + 4 < (n : ℝ) * (δ * α) := (div_lt_iff₀ (by positivity)).mp h1
    linarith
  have hs_pos : (0 : ℝ) < s := by
    have : 0 < (δ * α / 4) * (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by have := le_max_right N1 2; omega : 0 < n)
      positivity
    linarith
  have hfac_ge : ((s : ℝ) / Real.exp 1) ^ s ≤ (s ! : ℝ) := by
    have hlo := log_factorial_lower s
    have hfac_pos : (0 : ℝ) < (s ! : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have hbase_pos : 0 < (s : ℝ) / Real.exp 1 := div_pos hs_pos (Real.exp_pos 1)
    rw [← Real.log_le_log_iff (pow_pos hbase_pos s) hfac_pos, Real.log_pow,
      Real.log_div hs_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
    linarith
  have hratio_le : A ^ s / (s ! : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
    have hfac_pos : (0 : ℝ) < (s ! : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have h1 : A ^ s / (s ! : ℝ) ≤ A ^ s / ((s : ℝ) / Real.exp 1) ^ s := by
      gcongr
    have h2 : A ^ s / ((s : ℝ) / Real.exp 1) ^ s = (A * Real.exp 1 / (s : ℝ)) ^ s := by
      rw [← div_pow]; congr 1; field_simp
    have h3 : A * Real.exp 1 / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    calc A ^ s / (s ! : ℝ)
        ≤ (A * Real.exp 1 / (s : ℝ)) ^ s := h2 ▸ h1
      _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) h3 s
  have hhalf_le : (1 / 2 : ℝ) ^ s ≤ Real.exp (-β * (n : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ^ s = Real.exp (-(s : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s), Real.log_pow,
        one_div, Real.log_inv]
      congr 1; ring
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [β]
    nlinarith
  have hm'_le : 2 * (m' : ℝ) ≤ 2 * c * (n : ℝ) := by
    have h1 : (m' : ℝ) ≤ (⌊c * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hpoly_le : (2 * (m' : ℝ)) ^ M ≤ (2 * c * (n : ℝ)) ^ M :=
    pow_le_pow_left₀ (by positivity) hm'_le M
  calc (A ^ s / (s ! : ℝ)) * (2 * (m' : ℝ)) ^ M
      ≤ Real.exp (-β * (n : ℝ)) * (2 * c * (n : ℝ)) ^ M :=
        mul_le_mul (hratio_le.trans hhalf_le) hpoly_le (by positivity) (Real.exp_pos _).le
    _ = (2 * c * (n : ℝ)) ^ M * Real.exp (-β * (n : ℝ)) := mul_comm _ _
    _ ≤ 1 / 2 := hsmall.le

/-! ### Section 7E: Lower bound on `connMinDeg2Graphs` and `part3_lower_bound`, `part3`, `part4` -/

lemma card_connMinDeg2Graphs_lower_of_profile {k m' D : ℕ} {cnt : ℕ → ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hkm : k ≤ m') (hD : 3 ≤ D) (hm' : 3 * D ^ 2 < m')
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hsum_k : ∑ r ∈ Finset.Icc 2 D, cnt r = k)
    (hsum_e : ∑ r ∈ Finset.Icc 2 D, r * cnt r = 2 * m')
    (hcnt2 : 2 * D ^ 2 ≤ cnt 2)
    (hsmall :
      let L := ⌈2 / δ⌉₊ + 1
      let s := ⌈(δ / 2) * (k : ℝ)⌉₊
      (((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ)) *
        (2 * (m' : ℝ)) ^ (3 * D ^ 2) ≤ 1 / 2) :
    ((k ! : ℝ) / (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ) * ((r ! : ℝ) ^ (cnt r)))) *
      ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) *
      ((Real.sqrt δ) ^ ⌊δ * (k : ℝ)⌋₊ / (1 + Real.sqrt δ) ^ m') ≤
    ((connMinDeg2Graphs k m').card : ℝ) := by
  let T := ⌊δ * (k : ℝ)⌋₊
  let FewComp := (minDeg2Graphs k m').filter fun H => Fintype.card H.ConnectedComponent ≤ T
  let G_d (d : Fin k → ℕ) :=
    Finset.univ.filter fun H : SimpleGraph (Fin k) =>
      (∀ v, H.degree v = d v) ∧ Fintype.card H.ConnectedComponent ≤ T
  -- Step 1: Lower bound each G_d.card for d ∈ DegSeqOfProfile k D cnt
  have hGd_lower : ∀ d ∈ DegSeqOfProfile k D cnt,
      (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) ≤
        ((G_d d).card : ℝ) * (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r))) := by
    intro d hd_mem
    simp only [DegSeqOfProfile, Finset.mem_filter, Fintype.mem_piFinset] at hd_mem
    have hd_bnd : ∀ v : Fin k, 2 ≤ d v ∧ d v ≤ D := fun v => Finset.mem_Icc.mp (hd_mem.1 v)
    have hd_sum : ∑ v : Fin k, d v = 2 * m' := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := Finset.Icc 2 D) (g := d) (f := d) (fun v _ => hd_mem.1 v)
      rw [← hfib]
      have hterm : ∀ r ∈ Finset.Icc 2 D, ∑ v ∈ Finset.univ.filter (fun v : Fin k => d v = r), d v = r * cnt r := by
        intro r hr
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, hd_mem.2 r hr, mul_comm]
      rw [Finset.sum_congr rfl hterm, hsum_e]
    have hd_deg2 : 2 * D ^ 2 ≤ (Finset.univ.filter fun v : Fin k => d v = 2).card := by
      rw [hd_mem.2 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]; exact hcnt2
    have hprod_fac : (∏ v : Fin k, ((d v) ! : ℝ)) = ∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r)) := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := Finset.Icc 2 D) (g := d) (f := fun v => ((d v) ! : ℝ)) (fun v _ => hd_mem.1 v)
      rw [← hfib]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.prod_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
        Finset.prod_const, hd_mem.2 r hr]
    have hmul_eq : ((G_d d).card : ℝ) * (∏ v : Fin k, ((d v) ! : ℝ)) =
        (((SimplePairings d).filter fun σ =>
          ∃ hinv : ∀ a, σ (σ a) = a, Fintype.card (pairingGraph σ hinv).ConnectedComponent ≤ T).card : ℝ) := by
      have h1 := card_graphs_with_degSeq_mul_prod_fac d (fun H => Fintype.card H.ConnectedComponent ≤ T)
      have hnat : (G_d d).card * (∏ v : Fin k, (d v)!) =
          ((SimplePairings d).filter fun σ =>
            ∃ hinv : ∀ a, σ (σ a) = a, Fintype.card (pairingGraph σ hinv).ConnectedComponent ≤ T).card := by
        refine (congrArg (· * ∏ v : Fin k, (d v)!) ?_).trans (h1.trans ?_)
        · congr 1; ext H; simp [G_d]
        · congr 1; ext σ; simp
      calc ((G_d d).card : ℝ) * (∏ v : Fin k, ((d v) ! : ℝ))
          = (((G_d d).card * (∏ v : Fin k, (d v)!) : ℕ) : ℝ) := by push_cast; rfl
        _ = _ := by rw [hnat]
    let GoodP := (SimplePairings d).filter fun σ =>
      ∃ hinv : ∀ a, σ (σ a) = a, Fintype.card (pairingGraph σ hinv).ConnectedComponent ≤ T
    let ManyP := (Pairings (Stub d)).filter fun σ =>
      ∃ hinv : ∀ a, σ (σ a) = a, δ * (k : ℝ) < (Fintype.card (pairingGraph σ hinv).ConnectedComponent : ℝ)
    have hsp_sub : SimplePairings d ⊆ GoodP ∪ ManyP := by
      intro σ hσ
      have hpair : σ ∈ Pairings (Stub d) := Finset.filter_subset _ _ hσ
      have hinv : ∀ a, σ (σ a) = a := by
        unfold Pairings at hpair; exact (Finset.mem_filter.mp hpair).2.1
      rw [Finset.mem_union]
      by_cases hle : Fintype.card (pairingGraph σ hinv).ConnectedComponent ≤ T
      · exact Or.inl (Finset.mem_filter.mpr ⟨hσ, hinv, hle⟩)
      · right
        refine Finset.mem_filter.mpr ⟨hpair, hinv, ?_⟩
        have hlt : T < Fintype.card (pairingGraph σ hinv).ConnectedComponent := by omega
        exact (Nat.floor_lt (by positivity)).mp hlt
    have hsp_card : ((SimplePairings d).card : ℝ) ≤ (GoodP.card : ℝ) + (ManyP.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsp_sub).trans (Finset.card_union_le _ _)
    have hsp_ge : (doubleFact m' : ℝ) / (2 * (m' : ℝ)) ^ (3 * D ^ 2) ≤ ((SimplePairings d).card : ℝ) := by
      have h1 : (doubleFact m' : ℝ) ≤ ((SimplePairings d).card : ℝ) * (2 * (m' : ℝ)) ^ (3 * D ^ 2) := by
        exact_mod_cast card_SimplePairings_ge d hd_bnd hd_sum hd_deg2 hm'
      have hpos : (0 : ℝ) < (2 * (m' : ℝ)) ^ (3 * D ^ 2) := by
        have : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
        positivity
      exact (div_le_iff₀ hpos).mpr h1
    have hmany_le := card_manyComp_pairings_le d hd_bnd hd_sum hk hkm hδ0
    dsimp only at hmany_le hsmall
    have hpos_pow : (0 : ℝ) < (2 * (m' : ℝ)) ^ (3 * D ^ 2) := by
      have : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
      positivity
    have hmany_half : (ManyP.card : ℝ) ≤ (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) := by
      let L := ⌈2 / δ⌉₊ + 1
      let s := ⌈(δ / 2) * (k : ℝ)⌉₊
      have h1 : ((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ) ≤
          (1 / 2) / (2 * (m' : ℝ)) ^ (3 * D ^ 2) := (le_div_iff₀ hpos_pow).mpr hsmall
      calc (ManyP.card : ℝ)
          ≤ ((L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)) ^ s / (s ! : ℝ) * (doubleFact m' : ℝ) := hmany_le
        _ ≤ ((1 / 2) / (2 * (m' : ℝ)) ^ (3 * D ^ 2)) * (doubleFact m' : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) := by ring
    have hhalf_sub : (doubleFact m' : ℝ) / (2 * (m' : ℝ)) ^ (3 * D ^ 2) -
        (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) =
        (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) := by ring
    rw [← hprod_fac, hmul_eq]
    change (doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2)) ≤ (GoodP.card : ℝ)
    linarith
  -- Step 2: Sum G_d over d ∈ DegSeqOfProfile k D cnt ⊆ FewComp
  have hsub_few : (DegSeqOfProfile k D cnt).biUnion G_d ⊆ FewComp := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨d, hd_mem, hH_mem⟩
    simp only [DegSeqOfProfile, Finset.mem_filter, Fintype.mem_piFinset] at hd_mem
    simp only [G_d, Finset.mem_filter, Finset.mem_univ, true_and] at hH_mem
    simp only [FewComp, minDeg2Graphs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, fun v => by rw [hH_mem.1 v]; exact (Finset.mem_Icc.mp (hd_mem.1 v)).1⟩, hH_mem.2⟩
    have hd_sum : ∑ v : Fin k, d v = 2 * m' := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := Finset.Icc 2 D) (g := d) (f := d) (fun v _ => hd_mem.1 v)
      rw [← hfib]
      have hterm : ∀ r ∈ Finset.Icc 2 D, ∑ v ∈ Finset.univ.filter (fun v : Fin k => d v = r), d v = r * cnt r := by
        intro r hr
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, hd_mem.2 r hr, mul_comm]
      rw [Finset.sum_congr rfl hterm, hsum_e]
    have h2e : 2 * H.edgeFinset.card = 2 * m' := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      simpa [hH_mem.1] using hd_sum
    omega
  have hdisj_G : Set.PairwiseDisjoint (DegSeqOfProfile k D cnt : Set (Fin k → ℕ)) G_d := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro H h1 h2
    simp only [G_d, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne; funext v; exact (h1.1 v).symm.trans (h2.1 v)
  have hfew_ge : ((k ! : ℝ) / (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ) * ((r ! : ℝ) ^ (cnt r)))) *
      ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) ≤ (FewComp.card : ℝ) := by
    have h1 : ∑ d ∈ DegSeqOfProfile k D cnt, ((G_d d).card : ℝ) ≤ (FewComp.card : ℝ) := by
      have hnat : ∑ d ∈ DegSeqOfProfile k D cnt, (G_d d).card ≤ FewComp.card := by
        rw [← Finset.card_biUnion hdisj_G]; exact Finset.card_le_card hsub_few
      exact_mod_cast hnat
    have hpr_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r)) :=
      Finset.prod_pos fun r _ => pow_pos (by exact_mod_cast Nat.factorial_pos r) _
    have hpc_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ) :=
      Finset.prod_pos fun r _ => by exact_mod_cast Nat.factorial_pos (cnt r)
    have hdeg_card : ((DegSeqOfProfile k D cnt).card : ℝ) =
        (k ! : ℝ) / (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ)) := by
      have hmul : ((DegSeqOfProfile k D cnt).card : ℝ) * (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ)) = (k ! : ℝ) := by
        exact_mod_cast card_degSeq_with_profile_mul_prod_fac cnt hsum_k
      exact eq_div_of_mul_eq hpc_pos.ne' hmul
    have hsum_lo : ((DegSeqOfProfile k D cnt).card : ℝ) *
        ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) ≤
        (∑ d ∈ DegSeqOfProfile k D cnt, ((G_d d).card : ℝ)) *
          (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r))) := by
      rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hGd_lower
    have h2 : ((DegSeqOfProfile k D cnt).card : ℝ) *
        ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) /
          (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r))) ≤ (FewComp.card : ℝ) := by
      rw [div_le_iff₀ hpr_pos]
      exact hsum_lo.trans (mul_le_mul_of_nonneg_right h1 hpr_pos.le)
    rw [hdeg_card] at h2
    have hprod_mul : (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ) * ((r ! : ℝ) ^ (cnt r))) =
        (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ)) * (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r))) :=
      Finset.prod_mul_distrib
    rw [hprod_mul]
    have hrew : (k ! : ℝ) / ((∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ)) *
          (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r)))) *
          ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) =
        (k ! : ℝ) / (∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ)) *
          ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) /
          (∏ r ∈ Finset.Icc 2 D, ((r ! : ℝ) ^ (cnt r))) := by ring
    rwa [hrew]
  -- Step 3: Component stitching + Chernoff tail bound with u = √δ
  let u := Real.sqrt δ
  have hu0 : 0 < u := Real.sqrt_pos.mpr hδ0
  have hu1 : u ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith : δ ≤ 1)).trans_eq Real.sqrt_one
  have hstitch : (FewComp.card : ℝ) ≤
      ((connMinDeg2Graphs k m').card : ℝ) * (∑ t ∈ Finset.range (T + 1), (m'.choose t : ℝ)) := by
    exact_mod_cast card_minDeg2Graphs_fewComp_le (k := k) (m' := m') (t0 := T) (by omega)
  have hchern := sum_choose_le_chernoff m' T hu0 hu1
  have h1u_pos : 0 < (1 + u) ^ m' := by positivity
  have hconn_ge : (FewComp.card : ℝ) * (u ^ T / (1 + u) ^ m') ≤ ((connMinDeg2Graphs k m').card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ h1u_pos]
    calc (FewComp.card : ℝ) * u ^ T
        ≤ (((connMinDeg2Graphs k m').card : ℝ) * (∑ t ∈ Finset.range (T + 1), (m'.choose t : ℝ))) * u ^ T :=
          mul_le_mul_of_nonneg_right hstitch (pow_nonneg hu0.le T)
      _ = ((connMinDeg2Graphs k m').card : ℝ) * ((∑ t ∈ Finset.range (T + 1), (m'.choose t : ℝ)) * u ^ T) := by ring
      _ ≤ ((connMinDeg2Graphs k m').card : ℝ) * (1 + u) ^ m' :=
          mul_le_mul_of_nonneg_left hchern (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right hfew_ge (by positivity)).trans hconn_ge

/-! ### Part 3 lower bound, Part 3, and Part 4 -/

private lemma tendsto_floor_div_nat (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => a - 1 / (n : ℝ))
    (h := fun _ : ℕ => a) ?_ tendsto_const_nhds ?_ ?_
  · simpa using (tendsto_const_nhds (x := a)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn_pos, sub_mul, one_div, inv_mul_cancel₀ hn_pos.ne']
    exact (Nat.sub_one_lt_floor (a * (n : ℝ))).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (by positivity)

private lemma log_div_nat_tendsto_zero (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => Real.log (a * (n : ℝ) + b) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog_x : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have harg : Tendsto (fun n : ℕ => a * (n : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have h1 := hlog_x.comp harg
  have h2 : Tendsto (fun n : ℕ => (a * (n : ℝ) + b) / (n : ℝ)) atTop (𝓝 a) := by
    have hrew : (fun n : ℕ => (a * (n : ℝ) + b) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ => a + b * (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' hrew]
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := b)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have h3 := h1.mul h2
  simp only [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : a * (n : ℝ) + b ≠ 0 := by
    have : (0 : ℝ) < n := by positivity
    positivity
  dsimp only [Function.comp_apply]
  field_simp

private lemma prod_truncP_log_identity {x : ℝ} {D k m' : ℕ} {cnt : ℕ → ℕ}
    (hx : 0 < x) (hD : 2 ≤ D)
    (hsum_k : ∑ r ∈ Finset.Icc 2 D, cnt r = k)
    (hsum_e : ∑ r ∈ Finset.Icc 2 D, r * cnt r = 2 * m') :
    -∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (r ! : ℝ) =
      (∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (truncP x D r)) +
        (k : ℝ) * Real.log (truncZ x D) - (2 * (m' : ℝ)) * Real.log x := by
  have hZ_pos : 0 < truncZ x D := truncZ_pos hx hD
  have hterm : ∀ r ∈ Finset.Icc 2 D,
      (cnt r : ℝ) * Real.log (truncP x D r) =
        ((r * cnt r : ℕ) : ℝ) * Real.log x - (cnt r : ℝ) * Real.log (r ! : ℝ) -
          (cnt r : ℝ) * Real.log (truncZ x D) := by
    intro r _
    have hfac_pos : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
    unfold truncP; rw [Real.log_div (by positivity) hZ_pos.ne',
      Real.log_div (by positivity) hfac_pos.ne', Real.log_pow, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  have hsk : ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) = (k : ℝ) := by exact_mod_cast hsum_k
  have hse : ∑ r ∈ Finset.Icc 2 D, ((r * cnt r : ℕ) : ℝ) = 2 * (m' : ℝ) := by exact_mod_cast hsum_e
  rw [hsk, hse]; ring

private lemma part3_lower_δ_pen {c δ n_r m'_r fl_r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hfl_le : fl_r ≤ δ * n_r) (hm'_le : m'_r ≤ c * n_r) (hm'_nn : 0 ≤ m'_r) :
    n_r * ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) ≤
      fl_r * Real.log (Real.sqrt δ) - m'_r * Real.log (1 + Real.sqrt δ) := by
  have hlog_sq : Real.log (Real.sqrt δ) = (1 / 2 : ℝ) * Real.log δ := by
    rw [Real.log_sqrt hδ0.le]; ring
  have hlog_neg : (1 / 2 : ℝ) * Real.log δ ≤ 0 := by
    have : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
    linarith
  have hterm1 : n_r * ((1 / 2 : ℝ) * δ * Real.log δ) ≤ fl_r * Real.log (Real.sqrt δ) := by
    rw [hlog_sq]
    have hmul := mul_le_mul_of_nonpos_right hfl_le hlog_neg
    linarith
  have hlog1u : Real.log (1 + Real.sqrt δ) ≤ Real.sqrt δ :=
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt δ)).trans_eq (by ring)
  have hterm2 : m'_r * Real.log (1 + Real.sqrt δ) ≤ n_r * (c * Real.sqrt δ) := by
    calc m'_r * Real.log (1 + Real.sqrt δ)
        ≤ m'_r * Real.sqrt δ := mul_le_mul_of_nonneg_left hlog1u hm'_nn
      _ ≤ (c * n_r) * Real.sqrt δ := mul_le_mul_of_nonneg_right hm'_le (Real.sqrt_nonneg _)
      _ = n_r * (c * Real.sqrt δ) := by ring
  linarith

private lemma part3_lower_combine {c y ε δ n_r k_r nk_r m_r m'_r D_r B Sinv x Z
    lDF lmult ldf ls lpen llog_m'1 llog_2m' E_big mainR errR : ℝ}
    (hDF_lo : nk_r * Real.log n_r + n_r * (-(k_r / n_r) * Real.log (k_r / n_r) -
        (1 - k_r / n_r) * Real.log (1 - k_r / n_r)) - 3 * Real.log (n_r + 2) - 2 ≤ lDF)
    (hmult_lo : k_r * Real.log Z - 2 * m'_r * Real.log x - D_r * (Real.log (n_r + 2) + 1) -
        B ^ 2 * Sinv ≤ lmult)
    (hdf_lo : m'_r * Real.log n_r + n_r * ((m'_r / n_r) * Real.log (2 * (m'_r / n_r))) -
        m'_r - llog_m'1 - 1 ≤ ldf)
    (hs_hi : ls ≤ m_r * Real.log n_r + m_r * (1 - Real.log (2 * m_r / n_r)))
    (hδ_pen : n_r * ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) ≤ lpen)
    (hsum_logn : nk_r * Real.log n_r + m'_r * Real.log n_r - m_r * Real.log n_r = 0)
    (herr_eq : n_r * errR = (3 + D_r) * Real.log (n_r + 2) +
        (1 + 3 * D_r ^ 2) * E_big + (3 + D_r + B ^ 2 * Sinv + Real.log 2))
    (hlog_m'1 : llog_m'1 ≤ E_big)
    (hD_mul_log : (3 * D_r ^ 2) * llog_2m' ≤ (3 * D_r ^ 2) * E_big)
    (hrate_mul : n_r * (Real.log (OMA.S_mo_67673.connectivityBase c y) - ε) <
        n_r * (mainR + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) - errR))
    (hmain_expand : n_r * mainR =
        n_r * (-(k_r / n_r) * Real.log (k_r / n_r) - (1 - k_r / n_r) * Real.log (1 - k_r / n_r)) +
        n_r * ((m'_r / n_r) * Real.log (2 * (m'_r / n_r))) - m'_r +
        k_r * Real.log Z - 2 * m'_r * Real.log x - m_r * (1 - Real.log (2 * m_r / n_r))) :
    n_r * (Real.log (OMA.S_mo_67673.connectivityBase c y) - ε) ≤
      lDF + lmult + ldf - Real.log 2 - (3 * D_r ^ 2) * llog_2m' + lpen - ls := by
  have h1 : n_r * (mainR + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) - errR) =
      n_r * mainR + n_r * ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) - n_r * errR := by ring
  have h2 : (3 + D_r) * Real.log (n_r + 2) + (1 + 3 * D_r ^ 2) * E_big +
      (3 + D_r + B ^ 2 * Sinv + Real.log 2) =
      3 * Real.log (n_r + 2) + 2 + D_r * (Real.log (n_r + 2) + 1) + B ^ 2 * Sinv +
      E_big + 1 + Real.log 2 + (3 * D_r ^ 2) * E_big := by ring
  linarith

lemma part3_lower_bound {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (heq : 2 * c * y = Real.log ((1 + y) / (1 - y))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * (Real.log (OMA.S_mo_67673.connectivityBase c y) - ε)) ≤
        OMA.S_mo_67673.connectivityProbability c n := by
  intro ε hε
  obtain ⟨D, hD3, hα0, hα1, hrate_gt⟩ := exists_truncPoisson_params hc hy0 hy1 heq hε
  obtain ⟨δ, hδ0, hδ1, hδ_small⟩ := exists_small_delta (c := c) hε
  let x := 2 * c * y
  have hx : 0 < x := by positivity
  let α := truncAlpha c y D
  let p := truncP x D
  let L := ⌈2 / δ⌉₊ + 1
  let A : ℝ := (L : ℝ) * (((D * L) ! : ℝ)) * Real.exp (L : ℝ)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  let B : ℝ := (D : ℝ) ^ 2 + (D : ℝ) + 2
  let Sinv : ℝ := ∑ r ∈ Finset.Icc 2 D, 1 / p r
  have hSinv_nn : 0 ≤ Sinv := Finset.sum_nonneg fun r hr =>
    div_nonneg zero_le_one (truncP_pos hx (by omega) hr).le
  -- Define explicit asymptotic lower bound sequence mainRate n - errDiv n
  let mainRate : ℕ → ℝ := fun n =>
    let k := ⌊α * (n : ℝ)⌋₊
    let m := ⌊c * (n : ℝ)⌋₊
    let m' := m - (n - k)
    let αn := (k : ℝ) / (n : ℝ)
    let γn := (m : ℝ) / (n : ℝ)
    let μn := (m' : ℝ) / (n : ℝ);
    -αn * Real.log αn - (1 - αn) * Real.log (1 - αn) +
      μn * Real.log (2 * μn) - μn +
      αn * Real.log (truncZ x D) - 2 * μn * Real.log x +
      γn * Real.log (2 * γn) - γn
  let errDiv : ℕ → ℝ := fun n =>
    ((3 + (D : ℝ)) * Real.log ((n : ℝ) + 2) +
      (1 + 3 * (D : ℝ) ^ 2) * Real.log (2 * c * (n : ℝ) + 2) +
      (3 + (D : ℝ) + B ^ 2 * Sinv + Real.log 2)) / (n : ℝ)
  have hmain_tendsto : Tendsto mainRate atTop (𝓝 (rateG_trunc c y D)) := by
    have hαn : Tendsto (fun n : ℕ => (⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 α) :=
      tendsto_floor_div_nat α hα0.le
    have hγn : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 c) :=
      tendsto_floor_div_nat c (by linarith)
    have hμn : Tendsto (fun n : ℕ => ((⌊c * (n : ℝ)⌋₊ - (n - ⌊α * (n : ℝ)⌋₊) : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (c - 1 + α)) := by
      have h1 := (hγn.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hαn
      refine h1.congr' ?_
      filter_upwards [exists_exact_profile hc hy0 hD3 hα0 hα1, eventually_ge_atTop 1] with n hprof hn1
      have hkn : ⌊α * (n : ℝ)⌋₊ ≤ n := hprof.2.1
      have hnk : n - ⌊α * (n : ℝ)⌋₊ ≤ ⌊c * (n : ℝ)⌋₊ := hprof.2.2.1
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hnk, Nat.cast_sub hkn]
      field_simp; ring
    have h1a_pos : 0 < 1 - α := by linarith
    have hmp_pos : 0 < c - 1 + α := by linarith
    have hc_pos : 0 < c := by linarith
    have ht1 : Tendsto (fun n : ℕ => -((⌊α * (n : ℝ)⌋₊ : ℝ) / n) * Real.log ((⌊α * (n : ℝ)⌋₊ : ℝ) / n))
        atTop (𝓝 (-α * Real.log α)) :=
      hαn.neg.mul ((Real.continuousAt_log hα0.ne').tendsto.comp hαn)
    have ht2 : Tendsto (fun n : ℕ => (1 - (⌊α * (n : ℝ)⌋₊ : ℝ) / n) * Real.log (1 - (⌊α * (n : ℝ)⌋₊ : ℝ) / n))
        atTop (𝓝 ((1 - α) * Real.log (1 - α))) :=
      (tendsto_const_nhds.sub hαn).mul ((Real.continuousAt_log h1a_pos.ne').tendsto.comp (tendsto_const_nhds.sub hαn))
    have ht3 : Tendsto (fun n : ℕ => (((⌊c * (n : ℝ)⌋₊ - (n - ⌊α * (n : ℝ)⌋₊) : ℕ) : ℝ) / n) *
        Real.log (2 * (((⌊c * (n : ℝ)⌋₊ - (n - ⌊α * (n : ℝ)⌋₊) : ℕ) : ℝ) / n)))
        atTop (𝓝 ((c - 1 + α) * Real.log (2 * (c - 1 + α)))) :=
      hμn.mul ((Real.continuousAt_log (by positivity)).tendsto.comp (tendsto_const_nhds.mul hμn))
    have ht4 : Tendsto (fun n : ℕ => ((⌊c * (n : ℝ)⌋₊ : ℝ) / n) * Real.log (2 * ((⌊c * (n : ℝ)⌋₊ : ℝ) / n)))
        atTop (𝓝 (c * Real.log (2 * c))) :=
      hγn.mul ((Real.continuousAt_log (by positivity)).tendsto.comp (tendsto_const_nhds.mul hγn))
    have hcomb := ((((((ht1.sub ht2).add ht3).sub hμn).add
      (hαn.mul (tendsto_const_nhds (x := Real.log (truncZ x D))))).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hμn).mul (tendsto_const_nhds (x := Real.log x)))).add ht4).sub hγn
    have hlim_eq : -α * Real.log α - (1 - α) * Real.log (1 - α) +
        (c - 1 + α) * Real.log (2 * (c - 1 + α)) - (c - 1 + α) +
        α * Real.log (truncZ x D) - 2 * (c - 1 + α) * Real.log x +
        c * Real.log (2 * c) - c = rateG_trunc c y D := by
      unfold rateG_trunc rateG; dsimp only [α, x]; ring
    rw [hlim_eq] at hcomb
    exact hcomb
  have herr_tendsto : Tendsto errDiv atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 3 + (D : ℝ))).mul (log_div_nat_tendsto_zero 1 2 zero_lt_one (by norm_num))
    have h2 := (tendsto_const_nhds (x := 1 + 3 * (D : ℝ) ^ 2)).mul
      (log_div_nat_tendsto_zero (2 * c) 2 (by positivity) (by norm_num))
    have h3 := (tendsto_const_nhds (x := 3 + (D : ℝ) + B ^ 2 * Sinv + Real.log 2)).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsum := (h1.add h2).add h3
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun n => ?_
    dsimp only [errDiv]; ring
  have htot_tendsto : Tendsto (fun n : ℕ => mainRate n + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) - errDiv n)
      atTop (𝓝 (rateG_trunc c y D + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ))) := by
    simpa using (hmain_tendsto.add tendsto_const_nhds).sub herr_tendsto
  have hlim_gt : Real.log (OMA.S_mo_67673.connectivityBase c y) - ε <
      rateG_trunc c y D + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) := by linarith
  have hev_rate := htot_tendsto.eventually (lt_mem_nhds hlim_gt)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (4 * (c + 1))
  filter_upwards [exists_exact_profile hc hy0 hD3 hα0 hα1,
    poly_mul_pow_div_factorial_eventually_le (A := A) (c := c) (α := α) (δ := δ) (3 * D ^ 2)
      hA_nn (by linarith) hα0 hδ0,
    eventually_ge_atTop (max N2 10), hev_rate] with n hprof hsmall hn hrate_n
  rcases hprof with ⟨hk3, hkn, hnk_le, hkm', hm'_big, cnt, hsum_k, hsum_e, hcnt2, hcnt_spec⟩
  let k := ⌊α * (n : ℝ)⌋₊
  let m := ⌊c * (n : ℝ)⌋₊
  let m' := m - (n - k)
  have hk3' : 3 ≤ k := hk3
  have hkn' : k ≤ n := hkn
  have hnk_le' : n - k ≤ m := hnk_le
  have hkm'' : k ≤ m' := hkm'
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm'_pos : 1 ≤ m' := by omega
  have hm'_rpos : (0 : ℝ) < m' := by exact_mod_cast hm'_pos
  have hm_rpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmN : m ≤ n.choose 2 := by
    have hn_big : 4 * (c + 1) < (n : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have hN_eq : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hNr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hN_eq
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
      simpa using this
    have hm_le : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have h1 : (m : ℝ) ≤ (n.choose 2 : ℝ) := by
      have : 2 * c * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have : 2 * c ≤ (n : ℝ) - 1 := by linarith
        exact mul_le_mul_of_nonneg_right this hn_pos.le |>.trans_eq (mul_comm _ _)
      linarith
    exact_mod_cast h1
  -- Lower bound connectedSample card via DF * connMinDeg2Graphs
  have hconn_card_ge := card_connMinDeg2Graphs_lower_of_profile hk3 hkm' hD3 hm'_big hδ0 hδ1
    hsum_k hsum_e hcnt2 hsmall
  have hcomb_ge : ((DF n (n - k)).card : ℝ) * ((connMinDeg2Graphs k m').card : ℝ) ≤
      ((OMA.S_mo_67673.connectedSample c n).card : ℝ) := by
    exact_mod_cast card_connectedSample_ge_of_connMinDeg2 c hkn hnk_le
  have hDF_r := card_DF_real (by omega : 1 ≤ k) hkn
  have hDF_pos : (0 : ℝ) < ((DF n (n - k)).card : ℝ) := by
    rw [hDF_r]
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    positivity
  have hsample_pos : (0 : ℝ) < ((OMA.S_mo_67673.sample c n).card : ℝ) := by
    rw [card_sample]; exact_mod_cast Nat.choose_pos hmN
  -- Define positive lower bound L_val for connectivityProbability c n
  let P_denom : ℝ := ∏ r ∈ Finset.Icc 2 D, ((cnt r) ! : ℝ) * ((r ! : ℝ) ^ (cnt r))
  have hP_denom_pos : 0 < P_denom := Finset.prod_pos fun r _ =>
    mul_pos (by exact_mod_cast Nat.factorial_pos (cnt r))
      (pow_pos (by exact_mod_cast Nat.factorial_pos r) _)
  let L_num : ℝ := ((DF n (n - k)).card : ℝ) *
    (((k ! : ℝ) / P_denom) * ((doubleFact m' : ℝ) / (2 * (2 * (m' : ℝ)) ^ (3 * D ^ 2))) *
      ((Real.sqrt δ) ^ ⌊δ * (k : ℝ)⌋₊ / (1 + Real.sqrt δ) ^ m'))
  have hL_num_pos : 0 < L_num := by
    have hdf_pos : (0 : ℝ) < (doubleFact m' : ℝ) := by exact_mod_cast doubleFact_pos m'
    have hkfac_pos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    dsimp only [L_num]; positivity
  have hprob_ge : L_num / ((OMA.S_mo_67673.sample c n).card : ℝ) ≤
      OMA.S_mo_67673.connectivityProbability c n := by
    unfold OMA.S_mo_67673.connectivityProbability
    refine div_le_div_of_nonneg_right ?_ hsample_pos.le
    exact (mul_le_mul_of_nonneg_left hconn_card_ge hDF_pos.le).trans hcomb_ge
  refine ((Real.le_log_iff_exp_le (div_pos hL_num_pos hsample_pos)).mp ?_).trans hprob_ge
  -- Expand Real.log (L_num / sample)
  have hlog_expand : Real.log (L_num / ((OMA.S_mo_67673.sample c n).card : ℝ)) =
      Real.log ((DF n (n - k)).card : ℝ) +
      Real.log (k ! : ℝ) -
      (∑ r ∈ Finset.Icc 2 D, Real.log ((cnt r) ! : ℝ)) -
      (∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (r ! : ℝ)) +
      Real.log (doubleFact m' : ℝ) -
      Real.log 2 - (3 * (D : ℝ) ^ 2) * Real.log (2 * (m' : ℝ)) +
      (⌊δ * (k : ℝ)⌋₊ : ℝ) * Real.log (Real.sqrt δ) -
      (m' : ℝ) * Real.log (1 + Real.sqrt δ) -
      Real.log ((OMA.S_mo_67673.sample c n).card : ℝ) := by
    have hdf_pos : (0 : ℝ) < (doubleFact m' : ℝ) := by exact_mod_cast doubleFact_pos m'
    have hkfac_pos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hlogP : Real.log P_denom =
        (∑ r ∈ Finset.Icc 2 D, Real.log ((cnt r) ! : ℝ)) +
          ∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (r ! : ℝ) := by
      dsimp only [P_denom]
      rw [Real.log_prod (fun r _ => (mul_pos (by exact_mod_cast Nat.factorial_pos (cnt r))
        (pow_pos (by exact_mod_cast Nat.factorial_pos r) _)).ne'), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos (cnt r)).ne')
        (pow_pos (by exact_mod_cast Nat.factorial_pos r) _).ne', Real.log_pow]
    dsimp only [L_num]
    rw [Real.log_div hL_num_pos.ne' hsample_pos.ne',
      Real.log_mul hDF_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div hkfac_pos.ne' hP_denom_pos.ne',
      Real.log_div hdf_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hlogP]
    push_cast; ring
  rw [hlog_expand]
  -- Gather the 6 lower bounds!
  -- 1. DF lower bound
  have hDF_lo : ((n - k : ℕ) : ℝ) * Real.log n +
      (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) -
      3 * Real.log ((n : ℝ) + 2) - 2 ≤ Real.log ((DF n (n - k)).card : ℝ) := by
    rw [hDF_r]
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hnp_pos : (0 : ℝ) < (n : ℝ) ^ (n - k) := pow_pos hn_pos (n - k)
    rw [Real.log_div (mul_pos (mul_pos hnp_pos hk_pos) hch_pos).ne' hn_pos.ne',
      Real.log_mul (mul_pos hnp_pos hk_pos).ne' hch_pos.ne',
      Real.log_mul hnp_pos.ne' hk_pos.ne', Real.log_pow]
    have hch := log_choose_lower hkn
    rw [log_choose_rate_id hkn (by omega)] at hch
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hn_pos (by linarith)
    have hlogn1_le : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
    linarith
  -- 2. Multinomial + truncP identity
  have hkl := log_multinomial_truncP_lower (by omega : 1 ≤ k) (by omega : 2 ≤ D)
    hsum_k (sum_truncP hx (by omega)) (fun r hr => truncP_pos hx (by omega) hr) hcnt_spec
  have hprod_id := prod_truncP_log_identity hx (by omega : 2 ≤ D) hsum_k hsum_e
  have hmult_lo : (k : ℝ) * Real.log (truncZ x D) - 2 * (m' : ℝ) * Real.log x -
      (D : ℝ) * (Real.log ((n : ℝ) + 2) + 1) - B ^ 2 * Sinv ≤
      Real.log (k ! : ℝ) - (∑ r ∈ Finset.Icc 2 D, Real.log ((cnt r) ! : ℝ)) -
        (∑ r ∈ Finset.Icc 2 D, (cnt r : ℝ) * Real.log (r ! : ℝ)) := by
    have hlogk1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ n + 2))
    have hdiv_le : B ^ 2 * Sinv / (k : ℝ) ≤ B ^ 2 * Sinv :=
      div_le_self (mul_nonneg (sq_nonneg _) hSinv_nn) (by exact_mod_cast (by omega : 1 ≤ k))
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hmul_log : (D : ℝ) * (Real.log ((k : ℝ) + 1) + 1) ≤ (D : ℝ) * (Real.log ((n : ℝ) + 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hD_nn
    linarith [hkl, hprod_id]
  -- 3. doubleFact m' lower bound
  have hdf_lo := log_doubleFact_lower hm'_pos
  have hlog2m' : (m' : ℝ) * Real.log (2 * (m' : ℝ)) =
      (m' : ℝ) * Real.log n + (n : ℝ) * (((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n))) := by
    have h1 : 2 * (m' : ℝ) = (n : ℝ) * (2 * ((m' : ℝ) / n)) := by field_simp
    have h2 : (m' : ℝ) = (n : ℝ) * ((m' : ℝ) / n) := by field_simp
    calc (m' : ℝ) * Real.log (2 * (m' : ℝ))
        = (m' : ℝ) * (Real.log n + Real.log (2 * ((m' : ℝ) / n))) := by
          rw [h1, Real.log_mul hn_pos.ne' (by positivity)]
      _ = (m' : ℝ) * Real.log n + (m' : ℝ) * Real.log (2 * ((m' : ℝ) / n)) := by ring
      _ = (m' : ℝ) * Real.log n + (n : ℝ) * (((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n))) := by
          rw [← mul_assoc, ← h2]
  rw [hlog2m'] at hdf_lo
  -- 4. sample upper bound
  have hs_hi := log_sample_card_upper hc.le (by omega) hmN
  -- 5. δ stitching penalty lower bound
  have hm'_le_cn : (m' : ℝ) ≤ c * (n : ℝ) :=
    (by exact_mod_cast Nat.sub_le m (n - k) : (m' : ℝ) ≤ m).trans (Nat.floor_le (by positivity))
  have hfl_le : (⌊δ * (k : ℝ)⌋₊ : ℝ) ≤ δ * (n : ℝ) :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hkn') hδ0.le)
  have hδ_pen := part3_lower_δ_pen hδ0 hδ1 hfl_le hm'_le_cn (Nat.cast_nonneg _)
  -- 6. Combine into n * (mainRate n + δ_penalty - errDiv n)
  have hlog_m'1 : Real.log ((m' : ℝ) + 1) ≤ Real.log (2 * c * (n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_2m' : Real.log (2 * (m' : ℝ)) ≤ Real.log (2 * c * (n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsum_logn : ((n - k : ℕ) : ℝ) * Real.log n + (m' : ℝ) * Real.log n - (m : ℝ) * Real.log n = 0 := by
    rw [Nat.cast_sub hnk_le']; ring
  have hrew_m : (m : ℝ) * (1 - Real.log (2 * (m : ℝ) / n)) =
      (n : ℝ) * ((m : ℝ) / n - ((m : ℝ) / n) * Real.log (2 * ((m : ℝ) / n))) := by
    have h1 : 2 * (m : ℝ) / (n : ℝ) = 2 * ((m : ℝ) / n) := by ring
    have h2 : (n : ℝ) * ((m : ℝ) / n) = (m : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    rw [h1, show (n : ℝ) * ((m : ℝ) / n - ((m : ℝ) / n) * Real.log (2 * ((m : ℝ) / n))) =
        ((n : ℝ) * ((m : ℝ) / n)) * (1 - Real.log (2 * ((m : ℝ) / n))) by ring, h2]
  have hrew_k : (k : ℝ) * Real.log (truncZ x D) = (n : ℝ) * (((k : ℝ) / n) * Real.log (truncZ x D)) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
  have hrew_m'2 : 2 * (m' : ℝ) * Real.log x = (n : ℝ) * (2 * ((m' : ℝ) / n) * Real.log x) := by
    rw [show (n : ℝ) * (2 * ((m' : ℝ) / n) * Real.log x) =
        2 * ((n : ℝ) * ((m' : ℝ) / n)) * Real.log x by ring, mul_div_cancel₀ _ hn_pos.ne']
  have herr_eq : (n : ℝ) * errDiv n =
      (3 + (D : ℝ)) * Real.log ((n : ℝ) + 2) +
      (1 + 3 * (D : ℝ) ^ 2) * Real.log (2 * c * (n : ℝ) + 2) +
      (3 + (D : ℝ) + B ^ 2 * Sinv + Real.log 2) := by
    dsimp only [errDiv]; exact mul_div_cancel₀ _ hn_pos.ne'
  have hD_mul_log : (3 * (D : ℝ) ^ 2) * Real.log (2 * (m' : ℝ)) ≤
      (3 * (D : ℝ) ^ 2) * Real.log (2 * c * (n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlog_2m' (by positivity)
  have hrate_mul : (n : ℝ) * (Real.log (OMA.S_mo_67673.connectivityBase c y) - ε) <
      (n : ℝ) * (mainRate n + ((1 / 2 : ℝ) * δ * Real.log δ - c * Real.sqrt δ) - errDiv n) :=
    mul_lt_mul_of_pos_left hrate_n hn_pos
  have hmain_expand : (n : ℝ) * mainRate n =
      (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) +
      (n : ℝ) * (((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n))) - (m' : ℝ) +
      (k : ℝ) * Real.log (truncZ x D) - 2 * (m' : ℝ) * Real.log x -
      (m : ℝ) * (1 - Real.log (2 * (m : ℝ) / n)) := by
    have hdef : mainRate n = -((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n) +
        ((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n)) - (m' : ℝ) / n +
        ((k : ℝ) / n) * Real.log (truncZ x D) - 2 * ((m' : ℝ) / n) * Real.log x +
        ((m : ℝ) / n) * Real.log (2 * ((m : ℝ) / n)) - (m : ℝ) / n := rfl
    have hm'n : (n : ℝ) * ((m' : ℝ) / n) = (m' : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    rw [hdef, hrew_m, hrew_k, hrew_m'2]
    calc (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
            (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n) +
            ((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n)) - (m' : ℝ) / n +
            ((k : ℝ) / n) * Real.log (truncZ x D) - 2 * ((m' : ℝ) / n) * Real.log x +
            ((m : ℝ) / n) * Real.log (2 * ((m : ℝ) / n)) - (m : ℝ) / n)
        = (n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
            (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) +
          (n : ℝ) * (((m' : ℝ) / n) * Real.log (2 * ((m' : ℝ) / n))) -
          (n : ℝ) * ((m' : ℝ) / n) +
          (n : ℝ) * (((k : ℝ) / n) * Real.log (truncZ x D)) -
          (n : ℝ) * (2 * ((m' : ℝ) / n) * Real.log x) -
          (n : ℝ) * ((m : ℝ) / n - ((m : ℝ) / n) * Real.log (2 * ((m : ℝ) / n))) := by ring
      _ = _ := by rw [hm'n]
  have hfinal := part3_lower_combine hDF_lo hmult_lo hdf_lo hs_hi hδ_pen hsum_logn herr_eq
    hlog_m'1 hD_mul_log hrate_mul hmain_expand
  exact hfinal.trans_eq (by ring)

lemma part3 :
    ∀ c : ℝ, 1 < c → ∃ y : ℝ, 0 < y ∧ y < 1 ∧
      2 * c * y = Real.log ((1 + y) / (1 - y)) ∧
      Tendsto (fun n : ℕ => Real.log (OMA.S_mo_67673.connectivityProbability c n) / n)
        atTop (𝓝 (Real.log (OMA.S_mo_67673.connectivityBase c y))) := by
  intro c hc
  obtain ⟨y, hy0, hy1, heq⟩ := exists_y_spec hc
  refine ⟨y, hy0, hy1, heq, ?_⟩
  obtain ⟨C, _, hup⟩ := part3_prob_upper hc hy0 hy1 heq
  have hlo := part3_lower_bound hc hy0 hy1 heq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have herr_ev := (tendsto_err_div_nat c C (by linarith)).eventually (gt_mem_nhds hε)
  have hcomb := (hup.and ((hlo (ε / 2) (by linarith)).and (herr_ev.and (eventually_ge_atTop 1))))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N, hN⟩ := hcomb
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hup_n, hlo_n, herr_n, hn1⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hprob_pos : 0 < OMA.S_mo_67673.connectivityProbability c n :=
    lt_of_lt_of_le (Real.exp_pos _) hlo_n
  have hlog_lo : Real.log (OMA.S_mo_67673.connectivityBase c y) - ε / 2 ≤
      Real.log (OMA.S_mo_67673.connectivityProbability c n) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have := Real.log_le_log (Real.exp_pos _) hlo_n
    rw [Real.log_exp] at this
    linarith
  have hlog_hi : Real.log (OMA.S_mo_67673.connectivityProbability c n) / (n : ℝ) <
      Real.log (OMA.S_mo_67673.connectivityBase c y) + ε := by
    have hlog_up := Real.log_le_log hprob_pos hup_n
    rw [Real.log_mul hn_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_up
    have hmul_err : Real.log (n : ℝ) + C + 4 * Real.log (2 * c * (n : ℝ) + 2) < ε * (n : ℝ) :=
      (div_lt_iff₀ hn_pos).mp herr_n
    rw [div_lt_iff₀ hn_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma part4 :
    ∀ c : ℝ, 1 ≤ c → ∃ b : ℝ, 0 < b ∧ Tendsto (OMA.S_mo_67673.bridgeProbability c b) atTop (𝓝 1) := by
  intro c hc
  rcases eq_or_lt_of_le hc with rfl | hgt
  · exact part4_eq_one
  · obtain ⟨y, hy0, hy1, heq⟩ := exists_y_spec hgt
    exact part4_gt_one_of_lower hgt hy0 hy1 heq (part3_lower_bound hgt hy0 hy1 heq)

end

end MO67673

theorem OMA.solution : type_of% @OMA.S_mo_67673.main :=
  ⟨MO67673.part1, MO67673.part2, MO67673.part3, MO67673.part4⟩
