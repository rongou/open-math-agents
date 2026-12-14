import OMAStatements.S_mo_416415
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

private def repPair {A B : Type*} (a : A) (b : B) : ℕ → List (A ⊕ B)
  | 0 => []
  | n + 1 => Sum.inl a :: Sum.inr b :: repPair a b n

private lemma repPair_length {A B : Type*} (a : A) (b : B) (n : ℕ) :
    (repPair a b n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [repPair, ih]
    omega

private lemma repPair_mem {A B : Type*} (a : A) (b : B) (n : ℕ) :
    ∀ x ∈ repPair a b n, x = Sum.inl a ∨ x = Sum.inr b := by
  induction n with
  | zero => simp [repPair]
  | succ n ih =>
    intro x hx
    simp only [repPair, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih x hx

private lemma repPair_getElem?_odd {A B : Type*} (a : A) (b : B) (n k : ℕ) (hk : k < n) :
    (repPair a b n)[2 * k + 1]? = some (Sum.inr b) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < n := by omega
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hidx]
      exact ih k hk'

private lemma repPair_isChain {A B : Type*} (a : A) (b : B) (n : ℕ) :
    (repPair a b n).IsChain (fun x y : A ⊕ B => match x, y with
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | _, _ => False) := by
  induction n with
  | zero => simp [repPair]
  | succ n ih =>
    cases n with
    | zero => simp [repPair]
    | succ m =>
      simp only [repPair, List.isChain_cons_cons] at ih ⊢
      exact ⟨trivial, trivial, ih⟩

private lemma isChain_append_repPair {A B : Type*} (a : A) (b₁ b₂ : B) (n m : ℕ) :
    (repPair a b₁ n ++ repPair a b₂ m).IsChain (fun x y : A ⊕ B => match x, y with
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | _, _ => False) := by
  induction n with
  | zero =>
    simpa [repPair] using repPair_isChain a b₂ m
  | succ n ih =>
    cases n with
    | zero =>
      cases m with
      | zero => simp [repPair]
      | succ k =>
        simp only [repPair, List.nil_append, List.cons_append, List.isChain_cons_cons]
        exact ⟨trivial, trivial, by simpa [repPair] using repPair_isChain a b₂ (k + 1)⟩
    | succ n' =>
      simp only [repPair, List.cons_append, List.isChain_cons_cons] at ih ⊢
      exact ⟨trivial, trivial, ih⟩

private lemma take_dropLast_eq {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l.dropLast.take k = l.take k := by
  rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_416415.main := by
  constructor
  · intro d F _ _ hF C hC
    have hC1 : IsCompact (Prod.fst '' C) := hC.image continuous_fst
    obtain ⟨R₀, hR₀⟩ := hC1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine ⟨max R₀ 1, by positivity, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hmem : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
        hR₀ ⟨p, hp, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R₀ 1)
    · intro hd
      subst hd
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h0 : p.1 = 0 := Subsingleton.elim p.1 0
      rw [h0, norm_zero]
      positivity
    · intro hd
      subst hd
      let R : ℝ := max R₀ 1
      have hR : 0 < R := by positivity
      let E₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | R < x 0}
      let E₂ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < -R}
      have hE₁ : IsPathConnected E₁ := by
        refine ⟨(EuclideanSpace.single 0 (R + 1) : EuclideanSpace ℝ (Fin 1)), by simp [E₁], ?_⟩
        intro y hy
        refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • (EuclideanSpace.single 0 (R + 1) : EuclideanSpace ℝ (Fin 1)) + (t : ℝ) • y,
          by fun_prop⟩, by simp, by simp⟩, ?_⟩
        intro t
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        show R < ((1 - (t : ℝ)) • (EuclideanSpace.single 0 (R + 1) : EuclideanSpace ℝ (Fin 1)) + (t : ℝ) • y) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte]
        have hy' : R < y 0 := hy
        nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ y 0 - R)]
      have hE₂ : IsPathConnected E₂ := by
        refine ⟨(EuclideanSpace.single 0 (-(R + 1)) : EuclideanSpace ℝ (Fin 1)), by simp [E₂], ?_⟩
        intro y hy
        refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • (EuclideanSpace.single 0 (-(R + 1)) : EuclideanSpace ℝ (Fin 1)) + (t : ℝ) • y,
          by fun_prop⟩, by simp, by simp⟩, ?_⟩
        intro t
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        show ((1 - (t : ℝ)) • (EuclideanSpace.single 0 (-(R + 1)) : EuclideanSpace ℝ (Fin 1)) + (t : ℝ) • y) 0 < -R
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte]
        have hy' : y 0 < -R := hy
        nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ -R - y 0)]
      refine ⟨E₁ ×ˢ Set.univ, E₂ ×ˢ Set.univ, hE₁.prod hF, hE₂.prod hF, ?_⟩
      ext ⟨x, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, E₁, E₂]
      have hnorm : ‖x‖ = |x 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hnorm, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
    · intro hd
      let R : ℝ := max R₀ 1
      have hR : 0 < R := by positivity
      let Eext : Set (EuclideanSpace ℝ (Fin d)) := {x | R < ‖x‖}
      have hscale : ∀ (x : EuclideanSpace ℝ (Fin d)), R < ‖x‖ →
          ∀ M : ℝ, ‖x‖ ≤ M → JoinedIn Eext x ((M / ‖x‖) • x) := by
        intro x hx M hM
        have hx_pos : 0 < ‖x‖ := lt_trans hR hx
        refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) + (t : ℝ) * (M / ‖x‖)) • x, by fun_prop⟩,
          by simp, by simp⟩, ?_⟩
        intro t
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hM_div : 0 ≤ M / ‖x‖ := div_nonneg (by linarith) hx_pos.le
        have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (M / ‖x‖) := by nlinarith
        show R < ‖((1 - (t : ℝ)) + (t : ℝ) * (M / ‖x‖)) • x‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
        have hcalc : ((1 - (t : ℝ)) + (t : ℝ) * (M / ‖x‖)) * ‖x‖ =
            (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) * M := by
          field_simp [hx_pos.ne']
        rw [hcalc]
        nlinarith
      have hsphere : ∀ (M : ℝ), R < M →
          ∀ (u v : EuclideanSpace ℝ (Fin d)), ‖u‖ = M → ‖v‖ = M → u + v ≠ 0 →
            JoinedIn Eext u v := by
        intro M hM u v hu hv hsum
        have hM_pos : 0 < M := lt_trans hR hM
        have hne : ∀ t : unitInterval, (1 - (t : ℝ)) • u + (t : ℝ) • v ≠ 0 := by
          intro t hzero
          have ht0 : (0 : ℝ) ≤ t := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have heq : (1 - (t : ℝ)) • u = -((t : ℝ) • v) := eq_neg_of_add_eq_zero_left hzero
          have hnm := congr_arg norm heq
          rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0, hu, hv] at hnm
          have ht_half : (t : ℝ) = 1 / 2 := by nlinarith
          rw [ht_half] at hzero
          have hhalf : ((1 / 2 : ℝ)) • (u + v) = 0 := by
            rw [smul_add]
            have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
            rwa [this] at hzero
          exact hsum ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
        have hlin : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • u + (t : ℝ) • v) := by
          fun_prop
        have hcont : Continuous (fun t : unitInterval =>
            (M / ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖) • ((1 - (t : ℝ)) • u + (t : ℝ) • v)) :=
          (Continuous.div continuous_const hlin.norm (fun t => norm_ne_zero_iff.mpr (hne t))).smul hlin
        refine ⟨⟨⟨fun t =>
            (M / ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖) • ((1 - (t : ℝ)) • u + (t : ℝ) • v),
            hcont⟩, ?_, ?_⟩, ?_⟩
        · simp [hu, div_self hM_pos.ne']
        · simp [hv, div_self hM_pos.ne']
        · intro t
          show R < ‖(M / ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖) • ((1 - (t : ℝ)) • u + (t : ℝ) • v)‖
          have hnp : 0 < ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖ := norm_pos_iff.mpr (hne t)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hM_pos hnp),
            div_mul_cancel₀ M hnp.ne']
          exact hM
      have hEext : IsPathConnected Eext := by
        let i0 : Fin d := ⟨0, by omega⟩
        let i1 : Fin d := ⟨1, by omega⟩
        have hi01 : i0 ≠ i1 := by
          intro h
          have := congr_arg Fin.val h
          simp [i0, i1] at this
        let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (R + 1)
        have hx₀ : x₀ ∈ Eext := by
          show R < ‖EuclideanSpace.single i0 (R + 1)‖
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith
        refine ⟨x₀, hx₀, ?_⟩
        intro y hy
        let M : ℝ := max ‖x₀‖ ‖y‖
        have hM : R < M := lt_of_lt_of_le hx₀ (le_max_left _ _)
        have hM_pos : 0 < M := lt_trans hR hM
        have hx₀_pos : 0 < ‖x₀‖ := lt_trans hR hx₀
        have hy_pos : 0 < ‖y‖ := lt_trans hR hy
        let u : EuclideanSpace ℝ (Fin d) := (M / ‖x₀‖) • x₀
        let v : EuclideanSpace ℝ (Fin d) := (M / ‖y‖) • y
        have hu : ‖u‖ = M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hM_pos hx₀_pos),
            div_mul_cancel₀ M hx₀_pos.ne']
        have hv : ‖v‖ = M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hM_pos hy_pos),
            div_mul_cancel₀ M hy_pos.ne']
        have h1 : JoinedIn Eext x₀ u := hscale x₀ hx₀ M (le_max_left _ _)
        have h3 : JoinedIn Eext y v := hscale y hy M (le_max_right _ _)
        have h2 : JoinedIn Eext u v := by
          by_cases huv : u + v ≠ 0
          · exact hsphere M hM u v hu hv huv
          · push Not at huv
            have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
            let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 M
            let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i1 M
            have he₀ : ‖e₀‖ = M := by
              rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hM_pos]
            have he₁ : ‖e₁‖ = M := by
              rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hM_pos]
            by_cases h0 : u + e₀ ≠ 0 ∧ e₀ + v ≠ 0
            · exact (hsphere M hM u e₀ hu he₀ h0.1).trans (hsphere M hM e₀ v he₀ hv h0.2)
            · have hu_eq : u = -e₀ ∨ u = e₀ := by
                rw [hv_eq] at h0
                by_cases h01 : u + e₀ = 0
                · exact Or.inl (eq_neg_of_add_eq_zero_left h01)
                · have h02 : e₀ + -u = 0 := by tauto
                  exact Or.inr (sub_eq_zero.mp (by rwa [sub_eq_add_neg])).symm
              have hu1 : u i1 = 0 := by
                rcases hu_eq with hu' | hu' <;>
                  rw [hu'] <;> simp [e₀, hi01.symm]
              have h1a : u + e₁ ≠ 0 := by
                intro h
                have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin d) => z i1) h
                simp [hu1, e₁] at hc
                linarith
              have h1b : e₁ + v ≠ 0 := by
                intro h
                have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin d) => z i1) h
                simp [hv_eq, hu1, e₁] at hc
                linarith
              exact (hsphere M hM u e₁ hu he₁ h1a).trans (hsphere M hM e₁ v he₁ hv h1b)
        exact h1.trans (h2.trans h3.symm)
      have hprod : Eext ×ˢ (Set.univ : Set F) = {p : EuclideanSpace ℝ (Fin d) × F | R < ‖p.1‖} := by
        ext ⟨x, f⟩
        simp [Eext]
      rw [← hprod]
      exact hEext.prod hF
  · intro A B _ _ a ha b₁ b₂ hb₁ hb₂ hbne isReduced adj N
    refine ⟨2 * N, fun i => repPair a b₁ i.1 ++ repPair a b₂ (N + 1 - i.1), ?_, ?_, ?_⟩
    · intro i
      refine ⟨⟨?_, isChain_append_repPair a b₁ b₂ i.1 (N + 1 - i.1)⟩, ?_⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rcases repPair_mem a b₁ i.1 x hx with rfl | rfl
          · exact ha
          · exact hb₁
        · rcases repPair_mem a b₂ (N + 1 - i.1) x hx with rfl | rfl
          · exact ha
          · exact hb₂
      · rw [List.length_append, repPair_length, repPair_length]
        omega
    · intro i j hij p hp_ne hhead hlast hchain
      by_contra hall
      push Not at hall
      have htake_eq : ∀ q : List (List (A ⊕ B)),
          q.IsChain adj → (∀ u ∈ q, 2 * N + 1 < u.length) →
          ∀ u v : List (A ⊕ B), q.head? = some u → q.getLast? = some v →
            u.take (2 * N + 1) = v.take (2 * N + 1) := by
        intro q hq_chain hq_len
        induction q with
        | nil => intro u v hu; simp at hu
        | cons x xs ih =>
          cases xs with
          | nil =>
            intro u v hu hv
            simp at hu hv
            rw [← hu, ← hv]
          | cons y ys =>
            intro u v hu hv
            simp only [List.head?_cons, Option.some.injEq] at hu
            subst hu
            simp only [List.isChain_cons_cons] at hq_chain
            have hx_len : 2 * N + 1 < x.length := hq_len x (by simp)
            have hy_len : 2 * N + 1 < y.length := hq_len y (by simp)
            have hstep : x.take (2 * N + 1) = y.take (2 * N + 1) := by
              rcases hq_chain.1 with h | h | ⟨_, h⟩
              · rw [← take_dropLast_eq x (2 * N + 1) hx_len, h]
              · rw [← take_dropLast_eq y (2 * N + 1) hy_len, h]
              · rw [← take_dropLast_eq x (2 * N + 1) hx_len,
                  ← take_dropLast_eq y (2 * N + 1) hy_len, h]
            have hrest : y.take (2 * N + 1) = v.take (2 * N + 1) := by
              apply ih hq_chain.2 (fun z hz => hq_len z (List.mem_cons_of_mem x hz)) y v rfl
              simpa using hv
            exact hstep.trans hrest
      have hsame := htake_eq p hchain hall _ _ hhead hlast
      have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hidx_ne : ∀ (a' b' : Fin N), a'.1 < b'.1 →
          (repPair a b₁ a'.1 ++ repPair a b₂ (N + 1 - a'.1)).take (2 * N + 1) ≠
          (repPair a b₁ b'.1 ++ repPair a b₂ (N + 1 - b'.1)).take (2 * N + 1) := by
        intro a' b' hab hEq
        let idx : ℕ := 2 * a'.1 + 1
        have hidx_lt : idx < 2 * N + 1 := by omega
        have hget := congr_arg (fun l => l[idx]?) hEq
        rw [List.getElem?_take_of_lt hidx_lt, List.getElem?_take_of_lt hidx_lt] at hget
        have hleft : (repPair a b₁ a'.1 ++ repPair a b₂ (N + 1 - a'.1))[idx]? =
            some (Sum.inr b₂) := by
          rw [List.getElem?_append_right (by rw [repPair_length]; omega)]
          rw [repPair_length]
          have : idx - 2 * a'.1 = 2 * 0 + 1 := by omega
          rw [this]
          exact repPair_getElem?_odd a b₂ (N + 1 - a'.1) 0 (by omega)
        have hright : (repPair a b₁ b'.1 ++ repPair a b₂ (N + 1 - b'.1))[idx]? =
            some (Sum.inr b₁) := by
          rw [List.getElem?_append_left (by rw [repPair_length]; omega)]
          exact repPair_getElem?_odd a b₁ b'.1 a'.1 hab
        rw [hleft, hright] at hget
        injection hget with h1
        injection h1 with h2
        exact hbne h2.symm
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hidx_ne i j hlt hsame
      · exact hidx_ne j i hgt hsame.symm
    · intro i
      let w₀ : List (A ⊕ B) := repPair a b₁ i.1 ++ repPair a b₂ (N + 1 - i.1)
      let f : ℕ → List (A ⊕ B) := fun m => w₀ ++ repPair a b₁ m
      refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
      · intro m₁ m₂ hm
        have hlen := congr_arg List.length hm
        simp only [f, List.length_append, repPair_length] at hlen
        omega
      · intro m
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [f, w₀, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · rcases repPair_mem a b₁ i.1 x hx with rfl | rfl
            · exact ha
            · exact hb₁
          · rcases repPair_mem a b₂ (N + 1 - i.1) x hx with rfl | rfl
            · exact ha
            · exact hb₂
          · rcases repPair_mem a b₁ m x hx with rfl | rfl
            · exact ha
            · exact hb₁
        · have hchain_w₀ : (repPair a b₂ (N + 1 - i.1) ++ repPair a b₁ m).IsChain
              (fun x y : A ⊕ B => match x, y with
                | Sum.inl _, Sum.inr _ => True
                | Sum.inr _, Sum.inl _ => True
                | _, _ => False) := isChain_append_repPair a b₂ b₁ (N + 1 - i.1) m
          have hcat : w₀ ++ repPair a b₁ m =
              repPair a b₁ i.1 ++ (repPair a b₂ (N + 1 - i.1) ++ repPair a b₁ m) := by
            simp [w₀, List.append_assoc]
          have hprep : ∀ (k : ℕ) (l : List (A ⊕ B)),
              l.IsChain (fun x y : A ⊕ B => match x, y with
                | Sum.inl _, Sum.inr _ => True
                | Sum.inr _, Sum.inl _ => True
                | _, _ => False) →
              (∀ x, l.head? = some x → ∃ g, x = Sum.inl g) →
              (repPair a b₁ k ++ l).IsChain (fun x y : A ⊕ B => match x, y with
                | Sum.inl _, Sum.inr _ => True
                | Sum.inr _, Sum.inl _ => True
                | _, _ => False) := by
            intro k l hl hhead
            induction k with
            | zero => simpa [repPair] using hl
            | succ k ihk =>
              cases k with
              | zero =>
                cases l with
                | nil => simp [repPair]
                | cons x xs =>
                  obtain ⟨g, rfl⟩ := hhead x rfl
                  simp only [repPair, List.nil_append, List.cons_append, List.isChain_cons_cons]
                  exact ⟨trivial, trivial, hl⟩
              | succ k' =>
                simp only [repPair, List.cons_append, List.isChain_cons_cons] at ihk ⊢
                exact ⟨trivial, trivial, ihk⟩
          dsimp only [f]
          rw [hcat]
          refine hprep i.1 _ hchain_w₀ ?_
          intro x hx
          cases hrem : N + 1 - i.1 with
          | zero => omega
          | succ r =>
            rw [hrem] at hx
            simp only [repPair, List.cons_append, List.head?_cons, Option.some.injEq] at hx
            exact ⟨a, hx.symm⟩
        · have hwalk : ∀ (base tail : List (A ⊕ B)), 2 * N + 1 < base.length →
              ∃ p : List (List (A ⊕ B)),
                p.head? = some base ∧ p.getLast? = some (base ++ tail) ∧
                p.IsChain adj ∧ ∀ u ∈ p, 2 * N + 1 < u.length := by
            intro base tail hbase
            induction tail generalizing base with
            | nil =>
              refine ⟨[base], rfl, by simp, by simp, ?_⟩
              intro u hu
              simp only [List.mem_singleton] at hu
              rwa [hu]
            | cons c cs ih =>
              have hbase' : 2 * N + 1 < (base ++ [c]).length := by simp; omega
              obtain ⟨q, hq_head, hq_last, hq_chain, hq_len⟩ := ih (base ++ [c]) hbase'
              have hq_ne : q ≠ [] := by
                intro h; rw [h] at hq_head; simp at hq_head
              cases q with
              | nil => exact absurd rfl hq_ne
              | cons q0 qs =>
                simp only [List.head?_cons, Option.some.injEq] at hq_head
                subst hq_head
                refine ⟨base :: (base ++ [c]) :: qs, rfl, ?_, ?_, ?_⟩
                · simpa [List.append_assoc] using hq_last
                · simp only [List.isChain_cons_cons]
                  refine ⟨Or.inr (Or.inl ?_), hq_chain⟩
                  simp [List.dropLast_append_of_ne_nil]
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact hbase
                  · exact hq_len u hu
          apply hwalk w₀ (repPair a b₁ m)
          simp only [w₀, List.length_append, repPair_length]
          omega
