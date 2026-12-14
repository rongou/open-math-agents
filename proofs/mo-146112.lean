import OMAStatements.S_mo_146112

/-
Crux (nested amplification).
For every monotone enumeration S of finite sets, every computable predicate R(s,m,u)
satisfying the following two conditions for every s,m,u, and every natural M:
  (1) if R(s,m,u) holds and the prefix of S_s below u never changes, then
      the universal halting computation with input m does not halt;
  (2) for every nonhalting m there are u and s₀ such that R(s,m,u) holds
      for every s ≥ s₀;
there exist a machine index e, a stage bound n, a finite set P of programs, and
a finite set T(p) of stages for every program p, with
  ∑ p ∈ P, 2^(-|p|) = 2^(-(e+5)),
  and for every p ∈ P, T(p) ⊆ {0,...,n-1} and |T(p)| = (M+1)·2^(e+5).
For every p ∈ P and every s ∈ T(p) there exists x < s+1 that enters S at s+1,
with p present in the universal domain by s+1 but absent from it at x.
Here S itself is required to be computable. Stages in T(p) must be distinct;
the same stage may be shared across programs.

A frame with target weight q at level i starts a child of weight
q · 2^(-(i+3+u)) in epoch u. The parent checks its oracle prefix when the
child returns. Acceptance reduces the remaining target by that child weight.
Rejection preserves the target and halves the allowance for future injuries.
In either case the parent spends exactly the child's weight. The allocation
cursor plus twice the total remaining credit is bounded by 4 times the root
target. After the parent fires its halting marker, every accepted child
acquires a new charge from a change beyond that child's return stage.
This adapts the construction in section 4 of Trivial Reals by Downey,
Hirschfeldt, Nies and Stephan to charges on the actual universal programs.
-/

open OMA.S_mo_146112
open scoped BigOperators
open Nat.Partrec (Code)

private def dyadic (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

private theorem dyadic_nonneg (n : ℕ) : 0 ≤ dyadic n := by
  unfold dyadic
  positivity

private theorem dyadic_succ (n : ℕ) : dyadic (n + 1) = dyadic n / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]

private theorem dyadic_cancel (n : ℕ) : (2 : ℚ)^n * dyadic n = 1 := by
  rw [dyadic, ← mul_pow]
  norm_num

private theorem dyadic_partial_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, dyadic (j + 1)) = 1 - dyadic n := by
  induction n with
  | zero => norm_num [dyadic]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dyadic_succ]
    ring

private theorem canceled_weight_bound {q : ℚ} (hq : 0 ≤ q) (i n : ℕ)
    (epochs : Finset ℕ) (h : epochs ⊆ Finset.range n) :
    (∑ u ∈ epochs, q * dyadic (i + 3 + u)) ≤ q * dyadic (i + 2) := by
  calc
    _ ≤ ∑ u ∈ Finset.range n, q * dyadic (i + 3 + u) :=
      Finset.sum_le_sum_of_subset_of_nonneg h
        (fun u _ _ => mul_nonneg hq (dyadic_nonneg _))
    _ = q * dyadic (i + 2) * (1 - dyadic n) := by
      rw [← dyadic_partial_sum n, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [show i + 3 + u = (i + 2) + (u + 1) by omega, dyadic, pow_add]
      unfold dyadic
      ring
    _ ≤ _ := by
      have := dyadic_nonneg n
      nlinarith [mul_nonneg (mul_nonneg hq (dyadic_nonneg (i + 2))) this]

private theorem level_weight_bound {W : ℕ → ℚ} (hW : ∀ i, 0 ≤ W i)
    (hstep : ∀ i, W (i + 1) ≤ W i * (1 + dyadic (i + 2))) (d : ℕ) :
    W d ≤ (2 - dyadic d) * W 0 := by
  induction d with
  | zero => norm_num [dyadic]
  | succ d ih =>
    have hδ : dyadic (d + 2) = dyadic d / 4 := by
      rw [show d + 2 = (d + 1) + 1 by omega, dyadic_succ, dyadic_succ]
      ring
    calc
      _ ≤ W d * (1 + dyadic (d + 2)) := hstep d
      _ ≤ (2 - dyadic d) * W 0 * (1 + dyadic (d + 2)) :=
        mul_le_mul_of_nonneg_right ih (by linarith [dyadic_nonneg (d + 2)])
      _ ≤ _ := by
        rw [hδ, dyadic_succ]
        nlinarith [mul_nonneg (hW 0) (sq_nonneg (dyadic d))]

private def scanEntry (code : Code) (s inputCode : ℕ) :
    Option (BinaryString × BinaryString) := do
  let input ← Encodable.decode (α := BinaryString) inputCode
  let outputCode ← Code.evaln s code inputCode
  if outputCode < s then
    let output ← Encodable.decode (α := BinaryString) outputCode
    pure (input, output)
  else none

private def scanStep (code : Code) (s : ℕ) (graph : List (BinaryString × BinaryString))
    (inputCode : ℕ) : List (BinaryString × BinaryString) :=
  match scanEntry code s inputCode with
  | none => graph
  | some (input, output) =>
    if graph.any (fun pair => pair.1.isPrefixOf input || input.isPrefixOf pair.1) then
      graph
    else (input, output) :: graph

private theorem graph_succ (code : Code) (s : ℕ) :
    prefixFreeGraphAt code (s + 1) =
    (List.range (s + 1)).foldl (scanStep code (s + 1)) (prefixFreeGraphAt code s) := rfl

private theorem mem_scanStep {c s g a} (n : ℕ) (h : a ∈ g) :
    a ∈ scanStep c s g n := by
  unfold scanStep
  split
  · exact h
  · split
    · exact h
    · exact List.mem_cons_of_mem _ h

private theorem mem_scanFold {c s g a} (L : List ℕ) (h : a ∈ g) :
    a ∈ L.foldl (scanStep c s) g := by
  induction L generalizing g with
  | nil => exact h
  | cons n L ih => exact ih (mem_scanStep n h)

private theorem graph_monotone (c : Code) {s t : ℕ} (h : s ≤ t) :
    prefixFreeGraphAt c s ⊆ prefixFreeGraphAt c t := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro a ha
    rw [graph_succ]
    exact mem_scanFold _ (ih ha)

private def compiler (e : ℕ) (p : BinaryString) : BinaryString :=
  (List.replicate e false ++ [true]) ++ p

private theorem compiler_injective {e f : ℕ} {p q : BinaryString}
    (h : compiler e p = compiler f q) : e = f ∧ p = q := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => exact ⟨rfl, by simpa [compiler] using h⟩
    | succ f => simp [compiler, List.replicate_succ] at h
  | succ e ih =>
    cases f with
    | zero => simp [compiler, List.replicate_succ] at h
    | succ f =>
      have h' : compiler e p = compiler f q := by
        simpa [compiler, List.replicate_succ] using h
      obtain ⟨hef, hpq⟩ := ih h'
      exact ⟨congrArg Nat.succ hef, hpq⟩

private theorem mem_domain_iff {s : ℕ} {p : BinaryString} :
    p ∈ universalDomainAt s ↔
      ∃ e < s, ∃ a, a ∈ prefixFreeGraphAt (Denumerable.ofNat Code e) s ∧
        p = compiler e a.1 := by
  simp only [universalDomainAt, universalGraphAt, List.mem_map, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ⟨_, ⟨e, he, a, ha, rfl⟩, rfl⟩
    exact ⟨e, he, a, ha, rfl⟩
  · rintro ⟨e, he, a, ha, rfl⟩
    exact ⟨(compiler e a.1, a.2), ⟨e, he, a, ha, rfl⟩, rfl⟩

private theorem domain_mono {s t : ℕ} (h : s ≤ t) :
    (universalDomainAt s).toFinset ⊆ (universalDomainAt t).toFinset := by
  intro p hp
  simp only [List.mem_toFinset, mem_domain_iff] at hp ⊢
  obtain ⟨e, he, a, ha, rfl⟩ := hp
  exact ⟨e, he.trans_le h, a, graph_monotone _ h ha, rfl⟩

private def canonical (c : Code) : Prop :=
  ∀ i j, j ∈ Code.eval c i → ∃ p q : BinaryString,
    i = Encodable.encode p ∧ j = Encodable.encode q

private def domainPrefixFree (c : Code) : Prop :=
  ∀ p q : BinaryString, (Code.eval c (Encodable.encode p)).Dom →
    (Code.eval c (Encodable.encode q)).Dom → p <+: q → p = q

private def entryAt (c : Code) (s : ℕ) (a : BinaryString × BinaryString) : Prop :=
  Encodable.encode a.2 ∈ Code.evaln s c (Encodable.encode a.1) ∧ Encodable.encode a.2 < s

private theorem scanEntry_entryAt {c : Code} (hc : canonical c) {s i a}
    (h : scanEntry c s i = some a) : entryAt c s a := by
  change (Encodable.decode (α := BinaryString) i).bind _ = some a at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hjs =>
    obtain ⟨q, hq, ha⟩ := Option.bind_eq_some_iff.mp h
    change some (p,q) = some a at ha
    obtain rfl := Option.some.inj ha
    obtain ⟨p', q', hi, hj'⟩ := hc i j (Code.evaln_sound (show j ∈ _ from hj))
    have hp' : p' = p := by simpa [hi, Encodable.encodek] using hp
    have hq' : q' = q := by simpa [hj', Encodable.encodek] using hq
    subst p'
    subst q'
    exact ⟨by simpa [hi, hj'] using hj, hj' ▸ hjs⟩
  next => contradiction

private theorem scanStep_entryAt {c : Code} (hc : canonical c) {s g}
    (hg : ∀ a ∈ g, entryAt c s a) (i : ℕ) :
    ∀ a ∈ scanStep c s g i, entryAt c s a := by
  intro a ha
  unfold scanStep at ha
  split at ha
  next => exact hg a ha
  next he =>
    split at ha
    next => exact hg a ha
    next =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact scanEntry_entryAt hc he
      · exact hg a ha

private theorem scanFold_entryAt {c : Code} (hc : canonical c) {s g}
    (hg : ∀ a ∈ g, entryAt c s a) (L : List ℕ) :
    ∀ a ∈ L.foldl (scanStep c s) g, entryAt c s a := by
  induction L generalizing g with
  | nil => exact hg
  | cons i L ih => exact ih (scanStep_entryAt hc hg i)

private theorem graph_entryAt {c : Code} (hc : canonical c) (s : ℕ) :
    ∀ a ∈ prefixFreeGraphAt c s, entryAt c s a := by
  induction s with
  | zero => simp [prefixFreeGraphAt]
  | succ s ih =>
    rw [graph_succ]
    refine scanFold_entryAt hc (fun a ha => ?_) _
    obtain ⟨he, hb⟩ := ih a ha
    exact ⟨Code.evaln_mono (Nat.le_succ s) he, hb.trans (Nat.lt_succ_self s)⟩

private theorem dom_visible_input {c : Code} {s} {a : BinaryString × BinaryString}
    (h : entryAt c s a) : (Code.eval c (Encodable.encode a.1)).Dom :=
  Part.dom_iff_mem.mpr ⟨_, Code.evaln_sound h.1⟩

private theorem scanStep_contains_program {c : Code} {s g i p q}
    (hc : canonical c) (hf : domainPrefixFree c)
    (hg : ∀ a ∈ g, entryAt c s a) (he : scanEntry c s i = some (p, q)) :
    ∃ q', (p, q') ∈ scanStep c s g i := by
  unfold scanStep
  simp only [he]
  split
  next h =>
    obtain ⟨a, ha, hab⟩ := List.any_eq_true.mp h
    have hd1 := dom_visible_input (scanEntry_entryAt hc he)
    have hd2 := dom_visible_input (hg a ha)
    have e : p = a.1 := by
      rcases Bool.or_eq_true_iff.mp hab with hs | hs
      · exact (hf a.1 p hd2 hd1 (List.isPrefixOf_iff_prefix.mp hs)).symm
      · exact hf p a.1 hd1 hd2 (List.isPrefixOf_iff_prefix.mp hs)
    exact ⟨a.2, by rwa [e]⟩
  next => exact ⟨q, List.mem_cons_self⟩

private theorem scanFold_contains_program {c : Code} {s g i p q}
    (hc : canonical c) (hf : domainPrefixFree c)
    (hg : ∀ a ∈ g, entryAt c s a) (he : scanEntry c s i = some (p, q))
    {L : List ℕ} (hi : i ∈ L) :
    ∃ q', (p, q') ∈ L.foldl (scanStep c s) g := by
  induction L generalizing g with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨q', hq'⟩ := scanStep_contains_program hc hf hg he
      exact ⟨q', mem_scanFold L hq'⟩
    · exact ih (scanStep_entryAt hc hg j) hi

private theorem compiled_visible {e s : ℕ} {p q : BinaryString}
    (he : e < s) (hc : canonical (Denumerable.ofNat Code e))
    (hf : domainPrefixFree (Denumerable.ofNat Code e))
    (h : entryAt (Denumerable.ofNat Code e) s (p,q)) :
    compiler e p ∈ universalDomainAt s := by
  cases s with
  | zero => omega
  | succ s =>
    have hi := Code.evaln_bound h.1
    have hs : scanEntry (Denumerable.ofNat Code e) (s + 1) (Encodable.encode p) =
        some (p,q) := by
      have ho : Code.evaln (s + 1) (Denumerable.ofNat Code e) (Encodable.encode p) =
          some (Encodable.encode q) := h.1
      have hb : Encodable.encode q < s + 1 := h.2
      simp [scanEntry, Encodable.encodek, ho, Nat.lt_succ_iff.mp hb]
    have hg (a) (ha : a ∈ prefixFreeGraphAt (Denumerable.ofNat Code e) s) :
        entryAt (Denumerable.ofNat Code e) (s+1) a :=
      graph_entryAt hc (s+1) a (graph_monotone _ (Nat.le_succ _) ha)
    obtain ⟨q', hq'⟩ := scanFold_contains_program hc hf hg hs (List.mem_range.mpr hi)
    exact mem_domain_iff.mpr ⟨e, he, (p,q'), (graph_succ _ _).symm ▸ hq', rfl⟩

private theorem compiled_absent {e s : ℕ} {p q : BinaryString}
    (hc : canonical (Denumerable.ofNat Code e))
    (hr : Encodable.encode q ∈ Code.eval (Denumerable.ofNat Code e) (Encodable.encode p))
    (hb : s ≤ Encodable.encode q) :
    compiler e p ∉ universalDomainAt s := by
  rintro hh
  obtain ⟨f, hf, a, ha, he⟩ := mem_domain_iff.mp hh
  obtain ⟨rfl, hp⟩ := compiler_injective he
  obtain ⟨hr', hlt⟩ := graph_entryAt hc s a ha
  rw [← hp] at hr'
  have hq := Part.mem_unique hr (Code.evaln_sound hr')
  omega

private theorem encode_length_le (p : BinaryString) : p.length ≤ Encodable.encode p := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons b p ih =>
    rw [Encodable.encode_list_cons, List.length_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

private def receipt (stages : ℕ → List ℕ) (p : BinaryString) (s : ℕ) : Prop :=
  ∃ x < s + 1, x ∈ stages (s + 1) ∧ x ∉ stages s ∧
    p ∈ universalDomainAt (s + 1) ∧ p ∉ universalDomainAt x

private theorem stage_ge_receipts (stages : ℕ → List ℕ) (s : ℕ)
    (P : Finset BinaryString) (hP : ∀ p ∈ P, receipt stages p s) :
    (∑ p ∈ P, dyadic p.length) ≤ stageCost universalDomainAt stages s := by
  classical
  let C := (Finset.range (s + 1)).filter (fun x => x ∈ stages (s + 1) ∧ x ∉ stages s)
  have hc (x : ℕ) : x ∈ C ↔ x < s + 1 ∧ x ∈ stages (s + 1) ∧ x ∉ stages s := by
    simp [C]
  change _ ≤ if h : C.Nonempty then omegaCost universalDomainAt (C.min' h) (s + 1) else 0
  split
  next h =>
    have hmin : C.min' h < s + 1 := (hc _).mp (C.min'_mem h) |>.1
    rw [omegaCost, if_pos hmin]
    have hsub := domain_mono hmin.le
    let D := (universalDomainAt (s + 1)).toFinset
    let E := (universalDomainAt (C.min' h)).toFinset
    have hs : P ⊆ D \ E := by
      intro p hp
      obtain ⟨x, hxs, hnew, hold, hdom, hnot⟩ := hP p hp
      have hx : x ∈ C := (hc _).mpr ⟨hxs, hnew, hold⟩
      have hd := domain_mono (C.min'_le x hx)
      simp only [Finset.mem_sdiff, D, E, List.mem_toFinset]
      exact ⟨hdom, fun hmem => hnot (List.mem_toFinset.mp (hd (List.mem_toFinset.mpr hmem)))⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun p _ _ => dyadic_nonneg p.length)
    have hsplit := Finset.sum_sdiff (f := fun p : BinaryString => dyadic p.length) hsub
    change _ ≤ (∑ p ∈ D, dyadic p.length) - ∑ p ∈ E, dyadic p.length
    exact hsum.trans_eq (eq_sub_of_add_eq hsplit)
  next h =>
    have hz : P = ∅ := by
      refine Finset.not_nonempty_iff_eq_empty.mp ?_
      rintro ⟨p, hp⟩
      obtain ⟨x, hxs, hnew, hold, _, _⟩ := hP p hp
      exact h ⟨x, (hc _).mpr ⟨hxs, hnew, hold⟩⟩
    simp [hz]

private theorem sum_ge_receipts (stages : ℕ → List ℕ) (n : ℕ)
    (P : Finset BinaryString) (T : BinaryString → Finset ℕ)
    (hl : ∀ p ∈ P, T p ⊆ Finset.range n)
    (hrec : ∀ p ∈ P, ∀ s ∈ T p, receipt stages p s) :
    (∑ p ∈ P, ((T p).card : ℚ) * dyadic p.length) ≤
      ∑ s ∈ Finset.range n, stageCost universalDomainAt stages s := by
  classical
  calc
    _ = ∑ p ∈ P, ∑ s ∈ T p, dyadic p.length := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p ∈ P, ∑ s ∈ Finset.range n, if s ∈ T p then dyadic p.length else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun hs => ⟨hl p hp hs, hs⟩, And.right⟩
    _ = ∑ s ∈ Finset.range n, ∑ p ∈ P, if s ∈ T p then dyadic p.length else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      rw [← Finset.sum_filter]
      exact stage_ge_receipts stages s _ (fun p hp => hrec p
        (Finset.mem_filter.mp hp).1 s (Finset.mem_filter.mp hp).2)

private def Matches (o : ℕ →. ℕ) (L : List ℕ) : Prop :=
  ∀ i v, L[i]? = some v → v ∈ o i

private def Approximates {α : Type} (o : ℕ →. ℕ) (F : List ℕ → Part α)
    (v : Part α) : Prop :=
  (∀ L, Matches o L → ∀ x ∈ F L, x ∈ v) ∧
  (∀ x ∈ v, ∃ u, ∀ L, Matches o L → u ≤ L.length → x ∈ F L)

private theorem approx_const {α : Type} (o : ℕ →. ℕ) (z : Part α) :
    Approximates o (fun _ => z) z :=
  ⟨fun _ _ _ h => h, fun _ h => ⟨0, fun _ _ _ => h⟩⟩

private theorem approx_bind {α β : Type} {o : ℕ →. ℕ}
    {F : List ℕ → Part α} {G : List ℕ → α → Part β} {z : Part α} {g : α → Part β}
    (hf : Approximates o F z) (hg : ∀ x, Approximates o (fun L => G L x) (g x)) :
    Approximates o (fun L => (F L).bind (G L)) (z.bind g) := by
  refine ⟨?_, ?_⟩
  · intro L hL y hy
    obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind (hf.1 L hL x hx) ((hg x).1 L hL y hy)
  · intro y hy
    obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨u, hu⟩ := hf.2 x hx
    obtain ⟨v, hv⟩ := (hg x).2 y hy
    exact ⟨max u v, fun L hL hn =>
      Part.mem_bind (hu L hL ((le_max_left _ _).trans hn))
        (hv L hL ((le_max_right _ _).trans hn))⟩

private theorem approx_map {α β : Type} {o : ℕ →. ℕ}
    {F : List ℕ → Part α} {z : Part α} (hf : Approximates o F z) (g : α → β) :
    Approximates o (fun L => (F L).map g) (z.map g) := by
  simpa only [Part.bind_some_eq_map] using
    (approx_bind (G := fun _ x => Part.some (g x)) hf
      (fun x => approx_const o (Part.some (g x))))

private theorem approx_lookup (o : ℕ →. ℕ) (n : ℕ) :
    Approximates o (fun L => (L[n]? : Part ℕ)) (o n) := by
  constructor
  · intro L hL v hv
    exact hL n v (by simpa using hv)
  · intro v hv
    refine ⟨n + 1, fun L hL hk => ?_⟩
    have hn : n < L.length := by omega
    have he : L[n]? = some L[n] := List.getElem?_eq_getElem hn
    have hv' : L[n] = v := Part.mem_unique (hL n _ he) hv
    simp [he, hv']

private theorem approx_rfind {o : ℕ →. ℕ} {F : List ℕ → ℕ →. Bool} {p : ℕ →. Bool}
    (h : ∀ i, Approximates o (fun L => F L i) (p i)) :
    Approximates o (fun L => Nat.rfind (F L)) (Nat.rfind p) := by
  constructor
  · intro L hL n hn
    refine Nat.mem_rfind.mpr ⟨(h n).1 L hL _ (Nat.rfind_spec hn), ?_⟩
    exact fun {i} hi => (h i).1 L hL _ (Nat.rfind_min hn hi)
  · intro n hn
    have hp (i : ℕ) : i < n + 1 →
        ∃ u, ∀ L, Matches o L → u ≤ L.length → (decide (i = n)) ∈ F L i := by
      intro hi
      apply (h i).2
      by_cases e : i = n
      · subst i
        simpa using Nat.rfind_spec hn
      · simpa [e] using Nat.rfind_min hn (show i < n by omega)
    choose! u hu using hp
    let k := (Finset.range (n + 1)).sup u
    have hb (i : ℕ) (hi : i < n + 1) : u i ≤ k :=
      Finset.le_sup (f := u) (Finset.mem_range.mpr hi)
    refine ⟨k, fun L hL hk => Nat.mem_rfind.mpr ⟨?_, ?_⟩⟩
    · simpa using hu n (by omega) L hL ((hb n (by omega)).trans hk)
    · intro i hi
      have hne : i ≠ n := by omega
      simpa [hne] using hu i (by omega) L hL ((hb i (by omega)).trans hk)

private abbrev Input := List ℕ × ℕ

set_option maxHeartbeats 400000 in
private theorem pair_partrec {F G : List ℕ → ℕ →. ℕ}
    (hF : Partrec₂ F) (hG : Partrec₂ G) :
    Partrec₂ (fun L n => (F L n).bind (fun a => (G L n).map (Nat.pair a))) := by
  change Partrec (fun z : Input => (F z.1 z.2).bind (fun a => (G z.1 z.2).map (Nat.pair a)))
  apply Partrec.bind hF
  change Partrec (fun z : Input × ℕ => (G z.1.1 z.1.2).map (Nat.pair z.2))
  have hg : Partrec (fun z : Input × ℕ => G z.1.1 z.1.2) := Partrec.comp hG Computable.fst
  apply Partrec.map hg
  change Computable (fun z : (Input × ℕ) × ℕ => Nat.pair z.1.2 z.2)
  exact (Primrec₂.natPair.to_comp : Computable₂ Nat.pair).comp
    (Computable.snd.comp Computable.fst) Computable.snd

private theorem comp_partrec {F G : List ℕ → ℕ →. ℕ}
    (hF : Partrec₂ F) (hG : Partrec₂ G) :
    Partrec₂ (fun L n => (G L n).bind (F L)) := by
  change Partrec (fun z : Input => (G z.1 z.2).bind (F z.1))
  apply Partrec.bind hG
  change Partrec (fun z : Input × ℕ => F z.1.1 z.2)
  exact hF.comp (Computable.fst.comp Computable.fst) Computable.snd

private def precStep (G : List ℕ → ℕ →. ℕ) (z : Input) (k : ℕ × ℕ) : Part ℕ :=
  G z.1 (Nat.pair z.2.unpair.1 (Nat.pair k.1 k.2))

private abbrev PrecInput := Input × (ℕ × ℕ)

private theorem prec_arg_primrec :
    Primrec (fun z : PrecInput => (z.1.1, Nat.pair z.1.2.unpair.1 (Nat.pair z.2.1 z.2.2))) := by
  let getArg : PrecInput → ℕ := fun z => z.1.2.unpair.1
  let getPair : PrecInput → ℕ := fun z => Nat.pair z.2.1 z.2.2
  have hf : Primrec getArg :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have ht : Primrec getPair :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun z => Nat.pair (getArg z) (getPair z)) := Primrec₂.natPair.comp hf ht
  exact (Primrec.fst.comp Primrec.fst).pair hn

private theorem prec_step_partrec {G : List ℕ → ℕ →. ℕ} (hG : Partrec₂ G) :
    Partrec₂ (precStep G) := by
  change Partrec (fun z : PrecInput => G z.1.1 (Nat.pair z.1.2.unpair.1 (Nat.pair z.2.1 z.2.2)))
  exact Partrec.comp (f := fun z : Input => G z.1 z.2) hG prec_arg_primrec.to_comp

private def precValue (F G : List ℕ → ℕ →. ℕ) (z : Input) : Part ℕ :=
  Nat.rec (F z.1 z.2.unpair.1) (fun y ih => ih.bind (fun i => precStep G z (y,i))) z.2.unpair.2

private theorem prec_value_partrec {F G : List ℕ → ℕ →. ℕ}
    (hF : Partrec₂ F) (hG : Partrec₂ G) : Partrec (precValue F G) := by
  have hf : Computable (fun z : Input => z.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hg : Computable (fun z : Input => z.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hbase : Partrec (fun z : Input => F z.1 z.2.unpair.1) := hF.comp Computable.fst hf
  unfold precValue
  exact Partrec.nat_rec hg hbase (prec_step_partrec hG)

private theorem prec_partrec {F G : List ℕ → ℕ →. ℕ}
    (hF : Partrec₂ F) (hG : Partrec₂ G) :
    Partrec₂ (fun (L : List ℕ) (p : ℕ) => p.unpair.2.rec (F L p.unpair.1)
      (fun y ih => ih.bind (fun i => G L (Nat.pair p.unpair.1 (Nat.pair y i))))) := by
  change Partrec (precValue F G)
  exact prec_value_partrec hF hG

private theorem rfind_partrec {F : List ℕ → ℕ →. ℕ} (hF : Partrec₂ F) :
    Partrec₂ (fun L n => Nat.rfind (fun i => (F L (Nat.pair n i)).map (fun m => decide (m = 0)))) := by
  change Partrec (fun z : Input => Nat.rfind (fun i => (F z.1 (Nat.pair z.2 i)).map (fun m => decide (m = 0))))
  apply Partrec.rfind
  change Partrec (fun z : Input × ℕ => (F z.1.1 (Nat.pair z.1.2 z.2)).map (fun m => decide (m = 0)))
  have hpair : Computable (fun z : Input × ℕ => Nat.pair z.1.2 z.2) :=
    (Primrec₂.natPair.to_comp : Computable₂ Nat.pair).comp
      (Computable.snd.comp Computable.fst) Computable.snd
  have hf : Partrec (fun z : Input × ℕ => F z.1.1 (Nat.pair z.1.2 z.2)) :=
    hF.comp (Computable.fst.comp Computable.fst) hpair
  have hzero : Computable (fun m : ℕ => decide (m = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp
  exact hf.map (hzero.comp Computable.snd).to₂

private theorem compile_oracle {o f : ℕ →. ℕ} (h : Nat.RecursiveIn {o} f) :
    ∃ F : List ℕ → ℕ →. ℕ, Partrec₂ F ∧ ∀ n, Approximates o (fun L => F L n) (f n) := by
  induction h with
  | zero =>
    exact ⟨fun _ _ => Part.some 0, (Computable.const 0).partrec, fun _ => approx_const _ _⟩
  | succ =>
    exact ⟨fun _ n => Part.some (n + 1), (Computable.succ.comp Computable.snd).partrec,
      fun _ => approx_const _ _⟩
  | left =>
    exact ⟨fun _ n => Part.some n.unpair.1,
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)).partrec,
      fun _ => approx_const _ _⟩
  | right =>
    exact ⟨fun _ n => Part.some n.unpair.2,
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)).partrec,
      fun _ => approx_const _ _⟩
  | oracle g hg =>
    rw [Set.mem_singleton_iff] at hg
    subst g
    exact ⟨fun L n => (L[n]? : Part ℕ), Computable.list_getElem?.ofOption, approx_lookup _⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨F, hF, hfa⟩ := ihf
    obtain ⟨G, hG, hga⟩ := ihg
    refine ⟨_, pair_partrec hF hG, ?_⟩
    intro n
    exact approx_bind (hfa n) (fun x => approx_map (hga n) (Nat.pair x))
  | @comp f g _ _ ihf ihg =>
    obtain ⟨F, hF, hfa⟩ := ihf
    obtain ⟨G, hG, hga⟩ := ihg
    exact ⟨_, comp_partrec hF hG, fun n => approx_bind (hga n) hfa⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨F, hF, hfa⟩ := ihf
    obtain ⟨G, hG, hga⟩ := ihg
    refine ⟨_, prec_partrec hF hG, ?_⟩
    intro p
    generalize hp : p.unpair = an
    rcases an with ⟨a, n⟩
    simp only [hp]
    clear hp p
    induction n with
    | zero => exact hfa a
    | succ y ih => exact approx_bind ih (fun i => hga _)
  | @rfind f _ ih =>
    obtain ⟨F, hF, hfa⟩ := ih
    refine ⟨_, rfind_partrec hF, ?_⟩
    intro n
    exact approx_rfind (fun i => approx_map (hfa (Nat.pair n i)) (fun m => decide (m = 0)))

private def halts (m : ℕ) : Prop :=
  (Code.eval (Denumerable.ofNat Code m.unpair.1) m.unpair.2).Dom

private theorem halts_re : REPred halts := by
  have hcode : Computable (fun m : ℕ => Denumerable.ofNat Code m.unpair.1) :=
    (Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair)
  have hinput : Computable (fun m : ℕ => m.unpair.2) :=
    Computable.snd.comp Computable.unpair
  exact (Code.eval_part.comp hcode hinput).dom_re

private def oracleWord (S : ℕ → List ℕ) (s u : ℕ) : List ℕ :=
  (List.range u).map (fun x => if x ∈ S s then 1 else 0)

private theorem primrec_mem_nat_list : PrimrecRel (fun (L : List ℕ) x => x ∈ L) :=
  (Primrec.eq.exists_mem_list : PrimrecRel
    (fun (L : List ℕ) (x : ℕ) => ∃ y ∈ L, y = x)).of_eq (by simp)

private theorem oracleWord_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable₂ (oracleWord S) := by
  let f (y : List ℕ × ℕ) := (List.range y.2).map (fun x => if x ∈ y.1 then 1 else 0)
  have hf : Primrec f :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (Primrec.ite (primrec_mem_nat_list.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 1) (Primrec.const 0)).to₂
  exact hf.to_comp.comp ((hS.comp Computable.fst).pair Computable.snd)

private theorem enum_stable {S : ℕ → List ℕ} {A : Set ℕ} (hS : IsEnumeration S A) (u : ℕ) :
    ∃ t₀, ∀ s ≥ t₀, ∀ x < u, x ∈ S s ↔ x ∈ A := by
  classical
  have hex (x : ℕ) : ∃ n, x ∈ A → x ∈ S n := by
    by_cases h : x ∈ A
    · obtain ⟨s, hs⟩ := (hS.2.2 x).mp h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun k => False.elim (h k)⟩
  choose f hf using hex
  refine ⟨(Finset.range u).sup f, fun s hs x hx => ⟨?_, ?_⟩⟩
  · exact fun h => (hS.2.2 x).mpr ⟨s, h⟩
  · intro h
    have hfs : f x ≤ s := (Finset.le_sup (f := f) (Finset.mem_range.mpr hx)).trans hs
    exact List.mem_toFinset.mp (hS.2.1 hfs (List.mem_toFinset.mpr (hf x h)))

private theorem oracleWord_length (S : ℕ → List ℕ) (s u : ℕ) :
    (oracleWord S s u).length = u := by simp [oracleWord]

private theorem oracleWord_matches {A : Set ℕ} {S : ℕ → List ℕ} {s u : ℕ}
    (h : ∀ x < u, x ∈ S s ↔ x ∈ A) :
    Matches (characteristic A) (oracleWord S s u) := by
  intro i v hv
  have hi : i < (oracleWord S s u).length := by
    exact List.getElem?_eq_some_iff.mp hv |>.1
  have hi' : i < u := by simpa [oracleWord_length] using hi
  have hvi : v = (if i ∈ S s then 1 else 0) := by
    rw [List.getElem?_eq_getElem hi] at hv
    simpa [oracleWord, eq_comm] using hv
  by_cases ha : i ∈ A
  · have hs := (h i hi').mpr ha
    simp [hvi, hs, characteristic, ha]
  · have hs := mt (h i hi').mp ha
    simp [hvi, hs, characteristic, ha]

private theorem oracleWord_stationary {S : ℕ → List ℕ} {A : Set ℕ} (hS : IsEnumeration S A)
    {s u : ℕ} (h : ∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) :
    Matches (characteristic A) (oracleWord S s u) := by
  obtain ⟨t₀, ht₀⟩ := enum_stable hS u
  apply oracleWord_matches
  intro x hx
  exact (h (max s t₀) (le_max_left _ _) x hx).symm.trans
    (ht₀ (max s t₀) (le_max_right _ _) x hx)

private theorem oracleWord_eq_of_stable {S : ℕ → List ℕ} {s t u : ℕ}
    (h : ∀ x < u, x ∈ S s ↔ x ∈ S t) :
    oracleWord S s u = oracleWord S t u := by
  unfold oracleWord
  apply List.map_congr_left
  intro x hx
  simp [h x (List.mem_range.mp hx)]

set_option maxHeartbeats 400000 in
private theorem bounded_oracle_queries (A : Set ℕ) (hA : TuringComplete A)
    (S : ℕ → List ℕ) (hS : IsEnumeration S A) :
    ∃ R : ℕ → ℕ → ℕ → Bool,
      Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2) ∧
      (∀ s m u, R s m u = true →
        (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m) ∧
      (∀ m, ¬ halts m → ∃ u s₀, ∀ s ≥ s₀, R s m u = true) := by
  classical
  have red := hA {m | halts m} halts_re
  obtain ⟨F, hf, hF⟩ := compile_oracle (RecursiveIn.iff_nat.mp red)
  change Nat.Partrec (fun n => (Encodable.decode (α := Input) n : Part Input).bind
    (fun a => (F a.1 a.2).map Encodable.encode)) at hf
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  have hce (L : List ℕ) (m : ℕ) :
      Code.eval c (Encodable.encode (L,m)) = F L m := by
    rw [hc]
    simp [Partrec₂, Partrec, Part.map_id']
  let R (s m u : ℕ) := decide (Code.evaln s c (Encodable.encode (oracleWord S s u, m)) = some 0)
  have hcomp : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2) := by
    let word : (ℕ × ℕ × ℕ) → List ℕ := fun z => oracleWord S z.1 z.2.2
    have hw : Computable word := (oracleWord_computable hS.1).comp
      Computable.fst (Computable.snd.comp Computable.snd)
    have harg : Computable (fun z : ℕ × ℕ × ℕ =>
        ((z.1, c), Encodable.encode (word z, z.2.1))) :=
      (Computable.fst.pair (Computable.const c)).pair
        (Primrec.encode.to_comp.comp (hw.pair (Computable.fst.comp Computable.snd)))
    have hp : Computable₂ (fun a b : Option ℕ => decide (a = b)) := Primrec.eq.decide.to_comp
    have hrun : Computable (fun z : ℕ × ℕ × ℕ =>
        Code.evaln z.1 c (Encodable.encode (word z, z.2.1))) :=
      Code.primrec_evaln.to_comp.comp harg
    exact (hp.comp hrun (Computable.const (some (0 : ℕ)))).of_eq (fun _ => rfl)
  refine ⟨R, hcomp, ?_, ?_⟩
  · intro s m u h hs
    have hstep : (0 : ℕ) ∈ Code.evaln s c (Encodable.encode (oracleWord S s u, m)) := by
      exact of_decide_eq_true h
    have hv := Code.evaln_sound hstep
    rw [hce] at hv
    have hv' : (0 : ℕ) ∈ characteristic {m | halts m} m :=
      (hF m).1 (oracleWord S s u) (oracleWord_stationary hS hs) 0 hv
    simpa [characteristic] using hv'
  · intro m hm
    have hz : (0 : ℕ) ∈ characteristic {m | halts m} m := by
      simp [characteristic, hm]
    obtain ⟨u, hu⟩ := (hF m).2 0 hz
    obtain ⟨t, ht⟩ := enum_stable hS u
    have hmem : (0 : ℕ) ∈ Code.eval c (Encodable.encode (oracleWord S t u, m)) := by
      rw [hce]
      exact hu _ (oracleWord_matches (ht t le_rfl)) (by simp [oracleWord_length])
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hmem
    refine ⟨u, max t k, fun s hs => ?_⟩
    have he : oracleWord S s u = oracleWord S t u :=
      oracleWord_eq_of_stable (fun x hx => (ht s ((le_max_left _ _).trans hs) x hx).trans
        (ht t le_rfl x hx).symm)
    have hv := Code.evaln_mono ((le_max_right _ _).trans hs) hk
    change decide (Code.evaln s c (Encodable.encode (oracleWord S s u, m)) = some 0) = true
    rw [he]
    exact decide_eq_true hv

private def eventResult
    (log : Code → ℕ → Option (BinaryString × BinaryString))
    (c : Code) (i s : ℕ) : Option ℕ :=
  match log c s with
  | none => none
  | some a => if Encodable.encode a.1 = i then some (Encodable.encode a.2) else none

private theorem eventResult_eq_some
    (log : Code → ℕ → Option (BinaryString × BinaryString)) (c : Code) (i s j : ℕ) :
    eventResult log c i s = some j ↔
      ∃ p q, log c s = some (p, q) ∧ Encodable.encode p = i ∧ Encodable.encode q = j := by
  unfold eventResult
  cases h : log c s with
  | none => simp
  | some a =>
    rcases a with ⟨p, q⟩
    by_cases he : Encodable.encode p = i <;> simp [he]

private theorem event_fixed_point
    (log : Code → ℕ → Option (BinaryString × BinaryString))
    (hlog : Computable₂ log) :
    ∃ c : Code, ∀ i, Code.eval c i = Nat.rfindOpt (eventResult log c i) := by
  let I := Code × ℕ
  let J := I × ℕ
  let K := J × (BinaryString × BinaryString)
  have hl : Computable (fun z : J => log z.1.1 z.2) :=
    hlog.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hprogram : Computable (fun z : K => Encodable.encode z.2.1) :=
    Primrec.encode.to_comp.comp (Computable.fst.comp Computable.snd)
  have houtput : Computable (fun z : K => some (Encodable.encode z.2.2)) :=
    Computable.option_some_iff.mpr
      (Primrec.encode.to_comp.comp (Computable.snd.comp Computable.snd))
  have hi : Computable (fun z : K => z.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hcheck : Computable (fun z : K => if Encodable.encode z.2.1 = z.1.1.2 then
      some (Encodable.encode z.2.2) else none) := by
    refine (Computable.cond (Primrec.beq.to_comp.comp hprogram hi) houtput
      (Computable.const none)).of_eq ?_
    intro z
    by_cases h : Encodable.encode z.2.1 = z.1.1.2
    · simp [h]
    · have hh : (Encodable.encode z.2.1 == z.1.1.2) = false := by simpa using h
      simp [h, hh]
  have hstep : Computable₂ (fun (z : I) s => eventResult log z.1 z.2 s) :=
    (Computable.option_casesOn hl (Computable.const none) hcheck.to₂).of_eq (fun z => by
      cases h : log z.1.1 z.2 <;> simp [eventResult, h])
  have hf := (Partrec.rfindOpt hstep).to₂
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hf
  exact ⟨c, fun i => congrFun hc i⟩

private theorem event_eval_iff
    {log : Code → ℕ → Option (BinaryString × BinaryString)} {c : Code}
    (hc : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult log c i))
    (hunique : ∀ s t p q r, log c s = some (p,q) → log c t = some (p,r) → q = r)
    (i j : ℕ) :
    j ∈ Code.eval c i ↔ ∃ s p q, log c s = some (p,q) ∧
      Encodable.encode p = i ∧ Encodable.encode q = j := by
  rw [hc i]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec h
    exact ⟨s, (eventResult_eq_some log c i s j).mp hs⟩
  · rintro ⟨s, p, q, hs, hi, hj⟩
    have hd := Nat.rfindOpt_dom.mpr
      ⟨s, j, (eventResult_eq_some log c i s j).mpr ⟨p, q, hs, hi, hj⟩⟩
    obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec ha
    obtain ⟨p', q', ht, hi', hj'⟩ := (eventResult_eq_some log c i t a).mp ht
    have hp : p' = p := Encodable.encode_injective (hi'.trans hi.symm)
    subst p'
    have hq := hunique s t p q q' hs ht
    exact (hj'.symm.trans (congrArg Encodable.encode hq.symm) |>.trans hj) ▸ ha

private def marker (m : ℕ) : BinaryString := false :: (List.replicate m false ++ [true])

private theorem marker_prefix {m n : ℕ} (h : marker m <+: marker n) : m = n := by
  simp only [marker, List.cons_prefix_cons] at h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons_prefix_cons] at h
      exact congrArg Nat.succ (ih h.2)

private theorem marker_computable : Computable marker := by
  have hrep : Computable (fun n : ℕ => List.replicate n false) := by
    apply (Computable.nat_rec Computable.id (Computable.const ([] : List Bool))
      (Computable.list_cons.comp (Computable.const false)
        (Computable.snd.comp Computable.snd)).to₂).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change Nat.rec ([] : BinaryString) (fun _ L => false :: L) n =
        List.replicate n false at ih
      change false :: Nat.rec ([] : BinaryString) (fun _ L => false :: L) n =
        List.replicate (n + 1) false
      rw [List.replicate_succ, ih]
  exact Computable.list_cons.comp (Computable.const false)
    (Primrec.list_append.to_comp.comp hrep (Computable.const [true]))

private theorem enum_first_change {S : ℕ → List ℕ} (hmono : Monotone (fun s => (S s).toFinset))
    {s u t : ℕ} (hs : u ≤ s) (hst : s ≤ t)
    (h : ¬ ∀ v ≥ s, ∀ x < u, x ∈ S v ↔ x ∈ S s)
    (ht : ∀ x < u, x ∈ S t ↔ x ∈ S s) :
    ∃ k ≥ t, ∃ x < u, x < k + 1 ∧ x ∈ S (k + 1) ∧ x ∉ S k := by
  push_neg at h
  obtain ⟨v, hv, x, hx, hdiff⟩ := h
  have hmono' {a b x} (hab : a ≤ b) (ha : x ∈ S a) : x ∈ S b :=
    List.mem_toFinset.mp (hmono hab (List.mem_toFinset.mpr ha))
  have hh : x ∈ S v ∧ x ∉ S s := by
    rcases hdiff with h | h
    · exact h
    · exact False.elim (h.1 (hmono' hv h.2))
  obtain ⟨hxv, hxs⟩ := hh
  have hxt : x ∉ S t := mt (ht x hx).mp hxs
  have hfirst : ∃ j, x ∈ S j := ⟨v, hxv⟩
  classical
  have hlow : t < Nat.find hfirst := lt_of_not_ge (fun h => hxt (hmono' h (Nat.find_spec hfirst)))
  refine ⟨Nat.find hfirst - 1, by omega, x, hx, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hfirst
  · exact Nat.find_min hfirst (by omega)

private theorem charge_for_query {S : ℕ → List ℕ}
    (hmono : Monotone (fun s => (S s).toFinset)) {R : ℕ → ℕ → ℕ → Bool}
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    {s m u t : ℕ} {p : BinaryString} (hquery : R s m u = true) (hu : u ≤ s)
    (ht : s ≤ t) (hmatch : ∀ x < u, x ∈ S t ↔ x ∈ S s) (hm : halts m)
    (hvisible : p ∈ universalDomainAt t)
    (habsent : ∀ x < u, p ∉ universalDomainAt x) :
    ∃ k ≥ t, receipt S p k := by
  have hchange : ¬ ∀ v ≥ s, ∀ x < u, x ∈ S v ↔ x ∈ S s :=
    fun h => hsound s m u hquery h hm
  obtain ⟨k, hk, x, hx, hxk, hin, hout⟩ := enum_first_change hmono hu ht hchange hmatch
  refine ⟨k, hk, x, hxk, hin, hout, ?_, habsent x hx⟩
  exact List.mem_toFinset.mp (domain_mono (show t ≤ k + 1 by omega)
    (List.mem_toFinset.mpr hvisible))

private theorem canonical_of_event
    {log : Code → ℕ → Option (BinaryString × BinaryString)} {c : Code}
    (hc : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult log c i)) : canonical c := by
  intro i j h
  rw [hc i] at h
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec h
  obtain ⟨p, q, _, hp, hq⟩ := (eventResult_eq_some log c i s j).mp hs
  exact ⟨p, q, hp.symm, hq.symm⟩

private theorem event_halts_iff
    {log : Code → ℕ → Option (BinaryString × BinaryString)} {c : Code}
    (hc : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult log c i)) (p : BinaryString) :
    halts (Nat.pair (Encodable.encode c) (Encodable.encode p)) ↔
      ∃ s q, log c s = some (p, q) := by
  unfold halts
  rw [Nat.unpair_pair, Denumerable.ofNat_encode, hc, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨s, j, hj⟩
    obtain ⟨p', q, h, hp, _⟩ :=
      (eventResult_eq_some log c (Encodable.encode p) s j).mp hj
    obtain rfl := Encodable.encode_injective hp
    exact ⟨s, q, h⟩
  · rintro ⟨s, q, h⟩
    exact ⟨s, Encodable.encode q, (eventResult_eq_some log c _ _ _).mpr ⟨p, q, h, rfl, rfl⟩⟩

private theorem dyadic_pos (l : ℕ) : 0 < dyadic l := by unfold dyadic; positivity

private def value : BinaryString → ℕ
  | [] => 0
  | b :: p => b.toNat * 2^p.length + value p

private theorem value_lt (p : BinaryString) : value p < 2^p.length := by
  induction p with
  | nil => decide
  | cons b p ih =>
    cases b <;> simp only [value, List.length_cons, pow_succ, Bool.toNat_false,
      Bool.toNat_true, zero_mul, one_mul] <;> omega

private theorem value_append (p q : BinaryString) :
    value (p ++ q) = value p * 2^q.length + value q := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    simp only [List.cons_append, value, List.length_append, pow_add, ih]
    ring

private def bitStep (acc : ℕ × BinaryString) : ℕ × BinaryString :=
  (acc.1 / 2, (acc.1 % 2 == 1) :: acc.2)

private def bits (l i : ℕ) : ℕ × BinaryString :=
  l.rec (i, []) (fun _ acc => bitStep acc)

private theorem bits_computable : Computable₂ bits := by
  have hdiv := Primrec.nat_div.to_comp.comp
    (Computable.fst : Computable (fun z : ℕ × BinaryString => z.1)) (Computable.const 2)
  have hbit := Primrec.beq.to_comp.comp
    (Primrec.nat_mod.to_comp.comp
      (Computable.fst : Computable (fun z : ℕ × BinaryString => z.1)) (Computable.const 2))
    (Computable.const 1)
  have hstep : Computable bitStep :=
    hdiv.pair (Computable.list_cons.comp hbit Computable.snd)
  exact Computable.nat_rec Computable.fst (Computable.snd.pair (Computable.const []))
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂

private theorem bits_properties (l i : ℕ) :
    (bits l i).2.length = l ∧ (bits l i).1 * 2^l + value (bits l i).2 = i := by
  induction l with
  | zero => simp [bits, value]
  | succ l ih =>
    obtain ⟨hlen, hval⟩ := ih
    refine ⟨by change (bits l i).2.length + 1 = l + 1; rw [hlen], ?_⟩
    change ((bits l i).1 / 2) * 2^(l+1) + value (((bits l i).1 % 2 == 1) :: (bits l i).2) = i
    have hh (n : ℕ) : (n % 2 == 1).toNat = n % 2 := by
      have hmod := Nat.mod_lt n (by decide : 0 < (2 : ℕ))
      rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h <;> simp [h]
    rw [value, hlen, hh, pow_succ]
    have hdiv := Nat.mod_add_div (bits l i).1 2
    calc
      _ = ((bits l i).1 % 2 + 2 * ((bits l i).1 / 2)) * 2^l + value (bits l i).2 := by ring
      _ = _ := by rw [hdiv, hval]

private theorem bits_value {l i : ℕ} (h : i < 2^l) : value (bits l i).2 = i := by
  have hh := (bits_properties l i).2
  rcases hzero : (bits l i).1 with _ | j
  · simpa [hzero] using hh
  · rw [hzero, Nat.succ_mul] at hh
    omega

private def leftEnd (p : BinaryString) : ℚ := (value p : ℚ) * dyadic p.length

private def rightEnd (p : BinaryString) : ℚ := leftEnd p + dyadic p.length

private theorem left_append (p q : BinaryString) :
    leftEnd (p ++ q) = leftEnd p + dyadic p.length * leftEnd q := by
  unfold leftEnd
  rw [List.length_append, value_append, dyadic, pow_add]
  push_cast
  have hc := dyadic_cancel q.length
  unfold dyadic at hc ⊢
  linear_combination (value p : ℚ) * (1 / 2 : ℚ)^p.length * hc

private theorem left_bounds (p : BinaryString) : 0 ≤ leftEnd p ∧ leftEnd p < 1 := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (dyadic_pos _).le, ?_⟩
  calc
    leftEnd p < (2 : ℚ)^p.length * dyadic p.length := by
      apply mul_lt_mul_of_pos_right _ (dyadic_pos _)
      exact_mod_cast value_lt p
    _ = 1 := dyadic_cancel _

private theorem prefix_range {p q : BinaryString} (h : p <+: q) :
    leftEnd p ≤ leftEnd q ∧ leftEnd q < rightEnd p := by
  obtain ⟨r, rfl⟩ := h
  rw [left_append, rightEnd]
  constructor
  · linarith [mul_nonneg (dyadic_pos p.length).le (left_bounds r).1]
  · nlinarith [mul_pos (dyadic_pos p.length) (sub_pos.mpr (left_bounds r).2)]

private theorem ends_separate {p q : BinaryString} (h : rightEnd p ≤ leftEnd q) :
    ¬ p <+: q ∧ ¬ q <+: p := by
  constructor
  · exact fun hp => (not_lt_of_ge h) (prefix_range hp).2
  · intro hp
    linarith [(prefix_range hp).1, dyadic_pos p.length, show
      rightEnd p = leftEnd p + dyadic p.length from rfl]

private def endpoint (b : ℕ × ℕ) : ℚ := (b.1 : ℚ) * dyadic b.2

private def allocIndex (b : ℕ × ℕ) (l : ℕ) : ℕ := b.1 * 2^l / 2^b.2 + 1

private theorem allocIndex_computable : Computable₂ allocIndex := by
  let I := (ℕ × ℕ) × ℕ
  have hpow : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have htop : Computable (fun z : I => z.1.1 * 2^z.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.fst)
      (hpow.to_comp.comp (Computable.const 2) Computable.snd)
  have hbot : Computable (fun z : I => 2^z.1.2) :=
    hpow.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.fst)
  exact Computable.succ.comp (Primrec.nat_div.to_comp.comp htop hbot)

private theorem allocIndex_bounds (b : ℕ × ℕ) (l : ℕ) :
    endpoint b ≤ ((allocIndex b l : ℕ) : ℚ) * dyadic l ∧
    endpoint (allocIndex b l + 1, l) ≤ endpoint b + 2 * dyadic l := by
  let x := b.1 * 2^l
  let y := 2^b.2
  let k := x / y
  have hy : 0 < y := by dsimp [y]; positivity
  have hlo : k * y ≤ x := Nat.div_mul_le_self _ _
  have hup : x ≤ (k + 1) * y := by
    exact (Nat.lt_mul_of_div_lt (show x / y < k + 1 from Nat.lt_succ_self k) hy).le
  have hcast (a n : ℕ) : (a : ℚ) * dyadic n = (a : ℚ) / (2 : ℚ)^n := by
    apply (eq_div_iff (by positivity : (2 : ℚ)^n ≠ 0)).mpr
    calc
      _ = (a : ℚ) * ((2 : ℚ)^n * dyadic n) := by ring
      _ = _ := by rw [dyadic_cancel, mul_one]
  have hq1 : (b.1 : ℚ) * (2 : ℚ)^l ≤ ((k : ℚ) + 1) * (2 : ℚ)^b.2 := by
    exact_mod_cast hup
  have hq2 : (k : ℚ) * (2 : ℚ)^b.2 ≤ (b.1 : ℚ) * (2 : ℚ)^l := by
    exact_mod_cast hlo
  change (b.1 : ℚ) * dyadic b.2 ≤ ((k + 1 : ℕ) : ℚ) * dyadic l ∧
    ((k + 1 + 1 : ℕ) : ℚ) * dyadic l ≤ (b.1 : ℚ) * dyadic b.2 + 2 * dyadic l
  have hcast2 : (2 : ℚ) * dyadic l = 2 / (2 : ℚ)^l := by simpa using hcast 2 l
  rw [hcast, hcast, hcast, hcast2]
  push_cast
  constructor
  · exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hq1
  · have hh := (div_le_div_iff₀ (by positivity : 0 < (2 : ℚ)^l)
      (by positivity : 0 < (2 : ℚ)^b.2)).mpr hq2
    calc
      ((k : ℚ) + 1 + 1) / 2^l = (k : ℚ) / 2^l + 2 / 2^l := by
        rw [← add_div]
        ring
      _ ≤ _ := by linarith only [hh]

private theorem alloc_word (b : ℕ × ℕ) (l : ℕ)
    (hb : endpoint b + 2 * dyadic l ≤ 1) :
    let i := allocIndex b l
    let p := (bits l i).2
    p.length = l ∧ endpoint b ≤ leftEnd p ∧ rightEnd p = endpoint (i + 1,l) ∧
      endpoint (i + 1,l) ≤ endpoint b + 2 * dyadic l := by
  dsimp only
  obtain ⟨hlo, hup⟩ := allocIndex_bounds b l
  have hlt : allocIndex b l < 2^l := by
    by_contra! hh
    have hmul := mul_le_mul_of_nonneg_right (show (2 : ℚ)^l ≤ (allocIndex b l : ℚ) by
      exact_mod_cast hh) (dyadic_pos l).le
    rw [dyadic_cancel] at hmul
    change (endpoint b + 2 * dyadic l ≤ 1) at hb
    change ((allocIndex b l + 1 : ℕ) : ℚ) * dyadic l ≤ endpoint b + 2 * dyadic l at hup
    push_cast at hup
    nlinarith [dyadic_pos l]
  have hlen := (bits_properties l (allocIndex b l)).1
  have hval := bits_value hlt
  refine ⟨hlen, ?_, ?_, hup⟩
  · simpa [leftEnd, hval, hlen] using hlo
  · simp [rightEnd, leftEnd, endpoint, hval, hlen]
    ring

private theorem level_factor (i : ℕ) :
    (1 + dyadic (i + 1)) * (1 + dyadic (i + 2)) ≤ 1 + dyadic i := by
  have hle : dyadic i ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
  have hδ : dyadic (i + 2) = dyadic i / 4 := by
    rw [show i + 2 = (i + 1) + 1 by omega, dyadic_succ, dyadic_succ]
    ring
  rw [hδ, dyadic_succ]
  nlinarith [mul_nonneg (dyadic_nonneg i) (sub_nonneg.mpr hle)]

private def frameCredit (i : ℕ) (q : ℚ) : ℚ := q * (1 + dyadic i)

private def readyCredit (i units k l : ℕ) : ℚ :=
  frameCredit (i + 1) (((units - k + 2 : ℕ) : ℚ) * dyadic l)

private def runningCredit (i units k l : ℕ) : ℚ :=
  frameCredit (i + 1) (((units - k + 1 : ℕ) : ℚ) * dyadic l)

private theorem start_credit (i units l : ℕ) :
    readyCredit i units 0 l =
      runningCredit i units 0 l + frameCredit (i + 1) (dyadic l) := by
  simp only [readyCredit, runningCredit, frameCredit, Nat.sub_zero]
  push_cast
  ring

private theorem spawn_credit (i units k l : ℕ) :
    readyCredit i units k l =
      runningCredit i units k l + frameCredit (i + 1) (dyadic l) := by
  simp only [readyCredit, runningCredit, frameCredit]
  push_cast
  ring

private theorem accept_credit {i units k l : ℕ} (hk : k < units) :
    readyCredit i units (k + 1) l = runningCredit i units k l := by
  unfold readyCredit runningCredit
  rw [show units - (k + 1) + 2 = units - k + 1 by omega]

private theorem reject_credit (i units k l : ℕ) :
    readyCredit i (2 * units) (2 * k) (l + 1) = runningCredit i units k l := by
  simp only [readyCredit, runningCredit, frameCredit, ← Nat.mul_sub, dyadic_succ]
  push_cast
  ring

private theorem fresh_credit (i g : ℕ) :
    readyCredit i (2^(i + 3)) 0 (g + (i + 3)) ≤ frameCredit i (dyadic g) := by
  have hpow : (2 : ℚ)^(i + 3) * dyadic (i + 3) = 1 := by
    rw [dyadic, ← mul_pow]
    norm_num
  have hd : dyadic (g + (i + 3)) = dyadic g * dyadic (i + 3) := by
    simp [dyadic, pow_add]
  have h₂ : 2 * dyadic (i + 3) = dyadic (i + 2) := by
    rw [show i + 3 = i + 2 + 1 by omega, dyadic_succ]
    ring
  unfold readyCredit frameCredit
  simp only [Nat.sub_zero]
  push_cast
  rw [hd]
  calc
    _ = dyadic g * ((1 + dyadic (i + 1)) * (1 + dyadic (i + 2))) := by
      linear_combination (dyadic g * (1 + dyadic (i + 1))) * hpow +
        (dyadic g * (1 + dyadic (i + 1))) * h₂
    _ ≤ _ := mul_le_mul_of_nonneg_left (level_factor i) (dyadic_nonneg g)

private structure Frame where
  id : ℕ
  level : ℕ
  depth : ℕ
  goal : ℕ
  floor : ℕ
  epoch : ℕ := 0
  count : ℕ := 0
  saved : List (ℕ × ℕ) := []
  trial : Option (ℕ × ℕ) := none
  leafIndex : Option ℕ := none
  fired : Bool := false

private abbrev FrameData :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ) × Option ℕ × Bool

private def frameEquiv : Frame ≃ FrameData where
  toFun f := (f.id, f.level, f.depth, f.goal, f.floor, f.epoch, f.count, f.saved,
    f.trial, f.leafIndex, f.fired)
  invFun := fun (id, level, depth, goal, floor, epoch, count, saved, trial, leafIndex, fired) =>
    ⟨id, level, depth, goal, floor, epoch, count, saved, trial, leafIndex, fired⟩
  left_inv := by intro f; cases f; rfl
  right_inv := by intro f; rcases f with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl

private instance : Primcodable Frame := Primcodable.ofEquiv FrameData frameEquiv

private def payload (f : Frame) (j : ℕ) : BinaryString × BinaryString :=
  (true :: (bits f.goal j).2, List.replicate f.floor false)

private def samePrefix (S : ℕ → List ℕ) (u s t : ℕ) : Bool :=
  decide (oracleWord S s u = oracleWord S t u)

private def finish (S : ℕ → List ℕ) (s : ℕ) (stack : List Frame) : List Frame :=
  match stack with
  | [] => []
  | parent :: rest =>
    match parent.trial with
    | none => stack
    | some (start, use) =>
      if samePrefix S use start s then
        { parent with
          count := parent.count + 1
          saved := (use,s) :: parent.saved
          trial := none } :: rest
      else
        { parent with
          count := 2 * parent.count
          epoch := parent.epoch + 1
          trial := none } :: rest

private def childShift (f : Frame) : ℕ := f.level + 3 + f.epoch

private def launch (s use : ℕ) (parent : Frame) : Frame :=
  { id := s + 1
    level := parent.level + 1
    depth := parent.depth - 1
    goal := parent.goal + childShift parent
    floor := max parent.floor use }

private def runStep (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (c : Code)
    (s : ℕ) (cursor : ℕ × ℕ) (stack : List Frame) :
    (ℕ × ℕ) × List Frame × Option (BinaryString × BinaryString) :=
  match stack with
  | [] => (cursor, [], none)
  | f :: rest =>
    let e := Encodable.encode c
    if f.depth = 0 then
      match f.leafIndex with
      | none =>
        let j := allocIndex cursor f.goal
        ((j + 1, f.goal), { f with leafIndex := some j } :: rest, some (payload f j))
      | some j =>
        let out := payload f j
        if e < s ∧ Encodable.encode out.2 < s ∧
            Code.evaln s c (Encodable.encode out.1) = some (Encodable.encode out.2) then
          (cursor, finish S s rest, none)
        else (cursor, stack, none)
    else if f.fired then
      if f.saved.all (fun w => !samePrefix S w.1 w.2 s) then
        (cursor, finish S s rest, none)
      else (cursor, stack, none)
    else if f.count = 2^childShift f then
      (cursor, { f with fired := true } :: rest, some (marker f.id, []))
    else
      let m := Nat.pair e (Encodable.encode (marker f.id))
      match (List.range (s+1)).find? (R s m) with
      | none => (cursor, stack, none)
      | some use =>
        let parent := { f with trial := some (s,use) }
        (cursor, launch s use parent :: parent :: rest, none)

private def run (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ) (c : Code) :
    ℕ → (ℕ × ℕ) × List Frame
  | 0 =>
    let depth := (M + 1) * 2^(Encodable.encode c + 5)
    ((0,0), [{ id := 0, level := 0, depth := depth, goal := 3, floor := 0 }])
  | s+1 =>
    let st := run S R M c s
    let next := runStep S R c s st.1 st.2
    (next.1, next.2.1)

private def eventLog (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ)
    (c : Code) (s : ℕ) : Option (BinaryString × BinaryString) :=
  let st := run S R M c s
  (runStep S R c s st.1 st.2).2.2

private abbrev Config := (ℕ × ℕ) × List Frame
private abbrev StepResult := (ℕ × ℕ) × List Frame × Option (BinaryString × BinaryString)

private def units (f : Frame) : ℕ := 2 ^ childShift f

private def query (c : Code) (f : Frame) : ℕ :=
  Nat.pair (Encodable.encode c) (Encodable.encode (marker f.id))

private abbrev visible (c : Code) (s : ℕ) (a : BinaryString × BinaryString) : Prop :=
  Encodable.encode c < s ∧ Encodable.encode a.2 < s ∧
    Code.evaln s c (Encodable.encode a.1) = some (Encodable.encode a.2)

private def rootFrame (d : ℕ) : Frame :=
  { id := 0, level := 0, depth := d, goal := 3, floor := 0 }

private inductive Move (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (c : Code) (s : ℕ) :
    Config → StepResult → Prop
  | idle (b L) : Move S R c s (b,L) (b,L,none)
  | printLeaf {b f L} (h₀ : f.depth = 0) (hj : f.leafIndex = none) :
      Move S R c s (b,f::L)
        ((allocIndex b f.goal + 1,f.goal),
          { f with leafIndex := some (allocIndex b f.goal) } :: L,
          some (payload f (allocIndex b f.goal)))
  | fire {b f L} (h₀ : f.depth ≠ 0) (hf : f.fired = false) (hk : f.count = units f) :
      Move S R c s (b,f::L) (b,{ f with fired := true } :: L,some (marker f.id,[]))
  | push {b f L u} (h₀ : f.depth ≠ 0) (hf : f.fired = false) (hk : f.count ≠ units f)
      (hu : (List.range (s+1)).find? (R s (query c f)) = some u) :
      Move S R c s (b,f::L)
        (b,launch s u f :: { f with trial := some (s,u) } :: L,none)
  | popLeaf {b f L j} (h₀ : f.depth = 0) (hj : f.leafIndex = some j)
      (hv : visible c s (payload f j)) :
      Move S R c s (b,f::L) (b,finish S s L,none)
  | popBranch {b f L} (h₀ : f.depth ≠ 0) (hf : f.fired = true)
      (ha : f.saved.all (fun w => !samePrefix S w.1 w.2 s) = true) :
      Move S R c s (b,f::L) (b,finish S s L,none)

private theorem runStep_move (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (c : Code)
    (s : ℕ) (b : ℕ × ℕ) (L : List Frame) :
    Move S R c s (b,L) (runStep S R c s b L) := by
  cases L with
  | nil => exact .idle b []
  | cons f L =>
    by_cases h₀ : f.depth = 0
    · cases hj : f.leafIndex with
      | none =>
        simpa [runStep, h₀, hj] using Move.printLeaf (S := S) (R := R) (c := c)
          (s := s) (b := b) (L := L) h₀ hj
      | some j =>
        by_cases hv : visible c s (payload f j)
        · simpa [runStep, h₀, hj, hv] using Move.popLeaf (S := S) (R := R) (b := b) (L := L) h₀ hj hv
        · simpa [runStep, h₀, hj, hv] using Move.idle (S := S) (R := R) (c := c) (s := s) b (f::L)
    · cases hf : f.fired with
      | true =>
        by_cases ha : f.saved.all (fun w => !samePrefix S w.1 w.2 s) = true
        · simpa [runStep, h₀, hf, ha] using Move.popBranch (S := S) (R := R) (c := c)
            (b := b) (L := L) h₀ hf ha
        · simpa [runStep, h₀, hf, ha] using Move.idle (S := S) (R := R) (c := c) (s := s) b (f::L)
      | false =>
        by_cases hk : f.count = units f
        · simpa [runStep, h₀, hf, show f.count = 2^childShift f from hk] using Move.fire (S := S) (R := R) (c := c)
            (s := s) (b := b) (L := L) h₀ hf hk
        · cases hu : (List.range (s+1)).find? (R s (query c f)) with
          | none =>
            have hk' : f.count ≠ 2^childShift f := hk
            have hu' := hu
            unfold query at hu'
            simpa [runStep, h₀, hf, hk', hu'] using
              Move.idle (S := S) (R := R) (c := c) (s := s) b (f::L)
          | some u =>
            have hk' : f.count ≠ 2^childShift f := hk
            have hu' := hu
            unfold query at hu'
            have hk'' : f.count ≠ 2^(f.level+3+f.epoch) := hk
            simpa [runStep, h₀, hf, hk'', hu', launch, childShift] using
              Move.push (b := b) (L := L) (S := S) h₀ hf hk hu

private theorem run_move {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} {c : Code}
    {M : ℕ} (s : ℕ) :
    Move S R c s (run S R M c s)
      ((run S R M c (s+1)).1, (run S R M c (s+1)).2, eventLog S R M c s) :=
  runStep_move S R c s _ _

private theorem find_use {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool}
    {s m u : ℕ} (h : (List.range (s+1)).find? (R s m) = some u) :
    u ≤ s ∧ R s m u = true :=
  ⟨Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some h)),
    List.find?_some h⟩

private theorem childShift_launch_parent (f : Frame) (s u : ℕ) :
    childShift { f with trial := some (s,u) } = childShift f := by
  rfl

private def liveCredit (f : Frame) : ℚ :=
  if f.depth = 0 then
    if f.leafIndex.isNone then dyadic f.goal else 0
  else if f.fired then 0
  else if f.trial.isSome then
    runningCredit f.level (units f) f.count (f.goal + childShift f)
  else readyCredit f.level (units f) f.count (f.goal + childShift f)

private theorem frameCredit_nonneg (i g : ℕ) : 0 ≤ frameCredit i (dyadic g) := by
  unfold frameCredit
  exact mul_nonneg (dyadic_nonneg _) (by linarith [dyadic_nonneg i])

private theorem liveCredit_nonneg (f : Frame) : 0 ≤ liveCredit f := by
  unfold liveCredit
  split
  · split
    · exact dyadic_nonneg _
    · rfl
  · split
    · rfl
    · split <;> simp only [readyCredit, runningCredit, frameCredit] <;>
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dyadic_nonneg _))
          (by linarith [dyadic_nonneg (f.level+1)])

private theorem fresh_liveCredit (f : Frame) (he : f.epoch = 0) (hk : f.count = 0)
    (ht : f.trial = none) (hf : f.fired = false) :
    liveCredit f ≤ frameCredit f.level (dyadic f.goal) := by
  by_cases h₀ : f.depth = 0
  · have h := mul_nonneg (dyadic_nonneg f.goal) (dyadic_nonneg f.level)
    have h' : dyadic f.goal ≤ frameCredit f.level (dyadic f.goal) := by
      unfold frameCredit
      linarith
    simpa only [liveCredit, h₀, if_pos] using
      (show (if f.leafIndex.isNone then dyadic f.goal else 0) ≤ _ from
        by split
           · exact h'
           · exact frameCredit_nonneg _ _)
  · simpa [liveCredit, h₀, hf, ht, hk, units, childShift, he] using fresh_credit f.level f.goal

private def stackCredit (L : List Frame) : ℚ := (L.map liveCredit).sum

private theorem stackCredit_cons (f : Frame) (L : List Frame) :
    stackCredit (f::L) = liveCredit f + stackCredit L := rfl

private theorem stackCredit_nonneg (L : List Frame) : 0 ≤ stackCredit L := by
  induction L with
  | nil => rfl
  | cons f L ih => exact add_nonneg (liveCredit_nonneg f) ih

private structure Link (R : ℕ → ℕ → ℕ → Bool) (c : Code) (f p : Frame) : Prop where
  active : p.fired = false
  pending : p.count < units p
  use_spec : ∃ t u, p.trial = some (t,u) ∧ f.id = t+1 ∧ u ≤ t ∧
    R t (query c p) u = true ∧ f.floor = max p.floor u
  id_lt : p.id < f.id
  nextLevel : f.level = p.level + 1
  nextDepth : f.depth + 1 = p.depth
  nextGoal : f.goal = p.goal + childShift p

private def rootShape (D : ℕ) (f : Frame) : Prop :=
  f.id = 0 ∧ f.level = 0 ∧ f.depth = D ∧ f.goal = 3 ∧ f.floor = 0

private inductive Links (R : ℕ → ℕ → ℕ → Bool) (c : Code) (D : ℕ) :
    Frame → List Frame → Prop
  | root {f} (h : rootShape D f) : Links R c D f []
  | cons {f p L} (h : Link R c f p) (hs : Links R c D p L) : Links R c D f (p::L)

private def shape (R : ℕ → ℕ → ℕ → Bool) (c : Code) (D s : ℕ) : List Frame → Prop
  | [] => True
  | f :: L => f.id ≤ s ∧ f.trial = none ∧ Links R c D f L

private def sameFrame (f g : Frame) : Prop :=
  f.id = g.id ∧ f.level = g.level ∧ f.depth = g.depth ∧ f.goal = g.goal ∧ f.floor = g.floor

private theorem sameFrame_refl (f : Frame) : sameFrame f f := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem Links.replace {R c D f g L}
    (h : Links R c D f L) (hg : sameFrame g f) : Links R c D g L := by
  rcases hg with ⟨hi,hl,hd,hg,hr⟩
  cases h with
  | root h =>
    apply Links.root
    simpa only [rootShape, hi, hl, hd, hg, hr] using h
  | cons h hs =>
    apply Links.cons _ hs
    rcases h with ⟨ha,hk,⟨t,u,ht,hit,hu,hq,hfr⟩,hi',hl',hd',hg'⟩
    exact ⟨ha,hk,⟨t,u,ht,hi.trans hit,hu,hq,hr.trans hfr⟩,
      hi ▸ hi',hl.trans hl',by rw [hd,hd'],hg.trans hg'⟩

private theorem Links.id_lt {R c D f L}
    (h : Links R c D f L) {p : Frame} (hp : p ∈ L) : p.id < f.id := by
  induction h with
  | root => simp at hp
  | cons h _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.id_lt
    · exact (ih hp).trans h.id_lt

private theorem Links.floor_le {R c D f L}
    (h : Links R c D f L) : f.floor ≤ f.id := by
  induction h with
  | root h =>
    obtain ⟨hi,_,_,_,hf⟩ := h
    simp [hi,hf]
  | cons h _ ih =>
    obtain ⟨t,u,_,hi,hu,_,hf⟩ := h.use_spec
    exact hf ▸ max_le (ih.trans h.id_lt.le) (hi ▸ hu.trans (Nat.le_succ t))

private theorem shape_weaken {R c D s t L}
    (h : shape R c D s L) (ht : s ≤ t) : shape R c D t L := by
  cases L with
  | nil => trivial
  | cons f L => exact ⟨h.1.trans ht,h.2⟩

private theorem finish_shape_credit {S R c D s f L}
    (hd : shape R c D s (f::L)) :
    shape R c D (s+1) (finish S s L) ∧ stackCredit (finish S s L) ≤ stackCredit L := by
  obtain ⟨hi,_,hs⟩ := hd
  cases hs with
  | root h => exact ⟨trivial,le_rfl⟩
  | @cons f p L h hs =>
    obtain ⟨t,u,ht,_,_,_,_⟩ := h.use_spec
    have hp : p.depth ≠ 0 := by have := h.nextDepth; omega
    have hpi : p.id ≤ s+1 := (h.id_lt.le.trans hi).trans (Nat.le_succ s)
    simp only [finish, ht]
    split
    · refine ⟨⟨hpi,rfl,hs.replace (sameFrame_refl p)⟩, ?_⟩
      have hcredit := accept_credit (i := p.level) (l := p.goal + childShift p) h.pending
      simp only [stackCredit_cons, liveCredit, hp, if_false, h.active, Bool.false_eq_true,
        ht, Option.isSome_some, Option.isSome_none, if_true, units, childShift] at *
      simpa [childShift] using add_le_add_right hcredit.le (stackCredit L)
    · refine ⟨⟨hpi,rfl,hs.replace (sameFrame_refl p)⟩, ?_⟩
      have hcredit := reject_credit p.level (units p) p.count (p.goal + childShift p)
      have hshift : p.level + 3 + (p.epoch + 1) = childShift p + 1 := by
        simp [childShift, Nat.add_assoc]
      have he : p.goal + (childShift p + 1) = p.goal + childShift p + 1 := by omega
      simp only [stackCredit_cons, liveCredit, hp, if_false, h.active, Bool.false_eq_true,
        ht, Option.isSome_some, Option.isSome_none, if_true, units, childShift] at *
      simp only [hshift, he, pow_succ, Nat.mul_comm (2 ^ (p.level+3+p.epoch)) 2]
      simpa [childShift] using add_le_add_right hcredit.le (stackCredit L)

private def counts (L : List Frame) : Prop := ∀ f ∈ L, f.count ≤ units f

private theorem finish_counts {S R c D s f L}
    (hs : shape R c D s (f::L)) (hn : counts (f::L)) : counts (finish S s L) := by
  cases hs.2.2 with
  | root => simp [finish, counts]
  | @cons f p L h hs =>
    obtain ⟨t,u,ht,_,_,_,_⟩ := h.use_spec
    simp only [finish, ht]
    intro x hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.pending
      · exact hn x (by simp [hx])
    · rcases List.mem_cons.mp hx with rfl | hx
      · change 2*p.count ≤ 2^(p.level+3+(p.epoch+1))
        rw [← Nat.add_assoc, pow_succ, Nat.mul_comm (2^(p.level+3+p.epoch)) 2]
        exact Nat.mul_le_mul_left 2 h.pending.le
      · exact hn x (by simp [hx])

private theorem Move.preserve_counts {S R c D s st out}
    (h : Move S R c s st out) (hs : shape R c D s st.2) (hn : counts st.2) :
    counts out.2.1 := by
  cases h with
  | idle => exact hn
  | @printLeaf b f L h₀ hj =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn f (by simp)
    · exact hn x (by simp [hx])
  | @fire b f L h₀ hf hk =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn f (by simp)
    · exact hn x (by simp [hx])
  | @push b f L u h₀ hf hk hu =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.zero_le _
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hn f (by simp)
      · exact hn x (by simp [hx])
  | popLeaf => exact finish_counts hs hn
  | popBranch => exact finish_counts hs hn

private def budget (st : Config) : Prop :=
  endpoint st.1 + 2 * stackCredit st.2 ≤ 1 / 2

private theorem pop_shape_budget {S R c D s b f L}
    (hshape : shape R c D s (f::L)) (hb : budget (b,f::L)) :
    shape R c D (s+1) (finish S s L) ∧ budget (b,finish S s L) := by
  obtain ⟨hs,hc⟩ := finish_shape_credit (S := S) hshape
  refine ⟨hs,?_⟩
  have hn := liveCredit_nonneg f
  simp only [budget, Prod.fst, Prod.snd, stackCredit_cons] at hb ⊢
  linarith

private theorem Move.shape_budget {S R c D s st out}
    (h : Move S R c s st out) (hs : shape R c D s st.2) (hb : budget st) (hn : counts st.2) :
    shape R c D (s+1) out.2.1 ∧ budget (out.1,out.2.1) := by
  cases h with
  | idle b L => exact ⟨shape_weaken hs (Nat.le_succ s), hb⟩
  | @printLeaf b f L h₀ hj =>
    have hf : liveCredit f = dyadic f.goal := by simp [liveCredit, h₀, hj]
    have ha : endpoint b + 2*dyadic f.goal ≤ 1 := by
      have hn := stackCredit_nonneg L
      simp only [budget, Prod.fst, Prod.snd, stackCredit_cons, hf] at hb
      linarith
    have he := (alloc_word b f.goal ha).2.2.2
    refine ⟨⟨hs.1.trans (Nat.le_succ s),hs.2.1,hs.2.2.replace (sameFrame_refl f)⟩,?_⟩
    simp only [budget, Prod.fst, Prod.snd, stackCredit_cons, hf] at hb
    simp only [budget, Prod.fst, Prod.snd, stackCredit_cons, liveCredit, h₀, if_true,
      Option.isNone_some, Bool.false_eq_true, if_false, zero_add]
    linarith
  | @fire b f L h₀ hf hk =>
    refine ⟨⟨hs.1.trans (Nat.le_succ s),hs.2.1,hs.2.2.replace (sameFrame_refl f)⟩,?_⟩
    have hn := liveCredit_nonneg f
    simp only [budget, Prod.fst, Prod.snd, stackCredit_cons] at hb
    simp only [budget, Prod.fst, Prod.snd, stackCredit_cons, liveCredit, h₀, if_false,
      if_true, zero_add]
    linarith
  | @push b f L u h₀ hf hk hu =>
    let p := { f with trial := some (s,u) }
    let g := launch s u f
    have huse := find_use (S := S) hu
    have hlink : Link R c g p := ⟨hf,lt_of_le_of_ne (hn f (by simp)) hk,
      ⟨s,u,rfl,rfl,huse.1,huse.2,rfl⟩,Nat.lt_succ_of_le hs.1,rfl,by
        change f.depth - 1 + 1 = f.depth; omega,rfl⟩
    refine ⟨⟨le_rfl,rfl, .cons hlink (hs.2.2.replace (sameFrame_refl f))⟩,?_⟩
    have hnew : liveCredit g ≤ frameCredit (f.level+1) (dyadic (f.goal+childShift f)) :=
      fresh_liveCredit g rfl rfl rfl rfl
    have hready : liveCredit f = readyCredit f.level (units f) f.count (f.goal+childShift f) := by
      simp [liveCredit, h₀, hf, hs.2.1]
    have hrun : liveCredit p = runningCredit f.level (units f) f.count (f.goal+childShift f) := by
      simp [p, liveCredit, h₀, hf, units, childShift]
    have he := spawn_credit f.level (units f) f.count (f.goal+childShift f)
    change endpoint b + 2*stackCredit (g::p::L) ≤ 1/2
    simp only [stackCredit_cons,hrun]
    simp only [budget,Prod.fst,Prod.snd,stackCredit_cons,hready] at hb
    linarith
  | popLeaf => exact pop_shape_budget hs hb
  | popBranch => exact pop_shape_budget hs hb

private def rootDepth (M : ℕ) (c : Code) : ℕ := (M+1) * 2^(Encodable.encode c + 5)

private theorem run_shape_budget {S R M c} (s : ℕ) :
    shape R c (rootDepth M c) s (run S R M c s).2 ∧
      budget (run S R M c s) ∧ counts (run S R M c s).2 := by
  induction s with
  | zero =>
    change shape R c _ 0 [rootFrame (rootDepth M c)] ∧
      budget ((0,0),[rootFrame (rootDepth M c)]) ∧ counts [rootFrame (rootDepth M c)]
    refine ⟨⟨le_rfl,rfl,.root ⟨rfl,rfl,rfl,rfl,rfl⟩⟩,?_,?_⟩
    · have h := fresh_liveCredit (rootFrame (rootDepth M c)) rfl rfl rfl rfl
      have h' : liveCredit (rootFrame (rootDepth M c)) ≤ 1/4 := h.trans_eq (by
        norm_num [rootFrame,frameCredit,dyadic])
      simp only [budget, endpoint, Prod.fst, Prod.snd, stackCredit_cons, Nat.cast_zero,
        zero_mul,zero_add]
      change 2*(liveCredit (rootFrame (rootDepth M c)) + 0) ≤ 1/2
      linarith only [h']
    · simp [counts,rootFrame]
  | succ s ih =>
    obtain ⟨hs,hb⟩ := (run_move s).shape_budget ih.1 ih.2.1 ih.2.2
    exact ⟨hs,hb,(run_move s).preserve_counts ih.1 ih.2.2⟩


private theorem Move.endpoint_mono {S R c s st out} (h : Move S R c s st out) :
    endpoint st.1 ≤ endpoint out.1 := by
  cases h with
  | @printLeaf b f L h₀ hj =>
    obtain ⟨ha,_⟩ := allocIndex_bounds b f.goal
    change endpoint b ≤ ((allocIndex b f.goal + 1 : ℕ) : ℚ) * dyadic f.goal
    exact ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ (allocIndex b f.goal))) (dyadic_nonneg _))
  | _ => exact le_rfl

private theorem endpoint_run_mono {S R M c} :
    Monotone (fun s => endpoint (run S R M c s).1) :=
  monotone_nat_of_le_succ (fun s => (run_move s).endpoint_mono)

private theorem Move.event_geometry {S R c s st out} (h : Move S R c s st out)
    (hb : budget st) {p q : BinaryString} (he : out.2.2 = some (p,q)) :
    (∃ i, p = marker i ∧ q = []) ∨
      ∃ w, p = true :: w ∧ endpoint st.1 ≤ leftEnd w ∧
        rightEnd w ≤ endpoint out.1 := by
  cases h with
  | idle => cases he
  | @printLeaf b f L h₀ hj =>
    have hn := stackCredit_nonneg L
    have ha : endpoint b + 2 * dyadic f.goal ≤ 1 := by
      have hf : liveCredit f = dyadic f.goal := by simp [liveCredit,h₀,hj]
      simp only [budget,Prod.fst,Prod.snd,stackCredit_cons,hf] at hb
      linarith
    obtain ⟨_,hl,hr,_⟩ := alloc_word b f.goal ha
    cases he
    exact Or.inr ⟨_,rfl,hl,hr.le⟩
  | @fire b f L h₀ hf hk =>
    cases he
    exact Or.inl ⟨_,rfl,rfl⟩
  | push => cases he
  | popLeaf => cases he
  | popBranch => cases he

private theorem event_geometry {S R M c s p q}
    (h : eventLog S R M c s = some (p,q)) :
    (∃ i, p = marker i ∧ q = []) ∨
      ∃ w, p = true :: w ∧ endpoint (run S R M c s).1 ≤ leftEnd w ∧
        rightEnd w ≤ endpoint (run S R M c (s+1)).1 :=
  (run_move s).event_geometry (run_shape_budget s).2.1 h

private theorem events_separated {S R M c s t p q a b}
    (hst : s < t)
    (hp : eventLog S R M c s = some (true :: p,a))
    (hq : eventLog S R M c t = some (true :: q,b)) :
    ¬ (p <+: q) ∧ ¬ (q <+: p) := by
  obtain hm | ⟨p',he,hp₀,hp₁⟩ := event_geometry hp
  · obtain ⟨i,hi,_⟩ := hm
    simp [marker] at hi
  obtain hm | ⟨q',hf,hq₀,hq₁⟩ := event_geometry hq
  · obtain ⟨i,hi,_⟩ := hm
    simp [marker] at hi
  obtain rfl := List.cons.inj he |>.2
  obtain rfl := List.cons.inj hf |>.2
  exact ends_separate (hp₁.trans ((endpoint_run_mono hst).trans hq₀))

private theorem events_prefix {S R M c s t p q a b}
    (hp : eventLog S R M c s = some (p,a))
    (hq : eventLog S R M c t = some (q,b)) (h : p <+: q) :
    p = q ∧ a = b := by
  obtain ⟨i,rfl,rfl⟩ | ⟨w,rfl,_,_⟩ := event_geometry hp
  · obtain ⟨j,rfl,rfl⟩ | ⟨v,rfl,_,_⟩ := event_geometry hq
    · obtain rfl := marker_prefix h
      exact ⟨rfl,rfl⟩
    · simp [marker] at h
  · obtain ⟨j,rfl,rfl⟩ | ⟨v,rfl,_,_⟩ := event_geometry hq
    · simp [marker] at h
    · rcases lt_trichotomy s t with ht | rfl | ht
      · exact False.elim ((events_separated ht hp hq).1 (List.cons_prefix_cons.mp h).2)
      · exact Prod.mk.inj (Option.some.inj (hp.symm.trans hq))
      · exact False.elim ((events_separated ht hq hp).2 (List.cons_prefix_cons.mp h).2)

private theorem eval_of_log {S R M c}
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i))
    (i j : ℕ) : j ∈ Code.eval c i ↔ ∃ s p q, eventLog S R M c s = some (p,q) ∧
      Encodable.encode p = i ∧ Encodable.encode q = j :=
  event_eval_iff hfix (fun _ _ _ _ _ h₁ h₂ => (events_prefix h₁ h₂ List.prefix_rfl).2) i j

private theorem prefixFree_of_log {S R M c}
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i)) :
    domainPrefixFree c := by
  intro p q ha hb h
  obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp ha
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hb
  obtain ⟨s,p',a',hs,hp,_⟩ := (eval_of_log hfix _ _).mp ha
  obtain ⟨t,q',b',ht,hq,_⟩ := (eval_of_log hfix _ _).mp hb
  obtain rfl := Encodable.encode_injective hp
  obtain rfl := Encodable.encode_injective hq
  exact (events_prefix hs ht h).1


private theorem samePrefix_iff {S u s t} :
    samePrefix S u s t = true ↔ ∀ x < u, x ∈ S s ↔ x ∈ S t := by
  rw [samePrefix, decide_eq_true_eq]
  refine ⟨?_,oracleWord_eq_of_stable⟩
  intro hw x hx
  have hl : x < (oracleWord S s u).length := by simpa [oracleWord_length]
  have hr : x < (oracleWord S t u).length := by simpa [oracleWord_length]
  have he := List.getElem_of_eq hw hl
  change (oracleWord S s u)[x] = (oracleWord S t u)[x] at he
  have ha : (oracleWord S s u)[x] = (if x ∈ S s then 1 else 0) := by simp [oracleWord]
  have hb : (oracleWord S t u)[x] = (if x ∈ S t then 1 else 0) := by simp [oracleWord]
  rw [ha,hb] at he
  by_cases h₁ : x ∈ S s <;> by_cases h₂ : x ∈ S t <;> simp_all

private def sawMarker (log : ℕ → Option (BinaryString × BinaryString)) (s id : ℕ) : Prop :=
  ∃ t < s, log t = some (marker id,[])

private theorem sawMarker_next {log s id} :
    sawMarker log (s+1) id ↔ sawMarker log s id ∨ log s = some (marker id,[]) := by
  constructor
  · rintro ⟨t,ht,h⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
    · exact Or.inl ⟨t,hlt,h⟩
    · exact Or.inr h
  · rintro (⟨t,ht,h⟩ | h)
    · exact ⟨t,ht.trans (Nat.lt_succ_self s),h⟩
    · exact ⟨s,Nat.lt_succ_self s,h⟩

private theorem Move.marker_source {S R c s st out} (h : Move S R c s st out)
    {i : ℕ} (hi : out.2.2 = some (marker i,[])) :
    ∃ f L, st.2 = f::L ∧ f.id = i ∧ f.fired = false := by
  cases h with
  | idle => cases hi
  | @printLeaf b f L h₀ hj =>
    have he := (Prod.mk.inj (Option.some.inj hi)).1
    simp [payload, marker] at he
  | @fire b f L h₀ hf hk =>
    have he := (Prod.mk.inj (Option.some.inj hi)).1
    exact ⟨f,L,rfl,marker_prefix (he ▸ List.prefix_rfl),hf⟩
  | push => cases hi
  | popLeaf => cases hi
  | popBranch => cases hi

private theorem marker_after_birth {S R M c s i}
    (h : eventLog S R M c s = some (marker i,[])) : i ≤ s := by
  obtain ⟨f,L,hL,rfl,_⟩ := (run_move s).marker_source h
  have hs := (run_shape_budget (S := S) (R := R) (M := M) (c := c) s).1
  rw [hL] at hs
  exact hs.1

private def traceFrame (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (c : Code)
    (log : ℕ → Option (BinaryString × BinaryString)) (s : ℕ) (f : Frame) : Prop :=
  (f.fired = true ↔ sawMarker log s f.id) ∧
  (∀ j, f.leafIndex = some j → ∃ t < s, f.id ≤ t ∧ log t = some (payload f j)) ∧
  (∀ u t, (u,t) ∈ f.saved → ∃ a, f.id ≤ a ∧ u ≤ a ∧ a ≤ t ∧ t < s ∧
    R a (query c f) u = true ∧ samePrefix S u a t = true)

private theorem trace_frame_lift {S R c log s f}
    (h : traceFrame S R c log s f) (hm : log s ≠ some (marker f.id,[])) :
    traceFrame S R c log (s+1) f := by
  refine ⟨?_,?_,?_⟩
  · rw [sawMarker_next, or_iff_left_of_imp (fun hh => False.elim (hm hh))]
    exact h.1
  · intro j hj
    obtain ⟨t,ht,hid,he⟩ := h.2.1 j hj
    exact ⟨t,ht.trans (Nat.lt_succ_self s),hid,he⟩
  · intro u t hw
    obtain ⟨a,hi,hu,h₀,ht,hR,hp⟩ := h.2.2 u t hw
    exact ⟨a,hi,hu,h₀,ht.trans (Nat.lt_succ_self s),hR,hp⟩

private theorem trace_finish {S R c log D s f L}
    (hs : shape R c D s (f::L))
    (ht : ∀ p ∈ L, traceFrame S R c log s p) (he : log s = none) :
    ∀ p ∈ finish S s L, traceFrame S R c log (s+1) p := by
  cases hs.2.2 with
  | root => simp [finish]
  | @cons f p L hl hs' =>
    have hg := trace_frame_lift (ht p (by simp)) (by simp [he])
    have htail : ∀ q ∈ L, traceFrame S R c log (s+1) q := fun q hq =>
      trace_frame_lift (ht q (by simp [hq])) (by simp [he])
    obtain ⟨a,u,ha,hi,hu,hR,hf⟩ := hl.use_spec
    simp only [finish,ha]
    intro q hq
    split at hq
    · rename_i hpre
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨hg.1,hg.2.1,?_⟩
        intro v t hv
        rcases List.mem_cons.mp hv with hh | hv
        · obtain ⟨he₁,he₂⟩ := Prod.mk.inj hh
          subst v
          subst t
          have hid : p.id ≤ a := by have := hl.id_lt; omega
          have hle : a ≤ s := by have := hs.1; omega
          exact ⟨a,hid,hu,hle,Nat.lt_succ_self _,hR,hpre⟩
        · exact hg.2.2 v t hv
      · exact htail q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hg
      · exact htail q hq

private theorem Move.trace {S R c log D s st out}
    (hm : Move S R c s st out) (hs : shape R c D s st.2) (he : log s = out.2.2)
    (hbirth : ∀ t i, log t = some (marker i,[]) → i ≤ t)
    (h : ∀ f ∈ st.2, traceFrame S R c log s f) :
    ∀ f ∈ out.2.1, traceFrame S R c log (s+1) f := by
  cases hm with
  | idle b L =>
    exact fun f hf => trace_frame_lift (h f hf) (by simp [he])
  | @printLeaf b f L h₀ hj =>
    have hn (p : Frame) : log s ≠ some (marker p.id,[]) := by simp [he,payload,marker]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have ht := trace_frame_lift (h f (by simp)) (hn f)
      refine ⟨ht.1,?_,ht.2.2⟩
      intro j hj
      have hji : j = allocIndex b f.goal := (Option.some.inj hj).symm
      subst j
      exact ⟨s,Nat.lt_succ_self s,hs.1,he⟩
    · exact trace_frame_lift (h p (by simp [hp])) (hn p)
  | @fire b f L h₀ hf hk =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have hh := h f (by simp)
      refine ⟨⟨fun _ => ⟨s,Nat.lt_succ_self s,he⟩,fun _ => rfl⟩,?_,?_⟩
      · intro j hj
        obtain ⟨t,ht,hi,hq⟩ := hh.2.1 j hj
        exact ⟨t,ht.trans (Nat.lt_succ_self _),hi,hq⟩
      · intro u t hu
        obtain ⟨a,hi,hua,hat,ht,hR,hp⟩ := hh.2.2 u t hu
        exact ⟨a,hi,hua,hat,ht.trans (Nat.lt_succ_self _),hR,hp⟩
    · have hid := hs.2.2.id_lt hp
      apply trace_frame_lift (h p (by simp [hp]))
      intro hm
      have ei := (Prod.mk.inj (Option.some.inj (he.symm.trans hm))).1
      have h' : f.id = p.id := marker_prefix (ei ▸ List.prefix_rfl)
      omega
  | @push b f L u h₀ hf hk hu =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨⟨(fun hv => by cases hv),?_⟩,?_,?_⟩
      · rintro ⟨t,ht,hp⟩
        have hle := hbirth t (s+1) hp
        omega
      · intro j hj
        cases hj
      · intro u t hu
        cases hu
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact trace_frame_lift (h f (by simp)) (by simp [he])
      · exact trace_frame_lift (h p (by simp [hp])) (by simp [he])
  | popLeaf => exact trace_finish hs (fun p hp => h p (by simp [hp])) he
  | popBranch => exact trace_finish hs (fun p hp => h p (by simp [hp])) he

private theorem trace_run {S R M c} (s : ℕ) :
    ∀ f ∈ (run S R M c s).2, traceFrame S R c (eventLog S R M c) s f := by
  induction s with
  | zero =>
    intro f hf
    have h : f = rootFrame (rootDepth M c) := List.mem_singleton.mp hf
    subst f
    simp [traceFrame,rootFrame,sawMarker]
  | succ s ih =>
    exact (run_move s).trace (run_shape_budget s).1 rfl
      (fun _ _ => marker_after_birth) ih


private theorem boundedFind_computable {α : Type} [Primcodable α]
    {p : α → ℕ → Bool} (hp : Computable₂ p) {f : α → ℕ} (hf : Computable f) :
    Computable (fun a => (List.range (f a)).find? (p a)) := by
  let step (a : α) (z : ℕ × Option ℕ) :=
    z.2.orElse (fun _ => if p a z.1 then some z.1 else none)
  have ht : Computable₂ step := by
    have hp' := hp.comp (Computable.fst : Computable (fun z : α × (ℕ × Option ℕ) => z.1))
      (Computable.fst.comp Computable.snd)
    have hk := Computable.cond hp'
      (Computable.option_some_iff.mpr (Computable.fst.comp Computable.snd))
      (Computable.const (none : Option ℕ))
    refine (Computable.option_casesOn (Computable.snd.comp Computable.snd) hk
      (show Computable₂ (fun (_ : α × (ℕ × Option ℕ)) (v : ℕ) => some v) from
        Computable.option_some_iff.mpr Computable.snd)).of_eq ?_
    intro z
    unfold step
    cases h : z.2.2 <;> simp [h, Bool.cond_eq_ite]
  refine (Computable.nat_rec hf (Computable.const none) ht).of_eq ?_
  intro a
  induction f a with
  | zero => rfl
  | succ n ih =>
    change step a (n, Nat.rec (none : Option ℕ) (fun y IH => step a (y, IH)) n) = _
    rw [ih, List.range_succ, List.find?_append]
    simp [step]

private theorem all_computable {α β : Type} [Primcodable α] [Primcodable β]
    {L : α → List β} (hL : Computable L) {p : α → β → Bool} (hp : Computable₂ p) :
    Computable (fun a => (L a).all (p a)) := by
  have hs : Computable₂ (fun a (n : ℕ) => ((L a)[n]?).elim false (fun b => !(p a b))) := by
    refine (Computable.option_casesOn (Computable.list_getElem?.comp (hL.comp Computable.fst)
      Computable.snd) (Computable.const false)
      (Primrec.not.to_comp.comp
        (hp.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂).of_eq ?_
    intro z
    cases h : (L z.1)[z.2]? <;> simp [h]
  have hb := boundedFind_computable hs (Computable.list_length.comp hL)
  have hc : Computable (fun a => ((List.range (L a).length).find?
      (fun n => ((L a)[n]?).elim false (fun b => !(p a b)))).isNone) :=
    (Computable.option_casesOn hb (Computable.const true)
      (show Computable₂ (fun (_ : α) (_ : ℕ) => false) from (Computable.const false).to₂)).of_eq (fun a => by
        cases (List.range (L a).length).find?
          (fun n => ((L a)[n]?).elim false (fun b => !(p a b))) <;> rfl)
  refine hc.of_eq ?_
  intro a
  rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, List.find?_eq_none, List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    simpa [List.getElem?_eq_getElem hk] using h k hk
  · intro h n hn
    simpa [List.getElem?_eq_getElem hn] using h _ (List.getElem_mem hn)

private theorem frame_construct_computable {α : Type} [Primcodable α]
    {f : α → Frame} (hf : Computable (fun a => frameEquiv (f a))) : Computable f :=
  (Primrec.of_equiv_symm.to_comp.comp hf).of_eq (fun a => frameEquiv.symm_apply_apply (f a))

private theorem frame_data_computable : Computable frameEquiv :=
  Primrec.of_equiv.to_comp

private theorem frame_id_computable : Computable Frame.id := by
  have h := frame_data_computable
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_level_computable : Computable Frame.level := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_depth_computable : Computable Frame.depth := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_goal_computable : Computable Frame.goal := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_floor_computable : Computable Frame.floor := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_epoch_computable : Computable Frame.epoch := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_count_computable : Computable Frame.count := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_saved_computable : Computable Frame.saved := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_trial_computable : Computable Frame.trial := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_leafIndex_computable : Computable Frame.leafIndex := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (Computable.fst.comp h).of_eq (fun _ => rfl)

private theorem frame_fired_computable : Computable Frame.fired := by
  have h := frame_data_computable
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  have h := Computable.snd.comp h
  exact (h).of_eq (fun _ => rfl)

private theorem frame_mk_computable {α : Type} [Primcodable α]
    {i l d g r e k : α → ℕ} {w : α → List (ℕ × ℕ)} {t : α → Option (ℕ × ℕ)}
    {j : α → Option ℕ} {b : α → Bool}
    (hi : Computable i) (hl : Computable l) (hd : Computable d) (hg : Computable g)
    (hr : Computable r) (he : Computable e) (hk : Computable k) (hw : Computable w)
    (ht : Computable t) (hj : Computable j) (hb : Computable b) :
    Computable (fun a => Frame.mk (i a) (l a) (d a) (g a) (r a) (e a) (k a) (w a)
      (t a) (j a) (b a)) :=
  frame_construct_computable (hi.pair (hl.pair (hd.pair (hg.pair (hr.pair (he.pair
    (hk.pair (hw.pair (ht.pair (hj.pair hb))))))))))

private theorem list_cons_cases_computable {α β γ : Type}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {L : α → List β} {g : α → γ} {h : α → β × List β → γ}
    (hL : Computable L) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a => match L a with | [] => g a | b :: bs => h a (b, bs)) := by
  refine (Computable.option_casesOn
    (Primrec.list_head?.to_comp.comp hL) hg
    (hh.comp Computable.fst (Computable.snd.pair
      (Primrec.list_tail.to_comp.comp (hL.comp Computable.fst)))).to₂).of_eq ?_
  intro a
  cases h : L a <;> simp [h]

private theorem samePrefix_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable (fun z : ℕ × ℕ × ℕ => samePrefix S z.1 z.2.1 z.2.2) :=
  Primrec.eq.decide.to_comp.comp
    ((oracleWord_computable hS).comp (Computable.fst.comp Computable.snd) Computable.fst)
    ((oracleWord_computable hS).comp (Computable.snd.comp Computable.snd) Computable.fst)

private theorem childShift_computable : Computable childShift :=
  (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp frame_level_computable (Computable.const 3))
    frame_epoch_computable)

private theorem launch_computable :
    Computable (fun z : ℕ × ℕ × Frame => launch z.1 z.2.1 z.2.2) := by
  have hf : Computable (fun z : ℕ × ℕ × Frame => z.2.2) :=
    Computable.snd.comp Computable.snd
  exact frame_mk_computable (Primrec.succ.to_comp.comp Computable.fst)
    (Primrec.succ.to_comp.comp (frame_level_computable.comp hf))
    (Primrec.nat_sub.to_comp.comp (frame_depth_computable.comp hf) (Computable.const 1))
    (Primrec.nat_add.to_comp.comp (frame_goal_computable.comp hf) (childShift_computable.comp hf))
    (Primrec.nat_max.to_comp.comp (frame_floor_computable.comp hf)
      (Computable.fst.comp Computable.snd))
    (Computable.const 0) (Computable.const 0) (Computable.const []) (Computable.const none)
    (Computable.const none) (Computable.const false)

private theorem payload_computable : Computable₂ payload := by
  have hrep : Computable (fun n : ℕ => List.replicate n false) := by
    refine (Computable.nat_rec Computable.id (Computable.const ([] : List Bool))
      (Computable.list_cons.comp (Computable.const false)
        (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change Nat.rec ([] : BinaryString) (fun _ L => false :: L) n = List.replicate n false at ih
      change false :: Nat.rec ([] : BinaryString) (fun _ L => false :: L) n = List.replicate (n+1) false
      rw [List.replicate_succ, ih]
  exact (Computable.list_cons.comp (Computable.const true)
    (Computable.snd.comp (bits_computable.comp
      (frame_goal_computable.comp Computable.fst) Computable.snd))).pair
    (hrep.comp (frame_floor_computable.comp Computable.fst))

set_option maxHeartbeats 1000000 in
private theorem frame_update_computable {α : Type} [Primcodable α]
    {f : α → Frame} {e k : α → ℕ} {w : α → List (ℕ × ℕ)}
    {t : α → Option (ℕ × ℕ)} {j : α → Option ℕ} {b : α → Bool}
    (hf : Computable f) (he : Computable e) (hk : Computable k) (hw : Computable w)
    (ht : Computable t) (hj : Computable j) (hb : Computable b) :
    Computable (fun a => { f a with
        epoch := e a
        count := k a
        saved := w a
        trial := t a
        leafIndex := j a
        fired := b a }) :=
  frame_mk_computable (frame_id_computable.comp hf) (frame_level_computable.comp hf)
    (frame_depth_computable.comp hf) (frame_goal_computable.comp hf) (frame_floor_computable.comp hf)
    he hk hw ht hj hb

set_option maxHeartbeats 1000000 in
private theorem finish_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable₂ (finish S) := by
  let A := ℕ × List Frame
  let B := A × (Frame × List Frame)
  let C := B × (ℕ × ℕ)
  have htail : Computable (fun z : C => z.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hf : Computable (fun z : C => z.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hs : Computable (fun z : C => z.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hu : Computable (fun z : C => z.2.2) := Computable.snd.comp Computable.snd
  have ht : Computable (fun z : C => z.2.1) := Computable.fst.comp Computable.snd
  have he := frame_epoch_computable.comp hf
  have hk := frame_count_computable.comp hf
  have hw := frame_saved_computable.comp hf
  have hj := frame_leafIndex_computable.comp hf
  have hb := frame_fired_computable.comp hf
  have hy := frame_update_computable hf he (Primrec.succ.to_comp.comp hk)
    (Computable.list_cons.comp (hu.pair hs) hw) (Computable.const none) hj hb
  have hn := frame_update_computable hf (Primrec.succ.to_comp.comp he)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk) hw (Computable.const none) hj hb
  have htest := (samePrefix_computable hS).comp (hu.pair (ht.pair hs))
  have hcond := Computable.list_cons.comp (Computable.cond htest hy hn) htail
  have hl : Computable (fun z : B =>
      match z.2.1.trial with
      | none => z.1.2
      | some (start,use) =>
        if samePrefix S use start z.1.1 then
          ({ z.2.1 with
            count := z.2.1.count + 1
            saved := (use,z.1.1) :: z.2.1.saved
            trial := none } : Frame) :: z.2.2
        else
          ({ z.2.1 with
            count := 2 * z.2.1.count
            epoch := z.2.1.epoch + 1
            trial := none } : Frame) :: z.2.2) := by
    refine (Computable.option_casesOn
      (frame_trial_computable.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.fst) hcond.to₂).of_eq ?_
    intro z
    cases h : z.2.1.trial with
    | none => simp [h]
    | some w => rcases w with ⟨t,u⟩; cases hv : samePrefix S u t z.1.1 <;> simp [h, hv]
  refine (list_cons_cases_computable (Computable.snd : Computable (fun z : A => z.2))
    (Computable.const []) hl.to₂).of_eq ?_
  intro z
  rcases z with ⟨s,L⟩
  cases L <;> rfl

private abbrev RunState := (ℕ × ℕ) × List Frame
private abbrev StepOut := (ℕ × ℕ) × List Frame × Option (BinaryString × BinaryString)

private abbrev leafVisible (c : Code) (s : ℕ) (out : BinaryString × BinaryString) : Prop :=
  Encodable.encode c < s ∧ Encodable.encode out.2 < s ∧
    Code.evaln s c (Encodable.encode out.1) = some (Encodable.encode out.2)

private theorem leafVisible_computable {α : Type} [Primcodable α]
    {c : α → Code} {s : α → ℕ} {a : α → BinaryString × BinaryString}
    (hc : Computable c) (hs : Computable s) (ha : Computable a) :
    Computable (fun z => decide (leafVisible (c z) (s z) (a z))) := by
  have he := Primrec.encode.to_comp.comp hc
  have hp := Primrec.encode.to_comp.comp (Computable.fst.comp ha)
  have hq := Primrec.encode.to_comp.comp (Computable.snd.comp ha)
  have hv := Code.primrec_evaln.to_comp.comp ((hs.pair hc).pair hp)
  refine (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp he hs)
    (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp hq hs)
      (Primrec.eq.decide.to_comp.comp hv (Computable.option_some_iff.mpr hq)))).of_eq ?_
  intro z
  simp [leafVisible]

private theorem natPow_computable : Computable₂ (fun x y : ℕ => x ^ y) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp

private abbrev SavedArgs := (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)

private def savedArgs (z : SavedArgs) : ℕ × ℕ × ℕ := (z.2.1, z.2.2, z.1.1)

private theorem savedArgs_computable : Computable savedArgs :=
  (Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.fst))

private theorem savedTest_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable (fun z : SavedArgs => !(samePrefix S z.2.1 z.2.2 z.1.1)) := by
  change Computable (Bool.not ∘ (fun z : ℕ × ℕ × ℕ => samePrefix S z.1 z.2.1 z.2.2) ∘ savedArgs)
  exact Primrec.not.to_comp.comp ((samePrefix_computable hS).comp savedArgs_computable)

private abbrev SavedList := ℕ × List (ℕ × ℕ)

private def savedTest (S : ℕ → List ℕ) (z : SavedList) (w : ℕ × ℕ) : Bool :=
  !samePrefix S w.1 w.2 z.1

private theorem savedTest2_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable₂ (savedTest S) :=
  savedTest_computable hS

private theorem savedProj_computable : Computable (@Prod.snd ℕ (List (ℕ × ℕ))) :=
  Computable.snd

private def savedAll (S : ℕ → List ℕ) (z : SavedList) : Bool :=
  List.all z.2 (savedTest S z)

private theorem savedAllAux_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable (savedAll S) := by
  unfold savedAll
  exact all_computable savedProj_computable (savedTest2_computable hS)
private abbrev StepArgs := Code × ℕ × RunState
private abbrev HeadArgs := StepArgs × (Frame × List Frame)
private abbrev HeadIndex := HeadArgs × ℕ

private abbrev stepCode (z : HeadArgs) : Code := z.1.1
private abbrev stepStage (z : HeadArgs) : ℕ := z.1.2.1
private abbrev stepCursor (z : HeadArgs) : ℕ × ℕ := z.1.2.2.1
private abbrev stepStack (z : HeadArgs) : List Frame := z.1.2.2.2
private abbrev stepFrame (z : HeadArgs) : Frame := z.2.1
private abbrev stepRest (z : HeadArgs) : List Frame := z.2.2

private theorem stepCode_computable : Computable stepCode :=
  Computable.fst.comp Computable.fst

private theorem stepStage_computable : Computable stepStage :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)

private theorem stepCursor_computable : Computable stepCursor :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))

private theorem stepStack_computable : Computable stepStack :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))

private theorem stepFrame_computable : Computable stepFrame :=
  Computable.fst.comp Computable.snd

private theorem stepRest_computable : Computable stepRest :=
  Computable.snd.comp Computable.snd

private def stepStay (z : HeadArgs) : StepOut := (stepCursor z, stepStack z, none)

private def stepPop (S : ℕ → List ℕ) (z : HeadArgs) : StepOut :=
  (stepCursor z, finish S (stepStage z) (stepRest z), none)

private def stepPrint (z : HeadArgs) : StepOut :=
  let f := stepFrame z
  let j := allocIndex (stepCursor z) f.goal
  ((j+1, f.goal), { f with leafIndex := some j } :: stepRest z, some (payload f j))

private def stepVisible (S : ℕ → List ℕ) (z : HeadArgs) (j : ℕ) : StepOut :=
  if leafVisible (stepCode z) (stepStage z) (payload (stepFrame z) j) then stepPop S z else stepStay z

private def stepLeaf (S : ℕ → List ℕ) (z : HeadArgs) : StepOut :=
  (stepFrame z).leafIndex.casesOn (stepPrint z) (stepVisible S z)

private def stepWait (S : ℕ → List ℕ) (z : HeadArgs) : StepOut :=
  cond ((stepFrame z).saved.all (fun w => !samePrefix S w.1 w.2 (stepStage z)))
    (stepPop S z) (stepStay z)

private def stepFire (z : HeadArgs) : StepOut :=
  (stepCursor z, { stepFrame z with fired := true } :: stepRest z, some (marker (stepFrame z).id, []))

private def stepQuery (z : HeadArgs) : ℕ :=
  Nat.pair (Encodable.encode (stepCode z)) (Encodable.encode (marker (stepFrame z).id))

private def stepTrial (z : HeadArgs) (u : ℕ) : Frame :=
  { stepFrame z with trial := some (stepStage z,u) }

private def stepPush (z : HeadArgs) (u : ℕ) : StepOut :=
  let p := stepTrial z u
  (stepCursor z, launch (stepStage z) u p :: p :: stepRest z, none)

private def stepDescend (R : ℕ → ℕ → ℕ → Bool) (z : HeadArgs) : StepOut :=
  ((List.range (stepStage z + 1)).find? (R (stepStage z) (stepQuery z))).casesOn
    (stepStay z) (stepPush z)

private def stepHead (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (z : HeadArgs) : StepOut :=
  cond (decide ((stepFrame z).depth = 0)) (stepLeaf S z)
    (cond (stepFrame z).fired (stepWait S z)
      (cond (decide ((stepFrame z).count = 2 ^ childShift (stepFrame z))) (stepFire z)
        (stepDescend R z)))

private theorem stepStay_computable : Computable stepStay :=
  stepCursor_computable.pair (stepStack_computable.pair (Computable.const none))

private theorem stepPop_computable {S : ℕ → List ℕ} (hS : Computable S) : Computable (stepPop S) :=
  stepCursor_computable.pair
    (((finish_computable hS).comp stepStage_computable stepRest_computable).pair
      (Computable.const none))

private theorem stepPrint_computable : Computable stepPrint := by
  have hf := stepFrame_computable
  have hg := frame_goal_computable.comp hf
  have hj := allocIndex_computable.comp stepCursor_computable hg
  have hnew := frame_update_computable hf (frame_epoch_computable.comp hf)
    (frame_count_computable.comp hf) (frame_saved_computable.comp hf)
    (frame_trial_computable.comp hf) (Computable.option_some_iff.mpr hj)
    (frame_fired_computable.comp hf)
  exact ((Primrec.succ.to_comp.comp hj).pair hg).pair
    ((Computable.list_cons.comp hnew stepRest_computable).pair
      (Computable.option_some_iff.mpr (payload_computable.comp hf hj)))

private theorem stepVisible_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable₂ (stepVisible S) := by
  refine (Computable.cond
    (leafVisible_computable (stepCode_computable.comp Computable.fst)
      (stepStage_computable.comp Computable.fst)
      (payload_computable.comp (stepFrame_computable.comp Computable.fst) Computable.snd))
    ((stepPop_computable hS).comp Computable.fst)
    (stepStay_computable.comp Computable.fst)).of_eq ?_
  intro z
  simp [stepVisible, Bool.cond_eq_ite]

private theorem stepLeaf_computable {S : ℕ → List ℕ} (hS : Computable S) : Computable (stepLeaf S) :=
  Computable.option_casesOn (frame_leafIndex_computable.comp stepFrame_computable)
    stepPrint_computable (stepVisible_computable hS)

private def stepSavedArgs (z : HeadArgs) : SavedList := (stepStage z, (stepFrame z).saved)

private theorem stepSavedArgs_computable : Computable stepSavedArgs :=
  stepStage_computable.pair (frame_saved_computable.comp stepFrame_computable)

private theorem stepSaved_computable {S : ℕ → List ℕ} (hS : Computable S) :
    Computable (savedAll S ∘ stepSavedArgs) :=
  (savedAllAux_computable hS).comp stepSavedArgs_computable

private theorem stepWait_computable {S : ℕ → List ℕ} (hS : Computable S) : Computable (stepWait S) :=
  Computable.cond (stepSaved_computable hS) (stepPop_computable hS) stepStay_computable

private theorem stepFire_computable : Computable stepFire := by
  have hf := stepFrame_computable
  have hnew := frame_update_computable hf (frame_epoch_computable.comp hf)
    (frame_count_computable.comp hf) (frame_saved_computable.comp hf)
    (frame_trial_computable.comp hf) (frame_leafIndex_computable.comp hf) (Computable.const true)
  exact stepCursor_computable.pair
    ((Computable.list_cons.comp hnew stepRest_computable).pair
      (Computable.option_some_iff.mpr
        ((marker_computable.comp (frame_id_computable.comp hf)).pair
          (Computable.const ([] : BinaryString)))))

private theorem stepQuery_computable : Computable stepQuery :=
  Primrec₂.natPair.to_comp.comp (Primrec.encode.to_comp.comp stepCode_computable)
    (Primrec.encode.to_comp.comp (marker_computable.comp (frame_id_computable.comp stepFrame_computable)))

private theorem stepTrial_computable : Computable₂ stepTrial := by
  have hf : Computable (fun z : HeadIndex => stepFrame z.1) :=
    stepFrame_computable.comp Computable.fst
  exact frame_update_computable hf (frame_epoch_computable.comp hf)
    (frame_count_computable.comp hf) (frame_saved_computable.comp hf)
    (Computable.option_some_iff.mpr ((stepStage_computable.comp Computable.fst).pair Computable.snd))
    (frame_leafIndex_computable.comp hf) (frame_fired_computable.comp hf)

private def stepLaunchArgs (z : HeadIndex) : ℕ × ℕ × Frame :=
  (stepStage z.1, z.2, stepTrial z.1 z.2)

private theorem stepLaunchArgs_computable : Computable stepLaunchArgs :=
  (stepStage_computable.comp Computable.fst).pair
    (Computable.snd.pair stepTrial_computable)

private theorem stepChild_computable :
    Computable (fun z : HeadIndex => launch (stepStage z.1) z.2 (stepTrial z.1 z.2)) := by
  change Computable ((fun z : ℕ × ℕ × Frame => launch z.1 z.2.1 z.2.2) ∘ stepLaunchArgs)
  exact launch_computable.comp stepLaunchArgs_computable

private theorem stepPush_computable : Computable₂ stepPush :=
  (stepCursor_computable.comp Computable.fst).pair
    ((Computable.list_cons.comp stepChild_computable
      (Computable.list_cons.comp stepTrial_computable (stepRest_computable.comp Computable.fst))).pair
      (Computable.const none))

private def stepOracleArgs (z : HeadIndex) : ℕ × ℕ × ℕ :=
  (stepStage z.1, stepQuery z.1, z.2)

private theorem stepOracleArgs_computable : Computable stepOracleArgs :=
  (stepStage_computable.comp Computable.fst).pair
    ((stepQuery_computable.comp Computable.fst).pair Computable.snd)

private theorem stepPredicate_computable {R : ℕ → ℕ → ℕ → Bool}
    (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable₂ (fun (z : HeadArgs) u => R (stepStage z) (stepQuery z) u) := by
  change Computable ((fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2) ∘ stepOracleArgs)
  exact hR.comp stepOracleArgs_computable

private theorem stepDescend_computable {R : ℕ → ℕ → ℕ → Bool}
    (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (stepDescend R) :=
  Computable.option_casesOn
    (boundedFind_computable (stepPredicate_computable hR)
      (Primrec.succ.to_comp.comp stepStage_computable))
    stepStay_computable stepPush_computable

private theorem stepFull_computable :
    Computable (fun z : HeadArgs => decide ((stepFrame z).count = 2 ^ childShift (stepFrame z))) :=
  Primrec.eq.decide.to_comp.comp (frame_count_computable.comp stepFrame_computable)
    (natPow_computable.comp (Computable.const 2) (childShift_computable.comp stepFrame_computable))

private theorem stepHead_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool}
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (stepHead S R) :=
  Computable.cond
    (Primrec.eq.decide.to_comp.comp (frame_depth_computable.comp stepFrame_computable)
      (Computable.const 0))
    (stepLeaf_computable hS)
    (Computable.cond (frame_fired_computable.comp stepFrame_computable) (stepWait_computable hS)
      (Computable.cond stepFull_computable stepFire_computable (stepDescend_computable hR)))

private theorem runStep_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool}
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (fun z : StepArgs => runStep S R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  refine (list_cons_cases_computable
    (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable (fun z : StepArgs => z.2.2.2))
    ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
      (Computable.const (([], none) : List Frame × Option (BinaryString × BinaryString))))
    (stepHead_computable hS hR).to₂).of_eq ?_
  rintro ⟨c,s,b,L⟩
  cases L with
  | nil => rfl
  | cons f rest =>
    simp only [runStep, stepHead, stepLeaf, stepWait, stepFire, stepDescend, stepPrint,
      stepVisible, stepPop, stepStay, stepPush, stepTrial, stepQuery, stepFrame, stepCode,
      stepStage, stepCursor, stepStack, stepRest, Bool.cond_eq_ite, decide_eq_true_eq]
    by_cases h : f.depth = 0
    · cases f.leafIndex <;> simp [h]
    · cases f.fired
      · by_cases hf : f.count = 2 ^ childShift f
        · simp [h, hf]
        · cases (List.range (s+1)).find? (R s
              (Nat.pair (Encodable.encode c) (Encodable.encode (marker f.id)))) <;>
            simp [h, hf]
      · simp [h]
private def packedStep (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (z : StepArgs) : StepOut :=
  runStep S R z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem packedStep_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool}
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (packedStep S R) :=
  runStep_computable hS hR

private def stepState (out : StepOut) : RunState := (out.1,out.2.1)

private theorem stepState_computable : Computable stepState :=
  Computable.fst.pair (Computable.fst.comp Computable.snd)

private def stepEvent (out : StepOut) : Option (BinaryString × BinaryString) := out.2.2

private theorem stepEvent_computable : Computable stepEvent :=
  Computable.snd.comp Computable.snd

private def runInitial (M : ℕ) (c : Code) : RunState :=
  ((0,0), [⟨0, 0, (M + 1) * 2^(Encodable.encode c + 5), 3, 0, 0, 0, [], none, none, false⟩])

private theorem run_depth_computable (M : ℕ) :
    Computable (fun c : Code => (M+1) * 2^(Encodable.encode c + 5)) := by
  have hc : Computable (Encodable.encode : Code → ℕ) := Primrec.encode.to_comp
  have he := Primrec.nat_add.to_comp.comp hc (Computable.const 5)
  have hp := natPow_computable.comp (Computable.const 2) he
  exact Primrec.nat_mul.to_comp.comp (Computable.const (M+1)) hp

private theorem run_root_computable (M : ℕ) :
    Computable (fun c : Code => (⟨0, 0, (M + 1) * 2^(Encodable.encode c + 5), 3, 0, 0, 0, [], none, none, false⟩ : Frame)) :=
  frame_mk_computable (Computable.const 0) (Computable.const 0) (run_depth_computable M)
    (Computable.const 3) (Computable.const 0) (Computable.const 0) (Computable.const 0)
    (Computable.const []) (Computable.const none) (Computable.const none) (Computable.const false)

private theorem run_initial_computable (M : ℕ) : Computable (runInitial M) :=
  (Computable.const ((0,0) : ℕ × ℕ)).pair
    (Computable.list_cons.comp (run_root_computable M) (Computable.const []))

private def runIter (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool)
    (a : Code × ℕ) (y : ℕ × RunState) : RunState :=
  stepState (packedStep S R (a.1,y))

private def runIterArgs (z : (Code × ℕ) × (ℕ × RunState)) : StepArgs := (z.1.1,z.2)

private theorem runIterArgs_computable : Computable runIterArgs :=
  (Computable.fst.comp Computable.fst).pair Computable.snd

private theorem run_iter_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool}
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable₂ (runIter S R) :=
  stepState_computable.comp ((packedStep_computable hS hR).comp runIterArgs_computable)

private def runByRec (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ) (c : Code) (n : ℕ) :
    RunState :=
  Nat.rec (runInitial M c) (fun y st => runIter S R (c,n) (y,st)) n

private theorem runByRec_eq (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ) (c : Code) (n : ℕ) :
    runByRec S R M c n = run S R M c n := by
  induction n with
  | zero => rfl
  | succ s ih =>
    change runIter S R (c,s) (s, runByRec S R M c s) = run S R M c (s+1)
    rw [ih]
    rfl

private theorem runByRec_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable₂ (runByRec S R M) :=
  Computable.nat_rec Computable.snd ((run_initial_computable M).comp Computable.fst)
    (run_iter_computable hS hR)

private theorem run_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable₂ (run S R M) :=
  (runByRec_computable M hS hR).of_eq (fun z : Code × ℕ => runByRec_eq S R M z.1 z.2)

private def eventArgs (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ) (z : Code × ℕ) : StepArgs :=
  (z.1, z.2, run S R M z.1 z.2)

private def eventTailArgs (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ)
    (z : Code × ℕ) : ℕ × RunState :=
  (z.2, run S R M z.1 z.2)

private theorem eventTailArgs_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (eventTailArgs S R M) :=
  Computable.snd.pair (run_computable M hS hR)

private theorem eventArgs_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (eventArgs S R M) :=
  Computable.fst.pair (eventTailArgs_computable M hS hR)

private def eventStep (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ) :
    Code × ℕ → StepOut :=
  packedStep S R ∘ eventArgs S R M

private theorem eventStep_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable (eventStep S R M) :=
  (packedStep_computable hS hR).comp (eventArgs_computable M hS hR)

private theorem eventLog_computable {S : ℕ → List ℕ} {R : ℕ → ℕ → ℕ → Bool} (M : ℕ)
    (hS : Computable S) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    Computable₂ (eventLog S R M) := by
  change Computable (stepEvent ∘ eventStep S R M)
  exact stepEvent_computable.comp (eventStep_computable M hS hR)


private def completed (S : ℕ → List ℕ) (c : Code) (s : ℕ) (f : Frame) : Prop :=
  (f.depth = 0 ∧ ∃ j, f.leafIndex = some j ∧ visible c s (payload f j)) ∨
    (f.depth ≠ 0 ∧ f.fired = true ∧ f.saved.all (fun w => !samePrefix S w.1 w.2 s) = true)

private theorem step_of_completed {S R c s b f L} (h : completed S c s f) :
    runStep S R c s b (f::L) = (b,finish S s L,none) := by
  rcases h with ⟨h₀,j,hj,hv⟩ | ⟨h₀,hf,ha⟩
  · simp [runStep,h₀,hj,hv]
  · simp [runStep,h₀,hf,ha]

private theorem waitingLeaf {S R c s b f L j} (h₀ : f.depth = 0)
    (hj : f.leafIndex = some j) (hn : ¬ completed S c s f) :
    runStep S R c s b (f::L) = (b,f::L,none) := by
  have hv : ¬ visible c s (payload f j) := fun h => hn (.inl ⟨h₀,j,hj,h⟩)
  simp [runStep,h₀,hj,hv]

private theorem waitingBranch {S R c s b f L} (h₀ : f.depth ≠ 0)
    (hf : f.fired = true) (hn : ¬ completed S c s f) :
    runStep S R c s b (f::L) = (b,f::L,none) := by
  have ha : f.saved.all (fun w => !samePrefix S w.1 w.2 s) ≠ true :=
    fun h => hn (.inr ⟨h₀,hf,h⟩)
  simp [runStep,h₀,hf,ha]

private theorem run_next {S R M c s b L} (h : run S R M c s = (b,L)) :
    let out := runStep S R c s b L
    run S R M c (s+1) = (out.1,out.2.1) := by
  simp only [run,h]

private theorem run_waiting {S R M c s b f L} (hr : run S R M c s = (b,f::L))
    (hw : ∀ t ≥ s, ¬ completed S c t f → runStep S R c t b (f::L) = (b,f::L,none))
    (hv : ∃ t ≥ s, completed S c t f) :
    ∃ t ≥ s, run S R M c t = (b,f::L) ∧ completed S c t f := by
  obtain ⟨v,hv⟩ := hv
  classical
  let P (t : ℕ) := s ≤ t ∧ completed S c t f
  have hex : ∃ t, P t := ⟨v,hv⟩
  let t := Nat.find hex
  have hchoose : P t := Nat.find_spec hex
  refine ⟨t,hchoose.1,?_,hchoose.2⟩
  have ht (k : ℕ) (hk : k ≤ t-s) : run S R M c (s+k) = (b,f::L) := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      have hskt : s+k < t := by have := hchoose.1; omega
      have hn : ¬ completed S c (s+k) f := fun hn =>
        Nat.find_min hex hskt ⟨Nat.le_add_right s k,hn⟩
      have hj := run_next (ih (by omega))
      simpa only [Nat.add_succ,hw _ (Nat.le_add_right s k) hn] using hj
  have he : s + (t-s) = t := by have := hchoose.1; omega
  simpa only [he] using ht (t-s) le_rfl

private theorem eventually_visible {c p q} (h : Encodable.encode q ∈ Code.eval c (Encodable.encode p)) :
    ∃ k, ∀ s ≥ k, visible c s (p,q) := by
  obtain ⟨v,hv⟩ := Code.evaln_complete.mp h
  refine ⟨max v (max (Encodable.encode c + 1) (Encodable.encode q + 1)),fun s hs => ?_⟩
  exact ⟨(Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hs)),
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hs)),
    Code.evaln_mono ((le_max_left _ _).trans hs) hv⟩

private theorem readyLeaf_completes {S R M c s b f L j}
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i))
    (hr : run S R M c s = (b,f::L)) (h₀ : f.depth = 0) (hj : f.leafIndex = some j) :
    ∃ t ≥ s, run S R M c t = (b,f::L) ∧ completed S c t f := by
  have hm : f ∈ (run S R M c s).2 := by simp [hr]
  obtain ⟨w,_,_,hw⟩ := (trace_run s f hm).2.1 j hj
  have he := (eval_of_log hfix _ _).mpr ⟨w,_,_,hw,rfl,rfl⟩
  obtain ⟨k,hk⟩ := eventually_visible he
  exact run_waiting hr (fun _ _ => waitingLeaf h₀ hj)
    ⟨max s k,le_max_left _ _,.inl ⟨h₀,j,hj,hk _ (le_max_right _ _)⟩⟩

private theorem stable_samePrefix {S : ℕ → List ℕ} (hS : Computable S)
    (hmono : Monotone (fun s => (S s).toFinset)) (u : ℕ) :
    ∃ k, ∀ s t, k ≤ s → k ≤ t → ∀ v ≤ u, samePrefix S v s t = true := by
  let A : Set ℕ := { x | ∃ s, x ∈ S s }
  have henum : IsEnumeration S A := ⟨hS,hmono,fun _ => Iff.rfl⟩
  obtain ⟨k,hk⟩ := enum_stable henum u
  refine ⟨k,fun s t hs ht v hv => samePrefix_iff.mpr (fun x hx => ?_)⟩
  exact (hk s hs x (hx.trans_le hv)).trans (hk t ht x (hx.trans_le hv)).symm

private theorem answered_eventually_changes {S : ℕ → List ℕ}
    (hmono : Monotone (fun s => (S s).toFinset))
    {R : ℕ → ℕ → ℕ → Bool}
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    {a m u t : ℕ} (hR : R a m u = true) (hm : halts m) (hat : a ≤ t)
    (hpre : samePrefix S u a t = true) :
    ∃ k, ∀ v ≥ k, samePrefix S u t v = false := by
  have hn : ¬ ∀ v ≥ a, ∀ x < u, x ∈ S v ↔ x ∈ S a := fun h => hsound a m u hR h hm
  push_neg at hn
  obtain ⟨v,hv,x,hxu,hx⟩ := hn
  have hm' {s t x} (h : s ≤ t) (hx : x ∈ S s) : x ∈ S t :=
    List.mem_toFinset.mp (hmono h (List.mem_toFinset.mpr hx))
  have hx' : x ∈ S v ∧ x ∉ S a := by
    rcases hx with h | h
    · exact h
    · exact False.elim (h.1 (hm' hv h.2))
  have hxt : x ∉ S t := fun h => hx'.2 ((samePrefix_iff.mp hpre x hxu).mpr h)
  refine ⟨v,fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  exact fun h => hxt ((samePrefix_iff.mp h x hxu).mpr (hm' hw hx'.1))

private theorem list_eventually_all {α : Type} (L : List α) (p : ℕ → α → Bool)
    (h : ∀ a ∈ L, ∃ k, ∀ s ≥ k, p s a = true) :
    ∃ k, ∀ s ≥ k, L.all (p s) = true := by
  induction L with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨v,hv⟩ := h a (by simp)
    obtain ⟨w,hw⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨max v w,fun s hs => by
      simp [hv s ((le_max_left _ _).trans hs),hw s ((le_max_right _ _).trans hs)]⟩

private theorem firedBranch_completes {S R M c s b f L}
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i))
    (hmono : Monotone (fun s => (S s).toFinset))
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    (hr : run S R M c s = (b,f::L)) (h₀ : f.depth ≠ 0) (hf : f.fired = true) :
    ∃ t ≥ s, run S R M c t = (b,f::L) ∧ completed S c t f := by
  have hm : f ∈ (run S R M c s).2 := by simp [hr]
  have h := trace_run s f hm
  obtain ⟨t,ht,he⟩ := h.1.mp hf
  have hh : halts (query c f) := (event_halts_iff hfix _).mpr ⟨t,[],he⟩
  have hchange (w : ℕ × ℕ) (hw : w ∈ f.saved) :
      ∃ k, ∀ v ≥ k, (!samePrefix S w.1 w.2 v) = true := by
    rcases w with ⟨u,t⟩
    obtain ⟨a,_,_,hat,_,hR,hp⟩ := h.2.2 u t hw
    obtain ⟨k,hk⟩ := answered_eventually_changes hmono hsound hR hh hat hp
    exact ⟨k,fun v hv => by simp [hk v hv]⟩
  obtain ⟨k,hk⟩ := list_eventually_all f.saved (fun v w => !samePrefix S w.1 w.2 v) hchange
  exact run_waiting hr (fun _ _ => waitingBranch h₀ hf)
    ⟨max s k,le_max_left _ _,.inr ⟨h₀,hf,hk _ (le_max_right _ _)⟩⟩


private theorem sameFrame_trans {f g h : Frame} (hfg : sameFrame f g) (hgh : sameFrame g h) :
    sameFrame f h :=
  ⟨hfg.1.trans hgh.1,hfg.2.1.trans hgh.2.1,hfg.2.2.1.trans hgh.2.2.1,
    hfg.2.2.2.1.trans hgh.2.2.2.1,hfg.2.2.2.2.trans hgh.2.2.2.2⟩

private theorem Links.depth_lt {R c D f L}
    (h : Links R c D f L) {p : Frame} (hp : p ∈ L) : f.depth < p.depth := by
  induction h with
  | root => simp at hp
  | cons h _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · have hd := h.nextDepth; omega
    · have ht := ih hp
      have hd := h.nextDepth; omega

private theorem finish_cons {S s} (f : Frame) (L : List Frame) :
    ∃ g, finish S s (f::L) = g::L ∧ sameFrame g f := by
  cases ht : f.trial with
  | none => exact ⟨f,by simp [finish,ht],sameFrame_refl f⟩
  | some w =>
    rcases w with ⟨a,u⟩
    cases hp : samePrefix S u a s
    · refine ⟨{f with count := 2*f.count, epoch := f.epoch+1, trial := none},?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
      simp [finish,ht,hp]
    · refine ⟨{f with count := f.count+1, saved := (u,s)::f.saved, trial := none},?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
      simp [finish,ht,hp]

private def Resident (f : Frame) (L stk : List Frame) : Prop :=
  ∃ pre g, stk = pre ++ g :: L ∧ sameFrame g f

private theorem resident_finish {S s f L pre g}
    (h : sameFrame g f) :
    Resident f L (finish S s (pre ++ g::L)) := by
  cases pre with
  | nil =>
    obtain ⟨g',hg',hs⟩ := finish_cons (S := S) (s := s) g L
    exact ⟨[],g',hg',sameFrame_trans hs h⟩
  | cons p pre =>
    obtain ⟨p',hp',_⟩ := finish_cons (S := S) (s := s) p (pre ++ g::L)
    exact ⟨p'::pre,g,hp',h⟩

private theorem Move.resident {S R c s st out} (hm : Move S R c s st out)
    {f L} (hr : Resident f L st.2)
    (hn : ∀ b g, st = (b,g::L) → sameFrame g f → ¬ completed S c s g) :
    Resident f L out.2.1 := by
  cases hm with
  | idle => exact hr
  | @printLeaf b p K h₀ hj =>
    obtain ⟨pre,g,he,hg⟩ := hr
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨[],_,rfl,sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hg⟩
    | cons a pre =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨_::pre,g,rfl,hg⟩
  | @fire b p K h₀ hf hk =>
    obtain ⟨pre,g,he,hg⟩ := hr
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨[],_,rfl,sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hg⟩
    | cons a pre =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨_::pre,g,rfl,hg⟩
  | @push b p K u h₀ hf hk hu =>
    obtain ⟨pre,g,he,hg⟩ := hr
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨[_],_,rfl,sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hg⟩
    | cons a pre =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨_::_::pre,g,rfl,hg⟩
  | @popLeaf b p K j h₀ hj hv =>
    obtain ⟨pre,g,he,hg⟩ := hr
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact False.elim (hn b _ rfl hg (.inl ⟨h₀,j,hj,hv⟩))
    | cons a pre =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact resident_finish hg
  | @popBranch b p K h₀ hf ha =>
    obtain ⟨pre,g,he,hg⟩ := hr
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact False.elim (hn b _ rfl hg (.inr ⟨h₀,hf,ha⟩))
    | cons a pre =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact resident_finish hg

private def CanComplete (S : ℕ → List ℕ) (R : ℕ → ℕ → ℕ → Bool) (M : ℕ)
    (c : Code) (s : ℕ) (f : Frame) (L : List Frame) : Prop :=
  ∃ t ≥ s, ∃ b g, run S R M c t = (b,g::L) ∧ sameFrame g f ∧ completed S c t g

private theorem resident_run {S R M c s b f L} (hr : run S R M c s = (b,f::L))
    (hn : ¬ CanComplete S R M c s f L) :
    ∀ t ≥ s, Resident f L (run S R M c t).2 := by
  intro t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => exact ⟨[],f,congrArg Prod.snd hr,sameFrame_refl f⟩
  | succ k ih =>
    exact (run_move (s+k)).resident (ih (Nat.le_add_right s k)) (fun b g hr hg hc =>
      hn ⟨s+k,Nat.le_add_right s k,b,g,hr,hg,hc⟩)

private theorem reach_resident {S R M c f L}
    (ih : ∀ d < f.depth, ∀ s b p K, p.depth = d →
      run S R M c s = (b,p::K) → CanComplete S R M c s p K)
    {s : ℕ} (h : Resident f L (run S R M c s).2) :
    ∃ t ≥ s, ∃ b g, run S R M c t = (b,g::L) ∧ sameFrame g f := by
  obtain ⟨pre,g,hstk,hg⟩ := h
  induction hn : pre.length using Nat.strong_induction_on generalizing s g pre with
  | h n step =>
    cases pre with
    | nil => exact ⟨s,le_rfl,_,g,Prod.ext rfl hstk,hg⟩
    | cons p pre =>
      have hr : run S R M c s = ((run S R M c s).1,p::(pre ++ g::L)) :=
        Prod.ext rfl hstk
      have hs := (run_shape_budget (S := S) (R := R) (M := M) (c := c) s).1
      rw [hstk] at hs
      have hd := hs.2.2.depth_lt (p := g) (List.mem_append_right _ (by simp))
      rw [hg.2.2.1] at hd
      obtain ⟨t,hst,b,q,ht,_,hc⟩ := ih p.depth hd s _ p _ rfl hr
      have he := run_next ht
      rw [step_of_completed hc] at he
      change run S R M c (t+1) = (b,finish S t (pre ++ g::L)) at he
      cases pre with
      | nil =>
        obtain ⟨g',hg',hf⟩ := finish_cons (S := S) (s := t) g L
        change run S R M c (t+1) = (b,finish S t (g::L)) at he
        rw [hg'] at he
        exact ⟨t+1,hst.trans (Nat.le_succ t),b,g',he,sameFrame_trans hf hg⟩
      | cons a pre =>
        obtain ⟨a',ha',_⟩ := finish_cons (S := S) (s := t) a (pre ++ g::L)
        change run S R M c (t+1) = (b,finish S t (a::(pre ++ g::L))) at he
        rw [ha'] at he
        have hl : (a'::pre).length < n := by simp at hn ⊢; omega
        obtain ⟨v,hv,b',v',hrv,hvg⟩ := step _ hl (s := t+1) (g := g)
          (pre := a'::pre) (congrArg Prod.snd he) hg rfl
        exact ⟨v,hst.trans ((Nat.le_succ t).trans hv),b',v',hrv,hvg⟩


private theorem Move.marker_next {S R c s st out} (h : Move S R c s st out)
    {i : ℕ} (hi : out.2.2 = some (marker i,[])) :
    ∃ b f L, st = (b,f::L) ∧ f.id = i ∧
      out.1 = b ∧ out.2.1 = {f with fired := true} :: L := by
  cases h with
  | idle => cases hi
  | @printLeaf b f L h₀ hj =>
    have he := (Prod.mk.inj (Option.some.inj hi)).1
    simp [payload, marker] at he
  | @fire b f L h₀ hf hk =>
    have he := (Prod.mk.inj (Option.some.inj hi)).1
    exact ⟨b,f,L,rfl,marker_prefix (he ▸ List.prefix_rfl),rfl,rfl⟩
  | push => cases hi
  | popLeaf => cases hi
  | popBranch => cases hi

private theorem resident_nonhalting {S R M c s b f L}
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i))
    (hmono : Monotone (fun s => (S s).toFinset))
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    (hr : run S R M c s = (b,f::L)) (h₀ : f.depth ≠ 0)
    (hn : ¬ CanComplete S R M c s f L) : ¬ halts (query c f) := by
  intro hh
  have hx : f.fired ≠ true := by
    intro hf
    obtain ⟨t,ht,hr',hc⟩ := firedBranch_completes hfix hmono hsound hr h₀ hf
    exact hn ⟨t,ht,b,f,hr',sameFrame_refl f,hc⟩
  obtain ⟨t,q,he⟩ := (event_halts_iff hfix _).mp hh
  have he' : eventLog S R M c t = some (marker f.id,[]) := by
    rcases event_geometry he with ⟨j,hm,rfl⟩ | ⟨w,hm,_,_⟩
    · exact he
    · simp [marker] at hm
  by_cases hst : s ≤ t
  · obtain ⟨pre,g,hg,hgf⟩ := resident_run hr hn t hst
    obtain ⟨b',p,K,ht,hid,hb,hK⟩ := (run_move t).marker_next he'
    cases pre with
    | nil =>
      rw [ht] at hg
      obtain ⟨rfl,rfl⟩ := List.cons.inj hg
      have hnext : run S R M c (t+1) = (b',{p with fired := true}::K) := Prod.ext hb hK
      obtain ⟨v,hv,hrv,hcv⟩ := firedBranch_completes hfix hmono hsound hnext
        (show p.depth ≠ 0 by rw [hgf.2.2.1]; exact h₀) rfl
      exact hn ⟨v,hst.trans ((Nat.le_succ t).trans hv),b',_,hrv,
        sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hgf,hcv⟩
    | cons a pre =>
      rw [ht] at hg
      obtain ⟨rfl,rfl⟩ := List.cons.inj hg
      have hs := (run_shape_budget (S := S) (R := R) (M := M) (c := c) t).1
      rw [ht] at hs
      have hlt := hs.2.2.id_lt (p := g) (List.mem_append_right _ (by simp))
      exact (Nat.ne_of_lt hlt) (hgf.1.trans hid.symm)
  · have hm : f ∈ (run S R M c s).2 := by simp [hr]
    have h := trace_run s f hm
    exact hx (h.1.mpr ⟨t,Nat.lt_of_not_ge hst,he'⟩)

private theorem find_use_le {p : ℕ → Bool} {s U : ℕ} (hU : U ≤ s) (hp : p U = true) :
    ∃ u ≤ U, (List.range (s+1)).find? p = some u := by
  have hm : U ∈ List.range (U+1) := List.mem_range.mpr (Nat.lt_succ_self U)
  obtain ⟨u,hu⟩ : ∃ u, (List.range (U+1)).find? p = some u := by
    cases hf : (List.range (U+1)).find? p with
    | some u => exact ⟨u,rfl⟩
    | none => exact False.elim (by
        have hf' := List.find?_eq_none.mp hf U hm
        simp [hp] at hf')
  refine ⟨u,Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hu)),?_⟩
  rw [show s+1 = (U+1) + (s-U) by omega,List.range_add,List.find?_append,hu]
  rfl

set_option maxHeartbeats 400000 in
private theorem complete_top {S R M c}
    (hS : Computable S) (hmono : Monotone (fun s => (S s).toFinset))
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    (hready : ∀ m, ¬ halts m → ∃ u s₀, ∀ s ≥ s₀, R s m u = true)
    (hfix : ∀ i, Code.eval c i = Nat.rfindOpt (eventResult (eventLog S R M) c i)) :
    ∀ d s b f L, f.depth = d → run S R M c s = (b,f::L) →
      CanComplete S R M c s f L := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s b f L hd hr
    by_cases h₀ : f.depth = 0
    · cases hj : f.leafIndex with
      | some j =>
        obtain ⟨t,ht,hr',hc⟩ := readyLeaf_completes hfix hr h₀ hj
        exact ⟨t,ht,b,f,hr',sameFrame_refl f,hc⟩
      | none =>
        let j := allocIndex b f.goal
        let f' := {f with leafIndex := some j}
        have hn : run S R M c (s+1) = ((j+1,f.goal),f'::L) := by
          have hstep : runStep S R c s b (f::L) = ((j+1,f.goal),f'::L,some (payload f j)) := by
            simp only [runStep, if_pos h₀, hj]
            rfl
          simpa only [hstep] using run_next hr
        obtain ⟨t,ht,hr',hc⟩ := readyLeaf_completes hfix hn h₀ rfl
        exact ⟨t,(Nat.le_succ s).trans ht,_,_,hr',⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · by_contra hn
      obtain ⟨U,a,ha⟩ := hready _ (resident_nonhalting hfix hmono hsound hr h₀ hn)
      obtain ⟨k,hk⟩ := stable_samePrefix hS hmono U
      let K := max s (max U (max a k))
      have hsK : s ≤ K := le_max_left _ _
      have hUK : U ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have haK : a ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hkK : k ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have ih' : ∀ d < f.depth, ∀ s b p L, p.depth = d →
          run S R M c s = (b,p::L) → CanComplete S R M c s p L := by
        simpa only [hd] using ih
      obtain ⟨t,ht,b',g,hg,hgf⟩ := reach_resident ih' (resident_run hr hn K hsK)
      have hcontr : ∀ (n t : ℕ) b' g, K ≤ t →
          run S R M c t = (b',g::L) → sameFrame g f → units g - g.count = n → False := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n step =>
          intro t b' g hKt hg hgf hn'
          have hgz : g.depth ≠ 0 := by rw [hgf.2.2.1]; exact h₀
          have hsg : s ≤ t := hsK.trans hKt
          have reject (r : ℕ) (htr : t ≤ r) (w : ℕ × ℕ) (p : Frame)
              (hp : run S R M c r = (w,p::L)) (hpf : sameFrame p f)
              (hf : p.fired = true) : False := by
            have hp₀ : p.depth ≠ 0 := by rw [hpf.2.2.1]; exact h₀
            obtain ⟨v,hv,hrv,hcv⟩ := firedBranch_completes hfix hmono hsound hp hp₀ hf
            exact hn ⟨v,hsg.trans (htr.trans hv),w,p,hrv,hpf,hcv⟩
          cases hf : g.fired with
          | true => exact reject t le_rfl b' g hg hgf hf
          | false =>
            by_cases hfull : g.count = units g
            · have hnext := run_next hg
              exact reject (t+1) (Nat.le_succ t) b' {g with fired := true}
                  (by simpa [runStep,hgz,hf,show g.count = 2^childShift g from hfull] using hnext)
                  (sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hgf) rfl
            · have hq : query c g = query c f := by simp [query,hgf.1]
              obtain ⟨u,hu,hfind⟩ := find_use_le (hUK.trans hKt) (ha t (haK.trans hKt))
              rw [← hq] at hfind
              unfold query at hfind
              let p := {g with trial := some (t,u)}
              let ch := launch t u p
              have hnext : run S R M c (t+1) = (b',ch::p::L) := by
                have h := run_next hg
                simpa only [runStep,hgz,hf,Bool.false_eq_true,if_false,
                  show g.count ≠ 2^childShift g from hfull,hfind,p,ch,query] using h
              have hch : ch.depth < f.depth := by
                change g.depth - 1 < f.depth
                rw [← hgf.2.2.1]
                omega
              obtain ⟨r,htr,br,ch',hrr,_,hc⟩ := ih' _ hch (t+1) _ ch _ rfl hnext
              have hstable := hk t r (hkK.trans hKt) (hkK.trans (hKt.trans ((Nat.le_succ t).trans htr))) u hu
              let g' : Frame := {g with count := g.count+1, saved := (u,r)::g.saved, trial := none}
              have hnext' : run S R M c (r+1) = (br,g'::L) := by
                have h := run_next hrr
                rw [step_of_completed hc] at h
                simpa [finish,p,hstable,g'] using h
              have hcount := (run_shape_budget (S := S) (R := R) (M := M) (c := c) t).2.2
              rw [hg] at hcount
              have hle : g.count ≤ units g := hcount g (by simp)
              have hsmall : units g' - g'.count < n := by
                change units g - (g.count+1) < n
                omega
              exact step _ hsmall (r+1) br g'
                (hKt.trans ((Nat.le_succ t).trans (htr.trans (Nat.le_succ r))))
                hnext' (sameFrame_trans ⟨rfl,rfl,rfl,rfl,rfl⟩ hgf) rfl
      exact hcontr _ t b' g ht hg hgf rfl


private theorem enum_change_between {S : ℕ → List ℕ}
    (hmono : Monotone (fun s => (S s).toFinset)) {u t v : ℕ} (htv : t ≤ v)
    (h : ¬ ∀ x < u, x ∈ S v ↔ x ∈ S t) :
    ∃ k, t ≤ k ∧ k < v ∧ ∃ x < u, x ∈ S (k + 1) ∧ x ∉ S k := by
  push_neg at h
  obtain ⟨x, hx, hdiff⟩ := h
  have hmono' {a b x} (hab : a ≤ b) (ha : x ∈ S a) : x ∈ S b :=
    List.mem_toFinset.mp (hmono hab (List.mem_toFinset.mpr ha))
  have hh : x ∈ S v ∧ x ∉ S t := by
    rcases hdiff with h | h
    · exact h
    · exact False.elim (h.1 (hmono' htv h.2))
  obtain ⟨hxv, hxt⟩ := hh
  have hfirst : ∃ j, x ∈ S j := ⟨v, hxv⟩
  classical
  have hlow : t < Nat.find hfirst := lt_of_not_ge (fun h => hxt (hmono' h (Nat.find_spec hfirst)))
  have hhigh : Nat.find hfirst ≤ v := Nat.find_min' hfirst hxv
  refine ⟨Nat.find hfirst - 1, by omega, by omega, x, hx, ?_, Nat.find_min hfirst (by omega)⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec hfirst


private def rawWeight (log : ℕ → Option (BinaryString × BinaryString)) (i : ℕ) : ℚ :=
  dyadic (((log i).getD ([],[])).1.tail.length)

private def completedPacket (S : ℕ → List ℕ) (log : ℕ → Option (BinaryString × BinaryString))
    (c : Code) (s : ℕ) (f : Frame) : Prop :=
  ∃ I : Finset ℕ, (∑ i ∈ I, rawWeight log i) = dyadic f.goal ∧
    ∀ i ∈ I, ∃ (p q : BinaryString) (T : Finset ℕ), log i = some (true::p,q) ∧
      f.id ≤ i ∧ i < s ∧ f.floor ≤ q.length ∧ visible c s (true::p,q) ∧
      T.card = f.depth ∧ (∀ t ∈ T, t < s ∧ receipt S (compiler (Encodable.encode c) (true::p)) t)

private def frameBank (S : ℕ → List ℕ) (log : ℕ → Option (BinaryString × BinaryString))
    (c : Code) (s : ℕ) (f : Frame) : Prop :=
  (f.fired = true → f.count = units f) ∧
  ∃ I : Finset ℕ, (∑ i ∈ I, rawWeight log i) = (f.count : ℚ) * dyadic (f.goal + childShift f) ∧
    ∀ i ∈ I, ∃ (p q : BinaryString) (T : Finset ℕ) (u r : ℕ),
      log i = some (true::p,q) ∧ f.id ≤ i ∧ i < r ∧ r < s ∧
      (∀ a v, f.trial = some (a,v) → r < a) ∧
      (u,r) ∈ f.saved ∧ max f.floor u ≤ q.length ∧ visible c r (true::p,q) ∧
      T.card + 1 = f.depth ∧ (∀ t ∈ T, t < r ∧ receipt S (compiler (Encodable.encode c) (true::p)) t)

private theorem frameBank_empty {S log c s f} (hk : f.count = 0) (hf : f.fired = false) :
    frameBank S log c s f :=
  ⟨by simp [hf],∅,by simp [hk],by simp⟩

private theorem frameBank_lift {S log c s t f} (hf : frameBank S log c s f) (hst : s ≤ t) :
    frameBank S log c t f := by
  obtain ⟨hf,I,hm,hI⟩ := hf
  refine ⟨hf,I,hm,?_⟩
  intro i hi
  obtain ⟨p,q,T,u,r,he,hid,hir,hrs,ht,hm,hq,hv,hc,hT⟩ := hI i hi
  exact ⟨p,q,T,u,r,he,hid,hir,hrs.trans_le hst,ht,hm,hq,hv,hc,hT⟩

private theorem frameBank_print {S log c s f j} (hf : frameBank S log c s f) :
    frameBank S log c (s+1) {f with leafIndex := some j} :=
  frameBank_lift hf (Nat.le_succ s)

private theorem frameBank_fire {S log c s f} (hf : frameBank S log c s f) (hk : f.count = units f) :
    frameBank S log c (s+1) {f with fired := true} :=
  ⟨fun _ => hk,(frameBank_lift hf (Nat.le_succ s)).2⟩

private theorem frameBank_start {S log c s f u} (hf : frameBank S log c s f) :
    frameBank S log c (s+1) {f with trial := some (s,u)} := by
  obtain ⟨hf,I,hm,hI⟩ := hf
  refine ⟨hf,I,hm,?_⟩
  intro i hi
  obtain ⟨p,q,T,v,r,he,hid,hir,hrs,_,hw,hq,hv,hc,hT⟩ := hI i hi
  refine ⟨p,q,T,v,r,he,hid,hir,hrs.trans (Nat.lt_succ_self s),?_,hw,hq,hv,hc,hT⟩
  intro a w ha
  exact (Prod.mk.inj (Option.some.inj ha)).1 ▸ hrs

private theorem frameBank_reject {S log c s f} (hf : frameBank S log c s f)
    (ha : f.fired = false) :
    frameBank S log c (s+1)
      {f with count := 2*f.count, epoch := f.epoch+1, trial := none} := by
  obtain ⟨_,I,hm,hI⟩ := hf
  refine ⟨by simp [ha],I,?_,?_⟩
  · have he : childShift {f with epoch := f.epoch+1} = childShift f + 1 := by
      simp [childShift,Nat.add_assoc]
    change (∑ i ∈ I, rawWeight log i) = ((2*f.count : ℕ) : ℚ) *
      dyadic (f.goal + childShift {f with epoch := f.epoch+1})
    rw [hm,he,← Nat.add_assoc,dyadic_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · intro i hi
    obtain ⟨p,q,T,v,r,he,hid,hir,hrs,_,hw,hq,hv,hc,hT⟩ := hI i hi
    exact ⟨p,q,T,v,r,he,hid,hir,hrs.trans (Nat.lt_succ_self s),by simp,hw,hq,hv,hc,hT⟩

private theorem frameBank_accept {S log c s f g a u}
    (hf : frameBank S log c s f) (hg : completedPacket S log c s g)
    (ha : f.fired = false) (ht : f.trial = some (a,u))
    (hid : g.id = a+1) (hp : f.id ≤ a) (hd : g.depth + 1 = f.depth)
    (hgoal : g.goal = f.goal + childShift f) (hfloor : g.floor = max f.floor u) :
    frameBank S log c (s+1) {f with count := f.count+1, saved := (u,s)::f.saved, trial := none} := by
  obtain ⟨_,I,hm,hI⟩ := hf
  obtain ⟨J,hn,hJ⟩ := hg
  have hdis : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,q,T,v,r,he,_,hir,_,hr,_,_,_,_,_⟩ := hI i hi
    obtain ⟨p',q',T',he',hig,_,_,_,_,_⟩ := hJ i hj
    have har := hr a u ht
    omega
  refine ⟨by simp [ha],I ∪ J,?_,?_⟩
  · rw [Finset.sum_union hdis, hm, hn, hgoal]
    change _ = ((f.count+1 : ℕ) : ℚ) * dyadic (f.goal + childShift f)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨p,q,T,v,r,he,hid,hir,hrs,_,hw,hq,hv,hc,hT⟩ := hI i hi
      exact ⟨p,q,T,v,r,he,hid,hir,hrs.trans (Nat.lt_succ_self s),by simp,
        List.mem_cons_of_mem _ hw,hq,hv,hc,hT⟩
    · obtain ⟨p,q,T,he,hig,his,hfl,hv,hc,hT⟩ := hJ i hi
      exact ⟨p,q,T,u,s,he,by change f.id ≤ i; omega,his,Nat.lt_succ_self s,by simp,by simp,
        hfloor ▸ hfl,hv,by rw [hc,hd],hT⟩


private theorem visible_mono {c s t p q} (hst : s ≤ t) (h : visible c s (p,q)) :
    visible c t (p,q) :=
  ⟨h.1.trans_le hst,h.2.1.trans_le hst,Code.evaln_mono hst h.2.2⟩

private theorem visible_compiled {c s p q} (hc : canonical c) (hf : domainPrefixFree c)
    (h : visible c s (p,q)) : compiler (Encodable.encode c) p ∈ universalDomainAt s := by
  apply compiled_visible h.1
  · simpa [Denumerable.ofNat_encode] using hc
  · simpa [Denumerable.ofNat_encode] using hf
  · simpa [entryAt,Denumerable.ofNat_encode] using And.intro h.2.2 h.2.1

private theorem visible_absent {c s p q} (hc : canonical c)
    (h : visible c s (p,q)) {x : ℕ} (hx : x ≤ q.length) :
    compiler (Encodable.encode c) p ∉ universalDomainAt x := by
  apply compiled_absent (q := q)
  · simpa [Denumerable.ofNat_encode] using hc
  · simpa [Denumerable.ofNat_encode] using Code.evaln_sound h.2.2
  · exact hx.trans (encode_length_le q)

private theorem full_dyadic (f : Frame) :
    (units f : ℚ) * dyadic (f.goal + childShift f) = dyadic f.goal := by
  rw [units,Nat.cast_pow,Nat.cast_ofNat]
  simp only [dyadic,pow_add]
  rw [← mul_assoc, mul_comm ((2 : ℚ) ^ childShift f), mul_assoc]
  rw [← mul_pow]
  norm_num

private theorem bank_packet {S R M c s f}
    (hmono : Monotone (fun s => (S s).toFinset))
    (hc : canonical c) (hfree : domainPrefixFree c)
    (ht : traceFrame S R c (eventLog S R M c) s f)
    (hb : frameBank S (eventLog S R M c) c s f)
    (hd : completed S c s f) :
    completedPacket S (eventLog S R M c) c s f := by
  rcases hd with ⟨h₀,j,hj,hv⟩ | ⟨h₀,hf,ha⟩
  · obtain ⟨i,his,hid,he⟩ := ht.2.1 j hj
    refine ⟨{i},?_,?_⟩
    · simp [rawWeight,he,payload,(bits_properties f.goal j).1]
    · intro k hk
      obtain rfl : k = i := Finset.mem_singleton.mp hk
      exact ⟨(bits f.goal j).2,List.replicate f.floor false,∅,he,hid,his,by simp,hv,
        by simp [h₀],by simp⟩
  · obtain ⟨hfull,I,hI,hEach⟩ := hb
    refine ⟨I,hI.trans ((hfull hf).symm ▸ full_dyadic f),?_⟩
    intro i hi
    obtain ⟨p,q,T,u,r,he,hid,hir,hrs,_,hw,hfloor,hv,hcount,hT⟩ := hEach i hi
    obtain ⟨a,_,hua,har,_,_,_⟩ := ht.2.2 u r hw
    have hdiff := List.all_eq_true.mp ha (u,r) hw
    have hdiff' : ¬ ∀ x < u, x ∈ S s ↔ x ∈ S r := by
      intro h
      have hpre : samePrefix S u r s = true := samePrefix_iff.mpr (fun x hx => (h x hx).symm)
      simp [hpre] at hdiff
    obtain ⟨k,hrk,hks,x,hxu,hx,hx'⟩ := enum_change_between hmono hrs.le hdiff'
    have hnew : k ∉ T := fun hk => (Nat.not_lt_of_ge hrk) (hT k hk).1
    have hrec : receipt S (compiler (Encodable.encode c) (true::p)) k := by
      refine ⟨x,by omega,hx,hx',?_,?_⟩
      · exact visible_compiled hc hfree (visible_mono (hrk.trans (Nat.le_succ k)) hv)
      · exact visible_absent hc hv (hxu.le.trans ((le_max_right _ _).trans hfloor))
    refine ⟨p,q,insert k T,he,hid,hir.trans hrs,(le_max_left _ _).trans hfloor,
      visible_mono hrs.le hv,by rwa [Finset.card_insert_of_notMem hnew],?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hks,hrec⟩
    · exact ⟨(hT w hw).1.trans hrs,(hT w hw).2⟩

private theorem bank_finish {S R log c D s f L}
    (hs : shape R c D s (f::L)) (hf : completedPacket S log c s f)
    (hb : ∀ p ∈ L, frameBank S log c s p) :
    ∀ p ∈ finish S s L, frameBank S log c (s+1) p := by
  cases hs.2.2 with
  | root => simp [finish]
  | @cons f p L hl hs' =>
    obtain ⟨a,u,ht,hid,_,_,hfloor⟩ := hl.use_spec
    have hparent : p.id ≤ a := by
      have hh := hl.id_lt
      omega
    have hp := hb p (by simp)
    simp only [finish,ht]
    intro q hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact frameBank_accept hp hf hl.active ht hid hparent hl.nextDepth hl.nextGoal hfloor
      · exact frameBank_lift (hb q (List.mem_cons_of_mem _ hq)) (Nat.le_succ s)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact frameBank_reject hp hl.active
      · exact frameBank_lift (hb q (List.mem_cons_of_mem _ hq)) (Nat.le_succ s)

private theorem bank_step {S R M c s st out}
    (hm : Move S R c s st out)
    (hmono : Monotone (fun s => (S s).toFinset))
    (hc : canonical c) (hfree : domainPrefixFree c)
    (hs : shape R c (rootDepth M c) s st.2)
    (ht : ∀ f ∈ st.2, traceFrame S R c (eventLog S R M c) s f)
    (hb : ∀ f ∈ st.2, frameBank S (eventLog S R M c) c s f) :
    ∀ f ∈ out.2.1, frameBank S (eventLog S R M c) c (s+1) f := by
  cases hm with
  | idle => exact fun f hf => frameBank_lift (hb f hf) (Nat.le_succ s)
  | @printLeaf b f L h₀ hj =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact frameBank_print (hb f (by simp))
    · exact frameBank_lift (hb x (List.mem_cons_of_mem _ hx)) (Nat.le_succ s)
  | @fire b f L h₀ hf hk =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact frameBank_fire (hb f (by simp)) hk
    · exact frameBank_lift (hb x (List.mem_cons_of_mem _ hx)) (Nat.le_succ s)
  | @push b f L u h₀ hf hk hu =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact frameBank_empty rfl rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact frameBank_start (hb f (by simp))
      · exact frameBank_lift (hb x (List.mem_cons_of_mem _ hx)) (Nat.le_succ s)
  | @popLeaf b f L j h₀ hj hv =>
    exact bank_finish hs (bank_packet hmono hc hfree (ht f (by simp)) (hb f (by simp))
      (.inl ⟨h₀,j,hj,hv⟩)) (fun p hp => hb p (List.mem_cons_of_mem _ hp))
  | @popBranch b f L h₀ hf ha =>
    exact bank_finish hs (bank_packet hmono hc hfree (ht f (by simp)) (hb f (by simp))
      (.inr ⟨h₀,hf,ha⟩)) (fun p hp => hb p (List.mem_cons_of_mem _ hp))

private theorem bank_run {S R M c}
    (hmono : Monotone (fun s => (S s).toFinset))
    (hc : canonical c) (hfree : domainPrefixFree c) (s : ℕ) :
    ∀ f ∈ (run S R M c s).2, frameBank S (eventLog S R M c) c s f := by
  induction s with
  | zero =>
    intro f hf
    have h : f = rootFrame (rootDepth M c) := List.mem_singleton.mp hf
    subst f
    exact frameBank_empty rfl rfl
  | succ s ih =>
    exact bank_step (run_move s) hmono hc hfree (run_shape_budget s).1 (trace_run s) ih


private theorem packet_witness {S R M c n f}
    (hf : completedPacket S (eventLog S R M c) c n f)
    (hd : f.depth = rootDepth M c) (hg : f.goal = 3) :
    ∃ (e n : ℕ) (P : Finset BinaryString) (T : BinaryString → Finset ℕ),
      (∑ p ∈ P, dyadic p.length) = dyadic (e + 5) ∧
      (∀ p ∈ P, T p ⊆ Finset.range n) ∧
      (∀ p ∈ P, (T p).card = (M + 1) * 2^(e + 5)) ∧
      (∀ p ∈ P, ∀ s ∈ T p, receipt S p s) := by
  classical
  obtain ⟨I,hm,hEach⟩ := hf
  let e := Encodable.encode c
  let word (i : ℕ) := compiler e (((eventLog S R M c i).getD ([],[])).1)
  let P := I.image word
  have hinj (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (he : word i = word j) : i = j := by
    obtain ⟨p,q,T,hp,_,_,_,_,_,_⟩ := hEach i hi
    obtain ⟨p',q',T',hp',_,_,_,_,_,_⟩ := hEach j hj
    have he' : p = p' := by
      simpa [word,hp,hp'] using (compiler_injective he).2
    subst p'
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact False.elim ((events_separated hl hp hp').1 List.prefix_rfl)
    · rfl
    · exact False.elim ((events_separated hl hp' hp).1 List.prefix_rfl)
  have hmass : (∑ p ∈ P, dyadic p.length) = dyadic (e + 5) := by
    change (∑ p ∈ I.image word, dyadic p.length) = _
    rw [Finset.sum_image (fun i hi j hj => hinj i hi j hj)]
    have hm' : (∑ i ∈ I, dyadic (word i).length) =
        ∑ i ∈ I, dyadic (e+2) * rawWeight (eventLog S R M c) i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨p,q,T,he,_,_,_,_,_,_⟩ := hEach i hi
      have hl : (word i).length = (e+2)+p.length := by simp [word,he,compiler]; omega
      simp [hl,rawWeight,he,dyadic,pow_add]
    rw [hm',← Finset.mul_sum,hm,hg,dyadic,dyadic,dyadic,← pow_add]
  have hout : ∀ p ∈ P, ∃ T : Finset ℕ,
      T ⊆ Finset.range n ∧ T.card = (M+1)*2^(e+5) ∧ ∀ s ∈ T, receipt S p s := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,q,T,he,_,_,_,_,hc,hT⟩ := hEach i hi
    refine ⟨T,fun t ht => Finset.mem_range.mpr (hT t ht).1,hc.trans hd,?_⟩
    intro s hs
    simpa [word,he] using (hT s hs).2
  let T (p : BinaryString) := if hp : p ∈ P then Classical.choose (hout p hp) else ∅
  have hT (p : BinaryString) (hp : p ∈ P) :
      T p ⊆ Finset.range n ∧ (T p).card = (M+1)*2^(e+5) ∧ ∀ s ∈ T p, receipt S p s := by
    simpa only [T,dif_pos hp] using Classical.choose_spec (hout p hp)
  exact ⟨e,n,P,T,hmass,fun p hp => (hT p hp).1,fun p hp => (hT p hp).2.1,
    fun p hp => (hT p hp).2.2⟩


private theorem nested_amplification
    (S : ℕ → List ℕ) (hS : Computable S) (hmono : Monotone (fun s => (S s).toFinset))
    (R : ℕ → ℕ → ℕ → Bool) (hR : Computable (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2))
    (hsound : ∀ s m u, R s m u = true →
      (∀ t ≥ s, ∀ x < u, x ∈ S t ↔ x ∈ S s) → ¬ halts m)
    (hready : ∀ m, ¬ halts m → ∃ u s₀, ∀ s ≥ s₀, R s m u = true)
    (M : ℕ) :
    ∃ (e n : ℕ) (P : Finset BinaryString) (T : BinaryString → Finset ℕ),
      (∑ p ∈ P, dyadic p.length) = dyadic (e + 5) ∧
      (∀ p ∈ P, T p ⊆ Finset.range n) ∧
      (∀ p ∈ P, (T p).card = (M + 1) * 2^(e + 5)) ∧
      (∀ p ∈ P, ∀ s ∈ T p, receipt S p s) := by
  obtain ⟨c,hfix⟩ := event_fixed_point (eventLog S R M) (eventLog_computable M hS hR)
  let f := rootFrame (rootDepth M c)
  have hinit : run S R M c 0 = ((0,0),[f]) := rfl
  obtain ⟨n,_,b,g,hr,hgf,hcomplete⟩ := complete_top hS hmono hsound hready hfix
    f.depth 0 (0,0) f [] rfl hinit
  have hmem : g ∈ (run S R M c n).2 := by simp [hr]
  have hc := canonical_of_event hfix
  have hfree := prefixFree_of_log hfix
  exact packet_witness
    (bank_packet hmono hc hfree (trace_run n g hmem) (bank_run hmono hc hfree n g hmem) hcomplete)
    hgf.2.2.1 hgf.2.2.2.1

theorem OMA.solution : type_of% @OMA.S_mo_146112.main := by
  intro A hA S hS bound
  obtain ⟨M, hM⟩ := exists_nat_gt bound
  obtain ⟨R, hR, hs, hr⟩ := bounded_oracle_queries A hA S hS
  obtain ⟨e, n, P, T, hw, hn, hc, ht⟩ :=
    nested_amplification S hS.1 hS.2.1 R hR hs hr M
  refine ⟨n, hM.trans_le ?_⟩
  have hb := sum_ge_receipts S n P T hn ht
  have he : (∑ p ∈ P, ((T p).card : ℚ) * dyadic p.length) = (M : ℚ) + 1 := by
    calc
      _ = ∑ p ∈ P, (((M : ℚ) + 1) * (2 : ℚ)^(e + 5)) * dyadic p.length := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hc p hp]
        push_cast
        rfl
      _ = _ := by
        rw [← Finset.mul_sum, hw, mul_assoc, dyadic_cancel, mul_one]
  rw [he] at hb
  linarith

