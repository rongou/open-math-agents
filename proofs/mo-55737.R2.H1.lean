import OMAReductions.R_mo_55737_R2

-- Credit: @longvvy

open OMA.S_mo_55737 OMA.R_mo_55737_R2

namespace MO55737Proof

private def a : F := FreeGroup.of 0
private def b : F := FreeGroup.of 1

private lemma isReduced_take {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (L : List (α × Bool)), FreeGroup.IsReduced L → FreeGroup.IsReduced (L.take k)
  | 0, _, _ => by simp [FreeGroup.IsReduced]
  | _ + 1, [], _ => by simp [FreeGroup.IsReduced]
  | _ + 1, [_], _ => by simp [FreeGroup.IsReduced]
  | k + 1, x :: y :: L, h => by
    rw [List.take_succ_cons]
    cases k with
    | zero => simp [FreeGroup.IsReduced]
    | succ k' =>
      rw [List.take_succ_cons] at *
      exact List.IsChain.cons_cons h.rel (isReduced_take (k' + 1) (y :: L) h.tail)

private lemma isReduced_replicate (x : Fin 2) (sg : Bool) :
    ∀ m : ℕ, FreeGroup.IsReduced (List.replicate m (x, sg))
  | 0 => by simp [FreeGroup.IsReduced]
  | 1 => by simp [FreeGroup.IsReduced]
  | m + 2 =>
    List.IsChain.cons_cons (fun _ => rfl) (isReduced_replicate x sg (m + 1))

private lemma isReduced_of_only_a_pos_b_neg :
    ∀ L : List (Fin 2 × Bool),
      (∀ z ∈ L, z = ((0 : Fin 2), true) ∨ z = ((1 : Fin 2), false)) →
      FreeGroup.IsReduced L
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | x :: y :: t, h => by
    have hrest := isReduced_of_only_a_pos_b_neg (y :: t) (fun z hz => h z (List.mem_cons_of_mem x hz))
    refine List.IsChain.cons_cons ?_ hrest
    intro hfst
    rcases h x List.mem_cons_self with rfl | rfl <;>
      rcases h y (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;>
      simp at hfst ⊢

private lemma isReduced_adj {α : Type*} :
    ∀ {A B : List (α × Bool)} {x y : α × Bool},
      FreeGroup.IsReduced (A ++ x :: y :: B) → x.1 = y.1 → x.2 = y.2
  | [], _, _, _, h, h1 => h.rel h1
  | _ :: A', _, _, _, h, h1 => isReduced_adj (A := A') h.tail h1

private lemma red_step_length {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) : L₂.length + 2 = L₁.length := by
  cases h
  simp [List.length_append]
  omega

private def nextReduced (w : List (Fin 2 × Bool)) : Finset (List (Fin 2 × Bool)) :=
  match w with
  | [] => Finset.univ.image (fun p : Fin 2 × Bool => [p])
  | q :: _ =>
    (Finset.univ.filter (fun p : Fin 2 × Bool => p.1 ≠ q.1 ∨ p.2 = q.2)).image (fun p => p :: w)

private def reducedWords : ℕ → Finset (List (Fin 2 × Bool))
  | 0 => {[]}
  | k + 1 => (reducedWords k).biUnion nextReduced

private lemma reducedWords_length :
    ∀ k : ℕ, ∀ w ∈ reducedWords k, w.length = k
  | 0, w, hw => by simp [reducedWords] at hw; simp [hw]
  | k + 1, w, hw => by
    simp only [reducedWords, Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    have hul := reducedWords_length k u hu
    cases u with
    | nil =>
      simp only [nextReduced, Finset.mem_image] at hwu
      obtain ⟨p, _, rfl⟩ := hwu
      simp at hul
      subst hul
      rfl
    | cons q t =>
      simp only [nextReduced, Finset.mem_image, Finset.mem_filter] at hwu
      obtain ⟨p, _, rfl⟩ := hwu
      simpa using hul

private lemma reducedWords_card (k : ℕ) :
    (reducedWords (k + 1)).card = 4 * 3 ^ k := by
  induction k with
  | zero =>
    simp only [reducedWords, Finset.singleton_biUnion, nextReduced]
    decide
  | succ k ih =>
    have hdisj : Set.PairwiseDisjoint (reducedWords (k + 1) : Set (List (Fin 2 × Bool)))
        nextReduced := by
      intro u hu v hv huv
      change Disjoint (nextReduced u) (nextReduced v)
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have hu_len : u.length = k + 1 := reducedWords_length (k + 1) u hu
      have hv_len : v.length = k + 1 := reducedWords_length (k + 1) v hv
      cases u with
      | nil => simp at hu_len
      | cons qu tu =>
        cases v with
        | nil => simp at hv_len
        | cons qv tv =>
          simp only [nextReduced, Finset.mem_image] at hwu hwv
          obtain ⟨pu, _, rfl⟩ := hwu
          obtain ⟨pv, _, heq⟩ := hwv
          exact huv (List.cons.inj heq).2.symm
    rw [reducedWords, Finset.card_biUnion hdisj]
    have hcard_each : ∀ u ∈ reducedWords (k + 1), (nextReduced u).card = 3 := by
      intro u hu
      have hu_len : u.length = k + 1 := reducedWords_length (k + 1) u hu
      cases u with
      | nil => simp at hu_len
      | cons q t =>
        simp only [nextReduced]
        rw [Finset.card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
        have h3 : ∀ q : Fin 2 × Bool,
            (Finset.univ.filter (fun p : Fin 2 × Bool => p.1 ≠ q.1 ∨ p.2 = q.2)).card = 3 := by
          decide
        exact h3 q
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, ih]
    ring

private lemma mem_reducedWords :
    ∀ (k : ℕ) (w : List (Fin 2 × Bool)), FreeGroup.IsReduced w → w.length = k → w ∈ reducedWords k := by
  intro k w hred hlen
  induction w generalizing k with
  | nil =>
    subst hlen
    simp [reducedWords]
  | cons p t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have ht_len : t.length = k' := by simpa using hlen
      have ht_red : FreeGroup.IsReduced t := hred.tail
      have ht_mem : t ∈ reducedWords k' := ih k' ht_red ht_len
      rw [reducedWords, Finset.mem_biUnion]
      refine ⟨t, ht_mem, ?_⟩
      cases t with
      | nil =>
        simp only [nextReduced, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨p, rfl⟩
      | cons q u =>
        simp only [nextReduced, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p, ?_, rfl⟩
        have hrel := hred.rel
        by_contra hnot
        push Not at hnot
        exact hnot.2 (hrel hnot.1)

private lemma upper_bound_and_finite (n : ℕ) (K : Subgroup F) (hno : noShort K n) :
    {w : F | w ∈ K ∧ FreeGroup.norm w = n + 1}.Finite ∧
      relationCount K n ≤ 4 * 3 ^ ((n + 1) / 2) := by
  set k : ℕ := (n + 1) / 2
  let S : Set F := {w : F | w ∈ K ∧ FreeGroup.norm w = n + 1}
  let T : Set (List (Fin 2 × Bool)) := (reducedWords (k + 1) : Set (List (Fin 2 × Bool)))
  let f : F → List (Fin 2 × Bool) := fun w => w.toWord.take (k + 1)
  have hmaps : Set.MapsTo f S T := by
    intro w hw
    rcases hw with ⟨_, hnorm⟩
    have hlen_w : w.toWord.length = n + 1 := hnorm
    have hlen_f : (f w).length = k + 1 := by
      simp only [f, List.length_take, hlen_w]
      omega
    exact Finset.mem_coe.mpr
      (mem_reducedWords (k + 1) (f w) (isReduced_take _ _ FreeGroup.isReduced_toWord) hlen_f)
  have hinj : Set.InjOn f S := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    rcases hw₁ with ⟨hw₁K, hnorm₁⟩
    rcases hw₂ with ⟨hw₂K, hnorm₂⟩
    let u₁ := FreeGroup.mk (w₁.toWord.take (k + 1))
    let v₁ := FreeGroup.mk (w₁.toWord.drop (k + 1))
    let u₂ := FreeGroup.mk (w₂.toWord.take (k + 1))
    let v₂ := FreeGroup.mk (w₂.toWord.drop (k + 1))
    have hu_eq : u₁ = u₂ := by simp only [u₁, u₂]; exact congrArg FreeGroup.mk hfeq
    have hw₁_eq : w₁ = u₁ * v₁ := by
      change w₁ = FreeGroup.mk (w₁.toWord.take (k + 1)) * FreeGroup.mk (w₁.toWord.drop (k + 1))
      rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have hw₂_eq : w₂ = u₂ * v₂ := by
      change w₂ = FreeGroup.mk (w₂.toWord.take (k + 1)) * FreeGroup.mk (w₂.toWord.drop (k + 1))
      rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have hdiffK : v₁⁻¹ * v₂ ∈ K := by
      have hmul : w₁⁻¹ * w₂ = v₁⁻¹ * v₂ := by
        rw [hw₁_eq, hw₂_eq, hu_eq, mul_inv_rev]
        group
      rw [← hmul]
      exact K.mul_mem (K.inv_mem hw₁K) hw₂K
    have hv₁_norm : FreeGroup.norm v₁ ≤ n + 1 - (k + 1) := by
      change (FreeGroup.toWord w₁).length = n + 1 at hnorm₁
      have hle := FreeGroup.norm_mk_le (L₁ := w₁.toWord.drop (k + 1))
      rw [List.length_drop, hnorm₁] at hle
      exact hle
    have hv₂_norm : FreeGroup.norm v₂ ≤ n + 1 - (k + 1) := by
      change (FreeGroup.toWord w₂).length = n + 1 at hnorm₂
      have hle := FreeGroup.norm_mk_le (L₁ := w₂.toWord.drop (k + 1))
      rw [List.length_drop, hnorm₂] at hle
      exact hle
    have hdiff_norm : FreeGroup.norm (v₁⁻¹ * v₂) ≤ n := by
      calc FreeGroup.norm (v₁⁻¹ * v₂)
        _ ≤ FreeGroup.norm v₁⁻¹ + FreeGroup.norm v₂ := FreeGroup.norm_mul_le _ _
        _ = FreeGroup.norm v₁ + FreeGroup.norm v₂ := by rw [FreeGroup.norm_inv_eq]
        _ ≤ (n + 1 - (k + 1)) + (n + 1 - (k + 1)) := add_le_add hv₁_norm hv₂_norm
        _ ≤ n := by omega
    have hv_eq : v₁⁻¹ * v₂ = 1 := hno _ hdiffK hdiff_norm
    have hv₁₂ : v₁ = v₂ := eq_of_inv_mul_eq_one hv_eq
    rw [hw₁_eq, hw₂_eq, hu_eq, hv₁₂]
  have hT_fin : T.Finite := Finset.finite_toSet _
  have hS_fin : S.Finite :=
    Set.Finite.of_finite_image (hT_fin.subset (Set.image_subset_iff.mpr hmaps)) hinj
  refine ⟨hS_fin, ?_⟩
  have hle : S.ncard ≤ T.ncard := Set.ncard_le_ncard_of_injOn f hmaps hinj hT_fin
  have hT_card : T.ncard = 4 * 3 ^ k := by
    rw [Set.ncard_coe_finset, reducedWords_card]
  simpa [relationCount, S, ← hT_card] using hle

private lemma mk_injective_on_reduced {L₁ L₂ : List (Fin 2 × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (heq : FreeGroup.mk L₁ = FreeGroup.mk L₂) : L₁ = L₂ := by
  have := congrArg FreeGroup.toWord heq
  rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, h₁.reduce_eq, h₂.reduce_eq] at this

private lemma norm_mk_of_isReduced {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.norm (FreeGroup.mk L) = L.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, h.reduce_eq]

private lemma card_of_reduced_list (n : ℕ) (K : Subgroup F) (hno : noShort K n)
    (words : List (List (Fin 2 × Bool))) (hnodup : words.Nodup)
    (hred : ∀ w ∈ words, FreeGroup.IsReduced w)
    (hlen : ∀ w ∈ words, w.length = n + 1)
    (hmem : ∀ w ∈ words, FreeGroup.mk w ∈ K) :
    words.length ≤ relationCount K n := by
  classical
  let S : Finset F := words.toFinset.image FreeGroup.mk
  have hinj : Set.InjOn FreeGroup.mk (words.toFinset : Set (List (Fin 2 × Bool))) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact mk_injective_on_reduced (hred w₁ (List.mem_toFinset.mp hw₁))
      (hred w₂ (List.mem_toFinset.mp hw₂)) heq
  have hS_card : S.card = words.length := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
  have hS_sub : (S : Set F) ⊆ {w : F | w ∈ K ∧ FreeGroup.norm w = n + 1} := by
    intro x hx
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨hmem w hw, (norm_mk_of_isReduced (hred w hw)).trans (hlen w hw)⟩
  have hfin := (upper_bound_and_finite n K hno).1
  have hle := Set.ncard_le_ncard hS_sub hfin
  rwa [Set.ncard_coe_finset, hS_card] at hle

private def intHom (c₀ c₁ : ℤ) : F →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then c₀ else c₁))

private lemma mk_singleton (i : Fin 2) (sg : Bool) :
    FreeGroup.mk [(i, sg)] = if sg then FreeGroup.of i else (FreeGroup.of i)⁻¹ := by
  cases sg
  · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · rfl

private lemma intHom_apply_mk (c₀ c₁ : ℤ) (L : List (Fin 2 × Bool)) :
    Multiplicative.toAdd (intHom c₀ c₁ (FreeGroup.mk L)) =
      (L.map (fun p => (if p.2 then (1 : ℤ) else -1) * (if p.1 = 0 then c₀ else c₁))).sum := by
  induction L with
  | nil => simp [intHom]
  | cons p t ih =>
    have hcons : FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hcons, map_mul, toAdd_mul, ih]
    rcases p with ⟨i, sg⟩
    rw [mk_singleton]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, toAdd_inv, intHom,
        FreeGroup.lift_apply_of, toAdd_ofAdd]
      by_cases hi : i = 0 <;> simp [hi]
    · simp [intHom]

private lemma lower_bound_zero : ∃ m ∈ attainable 0, 2 ≤ m := by
  let K : Subgroup F := Subgroup.normalClosure {a}
  have hno : noShort K 0 := by
    intro w _ hnorm
    exact FreeGroup.norm_eq_zero.mp (by omega)
  let words : List (List (Fin 2 × Bool)) := [[(0, true)], [(0, false)]]
  have hle : words.length ≤ relationCount K 0 := by
    refine card_of_reduced_list 0 K hno words (by decide) ?_ ?_ ?_
    · intro w hw; simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [FreeGroup.IsReduced]
    · intro w hw; simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · intro w hw; simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Subgroup.subset_normalClosure (Set.mem_singleton a)
      · exact K.inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton a))
  exact ⟨relationCount K 0, ⟨K, Subgroup.normalClosure_normal, hno, rfl⟩, hle⟩

private lemma lower_bound_one : ∃ m ∈ attainable 1, 4 ≤ m := by
  let φ := intHom 1 (-1)
  let K := φ.ker
  have hno : noShort K 1 := by
    intro w hw hnorm
    have hval : Multiplicative.toAdd (φ w) = 0 := by
      rw [MonoidHom.mem_ker.mp hw]; rfl
    rw [← FreeGroup.mk_toWord (x := w), intHom_apply_mk] at hval
    cases hw' : w.toWord with
    | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw'
    | cons x t =>
      cases t with
      | nil =>
        rw [hw'] at hval
        rcases x with ⟨i, sg⟩
        fin_cases i <;> cases sg <;> simp at hval
      | cons y t' =>
        have : w.toWord.length ≤ 1 := hnorm
        rw [hw'] at this; simp at this
  let words : List (List (Fin 2 × Bool)) :=
    [[(0, true), (1, true)], [(1, true), (0, true)],
     [(0, false), (1, false)], [(1, false), (0, false)]]
  have hle : words.length ≤ relationCount K 1 := by
    refine card_of_reduced_list 1 K hno words (by decide) ?_ ?_ ?_
    · intro w hw
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [FreeGroup.IsReduced]
    · intro w hw
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    · intro w hw
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      rw [intHom_apply_mk, toAdd_one]
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> decide
  exact ⟨relationCount K 1, ⟨K, inferInstance, hno, rfl⟩, hle⟩

private lemma lower_bound_two : ∃ m ∈ attainable 2, 6 ≤ m := by
  let φ := intHom 1 2
  let K := φ.ker
  have hno : noShort K 2 := by
    intro w hw hnorm
    have hval : Multiplicative.toAdd (φ w) = 0 := by
      rw [MonoidHom.mem_ker.mp hw]; rfl
    have hred := FreeGroup.isReduced_toWord (x := w)
    rw [← FreeGroup.mk_toWord (x := w), intHom_apply_mk] at hval
    cases hw' : w.toWord with
    | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw'
    | cons x t =>
      cases t with
      | nil =>
        rw [hw'] at hval
        rcases x with ⟨i, sg⟩
        fin_cases i <;> cases sg <;> simp at hval
      | cons y t' =>
        cases t' with
        | nil =>
          rw [hw'] at hval hred
          have hrel := hred.rel
          rcases x with ⟨i₁, s₁⟩
          rcases y with ⟨i₂, s₂⟩
          fin_cases i₁ <;> fin_cases i₂ <;> cases s₁ <;> cases s₂ <;> simp at hrel hval
        | cons z t'' =>
          have : w.toWord.length ≤ 2 := hnorm
          rw [hw'] at this; simp at this
  let words : List (List (Fin 2 × Bool)) :=
    [[(0, true), (0, true), (1, false)],
     [(0, true), (1, false), (0, true)],
     [(1, false), (0, true), (0, true)],
     [(1, true), (0, false), (0, false)],
     [(0, false), (1, true), (0, false)],
     [(0, false), (0, false), (1, true)]]
  have hle : words.length ≤ relationCount K 2 := by
    refine card_of_reduced_list 2 K hno words (by decide) ?_ ?_ ?_
    · intro w hw
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FreeGroup.IsReduced]
    · intro w hw
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro w hw
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      rw [intHom_apply_mk, toAdd_one]
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨relationCount K 2, ⟨K, inferInstance, hno, rfl⟩, hle⟩

section AmalgamatedModel

private def cap (p q : ℕ) (g : Bool) : ℕ := if g then p else q

private def isAlt (p q : ℕ) : List (Bool × ℕ) → Prop
  | [] => True
  | [(g, k)] => 1 ≤ k ∧ k < cap p q g
  | (g₁, k₁) :: (g₂, k₂) :: rest =>
    1 ≤ k₁ ∧ k₁ < cap p q g₁ ∧ g₁ ≠ g₂ ∧ isAlt p q ((g₂, k₂) :: rest)

private lemma isAlt_tail {p q : ℕ} {x : Bool × ℕ} {rest : List (Bool × ℕ)}
    (h : isAlt p q (x :: rest)) : isAlt p q rest := by
  cases rest with
  | nil => trivial
  | cons y r => exact h.2.2.2

private def stepPosRaw (p q : ℕ) (g : Bool) : List (Bool × ℕ) → List (Bool × ℕ)
  | (g', k) :: rest =>
    if g' = g then
      if k + 1 < cap p q g then (g, k + 1) :: rest else rest
    else (g, 1) :: (g', k) :: rest
  | [] => [(g, 1)]

private def stepNegRaw (p q : ℕ) (g : Bool) : List (Bool × ℕ) → List (Bool × ℕ)
  | (g', k) :: rest =>
    if g' = g then
      if 1 < k then (g, k - 1) :: rest else rest
    else (g, cap p q g - 1) :: (g', k) :: rest
  | [] => [(g, cap p q g - 1)]

private lemma isAlt_stepPosRaw {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool)
    {l : List (Bool × ℕ)} (hl : isAlt p q l) : isAlt p q (stepPosRaw p q g l) := by
  have hc : 2 ≤ cap p q g := by cases g <;> simp [cap, hp, hq]
  cases l with
  | nil => simp [stepPosRaw, isAlt]; omega
  | cons hd rest =>
    rcases hd with ⟨g', k⟩
    by_cases hgg : g' = g
    · subst hgg
      simp only [stepPosRaw, ↓reduceIte]
      split_ifs with hk
      · cases rest with
        | nil => simp [isAlt] at hl ⊢; omega
        | cons y r =>
          rcases y with ⟨g₂, k₂⟩
          simp only [isAlt] at hl
          exact ⟨by omega, hk, hl.2.2.1, hl.2.2.2⟩
      · exact isAlt_tail hl
    · simp only [stepPosRaw, hgg, ↓reduceIte, isAlt]
      exact ⟨by omega, by omega, Ne.symm hgg, hl⟩

private lemma isAlt_stepNegRaw {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool)
    {l : List (Bool × ℕ)} (hl : isAlt p q l) : isAlt p q (stepNegRaw p q g l) := by
  have hc : 2 ≤ cap p q g := by cases g <;> simp [cap, hp, hq]
  cases l with
  | nil => simp [stepNegRaw, isAlt]; omega
  | cons hd rest =>
    rcases hd with ⟨g', k⟩
    by_cases hgg : g' = g
    · subst hgg
      simp only [stepNegRaw, ↓reduceIte]
      split_ifs with hk
      · cases rest with
        | nil => simp [isAlt] at hl ⊢; omega
        | cons y r =>
          rcases y with ⟨g₂, k₂⟩
          simp [isAlt] at hl ⊢
          exact ⟨by omega, by omega, hl.2.2⟩
      · exact isAlt_tail hl
    · simp only [stepNegRaw, hgg, ↓reduceIte, isAlt]
      exact ⟨by omega, by omega, Ne.symm hgg, hl⟩

private lemma stepNegRaw_stepPosRaw {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool)
    {l : List (Bool × ℕ)} (hl : isAlt p q l) :
    stepNegRaw p q g (stepPosRaw p q g l) = l := by
  have hc : 2 ≤ cap p q g := by cases g <;> simp [cap, hp, hq]
  cases l with
  | nil => simp [stepPosRaw, stepNegRaw]
  | cons hd rest =>
    rcases hd with ⟨g', k⟩
    by_cases hgg : g' = g
    · subst hgg
      have hk1 : 1 ≤ k ∧ k < cap p q g' := by
        cases rest with
        | nil => simp [isAlt] at hl; exact hl
        | cons y r => rcases y with ⟨_, _⟩; simp [isAlt] at hl; exact ⟨hl.1, hl.2.1⟩
      simp only [stepPosRaw, ↓reduceIte]
      split_ifs with hlt
      · simp [stepNegRaw, show 1 < k + 1 by omega]
      · have heq : k = cap p q g' - 1 := by omega
        cases rest with
        | nil => simp [stepNegRaw, heq]
        | cons y r =>
          rcases y with ⟨g₂, k₂⟩
          have hne : g' ≠ g₂ := hl.2.2.1
          simp [stepNegRaw, hne.symm, heq]
    · simp [stepPosRaw, stepNegRaw, hgg]

private lemma stepPosRaw_stepNegRaw {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool)
    {l : List (Bool × ℕ)} (hl : isAlt p q l) :
    stepPosRaw p q g (stepNegRaw p q g l) = l := by
  have hc : 2 ≤ cap p q g := by cases g <;> simp [cap, hp, hq]
  cases l with
  | nil => simp [stepPosRaw, stepNegRaw, show ¬ (cap p q g - 1 + 1 < cap p q g) by omega]
  | cons hd rest =>
    rcases hd with ⟨g', k⟩
    by_cases hgg : g' = g
    · subst hgg
      have hk1 : 1 ≤ k ∧ k < cap p q g' := by
        cases rest with
        | nil => simp [isAlt] at hl; exact hl
        | cons y r => rcases y with ⟨_, _⟩; simp [isAlt] at hl; exact ⟨hl.1, hl.2.1⟩
      simp only [stepNegRaw, ↓reduceIte]
      split_ifs with hgt
      · simp [stepPosRaw, hk1.2, show k - 1 + 1 = k by omega]
      · have heq : k = 1 := by omega
        cases rest with
        | nil => simp [stepPosRaw, heq]
        | cons y r =>
          rcases y with ⟨g₂, k₂⟩
          have hne : g' ≠ g₂ := hl.2.2.1
          simp [stepPosRaw, hne.symm, heq]
    · simp [stepNegRaw, stepPosRaw, hgg, show ¬ (cap p q g - 1 + 1 < cap p q g) by omega]

private def permGen (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool) :
    Equiv.Perm {l : List (Bool × ℕ) // isAlt p q l} where
  toFun l := ⟨stepPosRaw p q g l.1, isAlt_stepPosRaw hp hq g l.2⟩
  invFun l := ⟨stepNegRaw p q g l.1, isAlt_stepNegRaw hp hq g l.2⟩
  left_inv l := Subtype.ext (stepNegRaw_stepPosRaw hp hq g l.2)
  right_inv l := Subtype.ext (stepPosRaw_stepNegRaw hp hq g l.2)

private lemma permGen_pow_head_ne {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool)
    (l : {x : List (Bool × ℕ) // isAlt p q x})
    (hhead : match l.1 with | [] => True | (g', _) :: _ => g' ≠ g) :
    ∀ m : ℕ, 1 ≤ m → m < cap p q g →
      ((permGen p q hp hq g ^ m) l).1 = (g, m) :: l.1 := by
  intro m hm1 hmcap
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      cases hl : l.1 with
      | nil => simp [permGen, stepPosRaw, hl]
      | cons hd rest =>
        rcases hd with ⟨g', k⟩
        rw [hl] at hhead
        simp [permGen, stepPosRaw, hl, hhead]
    · have ih' := ih (by omega) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      change stepPosRaw p q g ((permGen p q hp hq g ^ m) l).1 = (g, m + 1) :: l.1
      rw [ih']
      simp [stepPosRaw, hmcap]

private lemma permGen_pow_cap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (g : Bool) :
    permGen p q hp hq g ^ cap p q g = 1 := by
  have hc : 2 ≤ cap p q g := by cases g <;> simp [cap, hp, hq]
  have hne_cap : ∀ (l : {x : List (Bool × ℕ) // isAlt p q x}),
      (match l.1 with | [] => True | (g', _) :: _ => g' ≠ g) →
      (permGen p q hp hq g ^ cap p q g) l = l := by
    intro l hhead
    have hprev := permGen_pow_head_ne hp hq g l hhead (cap p q g - 1) (by omega) (by omega)
    have hpow : permGen p q hp hq g ^ cap p q g =
        permGen p q hp hq g * permGen p q hp hq g ^ (cap p q g - 1) := by
      rw [← pow_succ', show cap p q g - 1 + 1 = cap p q g by omega]
    ext1
    rw [hpow, Equiv.Perm.mul_apply]
    change stepPosRaw p q g ((permGen p q hp hq g ^ (cap p q g - 1)) l).1 = l.1
    rw [hprev]
    simp [stepPosRaw, show ¬ (cap p q g - 1 + 1 < cap p q g) by omega]
  refine Equiv.Perm.ext fun l => ?_
  cases hl : l.1 with
  | nil => exact hne_cap l (by simp [hl])
  | cons hd rest =>
    rcases hd with ⟨g', k⟩
    by_cases hgg : g' = g
    · subst hgg
      have hrest_alt : isAlt p q rest := by
        have := l.2; rw [hl] at this; exact isAlt_tail this
      let r : {x : List (Bool × ℕ) // isAlt p q x} := ⟨rest, hrest_alt⟩
      have hr_head : match r.1 with | [] => True | (g₂, _) :: _ => g₂ ≠ g' := by
        cases hrl : r.1 with
        | nil => trivial
        | cons y t =>
          rcases y with ⟨g₂, k₂⟩
          have := l.2; rw [hl, show rest = (g₂, k₂) :: t from hrl] at this
          exact this.2.2.1.symm
      have hk : 1 ≤ k ∧ k < cap p q g' := by
        have := l.2; rw [hl] at this
        cases rest with
        | nil => simp [isAlt] at this; exact this
        | cons y _ => rcases y with ⟨_, _⟩; simp [isAlt] at this; exact ⟨this.1, this.2.1⟩
      have hl_eq : l = (permGen p q hp hq g' ^ k) r := by
        ext1; rw [hl]
        exact (permGen_pow_head_ne hp hq g' r hr_head k hk.1 hk.2).symm
      rw [hl_eq]
      change ((permGen p q hp hq g' ^ cap p q g') * (permGen p q hp hq g' ^ k)) r =
        (permGen p q hp hq g' ^ k) r
      rw [← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hne_cap r hr_head]
    · exact hne_cap l (by simp [hl, hgg])

private def psi (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    F →* Equiv.Perm {l : List (Bool × ℕ) // isAlt p q l} :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then permGen p q hp hq true else permGen p q hp hq false)

private lemma psi_rel (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    psi p q hp hq (a ^ p * b⁻¹ ^ q) = 1 := by
  rw [map_mul, map_pow, map_pow, map_inv]
  have ha : psi p q hp hq a = permGen p q hp hq true := by simp [psi, a]
  have hb : psi p q hp hq b = permGen p q hp hq false := by simp [psi, b]
  rw [ha, hb]
  have hp1 : permGen p q hp hq true ^ p = 1 := permGen_pow_cap hp hq true
  have hq1 : permGen p q hp hq false ^ q = 1 := permGen_pow_cap hp hq false
  rw [hp1, inv_pow, hq1, inv_one, mul_one]

private def leadingRun : (Fin 2 × Bool) → List (Fin 2 × Bool) → ℕ
  | _, [] => 0
  | x, y :: t => if x = y then 1 + leadingRun x t else 0

private lemma leadingRun_pos (x : Fin 2 × Bool) (t : List (Fin 2 × Bool)) :
    1 ≤ leadingRun x (x :: t) := by
  simp [leadingRun]

private lemma replicate_prefix_of_leadingRun (x : Fin 2 × Bool) :
    ∀ (L : List (Fin 2 × Bool)), ∃ rest, L = List.replicate (leadingRun x L) x ++ rest
  | [] => ⟨[], by simp [leadingRun]⟩
  | y :: t => by
    simp only [leadingRun]
    split_ifs with h
    · subst h
      obtain ⟨rest, hr⟩ := replicate_prefix_of_leadingRun x t
      refine ⟨rest, ?_⟩
      rw [Nat.add_comm 1 (leadingRun x t), List.replicate_succ, List.cons_append, ← hr]
    · exact ⟨y :: t, by simp⟩

private def hasLongRun (p q : ℕ) (L : List (Fin 2 × Bool)) : Prop :=
  (∃ (sg : Bool) (L₁ L₂ : List (Fin 2 × Bool)), L = L₁ ++ List.replicate p ((0 : Fin 2), sg) ++ L₂) ∨
  (∃ (sg : Bool) (L₁ L₂ : List (Fin 2 × Bool)), L = L₁ ++ List.replicate q ((1 : Fin 2), sg) ++ L₂)

private lemma hasLongRun_tail {p q : ℕ} {x : Fin 2 × Bool} {t : List (Fin 2 × Bool)}
    (h : ¬ hasLongRun p q (x :: t)) : ¬ hasLongRun p q t := by
  intro ht
  apply h
  rcases ht with ⟨sg, L₁, L₂, hL⟩ | ⟨sg, L₁, L₂, hL⟩
  · left; exact ⟨sg, x :: L₁, L₂, by simp [hL]⟩
  · right; exact ⟨sg, x :: L₁, L₂, by simp [hL]⟩

private lemma leadingRun_lt_cap {p q : ℕ} {i : Fin 2} {sg : Bool} {t : List (Fin 2 × Bool)}
    (hno : ¬ hasLongRun p q ((i, sg) :: t)) :
    leadingRun (i, sg) ((i, sg) :: t) < cap p q (decide (i = 0)) := by
  by_contra hge
  push Not at hge
  obtain ⟨rest, hrest⟩ := replicate_prefix_of_leadingRun (i, sg) ((i, sg) :: t)
  set r := leadingRun (i, sg) ((i, sg) :: t)
  set c := cap p q (decide (i = 0))
  have hr : r = c + (r - c) := by omega
  rw [hr, List.replicate_add, List.append_assoc] at hrest
  apply hno
  fin_cases i
  · left
    exact ⟨sg, [], List.replicate (r - c) ((0 : Fin 2), sg) ++ rest, by simpa [c, cap] using hrest⟩
  · right
    exact ⟨sg, [], List.replicate (r - c) ((1 : Fin 2), sg) ++ rest, by simpa [c, cap] using hrest⟩

private lemma psi_mk_cons (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (i : Fin 2) (sg : Bool) (t : List (Fin 2 × Bool))
    (l : {x : List (Bool × ℕ) // isAlt p q x}) :
    psi p q hp hq (FreeGroup.mk ((i, sg) :: t)) l =
      (if sg then permGen p q hp hq (decide (i = 0))
       else (permGen p q hp hq (decide (i = 0)))⁻¹)
        (psi p q hp hq (FreeGroup.mk t) l) := by
  have hcons : FreeGroup.mk ((i, sg) :: t) = FreeGroup.mk [(i, sg)] * FreeGroup.mk t := by
    rw [FreeGroup.mul_mk]; rfl
  rw [hcons, map_mul, Equiv.Perm.mul_apply, mk_singleton]
  congr 1
  fin_cases i <;> cases sg <;> simp [psi]

private lemma psi_eval_shape (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∀ (L : List (Fin 2 × Bool)), FreeGroup.IsReduced L → ¬ hasLongRun p q L →
      ∀ (x : Fin 2 × Bool) (t : List (Fin 2 × Bool)), L = x :: t →
        let g := decide (x.1 = 0)
        let r := leadingRun x L
        ∃ rest, (psi p q hp hq (FreeGroup.mk L) ⟨[], trivial⟩).1 =
          (g, if x.2 then r else cap p q g - r) :: rest := by
  intro L
  induction L with
  | nil => intro _ _ _ _ h; simp at h
  | cons hd tail ih =>
    intro hred hno x t hxt
    rcases hxt with ⟨rfl, rfl⟩
    rcases hd with ⟨i, sg⟩
    dsimp only
    set g := decide (i = 0)
    have hr_pos : 1 ≤ leadingRun (i, sg) ((i, sg) :: tail) := leadingRun_pos (i, sg) tail
    have hr_lt : leadingRun (i, sg) ((i, sg) :: tail) < cap p q g := leadingRun_lt_cap hno
    cases tail with
    | nil =>
      have hr1 : leadingRun (i, sg) [(i, sg)] = 1 := by simp [leadingRun]
      rw [hr1]
      refine ⟨[], ?_⟩
      rw [psi_mk_cons]
      have h1 : psi p q hp hq (FreeGroup.mk []) ⟨[], trivial⟩ = ⟨[], trivial⟩ := by
        change psi p q hp hq 1 ⟨[], trivial⟩ = ⟨[], trivial⟩
        rw [map_one]; rfl
      rw [h1]
      cases sg <;> simp [permGen, stepPosRaw, stepNegRaw, g]
    | cons y t' =>
      obtain ⟨rest, hrest⟩ := ih hred.tail (hasLongRun_tail hno) y t' rfl
      rcases y with ⟨i', sg'⟩
      dsimp only at hrest
      by_cases hii : i = i'
      · cases hii
        have hsg : sg = sg' := by
          have := hred.rel
          by_contra hne
          exact hne (this rfl)
        cases hsg
        refine ⟨rest, ?_⟩
        rw [psi_mk_cons]
        cases sg
        · have hr_eq : leadingRun (i, false) ((i, false) :: (i, false) :: t') =
              1 + leadingRun (i, false) ((i, false) :: t') := by
            simp [leadingRun]
          have hr'_lt : 1 + leadingRun (i, false) ((i, false) :: t') < cap p q g :=
            hr_eq ▸ hr_lt
          change stepNegRaw p q g (psi p q hp hq (FreeGroup.mk ((i, false) :: t')) ⟨[], trivial⟩).1 = _
          rw [hrest]
          have hgt : 1 < cap p q g - leadingRun (i, false) ((i, false) :: t') := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, stepNegRaw, g, hgt, hr_eq]
          congr 2
          omega
        · have hr_eq : leadingRun (i, true) ((i, true) :: (i, true) :: t') =
              1 + leadingRun (i, true) ((i, true) :: t') := by
            simp [leadingRun]
          have hr'_lt : 1 + leadingRun (i, true) ((i, true) :: t') < cap p q g :=
            hr_eq ▸ hr_lt
          change stepPosRaw p q g (psi p q hp hq (FreeGroup.mk ((i, true) :: t')) ⟨[], trivial⟩).1 = _
          rw [hrest]
          have hr'_lt' : leadingRun (i, true) ((i, true) :: t') + 1 < cap p q g := by omega
          simp only [↓reduceIte, stepPosRaw, g, hr'_lt', hr_eq]
          congr 2
          omega
      · have hgne : decide (i' = 0) ≠ g := by
          fin_cases i <;> fin_cases i' <;> simp_all [g]
        have hr1 : leadingRun (i, sg) ((i, sg) :: (i', sg') :: t') = 1 := by
          simp [leadingRun, hii]
        rw [hr1]
        refine ⟨(psi p q hp hq (FreeGroup.mk ((i', sg') :: t')) ⟨[], trivial⟩).1, ?_⟩
        rw [psi_mk_cons]
        cases sg
        · change stepNegRaw p q g (psi p q hp hq (FreeGroup.mk ((i', sg') :: t')) ⟨[], trivial⟩).1 = _
          rw [hrest]
          simp [stepNegRaw, hgne]
        · change stepPosRaw p q g (psi p q hp hq (FreeGroup.mk ((i', sg') :: t')) ⟨[], trivial⟩).1 = _
          rw [hrest]
          simp [stepPosRaw, hgne]

private lemma hasLongRun_of_psi_eq_one {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {w : F} (hw : w ≠ 1) (hpsi : psi p q hp hq w = 1) :
    hasLongRun p q w.toWord := by
  by_contra hno
  cases hword : w.toWord with
  | nil => exact hw (FreeGroup.toWord_eq_nil_iff.mp hword)
  | cons x t =>
    have hred : FreeGroup.IsReduced (x :: t) := hword ▸ FreeGroup.isReduced_toWord
    have hno' : ¬ hasLongRun p q (x :: t) := hword ▸ hno
    obtain ⟨rest, hshape⟩ := psi_eval_shape p q hp hq (x :: t) hred hno' x t rfl
    have hmk : FreeGroup.mk (x :: t) = w := by rw [← hword, FreeGroup.mk_toWord]
    rw [hmk, hpsi] at hshape
    change ([] : List (Bool × ℕ)) = _ at hshape
    simp at hshape

private lemma mk_replicate_a (sg : Bool) (m : ℕ) :
    FreeGroup.mk (List.replicate m ((0 : Fin 2), sg)) = if sg then a ^ m else a⁻¹ ^ m := by
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_mk, (isReduced_replicate 0 sg m).reduce_eq]
  cases sg
  · rw [if_neg Bool.false_ne_true, inv_pow, FreeGroup.toWord_inv, a, FreeGroup.toWord_of_pow]
    simp [FreeGroup.invRev]
  · rw [if_pos rfl, a, FreeGroup.toWord_of_pow]

private lemma mk_replicate_b (sg : Bool) (m : ℕ) :
    FreeGroup.mk (List.replicate m ((1 : Fin 2), sg)) = if sg then b ^ m else b⁻¹ ^ m := by
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_mk, (isReduced_replicate 1 sg m).reduce_eq]
  cases sg
  · rw [if_neg Bool.false_ne_true, inv_pow, FreeGroup.toWord_inv, b, FreeGroup.toWord_of_pow]
    simp [FreeGroup.invRev]
  · rw [if_pos rfl, b, FreeGroup.toWord_of_pow]

private lemma lower_bound_ge_three (n : ℕ) (hn : 3 ≤ n) : ∃ m ∈ attainable n, 2 * (n + 1) ≤ m := by
  set p : ℕ := (n + 1) / 2
  set q : ℕ := n + 1 - p
  have hp : 2 ≤ p := by omega
  have hq : 2 ≤ q := by omega
  have hpq : p ≤ q := by omega
  have hqp1 : q ≤ p + 1 := by omega
  have hsum : p + q = n + 1 := by omega
  let r : F := a ^ p * b⁻¹ ^ q
  let K : Subgroup F := Subgroup.normalClosure {r}
  let π := intHom (q : ℤ) (p : ℤ)
  have hπ_r : π r = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [r, map_mul, map_pow, map_inv, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_one,
      π, intHom, a, b, FreeGroup.lift_apply_of, toAdd_ofAdd]
    norm_num
    ring
  have hK_le_pi : K ≤ π.ker :=
    Subgroup.normalClosure_le_normal fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact MonoidHom.mem_ker.mpr hπ_r
  have hK_le_psi : K ≤ (psi p q hp hq).ker :=
    Subgroup.normalClosure_le_normal fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact MonoidHom.mem_ker.mpr (psi_rel p q hp hq)
  have hno : noShort K n := by
    intro w hw hnorm
    change w.toWord.length ≤ n at hnorm
    by_contra hw1
    have hπw : Multiplicative.toAdd (π w) = 0 := by
      rw [MonoidHom.mem_ker.mp (hK_le_pi hw), toAdd_one]
    have hpsiw : psi p q hp hq w = 1 := MonoidHom.mem_ker.mp (hK_le_psi hw)
    have hlong := hasLongRun_of_psi_eq_one hp hq hw1 hpsiw
    rcases hlong with ⟨sg, L₁, L₂, hL⟩ | ⟨sg, L₁, L₂, hL⟩
    · have hlen_w : w.toWord.length = L₁.length + p + L₂.length := by
        rw [hL]; simp [List.length_append, add_assoc]
      have hlen12 : L₁.length + L₂.length ≤ q - 1 := by omega
      let u : F := FreeGroup.mk L₁
      let v : F := FreeGroup.mk L₂
      let mid : F := FreeGroup.mk (List.replicate p ((0 : Fin 2), sg))
      have hw_eq : w = u * mid * v := by
        rw [← FreeGroup.mk_toWord (x := w), hL, FreeGroup.mul_mk, FreeGroup.mul_mk]
      have hmid_eq : mid = if sg then a ^ p else a⁻¹ ^ p := mk_replicate_a sg p
      have hpsi_mid : psi p q hp hq mid = 1 := by
        have hp1 : permGen p q hp hq true ^ p = 1 := permGen_pow_cap hp hq true
        rw [hmid_eq]
        cases sg
        · simp [psi, a, inv_pow, hp1]
        · simp [psi, a, hp1]
      let z : F := u * v
      have hpsi_z : psi p q hp hq z = 1 := by
        have h1 : psi p q hp hq w = psi p q hp hq u * psi p q hp hq mid * psi p q hp hq v := by
          rw [hw_eq, map_mul, map_mul]
        rw [hpsiw, hpsi_mid, mul_one, ← map_mul] at h1
        exact h1.symm
      have hz_norm : z.toWord.length ≤ q - 1 := by
        have h1 : z = FreeGroup.mk (L₁ ++ L₂) := by simp [z, u, v, FreeGroup.mul_mk]
        change FreeGroup.norm z ≤ q - 1
        rw [h1]
        exact (FreeGroup.norm_mk_le).trans (by simp; omega)
      have hπ_mid : Multiplicative.toAdd (π mid) = (if sg then (1 : ℤ) else -1) * (p : ℤ) * q := by
        rw [hmid_eq]
        cases sg <;> simp [π, intHom, a]
      by_cases hz1 : z = 1
      · have huv_pi : Multiplicative.toAdd (π u) + Multiplicative.toAdd (π v) = 0 := by
          have := congrArg (fun g => Multiplicative.toAdd (π g)) hz1
          simpa [z, map_mul, toAdd_mul, toAdd_one] using this
        have hw_pi : Multiplicative.toAdd (π w) =
            Multiplicative.toAdd (π u) + Multiplicative.toAdd (π mid) + Multiplicative.toAdd (π v) := by
          simp only [hw_eq, map_mul, toAdd_mul]
        rw [hπw] at hw_pi
        have hmid0 : Multiplicative.toAdd (π mid) = 0 := by linarith
        rw [hπ_mid] at hmid0
        cases sg <;> simp at hmid0 <;> omega
      · have hz_long := hasLongRun_of_psi_eq_one hp hq hz1 hpsi_z
        rcases hz_long with ⟨sg', M₁, M₂, hM⟩ | ⟨sg', M₁, M₂, hM⟩
        · have hz_len : z.toWord.length = M₁.length + p + M₂.length := by
            rw [hM]; simp [List.length_append, add_assoc]
          have hqp : q = p + 1 := by omega
          have hz_len_p : z.toWord.length = p := by omega
          have hM12 : M₁ = [] ∧ M₂ = [] := by
            have h1 : M₁.length = 0 := by omega
            have h2 : M₂.length = 0 := by omega
            exact ⟨List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2⟩
          have hz_rep : z.toWord = List.replicate p ((0 : Fin 2), sg') := by
            rw [hM, hM12.1, hM12.2]; simp
          have hL12_len : (L₁ ++ L₂).length = p := by
            have hle : z.toWord.length ≤ (L₁ ++ L₂).length := by
              change FreeGroup.norm z ≤ (L₁ ++ L₂).length
              rw [show z = FreeGroup.mk (L₁ ++ L₂) by simp [z, u, v, FreeGroup.mul_mk]]
              exact FreeGroup.norm_mk_le
            simp only [List.length_append] at hle ⊢
            omega
          have hL12_red : FreeGroup.IsReduced (L₁ ++ L₂) := by
            by_contra hnred
            rw [FreeGroup.isReduced_iff_not_step] at hnred
            push Not at hnred
            obtain ⟨L', hstep⟩ := hnred
            have hmk_eq : FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk L' := Quot.sound hstep
            have hlen_step : L'.length + 2 = (L₁ ++ L₂).length := red_step_length hstep
            have hnorm_lt : z.toWord.length ≤ L'.length := by
              change FreeGroup.norm z ≤ L'.length
              rw [show z = FreeGroup.mk (L₁ ++ L₂) by simp [z, u, v, FreeGroup.mul_mk], hmk_eq]
              exact FreeGroup.norm_mk_le
            have hlen12' : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
            omega
          have hz_eq_L12 : L₁ ++ L₂ = List.replicate p ((0 : Fin 2), sg') := by
            rw [← hz_rep, show z = FreeGroup.mk (L₁ ++ L₂) by simp [z, u, v, FreeGroup.mul_mk],
              FreeGroup.toWord_mk, hL12_red.reduce_eq]
          have hw_pi : Multiplicative.toAdd (π w) =
              Multiplicative.toAdd (π z) + Multiplicative.toAdd (π mid) := by
            simp only [hw_eq, z, map_mul, toAdd_mul]
            ring
          have hπz : Multiplicative.toAdd (π z) = (if sg' then (1 : ℤ) else -1) * (p : ℤ) * q := by
            rw [← FreeGroup.mk_toWord (x := z), hz_rep, intHom_apply_mk]
            cases sg' <;> simp
          have hred_w : FreeGroup.IsReduced (L₁ ++ List.replicate p ((0 : Fin 2), sg) ++ L₂) := by
            rw [← hL]; exact FreeGroup.isReduced_toWord
          have hsg_eq : sg' = sg := by
            by_cases hL1 : L₁ = []
            · have hL2 : L₂ ≠ [] := by
                intro h2; rw [hL1, h2] at hL12_len; simp at hL12_len; omega
              have hL2_eq : L₂ = List.replicate p ((0 : Fin 2), sg') := by
                simpa [hL1] using hz_eq_L12
              have hlast : List.replicate p ((0 : Fin 2), sg) =
                  List.replicate (p - 1) ((0 : Fin 2), sg) ++ [((0 : Fin 2), sg)] := by
                rw [← List.replicate_succ', show p - 1 + 1 = p by omega]
              have hfirst : List.replicate p ((0 : Fin 2), sg') =
                  ((0 : Fin 2), sg') :: List.replicate (p - 1) ((0 : Fin 2), sg') := by
                rw [← List.replicate_succ, show p - 1 + 1 = p by omega]
              rw [hL1, List.nil_append, hL2_eq, hlast, hfirst, List.append_assoc] at hred_w
              exact (isReduced_adj hred_w rfl).symm
            · have hlastL1 : L₁.getLast hL1 = ((0 : Fin 2), sg') := by
                have h0 : L₁.getLast hL1 ∈ L₁ ++ L₂ :=
                  List.mem_append_left L₂ (List.getLast_mem hL1)
                rw [hz_eq_L12, List.mem_replicate] at h0
                exact h0.2
              have hL1_eq : L₁ = L₁.dropLast ++ [((0 : Fin 2), sg')] := by
                rw [← hlastL1]; exact (List.dropLast_append_getLast hL1).symm
              have hrep_eq : List.replicate p ((0 : Fin 2), sg) =
                  ((0 : Fin 2), sg) :: List.replicate (p - 1) ((0 : Fin 2), sg) := by
                rw [← List.replicate_succ, show p - 1 + 1 = p by omega]
              rw [hL1_eq, hrep_eq, List.append_assoc, List.append_assoc] at hred_w
              exact isReduced_adj hred_w rfl
          rw [hπw, hπz, hπ_mid, hsg_eq] at hw_pi
          have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
          cases sg <;> simp at hw_pi <;> nlinarith
        · have hz_len : z.toWord.length = M₁.length + q + M₂.length := by
            rw [hM]; simp [List.length_append, add_assoc]
          omega
    · have hlen_w : w.toWord.length = L₁.length + q + L₂.length := by
        rw [hL]; simp [List.length_append, add_assoc]
      have hlen12 : L₁.length + L₂.length ≤ p - 1 := by omega
      let u : F := FreeGroup.mk L₁
      let v : F := FreeGroup.mk L₂
      let mid : F := FreeGroup.mk (List.replicate q ((1 : Fin 2), sg))
      have hw_eq : w = u * mid * v := by
        rw [← FreeGroup.mk_toWord (x := w), hL, FreeGroup.mul_mk, FreeGroup.mul_mk]
      have hmid_eq : mid = if sg then b ^ q else b⁻¹ ^ q := mk_replicate_b sg q
      have hpsi_mid : psi p q hp hq mid = 1 := by
        have hq1 : permGen p q hp hq false ^ q = 1 := permGen_pow_cap hp hq false
        rw [hmid_eq]
        cases sg
        · simp [psi, b, inv_pow, hq1]
        · simp [psi, b, hq1]
      let z : F := u * v
      have hpsi_z : psi p q hp hq z = 1 := by
        have h1 : psi p q hp hq w = psi p q hp hq u * psi p q hp hq mid * psi p q hp hq v := by
          rw [hw_eq, map_mul, map_mul]
        rw [hpsiw, hpsi_mid, mul_one, ← map_mul] at h1
        exact h1.symm
      have hz_norm : z.toWord.length ≤ p - 1 := by
        have h1 : z = FreeGroup.mk (L₁ ++ L₂) := by simp [z, u, v, FreeGroup.mul_mk]
        change FreeGroup.norm z ≤ p - 1
        rw [h1]
        exact (FreeGroup.norm_mk_le).trans (by simp; omega)
      have hz1 : z = 1 := by
        by_contra hz_ne
        have hz_long := hasLongRun_of_psi_eq_one hp hq hz_ne hpsi_z
        rcases hz_long with ⟨sg', M₁, M₂, hM⟩ | ⟨sg', M₁, M₂, hM⟩
        · have hz_len : z.toWord.length = M₁.length + p + M₂.length := by
            rw [hM]; simp [List.length_append, add_assoc]
          omega
        · have hz_len : z.toWord.length = M₁.length + q + M₂.length := by
            rw [hM]; simp [List.length_append, add_assoc]
          omega
      have huv_pi : Multiplicative.toAdd (π u) + Multiplicative.toAdd (π v) = 0 := by
        have := congrArg (fun g => Multiplicative.toAdd (π g)) hz1
        simpa [z, map_mul, toAdd_mul, toAdd_one] using this
      have hπ_mid : Multiplicative.toAdd (π mid) = (if sg then (1 : ℤ) else -1) * (p : ℤ) * q := by
        rw [hmid_eq]
        cases sg <;> simp [π, intHom, b] <;> ring
      have hw_pi : Multiplicative.toAdd (π w) =
          Multiplicative.toAdd (π u) + Multiplicative.toAdd (π mid) + Multiplicative.toAdd (π v) := by
        simp only [hw_eq, map_mul, toAdd_mul]
      rw [hπw] at hw_pi
      have hmid0 : Multiplicative.toAdd (π mid) = 0 := by linarith
      rw [hπ_mid] at hmid0
      cases sg <;> simp at hmid0 <;> omega
  let fwdList : ℕ → List (Fin 2 × Bool) := fun i =>
    if i < p then
      List.replicate (p - i) ((0 : Fin 2), true) ++
        List.replicate q ((1 : Fin 2), false) ++ List.replicate i ((0 : Fin 2), true)
    else
      let j := i - p + 1
      List.replicate j ((1 : Fin 2), false) ++
        List.replicate p ((0 : Fin 2), true) ++ List.replicate (q - j) ((1 : Fin 2), false)
  let bwdList : ℕ → List (Fin 2 × Bool) := fun i => FreeGroup.invRev (fwdList i)
  let allWords : List (List (Fin 2 × Bool)) :=
    (List.range (p + q)).map fwdList ++ (List.range (p + q)).map bwdList
  have hfwd_only : ∀ i, ∀ z ∈ fwdList i, z = ((0 : Fin 2), true) ∨ z = ((1 : Fin 2), false) := by
    intro i z hz
    dsimp only [fwdList] at hz
    split_ifs at hz
    · simp only [List.mem_append, List.mem_replicate] at hz
      rcases hz with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> simp [h]
    · simp only [List.mem_append, List.mem_replicate] at hz
      rcases hz with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> simp [h]
  have hfwd_red : ∀ i < p + q, FreeGroup.IsReduced (fwdList i) :=
    fun i _ => isReduced_of_only_a_pos_b_neg (fwdList i) (hfwd_only i)
  have hbwd_red : ∀ i < p + q, FreeGroup.IsReduced (bwdList i) := by
    intro i hi
    rw [FreeGroup.isReduced_iff_not_step]
    intro L' hstep
    have hstep' := FreeGroup.Red.Step.invRev hstep
    change FreeGroup.Red.Step (FreeGroup.invRev (FreeGroup.invRev (fwdList i))) _ at hstep'
    rw [FreeGroup.invRev_invRev] at hstep'
    exact (FreeGroup.isReduced_iff_not_step.mp (hfwd_red i hi)) _ hstep'
  have hfwd_len : ∀ i < p + q, (fwdList i).length = n + 1 := by
    intro i hi
    dsimp only [fwdList]
    split_ifs <;> simp [List.length_append] <;> omega
  have hbwd_len : ∀ i < p + q, (bwdList i).length = n + 1 := by
    intro i hi
    dsimp only [bwdList]
    rw [FreeGroup.invRev_length]
    exact hfwd_len i hi
  have hfwd_mem : ∀ i < p + q, FreeGroup.mk (fwdList i) ∈ K := by
    intro i hi
    have hrK : r ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton r)
    have hK_norm : K.Normal := Subgroup.normalClosure_normal
    have hmk_rep_a : ∀ m : ℕ, FreeGroup.mk (List.replicate m ((0 : Fin 2), true)) = a ^ m := by
      intro m; simpa using mk_replicate_a true m
    have hmk_rep_b : ∀ m : ℕ, FreeGroup.mk (List.replicate m ((1 : Fin 2), false)) = b⁻¹ ^ m := by
      intro m; simpa using mk_replicate_b false m
    dsimp only [fwdList]
    split_ifs with hip
    · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hmk_rep_a, hmk_rep_b, hmk_rep_a]
      have hconj : a ^ (p - i) * b⁻¹ ^ q * a ^ i = (a ^ i)⁻¹ * r * a ^ i := by
        dsimp only [r]
        have hp_eq : a ^ p = a ^ i * a ^ (p - i) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp_eq]
        group
      rw [hconj]
      exact hK_norm.conj_mem' r hrK (a ^ i)
    · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hmk_rep_b, hmk_rep_a, hmk_rep_b]
      set j : ℕ := i - p + 1
      have hjq : j ≤ q := by omega
      have hconj : b⁻¹ ^ j * a ^ p * b⁻¹ ^ (q - j) = b⁻¹ ^ j * r * (b⁻¹ ^ j)⁻¹ := by
        dsimp only [r]
        have hq_eq : b⁻¹ ^ q = b⁻¹ ^ (q - j) * b⁻¹ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjq]
        rw [hq_eq]
        group
      rw [hconj]
      exact hK_norm.conj_mem r hrK (b⁻¹ ^ j)
  have hbwd_mem : ∀ i < p + q, FreeGroup.mk (bwdList i) ∈ K := by
    intro i hi
    have hinv : FreeGroup.mk (bwdList i) = (FreeGroup.mk (fwdList i))⁻¹ := by
      dsimp only [bwdList]; exact FreeGroup.inv_mk.symm
    rw [hinv]
    exact K.inv_mem (hfwd_mem i hi)
  have htakeWhile_rep : ∀ (m : ℕ) (x y : Fin 2 × Bool) (t : List (Fin 2 × Bool)),
      x ≠ y → (List.replicate m x ++ y :: t).takeWhile (fun z => decide (z = x)) =
        List.replicate m x := by
    intro m x y t hxy
    induction m with
    | zero => simp [Ne.symm hxy]
    | succ m ih => simp [List.replicate_succ, ih]
  have hfwd_inj : Set.InjOn fwdList {i : ℕ | i < p + q} := by
    intro i₁ hi₁ i₂ hi₂ heq
    have htw_a : ∀ i < p + q,
        ((fwdList i).takeWhile (fun z => decide (z = ((0 : Fin 2), true)))).length =
          if i < p then p - i else 0 := by
      intro i hi
      dsimp only [fwdList]
      split_ifs with hip
      · have hrep_q : List.replicate q ((1 : Fin 2), false) =
            ((1 : Fin 2), false) :: List.replicate (q - 1) ((1 : Fin 2), false) := by
          rw [← List.replicate_succ, show q - 1 + 1 = q by omega]
        rw [hrep_q, List.append_assoc, List.cons_append,
          htakeWhile_rep (p - i) (0, true) (1, false) _ (by decide), List.length_replicate]
      · have hj : i - p + 1 = (i - p) + 1 := rfl
        rw [hj, List.replicate_succ, List.cons_append, List.cons_append]
        simp [List.takeWhile]
    have htw_b : ∀ i < p + q,
        ((fwdList i).takeWhile (fun z => decide (z = ((1 : Fin 2), false)))).length =
          if i < p then 0 else i - p + 1 := by
      intro i hi
      dsimp only [fwdList]
      split_ifs with hip
      · have hrep_p : List.replicate (p - i) ((0 : Fin 2), true) =
            ((0 : Fin 2), true) :: List.replicate (p - i - 1) ((0 : Fin 2), true) := by
          rw [← List.replicate_succ, show p - i - 1 + 1 = p - i by omega]
        rw [hrep_p, List.cons_append, List.cons_append]
        simp [List.takeWhile]
      · have hrep_p : List.replicate p ((0 : Fin 2), true) =
            ((0 : Fin 2), true) :: List.replicate (p - 1) ((0 : Fin 2), true) := by
          rw [← List.replicate_succ, show p - 1 + 1 = p by omega]
        rw [hrep_p, List.append_assoc, List.cons_append,
          htakeWhile_rep (i - p + 1) (1, false) (0, true) _ (by decide), List.length_replicate]
    have ha := htw_a i₁ hi₁
    have hb := htw_b i₁ hi₁
    rw [heq, htw_a i₂ hi₂] at ha
    rw [heq, htw_b i₂ hi₂] at hb
    split_ifs at ha hb <;> omega
  have hbwd_inj : Set.InjOn bwdList {i : ℕ | i < p + q} := by
    intro i₁ hi₁ i₂ hi₂ heq
    apply hfwd_inj hi₁ hi₂
    have := congrArg FreeGroup.invRev heq
    simpa [bwdList, FreeGroup.invRev_invRev] using this
  have hnodup_fwd : ((List.range (p + q)).map fwdList).Nodup :=
    (List.nodup_range).map_on (fun i₁ hi₁ i₂ hi₂ h =>
      hfwd_inj (List.mem_range.mp hi₁) (List.mem_range.mp hi₂) h)
  have hnodup_bwd : ((List.range (p + q)).map bwdList).Nodup :=
    (List.nodup_range).map_on (fun i₁ hi₁ i₂ hi₂ h =>
      hbwd_inj (List.mem_range.mp hi₁) (List.mem_range.mp hi₂) h)
  have hdisj : List.Disjoint ((List.range (p + q)).map fwdList)
      ((List.range (p + q)).map bwdList) := by
    intro w hwf hwb
    simp only [List.mem_map, List.mem_range] at hwf hwb
    obtain ⟨i, hi, rfl⟩ := hwf
    obtain ⟨j, _, heq⟩ := hwb
    have ha_mem : ((0 : Fin 2), true) ∈ fwdList i := by
      dsimp only [fwdList]
      split_ifs with hip
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [← heq] at ha_mem
    dsimp only [bwdList] at ha_mem
    rw [FreeGroup.invRev] at ha_mem
    simp only [List.mem_map, List.mem_reverse] at ha_mem
    obtain ⟨z, hzL, hzeq⟩ := ha_mem
    rcases hfwd_only j z hzL with rfl | rfl <;> simp at hzeq
  have hnodup_all : allWords.Nodup :=
    List.Nodup.append hnodup_fwd hnodup_bwd hdisj
  have hle : allWords.length ≤ relationCount K n := by
    refine card_of_reduced_list n K hno allWords hnodup_all ?_ ?_ ?_
    · intro w hw
      simp only [allWords, List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hfwd_red i hi
      · exact hbwd_red i hi
    · intro w hw
      simp only [allWords, List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hfwd_len i hi
      · exact hbwd_len i hi
    · intro w hw
      simp only [allWords, List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hfwd_mem i hi
      · exact hbwd_mem i hi
  have hall_len : allWords.length = 2 * (n + 1) := by
    simp [allWords, hsum]; omega
  rw [hall_len] at hle
  exact ⟨relationCount K n, ⟨K, Subgroup.normalClosure_normal, hno, rfl⟩, hle⟩

end AmalgamatedModel

end MO55737Proof

theorem OMA.solution : OMA.R_mo_55737_R2.H1 := by
  intro n
  refine ⟨?_, ?_⟩
  · rcases n with _ | _ | _ | n
    · exact MO55737Proof.lower_bound_zero
    · exact MO55737Proof.lower_bound_one
    · exact MO55737Proof.lower_bound_two
    · exact MO55737Proof.lower_bound_ge_three (n + 3) (by omega)
  · rintro m ⟨K, _, hno, rfl⟩
    exact (MO55737Proof.upper_bound_and_finite n K hno).2
