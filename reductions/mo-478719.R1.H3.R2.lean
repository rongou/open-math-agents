import OMAReductions.R_mo_478719_R1

/-!
# Finite free sets and distribution-free prediction

Credit: @shalunov

For positive sample size, the zero upper bound is equivalent to the existence
of arbitrarily large finite free sets for every finite-valued set map of that
arity. A bounded free-set size yields a positive distribution-independent
success probability by selecting ordered subsamples. The converse tests the
strategy on the uniform law on a free support. A Kuratowski lifting step
reduces the zero range to testing positive even sample sizes at their matching cardinal indices.

The finite set-mapping formulation and its connection with the theorem of
Komjáth and Shelah are also recorded in PR #253096. That proposed reduction
uses free supports to prove an upper bound. The converse and the transfer
between sample sizes above establish the implications used here.

P. Komjáth and S. Shelah, Two consistency results on set mappings,
Journal of Symbolic Logic 65 (2000), 333–338, Theorem 1.
-/

namespace OMA.R_mo_478719_R1_H3_R2
open OMA.S_mo_478719 Classical
noncomputable section
/-- At equal cardinal index and positive even sample size, no strategy has
a strictly positive distribution-independent success guarantee. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ (X : Type), Cardinal.mk X = Cardinal.aleph n →
    ∀ p ∈ guarantees X n, p ≤ 0

/-- Above the zero range, a learner depending only on the unordered sample
can be tested against uniform laws on finite supports. -/
def H2 : Prop :=
  ∀ (k n : ℕ), k < n → ∀ X : Type, Cardinal.mk X = Cardinal.aleph k →
    ∀ (F : Finset X → Finset X) (ε : ℝ), 0 < ε →
      ∃ s : Finset X, s.Nonempty ∧
        win s (fun _ => (s.card : ℝ)⁻¹) (fun l => F l.toFinset) n [] <
          ((↑(n-k : ℕ) : ℝ) / (n+1)) + ε

section FreeSetLemmas
/-- Every finite-valued set map on n-element inputs has arbitrarily large finite free sets. -/
private def largeFree (X : Type) (n : ℕ) : Prop :=
  ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
    ∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t

private theorem bounded_win {X : Type} (s : Finset X) (g : List X → Finset X)
    (u : ℝ) (hu : 0 ≤ u) (hmass : ∑ _x ∈ s, u = 1) (n : ℕ) (l : List X) :
    win s (fun _ => u) g n l ≤ 1 := by
  classical
  induction n generalizing l with
  | zero =>
    simp only [win]
    calc
      _ ≤ ∑ _x ∈ s, u := Finset.sum_le_sum fun x _ => by split <;> simp_all
      _ = 1 := hmass
  | succ n ih =>
    simp only [win]
    calc
      _ ≤ ∑ _x ∈ s, u * 1 := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ih (x :: l)) hu
      _ = 1 := by simpa only [mul_one] using hmass

private theorem zero_upper_of_free {X : Type} {n : ℕ}
    (hfree : ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
      ∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t)
    (p : ℝ) (hp : p ∈ guarantees X n) : p ≤ 0 := by
  classical
  obtain ⟨g, hg⟩ := hp
  let F (t : Finset X) := t.toList.permutations.toFinset.biUnion g
  have henv (l : List X) (hl : l.Nodup) : g l ⊆ F l.toFinset := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨l, List.mem_toFinset.mpr (List.mem_permutations.mpr ?_), hx⟩
    exact (List.toFinset_toList hl).symm
  by_contra! hpos
  obtain ⟨m, hm⟩ := exists_nat_gt (((n+1:ℕ) : ℝ) * n / p)
  obtain ⟨s, hs, hfreeS⟩ := hfree F (m+1)
  have hspos : 0 < s.card := by omega
  have hd : (0:ℝ) < s.card := by exact_mod_cast hspos
  let u : ℝ := (s.card : ℝ)⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr hd.le
  have mass : ∑ _x ∈ s, u = 1 := by simp [u, hd.ne']
  have count_bound (l : List X) (hl : l.Nodup) (hlen : l.length ≤ n) : ∑ x ∈ s, (if x ∈ l then u else 0) ≤ (n : ℝ) * u := by
    rw [← Finset.sum_filter]
    have hcard : (s.filter (· ∈ l)).card ≤ n :=
      (Finset.card_le_card (t := l.toFinset) (fun _ hx =>
        List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)).trans
        (by rw [List.toFinset_card_of_nodup hl]; omega)
    simpa using mul_le_mul_of_nonneg_right (show ((s.filter (· ∈ l)).card : ℝ) ≤ n by
      exact_mod_cast hcard) hu
  have bound (i : ℕ) (l : List X) (hl : l.Nodup) (hsub : l.toFinset ⊆ s)
      (hlen : l.length + i = n) :
      win s (fun _ => u) g i l ≤ (i+1 : ℕ) * (n:ℝ) * u := by
    induction i generalizing l with
    | zero =>
      simp only [win, Nat.zero_add, Nat.cast_one, one_mul]
      apply le_trans (Finset.sum_le_sum (s := s) (g := fun x => if x ∈ l then u else 0) ?_) (count_bound l hl (by omega))
      intro x hx
      by_cases hxl : x ∈ l
      · by_cases hxg : x ∈ g l <;> simp [hxg, hxl, hu]
      · have hout := hfreeS l.toFinset hsub (by simpa [List.toFinset_card_of_nodup hl] using hlen) x hx
          (fun h => hxl (List.mem_toFinset.mp h))
        simp [hxl, show x ∉ g l from fun h => hout (henv l hl h)]
    | succ i ih =>
      let b : ℝ := ((i+1:ℕ):ℝ) * n * u
      have hb : 0 ≤ b := by dsimp [b]; positivity
      calc
        win s (fun _ => u) g (i+1) l ≤ ∑ x ∈ s, ((if x ∈ l then u else 0) + u*b) := by
          unfold win
          apply Finset.sum_le_sum
          intro x hx
          by_cases hxl : x ∈ l
          · simp only [if_pos hxl]
            have h := mul_le_mul_of_nonneg_left (bounded_win s g u hu mass i (x::l)) hu
            rw [mul_one] at h
            linarith [mul_nonneg hu hb]
          · simp only [if_neg hxl, zero_add]
            apply mul_le_mul_of_nonneg_left _ hu
            apply ih (x::l) (List.nodup_cons.mpr ⟨hxl, hl⟩)
            · simpa using (Finset.insert_subset hx hsub)
            · simp only [List.length_cons]; omega
        _ ≤ (n : ℝ) * u + b := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]
          exact add_le_add (count_bound l hl (by omega)) le_rfl
        _ = _ := by dsimp [b]; push_cast; ring
  have hw := (hg s (fun _ => u) (fun _ _ => hu) mass).trans
    (bound n [] (by simp) (by simp) (by simp))
  have hsize : (((n+1:ℕ):ℝ) * n) / p < s.card :=
    hm.trans_le (by exact_mod_cast (show m ≤ s.card by omega))
  have hnumer := (div_lt_iff₀ hpos).mp hsize
  have hpm : p * s.card ≤ ((n+1:ℕ):ℝ) * n := by
    simpa only [u, ← div_eq_mul_inv] using (le_div_iff₀ hd).mp hw
  linarith [mul_comm (s.card : ℝ) p]

private theorem upper_from_unordered {X : Type} {k n : ℕ} (hkn : k < n)
    (hX : Cardinal.mk X = Cardinal.aleph k) (pos : H2)
    {p : ℝ} (hp : p ∈ guarantees X n) : p ≤ ((↑(n-k : ℕ) : ℝ) / (n+1)) := by
  classical
  obtain ⟨g, hg⟩ := hp
  let F (t : Finset X) : Finset X :=
    Finset.univ.biUnion fun v : Fin n → t => g (List.ofFn fun j => (v j).val)
  have henclose (l : List X) (hl : l.length = n) : g l ⊆ F l.toFinset := by
    let v (j : Fin n) : l.toFinset :=
      ⟨l.get (Fin.cast hl.symm j), List.mem_toFinset.mpr (List.get_mem _ _)⟩
    have eq : List.ofFn (fun j => (v j).val) = l := by subst n; simp [v]
    exact fun _ hx => Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, eq.symm ▸ hx⟩
  by_contra! h
  let q : ℝ := ((↑(n-k : ℕ) : ℝ) / (n+1))
  obtain ⟨s, hs, hwin⟩ := pos k n hkn X hX F (p-q) (sub_pos.mpr h)
  let u : ℝ := (s.card : ℝ)⁻¹
  have hd : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hu : 0 ≤ u := inv_nonneg.mpr hd.le
  have mono (i : ℕ) (l : List X) (hl : l.length + i = n) :
      win s (fun _ => u) g i l ≤ win s (fun _ => u) (fun l => F l.toFinset) i l := by
    induction i generalizing l with
    | zero =>
      simp only [win]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ g l
      · simp [hx, henclose l (by simpa using hl) hx]
      · by_cases hF : x ∈ F l.toFinset <;> simp [hx, hF, hu]
    | succ i ih =>
      simp only [win]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (ih (x::l) (by simp only [List.length_cons]; omega)) hu
  have hmass : ∑ _x ∈ s, u = 1 := by simp [u, hd.ne']
  have hl := (hg s (fun _ => u) (fun _ _ => hu) hmass).trans (mono n [] (by simp))
  change win s (fun _ => u) (fun l => F l.toFinset) n [] < q + (p-q) at hwin
  linarith

private theorem restrict_free {X Y : Type} (e : X ↪ Y) {n : ℕ}
    (h : largeFree X n) : largeFree Y n := by
  classical
  intro F m
  let G (t : Finset X) := (F (t.map e)).preimage e e.injective.injOn
  obtain ⟨s, hs, hfree⟩ := h G m
  refine ⟨s.map e, by simpa using hs, ?_⟩
  intro t ht hc y hy hyt
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  let u := t.preimage e e.injective.injOn
  have hu : u.map e = t := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_preimage.mp ha
    · intro hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (ht hz)
      exact Finset.mem_map.mpr ⟨a, Finset.mem_preimage.mpr hz, rfl⟩
  have huc : u.card = n := by simpa [← hu] using hc
  have hxu : x ∉ u := fun h => hyt (Finset.mem_preimage.mp h)
  intro hin
  have hG : x ∈ G u := Finset.mem_preimage.mpr (hu.symm ▸ hin)
  exact hfree u (Finset.preimage_subset ht) huc x hx hxu hG

/-- Kuratowski's lifting step, transferring finite free sets from successor
arity to the preceding cardinal. -/
private theorem lift_free {X Y : Type} [LinearOrder Y]
    (e : ∀ y : Y, Set.Iio y ↪ X) (n : ℕ) :
    largeFree Y (n+1) → largeFree X n := by
  classical
  intro h F m
  let cut (z : Y) (s : Finset Y) : Finset X :=
    (s.subtype (· < z)).map (e z)
  let pull (z : Y) (t : Finset X) : Finset Y :=
    (t.preimage (e z) (e z).injective.injOn).map (Function.Embedding.subtype _)
  let H (s : Finset Y) : Finset Y :=
    if hs : s.Nonempty then
      let z := s.max' hs
      pull z (F (cut z s))
    else ∅
  obtain ⟨s, hsize, hfree⟩ := h H (m+1)
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let z := s.max' hs
  have hz : z ∈ s := s.max'_mem hs
  have hfilter : s.filter (· < z) = s.erase z := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun hq => ⟨hq.2.ne, hq.1⟩
    · exact fun hq => ⟨hq.2, lt_of_le_of_ne (s.le_max' _ hq.2) hq.1⟩
  have hcard : (s.subtype (· < z)).card = (s.erase z).card := by
    rw [← hfilter, ← Finset.subtype_map, Finset.card_map]
  refine ⟨cut z s, ?_, ?_⟩
  · have hlen : (cut z s).card = (s.erase z).card :=
      (Finset.card_map (s := s.subtype (· < z)) (e z)).trans hcard
    rw [hlen, Finset.card_erase_of_mem hz]
    omega
  intro t ht hn x hx hxnot hbad
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
  let vmap : Set.Iio z ↪ Y := Function.Embedding.subtype _
  let w := insert z (u.map vmap)
  have below (q : Y) (hq : q ∈ u.map vmap) : q < z := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq
    exact i.property
  have hzw : z ∈ w := Finset.mem_insert_self _ _
  have wne : w.Nonempty := ⟨z, hzw⟩
  have wmax : w.max' wne = z := by
    apply le_antisymm (w.max'_le wne z fun q hq => ?_) (w.le_max' _ hzw)
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact le_rfl
    · exact (below _ hq).le
  have wsub : w ⊆ s := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_subtype.mp (hu hi)
  have wcard : w.card = n+1 := by
    have hzu : z ∉ u.map vmap := fun hh => (lt_irrefl _) (below _ hh)
    simpa [w, hzu] using hn
  have wcut : w.subtype (· < z) = u := by
    ext i
    rw [Finset.mem_subtype, Finset.mem_insert]
    constructor
    · rintro (hi | hi)
      · exact (i.property.ne hi).elim
      · exact (Finset.mem_map' vmap).mp hi
    · exact fun hi => Or.inr ((Finset.mem_map' vmap).mpr hi)
  have hvnot : v.val ∉ w := by
    intro hm
    rcases Finset.mem_insert.mp hm with he | he
    · exact v.property.ne he
    · exact hxnot ((Finset.mem_map' _).mpr ((Finset.mem_map' vmap).mp he))
  apply hfree w wsub wcard v.val (Finset.mem_subtype.mp hv) hvnot
  have hh : v ∈ (F (u.map (e z))).preimage (e z) (e z).injective.injOn := Finset.mem_preimage.mpr hbad
  have hHw : H w = pull z (F (cut z w)) := by
    simp only [H, dif_pos wne]
    exact congrArg (fun q : Y => pull q (F (cut q w))) wmax
  have hcut : cut z w = u.map (e z) := congrArg (fun q : Finset (Set.Iio z) => q.map (e z)) wcut
  rw [hHw, hcut]
  exact (Finset.mem_map' vmap).mpr hh

private theorem iid_total {I S : Type} [DecidableEq I] [Fintype I] [Fintype S]
    (w : S → ℝ) (hw : ∑ x, w x = 1) :
    (∑ a : I → S, ∏ j, w (a j)) = 1 := by
  classical
  simpa only [hw, Finset.prod_const_one] using
    (Fintype.prod_sum (fun (_ : I) (x : S) => w x)).symm

private theorem total_weight_eq_one {X : Type} (M : ℕ) (s : Finset X) (w : X → ℝ)
    (hw : ∑ x ∈ s, w x = 1) :
    (∑ a : Fin M → s, ∏ j, w (a j).val) = 1 := by
  exact iid_total (I := Fin M) (fun x : s => w x.val) ((Finset.sum_attach s w).trans hw)

/-- Marginalizing the other coordinates of a finite independent sample leaves
exactly the product law on any listed distinct coordinates. -/
private theorem iid_event_marginal {I J S : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype S]
    (e : I ↪ J) (w : S → ℝ) (hw : ∑ x, w x = 1)
    (P : (I → S) → Prop) [DecidablePred P] :
    (∑ a : J → S, if P (a ∘ e) then ∏ j, w (a j) else 0) =
      ∑ b : I → S, if P b then ∏ i, w (b i) else 0 := by
  classical
  let C := (Set.range e)ᶜ
  let d : I ⊕ C ≃ J := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl C)).trans (Equiv.Set.sumCompl (Set.range e))
  let q : (J → S) ≃ ((I → S) × (C → S)) :=
    (Equiv.arrowCongr d.symm (Equiv.refl S)).trans (Equiv.sumArrowEquivProdArrow I C S)
  let term (b : I → S) := if P b then ∏ i, w (b i) else 0
  have hp (a : J → S) : (∏ j, w (a j)) = (∏ i, w (a (e i))) * ∏ c : C, w (a c.val) := by
    rw [← d.prod_comp (fun j => w (a j)), Fintype.prod_sum_type]
    rfl
  rw [Fintype.sum_equiv q _ (fun t => term t.1 * ∏ c, w (t.2 c)) (by
    intro a
    change (if P (a ∘ e) then ∏ j, w (a j) else 0) = term (a ∘ e) * ∏ c : C, w (a c.val)
    by_cases h : P (a ∘ e)
    · rw [if_pos h, show term (a ∘ e) = ∏ i, w (a (e i)) from if_pos h]
      exact hp a
    · rw [if_neg h, show term (a ∘ e) = 0 from if_neg h, zero_mul])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ y : C → S, term b * ∏ c, w (y c)) = term b
  rw [← Finset.mul_sum, iid_total (I := C) w hw, mul_one]

private theorem array_win {X : Type} (s : Finset X) (w : X → ℝ)
    (g : List X → Finset X) (n : ℕ) (l : List X) :
    win s w g n l = ∑ a : Fin (n+1) → s,
      if (a (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n => (a i.castSucc).val).reverse ++ l)
      then ∏ j, w (a j).val else 0 := by
  classical
  induction n generalizing l with
  | zero =>
    rw [win]
    let e : (Fin 1 → s) ≃ s := Equiv.funUnique (Fin 1) s
    rw [Fintype.sum_equiv e _ (fun x => if x.val ∈ g l then w x.val else 0)
      (fun a => by simp [e, Equiv.funUnique])]
    exact (Finset.sum_attach s _).symm
  | succ n ih =>
    let e : s × (Fin (n+1) → s) ≃ (Fin (n+2) → s) := Fin.consEquiv (fun _ => ↥s)
    rw [win, ← Finset.sum_attach s (fun x => w x * win s w g n (x :: l))]
    simp_rw [ih, Finset.mul_sum]
    let term (q : s × (Fin (n+1) → s)) := w q.1.val *
      (if (q.2 (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
        (q.2 i.castSucc).val).reverse ++ (q.1.val :: l)) then ∏ j, w (q.2 j).val else 0)
    rw [← Fintype.sum_equiv e term _ (by
      rintro ⟨x, a⟩
      let b : Fin (n+2) → s := Fin.cons (α := fun _ => ↥s) x a
      have hl : (List.ofFn fun i : Fin (n+1) => (b i.castSucc).val).reverse ++ l =
          (List.ofFn fun i : Fin n => (a i.castSucc).val).reverse ++ (x.val :: l) := by
        rw [List.ofFn_succ]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rfl
      change w x.val * (if (a (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
        (a i.castSucc).val).reverse ++ (x.val :: l)) then ∏ j, w (a j).val else 0) =
        (if (b (Fin.last (n+1))).val ∈ g ((List.ofFn fun i : Fin (n+1) =>
          (b i.castSucc).val).reverse ++ l) then ∏ j, w (b j).val else 0)
      rw [hl, show Fin.last (n+1) = (Fin.last n).succ from rfl, Fin.prod_univ_succ (fun j => w (b j).val)]
      simp only [b, Fin.cons_succ, Fin.cons_zero, mul_ite, mul_zero]), Fintype.sum_prod_type]
    rfl

private theorem embedded_win {X : Type} (n M : ℕ) (s : Finset X) (w : X → ℝ)
    (hw : ∑ x ∈ s, w x = 1) (g : List X → Finset X) (e : Fin (n+1) ↪ Fin M) :
    (∑ a : Fin M → s, if (a (e (Fin.last n))).val ∈ g ((List.ofFn fun i : Fin n =>
      (a (e i.castSucc)).val).reverse) then ∏ j, w (a j).val else 0) = win s w g n [] := by
  classical
  let P (b : Fin (n+1) → s) := (b (Fin.last n)).val ∈
    g ((List.ofFn fun i : Fin n => (b i.castSucc).val).reverse)
  rw [array_win]
  simpa only [P, Function.comp_apply, List.append_nil] using
    iid_event_marginal e (fun x : s => w x.val) ((Finset.sum_attach s w).trans hw) P

private theorem capture_coordinates {X : Type} {n M m : ℕ}
    (hn : 0 < n) (hnM : n + 1 ≤ M) (hmM : m ≤ M) (F : Finset X → Finset X)
    (bad : ¬ ∃ s : Finset X, m ≤ s.card ∧ ∀ t : Finset X, t ⊆ s → t.card = n →
      ∀ x ∈ s, x ∉ t → x ∉ F t) (a : Fin M → X) :
    ∃ e : Fin (n+1) ↪ Fin M,
      let l := (List.ofFn fun i : Fin n => a (e i.castSucc)).reverse
      a (e (Fin.last n)) ∈ l.toFinset ∪ F l.toFinset := by
  classical
  by_cases hi : Function.Injective a
  · let s := Finset.univ.image a
    have hs : s.card = M := by simp [s, Finset.card_image_of_injective _ hi]
    have h : ¬ (∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t) :=
      fun hfree => bad ⟨s, by simpa only [hs] using hmM, hfree⟩
    push Not at h
    obtain ⟨t, hts, ht, x, hxs, hxt, hxF⟩ := h
    let q := (t.equivFinOfCardEq ht).symm
    have lift (y : t) : ∃ j, a j = y.val := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hts y.property)
      exact ⟨j, hj⟩
    choose idx heq using lift
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxs
    let b : Fin n ↪ Fin M := ⟨fun i => idx (q i), fun i k h => q.injective
      (Subtype.ext ((heq _).symm.trans ((congrArg a h).trans (heq _))))⟩
    have hb (i : Fin n) : a (b i) = (q i).val := heq _
    have fresh : j ∉ Set.range b := by
      rintro ⟨i, rfl⟩
      apply hxt
      rw [← hj, hb i]
      exact (q i).property
    let e := Fin.Embedding.snoc b fresh
    refine ⟨e, Finset.mem_union_right _ ?_⟩
    have hlist : (List.ofFn (fun i : Fin n => a (e i.castSucc))).reverse.toFinset = t := by
      ext y
      simp only [List.mem_toFinset, List.mem_reverse, List.mem_ofFn,
        e, Fin.Embedding.snoc_castSucc, hb]
      constructor
      · rintro ⟨i,rfl⟩
        exact (q i).property
      · intro hy
        exact ⟨q.symm ⟨y,hy⟩, congrArg Subtype.val (q.apply_symm_apply _)⟩
    simpa only [hlist, e, Fin.Embedding.snoc_last, hj] using hxF
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
      by_contra! h
      exact hi fun _ _ he => h _ _ he
    let v : Fin n := ⟨0,hn⟩
    let base : Fin (n+1) ↪ Fin M := Fin.castLEEmb hnM
    let c := base v.castSucc
    let d := base (Fin.last n)
    have hcd : c ≠ d := fun h => Fin.castSucc_ne_last v (base.injective h)
    let u (z : Bool) := if z then c else d
    let u' (z : Bool) := if z then i else j
    obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair u u'
      (by intro b b' hb; cases b <;> cases b' <;> simp_all [u])
      (by intro b b' hb; cases b <;> cases b' <;> simp_all [u'])
    let e := base.trans perm.toEmbedding
    have he₁ : e v.castSucc = i := by simpa [e,c,u,u'] using hperm true
    have he₂ : e (Fin.last n) = j := by simpa [e,d,u,u'] using hperm false
    refine ⟨e, Finset.mem_union_left _ ?_⟩
    simp only [List.mem_toFinset, List.mem_reverse, List.mem_ofFn]
    exact ⟨v, by rw [he₁, he₂, hij]⟩

private theorem positive_guarantee_of_no_free_set {X : Type}
    (n : ℕ) (hn : 0 < n) (F : Finset X → Finset X) (m : ℕ)
    (bad : ¬ ∃ s : Finset X, m ≤ s.card ∧ ∀ t : Finset X, t ⊆ s → t.card = n →
      ∀ x ∈ s, x ∉ t → x ∉ F t) :
    ∃ p : ℝ, 0 < p ∧ p ∈ guarantees X n := by
  classical
  let M := max m (n+1)
  let E := Fin (n+1) ↪ Fin M
  let g (l : List X) := l.toFinset ∪ F l.toFinset
  have eno : Nonempty E := ⟨Fin.castLEEmb (le_max_right _ _)⟩
  have cpos : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr eno
  refine ⟨(Fintype.card E : ℝ)⁻¹, inv_pos.mpr cpos, g, ?_⟩
  intro s w hnon hw
  let mass (a : Fin M → s) := ∏ j, w (a j).val
  let hit (e : E) (a : Fin M → s) :=
    (a (e (Fin.last n))).val ∈ g ((List.ofFn fun i : Fin n => (a (e i.castSucc)).val).reverse)
  have hmass (a : Fin M → s) : 0 ≤ mass a :=
    Finset.prod_nonneg fun j _ => hnon _ (a j).property
  have cover (a : Fin M → s) : ∃ e : E, hit e a :=
    capture_coordinates hn (le_max_right _ _) (le_max_left _ _) F bad (fun i => (a i).val)
  have move (e : E) :
      (∑ a : Fin M → s, if hit e a then mass a else 0) = win s w g n [] :=
    embedded_win n M s w hw g e
  apply (inv_le_iff_one_le_mul₀' cpos).mpr
  calc
    1 = ∑ a : Fin M → s, mass a := (total_weight_eq_one M s w hw).symm
    _ ≤ ∑ a : Fin M → s, ∑ e : E, if hit e a then mass a else 0 := by
      apply Finset.sum_le_sum
      intro a _
      obtain ⟨e, he⟩ := cover a
      have eq : (if hit e a then mass a else 0) = mass a := if_pos he
      calc
        mass a = (if hit e a then mass a else 0) := eq.symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => if hit j a then mass a else 0)
          (fun j _ => by split <;> simp_all [hmass a]) (Finset.mem_univ e)
    _ = ∑ e : E, ∑ a : Fin M → s, if hit e a then mass a else 0 := Finset.sum_comm
    _ = (Fintype.card E : ℝ) * win s w g n [] := by simp only [move]; simp


/-- A positive iid guarantee exists exactly when finite free sets are bounded for
some finite-valued set map on n-element observations. -/
theorem zero_upper_iff_large_free (X : Type) (n : ℕ) (hn : 0 < n) :
    (∀ p ∈ guarantees X n, p ≤ 0) ↔
      ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
        ∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t := by
  classical
  constructor
  · intro h F m
    by_contra bad
    obtain ⟨p, hp, hpg⟩ := positive_guarantee_of_no_free_set n hn F m bad
    exact (not_lt_of_ge (h p hpg)) hp
  · exact fun h p hp => zero_upper_of_free h p hp


/-- A four-ary finite-valued map on ℵ₄ with bounded free-set size contradicts
the conjectured minimax formula. -/
theorem not_formula_of_bounded_free_four {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 4)
    (F : Finset X → Finset X) (m : ℕ)
    (bad : ¬ ∃ s : Finset X, m ≤ s.card ∧
      ∀ t : Finset X, t ⊆ s → t.card = 4 → ∀ x ∈ s, x ∉ t → x ∉ F t) :
    ¬ (∀ (k n : ℕ) (Y : Type), Cardinal.mk Y = Cardinal.aleph k →
      IsLUB (guarantees Y n) (((n-k : ℕ) : ℝ) / (n+1))) := by
  intro formula
  have upper : ∀ p ∈ guarantees X 4, p ≤ 0 := by
    intro p hp
    simpa only [Nat.sub_self, Nat.cast_zero, zero_div] using (formula 4 4 X hX).1 hp
  exact bad ((zero_upper_iff_large_free X 4 (by decide)).mp upper F m)

private theorem diagonal_free (heven : H1) (n : ℕ) (hn : 2 ≤ n) (X : Type)
    (hX : Cardinal.mk X = Cardinal.aleph n) : largeFree X n := by
  classical
  by_cases he : Even n
  · exact (zero_upper_iff_large_free X n (by omega)).mp (heven n hn he X hX)
  · have he' : Even (n + 1) := (Nat.even_add_one).2 he
    let Y := (Cardinal.aleph.{0} (n+1)).ord.ToType
    have hY : Cardinal.mk Y = Cardinal.aleph (n+1) := Cardinal.mk_ord_toType _
    have emb (y : Y) : Nonempty (Set.Iio y ↪ X) := by
      apply (Cardinal.le_def _ _).mp
      rw [hX]
      have hlt : Cardinal.mk (Set.Iio y) < Cardinal.aleph ((n : Ordinal) + 1) :=
        by simpa [Y] using Cardinal.mk_Iio_lt y
      exact Order.lt_succ_iff.mp (lt_of_lt_of_eq hlt (Cardinal.succ_aleph _).symm)
    exact lift_free (fun y => (emb y).some) n
      ((zero_upper_iff_large_free Y (n+1) (by omega)).mp
        (heven (n+1) (by omega) he' Y (by simpa only [Nat.cast_add, Nat.cast_one] using hY)))

private theorem free_above_diagonal (heven : H1) {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (X : Type) (hX : Cardinal.mk X = Cardinal.aleph k) : largeFree X n := by
  let D := (Cardinal.aleph.{0} n).ord.ToType
  have hD : Cardinal.mk D = Cardinal.aleph n := Cardinal.mk_ord_toType _
  have hle : Cardinal.mk D ≤ Cardinal.mk X := by
    rw [hD, hX]
    apply Cardinal.aleph_le_aleph.mpr
    exact_mod_cast hnk
  exact restrict_free ((Cardinal.le_def _ _).mp hle).some (diagonal_free heven n hn D hD)

theorem main : H1 → H2 → OMA.R_mo_478719_R1.H3 := by
  classical
  intro heven hpos k n X hX hcase p hp
  by_cases hkn : k < n
  · exact upper_from_unordered hkn hX hpos hp
  have hnk : n ≤ k := Nat.le_of_not_gt hkn
  have hd : n-k = 0 := Nat.sub_eq_zero_of_le hnk
  simp only [hd, Nat.cast_zero, zero_div]
  by_cases hn : n = 0
  · subst n
    letI : Infinite X := Cardinal.aleph0_le_mk_iff.mp (hX ▸ Cardinal.aleph0_le_aleph k)
    obtain ⟨g, hg⟩ := hp
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (g [])
    simpa [win, hx] using hg {x} (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have h2 : 2 ≤ n := by rcases hcase with h|h <;> omega
  exact (zero_upper_iff_large_free X n (by omega)).mpr
    (free_above_diagonal heven h2 hnk X hX) p hp

end FreeSetLemmas
end
end OMA.R_mo_478719_R1_H3_R2
