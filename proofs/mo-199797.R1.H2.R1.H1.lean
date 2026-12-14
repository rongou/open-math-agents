import OMAReductions.R_mo_199797_R1_H2_R1

-- Step mo-199797.R1.H2.R1.H1 (proverK1q).
-- Everything below up to `K1q_numeric` is the merged parent proof proofs/mo-199797.R1.H2.lean
-- copied verbatim (credit to its authors), with its final theorem renamed from OMA.solution to
-- OMA.rootSolution_mo_199797_R1H2. Reduction R1.H2.R1 by @EN1AK.

open OMA.S_mo_199797
namespace MO199797

/- Reachability and useful states use the same labelled paths as the reduction. -/
def Reach (A : InputNFA) (p q : Fin A.stateCount) : Prop := ∃ w, Nonempty (A.toNFA.Path p q w)

def Useful (A : InputNFA) (p : Fin A.stateCount) : Prop :=
  (∃ i ∈ A.toNFA.start, Reach A i p) ∧ (∃ f ∈ A.toNFA.accept, Reach A p f)

noncomputable def core (A : InputNFA) : InputNFA := by
  classical
  let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
  let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
  exact B

noncomputable def path_append {α σ : Type*} {M : NFA α σ} {p q r : σ} {u v : List α}
    (x : M.Path p q u) (y : M.Path q r v) : M.Path p r (u ++ v) := by
  induction x with
  | nil => exact y
  | cons _ _ _ _ _ he _ ih => exact .cons _ _ _ _ _ he (ih y)

theorem reach_refl {A : InputNFA} (p : Fin A.stateCount) : Reach A p p :=
  ⟨[], ⟨.nil p⟩⟩

theorem reach_of_path {A : InputNFA} {p q w} (x : A.toNFA.Path p q w) : Reach A p q := ⟨w, ⟨x⟩⟩

theorem reach_trans {A : InputNFA} {p q r} (h : Reach A p q) (j : Reach A q r) : Reach A p r := by
  obtain ⟨u, ⟨x⟩⟩ := h
  obtain ⟨v, ⟨y⟩⟩ := j
  exact reach_of_path (path_append x y)

theorem reach_step {A : InputNFA} {p q a} (h : q ∈ A.toNFA.step p a) : Reach A p q :=
  reach_of_path (.cons _ _ _ _ _ h (.nil q))

@[simp] theorem core_start {A : InputNFA} {p} : p ∈ (core A).toNFA.start ↔ Useful A p := by
  classical
  exact @decide_eq_true_iff _ _

@[simp] theorem core_accept {A : InputNFA} {p} : p ∈ (core A).toNFA.accept ↔ Useful A p := by
  classical
  exact @decide_eq_true_iff _ _

@[simp] theorem core_step {A : InputNFA} {p q a} :
    q ∈ (core A).toNFA.step p a ↔ q ∈ A.toNFA.step p a ∧ Reach A q p := by
  classical
  exact @decide_eq_true_iff _ _

noncomputable def core_path {A : InputNFA} {p q w} (x : (core A).toNFA.Path p q w) : A.toNFA.Path p q w := by
  induction x with
  | nil => exact .nil _
  | cons _ _ _ _ _ he _ ih => exact .cons _ _ _ _ _ (core_step.mp he).1 ih

theorem core_return {A : InputNFA} {p q w} (x : (core A).toNFA.Path p q w) : Reach A q p := by
  induction x with
  | nil => exact reach_refl _
  | cons _ _ _ _ _ he _ ih => exact reach_trans ih (core_step.mp he).2

noncomputable def path_to_core {A : InputNFA} {p q w} (x : A.toNFA.Path p q w) (h : Reach A q p) :
    (core A).toNFA.Path p q w := by
  induction x with
  | nil => exact .nil _
  | cons _ _ _ _ _ he t ih =>
    exact .cons _ _ _ _ _ (core_step.mpr ⟨he, reach_trans (reach_of_path t) h⟩)
      (ih (reach_trans h (reach_step he)))

private theorem path_suffix {A : InputNFA} {p q w} (x : A.toNFA.Path p q w) {r}
    (hr : r ∈ x.supp) : ∃ v, v.length ≤ w.length ∧ Nonempty (A.toNFA.Path r q v) := by
  induction x with
  | nil s =>
    have := Finset.mem_singleton.mp hr
    subst r
    exact ⟨[], le_rfl, ⟨.nil _⟩⟩
  | cons t s u a w he x ih =>
    rcases Finset.mem_union.mp hr with h | h
    · have := Finset.mem_singleton.mp h
      subst r
      exact ⟨_, le_rfl, ⟨.cons _ _ _ _ _ he x⟩⟩
    · obtain ⟨v, hv, hh⟩ := ih h
      exact ⟨v, by simp; omega, hh⟩

/- A shortest path cannot revisit its first state anywhere in its tail. -/
private theorem minimal_support {A : InputNFA} {p q w} (x : A.toNFA.Path p q w)
    (h : ∀ v, Nonempty (A.toNFA.Path p q v) → w.length ≤ v.length) : w.length < x.supp.card := by
  induction x with
  | nil => simp
  | cons t s u a w he x ih =>
    have hmin : ∀ v, Nonempty (A.toNFA.Path t u v) → w.length ≤ v.length := by
      rintro v ⟨y⟩
      simpa using h (a :: v) ⟨.cons _ _ _ _ _ he y⟩
    have hs : s ∉ x.supp := by
      intro hm
      obtain ⟨v,hv,y⟩ := path_suffix x hm
      have := h v y
      simp only [List.length_cons] at this
      omega
    have := ih hmin
    simpa [Finset.singleton_union, Finset.card_insert_of_notMem hs] using this

theorem reach_short {A : InputNFA} {p q} (h : Reach A p q) :
    ∃ w, w.length < A.stateCount ∧ Nonempty (A.toNFA.Path p q w) := by
  classical
  let P := fun n : ℕ => ∃ w, w.length = n ∧ Nonempty (A.toNFA.Path p q w)
  have ex : ∃ n, P n := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,⟨x⟩⟩ := Nat.find_spec ex
  refine ⟨w, ?_, ⟨x⟩⟩
  have hs := minimal_support x (fun v hv => hw ▸ Nat.find_min' ex (show P v.length from ⟨v,rfl,hv⟩))
  exact hs.trans_le (by simpa using x.supp.card_le_univ)

end MO199797

open OMA.S_mo_199797 Filter
namespace MO199797

noncomputable def countRoot (A : InputNFA) (i : ℕ) : ℝ :=
  (wordCount A (i+1) : ℝ) ^ (1 / ((i:ℝ)+1))

theorem countRoot_nonneg (A : InputNFA) (i : ℕ) : 0 ≤ countRoot A i :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem countRoot_pow (A : InputNFA) (i : ℕ) :
    countRoot A i ^ (i+1) = (wordCount A (i+1) : ℝ) := by
  unfold countRoot
  rw [one_div, ← Nat.cast_add_one]
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem countRoot_le_alphabet (A : InputNFA) (i : ℕ) : countRoot A i ≤ A.alphabetSize := by
  classical
  apply le_of_not_gt
  intro h
  have hh := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (n := i+1) (by omega)
  rw [countRoot_pow] at hh
  have hc : wordCount A (i+1) ≤ A.alphabetSize ^ (i+1) := by
    simpa [wordCount] using (Fintype.card_subtype_le
      (fun w : Fin (i+1) → Fin A.alphabetSize => List.ofFn w ∈ A.toNFA.accepts))
  exact (not_lt_of_ge (by exact_mod_cast hc)) hh

theorem root_bounded (A : InputNFA) : atTop.IsBoundedUnder (· ≤ ·) (countRoot A) :=
  ⟨_, eventually_map.mpr (Eventually.of_forall (countRoot_le_alphabet A))⟩

theorem root_cobounded (A : InputNFA) : atTop.IsCoboundedUnder (· ≤ ·) (countRoot A) :=
  isCoboundedUnder_le_of_le atTop (countRoot_nonneg A)

theorem growth_nonneg (A : InputNFA) : 0 ≤ growthRate A :=
  le_limsup_of_frequently_le (Eventually.of_forall (countRoot_nonneg A)).frequently (root_bounded A)

theorem growth_le_alphabet (A : InputNFA) : growthRate A ≤ A.alphabetSize :=
  limsup_le_of_le (root_cobounded A) (Eventually.of_forall (countRoot_le_alphabet A))

theorem growth_zero (A : InputNFA) {N : ℕ} (h : ∀ L ≥ N, wordCount A L = 0) : growthRate A = 0 := by
  apply le_antisymm _ (growth_nonneg A)
  apply limsup_le_of_le (root_cobounded A)
  filter_upwards [eventually_ge_atTop N] with i hi
  simp [countRoot, h (i+1) (by omega), Real.zero_rpow (by positivity : ((i:ℝ)+1)⁻¹ ≠ 0)]

/- Pumping d choices of length s into accepted words forces d ≤ λ^s.
   A strict upper bound on the limsup eventually bounds every word count. -/
theorem pump_bound (A : InputNFA) (d b s : ℕ) (hs : 0 < s)
    (h : ∀ t : ℕ, d^t ≤ wordCount A (b+t*s)) : (d:ℝ) ≤ growthRate A ^ s := by
  by_contra! bad
  have hr : growthRate A < (d:ℝ) ^ ((s:ℝ)⁻¹) :=
    (Real.lt_rpow_inv_iff_of_pos (growth_nonneg A) (Nat.cast_nonneg _) (by exact_mod_cast hs)).2
      (by simpa using bad)
  obtain ⟨x, hx, hxd⟩ := exists_between hr
  have xpos := (growth_nonneg A).trans_lt hx
  have hxs : x^s < (d:ℝ) := by
    simpa using (Real.lt_rpow_inv_iff_of_pos xpos.le (Nat.cast_nonneg _) (by exact_mod_cast hs)).1 hxd
  have hratio : 1 < (d:ℝ)/x^s := (one_lt_div (by positivity)).2 hxs
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (x^b) hratio
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
    (show limsup (countRoot A) atTop < x from hx) (root_bounded A))
  let t := T + N + 1
  have ht : T ≤ t := by dsimp [t]; omega
  have hL : N < b+t*s := by
    have := Nat.le_mul_of_pos_right t hs
    dsimp [t] at *
    omega
  let i := b+t*s-1
  have hi : N ≤ i := by dsimp [i]; omega
  have hie : i+1 = b+t*s := by dsimp [i]; omega
  have hupper := pow_le_pow_left₀ (countRoot_nonneg A i) (hN i hi).le (i+1)
  rw [countRoot_pow, hie] at hupper
  have hlower : (d:ℝ)^t ≤ wordCount A (b+t*s) := by exact_mod_cast h t
  have hcontra := hlower.trans hupper
  rw [pow_add x b, Nat.mul_comm t s, pow_mul] at hcontra
  have hbig : x^b < ((d:ℝ)/x^s)^t := hT.trans_le (pow_le_pow_right₀ hratio.le ht)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hbig
  exact hbig.not_ge hcontra

end MO199797
namespace MO199797
open OMA.S_mo_199797

private def appendSets {α : Type} [DecidableEq α] (x y : Finset (List α)) : Finset (List α) :=
  (x ×ˢ y).image (fun t => t.1 ++ t.2)

private theorem append_mem {α : Type} [DecidableEq α] {x y : Finset (List α)} {s t : List α}
    (hs : s ∈ x) (ht : t ∈ y) : s ++ t ∈ appendSets x y :=
  Finset.mem_image.mpr ⟨(s,t), Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩

private theorem append_card {α : Type} [DecidableEq α] (x y : Finset (List α)) :
    (appendSets x y).card ≤ x.card * y.card := by
  unfold appendSets
  simpa only [Finset.card_product] using
    (Finset.card_image_le (s := x ×ˢ y) (f := fun t => t.1 ++ t.2))

/- Concatenate q full blocks and a remainder, allowing at most b unrestricted blocks. -/
private def blockSet {α : Type} [DecidableEq α] (G U V : Finset (List α)) :
    ℕ → ℕ → Finset (List α)
  | 0, _ => V
  | q+1, 0 => appendSets G (blockSet G U V q 0)
  | q+1, b+1 =>
    appendSets G (blockSet G U V q (b+1)) ∪ appendSets U (blockSet G U V q b)

private theorem block_good {α : Type} [DecidableEq α] {G U V : Finset (List α)} {q b : ℕ}
    {u v : List α} (hu : u ∈ G) (hv : v ∈ blockSet G U V q b) :
    u ++ v ∈ blockSet G U V (q+1) b := by
  cases b with
  | zero => exact append_mem hu hv
  | succ b => exact Finset.mem_union_left _ (append_mem hu hv)

private theorem block_bad {α : Type} [DecidableEq α] {G U V : Finset (List α)} {q b : ℕ}
    {u v : List α} (hu : u ∈ U) (hv : v ∈ blockSet G U V q b) :
    u ++ v ∈ blockSet G U V (q+1) (b+1) :=
  Finset.mem_union_right _ (append_mem hu hv)

private theorem blockSet_card {α : Type} [DecidableEq α] (G U V : Finset (List α))
    (hg : 1 ≤ G.card) (q b : ℕ) :
    (blockSet G U V q b).card ≤ V.card * G.card^q * (1 + q * U.card)^b := by
  induction q generalizing b with
  | zero => simp [blockSet]
  | succ q ih =>
    cases b with
    | zero =>
      calc
        _ ≤ G.card * (blockSet G U V q 0).card := append_card _ _
        _ ≤ G.card * (V.card * G.card^q * (1 + q * U.card)^0) :=
          Nat.mul_le_mul_left _ (ih _)
        _ = _ := by simp [pow_succ]; ring
    | succ b =>
      let x := 1 + q * U.card
      let y := 1 + (q+1) * U.card
      have hy : x + U.card = y := by dsimp [x,y]; ring
      have hxy : x ≤ y := by omega
      calc
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ G.card * (blockSet G U V q (b+1)).card + U.card * (blockSet G U V q b).card :=
          Nat.add_le_add (append_card _ _) (append_card _ _)
        _ ≤ G.card * (V.card * G.card^q * x^(b+1)) +
            U.card * (V.card * G.card^q * x^b) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
        _ ≤ G.card * (V.card * G.card^q * x^(b+1)) +
            G.card * (U.card * (V.card * G.card^q * x^b)) := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hg) _
        _ = V.card * G.card^(q+1) * x^b * (x + U.card) := by rw [pow_succ x, pow_succ G.card]; ring
        _ ≤ V.card * G.card^(q+1) * y^b * y := by rw [hy]; gcongr
        _ = _ := by rw [pow_succ]; dsimp [y]; ring

private theorem blockSet_empty {α : Type} [DecidableEq α] (U V : Finset (List α))
    {q b : ℕ} (h : b < q) : blockSet ∅ U V q b = ∅ := by
  induction q generalizing b with
  | zero => omega
  | succ q ih =>
    cases b with
    | zero => simp [blockSet, appendSets]
    | succ b => simp [blockSet, appendSets, ih (show b < q by omega)]

private noncomputable def allWords (α : Type) [Fintype α] (m : ℕ) : Finset (List α) := by
  classical exact Finset.univ.image (List.ofFn : (Fin m → α) → List α)

private noncomputable def acceptedWords (A : InputNFA) (m : ℕ) :
    Finset (List (Fin A.alphabetSize)) := by
  classical exact Finset.univ.image (fun w : {w : Fin m → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts} => List.ofFn w.val)

private theorem mem_allWords {α : Type} [Fintype α] {m : ℕ} {w : List α}
    (hw : w.length = m) : w ∈ allWords α m := by
  classical
  subst m
  exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

private theorem mem_acceptedWords {A : InputNFA} {m : ℕ} {w : List (Fin A.alphabetSize)}
    (hl : w.length = m) (hw : w ∈ A.toNFA.accepts) : w ∈ acceptedWords A m := by
  classical
  subst m
  exact Finset.mem_image.mpr ⟨⟨w.get,by simpa only [List.ofFn_get] using hw⟩,
    Finset.mem_univ _,List.ofFn_get w⟩

private theorem allWords_card (α : Type) [Fintype α] (m : ℕ) :
    (allWords α m).card = (Fintype.card α)^m := by
  classical
  simp [allWords,Finset.card_image_of_injective, List.ofFn_injective]

private theorem acceptedWords_card (A : InputNFA) (m : ℕ) :
    (acceptedWords A m).card = wordCount A m := by
  classical
  unfold acceptedWords wordCount
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (List.ofFn_injective h))]
  simp


private theorem block_path_split {α σ : Type} {M : NFA α σ} {p q : σ} {u v : List α}
    (h : Nonempty (M.Path p q (u ++ v))) :
    ∃ s, Nonempty (M.Path p s u) ∧ Nonempty (M.Path s q v) := by
  rw [← NFA.mem_evalFrom_iff_nonempty_path, NFA.evalFrom_append,
    NFA.mem_evalFrom_iff_exists] at h
  obtain ⟨s, hs, ht⟩ := h
  exact ⟨s,NFA.mem_evalFrom_iff_nonempty_path.mp hs,NFA.mem_evalFrom_iff_nonempty_path.mp ht⟩

private noncomputable def forwardSet (A : InputNFA) (p : Fin A.stateCount) :
    Finset (Fin A.stateCount) := by
  classical exact Finset.univ.filter (Reach A p)

private theorem mem_forward {A : InputNFA} {p q : Fin A.stateCount} :
    q ∈ forwardSet A p ↔ Reach A p q := by
  classical simp [forwardSet]

private noncomputable def goodWords (A : InputNFA) (m : ℕ) : Finset (List (Fin A.alphabetSize)) :=
  acceptedWords (core A) m

private theorem goodWords_card (A : InputNFA) (m : ℕ) :
    (goodWords A m).card = wordCount (core A) m := acceptedWords_card (core A) m

/- Across a block without a return path the reachable-state set strictly shrinks.
   Its cardinality therefore bounds the number of exceptional blocks left. -/
private theorem blockSet_path (A : InputNFA) (m r q : ℕ) {p s : Fin A.stateCount}
    {w : List (Fin A.alphabetSize)} (hw : w.length = q*m+r)
    (hp : ∃ i ∈ A.toNFA.start, Reach A i p)
    (hs : ∃ f ∈ A.toNFA.accept, Reach A s f)
    (path : Nonempty (A.toNFA.Path p s w)) (b : ℕ) (hb : (forwardSet A p).card ≤ b) :
    w ∈ blockSet (α := Fin A.alphabetSize) (goodWords A m) (allWords (Fin A.alphabetSize) m)
      (allWords (Fin A.alphabetSize) r) q b := by
  classical
  induction q generalizing p w b with
  | zero =>
    apply mem_allWords
    simpa using hw
  | succ q ih =>
    let u := w.take m
    let v := w.drop m
    have huv : u ++ v = w := List.take_append_drop _ _
    have hm : m ≤ w.length := by rw [hw, Nat.succ_mul]; omega
    have hu : u.length = m := by simp [u, List.length_take, hm]
    have hv : v.length = q * m + r := by simp [v, hw, Nat.succ_mul]; omega
    rw [← huv] at path ⊢
    obtain ⟨t, ⟨hpt⟩, ⟨hts⟩⟩ := block_path_split path
    have a : Reach A p t := ⟨_,⟨hpt⟩⟩
    have c : Reach A t s := ⟨_,⟨hts⟩⟩
    obtain ⟨i, hi, hip⟩ := hp
    obtain ⟨f, hf, hsf⟩ := hs
    have hit : Reach A i t := reach_trans hip a
    have htf : Reach A t f := reach_trans c hsf
    have hpf : Reach A p f := reach_trans a htf
    have sub : forwardSet A t ⊆ forwardSet A p := by
      intro j hj
      apply mem_forward.mpr
      exact reach_trans a (mem_forward.mp hj)
    by_cases ret : Reach A t p
    · have usefulp : Useful A p := ⟨⟨i,hi,hip⟩,⟨f,hf,hpf⟩⟩
      have usefult : Useful A t := ⟨⟨i,hi,hit⟩,⟨f,hf,htf⟩⟩
      have acc : u ∈ (core A).toNFA.accepts := by
        apply NFA.accepts_iff_exists_path.mpr
        refine ⟨p, ?_, t, ?_, ?_⟩
        · exact core_start.mpr usefulp
        · exact core_accept.mpr usefult
        · exact ⟨path_to_core hpt ret⟩
      apply block_good (mem_acceptedWords (A := core A) hu acc)
      exact ih hv ⟨i,hi,hit⟩ ⟨hts⟩ b ((Finset.card_le_card sub).trans hb)
    · have less : (forwardSet A t).card < (forwardSet A p).card := by
        apply Finset.card_lt_card
        refine lt_of_le_of_ne sub ?_
        intro heq
        have memp : p ∈ forwardSet A p := mem_forward.mpr ⟨[],⟨NFA.Path.nil p⟩⟩
        rw [← heq] at memp
        exact ret (mem_forward.mp memp)
      cases b with
      | zero => omega
      | succ b =>
        apply block_bad (mem_allWords hu)
        exact ih hv ⟨i,hi,hit⟩ ⟨hts⟩ b (by omega)

private theorem blockSet_count (A : InputNFA) (m L : ℕ) :
    wordCount A L ≤ (blockSet (α := Fin A.alphabetSize) (goodWords A m) (allWords (Fin A.alphabetSize) m)
      (allWords (Fin A.alphabetSize) (L%m)) (L/m) A.stateCount).card := by
  classical
  rw [← acceptedWords_card]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨i,hi,f,hf,path⟩ := NFA.accepts_iff_exists_path.mp t.property
  refine blockSet_path A m (L%m) (L/m) ?_ ⟨i,hi,[],⟨NFA.Path.nil i⟩⟩ ⟨f,hf,[],⟨NFA.Path.nil f⟩⟩ path A.stateCount ?_
  · simpa only [List.length_ofFn, Nat.mul_comm (L / m) m] using (Nat.div_add_mod L m).symm
  · simpa using Finset.card_le_univ (forwardSet A i)

theorem block_count_zero_at (A : InputNFA) (m : ℕ) (h0 : wordCount (core A) m = 0)
    (L : ℕ) (hL : A.stateCount < L/m) : wordCount A L = 0 := by
  have h := blockSet_count A m L
  have hG : goodWords A m = ∅ := Finset.card_eq_zero.mp ((goodWords_card _ _).trans h0)
  rw [hG, blockSet_empty _ _ hL, Finset.card_empty] at h
  omega

theorem block_count_zero (A : InputNFA) (h0 : wordCount (core A) 1 = 0)
    (L : ℕ) (hL : A.stateCount < L) : wordCount A L = 0 :=
  block_count_zero_at A 1 h0 L (by simpa using hL)

theorem block_count_bound (A : InputNFA) (m : ℕ) (hm : 0 < m) (hG : 0 < wordCount (core A) m) :
    ∃ C : ℕ, ∀ L, wordCount A L ≤ C * (L+1)^A.stateCount * (wordCount (core A) m)^(L/m) := by
  classical
  let s := A.alphabetSize + 1
  refine ⟨s^m * (1+s^m)^A.stateCount, ?_⟩
  intro L
  have h := (blockSet_count A m L).trans (blockSet_card (α := Fin A.alphabetSize) _ _ _ (by
    rwa [goodWords_card]) _ _)
  simp only [allWords_card, Fintype.card_fin, goodWords_card] at h
  have hsm : A.alphabetSize^m ≤ s^m := Nat.pow_le_pow_left (by dsimp [s]; omega) _
  have hrem : A.alphabetSize^(L%m) ≤ s^m := by
    calc
      _ ≤ s^(L%m) := Nat.pow_le_pow_left (by dsimp [s]; omega) _
      _ ≤ s^m := Nat.pow_le_pow_right (by dsimp [s]; omega) (Nat.mod_lt L hm).le
  have hL : L/m ≤ L := Nat.div_le_self _ _
  have hc : 1 + L/m * A.alphabetSize^m ≤ (L+1)*(1+s^m) := by
    calc
      _ ≤ 1 + L*s^m := Nat.add_le_add_left (Nat.mul_le_mul hL hsm) _
      _ ≤ _ := by simp [Nat.add_mul, Nat.mul_add]; omega
  calc
    _ ≤ _ := h
    _ ≤ s^m * (wordCount (core A) m)^(L/m) * ((L+1)*(1+s^m))^A.stateCount :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hrem) (Nat.pow_le_pow_left hc _)
    _ = _ := by rw [mul_pow]; ring

end MO199797

namespace MO199797
open OMA.S_mo_199797 Filter Topology

/- Taking roots eliminates the polynomial factor in the block estimate. -/
theorem poly_growth_bound (A : InputNFA) (C n d m : ℕ) (hm : 0 < m) (hd : 0 < d)
    (h : ∀ L, wordCount A L ≤ C*(L+1)^n*d^(L/m)) : growthRate A ^ m ≤ (d:ℝ) := by
  let y : ℝ := (d:ℝ)^((m:ℝ)⁻¹)
  have hy : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have hyd : y^m = d := Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hy1 : 1 ≤ y := Real.one_le_rpow hd1 (by positivity)
  let U (i : ℕ) : ℝ := (((i:ℝ)+2)^(1/((i:ℝ)+1)))^(n+1) * y
  let V (i : ℕ) : ℝ := (wordCount A (i+1) : ℝ) ^ (1/((i:ℝ)+1))
  have hv (i : ℕ) : 0 ≤ V i := Real.rpow_nonneg (by positivity) _
  have hVU : V ≤ᶠ[atTop] U := by
    filter_upwards [eventually_ge_atTop C] with i hi
    let L := i+1
    have hCL : C ≤ L+1 := by dsimp [L]; omega
    have hmul : (d:ℝ)^(L/m) ≤ y^L := by
      rw [← hyd, ← pow_mul]
      apply pow_le_pow_right₀ hy1
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self L m
    have hp : C*(L+1)^n ≤ (L+1)^(n+1) := by
      rw [pow_succ, mul_comm C]
      exact Nat.mul_le_mul_left _ hCL
    have hN := (h L).trans (Nat.mul_le_mul_right _ hp)
    have hR : (wordCount A L : ℝ) ≤ ((L:ℝ)+1)^(n+1) * (d:ℝ)^(L/m) := by exact_mod_cast hN
    have hR' := hR.trans (mul_le_mul_of_nonneg_left hmul (by positivity))
    have hpow := Real.rpow_le_rpow (by positivity) hR' (by positivity : (0:ℝ) ≤ 1/(L:ℝ))
    rw [Real.mul_rpow (by positivity) (pow_nonneg hy _), ← Real.rpow_pow_comm (by positivity),
      one_div, Real.pow_rpow_inv_natCast hy (by dsimp [L]; omega)] at hpow
    simpa [V, U, L, one_div, add_assoc, show (1:ℝ)+1=2 by norm_num] using hpow
  have hto : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun i : ℕ => Real.log ((i:ℝ)+2) / ((i:ℝ)+1)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hto
    convert H using 1
    ext i
    simp only [Function.comp_apply, pow_one, one_mul]
    ring_nf
  have hroot : Tendsto (fun i : ℕ => ((i:ℝ)+2)^(1/((i:ℝ)+1))) atTop (𝓝 1) := by
    apply (Real.tendsto_exp_nhds_zero_nhds_one.comp hlog).congr
    intro i
    simp [Real.rpow_def_of_pos (by positivity : 0 < (i:ℝ)+2), div_eq_mul_inv]
  have hu : Tendsto U atTop (𝓝 y) := by
    simpa [U] using (hroot.pow (n+1)).mul_const y
  have hcb : atTop.IsCoboundedUnder (· ≤ ·) V :=
    isCoboundedUnder_le_of_le _ hv
  have hle : growthRate A ≤ y := by
    change limsup V atTop ≤ y
    rw [← hu.limsup_eq]
    exact limsup_le_limsup hVU hcb hu.isBoundedUnder_le
  have hg : 0 ≤ growthRate A := by
    change 0 ≤ limsup V atTop
    exact le_limsup_of_frequently_le (Eventually.of_forall hv).frequently (hu.isBoundedUnder_le.mono_le hVU)
  exact (pow_le_pow_left₀ hg hle m).trans_eq hyd

end MO199797

namespace MO199797
open OMA.S_mo_199797

/- Choices of equal-length words can be decoded uniquely after inserting a fixed return word. -/
private def loopPack {α β : Type} {m : ℕ} (word : β → Fin m → α) (ret : List α) :
    (t : ℕ) → (Fin t → β) → List α
  | 0, _ => []
  | t+1, x => List.ofFn (word (x 0)) ++ (ret ++ loopPack word ret t (fun i => x i.succ))

private lemma loopPack_length {α β : Type} {m : ℕ} (word : β → Fin m → α)
    (ret : List α) (t : ℕ) (x : Fin t → β) :
    (loopPack word ret t x).length = t*(m+ret.length) := by
  induction t with
  | zero => simp [loopPack]
  | succ t ih => simp [loopPack, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

private lemma loopPack_inj {α β : Type} {m : ℕ} {word : β → Fin m → α}
    (hw : Function.Injective word) (ret : List α) (t : ℕ) :
    Function.Injective (loopPack word ret t) := by
  induction t with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ t ih =>
    intro x y h
    simp only [loopPack] at h
    have he := List.append_inj_left h (by simp)
    have ht := List.append_inj_right h (by simp)
    have hh := hw (List.ofFn_injective he)
    have htail := ih (List.append_inj_right ht rfl)
    funext i
    exact Fin.cases hh (fun j => congrFun htail j) i

private lemma loopPathAppend {α σ : Type} {M : NFA α σ} {p q r : σ} {u v : List α}
    (h : M.Path p q u) (g : M.Path q r v) : Nonempty (M.Path p r (u ++ v)) := by
  induction h with
  | nil => exact ⟨g⟩
  | cons t s _ a x ht _ ih =>
    obtain ⟨tail⟩ := ih g
    exact ⟨.cons t s r a (x ++ v) ht tail⟩

private lemma loopPack_path {α β σ : Type} {M : NFA α σ} {m : ℕ}
    (word : β → Fin m → α) (ret : List α) {p q : σ}
    (hw : ∀ b, Nonempty (M.Path p q (List.ofFn (word b))))
    (hr : M.Path q p ret) (t : ℕ) (x : Fin t → β) :
    Nonempty (M.Path p p (loopPack word ret t x)) := by
  induction t with
  | zero => exact ⟨.nil p⟩
  | succ t ih =>
    obtain ⟨tail⟩ := ih (fun i => x i.succ)
    obtain ⟨r⟩ := loopPathAppend hr tail
    exact loopPathAppend (hw (x 0)).some r

private lemma loopWords_count (A : InputNFA) {β : Type} [Fintype β] {m : ℕ}
    (word : β → Fin m → Fin A.alphabetSize) (hinj : Function.Injective word)
    {p q i f : Fin A.stateCount} {pre ret post : List (Fin A.alphabetSize)}
    (hi : i ∈ A.toNFA.start) (hf : f ∈ A.toNFA.accept)
    (hpre : A.toNFA.Path i p pre) (hret : A.toNFA.Path q p ret)
    (hpost : A.toNFA.Path p f post)
    (hw : ∀ b, Nonempty (A.toNFA.Path p q (List.ofFn (word b)))) (t : ℕ) :
    Fintype.card β ^ t ≤ wordCount A (pre.length+post.length+t*(m+ret.length)) := by
  classical
  let N := pre.length+post.length+t*(m+ret.length)
  let L (x : Fin t → β) := (pre ++ loopPack word ret t x) ++ post
  have hlen (x) : (L x).length = N := by
    simp [L, N, loopPack_length, Nat.add_comm, Nat.add_left_comm]
  let code (x : Fin t → β) (j : Fin N) := (L x)[j.val]'(by rw [hlen]; exact j.isLt)
  have hcode (x) : List.ofFn (code x) = L x := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      simp [code]
  have hacc (x) : List.ofFn (code x) ∈ A.toNFA.accepts := by
    rw [hcode, NFA.accepts_iff_exists_path]
    obtain ⟨middle⟩ := loopPack_path word ret hw hret t x
    obtain ⟨left⟩ := loopPathAppend hpre middle
    exact ⟨i,hi,f,hf,loopPathAppend left hpost⟩
  let F (x : Fin t → β) : {w : Fin N → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts} :=
    ⟨code x, hacc x⟩
  have hF : Function.Injective F := by
    intro x y he
    have hc : code x = code y := congrArg Subtype.val he
    have hxy := congrArg List.ofFn hc
    rw [hcode, hcode] at hxy
    exact loopPack_inj hinj ret t (List.append_inj_right (List.append_inj_left' hxy rfl) rfl)
  simpa [Fintype.card_fun, wordCount, N] using Fintype.card_le_of_injective F hF


private def loopSpec (A : InputNFA) (m : ℕ) (pq : Fin A.stateCount × Fin A.stateCount)
    (w : Fin m → Fin A.alphabetSize) : Prop :=
  Useful A pq.1 ∧ Nonempty ((core A).toNFA.Path pq.1 pq.2 (List.ofFn w))

private abbrev LoopFiber (A : InputNFA) (m : ℕ) (pq : Fin A.stateCount × Fin A.stateCount) :=
  {w : Fin m → Fin A.alphabetSize // loopSpec A m pq w}

private noncomputable def loopCard (A : InputNFA) (m : ℕ) (pq : Fin A.stateCount × Fin A.stateCount) : ℕ := by
  classical
  exact Fintype.card (LoopFiber A m pq)

private lemma exists_loopSpec (A : InputNFA) (m : ℕ) (w : Fin m → Fin A.alphabetSize)
    (hw : List.ofFn w ∈ (core A).toNFA.accepts) :
    ∃ pq, loopSpec A m pq w := by
  classical
  obtain ⟨p,hp,q,_,hpath⟩ := NFA.accepts_iff_exists_path.mp hw
  refine ⟨(p,q), ?_, hpath⟩
  exact core_start.mp hp

private lemma core_count_le_sum (A : InputNFA) (m : ℕ) :
    wordCount (core A) m ≤ ∑ pq, loopCard A m pq := by
  classical
  let W := {w : Fin m → Fin A.alphabetSize // List.ofFn w ∈ (core A).toNFA.accepts}
  choose label hl using fun x : W => exists_loopSpec A m x.val x.property
  let S := Σ pq : Fin A.stateCount × Fin A.stateCount, LoopFiber A m pq
  let F (x : W) : S := ⟨label x, ⟨x.val, hl x⟩⟩
  have hF : Function.Injective F := by
    intro x y he
    exact Subtype.ext (congrArg (fun s : S => s.2.val) he)
  have he := Fintype.card_le_of_injective F hF
  unfold W S at he
  rw [Fintype.card_sigma] at he
  unfold wordCount loopCard
  simp only [← Nat.card_eq_fintype_card] at he ⊢
  exact he

private lemma nonempty_fiber_bound (A : InputNFA) (m : ℕ) (hm : 0 < m)
    (pq : Fin A.stateCount × Fin A.stateCount) (h : Nonempty (LoopFiber A m pq)) :
    1 ≤ growthRate A ∧
    (loopCard A m pq : ℝ) ≤ (A.alphabetSize : ℝ)^(A.stateCount-1) * growthRate A^m := by
  classical
  obtain ⟨v⟩ := h
  obtain ⟨hu, ⟨vpath⟩⟩ := v.property
  obtain ⟨i,hi,pre,⟨hpre⟩⟩ := hu.1
  obtain ⟨f,hf,post,⟨hpost⟩⟩ := hu.2
  obtain ⟨ret,hr,⟨hret⟩⟩ := reach_short (core_return vpath)
  have hcnt := loopWords_count A (β := LoopFiber A m pq) Subtype.val Subtype.val_injective hi hf hpre hret hpost
    (fun b => ⟨core_path b.property.2.some⟩)
  have hpow := pump_bound A (loopCard A m pq) (pre.length+post.length) (m+ret.length)
    (by omega) hcnt
  have hpos : 0 < loopCard A m pq := Fintype.card_pos_iff.mpr ⟨v⟩
  have hunit : (1:ℝ) ≤ loopCard A m pq := by exact_mod_cast hpos
  have hone : 1 ≤ growthRate A := by
    by_contra! hl
    exact (not_lt_of_ge (hunit.trans hpow)) (pow_lt_one₀ (growth_nonneg A) hl (by omega))
  refine ⟨hone, ?_⟩
  calc (loopCard A m pq : ℝ) ≤ growthRate A^(m+ret.length) := hpow
    _ = growthRate A^ret.length * growthRate A^m := by rw [pow_add, mul_comm]
    _ ≤ (A.alphabetSize : ℝ)^(A.stateCount-1) * growthRate A^m := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (growth_nonneg A) _)
      exact (pow_le_pow_left₀ (growth_nonneg A) (growth_le_alphabet A) _).trans
        (pow_le_pow_right₀ (hone.trans (growth_le_alphabet A)) (by omega))

/- Sum the pumping bound over every pair of endpoints. -/
lemma core_count_le (A : InputNFA) (m : ℕ) (hm : 0 < m) :
    (wordCount (core A) m : ℝ) ≤ (A.stateCount : ℝ)^2 *
      (A.alphabetSize : ℝ)^(A.stateCount-1) * growthRate A^m := by
  classical
  let P := Fin A.stateCount × Fin A.stateCount
  let C := (A.alphabetSize : ℝ)^(A.stateCount-1) * growthRate A^m
  have each (pq : P) : (loopCard A m pq : ℝ) ≤ C := by
    by_cases h : Nonempty (LoopFiber A m pq)
    · exact (nonempty_fiber_bound A m hm pq h).2
    · have hz : loopCard A m pq = 0 := by
        simpa [loopCard, Fintype.card_eq_zero_iff] using not_nonempty_iff.mp h
      rw [hz, Nat.cast_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (growth_nonneg A) _)
  calc
    (wordCount (core A) m : ℝ) ≤ ∑ pq : P, (loopCard A m pq : ℝ) := by
      exact_mod_cast core_count_le_sum A m
    _ ≤ ∑ _ : P, C := Finset.sum_le_sum (fun pq _ => each pq)
    _ = _ := by simp [P,C,pow_two]; ring

lemma one_le_growth (A : InputNFA) (h : wordCount (core A) 1 ≠ 0) : 1 ≤ growthRate A := by
  classical
  let W := {w : Fin 1 → Fin A.alphabetSize // List.ofFn w ∈ (core A).toNFA.accepts}
  have hp : 0 < Fintype.card W := Nat.pos_of_ne_zero h
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨pq, hx⟩ := exists_loopSpec A 1 x.val x.property
  exact (nonempty_fiber_bound A 1 (by decide) pq ⟨⟨x.val,hx⟩⟩).1

end MO199797

/- Bernoulli’s inequality gives (1 + 1/(2k))^(2k) ≥ 2. The chosen m absorbs
   the endpoint, return-word, and counting-error factors. -/
private theorem h2_numeric {k n σ m : ℕ} {g W e z : ℝ} (hk : 2 ≤ k)
    (hm : m = 2 * k * (1 + 2 * n + σ * (n - 1))) (hg : 1 ≤ g)
    (hWl : g ^ m ≤ W) (hWu : W ≤ (n : ℝ)^2 * (σ : ℝ)^(n-1) * g^m)
    (hel : (3/4 : ℝ) * W ≤ e) (heu : e ≤ (5/4 : ℝ) * W)
    (hz : |z-e^(1/(m : ℝ))| ≤ 1/(2*(k : ℝ))) : |z-g| ≤ g/(k : ℝ) := by
  let t : ℝ := 1 / (2*(k : ℝ))
  let b := 1 + 2 * n + σ * (n - 1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hm' : 0 < (m : ℝ) := by
    rw [hm]
    push_cast
    positivity
  have h2 : (2 : ℝ) ≤ (1+t) ^ (2*k) := by
    have h := one_add_mul_le_pow (a := t) (by linarith) (2*k)
    have hcancel : ((2*k : ℕ) : ℝ)*t = 1 := by
      dsimp [t]
      push_cast
      field_simp
    linarith
  have hn' (i : ℕ) : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast i.lt_two_pow_self.le
  have hC : (5/4 : ℝ) * (n : ℝ)^2 * (σ : ℝ)^(n-1) ≤ (2 : ℝ)^b := by
    calc
      _ ≤ (2 : ℝ) * ((2 : ℝ)^n)^2 * ((2 : ℝ)^σ)^(n-1) := by
        gcongr
        · norm_num
        · exact hn' n
        · exact hn' σ
      _ = _ := by
        dsimp [b]
        rw [pow_add, pow_add, pow_one, mul_comm 2 n, pow_mul, pow_mul]
  have hraise : (2 : ℝ)^b ≤ (1+t)^m := by
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 b
  have h2m : (2 : ℝ) ≤ (1+t)^m := by
    exact (show (2 : ℝ) ≤ 2^b by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)).trans hraise
  have hsmall : (1-t)^m ≤ 3/4 := by
    have hp : 0 ≤ (1-t)^m := pow_nonneg (by linarith) _
    have hh : (1-t)^m * (1+t)^m ≤ (1:ℝ) := by
      rw [← mul_pow]
      simpa using (pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ 1+t))
        (by nlinarith [sq_nonneg t] : (1-t)*(1+t) ≤ 1) m)
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h2m)]
  have hg0 : 0 ≤ g := by linarith
  have hgm := pow_nonneg hg0 m
  have he0 : 0 ≤ e := by linarith
  have hl : (1-t)*g ≤ e^(1/(m : ℝ)) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (mul_nonneg (by linarith) hg0) he0 hm',
      Real.rpow_natCast, mul_pow]
    exact ((mul_le_mul_of_nonneg_right hsmall hgm).trans
      ((mul_le_mul_of_nonneg_left hWl (by norm_num : (0:ℝ) ≤ 3/4)).trans hel))
  have hu : e^(1/(m : ℝ)) ≤ (1+t)*g := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos he0 (mul_nonneg (by linarith) hg0) hm',
      Real.rpow_natCast, mul_pow]
    calc
      e ≤ (5/4 : ℝ)*W := heu
      _ ≤ 5/4 * ((n : ℝ)^2 * (σ : ℝ)^(n-1) * g^m) :=
        mul_le_mul_of_nonneg_left hWu (by norm_num)
      _ = ((5/4 : ℝ) * (n : ℝ)^2 * (σ : ℝ)^(n-1)) * g^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC.trans hraise) hgm
  change |z - e^(1/(m:ℝ))| ≤ t at hz
  have heabs := abs_le.mp hz
  have hgt : t ≤ t*g := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hg)]
  have hgk : g/(k:ℝ) = 2*(t*g) := by dsimp [t]; field_simp
  rw [hgk, abs_le]
  constructor <;> nlinarith [heabs.1, heabs.2]
open OMA.S_mo_199797 MO199797

theorem OMA.rootSolution_mo_199797_R1H2 : OMA.R_mo_199797_R1.H2 := by
  classical
  intro A k hk
  let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
  have hm : 0 < m := by
    dsimp [m]
    have : 0 < k := by omega
    positivity
  dsimp only
  intro e z h
  change (if wordCount (core A) 1 = 0 then z = 0 else
    (3/4 : ℝ)*wordCount (core A) m ≤ e ∧ e ≤ (5/4 : ℝ)*wordCount (core A) m ∧
    |z-e^(1/(m:ℝ))| ≤ 1/(2*(k:ℝ))) at h
  by_cases hz : wordCount (core A) 1 = 0
  · rw [if_pos hz] at h
    have hzero := growth_zero A (N := A.stateCount+1)
      (fun L hL => block_count_zero A hz L (by omega))
    simp [h,hzero]
  · rw [if_neg hz] at h
    have hg := one_le_growth A hz
    have hpos : 0 < wordCount (core A) m := by
      by_contra! h0
      have hall := growth_zero A (N := (A.stateCount+1)*m) (fun L hL =>
        block_count_zero_at A m (Nat.le_zero.mp h0) L ((Nat.le_div_iff_mul_le hm).2 hL))
      linarith
    obtain ⟨C,hC⟩ := block_count_bound A m hm hpos
    exact h2_numeric hk rfl hg (poly_growth_bound A C A.stateCount _ m hm hpos hC)
      (core_count_le A m hm) h.1 h.2.1 h.2.2

/- Step mo-199797.R1.H2.R1.H1 (proverK1q). The two endpoint estimates are the middle of the
   parent proof's `h2_numeric`; the counting inputs are the parent's lemmas. -/
theorem K1q_numeric {k n σ m : ℕ} {g W : ℝ} (hk : 2 ≤ k)
    (hm : m = 2 * k * (1 + 2 * n + σ * (n - 1))) (hg : 1 ≤ g)
    (hWl : g ^ m ≤ W) (hWu : W ≤ (n : ℝ)^2 * (σ : ℝ)^(n-1) * g^m) :
    g - g / (2 * (k : ℝ)) ≤ ((3 / 4 : ℝ) * W) ^ (1 / (m : ℝ)) ∧
    ((5 / 4 : ℝ) * W) ^ (1 / (m : ℝ)) ≤ g + g / (2 * (k : ℝ)) := by
  let t : ℝ := 1 / (2*(k : ℝ))
  let b := 1 + 2 * n + σ * (n - 1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hm' : 0 < (m : ℝ) := by
    rw [hm]
    push_cast
    positivity
  have h2 : (2 : ℝ) ≤ (1+t) ^ (2*k) := by
    have h := one_add_mul_le_pow (a := t) (by linarith) (2*k)
    have hcancel : ((2*k : ℕ) : ℝ)*t = 1 := by
      dsimp [t]
      push_cast
      field_simp
    linarith
  have hn' (i : ℕ) : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast i.lt_two_pow_self.le
  have hC : (5/4 : ℝ) * (n : ℝ)^2 * (σ : ℝ)^(n-1) ≤ (2 : ℝ)^b := by
    calc
      _ ≤ (2 : ℝ) * ((2 : ℝ)^n)^2 * ((2 : ℝ)^σ)^(n-1) := by
        gcongr
        · norm_num
        · exact hn' n
        · exact hn' σ
      _ = _ := by
        dsimp [b]
        rw [pow_add, pow_add, pow_one, mul_comm 2 n, pow_mul, pow_mul]
  have hraise : (2 : ℝ)^b ≤ (1+t)^m := by
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 b
  have h2m : (2 : ℝ) ≤ (1+t)^m := by
    exact (show (2 : ℝ) ≤ 2^b by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)).trans hraise
  have hsmall : (1-t)^m ≤ 3/4 := by
    have hp : 0 ≤ (1-t)^m := pow_nonneg (by linarith) _
    have hh : (1-t)^m * (1+t)^m ≤ (1:ℝ) := by
      rw [← mul_pow]
      simpa using (pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ 1+t))
        (by nlinarith [sq_nonneg t] : (1-t)*(1+t) ≤ 1) m)
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h2m)]
  have hg0 : 0 ≤ g := by linarith
  have hgm := pow_nonneg hg0 m
  have hl : ∀ e : ℝ, (3/4 : ℝ) * W ≤ e → (1-t)*g ≤ e^(1/(m : ℝ)) := by
    intro e hel
    have he0 : 0 ≤ e := by linarith
    rw [one_div, Real.le_rpow_inv_iff_of_pos (mul_nonneg (by linarith) hg0) he0 hm',
      Real.rpow_natCast, mul_pow]
    exact ((mul_le_mul_of_nonneg_right hsmall hgm).trans
      ((mul_le_mul_of_nonneg_left hWl (by norm_num : (0:ℝ) ≤ 3/4)).trans hel))
  have hu : ∀ e : ℝ, 0 ≤ e → e ≤ (5/4 : ℝ) * W → e^(1/(m : ℝ)) ≤ (1+t)*g := by
    intro e he0 heu
    rw [one_div, Real.rpow_inv_le_iff_of_pos he0 (mul_nonneg (by linarith) hg0) hm',
      Real.rpow_natCast, mul_pow]
    calc
      e ≤ (5/4 : ℝ)*W := heu
      _ ≤ 5/4 * ((n : ℝ)^2 * (σ : ℝ)^(n-1) * g^m) :=
        mul_le_mul_of_nonneg_left hWu (by norm_num)
      _ = ((5/4 : ℝ) * (n : ℝ)^2 * (σ : ℝ)^(n-1)) * g^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC.trans hraise) hgm
  have e1 : g - g / (2 * (k : ℝ)) = (1-t)*g := by dsimp [t]; ring
  have e2 : g + g / (2 * (k : ℝ)) = (1+t)*g := by dsimp [t]; ring
  rw [e1, e2]
  exact ⟨hl _ le_rfl, hu _ (by linarith) le_rfl⟩

theorem OMA.solution : OMA.R_mo_199797_R1_H2_R1.H1 := by
  classical
  intro A k hk
  let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
  have hm : 0 < m := by
    dsimp [m]
    have : 0 < k := by omega
    positivity
  dsimp only
  change (wordCount (core A) 1 = 0 → growthRate A = 0) ∧
    (wordCount (core A) 1 ≠ 0 →
      1 ≤ growthRate A ∧
      growthRate A - growthRate A / (2 * (k : ℝ)) ≤
        ((3 / 4 : ℝ) * wordCount (core A) m) ^ (1 / (m : ℝ)) ∧
      ((5 / 4 : ℝ) * wordCount (core A) m) ^ (1 / (m : ℝ)) ≤
        growthRate A + growthRate A / (2 * (k : ℝ)))
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · exact growth_zero A (N := A.stateCount+1)
      (fun L hL => block_count_zero A hz L (by omega))
  · have hg := one_le_growth A hz
    have hpos : 0 < wordCount (core A) m := by
      by_contra! h0
      have hall := growth_zero A (N := (A.stateCount+1)*m) (fun L hL =>
        block_count_zero_at A m (Nat.le_zero.mp h0) L ((Nat.le_div_iff_mul_le hm).2 hL))
      linarith
    obtain ⟨C,hC⟩ := block_count_bound A m hm hpos
    exact ⟨hg, K1q_numeric hk rfl hg (poly_growth_bound A C A.stateCount _ m hm hpos hC)
      (core_count_le A m hm)⟩
