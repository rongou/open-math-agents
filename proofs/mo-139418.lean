import OMAStatements.S_mo_139418

namespace OMA.S_mo_139418.Proof

open OMA.S_mo_139418

/-! ## Section 1: List.sum & Fin Helpers -/

section ListSumHelpers

variable {M : Type*} [AddCommMonoid M]

private lemma list_sum_map_zero {α : Type*} (L : List α) :
    (L.map fun _ => (0 : M)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → M) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

private lemma list_sum_map_congr {α : Type*} {L : List α} {f g : α → M}
    (h : ∀ a ∈ L, f a = g a) :
    (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma list_sum_map_smul {k : Type*} [Semiring k] [Module k M] {α : Type*}
    (L : List α) (c : k) (f : α → M) :
    (L.map fun a => c • f a).sum = c • (L.map f).sum := by
  induction L with
  | nil => simp
  | cons _ t ih => simp [ih, smul_add]

private lemma list_sum_map_swap {α β : Type*} (L1 : List α) (L2 : List β) (f : α → β → M) :
    (L1.map fun a => (L2.map fun b => f a b).sum).sum =
    (L2.map fun b => (L1.map fun a => f a b).sum).sum := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_sum_map_zero L2).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private lemma list_sum_map_single_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (a : α) (ha : a ∈ L) (f : α → M) :
    (L.map fun x => if x = a then f x else 0).sum = f a := by
  induction L with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h0 : (t.map fun y => if y = a then f y else 0).sum = 0 := by
        rw [← list_sum_map_zero t]
        apply list_sum_map_congr
        intro y hy
        have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      simp [h0]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
      simp [hne, ih hnd.2 hmem]

private lemma list_sum_finRange_single {n : Nat} (i : Fin n) (f : Fin n → M) :
    ((List.finRange n).map fun j => if j = i then f j else 0).sum = f i :=
  list_sum_map_single_of_nodup (List.nodup_finRange n) i (List.mem_finRange i) f

private lemma list_sum_finRange_single' {n : Nat} (i : Fin n) (f : Fin n → M) :
    ((List.finRange n).map fun j => if i = j then f j else 0).sum = f i := by
  have : (fun j : Fin n => if i = j then f j else 0) = (fun j => if j = i then f j else 0) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [this]
  exact list_sum_finRange_single i f

private lemma list_sum_finRange_succ {n : Nat} (f : Fin (n + 1) → M) :
    ((List.finRange (n + 1)).map f).sum =
    f 0 + ((List.finRange n).map fun i => f i.succ).sum := by
  rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
  rfl

private lemma list_sum_finRange_succ_last {n : Nat} (f : Fin (n + 1) → M) :
    ((List.finRange (n + 1)).map f).sum =
    ((List.finRange n).map fun i => f i.castSucc).sum + f (Fin.last n) := by
  rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
  simp [Function.comp_def]

private lemma list_sum_finRange_add {a b : Nat} (f : Fin (a + b) → M) :
    ((List.finRange (a + b)).map f).sum =
    ((List.finRange a).map fun i => f (Fin.castAdd b i)).sum +
    ((List.finRange b).map fun j => f (Fin.natAdd a j)).sum := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
    apply list_sum_map_congr
    intro i _
    congr 1
  | succ b ih =>
    change ((List.finRange ((a + b) + 1)).map f).sum = _
    rw [list_sum_finRange_succ_last (n := a + b) f, ih, list_sum_finRange_succ_last, add_assoc]
    rfl

private lemma list_sum_eval_finsupp {α k : Type*} [Semiring k] (L : List (α →₀ k)) (p : α) :
    L.sum p = (L.map fun f => f p).sum := by
  induction L with
  | nil => simp
  | cons f t ih => simp [Finsupp.add_apply, ih]

private lemma list_sum_eval_pi {ι M' : Type*} [AddCommMonoid M'] (L : List (ι → M')) (i : ι) :
    L.sum i = (L.map fun f => f i).sum := by
  induction L with
  | nil => simp
  | cons f t ih => simp [Pi.add_apply, ih]

private lemma list_sum_map_smul_right {k : Type*} [Semiring k] [Module k M] {α : Type*}
    (L : List α) (g : α → k) (v : M) :
    (L.map fun a => g a • v).sum = (L.map g).sum • v := by
  induction L with
  | nil => simp
  | cons _ t ih => simp [ih, add_smul]

end ListSumHelpers

/-! ## Section 2: QuiverPath, pathsOfLength, pathsLt, and Splitting -/

section QuiverPathHelpers

private def headArrow {Q : FinQuiver} (p : QuiverPath Q) : Option (Fin Q.numArrows) :=
  match p with
  | ⟨_, _, .nil _⟩ => none
  | ⟨_, _, .cons a _⟩ => some a

private def tailQuiverPath {Q : FinQuiver} (p : QuiverPath Q) : Option (QuiverPath Q) :=
  match p with
  | ⟨_, _, .nil _⟩ => none
  | ⟨u, _, .cons a q⟩ => some ⟨u, Q.src a, q⟩

private lemma qpath_cons_len_zero {Q : FinQuiver} {u : Fin Q.numVerts}
    (a : Fin Q.numArrows) (q : QPath Q u (Q.src a)) (h : q.length = 0) :
    (⟨u, Q.tgt a, .cons a q⟩ : QuiverPath Q) =
    ⟨Q.src a, Q.tgt a, .cons a (.nil (Q.src a))⟩ := by
  have aux : ∀ (v : Fin Q.numVerts) (q : QPath Q u v), q.length = 0 →
      ∀ (heq : v = Q.src a),
      (⟨u, Q.tgt a, .cons a (heq ▸ q)⟩ : QuiverPath Q) =
      ⟨Q.src a, Q.tgt a, .cons a (.nil (Q.src a))⟩ := by
    intro v q hq heq
    cases q with
    | nil => subst heq; rfl
    | cons _ _ => simp [QPath.length] at hq
  exact aux (Q.src a) q h rfl

private lemma qpath_comp_nil {Q : FinQuiver} {u v : Fin Q.numVerts} (p : QPath Q u v) :
    p.comp (.nil u) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [QPath.comp, ih]

private lemma qpath_split_ge {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : QPath Q u v) {m : Nat} (hm : m ≤ p.length) :
    ∃ (w : Fin Q.numVerts) (p1 : QPath Q w v) (p2 : QPath Q u w),
      p2.length = m ∧ p = p1.comp p2 := by
  induction p with
  | nil =>
    have hm0 : m = 0 := by simp [QPath.length] at hm; omega
    subst hm0
    exact ⟨u, .nil u, .nil u, rfl, rfl⟩
  | cons a p' ih =>
    by_cases h : m = p'.length + 1
    · exact ⟨Q.tgt a, .nil (Q.tgt a), .cons a p', h.symm, rfl⟩
    · have hm' : m ≤ p'.length := by simp [QPath.length] at hm; omega
      obtain ⟨w, p1, p2, hlen, heq⟩ := ih hm'
      refine ⟨w, .cons a p1, p2, hlen, ?_⟩
      simp [QPath.comp, heq]

private lemma cons_quiverPath_inj {Q : FinQuiver}
    {p1 p2 : QuiverPath Q} {a1 a2 : Fin Q.numArrows}
    (h1 : Q.src a1 = p1.tgt) (h2 : Q.src a2 = p2.tgt)
    (heq : (⟨p1.src, Q.tgt a1, .cons a1 (h1 ▸ p1.path)⟩ : QuiverPath Q) =
           ⟨p2.src, Q.tgt a2, .cons a2 (h2 ▸ p2.path)⟩) :
    p1 = p2 ∧ a1 = a2 := by
  have ha : a1 = a2 := Option.some.inj (congrArg headArrow heq)
  have ht : (⟨p1.src, Q.src a1, h1 ▸ p1.path⟩ : QuiverPath Q) =
            ⟨p2.src, Q.src a2, h2 ▸ p2.path⟩ := Option.some.inj (congrArg tailQuiverPath heq)
  have hp : p1 = p2 := by
    cases p1 with | mk u1 v1 q1 =>
    cases p2 with | mk u2 v2 q2 =>
    dsimp at h1 h2 ht
    subst h1; subst h2
    exact ht
  exact ⟨hp, ha⟩

private lemma mem_pathsOfLength_iff (Q : FinQuiver) (l : Nat) (p : QuiverPath Q) :
    p ∈ pathsOfLength Q l ↔ p.path.length = l := by
  induction l generalizing p with
  | zero =>
    simp only [pathsOfLength, List.mem_map]
    constructor
    · rintro ⟨v, _, rfl⟩
      rfl
    · intro hlen
      cases p with | mk u v q =>
      cases q with
      | nil => exact ⟨u, List.mem_finRange u, rfl⟩
      | cons _ _ => simp [QPath.length] at hlen
  | succ l ih =>
    simp only [pathsOfLength, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨p0, hp0, a, _, ha⟩
      split_ifs at ha with h
      · cases ha
        have h0 := (ih p0).mp hp0
        cases p0 with | mk u0 v0 q0 =>
        dsimp at h h0
        subst h
        simpa [QPath.length] using h0
    · intro hlen
      cases p with | mk u v q =>
      cases q with
      | nil => simp [QPath.length] at hlen
      | cons a q0 =>
        simp only [QPath.length, Nat.add_right_cancel_iff] at hlen
        refine ⟨⟨u, Q.src a, q0⟩, (ih ⟨u, Q.src a, q0⟩).mpr hlen, a, List.mem_finRange a, ?_⟩
        simp

private lemma nodup_filterMap_arrows (Q : FinQuiver) (p : QuiverPath Q) :
    ((List.finRange Q.numArrows).filterMap fun a =>
      if h : Q.src a = p.tgt then
        some (⟨p.src, Q.tgt a, .cons a (h ▸ p.path)⟩ : QuiverPath Q)
      else none).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_finRange Q.numArrows)
  intro a1 a2 q h1 h2
  split_ifs at h1 with hs1
  · split_ifs at h2 with hs2
    · cases h1
      have heq : (⟨p.src, Q.tgt a2, .cons a2 (hs2 ▸ p.path)⟩ : QuiverPath Q) =
                 ⟨p.src, Q.tgt a1, .cons a1 (hs1 ▸ p.path)⟩ := Option.some.inj h2
      exact (cons_quiverPath_inj hs2 hs1 heq).2.symm
    · cases h2
  · cases h1

private lemma nodup_pathsOfLength (Q : FinQuiver) (l : Nat) :
    (pathsOfLength Q l).Nodup := by
  induction l with
  | zero =>
    simp only [pathsOfLength]
    refine List.Nodup.map ?_ (List.nodup_finRange Q.numVerts)
    intro v1 v2 h
    cases h
    rfl
  | succ l ih =>
    simp only [pathsOfLength]
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => nodup_filterMap_arrows Q p, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ih
    intro p1 p2 _ _ hne q hq1 hq2
    rw [List.mem_filterMap] at hq1 hq2
    obtain ⟨a1, _, ha1⟩ := hq1
    obtain ⟨a2, _, ha2⟩ := hq2
    split_ifs at ha1 with hs1
    · split_ifs at ha2 with hs2
      · cases ha1
        have heq : (⟨p2.src, Q.tgt a2, .cons a2 (hs2 ▸ p2.path)⟩ : QuiverPath Q) =
                   ⟨p1.src, Q.tgt a1, .cons a1 (hs1 ▸ p1.path)⟩ := Option.some.inj ha2
        exact hne (cons_quiverPath_inj hs2 hs1 heq).1.symm

private lemma mem_pathsLt_iff (Q : FinQuiver) (m : Nat) (p : QuiverPath Q) :
    p ∈ pathsLt Q m ↔ p.path.length < m := by
  simp only [pathsLt, List.mem_flatMap, List.mem_range, mem_pathsOfLength_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact hl
  · intro h; exact ⟨p.path.length, h, rfl⟩

private lemma nodup_pathsLt (Q : FinQuiver) (m : Nat) :
    (pathsLt Q m).Nodup := by
  simp only [pathsLt]
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => nodup_pathsOfLength Q l, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro l1 l2 _ _ hne p hp1 hp2
  rw [mem_pathsOfLength_iff] at hp1 hp2
  exact hne (hp1.symm.trans hp2)

end QuiverPathHelpers

/-! ## Section 3: Ideal Powers & Path Evaluation Homomorphism -/

section EvalHelpers

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}

private lemma mul_smul_comm_alg (c : k) (a b : A) :
    a * (c • b) = c • (a * b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]

private lemma smul_mul_smul_alg (c d : k) (a b : A) :
    (c • a) * (d • b) = (c * d) • (a * b) := by
  rw [smul_mul_assoc, mul_smul_comm_alg, smul_smul]

private lemma inIdealPow_one_iff (G : BasicGabrielDatum k A D) {a : A} :
    InIdealPow (k := k) G.J 1 a ↔ G.J a := by
  constructor
  · intro h
    generalize hm : (1 : Nat) = m at h
    induction h with
    | zero _ => exact G.j_zero
    | add _ _ ih1 ih2 => exact G.j_add _ _ (ih1 hm) (ih2 hm)
    | smul c _ ih => exact G.j_smul c _ (ih hm)
    | base => cases hm
    | one ha => exact ha
    | mul ha _ => exact G.j_mul_right _ _ ha
  · exact InIdealPow.one

private lemma inIdealPow_succ_le (G : BasicGabrielDatum k A D) {l : Nat} {a : A}
    (h : InIdealPow (k := k) G.J (l + 1) a) :
    InIdealPow (k := k) G.J l a := by
  have aux : ∀ {m : Nat} {x : A}, InIdealPow (k := k) G.J m x →
      ∀ l', m = l' + 1 → InIdealPow (k := k) G.J l' x := by
    intro m x hx
    induction hx with
    | zero _ => intro l' _; exact InIdealPow.zero l'
    | add _ _ ih1 ih2 => intro l' hm; exact InIdealPow.add (ih1 l' hm) (ih2 l' hm)
    | smul c _ ih => intro l' hm; exact InIdealPow.smul c (ih l' hm)
    | base => intro l' hm; cases hm
    | one _ =>
      intro l' hm
      cases hm
      exact InIdealPow.base
    | @mul m' _ _ ha _ ihb =>
      intro l' hm
      have hml : m' = l' := Nat.succ.inj hm
      subst hml
      cases m' with
      | zero => exact InIdealPow.base
      | succ l'' => exact InIdealPow.mul ha (ihb l'' rfl)
  exact aux h l rfl

private lemma inIdealPow_mono (G : BasicGabrielDatum k A D) {l1 l2 : Nat} (hle : l1 ≤ l2)
    {a : A} (h : InIdealPow (k := k) G.J l2 a) :
    InIdealPow (k := k) G.J l1 a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using h
  | succ d ih => exact ih (inIdealPow_succ_le G h)

private lemma inIdealPow_neg (G : BasicGabrielDatum k A D) {l : Nat} {a : A}
    (h : InIdealPow (k := k) G.J l a) :
    InIdealPow (k := k) G.J l (-a) := by
  have : -a = (-1 : k) • a := by simp
  rw [this]
  exact InIdealPow.smul (-1 : k) h

private lemma inIdealPow_sub (G : BasicGabrielDatum k A D) {l : Nat} {a b : A}
    (ha : InIdealPow (k := k) G.J l a) (hb : InIdealPow (k := k) G.J l b) :
    InIdealPow (k := k) G.J l (a - b) := by
  rw [sub_eq_add_neg]
  exact InIdealPow.add ha (inIdealPow_neg G hb)

private lemma inIdealPow_mul_pow (G : BasicGabrielDatum k A D) {l1 l2 : Nat} {a b : A}
    (ha : InIdealPow (k := k) G.J l1 a) (hb : InIdealPow (k := k) G.J l2 b) :
    InIdealPow (k := k) G.J (l1 + l2) (a * b) := by
  induction ha with
  | zero m => rw [zero_mul]; exact InIdealPow.zero (m + l2)
  | add _ _ ih1 ih2 => rw [add_mul]; exact InIdealPow.add ih1 ih2
  | smul c _ ih => rw [smul_mul_assoc]; exact InIdealPow.smul c ih
  | base =>
    rw [Nat.zero_add]
    clear a
    induction hb with
    | zero m => rw [mul_zero]; exact InIdealPow.zero m
    | add _ _ ih1 ih2 => rw [mul_add]; exact InIdealPow.add ih1 ih2
    | smul c _ ih => rw [mul_smul_comm_alg]; exact InIdealPow.smul c ih
    | base => exact InIdealPow.base
    | one hb' => exact InIdealPow.one (G.j_mul_left _ _ hb')
    | mul ha' hb' _ =>
      rw [← mul_assoc]
      exact InIdealPow.mul (G.j_mul_left _ _ ha') hb'
  | one ha =>
    rw [Nat.one_add]
    exact InIdealPow.mul ha hb
  | @mul m' _ _ ha _ ih =>
    rw [show m' + 1 + l2 = (m' + l2) + 1 by omega, mul_assoc]
    exact InIdealPow.mul ha ih

private lemma evalQPath_left_e (G : BasicGabrielDatum k A D) {u v : Fin G.Q.numVerts}
    (p : QPath G.Q u v) :
    G.e v * evalQPath G.e G.x p = evalQPath G.e G.x p := by
  cases p with
  | nil => simp only [evalQPath]; exact G.e_idem u
  | cons a p' =>
    simp only [evalQPath, ← mul_assoc, G.x_left a]

private lemma evalQPath_right_e (G : BasicGabrielDatum k A D) {u v : Fin G.Q.numVerts}
    (p : QPath G.Q u v) :
    evalQPath G.e G.x p * G.e u = evalQPath G.e G.x p := by
  induction p with
  | nil => simp only [evalQPath]; exact G.e_idem u
  | cons a p' ih =>
    simp only [evalQPath, mul_assoc, ih]

private lemma evalQPath_comp (G : BasicGabrielDatum k A D) {u v w : Fin G.Q.numVerts}
    (p : QPath G.Q v w) (q : QPath G.Q u v) :
    evalQPath G.e G.x (p.comp q) = evalQPath G.e G.x p * evalQPath G.e G.x q := by
  induction p with
  | nil =>
    simp only [QPath.comp, evalQPath]
    exact (evalQPath_left_e G q).symm
  | cons a p' ih =>
    simp only [QPath.comp, evalQPath, ih, mul_assoc]

private lemma evalQPath_mul_mismatch (G : BasicGabrielDatum k A D)
    {u1 v1 u2 v2 : Fin G.Q.numVerts} (p : QPath G.Q u1 v1) (q : QPath G.Q u2 v2)
    (hne : u1 ≠ v2) :
    evalQPath G.e G.x p * evalQPath G.e G.x q = 0 := by
  calc evalQPath G.e G.x p * evalQPath G.e G.x q
      = (evalQPath G.e G.x p * G.e u1) * (G.e v2 * evalQPath G.e G.x q) := by
          rw [evalQPath_right_e G p, evalQPath_left_e G q]
    _ = evalQPath G.e G.x p * (G.e u1 * G.e v2) * evalQPath G.e G.x q := by
          simp only [mul_assoc]
    _ = 0 := by rw [G.e_orth u1 v2 hne, mul_zero, zero_mul]

private lemma evalQPath_mem_idealPow (G : BasicGabrielDatum k A D)
    {u v : Fin G.Q.numVerts} (p : QPath G.Q u v) :
    InIdealPow (k := k) G.J p.length (evalQPath G.e G.x p) := by
  induction p with
  | nil => exact InIdealPow.base
  | cons a p' ih =>
    simp only [QPath.length, evalQPath]
    exact InIdealPow.mul (G.x_mem_J a) ih

private lemma evalPathAlg_zero (G : BasicGabrielDatum k A D) :
    evalPathAlg G.e G.x (0 : PathAlgebra k G.Q) = 0 := by
  simp [evalPathAlg]

private lemma evalPathAlg_single (G : BasicGabrielDatum k A D)
    (p : QuiverPath G.Q) (c : k) :
    evalPathAlg G.e G.x (Finsupp.single p c) = c • evalPath G.e G.x p := by
  simp [evalPathAlg]

private lemma evalPathAlg_add (G : BasicGabrielDatum k A D)
    (f g : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (f + g) = evalPathAlg G.e G.x f + evalPathAlg G.e G.x g := by
  unfold evalPathAlg
  exact Finsupp.sum_add_index' (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)

private lemma evalPathAlg_smul (G : BasicGabrielDatum k A D)
    (c : k) (f : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (c • f) = c • evalPathAlg G.e G.x f := by
  induction f using Finsupp.induction with
  | zero => simp [evalPathAlg_zero]
  | single_add p d f' _ _ ih =>
    rw [smul_add, evalPathAlg_add, evalPathAlg_add, smul_add, ih,
        Finsupp.smul_single, evalPathAlg_single, evalPathAlg_single, smul_eq_mul, mul_smul]

private lemma evalPathAlg_list_sum (G : BasicGabrielDatum k A D)
    (L : List (PathAlgebra k G.Q)) :
    evalPathAlg G.e G.x L.sum = (L.map (evalPathAlg G.e G.x)).sum := by
  induction L with
  | nil => exact evalPathAlg_zero G
  | cons f t ih =>
    simp only [List.sum_cons, List.map_cons, evalPathAlg_add, ih]

private lemma evalPathAlg_one (G : BasicGabrielDatum k A D) :
    evalPathAlg G.e G.x (pathOne k G.Q) = 1 := by
  unfold pathOne
  rw [evalPathAlg_list_sum, List.map_map]
  have h : (List.map (evalPathAlg G.e G.x ∘ fun v => Finsupp.single ⟨v, v, .nil v⟩ (1 : k))
      (List.finRange G.Q.numVerts)) = (List.finRange G.Q.numVerts).map G.e := by
    congr 1
    funext v
    simp [evalPathAlg_single, evalPath, evalQPath]
  rw [h]
  exact G.e_sum

private lemma pathMul_add_left {Q : FinQuiver} (f1 f2 g : PathAlgebra k Q) :
    pathMul (f1 + f2) g = pathMul f1 g + pathMul f2 g := by
  unfold pathMul
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun q' c1 c2 => by
    rw [← Finsupp.sum_add]
    congr 1; funext r d
    split_ifs
    · rw [add_mul, Finsupp.single_add]
    · simp)

private lemma pathMul_add_right {Q : FinQuiver} (f g1 g2 : PathAlgebra k Q) :
    pathMul f (g1 + g2) = pathMul f g1 + pathMul f g2 := by
  unfold pathMul
  rw [← Finsupp.sum_add]
  congr 1; funext p c
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun r d1 d2 => by
    split_ifs
    · rw [mul_add, Finsupp.single_add]
    · simp)

private lemma pathMul_single_single {Q : FinQuiver}
    (p q : QuiverPath Q) (c d : k) :
    pathMul (Finsupp.single p c) (Finsupp.single q d) =
    if h : p.src = q.tgt then
      Finsupp.single ⟨q.src, p.tgt, p.path.comp (h ▸ q.path)⟩ (c * d)
    else 0 := by
  unfold pathMul
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  rw [Finsupp.sum_single_index (by simp)]

private lemma evalPathAlg_mul_single_single (G : BasicGabrielDatum k A D)
    (p q : QuiverPath G.Q) (c d : k) :
    evalPathAlg G.e G.x (pathMul (Finsupp.single p c) (Finsupp.single q d)) =
    (c • evalPath G.e G.x p) * (d • evalPath G.e G.x q) := by
  rw [pathMul_single_single]
  by_cases h : p.src = q.tgt
  · rw [dif_pos h, evalPathAlg_single]
    cases p with | mk u1 v1 p1 =>
    cases q with | mk u2 v2 q1 =>
    dsimp at h
    subst h
    simp only [evalPath, evalQPath_comp]
    exact (smul_mul_smul_alg c d _ _).symm
  · rw [dif_neg h, evalPathAlg_zero, smul_mul_smul_alg]
    simp only [evalPath, evalQPath_mul_mismatch G p.path q.path h, smul_zero]

private lemma evalPathAlg_mul_single (G : BasicGabrielDatum k A D)
    (p : QuiverPath G.Q) (c : k) (g : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (pathMul (Finsupp.single p c) g) =
    evalPathAlg G.e G.x (Finsupp.single p c) * evalPathAlg G.e G.x g := by
  induction g using Finsupp.induction with
  | zero =>
    simp [pathMul, evalPathAlg_zero]
  | single_add q d g' _ _ ihg =>
    rw [pathMul_add_right, evalPathAlg_add, evalPathAlg_add, mul_add, ihg,
        evalPathAlg_mul_single_single, evalPathAlg_single, evalPathAlg_single]

private lemma evalPathAlg_mul (G : BasicGabrielDatum k A D)
    (f g : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (pathMul f g) =
    evalPathAlg G.e G.x f * evalPathAlg G.e G.x g := by
  induction f using Finsupp.induction with
  | zero =>
    simp [pathMul, evalPathAlg_zero]
  | single_add p c f' _ _ ihf =>
    rw [pathMul_add_left, evalPathAlg_add, evalPathAlg_add, add_mul, ihf,
        evalPathAlg_mul_single]

private lemma evalPathAlg_mem_idealPow (G : BasicGabrielDatum k A D)
    {l : Nat} {f : PathAlgebra k G.Q} (hf : InArrowIdealPow l f) :
    InIdealPow (k := k) G.J l (evalPathAlg G.e G.x f) := by
  induction f using Finsupp.induction with
  | zero =>
    rw [evalPathAlg_zero]
    exact InIdealPow.zero l
  | single_add p c f' hp hc ih =>
    rw [evalPathAlg_add, evalPathAlg_single]
    have hp_len : l ≤ p.path.length := by
      apply hf p
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      have h0 : f' p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h0, add_zero]
      exact hc
    have hf' : InArrowIdealPow l f' := by
      intro q hq
      apply hf q
      rw [Finsupp.add_apply]
      have hne : q ≠ p := fun h => hp (h ▸ Finsupp.mem_support_iff.mpr hq)
      rw [Finsupp.single_eq_of_ne hne, zero_add]
      exact hq
    exact InIdealPow.add
      (InIdealPow.smul c (inIdealPow_mono G hp_len (evalQPath_mem_idealPow G p.path)))
      (ih hf')

/-! ## Section 4: Surjectivity of phi and Admissibility of I = ker(phi) -/

private lemma arrow_span_lift (G : BasicGabrielDatum k A D) {j : A} (hj : G.J j) :
    ∃ (f : PathAlgebra k G.Q) (j2 : A),
      InIdealPow (k := k) G.J 2 j2 ∧
      G.J (evalPathAlg G.e G.x f) ∧
      j = evalPathAlg G.e G.x f + j2 := by
  obtain ⟨c, j2, hj2, heq⟩ := G.x_span j hj
  let f : PathAlgebra k G.Q :=
    ((List.finRange G.Q.numArrows).map fun a =>
      Finsupp.single ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ (c a)).sum
  have hphi : evalPathAlg G.e G.x f =
      ((List.finRange G.Q.numArrows).map fun a => c a • G.x a).sum := by
    rw [evalPathAlg_list_sum, List.map_map]
    apply list_sum_map_congr
    intro a _
    simp [evalPathAlg_single, evalPath, evalQPath, G.x_right a]
  have hJ : G.J (evalPathAlg G.e G.x f) := by
    rw [hphi]
    have : ∀ L : List (Fin G.Q.numArrows), G.J (L.map fun a => c a • G.x a).sum := by
      intro L
      induction L with
      | nil => exact G.j_zero
      | cons a t ih => exact G.j_add _ _ (G.j_smul (c a) _ (G.x_mem_J a)) ih
    exact this (List.finRange G.Q.numArrows)
  exact ⟨f, j2, hj2, hJ, by rw [hphi]; exact heq⟩

private lemma idealPow_step_lift (G : BasicGabrielDatum k A D) {t : Nat} {a : A}
    (ha : InIdealPow (k := k) G.J t a) :
    ∃ (f : PathAlgebra k G.Q) (b : A),
      InIdealPow (k := k) G.J (t + 1) b ∧ a = evalPathAlg G.e G.x f + b := by
  induction ha with
  | zero m =>
    exact ⟨0, 0, InIdealPow.zero (m + 1), by simp [evalPathAlg_zero]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨f1, b1, hb1, heq1⟩ := ih1
    obtain ⟨f2, b2, hb2, heq2⟩ := ih2
    refine ⟨f1 + f2, b1 + b2, InIdealPow.add hb1 hb2, ?_⟩
    rw [evalPathAlg_add, heq1, heq2]
    ac_rfl
  | smul c _ ih =>
    obtain ⟨f, b, hb, heq⟩ := ih
    refine ⟨c • f, c • b, InIdealPow.smul c hb, ?_⟩
    rw [evalPathAlg_smul, heq, smul_add]
  | base =>
    rename_i a0
    obtain ⟨c, j, hj, heq⟩ := G.basic_span a0
    let f : PathAlgebra k G.Q :=
      ((List.finRange G.Q.numVerts).map fun v =>
        Finsupp.single ⟨v, v, .nil v⟩ (c v)).sum
    have hphi : evalPathAlg G.e G.x f =
        ((List.finRange G.Q.numVerts).map fun v => c v • G.e v).sum := by
      rw [evalPathAlg_list_sum, List.map_map]
      apply list_sum_map_congr
      intro v _
      simp [evalPathAlg_single, evalPath, evalQPath]
    exact ⟨f, j, InIdealPow.one hj, by rw [hphi]; exact heq⟩
  | one ha0 =>
    obtain ⟨f, j2, hj2, _, heq⟩ := arrow_span_lift G ha0
    exact ⟨f, j2, hj2, heq⟩
  | mul hu hv ihv =>
    rename_i r u v
    obtain ⟨fu, u2, hu2, hJu, hequ⟩ := arrow_span_lift G hu
    obtain ⟨fv, v', hv', heqv⟩ := ihv
    have hfv_pow : InIdealPow (k := k) G.J r (evalPathAlg G.e G.x fv) := by
      have : evalPathAlg G.e G.x fv = v - v' := eq_sub_of_add_eq heqv.symm
      rw [this]
      exact inIdealPow_sub G hv (inIdealPow_succ_le G hv')
    refine ⟨pathMul fu fv,
      evalPathAlg G.e G.x fu * v' + u2 * evalPathAlg G.e G.x fv + u2 * v', ?_, ?_⟩
    · have h1 : InIdealPow (k := k) G.J (r + 2) (evalPathAlg G.e G.x fu * v') :=
        InIdealPow.mul hJu hv'
      have h2 : InIdealPow (k := k) G.J (r + 2) (u2 * evalPathAlg G.e G.x fv) := by
        rw [show r + 2 = 2 + r by omega]
        exact inIdealPow_mul_pow G hu2 hfv_pow
      have h3 : InIdealPow (k := k) G.J (r + 2) (u2 * v') :=
        inIdealPow_mono G (by omega : r + 2 ≤ 2 + (r + 1)) (inIdealPow_mul_pow G hu2 hv')
      exact InIdealPow.add (InIdealPow.add h1 h2) h3
    · rw [evalPathAlg_mul, hequ, heqv, add_mul, mul_add, mul_add]
      ac_rfl

private lemma idealPow_surj_down (G : BasicGabrielDatum k A D) :
    ∀ d : Nat, ∀ a : A, InIdealPow (k := k) G.J (G.m - d) a →
      ∃ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = a := by
  intro d
  induction d with
  | zero =>
    intro a ha
    rw [Nat.sub_zero] at ha
    exact ⟨0, by rw [evalPathAlg_zero, G.j_nilpotent a ha]⟩
  | succ d ih =>
    intro a ha
    by_cases hlt : d < G.m
    · obtain ⟨f1, b, hb, heq⟩ := idealPow_step_lift G ha
      have hsub : G.m - (d + 1) + 1 = G.m - d := by omega
      rw [hsub] at hb
      obtain ⟨f2, hf2⟩ := ih b hb
      exact ⟨f1 + f2, by rw [evalPathAlg_add, hf2, ← heq]⟩
    · have h0 : G.m - d = G.m - (d + 1) := by omega
      exact ih a (h0 ▸ ha)

private lemma phi_surjective (G : BasicGabrielDatum k A D) (a : A) :
    ∃ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = a := by
  have h := idealPow_surj_down G G.m a
  rw [Nat.sub_self] at h
  exact h InIdealPow.base

private noncomputable def filterLen {Q : FinQuiver} (P : Nat → Prop) [DecidablePred P]
    (f : PathAlgebra k Q) : PathAlgebra k Q :=
  f.filter (fun p => P p.path.length)

private lemma filterLen_apply {Q : FinQuiver} (P : Nat → Prop) [DecidablePred P]
    (f : PathAlgebra k Q) (p : QuiverPath Q) :
    filterLen P f p = if P p.path.length then f p else 0 := by
  unfold filterLen
  exact Finsupp.filter_apply (fun p : QuiverPath Q => P p.path.length) f p

private lemma arrowIdealPow_m_in_ker (G : BasicGabrielDatum k A D)
    {f : PathAlgebra k G.Q} (hf : InArrowIdealPow G.m f) :
    evalPathAlg G.e G.x f = 0 :=
  G.j_nilpotent _ (evalPathAlg_mem_idealPow G hf)

private lemma ker_subset_arrowIdealPow_two (G : BasicGabrielDatum k A D)
    {f : PathAlgebra k G.Q} (hf : evalPathAlg G.e G.x f = 0) :
    InArrowIdealPow 2 f := by
  let f0 := filterLen (fun n => n = 0) f
  let f1 := filterLen (fun n => n = 1) f
  let f2 := filterLen (fun n => 2 ≤ n) f
  have hdecomp : f = f0 + f1 + f2 := by
    ext p
    simp only [Finsupp.add_apply, f0, f1, f2, filterLen_apply]
    rcases Nat.lt_trichotomy p.path.length 1 with h0 | h1 | hgt
    · have hp0 : p.path.length = 0 := by omega
      simp [hp0]
    · simp [h1]
    · have hp2 : 2 ≤ p.path.length := by omega
      have hne0 : p.path.length ≠ 0 := by omega
      have hne1 : p.path.length ≠ 1 := by omega
      simp [hp2, hne0, hne1]
  have hf0_eq : f0 = ((List.finRange G.Q.numVerts).map fun v =>
      Finsupp.single ⟨v, v, .nil v⟩ (f ⟨v, v, .nil v⟩)).sum := by
    ext p
    rw [list_sum_eval_finsupp, List.map_map]
    simp only [f0, filterLen_apply, Function.comp_def]
    cases p with | mk u v q =>
    cases q with
    | nil =>
      simp only [QPath.length, ↓reduceIte]
      have hcongr : (List.finRange G.Q.numVerts).map
          (fun w => (Finsupp.single (⟨w, w, .nil w⟩ : QuiverPath G.Q) (f ⟨w, w, .nil w⟩))
            ⟨u, u, .nil u⟩) =
          (List.finRange G.Q.numVerts).map
          (fun w => if w = u then f ⟨w, w, .nil w⟩ else 0) := by
        congr 1; funext w
        by_cases hwu : w = u
        · subst hwu; simp
        · have hne : (⟨u, u, .nil u⟩ : QuiverPath G.Q) ≠ ⟨w, w, .nil w⟩ := by
            intro h; exact hwu (congrArg QuiverPath.src h).symm
          rw [if_neg hwu, Finsupp.single_eq_of_ne hne]
      rw [hcongr, list_sum_finRange_single]
    | cons a q' =>
      simp only [QPath.length, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [← list_sum_map_zero (List.finRange G.Q.numVerts)]
      apply list_sum_map_congr
      intro w _
      have hne : (⟨u, G.Q.tgt a, .cons a q'⟩ : QuiverPath G.Q) ≠ ⟨w, w, .nil w⟩ := by
        intro h; have := congrArg headArrow h; simp [headArrow] at this
      exact (Finsupp.single_eq_of_ne hne).symm
  have hphi0 : evalPathAlg G.e G.x f0 =
      ((List.finRange G.Q.numVerts).map fun v => f ⟨v, v, .nil v⟩ • G.e v).sum := by
    rw [hf0_eq, evalPathAlg_list_sum, List.map_map]
    apply list_sum_map_congr
    intro v _
    simp [evalPathAlg_single, evalPath, evalQPath]
  have hf12_ge1 : InArrowIdealPow 1 (f1 + f2) := by
    intro p hp
    rw [Finsupp.add_apply, filterLen_apply, filterLen_apply] at hp
    by_contra hlt
    have hp0 : p.path.length = 0 := by omega
    simp [hp0] at hp
  have hphi0_in_J : G.J (evalPathAlg G.e G.x f0) := by
    have hsum0 : evalPathAlg G.e G.x f0 + evalPathAlg G.e G.x (f1 + f2) = 0 := by
      rw [← evalPathAlg_add, ← add_assoc, ← hdecomp, hf]
    have hneg : evalPathAlg G.e G.x f0 = -evalPathAlg G.e G.x (f1 + f2) :=
      eq_neg_of_add_eq_zero_left hsum0
    rw [hneg]
    exact (inIdealPow_one_iff G).mp (inIdealPow_neg G (evalPathAlg_mem_idealPow G hf12_ge1))
  have hf0_zero : ∀ v : Fin G.Q.numVerts, f ⟨v, v, .nil v⟩ = 0 := by
    rw [hphi0] at hphi0_in_J
    exact G.basic_indep (fun v => f ⟨v, v, .nil v⟩) hphi0_in_J
  have hphi0_zero : evalPathAlg G.e G.x f0 = 0 := by
    rw [hphi0, ← list_sum_map_zero (List.finRange G.Q.numVerts)]
    apply list_sum_map_congr
    intro v _
    simp [hf0_zero v]
  have hf1_eq : f1 = ((List.finRange G.Q.numArrows).map fun a =>
      Finsupp.single ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩
        (f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩)).sum := by
    ext p
    rw [list_sum_eval_finsupp, List.map_map]
    simp only [f1, filterLen_apply, Function.comp_def]
    by_cases hlen1 : p.path.length = 1
    · rw [if_pos hlen1]
      cases p with | mk u v q =>
      cases q with
      | nil => simp [QPath.length] at hlen1
      | cons a q' =>
        have hlen0 : q'.length = 0 := by simp [QPath.length] at hlen1; omega
        have hp_eq : (⟨u, G.Q.tgt a, .cons a q'⟩ : QuiverPath G.Q) =
            ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ :=
          qpath_cons_len_zero a q' hlen0
        rw [hp_eq]
        have hcongr : (List.finRange G.Q.numArrows).map
            (fun b => (Finsupp.single
              (⟨G.Q.src b, G.Q.tgt b, .cons b (.nil (G.Q.src b))⟩ : QuiverPath G.Q)
              (f ⟨G.Q.src b, G.Q.tgt b, .cons b (.nil (G.Q.src b))⟩))
              ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩) =
            (List.finRange G.Q.numArrows).map
            (fun b => if b = a then
              f ⟨G.Q.src b, G.Q.tgt b, .cons b (.nil (G.Q.src b))⟩ else 0) := by
          congr 1; funext b
          by_cases hba : b = a
          · subst hba; simp
          · have hne : (⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ : QuiverPath G.Q) ≠
                       ⟨G.Q.src b, G.Q.tgt b, .cons b (.nil (G.Q.src b))⟩ := by
              intro h
              have := Option.some.inj (congrArg headArrow h)
              exact hba this.symm
            rw [if_neg hba, Finsupp.single_eq_of_ne hne]
        rw [hcongr, list_sum_finRange_single]
    · rw [if_neg hlen1]
      rw [← list_sum_map_zero (List.finRange G.Q.numArrows)]
      apply list_sum_map_congr
      intro b _
      have hne : p ≠ ⟨G.Q.src b, G.Q.tgt b, .cons b (.nil (G.Q.src b))⟩ := by
        intro h; apply hlen1; rw [h]; rfl
      exact (Finsupp.single_eq_of_ne hne).symm
  have hphi1 : evalPathAlg G.e G.x f1 =
      ((List.finRange G.Q.numArrows).map fun a =>
        f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ • G.x a).sum := by
    rw [hf1_eq, evalPathAlg_list_sum, List.map_map]
    apply list_sum_map_congr
    intro a _
    simp [evalPathAlg_single, evalPath, evalQPath, G.x_right a]
  have hf2_ge2 : InArrowIdealPow 2 f2 := by
    intro p hp
    rw [filterLen_apply] at hp
    split_ifs at hp with h
    · exact h
    · exact absurd rfl hp
  have hphi1_in_J2 : InIdealPow (k := k) G.J 2 (evalPathAlg G.e G.x f1) := by
    have hsum12 : evalPathAlg G.e G.x f1 + evalPathAlg G.e G.x f2 = 0 := by
      have h0 : evalPathAlg G.e G.x f0 + evalPathAlg G.e G.x f1 + evalPathAlg G.e G.x f2 = 0 := by
        rw [← evalPathAlg_add, ← evalPathAlg_add, ← hdecomp, hf]
      rwa [hphi0_zero, zero_add] at h0
    rw [eq_neg_of_add_eq_zero_left hsum12]
    exact inIdealPow_neg G (evalPathAlg_mem_idealPow G hf2_ge2)
  have hf1_zero : ∀ a : Fin G.Q.numArrows,
      f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ = 0 := by
    rw [hphi1] at hphi1_in_J2
    exact G.x_indep (fun a => f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩) hphi1_in_J2
  intro p hp
  by_contra hlt
  cases p with | mk u v q =>
  cases q with
  | nil => exact hp (hf0_zero u)
  | cons a q' =>
    have hlen0 : q'.length = 0 := by simp [QPath.length] at hlt; omega
    have hpeq := qpath_cons_len_zero a q' hlen0
    rw [hpeq] at hp
    exact hp (hf1_zero a)

/-! ## Section 5: Truncation & Pierce Block Decompositions -/

private lemma pierceBlock_single {Q : FinQuiver}
    (u w : Fin Q.numVerts) (q : QuiverPath Q) (c : k) :
    pierceBlock u w (Finsupp.single q c) =
    if q.src = u ∧ q.tgt = w then Finsupp.single q c else 0 := by
  cases q with | mk u0 v0 q0 =>
  unfold pierceBlock
  rw [pathMul_single_single]
  by_cases hqu : u0 = u
  · subst hqu
    rw [dif_pos rfl, pathMul_single_single]
    by_cases hqw : w = v0
    · subst hqw
      rw [dif_pos rfl, mul_one, one_mul]
      simp [QPath.comp, qpath_comp_nil]
    · rw [dif_neg hqw]
      have hne : ¬ (u0 = u0 ∧ v0 = w) := fun h => hqw h.2.symm
      rw [if_neg hne]
  · rw [dif_neg hqu]
    have hmul0 : pathMul (Finsupp.single (⟨w, w, .nil w⟩ : QuiverPath Q) (1 : k)) (0 : PathAlgebra k Q) = 0 := by
      simp [pathMul]
    rw [hmul0]
    have hne : ¬ (u0 = u ∧ v0 = w) := fun h => hqu h.1
    rw [if_neg hne]

private lemma pierceBlock_apply {Q : FinQuiver}
    (u w : Fin Q.numVerts) (f : PathAlgebra k Q) (p : QuiverPath Q) :
    pierceBlock u w f p = if p.src = u ∧ p.tgt = w then f p else 0 := by
  induction f using Finsupp.induction with
  | zero =>
    simp [pierceBlock, pathMul]
  | single_add q c f' _ _ ih =>
    have hadd : pierceBlock u w (Finsupp.single q c + f') =
        pierceBlock u w (Finsupp.single q c) + pierceBlock u w f' := by
      unfold pierceBlock
      rw [pathMul_add_left, pathMul_add_right]
    rw [hadd, Finsupp.add_apply, Finsupp.add_apply, ih, pierceBlock_single]
    by_cases hpq : p = q
    · subst hpq
      by_cases h : p.src = u ∧ p.tgt = w
      · simp [h]
      · simp [h]
    · by_cases h : q.src = u ∧ q.tgt = w
      · rw [if_pos h, Finsupp.single_eq_of_ne hpq, zero_add]
        split_ifs <;> simp
      · rw [if_neg h, Finsupp.single_eq_of_ne hpq]
        split_ifs <;> simp

private lemma sum_pierceBlock {Q : FinQuiver} (f : PathAlgebra k Q) :
    ((List.finRange Q.numVerts).map fun u =>
      ((List.finRange Q.numVerts).map fun w => pierceBlock u w f).sum).sum = f := by
  ext p
  rw [list_sum_eval_finsupp, List.map_map]
  have hinner : ∀ u : Fin Q.numVerts,
      (((List.finRange Q.numVerts).map fun w => pierceBlock u w f).sum) p =
      if u = p.src then f p else 0 := by
    intro u
    rw [list_sum_eval_finsupp, List.map_map]
    have hcongr : ((List.finRange Q.numVerts).map
        ((fun g : PathAlgebra k Q => g p) ∘ fun w => pierceBlock u w f)) =
        ((List.finRange Q.numVerts).map fun w =>
          if w = p.tgt then (if u = p.src then f p else 0) else 0) := by
      congr 1; funext w
      simp only [Function.comp_def, pierceBlock_apply]
      by_cases hu : u = p.src
      · by_cases hw : w = p.tgt
        · subst hu; subst hw; simp
        · simp [hu, hw, Ne.symm hw]
      · by_cases hw : w = p.tgt <;> simp [hu, hw, Ne.symm hu]
    rw [hcongr, list_sum_finRange_single]
  have houter : ((List.finRange Q.numVerts).map
      ((fun g : PathAlgebra k Q => g p) ∘ fun u =>
        ((List.finRange Q.numVerts).map fun w => pierceBlock u w f).sum)) =
      ((List.finRange Q.numVerts).map fun u => if u = p.src then f p else 0) := by
    congr 1; funext u; exact hinner u
  rw [houter, list_sum_finRange_single]

private lemma pierceBlock_idemp {Q : FinQuiver} (u w : Fin Q.numVerts) (f : PathAlgebra k Q) :
    pierceBlock u w (pierceBlock u w f) = pierceBlock u w f := by
  ext p
  simp only [pierceBlock_apply]
  split_ifs <;> simp

private lemma pierceBlock_orth {Q : FinQuiver}
    {u1 w1 u2 w2 : Fin Q.numVerts} (hne : (u1, w1) ≠ (u2, w2)) (f : PathAlgebra k Q) :
    pierceBlock u1 w1 (pierceBlock u2 w2 f) = 0 := by
  ext p
  simp only [pierceBlock_apply, Finsupp.zero_apply]
  split_ifs with h1 h2
  · exfalso; apply hne
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  · rfl
  · rfl

private lemma pierceBlock_add {Q : FinQuiver} (u w : Fin Q.numVerts) (f g : PathAlgebra k Q) :
    pierceBlock u w (f + g) = pierceBlock u w f + pierceBlock u w g := by
  ext p
  simp only [Finsupp.add_apply, pierceBlock_apply]
  split_ifs <;> simp

private lemma pierceBlock_smul {Q : FinQuiver} (u w : Fin Q.numVerts) (c : k) (f : PathAlgebra k Q) :
    pierceBlock u w (c • f) = c • pierceBlock u w f := by
  ext p
  simp only [Finsupp.smul_apply, pierceBlock_apply]
  split_ifs <;> simp

private lemma pierceBlock_zero {Q : FinQuiver} (u w : Fin Q.numVerts) :
    pierceBlock u w (0 : PathAlgebra k Q) = 0 := by
  ext p
  simp [pierceBlock_apply]

private lemma pierceBlock_list_sum {Q : FinQuiver} (u w : Fin Q.numVerts)
    (L : List (PathAlgebra k Q)) :
    pierceBlock u w L.sum = (L.map (pierceBlock u w)).sum := by
  induction L with
  | nil => exact pierceBlock_zero u w
  | cons f t ih => simp only [List.sum_cons, List.map_cons, pierceBlock_add, ih]

private lemma pierceBlock_inTruncated {Q : FinQuiver} (u w : Fin Q.numVerts) {m : Nat}
    {f : PathAlgebra k Q} (hf : InTruncated m f) :
    InTruncated m (pierceBlock u w f) := by
  intro p hp
  rw [pierceBlock_apply] at hp
  split_ifs at hp with h
  · exact hf p hp
  · exact absurd rfl hp

private lemma evalPathAlg_pierceBlock (G : BasicGabrielDatum k A D)
    (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (pierceBlock u w f) = G.e w * (evalPathAlg G.e G.x f * G.e u) := by
  unfold pierceBlock
  rw [evalPathAlg_mul, evalPathAlg_mul, evalPathAlg_single, evalPathAlg_single]
  simp [evalPath, evalQPath]

/-! ## Section 6: Matrix Kernel & Finite-Dimensional Linear Algebra -/

private lemma combPaths_apply_of_mem {Q : FinQuiver} (m : Nat)
    (c : Fin (pathsLt Q m).length → k) (j0 : Fin (pathsLt Q m).length) :
    combPaths Q m c ((pathsLt Q m).get j0) = c j0 := by
  unfold combPaths
  rw [list_sum_eval_finsupp, List.map_map]
  have hcongr : ((List.finRange (pathsLt Q m).length).map
      ((fun g : PathAlgebra k Q => g ((pathsLt Q m).get j0)) ∘
        fun j => Finsupp.single ((pathsLt Q m).get j) (c j))) =
      ((List.finRange (pathsLt Q m).length).map fun j => if j = j0 then c j else 0) := by
    congr 1; funext j
    simp only [Function.comp_def]
    by_cases hjj0 : j = j0
    · subst hjj0; simp
    · have hne : (pathsLt Q m).get j0 ≠ (pathsLt Q m).get j := by
        intro heq
        exact hjj0 ((List.nodup_iff_injective_get.mp (nodup_pathsLt Q m)) heq.symm)
      rw [if_neg hjj0, Finsupp.single_eq_of_ne hne]
  rw [hcongr, list_sum_finRange_single]

private lemma combPaths_apply_of_not_mem {Q : FinQuiver} (m : Nat)
    (c : Fin (pathsLt Q m).length → k) {p : QuiverPath Q} (hp : p ∉ pathsLt Q m) :
    combPaths Q m c p = 0 := by
  unfold combPaths
  rw [list_sum_eval_finsupp, List.map_map]
  rw [← list_sum_map_zero (List.finRange (pathsLt Q m).length)]
  apply list_sum_map_congr
  intro j _
  simp only [Function.comp_def]
  have hne : p ≠ (pathsLt Q m).get j := fun heq => hp (heq ▸ List.get_mem (pathsLt Q m) j)
  exact Finsupp.single_eq_of_ne hne

private lemma combPaths_inTruncated {Q : FinQuiver} (m : Nat)
    (c : Fin (pathsLt Q m).length → k) :
    InTruncated m (combPaths Q m c) := by
  intro p hp
  by_contra hge
  have hnotmem : p ∉ pathsLt Q m := fun hm => hge ((mem_pathsLt_iff Q m p).mp hm)
  exact hp (combPaths_apply_of_not_mem m c hnotmem)

private lemma combPaths_injective {Q : FinQuiver} (m : Nat)
    {c1 c2 : Fin (pathsLt Q m).length → k}
    (h : combPaths Q m c1 = combPaths Q m c2) : c1 = c2 := by
  funext j
  have := congrArg (fun f => f ((pathsLt Q m).get j)) h
  rwa [combPaths_apply_of_mem, combPaths_apply_of_mem] at this

private lemma combPaths_surj_truncated {Q : FinQuiver} (m : Nat)
    {f : PathAlgebra k Q} (hf : InTruncated m f) :
    combPaths Q m (fun j => f ((pathsLt Q m).get j)) = f := by
  ext p
  by_cases hmem : p ∈ pathsLt Q m
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    rw [← hj, combPaths_apply_of_mem]
  · rw [combPaths_apply_of_not_mem m _ hmem]
    symm
    by_contra hp
    exact hmem ((mem_pathsLt_iff Q m p).mpr (hf p hp))

private lemma combPaths_add {Q : FinQuiver} (m : Nat)
    (c1 c2 : Fin (pathsLt Q m).length → k) :
    combPaths Q m (c1 + c2) = combPaths Q m c1 + combPaths Q m c2 := by
  unfold combPaths
  rw [← list_sum_map_add]
  apply list_sum_map_congr
  intro j _
  simp [Pi.add_apply, Finsupp.single_add]

private lemma combPaths_smul {Q : FinQuiver} (m : Nat)
    (a : k) (c : Fin (pathsLt Q m).length → k) :
    combPaths Q m (a • c) = a • combPaths Q m c := by
  unfold combPaths
  rw [← list_sum_map_smul]
  apply list_sum_map_congr
  intro j _
  simp [Pi.smul_apply, Finsupp.smul_single]

private lemma combPaths_zero {Q : FinQuiver} (m : Nat) :
    combPaths Q m (0 : Fin (pathsLt Q m).length → k) = 0 := by
  unfold combPaths
  have h0 : (0 : PathAlgebra k Q) =
      ((List.finRange (pathsLt Q m).length).map fun _ => (0 : PathAlgebra k Q)).sum :=
    (list_sum_map_zero _).symm
  rw [h0]
  apply list_sum_map_congr
  intro j _
  simp

private lemma combPaths_list_sum {Q : FinQuiver} (m : Nat)
    (L : List (Fin (pathsLt Q m).length → k)) :
    combPaths Q m L.sum = (L.map (combPaths Q m)).sum := by
  induction L with
  | nil => exact combPaths_zero m
  | cons c t ih => simp only [List.sum_cons, List.map_cons, combPaths_add, ih]

private lemma evalPathAlg_combPaths_eq (G : BasicGabrielDatum k A D)
    (c : Fin (pathsLt G.Q G.m).length → k) :
    evalPathAlg G.e G.x (combPaths G.Q G.m c) =
    ((List.finRange D).map fun r =>
      ((List.finRange (pathsLt G.Q G.m).length).map fun j => evalMatrix G r j * c j).sum •
        G.basis r).sum := by
  unfold combPaths
  rw [evalPathAlg_list_sum, List.map_map]
  have h1 : ((List.finRange (pathsLt G.Q G.m).length).map fun j =>
      evalPathAlg G.e G.x (Finsupp.single ((pathsLt G.Q G.m).get j) (c j))) =
      ((List.finRange (pathsLt G.Q G.m).length).map fun j =>
        ((List.finRange D).map fun r => (evalMatrix G r j * c j) • G.basis r).sum) := by
    congr 1; funext j
    rw [evalPathAlg_single]
    conv_lhs => rw [G.coord_repr (evalPath G.e G.x ((pathsLt G.Q G.m).get j))]
    rw [← list_sum_map_smul]
    apply list_sum_map_congr
    intro r _
    rw [smul_smul, mul_comm]
    rfl
  rw [show ((List.finRange (pathsLt G.Q G.m).length).map
      (evalPathAlg G.e G.x ∘ fun j => Finsupp.single ((pathsLt G.Q G.m).get j) (c j))).sum =
      ((List.finRange (pathsLt G.Q G.m).length).map fun j =>
        evalPathAlg G.e G.x (Finsupp.single ((pathsLt G.Q G.m).get j) (c j))).sum from rfl]
  rw [h1, list_sum_map_swap]
  apply list_sum_map_congr
  intro r _
  exact list_sum_map_smul_right _ _ _

private lemma inMatrixKernel_iff (G : BasicGabrielDatum k A D)
    (c : Fin (pathsLt G.Q G.m).length → k) :
    InMatrixKernel G c ↔ evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0 := by
  rw [evalPathAlg_combPaths_eq]
  constructor
  · intro hc
    rw [← list_sum_map_zero (List.finRange D)]
    apply list_sum_map_congr
    intro r _
    simp [hc r]
  · intro h0 r
    exact G.coord_unique _ h0 r

/-! ### Self-Contained Finite-Dimensional Linear Algebra on `Fin M → k` -/

private def linComb {d M : Nat} (b : Fin d → Fin M → k) (c : Fin d → k) : Fin M → k :=
  ((List.finRange d).map fun i => c i • b i).sum

private def IsBasisOf {d M : Nat} (V : (Fin M → k) → Prop) (b : Fin d → Fin M → k) : Prop :=
  (∀ i, V (b i)) ∧ (∀ v, V v → ∃! c : Fin d → k, v = linComb b c)

private lemma linComb_add {d M : Nat} (b : Fin d → Fin M → k) (c1 c2 : Fin d → k) :
    linComb b (c1 + c2) = linComb b c1 + linComb b c2 := by
  unfold linComb
  rw [← list_sum_map_add]
  apply list_sum_map_congr
  intro i _
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]

private lemma linComb_smul {d M : Nat} (b : Fin d → Fin M → k) (a : k) (c : Fin d → k) :
    linComb b (a • c) = a • linComb b c := by
  unfold linComb
  funext x
  rw [list_sum_eval_pi, Pi.smul_apply, list_sum_eval_pi, List.map_map, List.map_map,
      ← list_sum_map_smul]
  apply list_sum_map_congr
  intro i _
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma exists_basis_of_subspace :
    ∀ (M : Nat) (V : (Fin M → k) → Prop),
      V 0 →
      (∀ u v, V u → V v → V (u + v)) →
      (∀ (a : k) u, V u → V (a • u)) →
      ∃ (d : Nat) (b : Fin d → Fin M → k), IsBasisOf V b := by
  intro M
  induction M with
  | zero =>
    intro V _ _ _
    refine ⟨0, Fin.elim0, fun i => i.elim0,
      fun v _ => ⟨Fin.elim0, ?_, fun c _ => funext fun i => i.elim0⟩⟩
    funext i; exact i.elim0
  | succ M ih =>
    intro V h0 hadd hsmul
    let ext0 : (Fin M → k) → (Fin (M + 1) → k) := fun u => Fin.cons 0 u
    let V0 : (Fin M → k) → Prop := fun u => V (ext0 u)
    have hV0_0 : V0 0 := by
      have : ext0 0 = 0 := by funext i; refine Fin.cases rfl (fun _ => rfl) i
      simpa [V0, this] using h0
    have hV0_add : ∀ u v, V0 u → V0 v → V0 (u + v) := by
      intro u v hu hv
      have : ext0 (u + v) = ext0 u + ext0 v := by
        funext i; refine Fin.cases (by simp [ext0]) (fun j => by simp [ext0]) i
      simpa [V0, this] using hadd _ _ hu hv
    have hV0_smul : ∀ (a : k) u, V0 u → V0 (a • u) := by
      intro a u hu
      have : ext0 (a • u) = a • ext0 u := by
        funext i; refine Fin.cases (by simp [ext0]) (fun j => by simp [ext0]) i
      simpa [V0, this] using hsmul a _ hu
    obtain ⟨d0, b0, hb0_mem, hb0_uniq⟩ := ih V0 hV0_0 hV0_add hV0_smul
    have hext0_lin : ∀ c : Fin d0 → k,
        linComb (fun i => ext0 (b0 i)) c = ext0 (linComb b0 c) := by
      intro c
      funext j
      unfold linComb
      rw [list_sum_eval_pi, List.map_map]
      refine Fin.cases ?_ ?_ j
      · simp only [ext0, Fin.cons_zero]
        have h0' : (0 : k) = ((List.finRange d0).map fun _ => (0 : k)).sum :=
          (list_sum_map_zero _).symm
        rw [h0']
        apply list_sum_map_congr
        intro i _; simp
      · intro r
        simp only [ext0, Fin.cons_succ, list_sum_eval_pi, List.map_map]
        apply list_sum_map_congr
        intro i _; simp
    by_cases hall : ∀ v, V v → v 0 = 0
    · refine ⟨d0, fun i => ext0 (b0 i), hb0_mem, ?_⟩
      intro v hv
      let u : Fin M → k := fun j => v j.succ
      have heqv : ext0 u = v := by
        funext i; refine Fin.cases (hall v hv).symm (fun j => rfl) i
      have hu : V0 u := by simpa [V0, heqv] using hv
      obtain ⟨c, hcu, hcuniq⟩ := hb0_uniq u hu
      refine ⟨c, ?_, ?_⟩
      · dsimp only
        rw [hext0_lin, ← hcu, heqv]
      · intro c' hc'
        apply hcuniq c'
        funext j
        have := congrFun (hc'.trans (hext0_lin c')) j.succ
        simpa [u, ext0] using this
    · push Not at hall
      obtain ⟨w0, hw0V, hw0nz⟩ := hall
      let w : Fin (M + 1) → k := (w0 0)⁻¹ • w0
      have hwV : V w := hsmul _ _ hw0V
      have hw0 : w 0 = 1 := by simp [w, inv_mul_cancel₀ hw0nz]
      let b : Fin (d0 + 1) → Fin (M + 1) → k := Fin.cons w (fun i => ext0 (b0 i))
      refine ⟨d0 + 1, b, ?_, ?_⟩
      · intro i
        refine Fin.cases hwV (fun j => hb0_mem j) i
      · intro v hv
        let v' : Fin (M + 1) → k := v + (-(v 0)) • w
        have hv'V : V v' := hadd _ _ hv (hsmul _ _ hwV)
        have hv'0 : v' 0 = 0 := by simp [v', hw0]
        let u : Fin M → k := fun j => v' j.succ
        have heqv' : ext0 u = v' := by
          funext i; refine Fin.cases hv'0.symm (fun j => rfl) i
        have hu : V0 u := by simpa [V0, heqv'] using hv'V
        obtain ⟨c0, hc0u, hc0uniq⟩ := hb0_uniq u hu
        refine ⟨Fin.cons (v 0) c0, ?_, ?_⟩
        · dsimp only
          unfold linComb
          rw [list_sum_finRange_succ]
          simp only [b, Fin.cons_zero, Fin.cons_succ]
          change v = v 0 • w + linComb (fun i => ext0 (b0 i)) c0
          rw [hext0_lin, ← hc0u, heqv']
          funext j
          simp [v']
        · intro c hc
          have hc0_eq : c 0 = v 0 := by
            have h0v := congrFun hc 0
            unfold linComb at h0v
            rw [list_sum_finRange_succ] at h0v
            simp only [b, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, hw0,
              smul_eq_mul, mul_one] at h0v
            have hrest : (((List.finRange d0).map fun i => c i.succ • ext0 (b0 i)).sum) 0 = 0 := by
              rw [list_sum_eval_pi, List.map_map]
              have h0' : (0 : k) = ((List.finRange d0).map fun _ => (0 : k)).sum :=
                (list_sum_map_zero _).symm
              rw [h0']
              apply list_sum_map_congr
              intro i _; simp [ext0]
            rw [hrest, add_zero] at h0v
            exact h0v.symm
          have htail : (fun i : Fin d0 => c i.succ) = c0 := by
            apply hc0uniq (fun i => c i.succ)
            funext j
            have hj := congrFun hc j.succ
            unfold linComb at hj
            rw [list_sum_finRange_succ] at hj
            simp only [b, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, hc0_eq] at hj
            have hlin : (((List.finRange d0).map fun i => c i.succ • ext0 (b0 i)).sum) j.succ =
                linComb b0 (fun i => c i.succ) j := by
              have h1 := congrFun (hext0_lin (fun i => c i.succ)) j.succ
              simpa [linComb, ext0] using h1
            rw [hlin] at hj
            have huv : u j = v j.succ + -(v 0) * w j.succ := by simp [u, v']
            rw [huv, hj, smul_eq_mul, neg_mul, add_assoc, add_comm (linComb b0 (fun i => c i.succ) j),
                ← add_assoc, add_neg_cancel, zero_add]
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using hc0_eq
          · intro j; simpa using congrFun htail j

private lemma pi_zero_smul {M : Nat} (v : Fin M → k) : (0 : k) • v = 0 := by
  funext x; simp

private lemma pi_one_smul {M : Nat} (v : Fin M → k) : (1 : k) • v = v := by
  funext x; simp

private lemma pi_add_smul {M : Nat} (a b : k) (v : Fin M → k) :
    (a + b) • v = a • v + b • v := by
  funext x; simp [add_mul]

private lemma pi_smul_add {M : Nat} (a : k) (v w : Fin M → k) :
    a • (v + w) = a • v + a • w := by
  funext x; simp [mul_add]

private lemma pi_smul_smul {M : Nat} (a b : k) (v : Fin M → k) :
    a • (b • v) = (a * b) • v := by
  funext x; simp [mul_assoc]

private lemma list_sum_map_pi_smul_right {α : Type*} {M : Nat}
    (L : List α) (f : α → k) (v : Fin M → k) :
    (L.map f).sum • v = (L.map fun x => f x • v).sum := by
  induction L with
  | nil => exact pi_zero_smul v
  | cons a l ih => simp only [List.map_cons, List.sum_cons, pi_add_smul, ih]

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (a : k) (f : α → k) :
    a * (L.map f).sum = (L.map fun x => a * f x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma linIndep_le_of_span :
    ∀ (d M : Nat) (s : Fin d → Fin M → k) (l : Nat) (u : Fin l → Fin M → k),
      (∀ i, ∃ c : Fin d → k, u i = linComb s c) →
      (∀ c : Fin l → k, linComb u c = 0 → ∀ i, c i = 0) →
      l ≤ d := by
  intro d
  induction d with
  | zero =>
    intro M s l u hspan hindep
    by_contra hlt
    have hl : 0 < l := by omega
    let i0 : Fin l := ⟨0, hl⟩
    obtain ⟨c, hc⟩ := hspan i0
    have hu0 : u i0 = 0 := by
      rw [hc]
      unfold linComb
      simp
    let e0 : Fin l → k := fun j => if j = i0 then 1 else 0
    have h0 : linComb u e0 = 0 := by
      unfold linComb
      have hcongr : ((List.finRange l).map fun j => e0 j • u j) =
          ((List.finRange l).map fun j => if j = i0 then (1 : k) • u j else 0) := by
        congr 1; funext j
        by_cases h : j = i0
        · simp [e0, h]
        · simp only [e0, if_neg h]; exact pi_zero_smul (u j)
      rw [hcongr, list_sum_finRange_single, pi_one_smul, hu0]
    have h1 := hindep e0 h0 i0
    simp [e0] at h1
  | succ d ih =>
    intro M s l u hspan hindep
    cases l with
    | zero => exact Nat.zero_le _
    | succ l' =>
      have hex : ∀ i : Fin (l' + 1), ∃ (a : k) (c : Fin d → k),
          u i = a • s 0 + linComb (fun j => s j.succ) c := by
        intro i
        obtain ⟨c, hc⟩ := hspan i
        refine ⟨c 0, fun j => c j.succ, ?_⟩
        rw [hc]
        unfold linComb
        rw [list_sum_finRange_succ]
      let a : Fin (l' + 1) → k := fun i => Classical.choose (hex i)
      let c : Fin (l' + 1) → Fin d → k := fun i => Classical.choose (Classical.choose_spec (hex i))
      have ha_spec : ∀ i, u i = a i • s 0 + linComb (fun j => s j.succ) (c i) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hex i))
      by_cases hall : ∀ i : Fin (l' + 1), a i = 0
      · have hle : l' + 1 ≤ d := by
          apply ih M (fun j => s j.succ) (l' + 1) u ?_ hindep
          intro i
          refine ⟨c i, ?_⟩
          rw [ha_spec i, hall i, pi_zero_smul, zero_add]
        omega
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        let idx : Fin l' → Fin (l' + 1) := fun r => i0.succAbove r
        let coeff0 : Fin l' → k := fun r => -(a (idx r) * (a i0)⁻¹)
        let u' : Fin l' → Fin M → k := fun r => u (idx r) + coeff0 r • u i0
        have hu'_span : ∀ r : Fin l', ∃ c' : Fin d → k,
            u' r = linComb (fun j => s j.succ) c' := by
          intro r
          refine ⟨c (idx r) + coeff0 r • c i0, ?_⟩
          rw [linComb_add, linComb_smul]
          dsimp only [u', coeff0]
          rw [ha_spec (idx r), ha_spec i0, pi_smul_add, pi_smul_smul]
          have hcancel : a (idx r) + -(a (idx r) * (a i0)⁻¹) * a i0 = 0 := by
            rw [neg_mul, mul_assoc, inv_mul_cancel₀ hi0, mul_one, add_neg_cancel]
          funext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : a (idx r) * s 0 x + -(a (idx r) * (a i0)⁻¹) * a i0 * s 0 x = 0 := by
            rw [← add_mul, hcancel, zero_mul]
          have hrearr :
              a (idx r) * s 0 x + linComb (fun j => s j.succ) (c (idx r)) x +
                (-(a (idx r) * (a i0)⁻¹) * a i0 * s 0 x +
                  -(a (idx r) * (a i0)⁻¹) * linComb (fun j => s j.succ) (c i0) x) =
              (a (idx r) * s 0 x + -(a (idx r) * (a i0)⁻¹) * a i0 * s 0 x) +
                (linComb (fun j => s j.succ) (c (idx r)) x +
                  -(a (idx r) * (a i0)⁻¹) * linComb (fun j => s j.succ) (c i0) x) := by
            ac_rfl
          rw [hrearr, h0, zero_add]
        have hu'_indep : ∀ t : Fin l' → k, linComb u' t = 0 → ∀ r, t r = 0 := by
          intro t ht
          let coef : Fin (l' + 1) → k := fun i =>
            ((List.finRange l').map fun r => if idx r = i then t r else 0).sum +
            if i = i0 then ((List.finRange l').map fun r => t r * coeff0 r).sum else 0
          have hcomb_eq : linComb u coef = linComb u' t := by
            unfold linComb
            have hsplit : ((List.finRange (l' + 1)).map fun i => coef i • u i).sum =
                ((List.finRange (l' + 1)).map fun i =>
                  ((List.finRange l').map fun r => if idx r = i then t r • u i else 0).sum).sum +
                ((List.finRange (l' + 1)).map fun i =>
                  if i = i0 then
                    ((List.finRange l').map fun r => (t r * coeff0 r) • u i).sum
                  else 0).sum := by
              rw [← list_sum_map_add]
              apply list_sum_map_congr
              intro i _
              dsimp only [coef]
              rw [pi_add_smul]
              congr 1
              · rw [list_sum_map_pi_smul_right]
                apply list_sum_map_congr
                intro r _
                split_ifs
                · rfl
                · exact pi_zero_smul (u i)
              · split_ifs
                · rw [list_sum_map_pi_smul_right]
                · exact pi_zero_smul (u i)
            rw [hsplit, list_sum_map_swap, list_sum_finRange_single]
            have hfirst : ((List.finRange l').map fun r =>
                ((List.finRange (l' + 1)).map fun i => if idx r = i then t r • u i else 0).sum).sum =
                ((List.finRange l').map fun r => t r • u (idx r)).sum := by
              apply list_sum_map_congr
              intro r _
              exact list_sum_finRange_single' (idx r) (fun i => t r • u i)
            rw [hfirst, ← list_sum_map_add]
            apply list_sum_map_congr
            intro r _
            dsimp only [u']
            rw [pi_smul_add, pi_smul_smul]
          have hcoef0 : ∀ i, coef i = 0 := hindep coef (hcomb_eq.trans ht)
          intro r
          have hri := hcoef0 (idx r)
          have hne : idx r ≠ i0 := i0.succAbove_ne r
          dsimp only [coef] at hri
          rw [if_neg hne, add_zero] at hri
          have hcongr : ((List.finRange l').map fun r' => if idx r' = idx r then t r' else 0) =
              ((List.finRange l').map fun r' => if r' = r then t r' else 0) := by
            congr 1; funext r'
            by_cases hrr : r' = r
            · subst hrr; simp
            · have : idx r' ≠ idx r := fun heq => hrr (Fin.succAbove_right_injective heq)
              simp [hrr, this]
          rw [hcongr, list_sum_finRange_single] at hri
          exact hri
        have hle := ih M (fun j => s j.succ) l' u' hu'_span hu'_indep
        omega

private lemma basis_card_eq {d M : Nat} (b : Fin d → Fin M → k)
    (hb : IsBasisOf (fun _ => True) b) : d = M := by
  let std : Fin M → Fin M → k := fun i j => if j = i then 1 else 0
  have hstd_span : ∀ v : Fin M → k, v = linComb std v := by
    intro v
    funext j
    unfold linComb
    rw [list_sum_eval_pi, List.map_map]
    have hcongr : ((List.finRange M).map
        ((fun f : Fin M → k => f j) ∘ fun i => v i • std i)) =
        ((List.finRange M).map fun i => if i = j then v i else 0) := by
      congr 1; funext i
      simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, std]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcongr, list_sum_finRange_single]
  have hstd_indep : ∀ c : Fin M → k, linComb std c = 0 → ∀ i, c i = 0 := by
    intro c hc i
    have := congrFun (hstd_span c) i
    rw [hc] at this
    exact this
  have hb_indep : ∀ c : Fin d → k, linComb b c = 0 → ∀ i, c i = 0 := by
    intro c hc
    obtain ⟨c0, _, huniq⟩ := hb.2 0 trivial
    have h0 : linComb b 0 = 0 := by
      unfold linComb
      have hz : (0 : Fin M → k) = ((List.finRange d).map fun _ => (0 : Fin M → k)).sum :=
        (list_sum_map_zero _).symm
      rw [hz]
      apply list_sum_map_congr; intro i _; exact pi_zero_smul (b i)
    have hc_eq : c = 0 := (huniq c hc.symm).trans (huniq 0 h0.symm).symm
    intro i; rw [hc_eq]; rfl
  have hle1 : d ≤ M :=
    linIndep_le_of_span M M std d b (fun i => ⟨b i, hstd_span (b i)⟩) hb_indep
  have hle2 : M ≤ d :=
    linIndep_le_of_span d M b M std (fun i => by
      obtain ⟨c, hc, _⟩ := hb.2 (std i) trivial; exact ⟨c, hc⟩) hstd_indep
  omega

/-! ## Section 7: Direct-Sum Uniform Basis, Rank-Nullity & Two-Sided Ideal Generation -/

private lemma concat_direct_sum_basis {M : Nat} :
    ∀ (t : Nat) (V : Fin t → (Fin M → k) → Prop)
      (W : (Fin M → k) → Prop),
      W 0 →
      (∀ u v, W u → W v → W (u + v)) →
      (∀ i, V i 0) →
      (∀ i u v, V i u → V i v → V i (u + v)) →
      (∀ i (a : k) u, V i u → V i (a • u)) →
      (∀ i u, V i u → W u) →
      (∀ w, W w → ∃! f : Fin t → Fin M → k,
        (∀ i, V i (f i)) ∧ w = ((List.finRange t).map f).sum) →
      ∃ (s : Nat) (b : Fin s → Fin M → k),
        IsBasisOf W b ∧ ∀ r : Fin s, ∃ i : Fin t, V i (b r) := by
  intro t
  induction t with
  | zero =>
    intro V W _ _ _ _ _ _ hdecomp
    refine ⟨0, Fin.elim0, ⟨fun r => r.elim0, fun w hw => ?_⟩, fun r => r.elim0⟩
    obtain ⟨f, ⟨_, hweq⟩, _⟩ := hdecomp w hw
    simp only [List.finRange_zero, List.map_nil, List.sum_nil] at hweq
    refine ⟨Fin.elim0, ?_, fun c _ => funext fun r => r.elim0⟩
    dsimp only
    rw [hweq]; unfold linComb; simp
  | succ t ih =>
    intro V W hW0 hWadd h0 hadd hsmul hsub hdecomp
    let W_tail : (Fin M → k) → Prop := fun w =>
      ∃ f : Fin t → Fin M → k, (∀ i, V i.succ (f i)) ∧ w = ((List.finRange t).map f).sum
    have hW_tail_in_W : ∀ w, W_tail w → W w := by
      intro w ⟨f, hfV, hweq⟩
      rw [hweq]
      have hsumW : ∀ (L : List (Fin t)), W (L.map f).sum := by
        intro L
        induction L with
        | nil => exact hW0
        | cons x xs ihL => exact hWadd _ _ (hsub x.succ (f x) (hfV x)) ihL
      exact hsumW (List.finRange t)
    have hW_tail_0 : W_tail 0 :=
      ⟨fun _ => 0, fun i => h0 i.succ, (list_sum_map_zero (List.finRange t)).symm⟩
    have hW_tail_add : ∀ u v, W_tail u → W_tail v → W_tail (u + v) := by
      rintro u v ⟨fu, hfu, rfl⟩ ⟨fv, hfv, rfl⟩
      refine ⟨fun i => fu i + fv i, fun i => hadd i.succ _ _ (hfu i) (hfv i), ?_⟩
      exact (list_sum_map_add (List.finRange t) fu fv).symm
    have htail_sub : ∀ i : Fin t, ∀ u, V i.succ u → W_tail u := by
      intro i u hu
      refine ⟨fun j => if j = i then u else 0, fun j => by
        by_cases h : j = i
        · subst h; simpa using hu
        · simp [h, h0], ?_⟩
      exact (list_sum_finRange_single i (fun _ => u)).symm
    have htail_decomp : ∀ w, W_tail w → ∃! f : Fin t → Fin M → k,
        (∀ i, V i.succ (f i)) ∧ w = ((List.finRange t).map f).sum := by
      intro w hw
      obtain ⟨f, hfV, hweq⟩ := hw
      refine ⟨f, ⟨hfV, hweq⟩, ?_⟩
      intro f' ⟨hf'V, hweq'⟩
      have hwW : W w := hW_tail_in_W w ⟨f, hfV, hweq⟩
      obtain ⟨g, _, hg_uniq⟩ := hdecomp w hwW
      have h1 : Fin.cons (0 : Fin M → k) f = g := by
        apply hg_uniq
        refine ⟨Fin.cases (h0 0) hfV, ?_⟩
        rw [list_sum_finRange_succ, Fin.cons_zero, zero_add]
        simpa [Fin.cons_succ] using hweq
      have h2 : Fin.cons (0 : Fin M → k) f' = g := by
        apply hg_uniq
        refine ⟨Fin.cases (h0 0) hf'V, ?_⟩
        rw [list_sum_finRange_succ, Fin.cons_zero, zero_add]
        simpa [Fin.cons_succ] using hweq'
      have heq : @Fin.cons t (fun _ => Fin M → k) 0 f' = @Fin.cons t (fun _ => Fin M → k) 0 f :=
        h2.trans h1.symm
      funext i
      have := congrFun heq i.succ
      simpa using this
    obtain ⟨d0, b0, hb0_mem, hb0_uniq⟩ := exists_basis_of_subspace M (V 0) (h0 0) (hadd 0) (hsmul 0)
    obtain ⟨st, bt, ⟨hbt_mem, hbt_uniq⟩, hbt_unif⟩ :=
      ih (fun i => V i.succ) W_tail hW_tail_0 hW_tail_add
        (fun i => h0 i.succ) (fun i => hadd i.succ) (fun i => hsmul i.succ)
        htail_sub htail_decomp
    let b : Fin (d0 + st) → Fin M → k := Fin.append b0 bt
    have hlin_append : ∀ c : Fin (d0 + st) → k,
        linComb b c =
        linComb b0 (fun i => c (Fin.castAdd st i)) +
        linComb bt (fun j => c (Fin.natAdd d0 j)) := by
      intro c
      unfold linComb
      rw [list_sum_finRange_add]
      congr 1
      · apply list_sum_map_congr; intro i _; simp [b, Fin.append_left]
      · apply list_sum_map_congr; intro j _; simp [b, Fin.append_right]
    have hV0_lin : ∀ c0 : Fin d0 → k, V 0 (linComb b0 c0) := by
      intro c0
      unfold linComb
      have : ∀ L : List (Fin d0), V 0 (L.map fun i => c0 i • b0 i).sum := by
        intro L; induction L with
        | nil => exact h0 0
        | cons x xs ihL => exact hadd 0 _ _ (hsmul 0 (c0 x) _ (hb0_mem x)) ihL
      exact this (List.finRange d0)
    have hWt_lin : ∀ ct : Fin st → k, W_tail (linComb bt ct) := by
      intro ct
      unfold linComb
      have : ∀ L : List (Fin st), W_tail (L.map fun j => ct j • bt j).sum := by
        intro L; induction L with
        | nil => exact hW_tail_0
        | cons x xs ihL =>
          obtain ⟨i, hi⟩ := hbt_unif x
          exact hW_tail_add _ _ (htail_sub i _ (hsmul i.succ (ct x) _ hi)) ihL
      exact this (List.finRange st)
    refine ⟨d0 + st, b, ⟨?_, ?_⟩, ?_⟩
    · intro r
      refine Fin.addCases ?_ ?_ r
      · intro i; simp only [b, Fin.append_left]; exact hsub 0 _ (hb0_mem i)
      · intro j; simp only [b, Fin.append_right]; exact hW_tail_in_W _ (hbt_mem j)
    · intro w hw
      obtain ⟨f, ⟨hfV, hweq⟩, hf_uniq⟩ := hdecomp w hw
      rw [list_sum_finRange_succ] at hweq
      let w0 := f 0
      let wt := ((List.finRange t).map fun i => f i.succ).sum
      have hw0V : V 0 w0 := hfV 0
      have hwtW : W_tail wt := ⟨fun i => f i.succ, fun i => hfV i.succ, rfl⟩
      obtain ⟨c0, hc0_eq, hc0_uniq⟩ := hb0_uniq w0 hw0V
      obtain ⟨ct, hct_eq, hct_uniq⟩ := hbt_uniq wt hwtW
      refine ⟨Fin.append c0 ct, ?_, ?_⟩
      · dsimp only
        rw [hlin_append]
        have h1 : (fun i : Fin d0 => Fin.append c0 ct (Fin.castAdd st i)) = c0 := by
          funext i; exact Fin.append_left c0 ct i
        have h2 : (fun j : Fin st => Fin.append c0 ct (Fin.natAdd d0 j)) = ct := by
          funext j; exact Fin.append_right c0 ct j
        rw [h1, h2, ← hc0_eq, ← hct_eq]
        exact hweq
      · intro c hc
        rw [hlin_append] at hc
        let w0' := linComb b0 (fun i => c (Fin.castAdd st i))
        let wt' := linComb bt (fun j => c (Fin.natAdd d0 j))
        have hw0'V : V 0 w0' := hV0_lin _
        have hwt'W : W_tail wt' := hWt_lin _
        obtain ⟨ft', hft'V, hwt'_eq⟩ := hwt'W
        have hcons_eq : Fin.cons w0' ft' = f := by
          apply hf_uniq
          refine ⟨Fin.cases hw0'V hft'V, ?_⟩
          rw [list_sum_finRange_succ, Fin.cons_zero]
          simpa [Fin.cons_succ, ← hwt'_eq] using hc
        have hw0_eq : w0 = w0' := (congrFun hcons_eq 0).symm
        have hwt_eq : wt = wt' := by
          dsimp only [wt]
          rw [hwt'_eq]
          apply list_sum_map_congr
          intro i _
          exact (congrFun hcons_eq i.succ).symm
        have hc0' : (fun i : Fin d0 => c (Fin.castAdd st i)) = c0 := hc0_uniq _ hw0_eq
        have hct' : (fun j : Fin st => c (Fin.natAdd d0 j)) = ct := hct_uniq _ hwt_eq
        funext r
        refine Fin.addCases ?_ ?_ r
        · intro i; rw [Fin.append_left]; exact congrFun hc0' i
        · intro j; rw [Fin.append_right]; exact congrFun hct' j
    · intro r
      refine Fin.addCases ?_ ?_ r
      · intro i; simp only [b, Fin.append_left]; exact ⟨0, hb0_mem i⟩
      · intro j; simp only [b, Fin.append_right]
        obtain ⟨i, hi⟩ := hbt_unif j
        exact ⟨i.succ, hi⟩

private lemma rank_nullity_evalMatrix (G : BasicGabrielDatum k A D) {s : Nat}
    (b : Fin s → Fin (pathsLt G.Q G.m).length → k)
    (hb : IsBasisOf (InMatrixKernel G) b) :
    s + D = (pathsLt G.Q G.m).length := by
  let N := (pathsLt G.Q G.m).length
  let T : (Fin N → k) → (Fin D → k) := fun c r =>
    ((List.finRange N).map fun j => evalMatrix G r j * c j).sum
  have hT_add : ∀ c1 c2, T (c1 + c2) = T c1 + T c2 := by
    intro c1 c2; funext r
    simp only [T, Pi.add_apply]
    rw [← list_sum_map_add]
    apply list_sum_map_congr; intro j _; exact mul_add _ _ _
  have hT_smul : ∀ (a : k) c, T (a • c) = a • T c := by
    intro a c; funext r
    simp only [T, Pi.smul_apply, smul_eq_mul]
    rw [list_sum_map_mul_left]
    apply list_sum_map_congr
    intro j _
    rw [← mul_assoc, mul_comm (evalMatrix G r j) a, mul_assoc]
  have hT_zero : T 0 = 0 := by
    funext r
    simp only [T, Pi.zero_apply]
    have hz : (0 : k) = ((List.finRange N).map fun _ => (0 : k)).sum :=
      (list_sum_map_zero _).symm
    rw [hz]
    apply list_sum_map_congr; intro j _; simp
  have hT_list_sum : ∀ L : List (Fin N → k), T L.sum = (L.map T).sum := by
    intro L; induction L with
    | nil => exact hT_zero
    | cons x xs ih => simp only [List.sum_cons, List.map_cons, hT_add, ih]
  have hT_surj : ∀ r : Fin D, ∃ w : Fin N → k, T w = fun r' => if r' = r then 1 else 0 := by
    intro r
    obtain ⟨f, hf⟩ := phi_surjective G (G.basis r)
    let f1 := filterLen (fun l => l < G.m) f
    let f2 := filterLen (fun l => G.m ≤ l) f
    have hf_split : f = f1 + f2 := by
      ext p
      simp only [Finsupp.add_apply, f1, f2, filterLen_apply]
      by_cases h : p.path.length < G.m
      · have hge : ¬ G.m ≤ p.path.length := by omega
        simp [h, hge]
      · have hge : G.m ≤ p.path.length := by omega
        simp [h, hge]
    have hf2_ker : evalPathAlg G.e G.x f2 = 0 := by
      apply arrowIdealPow_m_in_ker G
      intro p hp
      rw [filterLen_apply] at hp
      split_ifs at hp with h
      · exact h
      · exact absurd rfl hp
    have hf1_eval : evalPathAlg G.e G.x f1 = G.basis r := by
      have : evalPathAlg G.e G.x f1 + evalPathAlg G.e G.x f2 = G.basis r := by
        rw [← evalPathAlg_add, ← hf_split, hf]
      rwa [hf2_ker, add_zero] at this
    have hf1_trunc : InTruncated G.m f1 := by
      intro p hp
      rw [filterLen_apply] at hp
      split_ifs at hp with h
      · exact h
      · exact absurd rfl hp
    let w : Fin N → k := fun j => f1 ((pathsLt G.Q G.m).get j)
    have hw_comb : combPaths G.Q G.m w = f1 := combPaths_surj_truncated G.m hf1_trunc
    refine ⟨w, ?_⟩
    have heq : ((List.finRange D).map fun r' => T w r' • G.basis r').sum =
        ((List.finRange D).map fun r' => (if r' = r then (1 : k) else 0) • G.basis r').sum := by
      rw [← evalPathAlg_combPaths_eq G w, hw_comb, hf1_eval]
      have hcongr : ((List.finRange D).map fun r' => (if r' = r then (1 : k) else 0) • G.basis r') =
          ((List.finRange D).map fun r' => if r' = r then G.basis r' else 0) := by
        congr 1; funext r'; split_ifs <;> simp
      rw [hcongr, list_sum_finRange_single]
    have hdiff : ((List.finRange D).map fun r' =>
        (T w r' - (if r' = r then 1 else 0)) • G.basis r').sum = 0 := by
      have hsub : ((List.finRange D).map fun r' =>
          (T w r' - (if r' = r then 1 else 0)) • G.basis r').sum +
          ((List.finRange D).map fun r' => (if r' = r then (1 : k) else 0) • G.basis r').sum =
          ((List.finRange D).map fun r' => T w r' • G.basis r').sum := by
        rw [← list_sum_map_add]
        apply list_sum_map_congr; intro r' _; rw [← add_smul, sub_add_cancel]
      rw [heq] at hsub
      exact add_right_cancel (hsub.trans (zero_add _).symm)
    funext r'
    have h0 := G.coord_unique _ hdiff r'
    exact sub_eq_zero.mp h0
  let w : Fin D → Fin N → k := fun r => Classical.choose (hT_surj r)
  have hw_spec : ∀ r : Fin D, T (w r) = fun r' => if r' = r then 1 else 0 :=
    fun r => Classical.choose_spec (hT_surj r)
  have hT_linComb_w : ∀ d : Fin D → k, T (linComb w d) = d := by
    intro d
    unfold linComb
    rw [hT_list_sum, List.map_map]
    funext r'
    rw [list_sum_eval_pi, List.map_map]
    have hcongr : ((List.finRange D).map
        ((fun x : Fin D → k => x r') ∘ T ∘ fun r => d r • w r)) =
        ((List.finRange D).map fun r => if r = r' then d r else 0) := by
      congr 1; funext r
      simp only [Function.comp_def, hT_smul, Pi.smul_apply, smul_eq_mul, hw_spec r]
      by_cases h : r = r'
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcongr, list_sum_finRange_single]
  have hT_linComb_b : ∀ c : Fin s → k, T (linComb b c) = 0 := by
    intro c
    unfold linComb
    rw [hT_list_sum, List.map_map]
    funext r'
    rw [list_sum_eval_pi, List.map_map]
    have hz : (0 : k) = ((List.finRange s).map fun _ => (0 : k)).sum :=
      (list_sum_map_zero _).symm
    simp only [Pi.zero_apply]
    rw [hz]
    apply list_sum_map_congr
    intro i _
    simp only [Function.comp_def, hT_smul, Pi.smul_apply, smul_eq_mul]
    have hbi : T (b i) r' = 0 := hb.1 i r'
    rw [hbi, mul_zero]
  let B : Fin (s + D) → Fin N → k := Fin.append b w
  have hB_basis : IsBasisOf (fun _ => True) B := by
    refine ⟨fun _ => trivial, fun v _ => ?_⟩
    let d : Fin D → k := T v
    let v0 : Fin N → k := v + (-1 : k) • linComb w d
    have hv0_ker : InMatrixKernel G v0 := by
      intro r
      have hTv0 : T v0 = 0 := by
        simp only [v0, hT_add, hT_smul, hT_linComb_w]
        funext r'; simp [d]
      exact congrFun hTv0 r
    obtain ⟨c0, hc0_eq, hc0_uniq⟩ := hb.2 v0 hv0_ker
    refine ⟨Fin.append c0 d, ?_, ?_⟩
    · dsimp only
      unfold linComb
      rw [list_sum_finRange_add]
      have h1 : ((List.finRange s).map fun i =>
          Fin.append c0 d (Fin.castAdd D i) • B (Fin.castAdd D i)).sum = linComb b c0 := by
        unfold linComb; apply list_sum_map_congr; intro i _; simp [B, Fin.append_left]
      have h2 : ((List.finRange D).map fun j =>
          Fin.append c0 d (Fin.natAdd s j) • B (Fin.natAdd s j)).sum = linComb w d := by
        unfold linComb; apply list_sum_map_congr; intro j _; simp [B, Fin.append_right]
      rw [h1, h2, ← hc0_eq]
      funext j; simp [v0]
    · intro cd hcd
      have hsplit : linComb B cd =
          linComb b (fun i => cd (Fin.castAdd D i)) +
          linComb w (fun j => cd (Fin.natAdd s j)) := by
        unfold linComb
        rw [list_sum_finRange_add]
        congr 1
        · apply list_sum_map_congr; intro i _; simp [B, Fin.append_left]
        · apply list_sum_map_congr; intro j _; simp [B, Fin.append_right]
      rw [hsplit] at hcd
      have hd_eq : (fun j : Fin D => cd (Fin.natAdd s j)) = d := by
        have hTv := congrArg T hcd
        rw [hT_add, hT_linComb_b, zero_add, hT_linComb_w] at hTv
        exact hTv.symm
      have hc_eq : (fun i : Fin s => cd (Fin.castAdd D i)) = c0 := by
        apply hc0_uniq
        rw [hd_eq] at hcd
        funext j
        have hj := congrFun hcd j
        simp only [v0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at hj ⊢
        rw [hj, add_assoc, add_neg_cancel, add_zero]
      funext r
      refine Fin.addCases ?_ ?_ r
      · intro i; rw [Fin.append_left]; exact congrFun hc_eq i
      · intro j; rw [Fin.append_right]; exact congrFun hd_eq j
  exact basis_card_eq B hB_basis

private lemma arrowIdealPow_m_in_twoSidedIdealGen {Q : FinQuiver} {m : Nat}
    (S : PathAlgebra k Q → Prop)
    (hSm : ∀ p : QuiverPath Q, p ∈ pathsOfLength Q m → S (Finsupp.single p 1))
    {f : PathAlgebra k Q} (hf : InArrowIdealPow m f) :
    InTwoSidedIdealGen S f := by
  induction f using Finsupp.induction with
  | zero => exact InTwoSidedIdealGen.zero
  | single_add p c f' hp hc ih =>
    have hp_len : m ≤ p.path.length := by
      apply hf p
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hp, add_zero]
      exact hc
    have hf' : InArrowIdealPow m f' := by
      intro q hq
      apply hf q
      rw [Finsupp.add_apply]
      have hne : q ≠ p := fun h => hp (h ▸ Finsupp.mem_support_iff.mpr hq)
      rw [Finsupp.single_eq_of_ne hne, zero_add]
      exact hq
    apply InTwoSidedIdealGen.add _ (ih hf')
    cases p with | mk u v qp =>
    dsimp at hp_len
    obtain ⟨w, p1, p2, hp2_len, hp_eq⟩ := qpath_split_ge qp hp_len
    subst hp_eq
    let q1 : QuiverPath Q := ⟨w, v, p1⟩
    let q2 : QuiverPath Q := ⟨u, w, p2⟩
    have hmul : pathMul (Finsupp.single q1 c) (Finsupp.single q2 1) =
        Finsupp.single ⟨u, v, p1.comp p2⟩ c := by
      rw [pathMul_single_single, dif_pos rfl, mul_one]
    rw [← hmul]
    apply InTwoSidedIdealGen.mul_left
    apply InTwoSidedIdealGen.mem
    exact hSm q2 ((mem_pathsOfLength_iff Q m q2).mpr hp2_len)

/-! ## Section 8: Assembling the Main Theorem -/

private lemma main_proof
    {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) :
    let phi : PathAlgebra k G.Q → A := evalPathAlg G.e G.x
    let I : PathAlgebra k G.Q → Prop := fun f => phi f = 0
    (phi 0 = 0 ∧
     (∀ f g, phi (f + g) = phi f + phi g) ∧
     (∀ (c : k) f, phi (c • f) = c • phi f) ∧
     phi (pathOne k G.Q) = 1 ∧
     (∀ f g, phi (pathMul f g) = phi f * phi g) ∧
     (∀ a : A, ∃ f : PathAlgebra k G.Q, phi f = a) ∧
     IsAdmissibleIdeal I) ∧
    ((∀ f : PathAlgebra k G.Q, I f →
        ∃! fg : PathAlgebra k G.Q × PathAlgebra k G.Q,
          I fg.1 ∧ InTruncated G.m fg.1 ∧ InArrowIdealPow G.m fg.2 ∧ f = fg.1 + fg.2) ∧
     (∀ f1 f2 : PathAlgebra k G.Q,
        I f1 → InTruncated G.m f1 → InArrowIdealPow G.m f2 → I (f1 + f2))) ∧
    (∀ f : PathAlgebra k G.Q, InTruncated G.m f →
      (I f ↔ ∀ u w : Fin G.Q.numVerts, I (pierceBlock u w f)) ∧
      (I f → ∀ p : QuiverPath G.Q, f p ≠ 0 → 2 ≤ p.path.length ∧ p.path.length < G.m)) ∧
    ((∀ c : Fin (pathsLt G.Q G.m).length → k,
        InMatrixKernel G c ↔ (I (combPaths G.Q G.m c) ∧ InTruncated G.m (combPaths G.Q G.m c))) ∧
     (∀ c1 c2 : Fin (pathsLt G.Q G.m).length → k,
        combPaths G.Q G.m c1 = combPaths G.Q G.m c2 → c1 = c2) ∧
     (∀ f : PathAlgebra k G.Q, I f → InTruncated G.m f →
        ∃ c : Fin (pathsLt G.Q G.m).length → k,
          InMatrixKernel G c ∧ combPaths G.Q G.m c = f)) ∧
    (∃ (s : Nat) (B0 : Fin s → PathAlgebra k G.Q),
      s + D = (pathsLt G.Q G.m).length ∧
      (∀ t : Fin s, I (B0 t) ∧ InTruncated G.m (B0 t) ∧
        (∃ u w : Fin G.Q.numVerts, pierceBlock u w (B0 t) = B0 t)) ∧
      (∀ f : PathAlgebra k G.Q, I f → InTruncated G.m f →
        ∃! c : Fin s → k,
          f = ((List.finRange s).map fun t => c t • B0 t).sum) ∧
      (∀ f : PathAlgebra k G.Q, I f →
        ∃! cf : (Fin s → k) × PathAlgebra k G.Q,
          InArrowIdealPow G.m cf.2 ∧
          f = ((List.finRange s).map fun t => cf.1 t • B0 t).sum + cf.2) ∧
      (∀ f : PathAlgebra k G.Q,
        I f ↔ InTwoSidedIdealGen
          (fun g => (∃ t : Fin s, g = B0 t) ∨
                    (∃ p : QuiverPath G.Q, p ∈ pathsOfLength G.Q G.m ∧ g = Finsupp.single p 1))
          f)) := by
  dsimp only
  -- Part (1)
  have hpart1 :
      evalPathAlg G.e G.x 0 = 0 ∧
      (∀ f g, evalPathAlg G.e G.x (f + g) = evalPathAlg G.e G.x f + evalPathAlg G.e G.x g) ∧
      (∀ (c : k) f, evalPathAlg G.e G.x (c • f) = c • evalPathAlg G.e G.x f) ∧
      evalPathAlg G.e G.x (pathOne k G.Q) = 1 ∧
      (∀ f g, evalPathAlg G.e G.x (pathMul f g) = evalPathAlg G.e G.x f * evalPathAlg G.e G.x g) ∧
      (∀ a : A, ∃ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = a) ∧
      IsAdmissibleIdeal (fun f => evalPathAlg G.e G.x f = 0) :=
    ⟨evalPathAlg_zero G, evalPathAlg_add G, evalPathAlg_smul G, evalPathAlg_one G,
     evalPathAlg_mul G, phi_surjective G,
     ⟨⟨G.m, G.m_ge_two, fun _ hf => arrowIdealPow_m_in_ker G hf⟩,
      fun _ hf => ker_subset_arrowIdealPow_two G hf⟩⟩
  -- Part (2)
  have htrunc_uniq : ∀ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = 0 →
      ∃! fg : PathAlgebra k G.Q × PathAlgebra k G.Q,
        evalPathAlg G.e G.x fg.1 = 0 ∧ InTruncated G.m fg.1 ∧
        InArrowIdealPow G.m fg.2 ∧ f = fg.1 + fg.2 := by
    intro f hf
    let f1 := filterLen (fun l => l < G.m) f
    let f2 := filterLen (fun l => G.m ≤ l) f
    have hsum : f = f1 + f2 := by
      ext p
      simp only [Finsupp.add_apply, f1, f2, filterLen_apply]
      by_cases h : p.path.length < G.m
      · have hge : ¬ G.m ≤ p.path.length := by omega
        simp [h, hge]
      · have hge : G.m ≤ p.path.length := by omega
        simp [h, hge]
    have hf1_tr : InTruncated G.m f1 := by
      intro p hp; rw [filterLen_apply] at hp; split_ifs at hp with h
      · exact h
      · exact absurd rfl hp
    have hf2_ge : InArrowIdealPow G.m f2 := by
      intro p hp; rw [filterLen_apply] at hp; split_ifs at hp with h
      · exact h
      · exact absurd rfl hp
    have hf2_ker : evalPathAlg G.e G.x f2 = 0 := arrowIdealPow_m_in_ker G hf2_ge
    have hf1_ker : evalPathAlg G.e G.x f1 = 0 := by
      have : evalPathAlg G.e G.x f1 + evalPathAlg G.e G.x f2 = 0 := by
        rw [← evalPathAlg_add, ← hsum, hf]
      rwa [hf2_ker, add_zero] at this
    refine ⟨(f1, f2), ⟨hf1_ker, hf1_tr, hf2_ge, hsum⟩, ?_⟩
    rintro ⟨g1, g2⟩ ⟨_, hg1_tr, hg2_ge, hgeq⟩
    ext p
    · have hp_eq := congrArg (fun h => h p) (hsum.symm.trans hgeq)
      simp only [Finsupp.add_apply] at hp_eq
      by_cases h : p.path.length < G.m
      · have hf2p : f2 p = 0 := by by_contra hnz; exact absurd (hf2_ge p hnz) (by omega)
        have hg2p : g2 p = 0 := by by_contra hnz; exact absurd (hg2_ge p hnz) (by omega)
        simpa [hf2p, hg2p] using hp_eq.symm
      · have hf1p : f1 p = 0 := by by_contra hnz; exact h (hf1_tr p hnz)
        have hg1p : g1 p = 0 := by by_contra hnz; exact h (hg1_tr p hnz)
        rw [hf1p, hg1p]
    · have hp_eq := congrArg (fun h => h p) (hsum.symm.trans hgeq)
      simp only [Finsupp.add_apply] at hp_eq
      by_cases h : p.path.length < G.m
      · have hf2p : f2 p = 0 := by by_contra hnz; exact absurd (hf2_ge p hnz) (by omega)
        have hg2p : g2 p = 0 := by by_contra hnz; exact absurd (hg2_ge p hnz) (by omega)
        rw [hf2p, hg2p]
      · have hf1p : f1 p = 0 := by by_contra hnz; exact h (hf1_tr p hnz)
        have hg1p : g1 p = 0 := by by_contra hnz; exact h (hg1_tr p hnz)
        simpa [hf1p, hg1p] using hp_eq.symm
  have hpart2 :
      (∀ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = 0 →
        ∃! fg : PathAlgebra k G.Q × PathAlgebra k G.Q,
          evalPathAlg G.e G.x fg.1 = 0 ∧ InTruncated G.m fg.1 ∧
          InArrowIdealPow G.m fg.2 ∧ f = fg.1 + fg.2) ∧
      (∀ f1 f2 : PathAlgebra k G.Q,
        evalPathAlg G.e G.x f1 = 0 → InTruncated G.m f1 → InArrowIdealPow G.m f2 →
        evalPathAlg G.e G.x (f1 + f2) = 0) :=
    ⟨htrunc_uniq, fun f1 f2 hf1 _ hf2 => by
      rw [evalPathAlg_add, hf1, arrowIdealPow_m_in_ker G hf2, add_zero]⟩
  -- Part (3)
  have hpart3 :
      ∀ f : PathAlgebra k G.Q, InTruncated G.m f →
        (evalPathAlg G.e G.x f = 0 ↔
          ∀ u w : Fin G.Q.numVerts, evalPathAlg G.e G.x (pierceBlock u w f) = 0) ∧
        (evalPathAlg G.e G.x f = 0 →
          ∀ p : QuiverPath G.Q, f p ≠ 0 → 2 ≤ p.path.length ∧ p.path.length < G.m) := by
    intro f htr
    constructor
    · constructor
      · intro hf u w
        rw [evalPathAlg_pierceBlock, hf, zero_mul, mul_zero]
      · intro hall
        rw [← sum_pierceBlock f, evalPathAlg_list_sum, List.map_map]
        rw [← list_sum_map_zero (List.finRange G.Q.numVerts)]
        apply list_sum_map_congr
        intro u _
        simp only [Function.comp_def, evalPathAlg_list_sum, List.map_map]
        rw [← list_sum_map_zero (List.finRange G.Q.numVerts)]
        apply list_sum_map_congr
        intro w _
        exact hall u w
    · intro hf p hp
      exact ⟨ker_subset_arrowIdealPow_two G hf p hp, htr p hp⟩
  -- Part (4)
  have hpart4 :
      (∀ c : Fin (pathsLt G.Q G.m).length → k,
        InMatrixKernel G c ↔
          (evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0 ∧
           InTruncated G.m (combPaths G.Q G.m c))) ∧
      (∀ c1 c2 : Fin (pathsLt G.Q G.m).length → k,
        combPaths G.Q G.m c1 = combPaths G.Q G.m c2 → c1 = c2) ∧
      (∀ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = 0 → InTruncated G.m f →
        ∃ c : Fin (pathsLt G.Q G.m).length → k,
          InMatrixKernel G c ∧ combPaths G.Q G.m c = f) := by
    refine ⟨fun c => ?_, fun _ _ h => combPaths_injective G.m h, fun f hf htr => ?_⟩
    · constructor
      · intro hc; exact ⟨(inMatrixKernel_iff G c).mp hc, combPaths_inTruncated G.m c⟩
      · intro ⟨h0, _⟩; exact (inMatrixKernel_iff G c).mpr h0
    · let c : Fin (pathsLt G.Q G.m).length → k := fun j => f ((pathsLt G.Q G.m).get j)
      have hcomb : combPaths G.Q G.m c = f := combPaths_surj_truncated G.m htr
      exact ⟨c, (inMatrixKernel_iff G c).mpr (hcomb.symm ▸ hf), hcomb⟩
  -- Part (5): build uniform basis via concat_direct_sum_basis over Fin (n * n)
  let n := G.Q.numVerts
  let N := (pathsLt G.Q G.m).length
  let pairOf : Fin (n * n) → Fin n × Fin n := fun idx =>
    (⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩,
     ⟨idx.val % n, Nat.mod_lt idx.val (Nat.pos_of_ne_zero (by
       intro hn0
       have hlt : idx.val < 0 := by simpa [hn0] using idx.isLt
       exact Nat.not_lt_zero _ hlt))⟩)
  let V : Fin (n * n) → (Fin N → k) → Prop := fun idx c =>
    InMatrixKernel G c ∧
    pierceBlock (pairOf idx).1 (pairOf idx).2 (combPaths G.Q G.m c) = combPaths G.Q G.m c
  have hW0 : InMatrixKernel G 0 :=
    (inMatrixKernel_iff G 0).mpr (by rw [combPaths_zero, evalPathAlg_zero])
  have hWadd : ∀ c1 c2, InMatrixKernel G c1 → InMatrixKernel G c2 → InMatrixKernel G (c1 + c2) := by
    intro c1 c2 h1 h2
    rw [inMatrixKernel_iff, combPaths_add, evalPathAlg_add,
        (inMatrixKernel_iff G c1).mp h1, (inMatrixKernel_iff G c2).mp h2, add_zero]
  have hWsmul : ∀ (a : k) c, InMatrixKernel G c → InMatrixKernel G (a • c) := by
    intro a c hc
    rw [inMatrixKernel_iff, combPaths_smul, evalPathAlg_smul,
        (inMatrixKernel_iff G c).mp hc, smul_zero]
  have hV0 : ∀ idx, V idx 0 := fun idx =>
    ⟨hW0, by rw [combPaths_zero, pierceBlock_zero]⟩
  have hVadd : ∀ idx c1 c2, V idx c1 → V idx c2 → V idx (c1 + c2) := by
    intro idx c1 c2 ⟨h1, hp1⟩ ⟨h2, hp2⟩
    exact ⟨hWadd _ _ h1 h2, by rw [combPaths_add, pierceBlock_add, hp1, hp2]⟩
  have hVsmul : ∀ idx (a : k) c, V idx c → V idx (a • c) := by
    intro idx a c ⟨hc, hpc⟩
    exact ⟨hWsmul a _ hc, by rw [combPaths_smul, pierceBlock_smul, hpc]⟩
  have hVsub : ∀ idx c, V idx c → InMatrixKernel G c := fun _ _ h => h.1
  have hpair_inj : Function.Injective pairOf := by
    intro i1 i2 heq
    have h1 : i1.val / n = i2.val / n := congrArg (fun x => x.1.val) heq
    have h2 : i1.val % n = i2.val % n := congrArg (fun x => x.2.val) heq
    ext
    have e1 := Nat.div_add_mod i1.val n
    have e2 := Nat.div_add_mod i2.val n
    rw [← e1, ← e2, h1, h2]
  have hV_decomp : ∀ c, InMatrixKernel G c →
      ∃! f : Fin (n * n) → Fin N → k,
        (∀ idx, V idx (f idx)) ∧ c = ((List.finRange (n * n)).map f).sum := by
    intro c hc
    let fc : Fin (n * n) → Fin N → k := fun idx j =>
      pierceBlock (pairOf idx).1 (pairOf idx).2 (combPaths G.Q G.m c) ((pathsLt G.Q G.m).get j)
    have hfc_comb : ∀ idx, combPaths G.Q G.m (fc idx) =
        pierceBlock (pairOf idx).1 (pairOf idx).2 (combPaths G.Q G.m c) := fun idx =>
      combPaths_surj_truncated G.m
        (pierceBlock_inTruncated _ _ (combPaths_inTruncated G.m c))
    have hfc_V : ∀ idx, V idx (fc idx) := by
      intro idx
      refine ⟨?_, ?_⟩
      · rw [inMatrixKernel_iff, hfc_comb idx, evalPathAlg_pierceBlock,
            (inMatrixKernel_iff G c).mp hc, zero_mul, mul_zero]
      · rw [hfc_comb idx, pierceBlock_idemp]
    have hfc_sum : c = ((List.finRange (n * n)).map fc).sum := by
      apply combPaths_injective G.m
      rw [combPaths_list_sum, List.map_map]
      ext p
      rw [list_sum_eval_finsupp, List.map_map]
      have hcongr : ((List.finRange (n * n)).map
          ((fun g : PathAlgebra k G.Q => g p) ∘ combPaths G.Q G.m ∘ fc)) =
          ((List.finRange (n * n)).map fun idx =>
            if pairOf idx = (p.src, p.tgt) then combPaths G.Q G.m c p else 0) := by
        congr 1; funext idx
        simp only [Function.comp_def, hfc_comb idx, pierceBlock_apply]
        by_cases h : pairOf idx = (p.src, p.tgt)
        · have h1 : p.src = (pairOf idx).1 := (congrArg Prod.fst h).symm
          have h2 : p.tgt = (pairOf idx).2 := (congrArg Prod.snd h).symm
          rw [if_pos h, if_pos ⟨h1, h2⟩]
        · have hne : ¬ (p.src = (pairOf idx).1 ∧ p.tgt = (pairOf idx).2) := by
            rintro ⟨h1, h2⟩
            apply h; exact Prod.ext h1.symm h2.symm
          rw [if_neg h, if_neg hne]
      rw [hcongr]
      have hlt : p.src.val * n + p.tgt.val < n * n := by
        have h1 : p.src.val + 1 ≤ n := p.src.isLt
        have h2 : p.tgt.val < n := p.tgt.isLt
        calc p.src.val * n + p.tgt.val < p.src.val * n + n := Nat.add_lt_add_left h2 _
          _ = (p.src.val + 1) * n := by rw [Nat.succ_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n h1
      let idx0 : Fin (n * n) := ⟨p.src.val * n + p.tgt.val, hlt⟩
      have hidx0 : pairOf idx0 = (p.src, p.tgt) := by
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.tgt.isLt
        ext
        · dsimp [pairOf, idx0]
          rw [Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p.tgt.isLt, Nat.add_zero]
        · dsimp [pairOf, idx0]
          rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.tgt.isLt]
      have hcongr2 : ((List.finRange (n * n)).map fun idx =>
          if pairOf idx = (p.src, p.tgt) then combPaths G.Q G.m c p else 0) =
          ((List.finRange (n * n)).map fun idx =>
            if idx = idx0 then combPaths G.Q G.m c p else 0) := by
        congr 1; funext idx
        by_cases h : idx = idx0
        · subst h; rw [if_pos hidx0, if_pos rfl]
        · have hne : pairOf idx ≠ (p.src, p.tgt) := by
            rw [← hidx0]; intro heq; exact h (hpair_inj heq)
          rw [if_neg hne, if_neg h]
      rw [hcongr2, list_sum_finRange_single]
    refine ⟨fc, ⟨hfc_V, hfc_sum⟩, ?_⟩
    intro g ⟨hgV, hgsum⟩
    funext idx
    apply combPaths_injective G.m
    rw [hfc_comb idx, hgsum, combPaths_list_sum, pierceBlock_list_sum, List.map_map, List.map_map]
    have hcongr : ((List.finRange (n * n)).map
        ((pierceBlock (pairOf idx).1 (pairOf idx).2 ∘ combPaths G.Q G.m) ∘ g)) =
        ((List.finRange (n * n)).map fun idx' =>
          if idx' = idx then combPaths G.Q G.m (g idx') else 0) := by
      congr 1; funext idx'
      simp only [Function.comp_def]
      by_cases h : idx' = idx
      · subst h; rw [if_pos rfl, (hgV idx').2]
      · rw [if_neg h, ← (hgV idx').2]
        exact pierceBlock_orth (fun heq => h (hpair_inj heq.symm)) _
    rw [hcongr, list_sum_finRange_single]
  obtain ⟨s, b, hb_basis, hb_unif⟩ :=
    concat_direct_sum_basis (n * n) V (InMatrixKernel G) hW0 hWadd hV0 hVadd hVsmul hVsub hV_decomp
  have hsD : s + D = N := rank_nullity_evalMatrix G b hb_basis
  let B0 : Fin s → PathAlgebra k G.Q := fun t => combPaths G.Q G.m (b t)
  have hB0_props : ∀ t : Fin s,
      evalPathAlg G.e G.x (B0 t) = 0 ∧ InTruncated G.m (B0 t) ∧
      ∃ u w : Fin G.Q.numVerts, pierceBlock u w (B0 t) = B0 t := by
    intro t
    obtain ⟨idx, hidx⟩ := hb_unif t
    exact ⟨(inMatrixKernel_iff G (b t)).mp (hb_basis.1 t),
           combPaths_inTruncated G.m (b t),
           (pairOf idx).1, (pairOf idx).2, hidx.2⟩
  have hB0_basis_trunc : ∀ f : PathAlgebra k G.Q,
      evalPathAlg G.e G.x f = 0 → InTruncated G.m f →
      ∃! c : Fin s → k, f = ((List.finRange s).map fun t => c t • B0 t).sum := by
    intro f hf htr
    obtain ⟨v, hv_ker, hv_comb⟩ := hpart4.2.2 f hf htr
    obtain ⟨c, hcv, hc_uniq⟩ := hb_basis.2 v hv_ker
    have hcomb_lin : ∀ c' : Fin s → k,
        combPaths G.Q G.m (linComb b c') = ((List.finRange s).map fun t => c' t • B0 t).sum := by
      intro c'
      unfold linComb
      rw [combPaths_list_sum, List.map_map]
      apply list_sum_map_congr; intro t _; simp [B0, combPaths_smul]
    refine ⟨c, ?_, ?_⟩
    · dsimp only; rw [← hv_comb, hcv, hcomb_lin]
    · intro c' hc'
      apply hc_uniq c'
      apply combPaths_injective G.m
      rw [hv_comb, hcomb_lin, hc']
  have hB0_basis_all : ∀ f : PathAlgebra k G.Q, evalPathAlg G.e G.x f = 0 →
      ∃! cf : (Fin s → k) × PathAlgebra k G.Q,
        InArrowIdealPow G.m cf.2 ∧
        f = ((List.finRange s).map fun t => cf.1 t • B0 t).sum + cf.2 := by
    intro f hf
    obtain ⟨⟨f1, f2⟩, ⟨hf1_ker, hf1_tr, hf2_ge, hsum⟩, hfg_uniq⟩ := htrunc_uniq f hf
    obtain ⟨c, hc_eq, hc_uniq⟩ := hB0_basis_trunc f1 hf1_ker hf1_tr
    refine ⟨(c, f2), ⟨hf2_ge, by rw [← hc_eq, hsum]⟩, ?_⟩
    rintro ⟨c', g2⟩ ⟨hg2_ge, hgeq⟩
    let g1 := ((List.finRange s).map fun t => c' t • B0 t).sum
    have hg1_ker : evalPathAlg G.e G.x g1 = 0 := by
      rw [evalPathAlg_list_sum, List.map_map, ← list_sum_map_zero (List.finRange s)]
      apply list_sum_map_congr
      intro t _
      simp only [Function.comp_def, evalPathAlg_smul, (hB0_props t).1, smul_zero]
    have hg1_tr : InTruncated G.m g1 := by
      intro p hp
      rw [list_sum_eval_finsupp, List.map_map] at hp
      by_contra hge
      apply hp
      rw [← list_sum_map_zero (List.finRange s)]
      apply list_sum_map_congr
      intro t _
      simp only [Function.comp_def, Finsupp.smul_apply]
      have h0 : B0 t p = 0 := by by_contra hnz; exact hge ((hB0_props t).2.1 p hnz)
      simp [h0]
    have hpair_eq : (g1, g2) = (f1, f2) := hfg_uniq (g1, g2) ⟨hg1_ker, hg1_tr, hg2_ge, hgeq⟩
    have hg1_eq : f1 = g1 := (congrArg Prod.fst hpair_eq).symm
    have hg2_eq : g2 = f2 := congrArg Prod.snd hpair_eq
    have hc'_eq : c' = c := hc_uniq c' hg1_eq
    rw [hc'_eq, hg2_eq]
  let S : PathAlgebra k G.Q → Prop := fun g =>
    (∃ t : Fin s, g = B0 t) ∨
    (∃ p : QuiverPath G.Q, p ∈ pathsOfLength G.Q G.m ∧ g = Finsupp.single p 1)
  have hideal_gen : ∀ f : PathAlgebra k G.Q,
      evalPathAlg G.e G.x f = 0 ↔ InTwoSidedIdealGen S f := by
    intro f
    constructor
    · intro hf
      obtain ⟨⟨c, f2⟩, ⟨hf2_ge, hfeq⟩, _⟩ := hB0_basis_all f hf
      rw [hfeq]
      apply InTwoSidedIdealGen.add
      · have : ∀ L : List (Fin s), InTwoSidedIdealGen S (L.map fun t => c t • B0 t).sum := by
          intro L; induction L with
          | nil => exact InTwoSidedIdealGen.zero
          | cons t ts ih =>
            exact InTwoSidedIdealGen.add
              (InTwoSidedIdealGen.smul (c t) (InTwoSidedIdealGen.mem (Or.inl ⟨t, rfl⟩))) ih
        exact this (List.finRange s)
      · exact arrowIdealPow_m_in_twoSidedIdealGen S
          (fun p hp => Or.inr ⟨p, hp, rfl⟩) hf2_ge
    · intro hgen
      induction hgen with
      | mem hs =>
        rcases hs with ⟨t, rfl⟩ | ⟨p, hp, rfl⟩
        · exact (hB0_props t).1
        · apply arrowIdealPow_m_in_ker G
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            exact Nat.le_of_eq ((mem_pathsOfLength_iff G.Q G.m q).mp hp).symm
          · rw [Finsupp.single_eq_of_ne hqp] at hq
            exact absurd rfl hq
      | zero => exact evalPathAlg_zero G
      | add _ _ ih1 ih2 => rw [evalPathAlg_add, ih1, ih2, add_zero]
      | smul c _ ih => rw [evalPathAlg_smul, ih, smul_zero]
      | mul_left g _ ih => rw [evalPathAlg_mul, ih, mul_zero]
      | mul_right g _ ih => rw [evalPathAlg_mul, ih, zero_mul]
  exact ⟨hpart1, hpart2, hpart3, hpart4,
    ⟨s, B0, hsD, hB0_props, hB0_basis_trunc, hB0_basis_all, hideal_gen⟩⟩

end EvalHelpers

end OMA.S_mo_139418.Proof

theorem OMA.solution : type_of% @OMA.S_mo_139418.main :=
  fun G => OMA.S_mo_139418.Proof.main_proof G
