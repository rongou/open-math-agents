import OMAReductions.R_arxiv_2501_07319_R1_H2_R1

-- Step arxiv-2501.07319.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2501.07319.R1.H2.R1
-- Credit: @mrcoven94

open OMA.S_arxiv_2501_07319 MvPolynomial Finset

namespace EdgeShift

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {u v a f : Exponent n}
  {x y z w : Fin n} {K : Type} [Field K]

private noncomputable def pt (x : Fin n) : Exponent n := Finsupp.single x 1
private noncomputable def pair (x y : Fin n) := pt x + pt y

private lemma room : u + pt x ≤ a ↔ u ≤ a ∧ u x < a x := by
  refine ⟨fun h => ⟨le_self_add.trans h, ?_⟩, ?_⟩
  · have e := h x
    rw [Finsupp.add_apply, pt, Finsupp.single_eq_same] at e
    exact e
  · rintro ⟨h, hx⟩ i
    by_cases hi : x = i
    · subst i
      rw [Finsupp.add_apply, pt, Finsupp.single_eq_same]
      exact hx
    · simpa [pt, Finsupp.single_apply, hi] using h i

private lemma rooms (h : x ≠ y) :
    u + pair x y ≤ a ↔ u ≤ a ∧ u x < a x ∧ u y < a y := by
  rw [pair, ← add_assoc, room, room]
  simp [pt, h, and_assoc]

private lemma coord (h : ¬ u ≤ v) : ∃ i, v i < u i := by
  by_contra! hn
  exact h hn

private lemma deg_lt (h : u < v) : u.degree < v.degree := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h.le
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h
  rw [map_add]
  exact lt_add_of_pos_right _ (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd))

-- An exponent vector of a product of exactly k edges.
private def Pack (G : SimpleGraph (Fin n)) : ℕ → Exponent n → Prop
  | 0, u => u = 0
  | k + 1, u => ∃ v x y, Pack G k v ∧ G.Adj x y ∧ u = v + pair x y

private lemma Pack.step (hu : Pack G k u) (h : G.Adj x y) :
    Pack G (k+1) (u + pair x y) := ⟨u, x, y, hu, h, rfl⟩

private lemma Pack.deg (hu : Pack G k u) : u.degree = 2*k := by
  induction k generalizing u with
  | zero => simp [show u = 0 from hu]
  | succ k ih =>
    obtain ⟨v, x, y, hv, _, rfl⟩ := hu
    simp only [pair, pt, map_add, Finsupp.degree_single, ih hv]
    omega

private lemma Pack.eq (hu : Pack G k u) (hv : Pack G k v) (h : u ≤ v) : u = v := by
  by_contra hn
  exact (deg_lt (lt_of_le_of_ne h hn)).ne (hu.deg.trans hv.deg.symm)

private lemma Pack.peel (hu : Pack G (k+1) u) (hx : 0 < u x) :
    ∃ v y, Pack G k v ∧ G.Adj x y ∧ u = v + pair x y := by
  induction k generalizing u
  all_goals
    obtain ⟨b, i, j, hb, hij, rfl⟩ := hu
    by_cases hi : i = x
    · subst i
      exact ⟨b, j, hb, hij, rfl⟩
    by_cases hj : j = x
    · subst j
      exact ⟨b, i, hb, hij.symm, by rw [pair, pair, add_comm (pt i)]⟩
    have hp : 0 < b x := by simpa [pair, pt, Finsupp.single_apply, hi, hj] using hx
  · rw [show b = 0 from hb] at hp
    exact (lt_irrefl _ hp).elim
  · rename_i k ih
    obtain ⟨c, y, hc, hy, he⟩ := ih hb hp
    exact ⟨c + pair i j, y, hc.step hij, hy, by rw [he, add_right_comm]⟩

private def Fits (G : SimpleGraph (Fin n)) (k : ℕ) (a : Exponent n) :=
  ∃ u, Pack G k u ∧ u ≤ a

private def Free (G : SimpleGraph (Fin n)) (k : ℕ) (a d : Exponent n) :=
  ∃ u, Pack G k u ∧ u + d ≤ a

-- Exchange one unused vertex for one of two others. Remove the first
-- two edges of the alternating path and recurse on the remaining capacity.
private lemma exchange (hn : ¬ Fits G (k+1) a) (hx : Free G k a (pt x))
    (hzw : Free G k a (pair z w)) :
    Free G k a (pair x z) ∨ Free G k a (pair x w) := by
  induction k generalizing a x
  all_goals
    obtain ⟨u, hu, ha⟩ := hx
    obtain ⟨v, hv, hb⟩ := hzw
    by_cases h : v x < a x
    · have hz : v + pt z ≤ a := le_self_add.trans (show v + pt z + pt w ≤ a by
        rwa [add_assoc])
      have hw : v + pt w ≤ a := le_self_add.trans (show v + pt w + pt z ≤ a by
        rwa [add_assoc, add_comm (pt w)])
      by_cases he : x = z
      · by_cases he' : x = w
        · subst z w
          exact Or.inl ⟨v, hv, hb⟩
        exact Or.inr ⟨v, hv, (rooms he').mpr ⟨(room.mp hw).1, h, (room.mp hw).2⟩⟩
      exact Or.inl ⟨v, hv, (rooms he).mpr ⟨(room.mp hz).1, h, (room.mp hz).2⟩⟩
    have hux := (room.mp ha).2
    have hvx : 0 < v x := by omega
  · rw [show v = 0 from hv] at hvx
    exact (lt_irrefl _ hvx).elim
  · rename_i k ih
    obtain ⟨b, p, hb', hxp, rfl⟩ := hv.peel hvx
    have hpa : 0 < a p := by
      have hle := (le_self_add.trans hb : b + pair x p ≤ a)
      exact lt_of_le_of_lt (Nat.zero_le _) ((rooms hxp.ne).mp hle).2.2
    have hup : 0 < u p := by
      by_contra! hzero
      exact hn ⟨_, hu.step hxp, (rooms hxp.ne).mpr ⟨(room.mp ha).1, hux,
        lt_of_le_of_lt hzero hpa⟩⟩
    obtain ⟨c, q, hc, hpq, rfl⟩ := hu.peel hup
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp
      (le_add_self.trans (le_self_add.trans hb) : pair x p ≤ a)
    subst a
    have hd' : ¬ Fits G (k+1) d := by
      rintro ⟨t, ht, ht'⟩
      exact hn ⟨_, ht.step hxp, by rw [add_comm (pair x p)]; exact add_le_add_left ht' _⟩
    have hq : Free G k d (pt q) := by
      refine ⟨c, hc, (add_le_add_iff_left (pair x p)).mp ?_⟩
      simpa only [pair, add_assoc, add_comm, add_left_comm] using ha
    have hzw' : Free G k d (pair z w) := by
      refine ⟨b, hb', (add_le_add_iff_left (pair x p)).mp ?_⟩
      simpa only [add_assoc, add_comm, add_left_comm] using hb
    have lift : ∀ i, Free G k d (pair q i) → Free G (k+1) (pair x p + d) (pair x i) := by
      rintro i ⟨t, ht, ht'⟩
      refine ⟨_, ht.step hpq, ?_⟩
      simpa only [pair, add_assoc, add_comm, add_left_comm] using
        add_le_add_right ht' (pair x p)
    exact (ih hd' hq hzw').imp (lift z) (lift w)

private lemma stripPoint (hu : Pack G (k+1) u) (h : u + f ≤ a + pt x)
    (hn : ¬ Fits G (k+1) a) :
    ∃ y, G.Adj x y ∧ Free G k a (pt y + f) := by
  obtain ⟨i, hi⟩ := coord (show ¬ u ≤ a from fun e => hn ⟨u, hu, e⟩)
  have h' := (le_self_add.trans h : u ≤ a + pt x) i
  have hxi : x = i := by
    by_contra ne
    exact hi.not_ge (by simpa [pt, Finsupp.single_apply, ne] using h')
  subst i
  obtain ⟨v, y, hv, hy, rfl⟩ := hu.peel (lt_of_le_of_lt (Nat.zero_le _) hi)
  refine ⟨y, hy, v, hv, (add_le_add_iff_right (pt x)).mp ?_⟩
  simpa only [pair, add_assoc, add_comm, add_left_comm] using h

private lemma dropPoint (h : Fits G (k+1) (a + pt x)) : Fits G k a := by
  by_cases hn : Fits G (k+1) a
  · obtain ⟨_, ⟨v, i, j, hv, _, rfl⟩, e⟩ := hn
    exact ⟨v, hv, le_self_add.trans e⟩
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨_, _, v, hv, hle⟩ := stripPoint hu (x := x) (f := 0) (by rwa [add_zero]) hn
  exact ⟨v, hv, le_self_add.trans hle⟩

private lemma powerCancel (hg : G ≠ ⊥)
    (h : ∀ i j, G.Adj i j → Fits G (k+2) (a + pair i j)) : Fits G (k+1) a := by
  by_contra hn
  have neighbor : ∀ i j, G.Adj i j → ∃ t, G.Adj i t ∧ Free G k a (pt t) := by
    intro i j hij
    have e := h i j hij
    rw [pair, ← add_assoc] at e
    obtain ⟨u, hu, he⟩ := dropPoint e
    obtain ⟨t, ht, hf⟩ := stripPoint hu (x := i) (f := 0) (by rwa [add_zero]) hn
    exact ⟨t, ht, by simpa using hf⟩
  obtain ⟨i, j, hij⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hg
  obtain ⟨x, hix, hx⟩ := neighbor i j hij
  obtain ⟨y, hxy, hy⟩ := neighbor x i hix.symm
  obtain ⟨u, hu, he⟩ := h x y hxy
  rw [pair, ← add_assoc] at he
  obtain ⟨w, hyw, v, hv, hv'⟩ := stripPoint hu (x := y) (a := a + pt x) (f := 0)
    (by rwa [add_zero]) (fun e => hn (dropPoint e))
  rw [add_zero] at hv'
  obtain ⟨z, hxz, hzw⟩ := stripPoint hv hv' hn
  have forbid : ∀ p q, G.Adj p q → ¬ Free G k a (pair p q) := by
    rintro p q hpq ⟨t, ht, ht'⟩
    exact hn ⟨_, ht.step hpq, ht'⟩
  have hxw := (exchange hn hx hzw).resolve_left (forbid _ _ hxz)
  exact (exchange hn hy hxw).elim (forbid _ _ hxy.symm) (forbid _ _ hyw)

private def Two (G : SimpleGraph (Fin n)) (k : ℕ) (a : Exponent n) :=
  ∃ u v, Pack G k u ∧ Pack G k v ∧ u ≤ a ∧ v ≤ a ∧ u ≠ v

private lemma Two.mono (h : Two G k a) (e : a ≤ f) : Two G k f := by
  obtain ⟨u, v, hu, hv, h1, h2, ne⟩ := h
  exact ⟨u, v, hu, hv, h1.trans e, h2.trans e, ne⟩

-- Keep the edges which cannot be replaced using the unused variables f.
private def fixedEdges (G : SimpleGraph (Fin n)) (f : Exponent n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ ∀ p q, G.Adj p q → pair p q ≤ pair i j + f → pair p q = pair i j
  symm := by
    constructor
    rintro i j ⟨h, e⟩
    refine ⟨h.symm, ?_⟩
    rw [show pair j i = pair i j from add_comm _ _]
    exact e
  loopless := ⟨fun i h => h.1.ne rfl⟩

private lemma fixed_of_unique (hu : Pack G k u) (hn : ¬ Two G k (u + f)) :
    Pack (fixedEdges G f) k u := by
  induction k generalizing u with
  | zero => exact show u = 0 from hu
  | succ k ih =>
    obtain ⟨b, i, j, hb, hij, rfl⟩ := hu
    have h : ¬ Two G k (b + f) := by
      rintro ⟨s, t, hs, ht, es, et, ne⟩
      apply hn
      rw [add_right_comm]
      exact ⟨_, _, hs.step hij, ht.step hij, add_le_add_left es _,
        add_le_add_left et _, fun e => ne (add_right_cancel e)⟩
    refine (ih hb h).step ⟨hij, ?_⟩
    intro p q hpq e
    by_contra ne
    exact hn ⟨_, _, hb.step hpq, hb.step hij, by rw [add_assoc]; exact add_le_add_right e _,
      le_self_add, fun he => ne (add_left_cancel he)⟩

private lemma unique_of_fixed (hu : Pack (fixedEdges G f) k u) (hv : Pack G k v)
    (hle : v ≤ u + f) : v = u := by
  induction k generalizing u v with
  | zero => exact (show v = 0 from hv).trans (show u = 0 from hu).symm
  | succ k ih =>
    by_cases h : v ≤ u
    · by_contra ne
      exact (deg_lt (lt_of_le_of_ne h ne)).ne (hv.deg.trans hu.deg.symm)
    obtain ⟨p, hp⟩ := coord h
    have hfp : 0 < f p := by
      have e := hle p
      rw [Finsupp.add_apply] at e
      omega
    obtain ⟨t, q, ht, hpq, rfl⟩ := hv.peel (lt_of_le_of_lt (Nat.zero_le _) hp)
    have hq : 0 < u q ∨ 0 < f q := by
      have e := ((rooms hpq.ne).mp hle).2.2
      rw [Finsupp.add_apply] at e
      omega
    have common : ∃ b, Pack (fixedEdges G f) k b ∧ u = b + pair p q := by
      have ex : ∃ b i j, Pack (fixedEdges G f) k b ∧ (fixedEdges G f).Adj i j ∧
          u = b + pair i j ∧ 0 < (pair i j + f) q := by
        rcases hq with hq | hq
        · obtain ⟨b, j, hb, hj, he⟩ := hu.peel hq
          exact ⟨b, q, j, hb, hj, he, by simp [pair, pt]⟩
        · obtain ⟨b, i, j, hb, hij, he⟩ := hu
          exact ⟨b, i, j, hb, hij, he, by rw [Finsupp.add_apply]; omega⟩
      obtain ⟨b, i, j, hb, hij, he, hpos⟩ := ex
      have e : pair p q ≤ pair i j + f := by
        rw [← zero_add (pair p q), rooms hpq.ne]
        exact ⟨zero_le, by rw [Finsupp.add_apply, Finsupp.zero_apply]; omega, hpos⟩
      exact ⟨b, hb, by rw [hij.2 p q hpq e, he]⟩
    obtain ⟨b, hb, rfl⟩ := common
    rw [add_right_comm, add_le_add_iff_right] at hle
    rw [ih hb ht hle]

private lemma twoCancel (hg : G ≠ ⊥) (hk : 1 ≤ k) :
    Two G k a ↔ ∀ i j, G.Adj i j → Two G (k+1) (a + pair i j) := by
  constructor
  · rintro ⟨u, v, hu, hv, eu, ev, ne⟩ i j hij
    exact ⟨_, _, hu.step hij, hv.step hij, add_le_add_left eu _, add_le_add_left ev _,
      fun e => ne (add_right_cancel e)⟩
  · intro h
    obtain _ | k := k
    · omega
    have hf : Fits G (k+1) a := by
      apply powerCancel hg
      intro i j hij
      obtain ⟨u, _, hu, _, he, _⟩ := h i j hij
      exact ⟨u, hu, he⟩
    obtain ⟨u, hu, e⟩ := hf
    obtain ⟨f, rfl⟩ := le_iff_exists_add.mp e
    by_contra hn
    have hfix := fixed_of_unique hu hn
    have copy := hfix
    obtain ⟨_, i, j, _, hij, _⟩ := copy
    have full := hfix.step hij
    obtain ⟨s, t, hs, ht, es, et, ne⟩ := h i j hij.1
    rw [add_right_comm] at es et
    exact ne ((unique_of_fixed full hs es).trans (unique_of_fixed full ht et).symm)

private noncomputable def monoK (K : Type) [Field K] (a : Exponent n) :=
  monomial a (1 : K)

private lemma mono_mul (K : Type) [Field K] (u v : Exponent n) :
    monoK K u * monoK K v = monoK K (u + v) := by
  rw [monoK, monoK, monomial_mul, mul_one, monoK]

private lemma power_span (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    edgeIdeal K G ^ k = Ideal.span (monoK K '' {u | Pack G k u}) := by
  induction k with
  | zero =>
    rw [pow_zero, show {u | Pack G 0 u} = {0} from rfl, Set.image_singleton]
    simp [monoK]
  | succ k ih =>
    rw [pow_succ, ih, edgeIdeal, Ideal.span_mul_span']
    congr 1
    ext p
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨i, j, hij, rfl⟩, rfl⟩
      refine ⟨_, Pack.step hu hij, ?_⟩
      simp [monoK, pair, pt, X, monomial_mul]
    · rintro ⟨_, ⟨u, i, j, hu, hij, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨i, j, hij, rfl⟩, by simp [monoK, pair, pt, X, monomial_mul]⟩

private lemma power_mem : monoK K a ∈ edgeIdeal K G ^ k ↔ Fits G k a := by
  classical
  rw [power_span]
  unfold monoK
  rw [mem_ideal_span_monomial_image]
  simp [support_monomial, Fits]

private lemma vertex :
    KoszulFace (edgeIdeal K G ^ k) a {x} ↔ Free G k a (pt x) := by
  simp only [KoszulFace, mem_singleton, forall_eq, sum_singleton]
  change 0 < a x ∧ monoK K (a - pt x) ∈ _ ↔ _
  rw [power_mem]
  constructor
  · rintro ⟨h, u, hu, he⟩
    exact ⟨u, hu, (le_tsub_iff_right (Finsupp.single_le_iff.mpr h)).mp he⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (room.mp he).2, u, hu,
      (le_tsub_iff_right (le_add_self.trans he)).mpr he⟩

private lemma segment (h : x ≠ y) :
    KoszulFace (edgeIdeal K G ^ k) a {x, y} ↔ Free G k a (pair x y) := by
  simp only [KoszulFace, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    sum_insert (notMem_singleton.mpr h), sum_singleton]
  change (0 < a x ∧ 0 < a y) ∧ monoK K (a - pair x y) ∈ _ ↔ _
  rw [power_mem]
  constructor
  · rintro ⟨⟨hx, hy⟩, u, hu, he⟩
    have e : pair x y ≤ a := by
      rw [← zero_add (pair x y), rooms h]
      exact ⟨zero_le, hx, hy⟩
    exact ⟨u, hu, (le_tsub_iff_right e).mp he⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨_, hx, hy⟩ := (rooms h).mp he
    exact ⟨⟨lt_of_le_of_lt (Nat.zero_le _) hx, lt_of_le_of_lt (Nat.zero_le _) hy⟩,
      u, hu, (le_tsub_iff_right (le_add_self.trans he)).mpr he⟩

variable {J : Ideal (MvPolynomial (Fin n) K)} {c : Support n → K}

private lemma boundary_off {d : ℕ} (hc : IsKoszulChain J a (d+1) c)
    {s : Support n} (h : s.card ≠ d) : boundary c s = 0 := by
  apply sum_eq_zero
  intro i hi
  have hz : c (insert i s) = 0 := by
    by_contra he
    have e := (hc _ he).1
    rw [card_insert_of_notMem (mem_filter.mp hi).2] at e
    exact h (Nat.succ.inj e)
  rw [hz, mul_zero]

private lemma at_empty (c : Support n → K) :
    boundary c ∅ = ∑ i, c {i} := by simp [boundary]

private def flow (c : Support n → K) (i j : Fin n) :=
  if i < j then -c {j, i} else if j < i then c {j, i} else 0

private lemma at_vertex (c : Support n → K) (i : Fin n) :
    boundary c {i} = ∑ j, flow c i j := by
  rw [boundary, sum_filter]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [flow, filter_singleton, h, h.ne.symm]
  · subst j
    simp [flow]
  · simp [flow, filter_singleton, h, h.ne, h.not_gt]

private lemma flow_zero (c : Support n → K) (s : Finset (Fin n)) :
    ∑ i ∈ s, ∑ j ∈ s, flow c i j = 0 := by
  rw [← sum_product']
  apply sum_involution (fun p _ => Prod.swap p)
  · rintro ⟨i, j⟩ _
    rcases lt_trichotomy i j with h | h | h
    · simp [flow, h, h.not_gt, pair_comm]
    · subst j
      simp [flow]
    · simp [flow, h, h.not_gt, pair_comm]
  · rintro ⟨i, j⟩ _ he eq
    have e : i = j := congrArg Prod.snd eq
    subst j
    simp [flow] at he
  · rintro ⟨i, j⟩ h
    exact mem_product.mpr (mem_product.mp h).symm
  · intros
    rfl

private def cone (r : Fin n) (c : Support n → K) (s : Support n) :=
  if r ∈ s then
    if ∃ i ∈ s, i < r then -c (s.erase r) else c (s.erase r)
  else 0

private lemma cone_at (r i : Fin n) (h : i ≠ r) (c : Support n → K) :
    boundary (cone r c) {i} = c {i} := by
  rw [at_vertex, sum_eq_single r]
  · rcases lt_or_gt_of_ne h with e | e
    · simp [flow, cone, e, h.symm]
    · simp [flow, cone, e, e.not_gt, h.symm]
  · intro j _ hj
    simp [flow, cone, h.symm, hj.symm]
  · simp

private lemma cone_chain (hc : IsKoszulChain J a 1 c) (r : Fin n)
    (he : ∀ i, r ≠ i → c {i} ≠ 0 → KoszulFace J a {r, i}) :
    IsKoszulChain J a 2 (cone r c) := by
  intro s hs
  have hr : r ∈ s := by
    by_contra h
    simp [cone, h] at hs
  have hn : c (s.erase r) ≠ 0 := by
    intro h
    simp [cone, h] at hs
  obtain ⟨i, hi⟩ := card_eq_one.mp (hc _ hn).1
  have ne : r ≠ i := by
    have t := notMem_erase r s
    rwa [hi, mem_singleton] at t
  have eq : s = {r, i} := by rw [← hi, insert_erase hr]
  rw [hi] at hn
  rw [eq]
  exact ⟨by simp [ne], he i ne hn⟩

private lemma cone_boundary (hc : IsKoszulChain J a 1 c) (hz : boundary c ∅ = 0)
    {r : Fin n} (hw : IsKoszulChain J a 2 (cone r c)) :
    ∀ s, boundary (cone r c) s = c s := by
  intro s
  by_cases h : s.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    by_cases e : i = r
    · subst i
      have he : ∑ j, (boundary (cone r c) {j} - c {j}) = 0 := by
        rw [sum_sub_distrib, ← at_empty c, hz, sub_zero]
        simp_rw [at_vertex]
        exact flow_zero _ _
      rw [sum_eq_single r (fun j _ hj => sub_eq_zero.mpr (cone_at r j hj c))
        (by simp)] at he
      exact sub_eq_zero.mp he
    exact cone_at r i e c
  rw [boundary_off hw h]
  symm
  by_contra hn
  exact h (hc _ hn).1

-- If at most one product divides a, all supported vertices share a cone.
private lemma hom_two (h : HasKoszulHomology (edgeIdeal K G ^ k) a 1) : Two G k a := by
  obtain ⟨c, hc, hz, hn⟩ := h
  by_contra ht
  apply hn
  by_cases hex : ∃ r, c {r} ≠ 0
  · obtain ⟨r, hr⟩ := hex
    obtain ⟨u, hu, he⟩ := vertex.mp (hc _ hr).2
    have hw : IsKoszulChain (edgeIdeal K G ^ k) a 2 (cone r c) := by
      apply cone_chain hc
      intro i hi hci
      obtain ⟨v, hv, he'⟩ := vertex.mp (hc _ hci).2
      obtain ⟨eu, er⟩ := room.mp he
      obtain ⟨ev, ei⟩ := room.mp he'
      have huv : u = v := by
        by_contra ne
        exact ht ⟨_, _, hu, hv, eu, ev, ne⟩
      subst v
      exact (segment hi).mpr ⟨_, hu, (rooms hi).mpr ⟨eu, er, ei⟩⟩
    exact ⟨_, hw, cone_boundary hc (hz ∅) hw⟩
  refine ⟨fun _ => 0, by simp [IsKoszulChain], fun s => ?_⟩
  have hs : c s = 0 := by
    by_contra ne
    obtain ⟨i, rfl⟩ := card_eq_one.mp (hc _ ne).1
    exact hex ⟨i, ne⟩
  simp [boundary, hs]

private lemma separated (s : Finset (Fin n)) (hx : KoszulFace J a {x})
    (hy : KoszulFace J a {y}) (ex : x ∈ s) (ey : y ∉ s)
    (sep : ∀ i ∈ s, ∀ j ∉ s, ¬ KoszulFace J a {j, i}) : HasKoszulHomology J a 1 := by
  let d : Support n → K := fun t =>
    (if t = {x} then 1 else 0) - (if t = {y} then 1 else 0)
  have hd : IsKoszulChain J a 1 d := by
    intro t ht
    by_cases h : t = {x}
    · subst t
      exact ⟨card_singleton _, hx⟩
    by_cases e : t = {y}
    · subst t
      exact ⟨card_singleton _, hy⟩
    simp [d, h, e] at ht
  refine ⟨d, hd, ?_, ?_⟩
  · intro t
    by_cases h : t.card = 0
    · rw [card_eq_zero.mp h, at_empty]
      simp [d, sum_sub_distrib]
    exact boundary_off hd h
  · rintro ⟨b, hb, he⟩
    have zero : ∑ i ∈ s, d {i} = 0 := by
      refine Eq.trans ?_ (flow_zero b s)
      apply sum_congr rfl
      intro i hi
      rw [← he, at_vertex]
      symm
      apply sum_subset (subset_univ s)
      intro j _ hj
      have hz : b {j, i} = 0 := by
        by_contra h
        exact sep i hi j hj (hb _ h).2
      simp [flow, hz]
    simp [d, sum_sub_distrib, ex, ey] at zero

private lemma minimal_two (h : Two G k a) :
    ∃ b ≤ a, Two G k b ∧ ∀ t < b, ¬ Two G k t := by
  classical
  have ex : ∃ m : ℕ, ∃ b ≤ a, Two G k b ∧ b.degree = m :=
    ⟨_, a, le_rfl, h, rfl⟩
  obtain ⟨b, he, ht, hd⟩ := Nat.find_spec ex
  refine ⟨b, he, ht, fun t htb h' => ?_⟩
  have e := Nat.find_min' ex (show ∃ b ≤ a, Two G k b ∧ b.degree = t.degree from
    ⟨t, htb.le.trans he, h', rfl⟩)
  exact (deg_lt htb).not_ge (hd.le.trans e)

-- In a minimal multidegree with two products, a vertex determines
-- its dividing product uniquely, so no segment can join the two sides.
private lemma minimal_hom (K : Type) [Field K] (h : Two G k a)
    (hm : ∀ t < a, ¬ Two G k t) : HasKoszulHomology (edgeIdeal K G ^ k) a 1 := by
  have unique : ∀ {p q : Exponent n} {i : Fin n}, Pack G k p → Pack G k q →
      p + pt i ≤ a → q + pt i ≤ a → p = q := by
    intro p q i hp hq ep eq
    have e : p ⊔ q < a := by
      refine lt_of_le_of_ne (sup_le (room.mp ep).1 (room.mp eq).1) ?_
      intro he
      have el := congrArg (fun b : Exponent n => b i) he
      change (p ⊔ q) i = a i at el
      rw [Finsupp.sup_apply] at el
      exact (sup_lt_iff.mpr ⟨(room.mp ep).2, (room.mp eq).2⟩).ne el
    by_contra ne
    exact hm _ e ⟨_, _, hp, hq, le_sup_left, le_sup_right, ne⟩
  obtain ⟨u, v, hu, hv, eu, ev, ne⟩ := h
  obtain ⟨i, hi⟩ := coord (show ¬ v ≤ u from fun e => ne (hv.eq hu e).symm)
  obtain ⟨j, hj⟩ := coord (show ¬ u ≤ v from fun e => ne (hu.eq hv e))
  have ei : u + pt i ≤ a := room.mpr ⟨eu, hi.trans_le (ev i)⟩
  have ej : v + pt j ≤ a := room.mpr ⟨ev, hj.trans_le (eu j)⟩
  let s := univ.filter fun r => u r < a r
  refine separated s (vertex.mpr ⟨_, hu, ei⟩) (vertex.mpr ⟨_, hv, ej⟩)
    (mem_filter.mpr ⟨mem_univ i, (room.mp ei).2⟩) ?_ ?_
  · intro h
    exact ne (unique hu hv (room.mpr ⟨eu, (mem_filter.mp h).2⟩) ej)
  intro r hr t ht hrt
  have hne : t ≠ r := by rintro rfl; exact ht hr
  obtain ⟨b, hb, eb⟩ := (segment hne).mp hrt
  obtain ⟨e, et, er⟩ := (rooms hne).mp eb
  have he := unique hu hb (i := r) (room.mpr ⟨eu, (mem_filter.mp hr).2⟩) (room.mpr ⟨e, er⟩)
  subst b
  exact ht (mem_filter.mpr ⟨mem_univ t, et⟩)

private lemma shift_mem (p : MvPolynomial (Fin n) K) :
    p ∈ shiftIdeal (edgeIdeal K G ^ k) 1 ↔ ∀ a ∈ p.support, Two G k a := by
  have span : shiftIdeal (edgeIdeal K G ^ k) 1 =
      Ideal.span ((fun s => monomial s (1 : K)) ''
        {a | HasKoszulHomology (edgeIdeal K G ^ k) a 1}) := by
    unfold shiftIdeal
    congr 1
    ext b
    exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩
  rw [span, mem_ideal_span_monomial_image]
  constructor
  · intro h a ha
    obtain ⟨b, hb, e⟩ := h a ha
    exact (hom_two hb).mono e
  · intro h a ha
    obtain ⟨b, e, hb, hm⟩ := minimal_two (h a ha)
    exact ⟨b, minimal_hom K hb hm, e⟩

private lemma shiftCancel (hg : G ≠ ⊥) (hk : 1 ≤ k) (p : MvPolynomial (Fin n) K) :
    p ∈ shiftIdeal (edgeIdeal K G ^ k) 1 ↔
      ∀ i j, G.Adj i j → p * monoK K (pair i j) ∈ shiftIdeal (edgeIdeal K G ^ (k+1)) 1 := by
  rw [shift_mem]
  constructor
  · intro h i j hij
    rw [shift_mem]
    intro a ha
    rw [mem_support_iff, monoK, coeff_mul_monomial'] at ha
    split at ha
    next he =>
      have e := (twoCancel hg hk).mp
        (h (a - pair i j) (mem_support_iff.mpr (by simpa using ha))) i j hij
      rwa [tsub_add_cancel_of_le he] at e
    next => exact (ha rfl).elim
  · intro h a ha
    apply (twoCancel hg hk).mpr
    intro i j hij
    apply (shift_mem _).mp (h i j hij)
    rw [mem_support_iff, monoK, coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp ha

section Primes

variable {R : Type} [CommRing R] [IsNoetherianRing R] {I L P : Ideal R}

private lemma assoc_iff :
    P ∈ associatedPrimes R (R ⧸ I) ↔ P.IsPrime ∧ ∃ b : R, ∀ r : R, r ∈ P ↔ r * b ∈ I := by
  change IsAssociatedPrime P (R ⧸ I) ↔ _
  rw [isAssociatedPrime_iff]
  have test (r b : R) :
      r ∈ (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I b} ↔ r * b ∈ I := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨b, e⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨f, fun r => by rw [e, test]⟩
  · rintro ⟨b, e⟩
    refine ⟨Ideal.Quotient.mk I b, ?_⟩
    ext r
    exact (e r).trans (test r b).symm

-- A prime which is a finite intersection of annihilators equals one of them.
private lemma transfer {ι : Type} [Fintype ι] (m : ι → R)
    (h : ∀ p : R, p ∈ I ↔ ∀ i, p * m i ∈ L) :
    associatedPrimes R (R ⧸ I) ⊆ associatedPrimes R (R ⧸ L) := by
  classical
  intro P hp
  obtain ⟨hP, b, hb⟩ := assoc_iff.mp hp
  refine assoc_iff.mpr ⟨hP, ?_⟩
  have he (r : R) : r ∈ P ↔ ∀ i, r * (b * m i) ∈ L := by
    rw [hb, h]
    simp only [mul_assoc]
  suffices ex : ∃ i, ∀ r : R, r * (b * m i) ∈ L → r ∈ P by
    obtain ⟨i, hi⟩ := ex
    exact ⟨_, fun r => ⟨fun hr => (he r).mp hr i, hi r⟩⟩
  by_contra! hn
  choose g hg hnot using hn
  have hprod : ∏ i, g i ∈ P := by
    apply (he _).mpr
    intro i
    rw [← prod_erase_mul _ g (mem_univ i), mul_assoc]
    exact L.mul_mem_left _ (hg i)
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  exact hnot i hi

end Primes

end EdgeShift

open EdgeShift

theorem OMA.solution : OMA.R_arxiv_2501_07319_R1_H2_R1.H2 := by
  classical
  intro n K inst G k hg hk
  let E := {e : Fin n × Fin n // G.Adj e.1 e.2}
  apply transfer (fun e : E => monoK K (pair e.val.1 e.val.2))
  intro p
  rw [shiftCancel hg hk]
  exact ⟨fun h e => h _ _ e.property, fun h i j hij => h ⟨(i, j), hij⟩⟩
