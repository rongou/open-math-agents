import OMAReductions.R_oeis_a372030_R1_H2_R1

-- Step oeis-a372030.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a372030.R1.H2.R1
-- Credit: @sn31122
-- H1 := ∀ p : ℕ, 3 ≤ p → p ≤ 7 → ∀ T : ℕ, ∃ n : ℕ, 0 < n ∧ T ≤ a n ∧ p ∣ a n

namespace OMA.Proof_oeis_a372030

open OMA.S_oeis_a372030

lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

lemma a_one : a 1 = 1 := by
  rw [a_eq_terms_getD (k := 0) (by omega) (by omega)]
  rfl

lemma list_mem_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

lemma choose_set_nonempty (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    ({m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m}).Nonempty := by
  refine ⟨L.foldr max 0 + 1, ?_⟩
  have h1 : 0 < L.foldr max 0 + 1 := by omega
  have h2 : L.foldr max 0 + 1 ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; omega
  have h3 : 0 < op (L.foldr max 0 + 1) (L.getD (n - 1) 0) := by
    unfold op; omega
  have h4 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; unfold op at this; omega
  have h5 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ≠ L.foldr max 0 + 1 := by
    unfold op; omega
  exact ⟨h1, h2, h3, h4, h5⟩

lemma choose_spec (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    let m := choose L n
    0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
    op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m :=
  Nat.sInf_mem (choose_set_nonempty L n hy)

lemma choose_min {L : List ℕ} {n v : ℕ} (hy : 0 < L.getD (n - 1) 0)
    (hv_pos : 0 < v) (hv_not : v ∉ L) (hv_lt : v < choose L n) :
    v + L.getD (n - 1) 0 ∈ L := by
  by_contra hnot
  have hmem : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m} := by
    refine ⟨hv_pos, hv_not, ?_, hnot, ?_⟩
    · unfold op; omega
    · unfold op; omega
  have hle : choose L n ≤ v := Nat.sInf_le hmem
  omega

lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      omega
    · simp [terms]
  | succ k ih =>
    rcases ih with ⟨hpos, hnodup⟩
    have hlen : k < (terms k).length := by rw [terms_length]; omega
    have hy : 0 < (terms k).getD k 0 := hpos _ (getD_mem_of_lt hlen)
    have hspec := choose_spec (terms k) (k + 1) (by simpa using hy)
    rcases hspec with ⟨hm_pos, hm_not, hop_pos, hop_not, hne⟩
    simp only [terms]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxR
      · exact hpos x hxL
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
        rcases hxR with rfl | rfl
        · exact hm_pos
        · simpa using hop_pos
    · rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true]
        exact ⟨fun h => hne (by simpa using h.symm), not_false⟩
      · intro x hxL y hyR heq
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyR
        rcases hyR with rfl | rfl
        · exact hm_not hxL
        · exact hop_not hxL

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [a_eq_terms_getD hn (by omega : n ≤ 2 * n + 1)]
  have hlen : n - 1 < (terms n).length := by rw [terms_length]; omega
  exact (terms_pos_nodup n).1 _ (getD_mem_of_lt hlen)

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  let k := max i j
  rw [a_eq_terms_getD hi' (by omega : i ≤ 2 * k + 1),
      a_eq_terms_getD hj' (by omega : j ≤ 2 * k + 1)] at hij
  have hil : i - 1 < (terms k).length := by rw [terms_length]; omega
  have hjl : j - 1 < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hij
  have heq : (⟨i - 1, hil⟩ : Fin (terms k).length) = ⟨j - 1, hjl⟩ :=
    (List.nodup_iff_injective_getElem.mp (terms_pos_nodup k).2) hij
  have hval : i - 1 = j - 1 := congrArg Fin.val heq
  omega

lemma a_even_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k) = choose (terms (k - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_terms_getD (k := m + 1) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) - 1 = (terms m).length := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma a_recurrence {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) = a (2 * k) + a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_even_eq_choose hk]
  rw [a_eq_terms_getD (n := 2 * (m + 1) + 1) (k := m + 1) (by omega) (by omega)]
  rw [a_eq_terms_getD (n := m + 1) (k := m) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) + 1 - 1 = (terms m).length + 1 := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [op]

lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ a j = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < 2 * k + 1 := by rw [← terms_length k]; exact hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_terms_getD (n := i + 1) (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨j, hj1, hj2, rfl⟩
    rw [a_eq_terms_getD hj1 hj2]
    exact getD_mem_of_lt (by rw [terms_length]; omega)

lemma eventually_large (B : ℕ) : ∃ K ≥ 1, ∀ n ≥ K, B ≤ a n := by
  have hfin : ({n : ℕ | 1 ≤ n ∧ a n < B}).Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iio B).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact fun i hi j hj => a_injOn hi.1 hj.1
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K + 1, by omega, fun n hn => ?_⟩
  by_contra! h
  have := hK (show n ∈ {n : ℕ | 1 ≤ n ∧ a n < B} from ⟨by omega, h⟩)
  omega

lemma greedy_alternative {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2*k)) :
    ∃ j, 1 ≤ j ∧ j < 2*k ∧ (a j = v ∨ a j = v + a k) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k-1, by omega⟩
  by_cases hmem : v ∈ terms u
  · obtain ⟨j,hj,hle,he⟩ := mem_terms_iff.mp hmem
    exact ⟨j,hj,by omega,Or.inl he⟩
  have hy := a_eq_terms_getD (n := u+1) (k := u) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hy
  rw [a_even_eq_choose hk, Nat.add_sub_cancel] at hlt
  have hx := choose_min (L := terms u) (n := u+1)
    (by rw [Nat.add_sub_cancel, ← hy]; exact a_pos hk) hv hmem hlt
  simp only [Nat.add_sub_cancel, ← hy] at hx
  obtain ⟨j,hj,hle,he⟩ := mem_terms_iff.mp hx
  exact ⟨j,hj,by omega,Or.inr he⟩

lemma blocked_before {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2*k))
    (hmiss : ∀ n, 1 ≤ n → a n ≠ v) :
    ∃ j, 1 ≤ j ∧ j < 2*k ∧ a j = v + a k := by
  obtain ⟨j,hj,hl,he⟩ := greedy_alternative hk hv hlt
  exact ⟨j,hj,hl,he.resolve_left (hmiss j hj)⟩

lemma omitted_blocks {v : ℕ} (hv : 1 ≤ v) (hmiss : ∀ n, 1 ≤ n → a n ≠ v) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ k : ℕ, K0 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ j < 2 * k ∧ a j = v + a k := by
  obtain ⟨K,hK,h⟩ := eventually_large (v+1)
  exact ⟨K,hK,fun k hk => blocked_before (by omega) hv (h _ (by omega)) hmiss⟩

/-- For any permanent omission, one of the two terms of each sufficiently
late pair has a predecessor at distance v strictly between indices k and 2k. -/
theorem predecessor_in_middle {v : ℕ} (hv : 1 ≤ v)
    (hmiss : ∀ n, 1 ≤ n → a n ≠ v) :
    ∃ K, ∀ k ≥ K, ∃ j, k < j ∧ j < 2*k ∧
      (a j + v = a (2*k) ∨ a j + v = a (2*k+1)) := by
  obtain ⟨D,hD,hblock⟩ := omitted_blocks hv hmiss
  let M := (terms D).foldr max 0
  obtain ⟨K,hK,hlarge⟩ := eventually_large (M+v+1)
  refine ⟨K,fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hb := hlarge (2*k) (by omega)
  obtain ⟨j,hj,hlt,he⟩ := greedy_alternative (k := k) (v := a (2*k)-v) hk1
    (by omega) (by omega)
  have hr := a_recurrence hk1
  have he' : a j + v = a (2*k) ∨ a j + v = a (2*k+1) := by
    rcases he with h | h <;> omega
  have hDj : D ≤ j := by
    by_contra! h
    have hm : a j ∈ terms D := mem_terms_iff.mpr ⟨j,hj,by omega,rfl⟩
    have hu : a j ≤ M := list_mem_le_foldr_max hm
    rcases he' with h | h <;> omega
  obtain ⟨i,hi,hi2,hie⟩ := hblock j hDj
  refine ⟨j,?_,hlt,he'⟩
  rcases he' with h | h
  · have heq : a i = a (2*k) := by omega
    have := a_injOn hi (show 1 ≤ 2*k by omega) heq
    omega
  · have heq : a i = a (2*k+1) := by omega
    have := a_injOn hi (show 1 ≤ 2*k+1 by omega) heq
    omega

/-- If large multiples are missing, every positive candidate up to the even
choice whose sum with the parent is such a multiple was already present. -/
lemma earlier_in_opposite_class {p T k x : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) (hk : 1 ≤ k)
    (hx : 1 ≤ x) (hle : x ≤ a (2*k)) (hT : T ≤ x + a k) (hd : p ∣ x + a k) :
    ∃ j, 1 ≤ j ∧ j < 2*k ∧ a j = x := by
  have absent : ∀ n, 1 ≤ n → a n ≠ x + a k := by
    intro n hn he
    exact hmiss n hn (he ▸ hT) (he ▸ hd)
  have hlt : x < a (2*k) := by
    have hr := a_recurrence hk
    have hn := absent (2*k+1) (by omega)
    omega
  obtain ⟨j,hj,hl,he⟩ := greedy_alternative hk hx hlt
  exact ⟨j,hj,hl,he.resolve_right (absent j hj)⟩

/-- Above the last represented multiple, each new sum lies less than one
modulus above an earlier value, in the residue class of its parent. -/
lemma earlier_in_parent_class {p T : ℕ} (hp : 0 < p)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∃ j, 1 ≤ j ∧ j < 2*k ∧ T ≤ a j ∧
      ¬ p ∣ a j ∧ a (2*k+1) = a j + a (2*k) % p := by
  obtain ⟨K,hK,hlarge⟩ := eventually_large (T + p)
  refine ⟨K,hK,fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  let b := a (2*k)
  have hb : T + p ≤ b := hlarge _ (by omega)
  have hrem : 0 < b % p := Nat.pos_of_ne_zero fun h =>
    hmiss _ (by omega) (by dsimp [b] at *; omega) (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt := Nat.mod_lt b hp
  have hdiv := Nat.mod_add_div b p
  let m := p * (b / p)
  have hmT : T ≤ m := by dsimp [m]; omega
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have hmb : m < b := by dsimp [m]; omega
  have hm : ∀ n, 1 ≤ n → a n ≠ m := by
    intro n hn he
    apply hmiss n hn (he ▸ hmT)
    exact he ▸ dvd_mul_right p _
  obtain ⟨j,hj,hlt,he⟩ := blocked_before hk1 hmpos hmb hm
  have hTj : T ≤ a j := by omega
  refine ⟨j,hj,hlt,hTj,hmiss j hj hTj,?_⟩
  rw [a_recurrence hk1]
  change b + a k = a j + b % p
  dsimp [m] at he
  omega

/-- If large multiples of p are omitted, a block of L late pairs can raise
the previous maximum by at most p*(h+2) whenever 2*h exceeds L.
Two different residue classes below a putative higher record would each
require h distinct new odd terms in this block. -/
theorem two_class_block_bound {p T K k B L h : ℕ} (hp : 0 < p) (hcount : L < 2*h)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n)
    (hlarge : ∀ i ≥ K, T+p*(L+2)+1 ≤ a i)
    (hprev : ∀ i ≥ K, ∃ j, 1 ≤ j ∧ j < 2*i ∧ T ≤ a j ∧ ¬ p ∣ a j ∧
      a (2*i+1) = a j + a (2*i) % p)
    (hK : 1 ≤ K) (hk : K ≤ k)
    (hB : ∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) :
    ∀ i, 1 ≤ i → i ≤ 2*(k+L)+1 → a i ≤ B+p*(h+2) := by
  have coarse (s : ℕ) : ∀ i, 1 ≤ i → i ≤ 2*(k+s)+1 → a i ≤ B+p*s := by
    induction s with
    | zero => simpa using hB
    | succ s ih =>
      intro i hi hbound
      rw [Nat.mul_succ]
      by_cases h : i ≤ 2*(k+s)+1
      · have := ih i hi h
        omega
      · let l := k+s+1
        have hcases : i = 2*l ∨ i = 2*l+1 := by dsimp [l]; omega
        obtain ⟨j,hj,hl,_,_,he⟩ := hprev l (by dsimp [l]; omega)
        have hjB := ih j hj (by dsimp [l] at hl; omega)
        have hr := a_recurrence (k := l) (by dsimp [l]; omega)
        have hrem := Nat.mod_lt (a (2*l)) hp
        rcases hcases with rfl | rfl <;> omega
  have hsize : p*(L+2) = p*L+2*p := by ring
  let S := (Finset.Ioc k (k+L)).image (fun l => a (2*l+1))
  have scard : S.card ≤ L := Finset.card_image_le.trans (by simp)
  have odd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ 2*(k+L)+1) (hx : B < a i) :
      ∃ l, k < l ∧ l ≤ k+L ∧ i = 2*l+1 := by
    have hl : 2*k+1 < i := by
      by_contra! he
      exact (Nat.not_lt_of_ge (hB i hi he)) hx
    let l := i/2
    have hw : k < l ∧ l ≤ k+L := by dsimp [l]; omega
    have hc := coarse L (2*l+1) (by omega) (by omega)
    have hd := hlarge l (by omega)
    have hr := a_recurrence (k := l) (by omega)
    refine ⟨l, hw.1, hw.2, ?_⟩
    have hcases : i = 2*l ∨ i = 2*l+1 := by dsimp [l]; omega
    rcases hcases with h | h
    · rw [h] at hx
      omega
    · exact h
  have stripe {l y : ℕ} (hl : k < l) (hle : l ≤ k+L)
      (hy : B < y) (hyr : y < a (2*l+1)) (hmod : y % p = a l % p) : y ∈ S := by
    have hbig := hlarge (2*l) (by omega)
    have hc := coarse L (2*l+1) (by omega) (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have hd : p ∣ y-a l := (Nat.modEq_iff_dvd' (by omega : a l ≤ y)).mp hmod.symm
    have hmy : ∀ n, 1 ≤ n → a n ≠ y-a l := by
      intro n hn he
      exact hmiss n hn (by omega) (he ▸ hd)
    obtain ⟨j,hj,hjl,he⟩ := blocked_before (k := l) (v := y-a l)
      (by omega) (by omega) (by omega) hmy
    have hjy : a j = y := by omega
    obtain ⟨u,hu,hu',heu⟩ := odd j hj (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_Ioc.mpr ⟨hu,hu'⟩,heu ▸ hjy⟩
  intro i hi hn
  by_contra! hbig
  obtain ⟨l,hl,hle,rfl⟩ := odd i hi hn (by omega)
  obtain ⟨j,hj,hjl,_,_,he⟩ := hprev l (by omega)
  have hr := a_recurrence (k := l) (by omega)
  have hrem := Nat.mod_lt (a (2*l)) hp
  have hwidth : p*(h+2) = p*h+2*p := by ring
  obtain ⟨u,hu,hue,hju⟩ := odd j hj (by omega) (by omega)
  have hur := a_recurrence (k := u) (by omega)
  have hdu := hmiss (2*u) (by omega) (by have := hlarge (2*u) (by omega); omega)
  rw [hju] at he
  have hjmod : a (2*u+1) % p = a l % p := by
    have ha := Nat.mod_add_div (a (2*l)) p
    have hx : a (2*u+1) = a l + p*(a (2*l)/p) := by omega
    simp [hx]
  have hne : a l % p ≠ a u % p := by
    intro heq
    have hEq : a u ≡ a (2*u+1) [MOD p] := (hjmod.trans heq).symm
    have hh := (Nat.modEq_iff_dvd' (by omega : a u ≤ a (2*u+1))).mp hEq
    rw [hur,Nat.add_sub_cancel] at hh
    exact hdu hh
  let base := p*(B/p+1)
  have hbase : B < base ∧ base ≤ B+p := by
    have := Nat.mod_add_div B p
    have := Nat.mod_lt B hp
    dsimp [base]; rw [Nat.mul_succ]; omega
  let label (x : ℕ × ℕ) := base+p*x.1+x.2
  let offsets : Finset ℕ := {a l % p, a u % p}
  let cells := (Finset.range h) ×ˢ offsets
  have residue (x : ℕ × ℕ) (hx : x.2 < p) : label x % p = x.2 := by
    simp [label,base,Nat.add_mod,Nat.mod_eq_of_lt hx]
  have offsets_lt {r : ℕ} (hr : r ∈ offsets) : r < p := by
    rcases Finset.mem_insert.mp hr with heq | hm
    · exact heq ▸ Nat.mod_lt _ hp
    · exact (Finset.mem_singleton.mp hm) ▸ Nat.mod_lt _ hp
  have maps : Set.MapsTo label (↑cells) (↑S) := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    have hxp := offsets_lt hx2
    have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Finset.mem_range.mp hx1))
    rw [Nat.mul_succ] at hm
    have hy : B < label x ∧ label x ≤ B+p+p*h := by dsimp [label]; omega
    have hres := residue x hxp
    rcases Finset.mem_insert.mp hx2 with hq | hq
    · exact stripe hl hle hy.1 (by omega) (hres.trans hq)
    · exact stripe hu hue hy.1 (by omega) (hres.trans (Finset.mem_singleton.mp hq))
  have hinj : Set.InjOn label (↑cells) := by
    intro x hx y hy heq
    have hx' := residue x (offsets_lt (Finset.mem_product.mp hx).2)
    have hy' := residue y (offsets_lt (Finset.mem_product.mp hy).2)
    have hs : x.2 = y.2 := hx'.symm.trans ((congrArg (· % p) heq).trans hy')
    have hm : p*x.1 = p*y.1 := by dsimp [label] at heq; omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp hm) hs
  have hbound := Finset.card_le_card_of_injOn label maps hinj
  have hoff : offsets.card = 2 := by simp [offsets,hne]
  rw [show cells.card = h*2 by simp [cells,hoff]] at hbound
  omega

/-- Uniform growth bound over late blocks under the missing-multiple hypothesis. -/
theorem omitted_multiples_block_growth {p T : ℕ} (hp : 0 < p)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) (L h : ℕ) (hcount : L < 2*h) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      ∀ i, 1 ≤ i → i ≤ 2*(k+L)+1 → a i ≤ B+p*(h+2) := by
  obtain ⟨J,hJ,hprev⟩ := earlier_in_parent_class hp hmiss
  obtain ⟨D,_,hlarge⟩ := eventually_large (T+p*(L+2)+1)
  let K := max D J
  have hK : 1 ≤ K := hJ.trans (le_max_right ..)
  refine ⟨K,hK,fun k hk B hB => ?_⟩
  exact two_class_block_bound hp hcount hmiss (fun i hi => hlarge i ((le_max_left ..).trans hi))
    (fun i hi => hprev i ((le_max_right ..).trans hi)) hK hk hB

set_option maxRecDepth 8192 in
private lemma small_modulus_envelope {p T : ℕ} (hp : 3 ≤ p ∧ p ≤ 6)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) :
    ∃ C, ∀ n, 100*a n ≤ 151*n+C := by
  obtain ⟨K,_,hblock⟩ := omitted_multiples_block_growth (by omega) hmiss 1000 501 (by decide)
  let B := (terms K).foldr max 0
  have bound (s : ℕ) : ∀ i, 1 ≤ i → i ≤ 2*(K+1000*s)+1 → a i ≤ B+3020*s := by
    induction s with
    | zero =>
      intro i hi hle
      have hm : a i ∈ terms K := mem_terms_iff.mpr ⟨i,hi,by omega,rfl⟩
      simpa using list_mem_le_foldr_max hm
    | succ s ih =>
      intro i hi hle
      have h := hblock (K+1000*s) (by omega) _ ih i hi (by omega)
      omega
  refine ⟨100*B+302100,fun n => ?_⟩
  by_cases hn : n=0
  · subst n
    have ha : a 0 = 1 := by rfl
    omega
  have h := bound (n/2000+1) n (by omega) (by omega)
  omega


/-- Clipping distinct natural numbers to the size of the sample still leaves
their sum at least as large as the sum of the first n natural numbers. -/
private lemma clipped_sum_lower {g : ℕ → ℕ} (hg : Function.Injective g) (n : ℕ) :
    n*n ≤ 2 * (∑ i ∈ Finset.range n, min (g i) n) + n := by
  have minsum (s : Finset ℕ) (h : s.card ≤ n) :
      s.card*s.card ≤ 2*(∑ x ∈ s, min x n) + s.card := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert x s hx ih =>
      have hn : x ∉ s := fun h => (Nat.lt_irrefl x) (hx x h)
      have hc : s.card ≤ x := by
        have hs : s ⊆ Finset.range x := fun y hy => Finset.mem_range.mpr (hx y hy)
        simpa using Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hn] at h ⊢
      rw [Finset.sum_insert hn]
      have hs : s.card ≤ n := by omega
      have hm := le_min hc hs
      have := ih hs
      nlinarith
  have hc : ((Finset.range n).image g).card = n := by
    simp [Finset.card_image_of_injective _ hg]
  simpa [hc,Finset.sum_image hg.injOn] using minsum ((Finset.range n).image g) hc.le

/-- The sum of the two entries at indices 2k and k cannot stay below the
entry at 2k+1 up to a constant if all entries grow below this linear bound. -/
private lemma envelope_obstruction {g : ℕ → ℕ} (hg : Function.Injective g) (D : ℕ)
    (hu : ∀ n, 50*g n ≤ 63*n+D)
    (hr : ∀ k, g (2*k)+g k ≤ g (2*k+1)+D) : False := by
  let E := 52*D+130
  let m := 10*E+1000
  let S (k : ℕ) := ∑ i ∈ Finset.range k, min (g i) (20*m)
  let P (k : ℕ) := ∑ i ∈ Finset.range k, g i
  -- In the last tenth of the sample, clipping the odd entries improves the bound.
  have upper (k : ℕ) : 50*(S (2*k) + P k) + 126*k + 130*m*(k-9*m)
      ≤ 126*(k*k) + E*k := by
    induction k with
    | zero => simp [S,P]
    | succ k ih =>
      have he : S (2*(k+1)) = S (2*k) + min (g (2*k)) (20*m) + min (g (2*k+1)) (20*m) := by
        dsimp [S]
        rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
      have he' : P (k+1) = P k + g k := Finset.sum_range_succ _ _
      rw [he,he']
      have hodd := hu (2*k+1)
      have hrec := hr k
      have heven := min_le_left (g (2*k)) (20*m)
      by_cases h : k < 9*m
      · have ho := min_le_left (g (2*k+1)) (20*m)
        have h0 : k-9*m=0 := by omega
        have h1 : k+1-9*m=0 := Nat.sub_eq_zero_of_le h
        rw [h0,mul_zero,add_zero] at ih
        rw [h1,mul_zero,add_zero]
        dsimp [E] at ih ⊢
        nlinarith only [ih,hodd,hrec,heven,ho]
      · have ho := min_le_right (g (2*k+1)) (20*m)
        have heq : k+1-9*m = (k-9*m)+1 := by omega
        rw [heq]
        have hk : 1130*m ≤ 126*k := by omega
        dsimp [E] at ih ⊢
        nlinarith only [ih,hodd,hrec,heven,ho,hk]
  have h1 : (20*m)*(20*m) ≤ 2*S (20*m)+20*m := clipped_sum_lower hg _
  have hle : (∑ i ∈ Finset.range (10*m), min (g i) (10*m)) ≤ P (10*m) :=
    Finset.sum_le_sum (fun i _ => min_le_left _ _)
  have h2 := clipped_sum_lower hg (10*m)
  have h3 := upper (10*m)
  rw [show 2*(10*m)=20*m by omega,show 10*m-9*m=m by omega] at h3
  have hf : 30*m*m ≤ 10*E*m := by nlinarith only [h1,h2,hle,h3]
  dsimp [m] at hf
  nlinarith

private lemma compressed_envelope_impossible {p T : ℕ} (hp : 3 ≤ p ∧ p ≤ 7)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n)
    (henv : ∃ C, ∀ n, 50*(a n - a n/p) ≤ 63*n+C) : False := by
  obtain ⟨C,hC⟩ := henv
  obtain ⟨N,hN,hT⟩ := eventually_large T
  obtain ⟨hp3,hp7⟩ := hp
  -- Compress the nonmultiples to consecutive ranks and reserve the first N ranks
  -- for the finite initial segment, where multiples may still occur.
  let f (n : ℕ) := a n - a n / p
  let g (n : ℕ) := if n < N then n else N+f n
  have hg : Function.Injective g := by
    intro i j he
    dsimp [g] at he
    split at he <;> split at he
    · exact he
    · omega
    · omega
    · have hi := hmiss i (by omega) (hT _ (by omega))
      have hj := hmiss j (by omega) (hT _ (by omega))
      apply a_injOn (by change 1 ≤ i; omega) (by change 1 ≤ j; omega)
      dsimp [f] at he; interval_cases p <;> omega
  have gu (n : ℕ) : g n ≤ f n+N := by dsimp [g]; split <;> omega
  have fu (n : ℕ) : f n ≤ g n+2*N+C := by
    have hc : 50*f n ≤ 63*n+C := hC n
    dsimp [g]; split <;> omega
  have step (k : ℕ) : f (2*k) + f k ≤ f (2*k+1) + 2 := by
    by_cases h : k = 0
    · subst k
      have h0 : a 0 = 1 := by rfl
      simp only [Nat.mul_zero,Nat.zero_add,f,h0,a_one]
      interval_cases p <;> decide
    · have := a_recurrence (k := k) (by omega)
      dsimp [f]; interval_cases p <;> omega
  apply envelope_obstruction hg (50*N+C+60)
  · intro n
    have := gu n
    have := hC n
    change 50*f n ≤ 63*n+C at this
    omega
  · intro k
    have := gu (2*k)
    have := gu k
    have := fu (2*k+1)
    have := step k
    omega

/-- Arbitrarily large multiples of each of 3, 4, 5 and 6 occur. -/
theorem multiples_three_to_six {p : ℕ} (hp : 3 ≤ p ∧ p ≤ 6) (T : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ p ∣ a n := by
  by_contra! hmiss
  obtain ⟨C,hC⟩ := small_modulus_envelope hp hmiss
  apply compressed_envelope_impossible (p := p) ⟨hp.1,by omega⟩ hmiss
  refine ⟨C+60,fun n => ?_⟩
  have := hC n
  obtain ⟨_,_⟩ := hp
  interval_cases p <;> omega

/-- For the multiples hypothesis of the upstream reduction, only moduli
from seven onward remain. -/
theorem multiples_of_ge_seven
    (h : ∀ p ≥ 7, ∀ T, ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ p ∣ a n) :
    ∀ p ≥ 3, ∀ T, ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ p ∣ a n := by
  intro p hp T
  by_cases hl : p ≤ 6
  · exact multiples_three_to_six ⟨hp,hl⟩ T
  · exact h p (by omega) T

theorem bijOn_of_coverage (h : ∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v) :
    type_of% @OMA.S_oeis_a372030.main := by
  exact ⟨fun _ hn => a_pos hn, a_injOn, fun v hv => h v hv⟩

private def sevenStripe (base r n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i => base+7*i+r)

private lemma sevenStripe_card (base r n : ℕ) : (sevenStripe base r n).card = n := by
  rw [sevenStripe,Finset.card_image_of_injective]
  · simp
  · intro i j h
    dsimp at h
    omega

private lemma sevenStripe_disjoint {base r s m n : ℕ} (hr : r < 7) (hs : s < 7)
    (hne : r ≠ s) : Disjoint (sevenStripe base r m) (sevenStripe base s n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
  omega

private lemma sevenStripe_count {base r s m n : ℕ} {S : Finset ℕ}
    (hr : r < 7) (hs : s < 7) (hrs : r ≠ s)
    (hx : sevenStripe base r m ⊆ S) (hy : sevenStripe base s n ⊆ S) :
    m+n ≤ S.card := by
  have hc := Finset.card_le_card (Finset.union_subset hx hy)
  rwa [Finset.card_union_of_disjoint (sevenStripe_disjoint hr hs hrs),
    sevenStripe_card,sevenStripe_card] at hc

private lemma sevenStripe_count_three {base r s u m n q : ℕ} {S : Finset ℕ}
    (hr : r < 7) (hs : s < 7) (hu : u < 7) (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u)
    (hx : sevenStripe base r m ⊆ S) (hy : sevenStripe base s n ⊆ S)
    (hz : sevenStripe base u q ⊆ S) : m+n+q ≤ S.card := by
  have hd : Disjoint (sevenStripe base r m ∪ sevenStripe base s n) (sevenStripe base u q) :=
    disjoint_sup_left.mpr ⟨sevenStripe_disjoint hr hu hru,sevenStripe_disjoint hs hu hsu⟩
  have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hx hy) hz)
  rwa [Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (sevenStripe_disjoint hr hs hrs),
    sevenStripe_card,sevenStripe_card,sevenStripe_card] at hc

/-- Four aligned parents cannot alternate between two residues if the common
ancestor has nonzero residue. -/
private lemma seven_four {t : ℕ} (ht : 1 ≤ t) (hn : ¬7 ∣ a t)
    (h₀ : a (4*t) % 7 = a (4*t+2) % 7)
    (h₁ : a (4*t+1) % 7 = a (4*t+3) % 7) : False := by
  have h := a_recurrence ht
  have h₀' := a_recurrence (k := 2*t) (by omega)
  have h₁' := a_recurrence (k := 2*t+1) (by omega)
  rw [show 2*(2*t)=4*t by omega] at h₀'
  rw [show 2*(2*t+1)=4*t+2 by omega] at h₁'
  rw [show 4*t+2+1=4*t+3 by omega] at h₁'
  change a (4*t+1) ≡ a (4*t+3) [MOD 7] at h₁
  rw [h₀',h₁'] at h₁
  have he := Nat.ModEq.add_left_cancel (show a (4*t) ≡ a (4*t+2) [MOD 7] from h₀) h₁
  exact hn ((Nat.modEq_iff_dvd' (by omega : a (2*t) ≤ a (2*t+1))).mp he |>
    fun hh => by rwa [h,Nat.add_sub_cancel_left] at hh)

/-- A short block begins above a prefix maximum B. All higher values are odd
children, and a high child needs every lower value of the parent residue
above B to have occurred as an earlier odd child of this block. -/
private lemma seven_block_setup {T : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 7 ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      (∀ i, 1 ≤ i → i ≤ 2*(k+100000)+1 → B < a i →
        ∃ l, k < l ∧ l ≤ k+100000 ∧ i = 2*l+1) ∧
      (∀ l, k < l → l ≤ k+100000 → ∀ y, B < y → y < a (2*l+1) →
        y%7 = a l%7 → ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y) ∧
      (∀ l, k < l → l ≤ k+100000 → a (2*l+1)%7 ≠ a l%7) ∧
      (∀ t, k < 4*t → ¬7 ∣ a t) := by
  obtain ⟨J,hJ,hbound⟩ := omitted_multiples_block_growth (p := 7) (by decide)
    hmiss 100000 50001 (by decide)
  obtain ⟨D,hD,hlarge⟩ := eventually_large (T+400000)
  refine ⟨J+4*D,by omega,?_⟩
  intro k hk B hB
  have coarse := hbound k (by omega) B hB
  have odd (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ 2*(k+100000)+1) (hx : B < a i) :
      ∃ l, k < l ∧ l ≤ k+100000 ∧ i = 2*l+1 := by
    have hl : 2*k+1 < i := by
      by_contra! h
      exact (Nat.not_lt_of_ge (hB i hi h)) hx
    let l := i/2
    have hcut : k < l ∧ l ≤ k+100000 := by dsimp [l]; omega
    refine ⟨l,hcut.1,hcut.2,?_⟩
    have hc := coarse (2*l+1) (by omega) (by omega)
    have hd := hlarge l (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have he : i=2*l ∨ i=2*l+1 := by dsimp [l]; omega
    rcases he with he | he
    · rw [he] at hx
      omega
    · exact he
  refine ⟨odd,?_,?_,?_⟩
  · intro l hl hle y hy hyr hres
    have hc := coarse (2*l+1) (by omega) (by omega)
    have hb := hlarge (2*l) (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have hm : ∀ n, 1 ≤ n → a n ≠ y-a l := by
      intro n hn he
      apply hmiss n hn (by omega)
      omega
    obtain ⟨i,hi,hil,he⟩ := blocked_before (k := l) (v := y-a l)
      (by omega) (by omega) (by omega) hm
    obtain ⟨j,hj,_,hij⟩ := odd i hi (by omega) (by omega)
    rw [hij] at he
    exact ⟨j,hj,by omega,by omega⟩
  · intro l hl _
    have hr := a_recurrence (k := l) (by omega)
    have hb := hmiss (2*l) (by omega) (by have := hlarge (2*l) (by omega); omega)
    omega
  · intro t ht
    apply hmiss t (by omega)
    have := hlarge t (by omega)
    omega

private noncomputable def sevenOdds (k l : ℕ) : Finset ℕ :=
  (Finset.Ioc k l).image (fun j => a (2*j+1))

private lemma sevenOdds_card (k l : ℕ) : (sevenOdds k l).card ≤ l-k :=
  Finset.card_image_le.trans (by simp)

private lemma seven_stripe_before {k B base l n : ℕ} (hbase : B < base)
    (hmod : base%7=0) (hhigh : base+7*n ≤ a (2*l+1))
    (hstripe : ∀ y, B < y → y < a (2*l+1) → y%7 = a l%7 →
      ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y) :
    sevenStripe base (a l%7) n ⊆ sevenOdds k l := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hil := Finset.mem_range.mp hi
  obtain ⟨j,hj,hjl,he⟩ := hstripe (base+7*i+a l%7) (by omega) (by omega) (by omega)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨hj,hjl.le⟩,he⟩

private lemma sevenOdds_mono {k l m : ℕ} (hl : l ≤ m) : sevenOdds k l ⊆ sevenOdds k m := by
  apply Finset.image_subset_image
  exact Finset.Ioc_subset_Ioc le_rfl hl

set_option maxHeartbeats 1500000 in
private lemma seven_high_stripes {k B base r s : ℕ}
    (hbase : B < base) (hmod : base%7=0) (hrs : r<s) (hs : s<7)
    (hR : sevenStripe base r 41850 ⊆ sevenOdds k (k+100000))
    (hS : sevenStripe base s 41850 ⊆ sevenOdds k (k+100000))
    (hstripe : ∀ l, k < l → l ≤ k+100000 → ∀ y, B < y → y < a (2*l+1) →
      y%7 = a l%7 → ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y)
    (hdiff : ∀ l, k < l → l ≤ k+100000 → a (2*l+1)%7 ≠ a l%7)
    (hnz : ∀ t, k < 4*t → ¬7 ∣ a t) : False := by
  classical
  -- The two full residue classes already occupy 83700 odd positions.
  -- A third parent class reaching layer 16301 would require 16301 more.
  have top (l : ℕ) (hl : k<l) (hle : l≤k+100000) (hy : base+7*16301 ≤ a (2*l+1)) :
      a l%7 = r ∨ a l%7 = s := by
    by_contra! h
    have hz := seven_stripe_before hbase hmod hy (hstripe l hl hle)
    have hc := sevenStripe_count_three (by omega) hs (Nat.mod_lt (a l) (by decide)) hrs.ne
      (Ne.symm h.1) (Ne.symm h.2) hR hS (hz.trans (sevenOdds_mono hle))
    have := sevenOdds_card k (k+100000)
    omega
  -- Above that layer the two required classes must be produced in
  -- increasing order, each by a parent in the opposite class.
  let y (i : ℕ) := base + 7*(16301+i/2) + (if i%2=0 then r else s)
  have ym (i : ℕ) (hi : i<51098) : y i ∈ sevenOdds k (k+100000) := by
    dsimp [y]
    split
    · exact hR (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩)
    · exact hS (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩)
  let f (i : ℕ) := if h : y i ∈ sevenOdds k (k+100000) then Nat.find (Finset.mem_image.mp h) else 0
  have spec (i : ℕ) (hi : i<51098) : k < f i ∧ f i ≤ k+100000 ∧ a (2*f i+1) = y i := by
    dsimp [f]
    rw [dif_pos (ym i hi)]
    obtain ⟨hm,he⟩ := Nat.find_spec (Finset.mem_image.mp (ym i hi))
    exact ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2,he⟩
  have res (i : ℕ) (hi : i<51098) : a (f i)%7 = if i%2=0 then s else r := by
    obtain ⟨hl,hle,he⟩ := spec i hi
    have htop := top (f i) hl hle (by rw [he]; dsimp [y]; omega)
    have hne := hdiff (f i) hl hle
    rw [he] at hne
    dsimp [y] at hne
    split <;> rename_i hh
    · simp only [if_pos hh] at hne
      omega
    · simp only [if_neg hh] at hne
      omega
  have inc (i : ℕ) (hi : i+1<51098) : f i < f (i+1) := by
    obtain ⟨hl,hle,he⟩ := spec (i+1) hi
    have hprev := spec i (by omega)
    have hres := res (i+1) hi
    have hy : y i < y (i+1) := by dsimp [y]; split <;> split <;> omega
    obtain ⟨j,hj,hjl,hval⟩ := hstripe (f (i+1)) hl hle (y i) (by dsimp [y]; omega)
      (he ▸ hy) (by rw [hres]; dsimp [y]; split <;> split <;> omega)
    have hh := a_injOn (x₁ := 2*j+1) (x₂ := 2*f i+1) (by change 1 ≤ _; omega)
      (by change 1 ≤ _; omega) (hval.trans hprev.2.2.symm)
    omega
  -- Before the third of these values, both lower portions are present.
  have low : 32602 ≤ f 2-k := by
    have h₀ := spec 0 (by decide)
    have h₁ := spec 1 (by decide)
    have z₀ := seven_stripe_before (n := 16301) hbase hmod
      (by rw [h₀.2.2]; dsimp [y]; omega) (hstripe (f 0) h₀.1 h₀.2.1)
    have z₁ := seven_stripe_before (n := 16301) hbase hmod
      (by rw [h₁.2.2]; dsimp [y]; omega) (hstripe (f 1) h₁.1 h₁.2.1)
    rw [res 0 (by decide)] at z₀
    rw [res 1 (by decide)] at z₁
    simp only [Nat.zero_mod,ite_true] at z₀
    have h01 : f 0 < f 1 := inc 0 (by decide)
    have h12 : f 1 < f 2 := inc 1 (by decide)
    have hsub₀ := z₀.trans (sevenOdds_mono (show f 0 ≤ f 2 by omega))
    have hsub₁ := z₁.trans (sevenOdds_mono (show f 1 ≤ f 2 by omega))
    exact (sevenStripe_count (r := r) (s := s) (by omega) hs hrs.ne hsub₁ hsub₀).trans (sevenOdds_card _ _)
  -- Four successive selected parents must cross an aligned group of four.
  have jump (i : ℕ) (hi : i+3<51098) : f i/4 < f (i+3)/4 := by
    have h₀ := inc i (by omega)
    have h₁ : f (i+1) < f (i+2) := inc (i+1) (by omega)
    have h₂ : f (i+2) < f (i+3) := inc (i+2) hi
    by_contra! h
    let t := f i/4
    have ft : f i=4*t := by dsimp [t]; omega
    have ft₁ : f (i+1)=4*t+1 := by dsimp [t] at *; omega
    have ft₂ : f (i+2)=4*t+2 := by dsimp [t] at *; omega
    have ft₃ : f (i+3)=4*t+3 := by dsimp [t] at *; omega
    have hki := (spec i (by omega)).1
    apply seven_four (t := t) (by omega) (hnz t (by omega))
    · rw [← ft₂,← ft,res i (by omega),res (i+2) (by omega)]
      split <;> split <;> first | rfl | omega
    · rw [← ft₁,← ft₃,res (i+1) (by omega),res (i+3) hi]
      split <;> split <;> first | rfl | omega
  have steps (j : ℕ) (hj : 2+3*j<51098) : f 2/4+j ≤ f (2+3*j)/4 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have hh := jump (2+3*j) (by omega)
      rw [show 2+3*(j+1)=(2+3*j)+3 by omega]
      omega
  have hc := steps 17030 (by decide)
  have hu := (spec (2+3*17030) (by decide)).2.1
  have hl := (spec 2 (by decide)).1
  omega

/-- Two full classes up to layer 41850 would require more than the
available 100000 odd indices once the order of parents is respected. -/
private lemma seven_block_growth {T : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 7 ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      ∀ i, 1 ≤ i → i ≤ 2*(k+100000)+1 → a i ≤ B+293000 := by
  obtain ⟨D,hD,hsetup⟩ := seven_block_setup hmiss
  obtain ⟨J,hJ,hprev⟩ := earlier_in_parent_class (p := 7) (by decide) hmiss
  refine ⟨D+J,by omega,?_⟩
  intro k hk B hB i hi hle
  obtain ⟨odd,stripe,diff,nz⟩ := hsetup k (by omega) B hB
  by_contra! hbig
  obtain ⟨l,hl,hlu,rfl⟩ := odd i hi hle (by omega)
  obtain ⟨j,hj,hjl,_,_,he⟩ := hprev l (by omega)
  obtain ⟨u,hu,huu,hju⟩ := odd j hj (by omega) (by omega)
  rw [hju] at he
  have hr := a_recurrence (k := l) (by omega)
  have heq : a (2*u+1) % 7 = a l % 7 := by omega
  have hne := diff u hu huu
  rw [heq] at hne
  let base := 7*(B/7+1)
  have hbase : B < base := by dsimp [base]; omega
  have hm : base % 7=0 := by dsimp [base]; omega
  have one (w : ℕ) (hw : k<w) (hwu : w≤k+100000) (hwv : base+7*41850 ≤ a (2*w+1)) :
      sevenStripe base (a w%7) 41850 ⊆ sevenOdds k (k+100000) :=
    (seven_stripe_before hbase hm hwv (stripe w hw hwu)).trans (sevenOdds_mono hwu)
  have h₁ := one l hl hlu (by dsimp [base]; omega)
  have h₂ := one u hu huu (by dsimp [base]; omega)
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact seven_high_stripes hbase hm hh (Nat.mod_lt _ (by decide)) h₁ h₂ stripe diff nz
  · exact seven_high_stripes hbase hm hh (Nat.mod_lt _ (by decide)) h₂ h₁ stripe diff nz

set_option maxRecDepth 8192 in
private lemma seven_envelope {T : ℕ} (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 7 ∣ a n) :
    ∃ C, ∀ n, 50*(a n - a n/7) ≤ 63*n+C := by
  obtain ⟨K,_,hblock⟩ := seven_block_growth hmiss
  let B := (terms K).foldr max 0
  have bound (s : ℕ) : ∀ i, 1 ≤ i → i ≤ 2*(K+100000*s)+1 → a i ≤ B+293000*s := by
    induction s with
    | zero =>
      intro i hi hle
      simpa using list_mem_le_foldr_max (mem_terms_iff.mpr ⟨i,hi,by omega,rfl⟩ :
        a i ∈ terms K)
    | succ s ih =>
      intro i hi hle
      rw [Nat.mul_succ,← Nat.add_assoc] at hle ⊢
      exact hblock (K+100000*s) (Nat.le_add_right ..) _ ih i hi hle
  refine ⟨50*B+14650100,fun n => ?_⟩
  by_cases hn : n=0
  · subst n
    have ha : a 0=1 := by rfl
    omega
  have hh := bound (n/200000+1) n (by omega) (by omega)
  omega

/-- Arbitrarily large multiples of seven occur. -/
theorem multiples_seven (T : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ 7 ∣ a n := by
  by_contra! hmiss
  exact compressed_envelope_impossible (p := 7) (by decide) hmiss (seven_envelope hmiss)

/-- Only moduli at least eight remain in the multiples hypothesis. -/
theorem multiples_of_ge_eight
    (h : ∀ p ≥ 8, ∀ T, ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ p ∣ a n) :
    ∀ p ≥ 3, ∀ T, ∃ n : ℕ, 1 ≤ n ∧ T ≤ a n ∧ p ∣ a n := by
  apply multiples_of_ge_seven
  intro p hp T
  rcases eq_or_lt_of_le hp with rfl | hh
  · exact multiples_seven T
  · exact h p hh T

end OMA.Proof_oeis_a372030

theorem OMA.solution : OMA.R_oeis_a372030_R1_H2_R1.H1 := by
  intro p hp3 hp7 T
  rcases (show p ≤ 6 ∨ p = 7 by omega) with h | rfl
  · obtain ⟨n, hn, hT, hd⟩ := OMA.Proof_oeis_a372030.multiples_three_to_six ⟨hp3, h⟩ T
    exact ⟨n, by omega, hT, hd⟩
  · obtain ⟨n, hn, hT, hd⟩ := OMA.Proof_oeis_a372030.multiples_seven T
    exact ⟨n, by omega, hT, hd⟩
