import OMAStatements.S_oeis_a288530

open OMA.S_oeis_a288530 Finset
namespace OMA.A288530Aux

def base (n : ℕ) := n * (n + 1) / 2
def idx (n k : ℕ) := base n + (n - k)

lemma base_succ (n : ℕ) : base (n + 1) = base n + (n + 1) := by
  unfold base
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
  omega

lemma base_mono : StrictMono base := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [base_succ]
  omega

lemma pos_idx (n k : ℕ) (hk : k ≤ n) : pos (idx n k) = (n,k) := by
  have hrow (r : ℕ) (hr : pos (base r) = (r,r)) : ∀ d ≤ r, pos (base r + d) = (r,r-d) := by
    intro d
    induction d with
    | zero => simpa using hr
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, pos, ih (by omega)]
      simp only [if_pos (show 0 < r-d by omega)]
      congr 1
  have hstart (r : ℕ) : pos (base r) = (r,r) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [base_succ, ← Nat.add_assoc, pos, hrow r ih r le_rfl]
      simp
  unfold idx
  rw [hrow n (hstart n) (n-k) (by omega)]
  congr 1
  omega

lemma idx_pos (t : ℕ) : (pos t).2 ≤ (pos t).1 ∧ idx (pos t).1 (pos t).2 = t := by
  induction t with
  | zero => exact ⟨le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨ht, hi⟩ := ih
    rw [pos]
    split
    · simp only
      unfold idx at hi ⊢
      constructor <;> omega
    · simp only
      unfold idx at hi ⊢
      rw [base_succ]
      constructor <;> omega

lemma idx_lt {r s n k : ℕ} (hs : s ≤ r) (hk : k ≤ n) :
    idx r s < idx n k ↔ r < n ∨ (r = n ∧ k < s) := by
  have step {a b : ℕ} (h : a < b) : base a + a < base b := by
    have h' := base_mono.monotone (show a + 1 ≤ b by omega)
    rw [base_succ] at h'
    omega
  rcases lt_trichotomy r n with h | rfl | h
  · have h' := step h
    unfold idx
    omega
  · unfold idx
    omega
  · have h' := step h
    unfold idx
    omega

lemma mem_terms {p : ℕ × ℕ} {m t : ℕ} :
    (p,m) ∈ terms t ↔ ∃ u < t, pos u = p ∧ a u = m := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨u, hu, hp, hm⟩)
      · exact ⟨t, by omega, congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
      · exact ⟨u, by omega, hp, hm⟩
    · rintro ⟨u, hu, hp, hm⟩
      by_cases h : u = t
      · subst u
        exact Or.inl (Prod.ext hp.symm hm.symm)
      · exact Or.inr ⟨u, by omega, hp, hm⟩

def blocked (t : ℕ) := (((terms t).filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset

lemma blocked_cells {n k m : ℕ} (hk : k ≤ n) :
    m ∈ blocked (idx n k) ↔ ∃ r s : ℕ, s ≤ r ∧
      (r < n ∨ (r = n ∧ k < s)) ∧
      (r = n ∨ s = k ∨ r - s = n - k ∨ r + s = n + k) ∧ T r s = m := by
  simp only [blocked, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.exists, pos_idx n k hk, mem_terms, onLine]
  constructor
  · rintro ⟨r, s, v, ⟨⟨u, hu, hp, hm⟩, hl⟩, rfl⟩
    obtain ⟨hs, hi⟩ := idx_pos u
    rw [hp] at hs hi
    refine ⟨r, s, hs, (idx_lt hs hk).mp (hi.trans_lt hu), ?_, ?_⟩
    · omega
    · change a (idx r s) = _
      rw [show idx r s = u from hi]
      exact hm
  · rintro ⟨r, s, hs, he, hl, hm⟩
    refine ⟨r, s, m, ⟨⟨idx r s, (idx_lt hs hk).mpr he, pos_idx r s hs, hm⟩, ?_⟩, rfl⟩
    omega

lemma greedy {n k : ℕ} :
    T n k ∉ blocked (idx n k) ∧ ∀ m, m ∉ blocked (idx n k) → T n k ≤ m := by
  change mex (blocked (idx n k)) ∉ blocked (idx n k) ∧ ∀ m, m ∉ blocked (idx n k) → mex (blocked (idx n k)) ≤ m
  unfold mex
  exact ⟨Nat.find_spec (Infinite.exists_notMem_finset _), fun _ hm => Nat.find_min' (Infinite.exists_notMem_finset _) hm⟩

lemma distinct_cells {r s n k : ℕ}
    (hrs : s ≤ r) (hnk : k ≤ n) (he : T r s = T n k)
    (hl : r = n ∨ s = k ∨ r - s = n - k ∨ r + s = n + k) : r = n ∧ s = k := by
  by_contra hn
  by_cases hf : r < n ∨ (r = n ∧ k < s)
  · exact greedy.1 ((blocked_cells hnk).mpr ⟨r, s, hrs, hf, hl, he⟩)
  · have hb : n < r ∨ (n = r ∧ s < k) := by omega
    have hl' : n = r ∨ k = s ∨ n - k = r - s ∨ n + k = r + s := by omega
    exact greedy.1 ((blocked_cells hrs).mpr ⟨n, k, hnk, hb, hl', he.symm⟩)

lemma smaller_blocked {n k m : ℕ} (hk : k ≤ n) (hv : m < T n k) :
    ∃ r s : ℕ, s ≤ r ∧ (r < n ∨ (r = n ∧ k < s)) ∧
      (r = n ∨ s = k ∨ r - s = n - k ∨ r + s = n + k) ∧ T r s = m := by
  apply (blocked_cells hk).mp
  by_contra hn
  exact (Nat.not_le_of_gt hv) (greedy.2 m hn)

lemma border (n : ℕ) : T n n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb (m : ℕ) : m ∈ blocked (idx n n) ↔ m < n := by
      rw [blocked_cells le_rfl]
      constructor
      · rintro ⟨r, s, hs, he, hl, hm⟩
        have hr : r < n := by omega
        have hrs : r = s := by omega
        subst s
        rw [ih r hr] at hm
        omega
      · intro hm
        exact ⟨m, m, le_rfl, Or.inl hm, Or.inr (Or.inr (Or.inl (by omega))), ih m hm⟩
    have h1 : T n n ≤ n := greedy.2 n (fun hn => (Nat.lt_irrefl n) ((hb n).mp hn))
    have h2 : ¬ T n n < n := fun ht => greedy.1 ((hb _).mpr ht)
    omega

lemma eventually_large {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) :
    ∃ B, ∀ i ≥ B, m < f i := by
  have avoid (a : ℕ) : ∃ B, ∀ i ≥ B, f i ≠ a := by
    by_cases hh : ∃ j, f j = a
    · obtain ⟨j, hj⟩ := hh
      refine ⟨j + 1, fun i hi he => ?_⟩
      have := hf (he.trans hj.symm)
      omega
    · exact ⟨0, fun i _ he => hh ⟨i, he⟩⟩
  induction m with
  | zero =>
    obtain ⟨B, hB⟩ := avoid 0
    exact ⟨B, fun i hi => by have := hB i hi; omega⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := avoid (m + 1)
    refine ⟨A + B, fun i hi => ?_⟩
    have := hA i (by omega)
    have := hB i (by omega)
    omega

lemma bounded_rows {f : ℕ → ℕ → ℕ} {m : ℕ}
    (hf : ∀ r s n k, s ≤ r → k ≤ n → T r s = m → T n k = m →
      f r s = f n k → r = n) (d : ℕ) :
    ∃ B, ∀ r s, s ≤ r → T r s = m → f r s ≤ d → r < B := by
  have bound (a : ℕ) : ∃ B, ∀ r s, s ≤ r → T r s = m → f r s = a → r < B := by
    by_cases hh : ∃ r s, s ≤ r ∧ T r s = m ∧ f r s = a
    · obtain ⟨n, k, hk, hm, he⟩ := hh
      refine ⟨n + 1, fun r s hrs hv hv' => ?_⟩
      have := hf r s n k hrs hk hv hm (hv'.trans he.symm)
      omega
    · exact ⟨0, fun r s hs hv he => (hh ⟨r, s, hs, hv, he⟩).elim⟩
  induction d with
  | zero =>
    obtain ⟨B, hB⟩ := bound 0
    exact ⟨B, fun r s hs hm hd => hB r s hs hm (by omega)⟩
  | succ d ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := bound (d + 1)
    refine ⟨A + B, fun r s hs hm hd => ?_⟩
    by_cases hl : f r s ≤ d
    · have := hA r s hs hm hl
      omega
    · have := hB r s hs hm (by omega)
      omega

lemma col_inj (c : ℕ) : Function.Injective (fun i : ℕ => T (i + c) c) := by
  intro i j hij
  have hh := distinct_cells (by omega : c ≤ i+c) (by omega : c ≤ j+c) hij (Or.inr (Or.inl rfl))
  omega

lemma diag_inj (d : ℕ) : Function.Injective (fun i : ℕ => T (i + d) i) := by
  intro i j hij
  exact (distinct_cells (by omega : i ≤ i+d) (by omega : j ≤ j+d) hij
    (Or.inr (Or.inr (Or.inl (by omega))))).2

lemma diag_surj (d : ℕ) : Function.Surjective (fun i : ℕ => T (i + d) i) := by
  intro m
  obtain ⟨A, hA⟩ := eventually_large (diag_inj d) m
  obtain ⟨B, hB⟩ := bounded_rows (f := fun r s => r-s) (m := m)
    (fun r s n k hs hk hv hw he => (distinct_cells hs hk (hv.trans hw.symm)
      (Or.inr (Or.inr (Or.inl he)))).1) d
  let i := A + B
  have hv : m < T (i + d) i := hA i (by dsimp [i]; omega)
  obtain ⟨r, s, hs, he, hl, hm⟩ := smaller_blocked (by omega) hv
  have hlt : r - s ≤ d := by omega
  have hr := hB r s hs hm hlt
  have hbl : B ≤ i := by dsimp [i]; omega
  have hdiag : r - s = d := by omega
  have hrow : s + d = r := by omega
  exact ⟨s, by simpa only [hrow] using hm⟩

def w (N i : ℕ) : ℕ := N - i

lemma triangular_sum (L : ℕ) : 2 * (∑ x ∈ range L, (L-x)) = L*(L+1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    nlinarith only [ih]

lemma w_sum (a L N : ℕ) (hL : L ≤ N) :
    2 * (∑ x ∈ range N, w (a*L) (a*x)) = a*L*(L+1) := by
  have hr : ∑ x ∈ range L, w (a*L) (a*x) = ∑ x ∈ range N, w (a*L) (a*x) := by
    apply sum_subset (range_mono hL)
    intro x _ hx
    have hx' : L ≤ x := by simpa only [mem_range, not_lt] using hx
    exact Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left a hx')
  rw [← hr]
  simp only [w, ← Nat.mul_sub, ← mul_sum]
  calc
    2 * (a * ∑ x ∈ range L, (L-x)) = a * (2 * ∑ x ∈ range L, (L-x)) := by ring
    _ = a*L*(L+1) := by rw [triangular_sum]; ring

lemma sum_image_bound {α : Type*} (Q : Finset α) (f : α → ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ Q.image f, g i) ≤ ∑ p ∈ Q, g (f p) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    rw [image_insert, sum_insert hp]
    by_cases hfp : f p ∈ Q.image f
    · rw [insert_eq_of_mem hfp]
      omega
    · rw [sum_insert hfp]
      omega

lemma cannot_cover (B c : ℕ)
    (H : ∀ N : ℕ, ∃ Q : Finset (ℕ × ℕ),
      (∀ p ∈ Q, p.1 < N ∧ p.2 < N) ∧
      Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (Q : Set (ℕ × ℕ)) ∧
      Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (Q : Set (ℕ × ℕ)) ∧
      (∀ t : ℕ, B ≤ t → t < N →
        t ∈ Q.image (fun p => p.1 + p.2 + c) ∪ Q.image (fun p => 2*p.1 + p.2))) : False := by
  let L := 2*B+2
  let N := 6*L
  obtain ⟨Q, hQ, hx, hy, hcover⟩ := H N
  let F := (range N).filter (fun t => B ≤ t)
  let R := fun p : ℕ × ℕ => p.1 + p.2 + c
  let S := fun p : ℕ × ℕ => 2*p.1 + p.2
  have hF : F ⊆ Q.image R ∪ Q.image S := by
    intro i hi
    have hi' := mem_filter.mp hi
    exact hcover i hi'.2 (mem_range.mp hi'.1)
  have hcovered : (∑ t ∈ F, w N t) ≤ (∑ p ∈ Q, w N (R p)) + ∑ p ∈ Q, w N (S p) := by
    have h₁ := sum_le_sum_of_subset_of_nonneg hF (fun i _ _ => Nat.zero_le (w N i))
    have h₂ := sum_union_inter (s₁ := Q.image R) (s₂ := Q.image S) (f := w N)
    have h₃ := sum_image_bound Q R (w N)
    have h₄ := sum_image_bound Q S (w N)
    omega
  have hcoord (f : ℕ × ℕ → ℕ) (hf : ∀ p ∈ Q, f p < N)
      (hi : Set.InjOn f (Q : Set (ℕ × ℕ))) (a : ℕ) :
      (∑ p ∈ Q, w N (a*f p)) ≤ ∑ i ∈ range N, w N (a*i) := by
    rw [← sum_image (f := fun i => w N (a*i)) (g := f) (fun p hp q hq he => hi hp hq he)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => Nat.zero_le (w N (a*i)))
    intro i hi'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (hf p hp)
  have hR : (∑ p ∈ Q, w N (R p)) ≤ ∑ i ∈ range N, w N (2*i) := by
    have h := sum_le_sum (s := Q) (fun p (_ : p ∈ Q) =>
      show 2*w N (R p) ≤ w N (2*p.1) + w N (2*p.2) by dsimp [w, R]; omega)
    rw [← mul_sum, sum_add_distrib] at h
    have h₁ := hcoord Prod.fst (fun p hp => (hQ p hp).1) hx 2
    have h₂ := hcoord Prod.snd (fun p hp => (hQ p hp).2) hy 2
    omega
  have hS : (∑ p ∈ Q, w N (S p)) ≤ ∑ i ∈ range N, w N (3*i) := by
    have h := sum_le_sum (s := Q) (fun p (_ : p ∈ Q) =>
      show 3*w N (S p) ≤ 2*w N (3*p.1) + w N (3*p.2) by dsimp [w, S]; omega)
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
    have h₁ := hcoord Prod.fst (fun p hp => (hQ p hp).1) hx 3
    have h₂ := hcoord Prod.snd (fun p hp => (hQ p hp).2) hy 3
    omega
  have hfull : (∑ t ∈ range N, w N t) ≤ (∑ t ∈ F, w N t) + B*N := by
    have he := sum_filter_add_sum_filter_not (s := range N) (p := fun t => B ≤ t) (f := w N)
    have hb : (∑ t ∈ (range N).filter (fun t => ¬ B ≤ t), w N t) ≤ B*N := by
      calc
        _ ≤ ∑ t ∈ range B, w N t := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => Nat.zero_le (w N t))
          intro t ht
          exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp ht).2)
        _ ≤ ∑ _t ∈ range B, N := sum_le_sum (fun t _ => Nat.sub_le N t)
        _ = B*N := by simp
    change (∑ t ∈ F, w N t) + _ = _ at he
    omega
  have htotal : (∑ t ∈ range N, w N t) ≤
      (∑ i ∈ range N, w N (2*i)) + (∑ i ∈ range N, w N (3*i)) + B*N := by omega
  have h1 := w_sum 1 N N (by omega)
  have h2 := w_sum 2 (3*L) N (by dsimp [N]; omega)
  have h3 := w_sum 3 (2*L) N (by dsimp [N]; omega)
  have he2 : 2*(3*L) = N := by dsimp [N]; omega
  have he3 : 3*(2*L) = N := by dsimp [N]; omega
  simp only [one_mul] at h1
  rw [he2] at h2
  rw [he3] at h3
  dsimp [N, L] at h1 h2 h3 htotal
  nlinarith only [h1, h2, h3, htotal]

lemma col_surj (c : ℕ) : Function.Surjective (fun i : ℕ => T (i+c) c) := by
  intro m
  by_contra hmiss
  obtain ⟨A, hA⟩ := eventually_large (col_inj c) m
  obtain ⟨B, hB⟩ := bounded_rows (f := fun _ s => s) (m := m)
    (fun r s n k hs hk hv hw he => (distinct_cells hs hk (hv.trans hw.symm)
      (Or.inr (Or.inl he))).1) c
  apply cannot_cover (A+B+2*c) c
  intro N
  let Q := ((range N).product (range N)).filter (fun p => T (p.1+p.2) p.1 = m)
  have hQ (p : ℕ × ℕ) : p ∈ Q ↔ (p.1 < N ∧ p.2 < N) ∧ T (p.1+p.2) p.1 = m := by
    simp only [Q, mem_filter]
    constructor
    · rintro ⟨hp, hm⟩
      have hxy := Finset.mem_product.mp hp
      exact ⟨⟨mem_range.mp hxy.1, mem_range.mp hxy.2⟩, hm⟩
    · rintro ⟨⟨hx, hy⟩, hm⟩
      exact ⟨Finset.mem_product.mpr ⟨mem_range.mpr hx, mem_range.mpr hy⟩, hm⟩
  refine ⟨Q, fun p hp => ((hQ p).mp hp).1, ?_, ?_, ?_⟩
  · intro p hp q hq he
    have hh := distinct_cells (by omega : p.1 ≤ p.1+p.2) (by omega : q.1 ≤ q.1+q.2)
      (((hQ p).mp hp).2.trans ((hQ q).mp hq).2.symm) (Or.inr (Or.inl he))
    exact Prod.ext hh.2 (by have := hh.1; have := hh.2; omega)
  · intro p hp q hq he
    change p.2 = q.2 at he
    have hh := distinct_cells (by omega : p.1 ≤ p.1+p.2) (by omega : q.1 ≤ q.1+q.2)
      (((hQ p).mp hp).2.trans ((hQ q).mp hq).2.symm) (Or.inr (Or.inr (Or.inl (by omega))))
    exact Prod.ext hh.2 he
  · intro t ht hN
    let n := t-c
    have hn : n+c = t := by dsimp [n]; omega
    have hc : c ≤ n := by omega
    have hi : n-c+c = n := by omega
    have hlt : m < T n c := by
      have hh := hA (n-c) (by omega)
      simpa only [hi] using hh
    obtain ⟨r, s, hs, he, hl, hm⟩ := smaller_blocked hc hlt
    have hr : r ≤ n := by omega
    have hp : (s,r-s) ∈ Q := (hQ _).mpr ⟨⟨by dsimp; omega, by dsimp; omega⟩, by
      have hrow : s+(r-s) = r := by omega
      simpa only [hrow] using hm⟩
    rw [mem_union]
    rcases hl with hl | hl | hl | hl
    · exact Or.inl (mem_image.mpr ⟨(s,r-s), hp, by dsimp; omega⟩)
    · exfalso
      apply hmiss
      refine ⟨r-c, ?_⟩
      change T (r-c+c) c = m
      have hrow : r-c+c = r := by omega
      rw [hrow, ← hl]
      exact hm
    · have hb := hB r s hs hm (by omega)
      omega
    · exact Or.inr (mem_image.mpr ⟨(s,r-s), hp, by dsimp; omega⟩)

end OMA.A288530Aux

open OMA.A288530Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a288530.main := by
  refine ⟨?_, border, ?_⟩
  · intro c
    simpa only [Nat.add_comm] using (show Function.Bijective (fun i : ℕ => T (i+c) c) from ⟨col_inj c, col_surj c⟩)
  · intro d
    refine ⟨fun j => T (d+j) j, ?_, fun j => (border _).symm⟩
    simpa only [Nat.add_comm] using (show Function.Bijective (fun i : ℕ => T (i+d) i) from ⟨diag_inj d, diag_surj d⟩)
