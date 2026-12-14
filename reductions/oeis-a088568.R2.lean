import OMAStatements.S_oeis_a088568

-- Reduction oeis-a088568.R2 of A088568: 3*n - 2*(partial sums of Kolakoski sequence A000002).
-- Credit: @Ethant35

/- Iterating the run-start map three times reduces discrepancy to two
parity sums. To control each sum it suffices to find integer weights on
a window that cancel on every word produced from four letters with
one starting bit per expansion. Neither test involves an infinite word.

For a concrete search at m = 64 and d = 13, take symmetric coefficients.
For H1 try r = 7 with first half
  2 2 3 3 3 3 5 5 5 5 5 5 7 7 7 7 8 8 8 8 9 8 8 9 9 9 11 11 11 11 11 11.
For H2 try r = 3 with all entries 1 except b 15 = b 48 = 2.
These examples suggest a search strategy. The proof below does not
rely on numerical evidence. The challenge is to obtain unbounded r. -/

namespace OMA.R_oeis_a088568_R2
open OMA.S_oeis_a088568 Filter Finset

lemma neg_parity (i : ℕ) : (-1:ℝ)^i = 1 - 2 * (i%2 : ℕ) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ, ih, show (i+1)%2 = 1 - i%2 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring

lemma run_totals {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i) (n : ℕ) :
    2 * (a K (S n) : ℝ) =
      3 * (n%2 : ℕ) - ∑ i ∈ range n, (-1:ℝ)^i * (3-2*(K i:ℝ)) := by
  have hdiff (j : ℕ) : (a K (j+1) : ℝ) = a K j + (3-2*(K j:ℝ)) := by
    simp only [a, sum_range_succ]
    push_cast
    ring
  have hstep (i : ℕ) : (a K (S (i+1)) : ℝ) = a K (S i) + (-1:ℝ)^i * (K i:ℝ) := by
    have hh (j : ℕ) (hj : j < K i) : (3-2*(K (S i+j):ℝ)) = (-1:ℝ)^i := by
      rw [hs i, hK.2.2 i j hj, neg_parity]
      split
      · rename_i h
        norm_num [h]
      · rename_i h
        norm_num [show i%2=1 by omega]
    have hz := hh 0 (by rcases hK.1 i with h|h <;> omega)
    rw [Nat.add_zero] at hz
    rw [show S (i+1) = S i + K i by rw [hs, hs, sum_range_succ]]
    rcases hK.1 i with h|h
    · rw [h, hdiff, hz]
      simp
    · have ho := hh 1 (by omega)
      rw [h, hdiff, ho, hdiff, hz]
      push_cast
      ring
  induction n with
  | zero => simp [hs,a]
  | succ n ih =>
    rw [hstep, sum_range_succ, show (n+1)%2 = 1 - n%2 by omega, Nat.cast_sub (by omega)]
    push_cast
    linarith [neg_parity n]

/-- On a run of length one the alternating sum changes and its phase
stays fixed. On a run of length two it stays fixed and its phase flips. -/
lemma run_phase {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i)
    (X P : ℕ → ℝ)
    (hX : ∀ n, X n = ∑ i ∈ range (S n), (-1:ℝ)^i * (3-2*(K i:ℝ)))
    (hP : ∀ n, P n = (-1:ℝ)^(S n+n)) (n : ℕ) :
    (K n = 1 → X (n+1) = X n + P n ∧ P (n+1) = P n) ∧
    (K n = 2 → X (n+1) = X n ∧ P (n+1) = -P n) := by
  have he (j : ℕ) (hj : j < K n) : 3-2*(K (S n+j):ℝ) = (-1:ℝ)^n := by
    rw [hs n, hK.2.2 n j hj, neg_parity]
    split
    · rename_i h
      norm_num [h]
    · norm_num [show n%2=1 by omega]
  have he0 := he 0 (by rcases hK.1 n with h|h <;> omega)
  rw [Nat.add_zero] at he0
  have hsn : S (n+1) = S n + K n := by rw [hs,hs,sum_range_succ]
  constructor
  · intro h
    constructor
    · rw [hX, hsn, h, sum_range_succ, he0, hX, hP, pow_add]
    · rw [hP, hP, hsn, h, show S n + 1 + (n+1) = S n + n + 2 by omega, pow_add _ _ 2]
      norm_num
  · intro h
    constructor
    · rw [hX, hsn, h, sum_range_succ, he 1 (by omega), sum_range_succ, he0, hX,
        pow_succ]
      ring
    · rw [hP, hP, hsn, h, show S n + 2 + (n+1) = S n + n + 3 by omega, pow_add _ _ 3]
      ring

/-- The two successive run types at the next scale give respectively
a translation of the sum and a multiplication of the phase. -/
lemma second_run_pair {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i)
    (X P : ℕ → ℝ)
    (hX : ∀ n, X n = ∑ i ∈ range (S n), (-1:ℝ)^i * (3-2*(K i:ℝ)))
    (hP : ∀ n, P n = (-1:ℝ)^(S n+n)) (m : ℕ) :
    X (S (2*(m+1))) = X (S (2*m)) + P (S (2*m)) * (K (2*m):ℝ) ∧
    P (S (2*(m+1))) = P (S (2*m)) * (-1:ℝ)^(K (2*m+1)) := by
  have step := run_phase hK hs X P hX hP
  have succ (j : ℕ) : S (j+1) = S j + K j := by rw [hs,hs,sum_range_succ]
  have even (j : ℕ) (hj : j < K (2*m)) : K (S (2*m)+j) = 1 := by
    rw [hs, hK.2.2 _ j hj, if_pos (by omega)]
  have odd (j : ℕ) (hj : j < K (2*m+1)) : K (S (2*m+1)+j) = 2 := by
    rw [hs, hK.2.2 _ j hj, if_neg (by omega)]
  have h0 : K (S (2*m)) = 1 := even 0 (by rcases hK.1 (2*m) with h|h <;> omega)
  have h1 : K (S (2*m+1)) = 2 := odd 0 (by rcases hK.1 (2*m+1) with h|h <;> omega)
  have e0 := (step _).1 h0
  have o0 := (step _).2 h1
  have E : X (S (2*m+1)) = X (S (2*m)) + P (S (2*m)) * K (2*m) ∧
      P (S (2*m+1)) = P (S (2*m)) := by
    rw [succ (2*m)]
    rcases hK.1 (2*m) with h|h
    · simpa [h] using e0
    · have e1 := (step _).1 (even 1 (by omega))
      rw [h, e1.1, e1.2, e0.1, e0.2]
      push_cast
      exact ⟨by ring, rfl⟩
  rw [show 2*(m+1) = 2*m+1+1 by omega, succ (2*m+1)]
  rcases hK.1 (2*m+1) with h|h
  · rw [h, o0.1, o0.2, E.1, E.2]
    simp
  · have o1 := (step _).2 (odd 1 (by omega))
    rw [h, o1.1, o1.2, o0.1, o0.2, E.1, E.2]
    norm_num

/-- Exact third-level discrepancy formula. -/
theorem three_runs {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i) (m : ℕ) :
    2 * (a K (S (S (S (2*m)))) : ℝ) =
      3 * (S (S (2*m))%2 : ℕ) -
      ∑ j ∈ range m, (-1:ℝ)^(∑ i ∈ range j, K (2*i+1)) * (K (2*j):ℝ) := by
  let X := fun n => ∑ i ∈ range (S n), (-1:ℝ)^i * (3-2*(K i:ℝ))
  let P := fun n => (-1:ℝ)^(S n+n)
  have st := second_run_pair hK hs X P (fun _ => rfl) (fun _ => rfl)
  have h (t : ℕ) :
      X (S (2*t)) = ∑ j ∈ range t, (-1:ℝ)^(∑ i ∈ range j, K (2*i+1)) * (K (2*j):ℝ) ∧
      P (S (2*t)) = (-1:ℝ)^(∑ i ∈ range t, K (2*i+1)) := by
    induction t with
    | zero => simp [X,P,hs]
    | succ t ih =>
      rw [(st t).1,(st t).2,ih.1,ih.2,sum_range_succ,sum_range_succ (fun i => K (2*i+1)),pow_add]
      exact ⟨rfl,rfl⟩
  rw [run_totals hK hs]
  exact congrArg (fun x : ℝ => 3 * (S (S (2*m))%2 : ℕ) - x) (h m).1

lemma start_geometry {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i) :
    (∀ n, n ≤ S n) ∧ ∀ m n, m ≤ n → S m ≤ S n ∧ S n ≤ S m + 2*(n-m) := by
  constructor
  · intro n
    rw [hs]
    calc
      n = ∑ _i ∈ range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => by rcases hK.1 i with h|h <;> omega
  · intro m n hmn
    have h : S n = S m + ∑ i ∈ range (n-m), K (m+i) := by
      rw [hs,hs,← sum_range_add,Nat.add_sub_of_le hmn]
    have hle : (∑ i ∈ range (n-m), K (m+i)) ≤ 2*(n-m) := by
      calc
        _ ≤ ∑ _i ∈ range (n-m), 2 :=
          sum_le_sum fun i _ => by rcases hK.1 (m+i) with h|h <;> omega
        _ = _ := by simp [mul_comm]
    omega

lemma enclosing {S : ℕ → ℕ} (h0 : S 0 = 0) (hge : ∀ i, i ≤ S i) (n : ℕ) :
    ∃ k, S k ≤ n ∧ n < S (k+1) := by
  let k := Nat.findGreatest (fun k => S k ≤ n) n
  refine ⟨k,Nat.findGreatest_spec (P := fun j => S j ≤ n) (Nat.zero_le n) (by simp [h0]),?_⟩
  by_contra! h
  have hk : k+1 ≤ k := Nat.le_findGreatest (P := fun j => S j ≤ n) ((hge _).trans h) h
  omega

/-- Read the i-th letter of a block of n successive terms. -/
lemma block_get (K : ℕ → ℕ) (t n i : ℕ) (hi : i < n) :
    ((List.range n).map fun j => K (t+j)).getD i 1 = K (t+i) := by
  have h : i < (List.range n).length := by simpa
  simp [List.getD, List.getElem?_eq_getElem h]

/-- Expanding the run lengths on an interval produces the interval
between the two corresponding run starts. -/
lemma expand_block {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i)
    (expand : List ℕ → Fin 2 → List ℕ) (he : ∀ w p, expand w p =
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1))
    (t n : ℕ) :
    expand ((List.range n).map fun j => K (t+j)) ⟨t%2, by omega⟩ =
      (List.range (S (t+n) - S t)).map fun j => K (S t+j) := by
  rw [he, List.length_map, List.length_range]
  change (List.range n).flatMap (fun i =>
    List.replicate (((List.range n).map fun j => K (t+j)).getD i 1) ((t%2+i)%2+1)) = _
  trans (List.range n).flatMap fun i => List.replicate (K (t+i)) ((t%2+i)%2+1)
  · apply List.flatMap_congr
    intro i hi
    rw [block_get K t n i (List.mem_range.mp hi)]
  induction n with
  | zero => simp
  | succ n ih =>
    have hle := ((start_geometry hK hs).2 t (t+n) (by omega)).1
    have hen : S (t+n.succ) - S t = S (t+n) - S t + K (t+n) := by
      rw [Nat.add_succ,show S (t+n+1) = S (t+n)+K (t+n) by rw [hs,hs,sum_range_succ]]
      omega
    rw [List.range_succ, List.flatMap_append, ih, hen, List.range_add,
      List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply congrArg (List.append _)
    symm
    have hz : ∀ j ∈ List.range (K (t+n)),
        K (S t + (S (t+n) - S t + j)) = (t%2+n)%2+1 := by
      intro j hj
      rw [show S t + (S (t+n) - S t + j) = S (t+n) + j by omega, hs, hK.2.2 _ j (List.mem_range.mp hj)]
      split <;> omega
    simpa only [List.length_range, Function.comp_def] using
      (List.map_eq_replicate_iff.mpr hz)

/-- Every iterated run interval is generated from its original k letters
by one binary choice for the starting symbol of each expansion. -/
lemma iterate_block {K S : ℕ → ℕ} (hK : IsKolakoski K)
    (hs : ∀ n, S n = ∑ i ∈ range n, K i)
    (expand : List ℕ → Fin 2 → List ℕ) (he : ∀ w p, expand w p =
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1))
    (t k d : ℕ) :
    ∃ u : Fin k → Fin 2, ∃ p : Fin d → Fin 2,
      (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1) =
        (List.range (S^[d] (t+k) - S^[d] t)).map fun j => K (S^[d] t+j) := by
  induction d with
  | zero =>
    let u : Fin k → Fin 2 := fun i => ⟨K (t+i.val) - 1, by
      rcases hK.1 (t+i.val) with h|h <;> omega⟩
    refine ⟨u, Fin.elim0, ?_⟩
    simp only [List.ofFn_zero, List.foldl_nil, Function.iterate_zero_apply, Nat.add_sub_cancel_left]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, u]
    rcases hK.1 (t+i) with h|h <;> omega
  | succ d ih =>
    obtain ⟨u,p,h⟩ := ih
    let a : Fin 2 := ⟨S^[d] t % 2, by omega⟩
    refine ⟨u, Fin.snoc p a, ?_⟩
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.foldl_cons, List.foldl_nil, h,
      Function.iterate_succ_apply']
    have hm : Monotone S := fun _ _ hmn => ((start_geometry hK hs).2 _ _ hmn).1
    have hl : S^[d] t ≤ S^[d] (t+k) := hm.iterate d (by omega)
    simpa only [Nat.add_sub_of_le hl] using
      expand_block hK hs expand he (S^[d] t) (S^[d] (t+k) - S^[d] t)

/-- Choose adjacent iterated images of two-letter blocks. The first
one contains the beginning of the window. The second one is at least
as long as the window. Together they come from just four letters. -/
lemma cover_window {K : ℕ → ℕ} (hK : IsKolakoski K)
    (expand : List ℕ → Fin 2 → List ℕ) (he : ∀ w p, expand w p =
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1))
    (d L : ℕ) (hmin : ∀ u : Fin 2 → Fin 2, ∀ p : Fin d → Fin 2,
      L ≤ ((List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)).length) (t : ℕ) :
    ∃ u : Fin 4 → Fin 2, ∃ p : Fin d → Fin 2, ∃ c : ℕ,
      let W := (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)
      c+L ≤ W.length ∧ ∀ j < L, W.getD (c+j) 1 = K (t+j) := by
  let S := fun n => ∑ i ∈ range n, K i
  have hs : ∀ n, S n = ∑ i ∈ range n, K i := fun _ => rfl
  have hz : S^[d] 0 = 0 := by
    clear hmin
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [S]
  have hle (x : ℕ) : x ≤ S^[d] x := by
    clear hmin hz
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((start_geometry hK hs).1 _)
  obtain ⟨i,hi,hi'⟩ := enclosing (S := fun i => S^[d] (2*i)) (by simpa)
    (fun i => le_trans (by omega : i ≤ 2*i) (hle _)) t
  obtain ⟨u,p,h⟩ := iterate_block hK hs expand he (2*i) 4 d
  obtain ⟨u',p',h'⟩ := iterate_block hK hs expand he (2*(i+1)) 2 d
  have hl := hmin u' p'
  rw [h',List.length_map,List.length_range,show 2*(i+1)+2=2*i+4 by omega] at hl
  have hm : Monotone S := fun _ _ hmn => ((start_geometry hK hs).2 _ _ hmn).1
  have hord : S^[d] (2*(i+1)) ≤ S^[d] (2*i+4) := hm.iterate d (by omega)
  refine ⟨u,p,t-S^[d] (2*i),?_⟩
  dsimp only
  rw [h, List.length_map, List.length_range]
  constructor
  · omega
  · intro j hj
    rw [block_get K _ _ _ (by omega), show S^[d] (2*i)+(t-S^[d] (2*i)+j)=t+j by omega]


/-- Translation changes a bounded prefix sum only at its two ends. -/
lemma translate_bound (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (n j : ℕ) :
    |(∑ t ∈ range n, f t) - ∑ t ∈ range n, f (t+j)| ≤ 2*(j:ℝ) := by
  have h (b : ℕ) : |∑ t ∈ range j, f (b+t)| ≤ (j:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := range j) (fun t _ => hf (b+t))
  have he : (∑ t ∈ range n, f t) - ∑ t ∈ range n, f (t+j) =
      (∑ t ∈ range j, f (0+t)) - ∑ t ∈ range j, f (n+t) := by
    have hp := sum_range_add f j n
    rw [add_comm j n, sum_range_add f n j] at hp
    simp only [zero_add, add_comm _ j]
    linarith
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h 0) (h n))

/-- The weights may have either sign. A positive total and a small
weighted sum on every translate imply an affine bound on all prefixes. -/
lemma average_translates (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (r : ℕ)
    {m : ℕ} (b : Fin m → ℝ) (hb : 0 < ∑ j, b j)
    (ht : ∀ t : ℕ, (r:ℝ) * |∑ j, b j * f (t+j.val)| ≤ ∑ j, b j) :
    ∃ C : ℝ, ∀ n : ℕ, (r:ℝ) * |∑ t ∈ range n, f t| ≤ n+C := by
  let B := ∑ j, b j
  let E := ∑ j, |b j| * (2*(j.val:ℝ))
  have hB : 0 < B := hb
  refine ⟨r*E/B,?_⟩
  intro n
  let P := ∑ t ∈ range n, f t
  let A := ∑ t ∈ range n, ∑ j, b j * f (t+j.val)
  have hE : |B * P - A| ≤ E := by
    unfold A B
    rw [sum_mul, sum_comm (s := range n), ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [← mul_sum, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (translate_bound f hf n j.val) (abs_nonneg _)
  have hA : (r:ℝ) * |A| ≤ n * B := by
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _))
    rw [mul_sum]
    simpa only [sum_const, card_range, nsmul_eq_mul,B] using
      sum_le_sum (s := range n) (fun t _ => ht t)
  have hP : B * |P| ≤ E + |A| := by
    rw [← abs_of_pos hB, ← abs_mul]
    have h := abs_add_le (B*P-A) A
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hE le_rfl)
  apply (mul_le_mul_iff_right₀ hB).mp
  rw [mul_add,mul_div_cancel₀ _ hB.ne']
  change B * (r * |P|) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg r), hA]

/-- This finite test works for any additional phase read at the even
endpoint. The overall starting sign cancels inside the absolute value. -/
lemma finite_test (g : ℕ → ℕ) (htest :
  ∀ r : ℕ, ∃ m d : ℕ, ∃ b : Fin m → ℤ, 0 < ∑ j, b j ∧
    let expand := fun (w : List ℕ) (p : Fin 2) =>
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1)
    let grow := fun (k : ℕ) (u : Fin k → Fin 2) (p : Fin d → Fin 2) =>
      (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)
    (∀ u : Fin 2 → Fin 2, ∀ p : Fin d → Fin 2, 2*m ≤ (grow 2 u p).length) ∧
    ∀ u : Fin 4 → Fin 2, ∀ p : Fin d → Fin 2,
      let W := grow 4 u p
      ∀ c < W.length+1, c+2*m ≤ W.length →
        let X := fun i : ℕ => W.getD (c+i) 1
        (r:ℤ) * |∑ j, b j * (-1:ℤ)^((∑ i ∈ range j.val, X (2*i+1)) + g (X (2*j.val)))| ≤ ∑ j, b j)
    {K : ℕ → ℕ} (hK : IsKolakoski K) (r : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, (r:ℝ) *
      |∑ j ∈ range n, (-1:ℝ)^((∑ i ∈ range j, K (2*i+1)) + g (K (2*j)))| ≤ n+C := by
  obtain ⟨m,d,b,hb,hmin,hw⟩ := htest r
  let expand := fun (w : List ℕ) (p : Fin 2) =>
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1)
  let U := fun j => ∑ i ∈ range j, K (2*i+1)
  let f := fun j => (-1:ℝ)^(U j + g (K (2*j)))
  have hf (j) : |f j| ≤ 1 := by simp [f,abs_pow]
  apply average_translates f hf r (fun j => (b j : ℝ)) (by exact_mod_cast hb)
  intro t
  obtain ⟨u,p,c,hc,hrow⟩ := cover_window hK expand (fun _ _ => rfl) d (2*m) hmin (2*t)
  let W := (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)
  let X := fun i : ℕ => W.getD (c+i) 1
  let Y := fun j : Fin m => (∑ i ∈ range j.val, X (2*i+1)) + g (X (2*j.val))
  have hsum : (r:ℝ) * |∑ j, (b j:ℝ) * (-1:ℝ)^(Y j)| ≤ ∑ j, (b j:ℝ) := by
    have hc' : c < W.length+1 := Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hc)
    exact_mod_cast (hw u p c hc' hc)
  have hshift (j : Fin m) : f (t+j.val) = (-1:ℝ)^(U t) * (-1:ℝ)^(Y j) := by
    rw [← pow_add]
    unfold f Y U
    rw [sum_range_add, add_assoc]
    congr 2
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have he : X (2*i+1) = K (2*t+(2*i+1)) := hrow _ (by omega)
      rw [he,show 2*(t+i)+1 = 2*t+(2*i+1) by omega]
    · have he : X (2*j.val) = K (2*t+2*j.val) := hrow _ (by omega)
      rw [he,mul_add]
  have hwhole : (∑ j, (b j:ℝ) * f (t+j.val)) =
      (-1:ℝ)^(U t) * ∑ j, (b j:ℝ) * (-1:ℝ)^(Y j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hshift,mul_left_comm]
  rw [hwhole, abs_mul, abs_pow, abs_neg,abs_one,one_pow,one_mul]
  exact hsum

lemma third_grid {K S : ℕ → ℕ} (hK : IsKolakoski K) (hs : ∀ n, S n = ∑ i ∈ range n, K i)
    (n : ℕ) : ∃ m ≤ n, S (S (S (2*m))) ≤ n ∧ n ≤ S (S (S (2*m))) + 16 := by
  let F := fun m => S (S (S (2*m)))
  obtain ⟨hl,hu⟩ := start_geometry hK hs
  have hF (m : ℕ) : m ≤ F m := le_trans (by omega : m ≤ 2*m)
    ((hl _).trans ((hl _).trans (hl _)))
  have h0 : S 0 = 0 := by simp [hs]
  obtain ⟨m,hm,hnext⟩ := enclosing (S := F) (by simp [F,h0]) hF n
  refine ⟨m,(hF _).trans hm,hm,?_⟩
  have h₁ := hu (2*m) (2*(m+1)) (by omega)
  have h₂ := hu _ _ h₁.1
  have h₃ := hu _ _ h₂.1
  unfold F at hnext
  omega

lemma discrepancy_change {K : ℕ → ℕ} (hK : IsKolakoski K) {m n : ℕ} (h : m ≤ n) :
    |(a K n : ℝ)| ≤ |(a K m : ℝ)| + ((n-m : ℕ) : ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hdiff : (a K (n+1) : ℝ) = a K n + (3-2*(K n:ℝ)) := by
      simp only [a,sum_range_succ]
      push_cast
      ring
    rw [hdiff,show n+1-m=n-m+1 by omega,Nat.cast_succ]
    have hstep : |3-2*(K n:ℝ)| = 1 := by
      rcases hK.1 n with h|h <;> norm_num [h]
    exact (abs_add_le _ _).trans (by rw [hstep, ← add_assoc]; gcongr)

lemma combine_bounds {K : ℕ → ℕ} (hK : IsKolakoski K) (r : ℕ) (C D : ℝ)
    (h₁ : ∀ m : ℕ, (r:ℝ) *
      |∑ j ∈ range m, (-1:ℝ)^(∑ i ∈ range j, K (2*i+1))| ≤ m+C)
    (h₂ : ∀ m : ℕ, (r:ℝ) *
      |∑ j ∈ range m, (-1:ℝ)^((∑ i ∈ range j, K (2*i+1)) + K (2*j))| ≤ m+D) :
    ∃ E : ℝ, ∀ n : ℕ, (r:ℝ) * |(a K n : ℝ)| ≤ n+E := by
  let S := fun n => ∑ i ∈ range n, K i
  let U := fun j => ∑ i ∈ range j, K (2*i+1)
  have hs : ∀ n, S n = ∑ i ∈ range n, K i := fun _ => rfl
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨(3*C + D + 70*r)/4,?_⟩
  intro n
  obtain ⟨m,hm,hlo,hhi⟩ := third_grid hK hs n
  let Q := ∑ j ∈ range m, (-1:ℝ)^(U j)
  let V := ∑ j ∈ range m, (-1:ℝ)^(U j + K (2*j))
  let δ : ℝ := (S (S (2*m))%2 : ℕ)
  have hδ : 0 ≤ δ ∧ δ ≤ 1 := by
    unfold δ
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show S (S (2*m))%2 ≤ 1 by omega)⟩
  have hcomb : 2 * (∑ j ∈ range m, (-1:ℝ)^(U j) * K (2*j)) = 3 * Q + V := by
    unfold Q V
    rw [mul_sum,mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    rcases hK.1 (2*j) with h|h <;> rw [h] <;> push_cast <;> ring
  have hid : 4 * (a K (S (S (S (2*m)))) : ℝ) = 6*δ - 3*Q - V := by
    have h : 2 * (a K (S (S (S (2*m)))) : ℝ) =
        3*δ - ∑ j ∈ range m, (-1:ℝ)^(U j) * K (2*j) := three_runs hK hs m
    linarith only [h,hcomb]
  have hQ : |(r:ℝ) * Q| ≤ m + C := by rw [abs_mul,abs_of_nonneg hr]; exact h₁ m
  have hV : |(r:ℝ) * V| ≤ m + D := by rw [abs_mul,abs_of_nonneg hr]; exact h₂ m
  have hb : (r:ℝ) * |(a K (S (S (S (2*m)))) : ℝ)| ≤ m + (3*C+D+6*r)/4 := by
    rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, abs_le]
    have hl := mul_nonneg hr hδ.1
    have hu := mul_le_mul_of_nonneg_left hδ.2 hr
    have hv := abs_le.mp hV
    have hq := abs_le.mp hQ
    have he := congrArg (fun z => (r:ℝ)*z) hid
    constructor <;> linarith
  have hdist : ((n-S (S (S (2*m))) : ℕ) : ℝ) ≤ 16 := by exact_mod_cast
    (show n-S (S (S (2*m))) ≤ 16 by omega)
  have hchange := mul_le_mul_of_nonneg_left (discrepancy_change hK hlo) hr
  linarith only [hchange,hb,mul_le_mul_of_nonneg_left hdist hr,
    (Nat.cast_le (α := ℝ)).mpr hm]

lemma affine_to_limit (f : ℕ → ℝ)
    (h : ∀ r : ℕ, ∃ C : ℝ, ∀ n : ℕ, (r:ℝ) * |f n| ≤ n+C) :
    Tendsto (fun n => f n / (n:ℝ)) atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  have hr' : 0 < (r:ℝ) := (by positivity : (0:ℝ)<2/ε).trans hr
  obtain ⟨C,hC⟩ := h r
  obtain ⟨N,hN⟩ := exists_nat_gt |C|
  refine ⟨N,fun n hn => ?_⟩
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  have hn0 := (abs_nonneg C).trans_lt hn'
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn0]
  apply (div_lt_iff₀ hn0).mpr
  apply (mul_lt_mul_iff_right₀ hr').mp
  linarith only [hC n,(le_abs_self C).trans_lt hn',
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hr) hn0]

/-- The unmarked window test uses only the odd positions relative to
each starting offset. For fixed parameters the tests are finite. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ m d : ℕ, ∃ b : Fin m → ℤ, 0 < ∑ j, b j ∧
    let expand := fun (w : List ℕ) (p : Fin 2) =>
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1)
    let grow := fun (k : ℕ) (u : Fin k → Fin 2) (p : Fin d → Fin 2) =>
      (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)
    (∀ u : Fin 2 → Fin 2, ∀ p : Fin d → Fin 2, 2*m ≤ (grow 2 u p).length) ∧
    ∀ u : Fin 4 → Fin 2, ∀ p : Fin d → Fin 2,
      let W := grow 4 u p
      ∀ c < W.length+1, c+2*m ≤ W.length →
        let X := fun i : ℕ => W.getD (c+i) 1
        (r:ℤ) * |∑ j, b j * (-1:ℤ)^(∑ i ∈ range j.val, X (2*i+1))| ≤ ∑ j, b j

/-- The marked test adds one sign from the even position. It can
use different lengths, depths and coefficients. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ m d : ℕ, ∃ b : Fin m → ℤ, 0 < ∑ j, b j ∧
    let expand := fun (w : List ℕ) (p : Fin 2) =>
      (List.range w.length).flatMap fun i => List.replicate (w.getD i 1) ((p.val+i)%2+1)
    let grow := fun (k : ℕ) (u : Fin k → Fin 2) (p : Fin d → Fin 2) =>
      (List.ofFn p).foldl expand (List.ofFn fun i => (u i).val+1)
    (∀ u : Fin 2 → Fin 2, ∀ p : Fin d → Fin 2, 2*m ≤ (grow 2 u p).length) ∧
    ∀ u : Fin 4 → Fin 2, ∀ p : Fin d → Fin 2,
      let W := grow 4 u p
      ∀ c < W.length+1, c+2*m ≤ W.length →
        let X := fun i : ℕ => W.getD (c+i) 1
        (r:ℤ) * |∑ j, b j * (-1:ℤ)^((∑ i ∈ range j.val, X (2*i+1)) + X (2*j.val))| ≤ ∑ j, b j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088568.main := by
  intro h₁ h₂ K hK
  apply affine_to_limit
  intro r
  obtain ⟨C,hC⟩ := finite_test (fun _ => 0) h₁ hK r
  obtain ⟨D,hD⟩ := finite_test id h₂ hK r
  exact combine_bounds hK r C D hC hD

end OMA.R_oeis_a088568_R2
