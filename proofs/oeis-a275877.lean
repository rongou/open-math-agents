import OMAStatements.S_oeis_a275877

open OMA.S_oeis_a275877 Finset
namespace Aux

lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma v_next (n : ℕ) : v n = next (tab n) := by
  rw [v, tab]
  change (tab n ++ [next (tab n)])[n]?.getD 0 = _
  rw [List.getElem?_append_right (by simp [tab_length]), tab_length, Nat.sub_self]
  rfl

lemma tab_get (n j : ℕ) (h : j < n) : (tab n).getD j 0 = v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (show j ≤ n by omega) with hj | he
    · rw [tab]
      change (tab n ++ [next (tab n)])[j]?.getD 0 = _
      rw [List.getElem?_append_left (by simpa [tab_length] using hj)]
      exact ih hj
    · subst j
      rfl

lemma v_spec (n : ℕ) :
    (∀ j < n, SameLine (pos j) (pos n) → v j ≠ v n) ∧
    (∀ m : ℕ, 0 < m → m < v n → ∃ j < n, SameLine (pos j) (pos n) ∧ v j = m) := by
  classical
  let s : Set ℕ := {m | 0 < m ∧ ∀ j < n, SameLine (pos j) (pos n) → v j ≠ m}
  have he : v n = sInf s := by
    rw [v_next]
    unfold next
    simp only [tab_length]
    congr 1
    ext m
    simp only [s, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hp, hh⟩ <;> refine ⟨hp, fun j hj hl => ?_⟩
    · rw [← tab_get n j hj]; exact hh j hj hl
    · rw [tab_get n j hj]; exact hh j hj hl
  have hn : s.Nonempty := by
    let b := (Finset.range n).sup v
    refine ⟨b+1, by omega, ?_⟩
    intro j hj _ h
    have hh : v j ≤ b := Finset.le_sup (f := v) (Finset.mem_range.mpr hj)
    omega
  refine ⟨(he ▸ Nat.sInf_mem hn : v n ∈ s).2, ?_⟩
  intro m hm hlt
  by_contra h
  have hs : m ∈ s := ⟨hm, fun j hj hl hv => h ⟨j, hj, hl, hv⟩⟩
  have := Nat.sInf_le hs
  omega

lemma same_color {i j : ℕ} (h : v i = v j) (hl : SameLine (pos i) (pos j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((v_spec j).1 i hij hl h).elim
  · exact hij
  · have hs : SameLine (pos j) (pos i) := by simpa only [SameLine, eq_comm] using hl
    exact ((v_spec i).1 j hij hs h.symm).elim

lemma moves_step (R : ℕ) : moves (R+1) = moves R ++ List.replicate (R/2+1) (dir R) := by
  simp [moves, List.range_succ]

lemma moves_take (R T k : ℕ) (h : R ≤ T) (hk : k ≤ (moves R).length) :
    (moves T).take k = (moves R).take k := by
  induction T with
  | zero =>
    have : R = 0 := by omega
    subst R
    rfl
  | succ T ih =>
    rcases lt_or_eq_of_le h with hlt | he
    · have heq := ih (by omega)
      have hl : k ≤ (moves T).length := by
        have hh := congrArg List.length heq
        simp only [List.length_take] at hh
        omega
      rw [moves_step, List.take_append_of_le_length hl, heq]
    · rw [he]

lemma moves_length_ge (R : ℕ) : R ≤ (moves R).length := by
  induction R with
  | zero => omega
  | succ R ih => simp only [moves_step, List.length_append, List.length_replicate]; omega

lemma pos_take (R k : ℕ) (hk : k ≤ (moves R).length) : pos k = ((moves R).take k).sum := by
  unfold pos
  have ho : k ≤ (moves (2*k+2)).length := le_trans (by omega) (moves_length_ge _)
  rcases le_total R (2*k+2) with h | h
  · rw [moves_take R _ k h hk]
  · rw [moves_take _ R k h ho]

lemma pos_run (R d : ℕ) (hd : d ≤ R/2+1) :
    pos ((moves R).length+d) = (moves R).sum + d • dir R := by
  have h : (moves R).length + d ≤ (moves (R+1)).length := by
    simpa [moves_step] using hd
  rw [pos_take _ _ h, moves_step, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_replicate, min_eq_left hd, List.sum_append, List.sum_replicate]

def lens (R : ℕ) : ℤ := (moves R).length

def coords (R : ℕ) : ℤ × ℤ := (moves R).sum

lemma pos_at (R n : ℕ) (hd : lens R ≤ n) (hD : (n:ℤ) ≤ lens R + ((R/2+1 : ℕ) : ℤ)) :
    pos n = coords R + ((n:ℤ)-lens R) • dir R := by
  unfold lens at hd hD ⊢
  let d := n - (moves R).length
  have he : (moves R).length + d = n := by dsimp [d]; omega
  have hcast : (d:ℤ) = (n:ℤ) - ((moves R).length:ℕ) := by omega
  rw [← hcast]
  simpa [coords, he] using pos_run R d (by omega)

lemma lens_step (R : ℕ) : lens (R+1) = lens R + ((R/2+1 : ℕ) : ℤ) := by
  simp [lens, moves_step]

lemma coords_step (R : ℕ) : coords (R+1) = coords R + (R/2+1) • dir R := by
  simp [coords, moves_step, List.sum_replicate]

lemma dd0 (a : ℕ) : dir (4*a) = (1,0) := by simp [dir]
lemma dd1 (a : ℕ) : dir (4*a+1) = (0,1) := by
  have h : (4*a+1)%4 = 1 := by omega
  simp [dir, h]
lemma dd2 (a : ℕ) : dir (4*a+2) = (-1,0) := by
  have h : (4*a+2)%4 = 2 := by omega
  simp [dir, h]
lemma dd3 (a : ℕ) : dir (4*a+3) = (0,-1) := by
  have h : (4*a+3)%4 = 3 := by omega
  simp [dir, h]

lemma lens_four (a : ℕ) : lens (4*a) = 4*(a:ℤ)^2+2*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 4*(a+1) = 4*a+1+1+1+1 by omega, lens_step, lens_step, lens_step, lens_step, ih]
    simp only [show (4*a+1+1+1)/2+1 = 2*a+2 by omega, show (4*a+1+1)/2+1 = 2*a+2 by omega,
      show (4*a+1)/2+1 = 2*a+1 by omega, show (4*a)/2+1 = 2*a+1 by omega]
    push_cast
    ring

lemma coords_four (a : ℕ) : coords (4*a) = (-(a:ℤ),-(a:ℤ)) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 4*(a+1) = 4*a+1+1+1+1 by omega, coords_step, coords_step, coords_step, coords_step, ih]
    simp only [show (4*a+1+1+1)/2+1 = 2*a+2 by omega, show (4*a+1+1)/2+1 = 2*a+2 by omega,
      show (4*a+1)/2+1 = 2*a+1 by omega, show (4*a)/2+1 = 2*a+1 by omega]
    rw [show 4*a+1+1+1 = 4*a+3 by omega, show 4*a+1+1 = 4*a+2 by omega, dd0, dd1, dd2, dd3]
    apply Prod.ext <;> simp <;> omega

def lo (r : ℤ) : ℤ := (2*r-1)^2

def cell (r d : ℤ) : ℤ × ℤ :=
  if d < 2*r then (r,1-r+d)
  else if d < 4*r then (3*r-1-d,r)
  else if d < 6*r then (-r,5*r-1-d)
  else (d-7*r+1,-r)

lemma pos_cell' (n a : ℕ) (r : ℤ) (hr : r = (a:ℤ)+1)
    (hl : lo r ≤ n) (hh : (n:ℤ) < lo r + 8*r) : pos n = cell r ((n:ℤ)-lo r) := by
  have l1 : lens (4*a+1) = lo r := by
    rw [lens_step, lens_four, show (4*a)/2+1 = 2*a+1 by omega, lo, hr]
    push_cast
    ring
  have l2 : lens (4*a+2) = lo r+2*r-1 := by
    rw [show 4*a+2 = 4*a+1+1 by omega, lens_step, l1]; omega
  have l3 : lens (4*a+3) = lo r+4*r-1 := by
    rw [show 4*a+3 = 4*a+2+1 by omega, lens_step, l2]; omega
  have l4 : lens (4*(a+1)) = lo r+6*r-1 := by
    rw [show 4*(a+1) = 4*a+3+1 by omega, lens_step, l3]; omega
  have c1 : coords (4*a+1) = (r,1-r) := by
    rw [coords_step, coords_four, dd0, show (4*a)/2+1 = 2*a+1 by omega]
    apply Prod.ext <;> simp <;> omega
  have c2 : coords (4*a+2) = (r,r) := by
    rw [show 4*a+2 = 4*a+1+1 by omega, coords_step, c1, dd1]
    apply Prod.ext <;> simp <;> omega
  have c3 : coords (4*a+3) = (-r,r) := by
    rw [show 4*a+3 = 4*a+2+1 by omega, coords_step, c2, dd2]
    apply Prod.ext <;> simp <;> omega
  have c4 : coords (4*(a+1)) = (-r,-r) := by rw [coords_four, hr, Nat.cast_add, Nat.cast_one]
  unfold cell
  split_ifs
  · rw [pos_at (4*a+1) n (by rw [l1]; omega) (by rw [l1]; omega), c1, l1, dd1]
    apply Prod.ext <;> simp
  · rw [pos_at (4*a+2) n (by rw [l2]; omega) (by rw [l2]; omega), c2, l2, dd2]
    apply Prod.ext <;> simp <;> omega
  · rw [pos_at (4*a+3) n (by rw [l3]; omega) (by rw [l3]; omega), c3, l3, dd3]
    apply Prod.ext <;> simp <;> omega
  · rw [pos_at (4*(a+1)) n (by rw [l4]; omega) (by rw [l4]; omega), c4, l4, dd0]
    apply Prod.ext <;> simp <;> omega

lemma pos_cell (n : ℕ) (r : ℤ) (hr : 0 < r) (hl : lo r ≤ n) (hh : (n:ℤ) < lo r + 8*r) :
    pos n = cell r ((n:ℤ)-lo r) := by
  exact pos_cell' n (r.toNat-1) r (by omega) hl hh

def rad (n : ℕ) : ℤ := ((Nat.sqrt n + 1) / 2 : ℕ)

lemma shell (n : ℕ) (hn : n ≠ 0) : 0 < rad n ∧ lo (rad n) ≤ n ∧ (n : ℤ) < lo (rad n + 1) := by
  have h0 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have h1 : (↑(Nat.sqrt n) : ℤ)^2 ≤ (n : ℤ) := by exact_mod_cast Nat.sqrt_le' n
  have h2 : (n : ℤ) < ((↑(Nat.sqrt n) : ℤ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hr : 2 * rad n - 1 ≤ (Nat.sqrt n : ℤ) ∧ (Nat.sqrt n : ℤ) ≤ 2 * rad n ∧ 0 < rad n := by
    unfold rad
    omega
  refine ⟨hr.2.2, le_trans ?_ h1, lt_of_lt_of_le h2 ?_⟩
  · unfold lo
    gcongr <;> omega
  · unfold lo
    gcongr <;> omega

lemma width (r : ℤ) : lo (r+1) = lo r + 8*r := by unfold lo; ring

lemma mono_lo {a b : ℤ} (ha : 0 < a) (hab : a ≤ b) : lo a ≤ lo b := by
  unfold lo
  gcongr <;> omega

lemma cell_bound (r d : ℤ) (hr : 0 < r) (hd : 0 ≤ d) (hD : d < 8*r) :
    -r ≤ (cell r d).1 ∧ (cell r d).1 ≤ r ∧ -r ≤ (cell r d).2 ∧ (cell r d).2 ≤ r := by
  unfold cell
  split_ifs <;> dsimp <;> omega

def code (r : ℤ) (w : Bool) : ℕ := (lo r + (if w then 5*r-1 else r-1)).toNat

lemma code_cast (r : ℤ) (w : Bool) (hr : 0 < r) :
    (code r w : ℤ) = lo r + (if w then 5*r-1 else r-1) := by
  unfold code
  apply Int.toNat_of_nonneg
  have := sq_nonneg (2*r-1)
  unfold lo
  split_ifs <;> omega

lemma code_shell (r : ℤ) (w : Bool) (hr : 0 < r) :
    lo r ≤ code r w ∧ (code r w : ℤ) < lo (r+1) := by
  have h := code_cast r w hr
  rw [width]
  cases w <;> simp at h <;> omega

lemma code_cell (r : ℤ) (w : Bool) (hr : 0 < r) :
    pos (code r w) = (if w then -r else r, 0) := by
  obtain ⟨hl, hh⟩ := code_shell r w hr
  rw [pos_cell _ r hr hl (by rwa [← width]), code_cast r w hr]
  cases w <;> simp only [Bool.false_eq_true, if_false, if_true, add_sub_cancel_left] <;>
    unfold cell <;> split_ifs <;> apply Prod.ext <;> dsimp <;> omega

abbrev direct (x y : ℤ) : Prop := |y| ≤ |x| ∧ ((0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y))
def far (x y : ℤ) : ℤ := if 0 ≤ x then x + |y| else x - |y|
def X (j : ℕ) := (pos j).1
def Y (j : ℕ) := (pos j).2

lemma before_axis (j : ℕ) (r : ℤ) (w : Bool) (hr : 0 < r) (hj : j < code r w) :
    |X j| ≤ r ∧ |Y j| ≤ r ∧ (X j = (if w then -r else r) → direct (X j) (Y j)) := by
  by_cases h0 : j = 0
  · subst j
    norm_num [X, Y, pos]
    cases w <;> simp <;> omega
  obtain ⟨hs, hl, hh⟩ := shell j h0
  obtain ⟨_, hhi⟩ := code_shell r w hr
  have hsr : rad j ≤ r := by
    by_contra hn
    have := mono_lo (a := r+1) (b := rad j) (by omega) (by omega)
    omega
  rw [width] at hh
  have hab := cell_bound (rad j) ((j : ℤ) - lo (rad j)) hs (by omega) (by omega)
  have hp := pos_cell j (rad j) hs hl hh
  have hx : X j = (cell (rad j) ((j : ℤ) - lo (rad j))).1 := congrArg Prod.fst hp
  have hy : Y j = (cell (rad j) ((j : ℤ) - lo (rad j))).2 := congrArg Prod.snd hp
  obtain ⟨hxl,hxh,hyl,hyh⟩ := hab
  rw [← hx] at hxl hxh
  rw [← hy] at hyl hyh
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  intro he
  have hsr' : rad j = r := by cases w <;> simp at he <;> omega
  have hcd := code_cast r w hr
  rw [hsr'] at hx hy
  simp only [cell] at hx hy
  have hd : |X j| = r := by cases w <;> simp [he, abs_of_pos hr]
  refine ⟨by rw [hd]; exact abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  cases w <;> simp at he hcd <;> split_ifs at hx hy <;> dsimp at hx hy <;> omega

lemma blockers (j : ℕ) (r : ℤ) (w : Bool) (hr : 0 < r) (hj : j < code r w)
    (hnx : X j ≠ 0) (hny : Y j ≠ 0) (hl : SameLine (pos j) (pos (code r w))) :
    (direct (X j) (Y j) ∧ (if w then -r else r) = X j) ∨ (if w then -r else r) = far (X j) (Y j) := by
  obtain ⟨hx,hy,hd⟩ := before_axis j r w hr hj
  rw [code_cell r w hr] at hl
  change X j = _ ∨ Y j = _ ∨ X j - Y j = _ ∨ X j + Y j = _ at hl
  simp only [add_zero, sub_zero] at hl
  rcases hl with hl | hl | hl | hl
  · exact Or.inl ⟨hd hl, hl.symm⟩
  · exact (hny hl).elim
  all_goals
    have hxx := abs_le.mp hx
    have hyy := abs_le.mp hy
    right
    unfold far
    simp only [abs_eq_max_neg, max_def]
    cases w <;> simp at hl ⊢ <;> split_ifs <;> omega

def tent (k t : ℤ) := max (k - |t|) 0
def reward (k t : ℤ) := 2 * tent (3*k) t + tent k t
def price (k x y : ℤ) := 2 * tent k x + (2 * tent (2*k) y + 4 * tent k y) + 4 * tent k (x+y)

lemma nonneg_t (k t : ℤ) : 0 ≤ tent k t := le_max_right _ _
lemma nonneg_r (k t : ℤ) : 0 ≤ reward k t := by unfold reward; linarith [nonneg_t (3*k) t, nonneg_t k t]

set_option maxHeartbeats 6000000 in
lemma point (k x y : ℤ) (hk : 0 ≤ k) :
    (if direct x y then reward k x else 0) + reward k (far x y) ≤ price k x y := by
  unfold direct far reward price tent
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

lemma zero_t {k t : ℤ} (h : k ≤ |t|) : tent k t = 0 := max_eq_right (sub_nonpos.mpr h)

lemma tot (k : ℕ) : ∑ t ∈ Icc (-(k : ℤ)) (k : ℤ), tent k t = (k : ℤ)^2 := by
  induction k with
  | zero => simp [tent]
  | succ k ih =>
    let A := Icc (-(k : ℤ)) (k : ℤ)
    let B := Icc (-(k+1 : ℤ)) (k+1 : ℤ)
    have hab : A ⊆ B := by simp [A, B, Finset.subset_iff]; omega
    have hc : (A.card : ℤ) = 2*(k : ℤ)+1 := by simp [A, Int.card_Icc]; omega
    have hzero : ∀ t ∈ B, t ∉ A → tent (k+1 : ℤ) t = 0 := by
      intro t _ ht
      apply zero_t
      have : ¬ |t| ≤ (k : ℤ) := fun h => ht (mem_Icc.mpr (abs_le.mp h))
      omega
    have hf : ∀ t ∈ A, tent (k+1 : ℤ) t = tent k t + 1 := by
      intro t ht
      have ha : |t| ≤ (k : ℤ) := abs_le.mpr (mem_Icc.mp ht)
      simp only [tent, max_eq_left (show 0 ≤ (k : ℤ) - |t| by omega),
        max_eq_left (show 0 ≤ (k+1 : ℤ) - |t| by omega)]
      omega
    push_cast
    change ∑ t ∈ B, tent (k+1 : ℤ) t = _
    rw [← sum_subset hab hzero, sum_congr rfl hf, sum_add_distrib]
    change (∑ t ∈ A, tent k t) + _ = _
    rw [show (∑ t ∈ A, tent k t) = (k : ℤ)^2 from ih]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [hc]
    ring

lemma mass (k : ℕ) (s : Finset ℤ) : ∑ t ∈ s, tent k t ≤ (k : ℤ)^2 := by
  let A := Icc (-(k : ℤ)) (k : ℤ)
  have hzero : ∀ t ∈ s, t ∉ s ∩ A → tent k t = 0 := by
    intro t ht h
    apply zero_t
    have : ¬ |t| ≤ (k : ℤ) := fun hh => h (mem_inter.mpr ⟨ht, mem_Icc.mpr (abs_le.mp hh)⟩)
    omega
  rw [← sum_subset inter_subset_left hzero, ← tot k]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun t _ _ => nonneg_t k t)

lemma mass_inj {s : Finset ℕ} {f : ℕ → ℤ} (hf : Set.InjOn f ↑s) (k : ℕ) :
    ∑ i ∈ s, tent k (f i) ≤ (k : ℤ)^2 := by
  rw [← sum_image hf]
  exact mass k _

lemma reward_total (k : ℕ) : ∑ t ∈ Icc (-(3*(k : ℤ))) (3*(k : ℤ)), reward k t = 19*(k : ℤ)^2 := by
  let A := Icc (-(k : ℤ)) (k : ℤ)
  let B := Icc (-(3*(k : ℤ))) (3*(k : ℤ))
  have hA : A ⊆ B := by simp [A, B, Finset.subset_iff]; omega
  have hzero : ∀ t ∈ B, t ∉ A → tent k t = 0 := by
    intro t _ ht
    apply zero_t
    have : ¬ |t| ≤ (k : ℤ) := fun h => ht (mem_Icc.mpr (abs_le.mp h))
    omega
  have hB := tot (3*k)
  push_cast at hB
  change (∑ t ∈ B, tent (3*(k : ℤ)) t) = _ at hB
  change (∑ t ∈ B, reward k t) = _
  simp only [reward, sum_add_distrib, ← mul_sum]
  rw [hB, ← sum_subset hA hzero]
  change 2 * (3*(k : ℤ))^2 + (∑ t ∈ A, tent k t) = _
  rw [show (∑ t ∈ A, tent k t) = (k : ℤ)^2 from tot k]
  ring

lemma no_cover (X Y : ℕ → ℤ) (S : Set ℕ) (ix : Set.InjOn X S) (iy : Set.InjOn Y S)
    (is : Set.InjOn (fun j => X j + Y j) S) (b : ℕ)
    (cover : ∀ t : ℤ, (b : ℤ) < |t| → ∃ j ∈ S, (direct (X j) (Y j) ∧ t = X j) ∨ t = far (X j) (Y j)) : False := by
  classical
  let k : ℕ := 20*b+10
  let B := Icc (-(3*(k : ℤ))) (3*(k : ℤ))
  let T := B.filter (fun t => (b : ℤ) < |t|)
  let U := B.filter (fun t => ¬ (b : ℤ) < |t|)
  have hcover (t : T) := cover t (mem_filter.mp t.property).2
  choose f hfS hf using hcover
  let s := T.attach.image f
  have hs : (↑s : Set ℕ) ⊆ S := by
    intro j hj
    obtain ⟨t, _, rfl⟩ := mem_image.mp (show j ∈ s from hj)
    exact hfS t
  let D := s.filter (fun j => direct (X j) (Y j))
  let F := fun j => far (X j) (Y j)
  let R := reward (k : ℤ)
  have hsub : T ⊆ D.image X ∪ s.image F := by
    intro t ht
    let tt : T := ⟨t, ht⟩
    have hmem : f tt ∈ s := mem_image.mpr ⟨tt, mem_attach _ _, rfl⟩
    rcases hf tt with ⟨hd, he⟩ | he
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_, mem_filter.mpr ⟨hmem, hd⟩, he.symm⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_, hmem, he.symm⟩))
  have hT : ∑ t ∈ T, R t ≤ ∑ j ∈ s, price k (X j) (Y j) := by
    calc
      _ ≤ ∑ t ∈ D.image X ∪ s.image F, R t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => nonneg_r _ t)
      _ ≤ (∑ t ∈ D.image X, R t) + ∑ t ∈ s.image F, R t := by
        linarith [sum_union_inter (s₁ := D.image X) (s₂ := s.image F) (f := R),
          sum_nonneg (s := D.image X ∩ s.image F) (fun t _ => nonneg_r k t)]
      _ ≤ (∑ j ∈ D, R (X j)) + ∑ j ∈ s, R (F j) :=
        add_le_add (sum_image_le_of_nonneg (fun t _ => nonneg_r _ t))
          (sum_image_le_of_nonneg (fun t _ => nonneg_r _ t))
      _ ≤ _ := by
        change (∑ j ∈ s with direct (X j) (Y j), R (X j)) + _ ≤ _
        rw [sum_filter, ← sum_add_distrib]
        exact sum_le_sum (fun j _ => point k (X j) (Y j) (by omega))
  have hp : ∑ j ∈ s, price k (X j) (Y j) ≤ 18*(k : ℤ)^2 := by
    have hx := mass_inj (ix.mono hs) k
    have hy := mass_inj (iy.mono hs) (2*k)
    have hy' := mass_inj (iy.mono hs) k
    have hxy := mass_inj (is.mono hs) k
    push_cast at hy
    simp only [price, sum_add_distrib, ← mul_sum]
    linarith
  have hc : (U.card : ℤ) ≤ 2*(b : ℤ)+1 := by
    have hu : U ⊆ Icc (-(b : ℤ)) (b : ℤ) := by
      intro t ht
      exact mem_Icc.mpr (abs_le.mp (le_of_not_gt (mem_filter.mp ht).2))
    have h := card_le_card hu
    have he : ((Icc (-(b : ℤ)) (b : ℤ)).card : ℤ) = 2*(b : ℤ)+1 := by simp [Int.card_Icc]; omega
    exact le_trans (by exact_mod_cast h) he.le
  have hu : ∑ t ∈ U, R t ≤ (2*(b : ℤ)+1)*(7*(k : ℤ)) := by
    calc
      _ ≤ ∑ _t ∈ U, 7*(k : ℤ) := by
        apply sum_le_sum
        intro t _
        change reward k t ≤ _
        unfold reward tent
        have := abs_nonneg t
        simp only [max_def]
        split_ifs <;> omega
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by omega)
  have ht := sum_filter_add_sum_filter_not B (fun t => (b : ℤ) < |t|) R
  change (∑ t ∈ T, R t) + (∑ t ∈ U, R t) = _ at ht
  rw [show (∑ t ∈ B, R t) = 19*(k : ℤ)^2 from reward_total k] at ht
  have hgap : (2*(b : ℤ)+1)*(7*(k : ℤ)) < (k : ℤ)^2 := by
    have h : (2*(b : ℤ)+1)*7 < (k : ℤ) := by dsimp [k]; omega
    nlinarith [mul_lt_mul_of_pos_right h (show 0 < (k : ℤ) by dsimp [k]; omega)]
  linarith

lemma bounded_rows (m : ℕ) (h : ∀ q : ℕ, 0 < q → q < m → ∃ k, Y k = 0 ∧ v k = q) :
    ∃ b : ℕ, ∀ q : ℕ, 0 < q → q < m → ∃ k, k ≤ b ∧ Y k = 0 ∧ v k = q := by
  classical
  choose f hf using h
  let F : ℕ → ℕ := fun n => if hn : 0 < n ∧ n < m then f n hn.1 hn.2 else 0
  refine ⟨(Finset.range m).sup F, ?_⟩
  intro q hp hq
  refine ⟨f q hp hq, ?_, hf q hp hq⟩
  have hF : F q = f q hp hq := dif_pos ⟨hp,hq⟩
  rw [← hF]
  exact Finset.le_sup (f := F) (Finset.mem_range.mpr hq)

lemma zero_col (m : ℕ) : ∃ c : ℕ, ∀ j, v j = m → X j = 0 → |Y j| ≤ (c : ℤ) := by
  by_cases hz : ∃ j, v j = m ∧ X j = 0
  · obtain ⟨i, hi, hx⟩ := hz
    refine ⟨(Y i).natAbs, ?_⟩
    intro j hj hy
    have : j = i := same_color (hj.trans hi.symm) (Or.inl (hy.trans hx.symm))
    subst j
    simp
  · exact ⟨0, fun j hj hx => (hz ⟨j,hj,hx⟩).elim⟩

lemma step_hit (m : ℕ) (hm0 : 0 < m) (h : ∀ q : ℕ, 0 < q → q < m → ∃ k, Y k = 0 ∧ v k = q) :
    ∃ k, Y k = 0 ∧ v k = m := by
  classical
  by_contra hm
  obtain ⟨b, hb⟩ := bounded_rows m h
  obtain ⟨c, hc⟩ := zero_col m
  let S : Set ℕ := {j | v j = m}
  have ix : Set.InjOn X S := fun i hi j hj hh => same_color (hi.trans hj.symm) (Or.inl hh)
  have iy : Set.InjOn Y S := fun i hi j hj hh => same_color (hi.trans hj.symm) (Or.inr (Or.inl hh))
  have is : Set.InjOn (fun j => X j + Y j) S :=
    fun i hi j hj hh => same_color (hi.trans hj.symm) (Or.inr (Or.inr (Or.inr hh)))
  apply no_cover X Y S ix iy is (b+c)
  intro t ht
  let r := |t|
  let w := decide (t < 0)
  have hbc : (b : ℤ) + c < r := by simpa [r] using ht
  have hr : 0 < r := by omega
  have he : (if w then -r else r) = t := by
    dsimp [w, r]
    simp only [decide_eq_true_eq, abs_eq_max_neg, max_def]
    split_ifs <;> omega
  have hrc : r ≤ (code r w : ℤ) := by
    have hlow : r ≤ lo r := by unfold lo; nlinarith [sq_nonneg (2*r-2)]
    exact le_trans hlow (code_shell r w hr).1
  have hz : Y (code r w) = 0 := congrArg Prod.snd (code_cell r w hr)
  have hbig : m < v (code r w) := by
    have hv0 : 0 < v (code r w) := by
      rw [v_next]
      unfold next
      have hn : ({a : ℕ | 0 < a ∧ ∀ j < (tab (code r w)).length,
        SameLine (pos j) (pos (tab (code r w)).length) → (tab (code r w)).getD j 0 ≠ a} : Set ℕ).Nonempty := by
        let l := tab (code r w)
        let B := (Finset.range l.length).sup (fun j => l.getD j 0)
        refine ⟨B+1, by omega, ?_⟩
        intro j hj _ hh
        have hle : l.getD j 0 ≤ B := Finset.le_sup (f := fun j => l.getD j 0) (Finset.mem_range.mpr hj)
        change l.getD j 0 = B+1 at hh
        omega
      exact (Nat.sInf_mem hn).1
    rcases lt_trichotomy (v (code r w)) m with hlt | heq | hgt
    · obtain ⟨k,hk,hky,hke⟩ := hb _ hv0 hlt
      have hlt' : k < code r w := by omega
      have hline : SameLine (pos k) (pos (code r w)) := Or.inr (Or.inl (hky.trans hz.symm))
      exact (((v_spec _).1 _ hlt' hline) hke).elim
    · exact (hm ⟨_, hz, heq⟩).elim
    · exact hgt
  obtain ⟨j, hj, hline, hlabel⟩ := (v_spec _).2 m hm0 hbig
  have hny : Y j ≠ 0 := fun hzero => hm ⟨j, hzero, hlabel⟩
  have hnx : X j ≠ 0 := by
    intro hzero
    have hbound := hc j hlabel hzero
    rw [code_cell _ _ hr] at hline
    change X j = _ ∨ Y j = _ ∨ X j - Y j = _ ∨ X j + Y j = _ at hline
    simp only [he, hzero, zero_add, zero_sub, add_zero, sub_zero] at hline
    rcases hline with hline | hline | hline | hline
    · exact (by rw [← hline, abs_zero] at ht; omega : False)
    · exact hny hline
    · have hneg : Y j = -t := by omega
      rw [hneg, abs_neg] at hbound
      omega
    · rw [hline] at hbound
      omega
  have hproj := blockers j r w hr hj hnx hny hline
  rw [he] at hproj
  exact ⟨j, hlabel, hproj⟩

lemma hit (m : ℕ) : 0 < m → ∃ k, Y k = 0 ∧ v k = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    exact step_hit m hm (fun q hq hqm => ih q hqm hq)

end Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a275877.main := by
  intro m hm
  obtain ⟨k, hk, hv⟩ := Aux.hit m hm
  refine ⟨k, ⟨hk,hv⟩, ?_⟩
  rintro j ⟨hj,hjv⟩
  exact Aux.same_color (hjv.trans hv.symm) (Or.inr (Or.inl (hj.trans hk.symm)))