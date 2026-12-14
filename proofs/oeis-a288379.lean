import OMAStatements.S_oeis_a288379

namespace OMA.S_oeis_a288379

open Filter Topology List





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem a5 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · exact h1 l (ih l (by omega))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- The rule 1 -> 10 reads its letter alone, so the pass restarts at every letter 1. -/
lemma a6 (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine a5 (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 0 :: 0 :: 1 :: step (l ++ 1 :: w) = 0 :: 0 :: 0 :: 1 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro l ih w
    show 1 :: 0 :: step (l ++ 1 :: w) = 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: w) = 0 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: w) = (x + 2) :: step l ++ step (1 :: w)
    rw [ih]
    rfl

lemma a7 (t : List ℕ) : ∃ r, step (0 :: t) = 0 :: r := by
  rcases t with _ | ⟨y, t⟩
  · exact ⟨[], rfl⟩
  · rcases y with _ | _ | y
    · exact ⟨0 :: 0 :: 1 :: step t, rfl⟩
    · exact ⟨step (1 :: t), rfl⟩
    · exact ⟨step ((y + 2) :: t), rfl⟩

/-- A pass maps a prefix of a word to a prefix of its image: a lone final 0 is copied, and
00 -> 0001 begins with 0. -/
lemma a8 (u : List ℕ) : ∀ t, step u <+: step (u ++ t) := by
  refine a5 (P := fun u => ∀ t, step u <+: step (u ++ t)) ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro t
    exact nil_prefix
  · intro l ih t
    obtain ⟨r, hr⟩ := ih t
    exact ⟨r, by
      show 0 :: 0 :: 0 :: 1 :: (step l ++ r) = 0 :: 0 :: 0 :: 1 :: step (l ++ t)
      rw [hr]⟩
  · intro l ih t
    obtain ⟨r, hr⟩ := ih t
    exact ⟨r, by
      show 1 :: 0 :: (step l ++ r) = 1 :: 0 :: step (l ++ t)
      rw [hr]⟩
  · intro t
    obtain ⟨r, hr⟩ := a7 t
    exact ⟨r, by
      show 0 :: r = step (0 :: t)
      rw [hr]⟩
  · intro y l ih t
    obtain ⟨r, hr⟩ := ih t
    exact ⟨r, by
      show 0 :: (step ((y + 1) :: l) ++ r) = 0 :: step ((y + 1) :: l ++ t)
      rw [hr]⟩
  · intro x l ih t
    obtain ⟨r, hr⟩ := ih t
    exact ⟨r, by
      show (x + 2) :: (step l ++ r) = (x + 2) :: step (l ++ t)
      rw [hr]⟩

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def a9 (k : ℕ) : List ℕ := 1 :: replicate k 0

/-- The word of a list of tokens. -/
def z0 (s : List ℕ) : List ℕ := s.flatMap a9

/-- The images of the tokens: 1 -> 10, 10 -> 100, 100 -> 10000.1, 1000 -> 10000.10,
10000 -> 10000.1000.1. -/
def z1 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [4, 0]
  | 3 => [4, 1]
  | _ => [4, 3, 0]

/-- The token morphism. -/
def z2 (s : List ℕ) : List ℕ := s.flatMap z1

/-- All tokens are 0, 1, 2, 3 or 4. -/
def z3 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma z4 (k : ℕ) (s : List ℕ) : z0 (k :: s) = a9 k ++ z0 s := by
  simp [z0]

lemma z5 (u v : List ℕ) : z0 (u ++ v) = z0 u ++ z0 v := by
  simp [z0]

lemma z6 (k : ℕ) (s : List ℕ) : z2 (k :: s) = z1 k ++ z2 s := by
  simp [z2]

lemma z7 (u v : List ℕ) : z2 (u ++ v) = z2 u ++ z2 v := by
  simp [z2]

lemma z8 (k : ℕ) : z2 [k] = z1 k := by
  simp [z2]

lemma z9 (k : ℕ) : z3 (z1 k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [z1] at hx <;> omega

lemma x0 (s : List ℕ) : z3 (z2 s) := by
  intro x hx
  simp only [z2, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact z9 k x hk

lemma x1 {k : ℕ} {s : List ℕ} (h : z3 (k :: s)) : k ≤ 4 ∧ z3 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma x2 {x : ℕ} (hx : x ≤ 4) : z3 [x] := by
  intro y hy
  simp at hy
  omega

lemma x3 {u v : List ℕ} (hu : z3 u) (hv : z3 v) : z3 (u ++ v) := by
  intro x hx
  rcases mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

lemma x4 (u s : List ℕ) : step (u ++ z0 s) = step u ++ step (z0 s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show z0 [] = [] from rfl, append_nil, show step [] = [] from rfl,
      append_nil]
  · rw [z4, show a9 j ++ z0 s = 1 :: (replicate j 0 ++ z0 s) from rfl,
      a6]

lemma x5 (k : ℕ) (hk : k ≤ 4) : step (a9 k) = z0 (z1 k) := by
  interval_cases k <;> rfl

lemma x6 (s : List ℕ) (hs : z3 s) : step (z0 s) = z0 (z2 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := x1 hs
    rw [z4, z6, z5, x4, x5 k hk, ih hs']

lemma x7 (n : ℕ) (u v : List ℕ) : z2^[n] (u ++ v) = z2^[n] u ++ z2^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, z7, ih]

lemma x8 (n : ℕ) (s : List ℕ) (hs : z3 s) : z3 (z2^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact x0 _

lemma x9 (n : ℕ) : z2^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma y0 (k : ℕ) : z1 k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [z1]

lemma y1 (s : List ℕ) (hs : s ≠ []) : z2 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [z6]
    intro h
    exact y0 k (append_eq_nil_iff.mp h).1

lemma y2 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : z2^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (y1 s hs)

lemma y3 (s : List ℕ) : s.length ≤ (z0 s).length := by
  induction s with
  | nil => simp [z0]
  | cons k s ih =>
    rw [z4, length_append, length_cons]
    simp [a9]
    omega

/-! ### The iterates -/

/-- y4 J: the tokens z2^0(1) ... z2^(J-1)(1). -/
def y4 : ℕ → List ℕ
  | 0 => []
  | J + 1 => y4 J ++ z2^[J] [1]

lemma y5 (J : ℕ) : z3 (y4 J) := by
  induction J with
  | zero => intro x hx; simp [y4] at hx
  | succ J ih =>
    intro x hx
    simp only [y4, mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact x8 J _ (x2 (by norm_num)) x hx

lemma y6' (J : ℕ) : y4 (J + 1) = 1 :: z2 (y4 J) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    show y4 (J + 1) ++ z2^[J + 1] [1] = 1 :: z2 (y4 J ++ z2^[J] [1])
    rw [ih, Function.iterate_succ_apply', z7]
    rfl

lemma y7 (J : ℕ) : J ≤ (y4 J).length := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show y4 (J + 1) = y4 J ++ z2^[J] [1] from rfl, length_append]
    have := length_pos_of_ne_nil (y2 J [1] (by simp))
    omega

/-- Iterate J + 1 is 000 followed by the tokens y4 J z2^J(0). -/
lemma y8 (J : ℕ) : iter (J + 1) = [0, 0, 0] ++ z0 (y4 J ++ z2^[J] [0]) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [show iter (J + 1 + 1) = step (iter (J + 1)) from rfl, ih, x4,
      x6 _ (x3 (y5 J) (x8 J _ (x2 (by norm_num)))),
      z7, y6', ← Function.iterate_succ_apply' z2 J]
    rfl

lemma y9 (n : ℕ) : iter n <+: iter (n + 1) := by
  induction n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter n) <+: step (iter (n + 1))
    rw [← ht]
    exact a8 _ t

lemma w0 {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (y9 n)

lemma w1 (n : ℕ) : n + 2 ≤ (iter n).length := by
  rcases n with _ | J
  · simp [iter]
  · rw [y8, length_append, show ([0, 0, 0] : List ℕ).length = 3 from rfl]
    have h1 := y3 (y4 J ++ z2^[J] [0])
    have h2 := y7 J
    have h3 := length_pos_of_ne_nil (y2 J [0] (by simp))
    rw [length_append] at h1
    omega

lemma w2 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma w3 (m i : ℕ) (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact w2 (w0 h) (by have := w1 (i + 1); omega)
  · exact (w2 (w0 h) hi).symm

/-! ### The Perron root -/

lemma w4 :
    ∃ x : ℝ, 1.8832 ≤ x ∧ x ≤ 1.88321 ∧ x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1)
      (Set.Icc 1.8832 1.88321) := by fun_prop
  have h := intermediate_value_Icc (show (1.8832 : ℝ) ≤ 1.88321 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1) 1.8832)
      ((fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1) 1.88321) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 1.88320... -/
noncomputable def w5 : ℝ := Classical.choose w4

lemma w6 :
    1.8832 ≤ w5 ∧ w5 ≤ 1.88321 ∧ w5 ^ 4 - 2 * w5 ^ 3 + w5 ^ 2 - 2 * w5 + 1 = 0 :=
  Classical.choose_spec w4

lemma w7 : 3.546442 ≤ w5 ^ 2 ∧ w5 ^ 2 ≤ 3.54648 ∧ 6.67866 ≤ w5 ^ 3 ∧
    w5 ^ 3 ≤ 6.678767 := by
  obtain ⟨h1, h2, -⟩ := w6
  have a2 := pow_le_pow_left₀ (by norm_num) h1 2
  have b2 := pow_le_pow_left₀ (by linarith) h2 2
  have a3 := pow_le_pow_left₀ (by norm_num) h1 3
  have b3 := pow_le_pow_left₀ (by linarith) h2 3
  norm_num at a2 b2 a3 b3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The limiting number of letters 0 per letter 1, 2.13224... -/
noncomputable def w8 : ℝ := w5 ^ 3 - w5 ^ 2 - 1

lemma w9 : 2.1321 ≤ w8 ∧ w8 ≤ 2.1324 := by
  obtain ⟨p1, p2, p3, p4⟩ := w7
  unfold w8
  constructor <;> linarith

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - w8 * (s.length : ℝ)

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k - w8 := by
  simp [g]

lemma counts (s : List ℕ) (hs : z3 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 + 4 * s.count 4 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := x1 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp <;> omega

lemma tau_counts (s : List ℕ) (hs : z3 s) :
    (z2 s).count 0 = s.count 2 + s.count 4 ∧ (z2 s).count 1 = s.count 0 + s.count 3 ∧
      (z2 s).count 2 = s.count 1 ∧ (z2 s).count 3 = s.count 4 ∧
      (z2 s).count 4 = s.count 2 + s.count 3 + s.count 4 := by
  induction s with
  | nil => simp [z2]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := x1 hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih hs'
    rw [z6, count_append, count_append, count_append, count_append,
      count_append]
    interval_cases k <;> simp [z1] <;> omega

lemma g_counts (s : List ℕ) (hs : z3 s) :
    g s = (0 - w8) * (s.count 0 : ℝ) + (1 - w8) * (s.count 1 : ℝ) + (2 - w8) * (s.count 2 : ℝ) +
      (3 - w8) * (s.count 3 : ℝ) + (4 - w8) * (s.count 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := counts s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- The deviation has no component along w5 or along -1: it follows the cubic whose roots are
1/w5 and the pair on the unit circle. -/
lemma g_rec (s : List ℕ) (hs : z3 s) :
    g (z2 (z2 (z2 s))) + (w5 - 2) * g (z2 (z2 s)) + (w5 ^ 2 - 2 * w5 + 1) * g (z2 s) +
      (w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) * g s = 0 := by
  obtain ⟨-, -, hf⟩ := w6
  have v1 := x0 s
  have v2 := x0 (z2 s)
  have v3 := x0 (z2 (z2 s))
  obtain ⟨a0, a1, a2, a3, a4⟩ := tau_counts s hs
  obtain ⟨b0, b1, b2, b3, b4⟩ := tau_counts (z2 s) v1
  obtain ⟨d0, d1, d2, d3, d4⟩ := tau_counts (z2 (z2 s)) v2
  rw [g_counts _ v3, g_counts _ v2, g_counts _ v1, g_counts _ hs, d0, d1, d2, d3, d4,
    b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]
  unfold w8
  push_cast
  linear_combination ((s.count 0 : ℝ) * (-w5 ^ 2) + (s.count 1 : ℝ) * (-1 - w5 ^ 2) +
    (s.count 2 : ℝ) * (-2 - w5 - w5 ^ 2) + (s.count 3 : ℝ) * (-2 - w5 - w5 ^ 2) +
    (s.count 4 : ℝ) * (-3 - 2 * w5 - w5 ^ 2)) * hf

/-- The deviation of z2^j(x). -/
noncomputable def u (x j : ℕ) : ℝ := g (z2^[j] [x])

lemma u_rec (x j : ℕ) (hx : x ≤ 4) :
    u x (j + 3) + (w5 - 2) * u x (j + 2) + (w5 ^ 2 - 2 * w5 + 1) * u x (j + 1) +
      (w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) * u x j = 0 := by
  have hv : z3 (z2^[j] [x]) := x8 j _ (x2 hx)
  have e1 : z2^[j + 1] [x] = z2 (z2^[j] [x]) := Function.iterate_succ_apply' _ _ _
  have e2 : z2^[j + 2] [x] = z2 (z2 (z2^[j] [x])) := by
    rw [show j + 2 = j + 1 + 1 from rfl, Function.iterate_succ_apply', e1]
  have e3 : z2^[j + 3] [x] = z2 (z2 (z2 (z2^[j] [x]))) := by
    rw [show j + 3 = j + 2 + 1 from rfl, Function.iterate_succ_apply', e2]
  unfold u
  rw [e3, e2, e1]
  exact g_rec _ hv

lemma coeff_bounds : |w5 - 2| ≤ 0.1168 ∧ |w5 ^ 2 - 2 * w5 + 1| ≤ 0.7801 ∧
    |w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2| ≤ 0.5312 := by
  obtain ⟨h1, h2, -⟩ := w6
  obtain ⟨p1, p2, p3, p4⟩ := w7
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

lemma u_start (x : ℕ) (hx : x ≤ 4) :
    |u x 0| ≤ 2.14 ∧ |u x 1| ≤ 2.14 * 1.2 ∧ |u x 2| ≤ 2.14 * 1.2 ^ 2 := by
  obtain ⟨hc1, hc2⟩ := w9
  have k : ∀ s : List ℕ, ∀ z o : ℕ, s.sum = z → s.length = o → g s = z - w8 * o := by
    intro s z o hz ho
    unfold g
    rw [hz, ho]
  interval_cases x
  · refine ⟨?_, ?_, ?_⟩
    · rw [show u 0 0 = g [0] from rfl, k _ 0 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 0 1 = g [1] from rfl, k _ 1 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 0 2 = g [2] from rfl, k _ 2 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [show u 1 0 = g [1] from rfl, k _ 1 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 1 1 = g [2] from rfl, k _ 2 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 1 2 = g [4, 0] from rfl, k _ 4 2 rfl rfl, abs_le]; norm_num; constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [show u 2 0 = g [2] from rfl, k _ 2 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 2 1 = g [4, 0] from rfl, k _ 4 2 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 2 2 = g [4, 3, 0, 1] from rfl, k _ 8 4 rfl rfl, abs_le]; norm_num
      constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [show u 3 0 = g [3] from rfl, k _ 3 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 3 1 = g [4, 1] from rfl, k _ 5 2 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 3 2 = g [4, 3, 0, 2] from rfl, k _ 9 4 rfl rfl, abs_le]; norm_num
      constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [show u 4 0 = g [4] from rfl, k _ 4 1 rfl rfl, abs_le]; norm_num; constructor <;> linarith
    · rw [show u 4 1 = g [4, 3, 0] from rfl, k _ 7 3 rfl rfl, abs_le]; norm_num
      constructor <;> linarith
    · rw [show u 4 2 = g [4, 3, 0, 4, 1, 1] from rfl, k _ 13 6 rfl rfl, abs_le]; norm_num
      constructor <;> linarith

/-- The deviation of z2^J(x) grows by at most 1.2 per level. -/
lemma u_bound (x : ℕ) (hx : x ≤ 4) (j : ℕ) : |u x j| ≤ 2.14 * 1.2 ^ j ∧
    |u x (j + 1)| ≤ 2.14 * 1.2 ^ (j + 1) ∧ |u x (j + 2)| ≤ 2.14 * 1.2 ^ (j + 2) := by
  obtain ⟨q2, q1, q0⟩ := coeff_bounds
  induction j with
  | zero => simpa using u_start x hx
  | succ j ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have hr := u_rec x j hx
    have e : u x (j + 3) = -((w5 - 2) * u x (j + 2) + (w5 ^ 2 - 2 * w5 + 1) * u x (j + 1) +
        (w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) * u x j) := by linarith
    show |u x (j + 3)| ≤ 2.14 * 1.2 ^ (j + 3)
    rw [e, abs_neg]
    have t1 := abs_add_le ((w5 - 2) * u x (j + 2) + (w5 ^ 2 - 2 * w5 + 1) * u x (j + 1))
      ((w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) * u x j)
    have t2 := abs_add_le ((w5 - 2) * u x (j + 2)) ((w5 ^ 2 - 2 * w5 + 1) * u x (j + 1))
    rw [abs_mul, abs_mul] at t2
    rw [abs_mul] at t1
    have p0 : (0 : ℝ) ≤ 1.2 ^ j := by positivity
    have m2 := mul_le_mul q2 h2 (abs_nonneg _) (by norm_num)
    have m1 := mul_le_mul q1 h1 (abs_nonneg _) (by norm_num)
    have m0 := mul_le_mul q0 h0 (abs_nonneg _) (by norm_num)
    have e2 : (1.2 : ℝ) ^ (j + 2) = 1.2 ^ j * 1.44 := by rw [pow_add]; norm_num
    have e1 : (1.2 : ℝ) ^ (j + 1) = 1.2 ^ j * 1.2 := pow_succ _ _
    have e3 : (1.2 : ℝ) ^ (j + 3) = 1.2 ^ j * 1.728 := by rw [pow_add]; norm_num
    rw [e2] at m2
    rw [e1] at m1
    rw [e3]
    nlinarith

lemma g_growth (J x : ℕ) (hx : x ≤ 4) : |g (z2^[J] [x])| ≤ 2.14 * 1.2 ^ J :=
  (u_bound x hx J).1

/-! ### Prefixes of token lists -/

lemma tauIter_morph (j : ℕ) : ∀ u v, z2^[j] (u ++ v) = z2^[j] u ++ z2^[j] v :=
  x7 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma pref_split (T' : List ℕ → List ℕ) (hT : ∀ u v, T' (u ++ v) = T' u ++ T' v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 4 → ∀ i ≤ (T' [y]).length, |g ((T' [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, z3 ys → ∀ i ≤ (T' ys).length,
      ∃ q ≤ ys.length, |g ((T' ys).take i) - g (T' (ys.take q))| ≤ b := by
  have hnil : T' [] = [] := by
    have h := hT [] []
    simp only [append_nil] at h
    have hl := congrArg length h
    rw [length_append] at hl
    exact eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := x1 hv
    have e : T' (y :: ys) = T' [y] ++ T' ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [length_append] at hi
    rcases le_or_gt i (T' [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [take_append_of_le_length h, take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T' [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [take_append, take_of_length_le h.le, g_append,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, g_append]
      have : g (T' [y]) + g ((T' ys).take (i - (T' [y]).length)) -
          (g (T' [y]) + g (T' (ys.take q))) =
          g ((T' ys).take (i - (T' [y]).length)) - g (T' (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma g_list (J : ℕ) : ∀ v : List ℕ, z3 v →
    |g (z2^[J] v)| ≤ v.length * (2.14 * 1.2 ^ J) := by
  intro v
  induction v with
  | nil =>
    intro _
    rw [x9]
    simp [g]
  | cons y v ih =>
    intro hv
    obtain ⟨hy, hv'⟩ := x1 hv
    rw [show y :: v = [y] ++ v from rfl, x7, g_append, length_append]
    have a1 := g_growth J y hy
    have a2 := ih hv'
    have a3 := abs_add_le (g (z2^[J] [y])) (g (z2^[J] v))
    push_cast
    simp only [length_singleton, Nat.cast_one]
    linarith

/-- |g| over the prefixes of z2^J(x). -/
lemma prefix_bound (J : ℕ) : ∀ x, x ≤ 4 → ∀ i ≤ (z2^[J] [x]).length,
    |g ((z2^[J] [x]).take i)| ≤ 32.2 * 1.2 ^ J := by
  obtain ⟨hc1, hc2⟩ := w9
  induction J with
  | zero =>
    intro x hx i hi
    simp only [Function.iterate_zero, id, length_cons, length_nil] at hi ⊢
    interval_cases i
    · norm_num [g]
    · simp only [take_succ_cons, take_zero, g_single]
      have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      rw [abs_le]
      constructor <;> norm_num <;> linarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (1.2 : ℝ) ^ J := by positivity
    have e : z2^[J + 1] [x] = z2^[J] (z1 x) := by
      rw [Function.iterate_succ_apply, z8]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := pref_split (z2^[J]) (tauIter_morph J) _ (by positivity) ih (z1 x)
      (z9 x) i hi
    have hlen : (z1 x).length ≤ 3 := by
      rcases x with _ | _ | _ | _ | x <;> simp [z1]
    have hvq : z3 ((z1 x).take q) := by
      intro y hy
      exact z9 x y (mem_of_mem_take hy)
    have hfirst : |g (z2^[J] ((z1 x).take q))| ≤ 3 * (2.14 * 1.2 ^ J) := by
      have h := g_list J _ hvq
      have hl : (((z1 x).take q).length : ℝ) ≤ 3 := by
        have : ((z1 x).take q).length ≤ 3 := by rw [length_take]; omega
        exact_mod_cast this
      have hpos : 0 ≤ 2.14 * (1.2 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((z2^[J] (z1 x)).take i)| ≤
        |g (z2^[J] ((z1 x).take q))| + 32.2 * 1.2 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((z2^[J] (z1 x)).take i))
        (g (z2^[J] ((z1 x).take q)))
      linarith
    rw [pow_succ]
    linarith

lemma g_S (J : ℕ) : |g (y4 J)| ≤ 10.7 * (1.2 ^ J - 1) := by
  induction J with
  | zero => simp [y4, g]
  | succ J ih =>
    rw [show y4 (J + 1) = y4 J ++ z2^[J] [1] from rfl, g_append]
    have h := g_growth J 1 (by norm_num)
    have := abs_add_le (g (y4 J)) (g (z2^[J] [1]))
    rw [pow_succ]
    linarith

/-- |g| over the prefixes of y4 J. -/
lemma S_prefix_bound (J : ℕ) : ∀ i ≤ (y4 J).length, |g ((y4 J).take i)| ≤ 42.9 * 1.2 ^ J := by
  induction J with
  | zero =>
    intro i hi
    simp [y4] at hi
    subst hi
    norm_num [y4, g]
  | succ J ih =>
    intro i hi
    have hp : (1 : ℝ) ≤ 1.2 ^ J := one_le_pow₀ (by norm_num)
    rw [show y4 (J + 1) = y4 J ++ z2^[J] [1] from rfl] at hi ⊢
    rw [length_append] at hi
    rcases le_or_gt i (y4 J).length with h | h
    · rw [take_append_of_le_length h]
      have := ih i h
      rw [pow_succ]
      nlinarith
    · rw [take_append, take_of_length_le h.le, g_append]
      have h1 := g_S J
      have h2 := prefix_bound J 1 (by norm_num) (i - (y4 J).length) (by omega)
      have := abs_add_le (g (y4 J)) (g ((z2^[J] [1]).take (i - (y4 J).length)))
      rw [pow_succ]
      nlinarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - w8 * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (a9 k) = g [k] := by
  simp [gL, g, a9, count_replicate]

lemma gL_tok_take (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((a9 k).take r)| ≤ 4 := by
  obtain ⟨hc1, hc2⟩ := w9
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 4 ∧ (a9 k).take (r + 1) = 1 :: replicate m 0 :=
      ⟨min r k, by omega, by simp [a9, take_replicate]⟩
    have hg : gL (1 :: replicate m 0) = m - w8 := by
      simp [gL, count_replicate]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

lemma flat_split : ∀ L : List ℕ, z3 L → ∀ t ≤ (z0 L).length,
    ∃ i ≤ L.length, |gL ((z0 L).take t) - g (L.take i)| ≤ 4 := by
  intro L
  induction L with
  | nil =>
    intro _ t ht
    simp [z0] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k L ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := x1 hv
    rw [z4] at ht ⊢
    rw [length_append] at ht
    rcases le_or_gt t (a9 k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [take_append_of_le_length h]
      simpa [g] using gL_tok_take k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (a9 k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [take_append, take_of_length_le h.le, gL_append, gL_tok,
        show (k :: L).take (i + 1) = [k] ++ L.take i from rfl, g_append]
      have : g [k] + gL ((z0 L).take (t - (a9 k).length)) - (g [k] + g (L.take i)) =
          gL ((z0 L).take (t - (a9 k).length)) - g (L.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of iterate J + 1, |g| <= 42.9 * 1.2^J + 7. -/
lemma word_prefix_bound (J N : ℕ) (hN : N ≤ (iter (J + 1)).length) :
    |gL ((iter (J + 1)).take N)| ≤ 42.9 * 1.2 ^ J + 7 := by
  obtain ⟨hc1, hc2⟩ := w9
  have hp : (1 : ℝ) ≤ 1.2 ^ J := one_le_pow₀ (by norm_num)
  have hv : z3 (y4 J ++ z2^[J] [0]) :=
    x3 (y5 J) (x8 J _ (x2 (by norm_num)))
  rw [y8] at hN ⊢
  rw [length_append, show ([0, 0, 0] : List ℕ).length = 3 from rfl] at hN
  rcases le_or_gt N 3 with h | h
  · rw [take_append_of_le_length (by simpa using h)]
    interval_cases N <;> simp [gL] <;> norm_num <;> linarith
  · rw [take_append, take_of_length_le (by simp; omega), gL_append,
      show ([0, 0, 0] : List ℕ).length = 3 from rfl]
    have h0 : gL [0, 0, 0] = 3 := by simp [gL] <;> norm_num
    obtain ⟨i, hi, hi'⟩ := flat_split _ hv (N - 3) (by omega)
    have hst : |g ((y4 J ++ z2^[J] [0]).take i)| ≤ 42.9 * 1.2 ^ J := by
      rw [take_append]
      rcases le_or_gt i (y4 J).length with h' | h'
      · rw [show i - (y4 J).length = 0 by omega, take_zero, append_nil]
        exact S_prefix_bound J i h'
      · rw [take_of_length_le h'.le, g_append]
        have a1 := g_S J
        have a2 := prefix_bound J 0 (by norm_num) (i - (y4 J).length)
          (by rw [length_append] at hi; omega)
        have a3 := abs_add_le (g (y4 J)) (g ((z2^[J] [0]).take (i - (y4 J).length)))
        linarith
    have h2 := abs_sub_abs_le_abs_sub (gL ((z0 (y4 J ++ z2^[J] [0])).take (N - 3)))
      (g ((y4 J ++ z2^[J] [0]).take i))
    have h3 := abs_add_le (gL [0, 0, 0]) (gL ((z0 (y4 J ++ z2^[J] [0])).take (N - 3)))
    rw [h0] at h3 ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
    linarith

/-! ### The length of the iterates -/

/-- The weight of a token: 1, w5, w5^2, w5^3 - w5^2 + w5 - 1, w5^3 - 1. -/
noncomputable def wt (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then w5 else if k = 2 then w5 ^ 2
  else if k = 3 then w5 ^ 3 - w5 ^ 2 + w5 - 1 else w5 ^ 3 - 1

/-- The weight of a token list; z2 multiplies it by w5. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma Phi_append (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : z3 s) : Phi (z2 s) = w5 * Phi s := by
  obtain ⟨-, -, hf⟩ := w6
  induction s with
  | nil => simp [Phi, z2]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := x1 hs
    rw [z6, Phi_append, ih hs', show k :: s = [k] ++ s from rfl, Phi_append, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, z1, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hf | linear_combination hf

lemma Phi_iter (J : ℕ) : Phi (z2^[J] [0]) = w5 ^ J := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (x8 J _ (x2 (by norm_num))),
      ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : z3 s) : 0.845 * Phi s ≤ ((z0 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := w6
  obtain ⟨p1, p2, p3, p4⟩ := w7
  induction s with
  | nil => simp [Phi, z0]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := x1 hs
    rw [z4, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk' : 0.845 * Phi [k] ≤ ((a9 k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, a9] <;> norm_num <;> linarith
    linarith

lemma iter_length_ge (J : ℕ) : 0.845 * w5 ^ J ≤ ((iter (J + 1)).length : ℝ) := by
  have h := length_ge_Phi _ (x8 J _ (x2 (show 0 ≤ 4 by norm_num)))
  rw [Phi_iter] at h
  have e : (iter (J + 1)).length = 3 + (z0 (y4 J)).length + (z0 (z2^[J] [0])).length := by
    rw [y8, z5, length_append, length_append]
    simp
    ring
  rw [e]
  push_cast
  have : (0 : ℝ) ≤ (z0 (y4 J)).length := Nat.cast_nonneg _
  linarith

lemma iter_length_mono {m n : ℕ} (h : m ≤ n) : (iter m).length ≤ (iter n).length :=
  (w0 h).length_le

/-! ### Counting along the fixed point -/

lemma iter_letters (n : ℕ) : ∀ x ∈ iter n, x ≤ 1 := by
  intro x hx
  rcases n with _ | J
  · simp [iter] at hx
    omega
  · rw [y8] at hx
    simp only [mem_append, z0, mem_flatMap, a9] at hx
    rcases hx with hx | ⟨k, -, hk⟩
    · simp at hx; omega
    · simp at hk; omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (iter (i + 1)).length := by have := w1 (i + 1); omega
  rw [w3 (i + 1) i hi, getD_eq_getElem _ _ hi]
  exact iter_letters _ _ (getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (m N : ℕ) (hN : N ≤ (iter m).length) :
    Z N = ((iter m).take N).count 0 ∧ O N = ((iter m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (iter m).length := by omega
    have hW : W N = (iter m)[N] := by rw [w3 m N hN', getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    constructor <;> simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - w8 * (O N : ℝ)

lemma D_eq (m N : ℕ) (hN : N ≤ (iter m).length) : D N = gL ((iter m).take N) := by
  obtain ⟨h1, h2⟩ := counts_eq m N hN
  simp [D, gL, h1, h2]

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

lemma level_real (J : ℕ) (L N : ℝ) (hL : 0.845 * w5 ^ (J - 1) ≤ L) (hLN : L < N)
    (hJ : 1 ≤ J) : 0.4487 * w5 ^ J < N := by
  obtain ⟨hl1, hl2, -⟩ := w6
  have hp : 0 ≤ w5 ^ (J - 1) := by positivity
  have e : w5 ^ J = w5 ^ (J - 1) * w5 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e]
  nlinarith

/-! ### Level of a prefix -/

lemma pow_bound (J : ℕ) (hJ : 14 ≤ J) : 479 * 1.2 ^ J + 79 < w5 ^ J := by
  obtain ⟨hl1, hl2, -⟩ := w6
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8832 : ℝ) ^ 14 ≤ w5 ^ 14 := pow_le_pow_left₀ (by norm_num) hl1 14
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ w5 J, pow_succ (1.2 : ℝ) J]
    have hp : 0 ≤ w5 ^ J := by positivity
    have h := mul_le_mul_of_nonneg_left (show (1.2 : ℝ) ≤ w5 by linarith) hp
    nlinarith

lemma iter14_length : (iter 14).length = 10883 := by decide +kernel

/-- For N > 10883 there is a level J >= 14 with 0.4487 w5^J < N and
|D(N)| <= 42.9 * 1.2^J + 7. -/
lemma level (N : ℕ) (hN : 10883 < N) :
    ∃ J, 14 ≤ J ∧ 0.4487 * w5 ^ J < (N : ℝ) ∧ |D N| ≤ 42.9 * 1.2 ^ J + 7 := by
  have hex : ∃ J, N ≤ (iter (J + 1)).length := ⟨N, by have := w1 (N + 1); omega⟩
  classical
  have hJN : N ≤ (iter (Nat.find hex + 1)).length := Nat.find_spec hex
  have h14 := iter14_length
  have hJ14 : 14 ≤ Nat.find hex := by
    by_contra h
    have := iter_length_mono (show Nat.find hex + 1 ≤ 14 by omega)
    omega
  have hmin : (iter (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := iter_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ14, ?_, ?_⟩
  · exact level_real _ _ _ hlen (by exact_mod_cast hmin) (by omega)
  · rw [D_eq (Nat.find hex + 1) N hJN]
    exact word_prefix_bound _ N hJN

/-- Over every prefix of W longer than 10883 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 10883 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  have hq : 0 ≤ (1.2 : ℝ) ^ J := by positivity
  linarith

/-- |D(N)|^2 <= 300000 N for every N >= 1. -/
lemma D_sq (N : ℕ) (hN : 1 ≤ N) : D N ^ 2 ≤ 300000 * N := by
  obtain ⟨hl1, hl2, -⟩ := w6
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 10883 with h | h
  · have h14 := iter14_length
    have hb : |gL ((iter (13 + 1)).take N)| ≤ 42.9 * 1.2 ^ 13 + 7 :=
      word_prefix_bound 13 N (by rw [show 13 + 1 = 14 from rfl]; omega)
    rw [D_eq 14 N (by omega)]
    have h1 : |gL ((iter 14).take N)| ≤ 467 := by
      have : (42.9 : ℝ) * 1.2 ^ 13 + 7 ≤ 467 := by norm_num
      exact le_trans hb this
    have h2 : gL ((iter 14).take N) ^ 2 ≤ 467 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h14
    generalize gL ((iter 14).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := level N h
    have hp : 0 ≤ (1.2 : ℝ) ^ J := by positivity
    have h1 : D N ^ 2 ≤ (42.9 * 1.2 ^ J + 7) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.2 : ℝ) ^ J) ^ 2 ≤ w5 ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    have h3 : (1 : ℝ) ≤ 1.2 ^ J := one_le_pow₀ (by norm_num)
    have h4 : (42.9 * 1.2 ^ J + 7) ^ 2 ≤ 2500 * ((1.2 : ℝ) ^ J) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 430 * 1.2 ^ J + 50)]
    have hlp : 0 ≤ w5 ^ J := by positivity
    clear hD
    nlinarith

/-! ### The positions of 1 -/

/-- The limit, 1 + c = 3.13224... -/
noncomputable def m1 : ℝ := 1 + w8

lemma m1_bounds : 3.1321 ≤ m1 ∧ m1 ≤ 3.1324 := by
  obtain ⟨hc1, hc2⟩ := w9
  unfold m1
  constructor <;> linarith

lemma ones_infinite : (setOf (fun i => W i = 1)).Infinite := by
  obtain ⟨hc1, hc2⟩ := w9
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, O (B + 1 + j) = O (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 1 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, O_succ, if_neg hno, ih, add_zero]
  have h := D_small (B + 1 + (6 * O (B + 1) + 10900)) (by omega)
  have hs := O_add_Z (B + 1 + (6 * O (B + 1) + 10900))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨-, h2⟩ := h
  have hZ : (Z (B + 1 + (6 * O (B + 1) + 10900)) : ℝ) =
      ((B + 1 + (6 * O (B + 1) + 10900) : ℕ) : ℝ) - O (B + 1) := by
    have : (O (B + 1) : ℝ) + Z (B + 1 + (6 * O (B + 1) + 10900)) =
        ((B + 1 + (6 * O (B + 1) + 10900) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hZ] at h2
  generalize ho : (O (B + 1) : ℝ) = z at h2
  have hz0 : 0 ≤ z := by rw [← ho]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (6 * O (B + 1) + 10900) : ℕ) : ℝ) = (B : ℝ) + 1 + (6 * z + 10900) := by
    rw [← ho]; push_cast; ring
  rw [hz'] at h2
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc2 hz0
  clear hconst hs hZ ho hz' hB
  nlinarith [hP]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hinf := ones_infinite
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hO1 : O (a n) = n := by
    unfold a
    rw [O_succ, if_pos hWp, hOp]
    omega
  refine ⟨hO1, ?_⟩
  have := O_add_Z (a n)
  omega

/-- At the n-th 1, m n - a(n) = -D. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-- A linear scan of a word, checking 214 n < 100 (t + 1) < 413 n at the n-th letter 1, with
t + 1 its position. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (214 * (o + 1) < 100 * (t + 1) ∧
      100 * (t + 1) < 413 * (o + 1)) && chk l (t + 1) (o + 1)
    else chk l (t + 1) o

lemma chk_spec : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      214 * (o + (L.take (i + 1)).count 1) < 100 * (t + i + 1) ∧
        100 * (t + i + 1) < 413 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil =>
    intro t o _ i hi
    simp at hi
  | cons x l ih =>
    intro t o h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : (214 * (o + 1) < 100 * (t + 1) ∧ 100 * (t + 1) < 413 * (o + 1)) ∧
          chk l (t + 1) (o + 1) = true := by
        simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (o + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((1 :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 + 1 := by
          simp [take_succ_cons]
        rw [e]
        constructor <;> omega
    · have h' : chk l (t + 1) o = true := by simpa [chk, h1] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h1
      · have := ih (t + 1) o h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 := by
          simp [take_succ_cons, h1]
        rw [e]
        constructor <;> omega

lemma chk_iter : chk (iter 14) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 10883) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hinf := ones_infinite
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 1) (n - 1) with ht
  have hlen := iter14_length
  have hW : (iter 14).getD t 0 = 1 := by rw [← w3 14 t (by omega)]; exact hWp
  have hc := chk_spec (iter 14) 0 0 chk_iter t (by omega) hW
  have hO' : ((iter 14).take (t + 1)).count 1 = n := by
    rw [← (counts_eq 14 (t + 1) (by omega)).2, ← ha', hO]
  rw [hO'] at hc
  simp only [zero_add] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (214 : ℝ) * n < 100 * (a n) := by
    rw [ha']
    exact_mod_cast hc.1
  have hc2 : (100 : ℝ) * (a n) < 413 * n := by
    rw [ha']
    exact_mod_cast hc.2
  have h1 : (a n : ℝ) / n < 4.13 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 2.14 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 10883 < a n) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := w9
  have hD := D_small (a n) ha
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := a_dev n hn
  have hDdef : D (a n) = ((a n : ℝ) - n) - w8 * n := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m1 - (a n : ℝ) / n = (m1 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hQ1 : 2.1321 * (n : ℝ) ≤ w8 * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : w8 * (n : ℝ) ≤ 2.1324 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  constructor
  · rw [lt_div_iff₀ hnpos]
    linarith
  · rw [div_lt_iff₀ hnpos]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 3.13..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (3.13 ≤ m ∧ m < 3.14) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 10883 with h | h
    · exact bound_small n hn h
    · exact bound_large n hn h
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (300000 * 5 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (300000 * 5)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hsq := D_sq (a n) (le_trans hn hle)
  have hb := hbound n hn
  have ha5 : (a n : ℝ) ≤ 5 * n := by
    have h1 : (a n : ℝ) / n < 4.1325 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := a_dev n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m1 = D (a n) / n := by
    have : (a n : ℝ) = m1 * n + D (a n) := by linarith
    rw [this]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m1) ^ 2 = D (a n) ^ 2 / (n : ℝ) ^ 2 := by
    rw [e, div_pow]
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 : D (a n) ^ 2 ≤ 300000 * (5 * n) := by
    have : (300000 : ℝ) * (a n) ≤ 300000 * (5 * n) := by linarith
    linarith
  nlinarith [hD3, hnpos]

end OMA.S_oeis_a288379

theorem OMA.solution : type_of% @OMA.S_oeis_a288379.main :=
  OMA.S_oeis_a288379.conjecture
