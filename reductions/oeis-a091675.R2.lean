import OMAStatements.S_oeis_a091675

/- Reduction of A091675. Author: Ethan (@Ethant35).

Synchronize all trajectories by taking their first visit to a given
length. Each new length costs one, two or three steps. At odd lengths
the sums of the opposing digits, with the middle omitted, determine
the entire next iterate. Thus a comparison of two unbounded iteration
indices reduces to a comparison of two words at the same level.

We certify distinct words at length 511, including a one-sided
exclusion of every collision through step 1036. The remaining tasks
are to avoid an explicit growing pattern for the orbit of 3, and to
propagate distinctness from one odd length to the next within the
two classes modulo 3. The mod-3 split also occurs in the R1 proposal
by @nickpon. The length synchronization, arithmetic of the middle
digit, exact pattern and finite certificates here are independent.
-/

namespace OMA.R_oeis_a091675_R2
open OMA.S_oeis_a091675

/-- Avoid the explicit odd-length entries of the orbit of 3. -/
def H1 : Prop :=
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  ∀ a ∈ terms, a ≠ 3 → a % 3 = 0 → ∀ k : ℕ, 249 ≤ k →
    J^[15+2*k - (Nat.digits 4 a).length] a ≠ 5*4^(k+6)*(4^(k+7)-1)

/-- Backward propagation of equality of the outer digit sums,
for multiples of 3 other than the explicit orbit. -/
def H2 : Prop :=
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  let key (k a : ℕ) :=
    let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
    List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
  ∀ a ∈ terms, ∀ b ∈ terms, a ≠ 3 → b ≠ 3 → a % 3 = 0 → b % 3 = 0 →
    ∀ k : ℕ, 248 ≤ k → key (k+1) a = key (k+1) b → key k a = key k b

/-- The corresponding local implication for the other class. -/
def H3 : Prop :=
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  let key (k a : ℕ) :=
    let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
    List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
  ∀ a ∈ terms, ∀ b ∈ terms, a % 3 ≠ 0 → b % 3 ≠ 0 →
    ∀ k : ℕ, 248 ≤ k → key (k+1) a = key (k+1) b → key k a = key k b

lemma R_ge (x : ℕ) : x ≤ R x := Nat.le_add_right _ _

lemma next_length (x : ℕ) :
    (Nat.digits 4 x).length ≤ (Nat.digits 4 (R x)).length ∧
    (Nat.digits 4 (R x)).length ≤ (Nat.digits 4 x).length + 1 := by
  refine ⟨Nat.le_length_digits_le 4 _ _ (R_ge x), ?_⟩
  rw [Nat.digits_length_le_iff (by decide : 1 < 4), pow_succ]
  have hk := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 4)
  have hr : Nat.ofDigits 4 (Nat.digits 4 x).reverse < 4 ^ (Nat.digits 4 x).length := by
    simpa only [List.length_reverse] using
      (Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 4 x).reverse) (by decide : 1 < 4)
        (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)))
  unfold R
  omega

/-- If a step does not increase length, the sum of the two outer
digits is the new last digit and is a lower bound on the new first. -/
lemma outside {x d : ℕ} (hx : 0 < x) (hl : (Nat.digits 4 x).length = d + 1) :
    ∃ a : ℕ, 0 < a ∧ x < (a+1) * 4^d ∧ (a + x%4) * 4^d ≤ R x ∧
      R x % 4 = (a + x%4) % 4 := by
  have he : (Nat.digits 4 x).reverse ≠ [] := by
    simp only [ne_eq, List.reverse_eq_nil_iff, Nat.digits_eq_nil_iff_eq_zero, hx.ne', not_false_eq_true]
  obtain ⟨a, l, ha⟩ := List.exists_cons_of_ne_nil he
  have hw : Nat.digits 4 x = l.reverse ++ [a] := by
    simpa using congrArg List.reverse ha
  have hlen : l.reverse.length = d := by rw [hw, List.length_append] at hl; simpa using hl
  have hlt := Nat.digits_lt_base (by decide : 1 < 4)
    (show a ∈ Nat.digits 4 x by rw [hw]; simp)
  have heq : Nat.ofDigits 4 l.reverse + 4^d * a = x := by
    have h := Nat.ofDigits_digits 4 x
    rw [hw, Nat.ofDigits_append, hlen] at h
    simpa [Nat.ofDigits_cons] using h
  have hsmall := Nat.ofDigits_lt_base_pow_length (l := l.reverse) (by decide : 1 < 4)
    (fun u h => Nat.digits_lt_base (m := x) (by decide) (by rw [hw]; exact List.mem_append_left _ h))
  rw [hlen] at hsmall
  have hapos : 0 < a := by
    have hx' : 4^d ≤ x := (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mp (by omega)
    by_contra! hz
    rw [show a = 0 by omega, mul_zero] at heq
    omega
  have hc : (x%4) * 4^d ≤ Nat.ofDigits 4 (Nat.digits 4 x).reverse := by
    have hv := Nat.digits_eq_cons_digits_div (by decide : 1 < 4) hx.ne'
    have hlen' : (Nat.digits 4 (x/4)).length = d := by rw [hv] at hl; simpa using hl
    rw [hv, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, hlen']
    simp [Nat.ofDigits_cons, mul_comm]
  refine ⟨a, hapos, ?_, ?_, ?_⟩
  · rw [add_mul, one_mul, mul_comm a]
    omega
  · rw [add_mul, mul_comm a]
    exact Nat.add_le_add (by omega) hc
  · unfold R
    rw [ha, Nat.ofDigits_cons, Nat.add_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [add_comm, Nat.add_mod a (x%4), Nat.mod_eq_of_lt hlt, Nat.mod_mod]

lemma boundary_progress {x d k t : ℕ} (hx : 0 < x)
    (hl : (Nat.digits 4 x).length = d+1) (hr : (Nat.digits 4 (R x)).length = d+1)
    (hlo : k * 4^d ≤ x) (ht : t ≤ x%4) :
    (k+t) * 4^d ≤ R x ∧ k+t ≤ R x%4 := by
  obtain ⟨a, _, hhi, hlow, hmod⟩ := outside hx hl
  have ha : k < a+1 := Nat.lt_of_mul_lt_mul_right (hlo.trans_lt hhi)
  have hu := Nat.lt_base_pow_length_digits (m := R x) (by decide : 1 < 4)
  rw [hr, pow_succ, mul_comm] at hu
  have hs : a + x%4 < 4 := Nat.lt_of_mul_lt_mul_right (hlow.trans_lt hu)
  rw [hmod, Nat.mod_eq_of_lt hs]
  exact ⟨(Nat.mul_le_mul_right _ (by omega : k+t ≤ a+x%4)).trans hlow, by omega⟩

/-- Each positive trajectory spends at most three steps at any one length. -/
lemma three_steps {x : ℕ} (hx : 0 < x) :
    (Nat.digits 4 x).length < (Nat.digits 4 (R (R (R x)))).length := by
  have h1 := (next_length x).1
  have h2 := (next_length (R x)).1
  have h3 := (next_length (R (R x))).1
  have hlpos : 0 < (Nat.digits 4 x).length := (Nat.lt_digits_length_iff (by decide) x).mpr
    (by rw [pow_zero]; omega)
  let d := (Nat.digits 4 x).length - 1
  have hl : (Nat.digits 4 x).length = d+1 := by dsimp [d]; omega
  have hk : 4^d ≤ x := (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mp (by omega)
  by_contra! h
  have ha := boundary_progress hx hl (by omega) (k := 1) (t := 0) (by rw [one_mul]; exact hk) (Nat.zero_le _)
  have hb := boundary_progress (hx.trans_le (R_ge x)) (d := d)
    (by omega) (by omega) (k := 1) (t := 1) ha.1 ha.2
  have hc := boundary_progress ((hx.trans_le (R_ge x)).trans_le (R_ge _)) (d := d)
    (by omega) (by omega) (k := 2) (t := 2) hb.1 hb.2
  have hu := Nat.lt_base_pow_length_digits (m := R (R (R x))) (by decide : 1 < 4)
  rw [show (Nat.digits 4 (R (R (R x)))).length = d+1 by omega, pow_succ, mul_comm] at hu
  exact hu.not_ge hc.1


/-- The jump to the first member of the next digit length uses at most
three additions. Once the length is fixed this jump ignores the offset
within the current block. -/
lemma jump_spec (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x : ℕ} (hx : 0 < x) :
    (Nat.digits 4 (J x)).length = (Nat.digits 4 x).length + 1 ∧
    ((Nat.digits 4 x).length = (Nat.digits 4 (R x)).length → J x = J (R x)) := by
  have h1 := next_length x
  have h2 := next_length (R x)
  have h3 := next_length (R (R x))
  have hg := three_steps hx
  constructor
  · rw [hJ]
    split_ifs <;> omega
  · intro he
    rw [hJ x, hJ (R x), ← he, if_neg (lt_irrefl _), if_pos hg]

lemma align_step (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x d : ℕ} (hx : 0 < x) (hd : (Nat.digits 4 (R x)).length < d) :
    J^[d - (Nat.digits 4 x).length] x = J^[d - (Nat.digits 4 (R x)).length] (R x) := by
  have h := next_length x
  by_cases he : (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length
  · rw [show d - (Nat.digits 4 x).length = d - (Nat.digits 4 (R x)).length + 1 by omega,
        Function.iterate_succ_apply, hJ x, if_pos he]
  · have heq : (Nat.digits 4 x).length = (Nat.digits 4 (R x)).length := by omega
    rw [heq, show d - (Nat.digits 4 (R x)).length =
          (d - (Nat.digits 4 (R x)).length - 1) + 1 by omega,
        Function.iterate_succ_apply, Function.iterate_succ_apply,
        (jump_spec J hJ hx).2 heq]

lemma positive_iterate {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < R^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans_le (R_ge _)

lemma align_iterate (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x d : ℕ} (hx : 0 < x) (i : ℕ)
    (hd : (Nat.digits 4 (R^[i] x)).length < d) :
    J^[d - (Nat.digits 4 x).length] x =
      J^[d - (Nat.digits 4 (R^[i] x)).length] (R^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hd ⊢
    exact (ih (lt_of_le_of_lt (next_length _).1 hd)).trans
      (align_step J hJ (positive_iterate hx i) hd)

lemma align_collision (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x y i j d : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : R^[i] x = R^[j] y) (hd : (Nat.digits 4 (R^[i] x)).length < d) :
    J^[d - (Nat.digits 4 x).length] x = J^[d - (Nat.digits 4 y).length] y := by
  have hd' : (Nat.digits 4 (R^[j] y)).length < d := he ▸ hd
  rw [align_iterate J hJ hx i hd, align_iterate J hJ hy j hd', he]


lemma threes_value (n : ℕ) :
    4^n = Nat.ofDigits 4 (List.replicate n 3) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    omega

lemma zeros_value (n : ℕ) : Nat.ofDigits 4 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma canonical_word (l : List ℕ) (h : ∀ a ∈ l, a < 4)
    (he : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    Nat.digits 4 (Nat.ofDigits 4 l) = l :=
  Nat.digits_ofDigits 4 (by decide) l h he

lemma digit_replicate (n a : ℕ) (ha : a < 4) : ∀ x ∈ List.replicate n a, x < 4 := by
  intro x hx
  exact (List.mem_replicate.mp hx).2.symm ▸ ha

lemma digit_append (l m : List ℕ) :
    (∀ x ∈ l ++ m, x < 4) ↔ (∀ x ∈ l, x < 4) ∧ (∀ x ∈ m, x < 4) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left m hx), fun x hx => h x (List.mem_append_right l hx)⟩
  · rintro ⟨hl, hm⟩ x hx
    exact (List.mem_append.mp hx).elim (hl x) (hm x)

lemma canon0 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) = ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step0 (n : ℕ) : R (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) = (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 1, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) := by
  unfold R
  rw [canon0]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    pow_add, pow_one, pow_zero, threes_value n]
  ring

lemma canon1 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 1, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) = ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 1, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step1 (n : ℕ) : R (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 1, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) = (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 3, 1, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) := by
  unfold R
  rw [canon1]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    pow_add, pow_one, pow_zero, threes_value n]
  ring

lemma canon2 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 3, 1, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) = ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 3, 1, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step2 (n : ℕ) : R (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 3, 1, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) = (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) := by
  unfold R
  rw [canon2]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    pow_add, pow_one, pow_zero, threes_value n]
  ring

lemma canon3 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) = ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step3 (n : ℕ) : R (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) = (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 2, 2, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) := by
  unfold R
  rw [canon3]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    pow_add, pow_one, pow_zero, threes_value n]
  ring

lemma canon4 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 2, 2, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) = ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 2, 2, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step4 (n : ℕ) : R (Nat.ofDigits 4 ([1, 0] ++ List.replicate n 3 ++ [3, 3, 3, 2, 2, 2, 3, 0, 0, 0] ++ List.replicate n 0 ++ [1, 1])) = (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) := by
  unfold R
  rw [canon4]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    pow_add, pow_one, pow_zero, threes_value n]
  ring

lemma canon5 (n : ℕ) : Nat.digits 4 (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) = ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2]) := by
  apply canonical_word
  · simp only [digit_append]
    exact ⟨⟨⟨⟨by decide, digit_replicate n _ (by decide)⟩, by decide⟩,
      digit_replicate n _ (by decide)⟩, by decide⟩
  · simp

lemma digit_step5 (n : ℕ) : R (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) = (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate (n+1) 0 ++ [3, 2, 3, 3, 3, 3] ++ List.replicate (n+1) 3 ++ [0, 1])) := by
  unfold R
  rw [canon5]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value,
    List.replicate_succ, pow_add, pow_one, pow_zero, threes_value n]
  ring

/- Six iterations add one 0 and one 3 to the two long strings. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma six_cycle (n : ℕ) : R^[23 + 6*n] 3 = (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 23 + 6*(n+1) = 6 + (23+6*n) by omega, Function.iterate_add_apply, ih]
    change R (R (R (R (R (R (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2]))))))) = _
    rw [digit_step5, digit_step0, digit_step1, digit_step2, digit_step3, digit_step4]

lemma geometric_anchor (n : ℕ) :
    (Nat.ofDigits 4 ([0, 0, 0, 0, 0] ++ List.replicate n 0 ++ [3, 2, 3, 3, 3, 3] ++ List.replicate n 3 ++ [0, 1])) = 5*4^(n+5)*(4^(n+6)-1) := by
  have he : 4^(n+6)-1 = Nat.ofDigits 4 (List.replicate n 3)*4096 + 4095 := by
    rw [pow_add, threes_value n]
    norm_num
    omega
  rw [he]
  simp only [Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, zeros_value, pow_add, pow_one,
    pow_zero, threes_value n]
  ring

lemma anchor_three (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) (n : ℕ) :
    J^[15 + 2*n - (Nat.digits 4 3).length] 3 = 5*4^(n+6)*(4^(n+7)-1) := by
  have hlen : (Nat.digits 4 (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2]))).length = 14 + 2*n := by
    rw [canon5]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hlen' : (Nat.digits 4 (R (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])))).length = 15 + 2*n := by
    rw [digit_step5, canon0]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hd : (Nat.digits 4 (R^[23+6*n] 3)).length < 15 + 2*n := by
    rw [six_cycle, hlen]
    omega
  rw [align_iterate J hJ (by decide : 0 < 3) (23+6*n) hd, six_cycle, hlen,
    show 15+2*n-(14+2*n) = 1 by omega, Function.iterate_one, hJ,
    if_pos (show (Nat.digits 4 (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2]))).length < (Nat.digits 4 (R (Nat.ofDigits 4 ([2, 1] ++ List.replicate n 3 ++ [3, 3, 3, 1, 1, 1, 2, 0, 0, 0] ++ List.replicate n 0 ++ [2, 2])))).length by
      rw [hlen, hlen']; omega), digit_step5, geometric_anchor]



/-- In base 4 an even-length input always gives a multiple of five.
The reverse, multiplied by the base, has a simple congruence. -/
lemma reverse_five (l : List ℕ) :
    4 * Nat.ofDigits 4 l.reverse ≡ 4^l.length * Nat.ofDigits 4 l [MOD 5] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse,
        List.length_cons, Nat.ofDigits_cons]
    calc
      _ = 4 * Nat.ofDigits 4 l.reverse + 4^(l.length+1) * a := by ring
      _ ≡ 4^l.length * Nat.ofDigits 4 l + 4^(l.length+1) * a [MOD 5] :=
        ih.add (Nat.ModEq.refl _)
      _ ≡ 16 * (4^l.length * Nat.ofDigits 4 l) + 4^(l.length+1) * a [MOD 5] := by
        have h := (show 1 ≡ 16 [MOD 5] by decide).mul_right (4^l.length * Nat.ofDigits 4 l)
        rw [one_mul] at h
        exact h.add (Nat.ModEq.refl _)
      _ = _ := by ring

lemma even_five {x m : ℕ} (hl : (Nat.digits 4 x).length = 2*m) : R x % 5 = 0 := by
  have h := reverse_five (Nat.digits 4 x)
  rw [Nat.ofDigits_digits, hl, pow_mul] at h
  have h' := ((show 4^2 ≡ 1 [MOD 5] by decide).pow m).mul_right x
  rw [one_pow, one_mul] at h'
  have he := h.trans h'
  change 4 * Nat.ofDigits 4 (Nat.digits 4 x).reverse % 5 = x % 5 at he
  unfold R
  omega

lemma preserve_five {x : ℕ} (hx : x%5 = 0) : R x % 5 = 0 := by
  have h := reverse_five (Nat.digits 4 x)
  rw [Nat.ofDigits_digits] at h
  have h' := (show x ≡ 0 [MOD 5] from hx).mul_left (4^(Nat.digits 4 x).length)
  rw [mul_zero] at h'
  have he := h.trans h'
  change 4 * Nat.ofDigits 4 (Nat.digits 4 x).reverse % 5 = 0 at he
  unfold R
  omega

lemma divide_word (l : List ℕ) (m : ℕ) (hl : l.length = 2*m+1) :
    ∃ a ∈ l, l = (l.take m ++ [a]) ++ (l.reverse.take m).reverse := by
  have h : m < l.length := by omega
  refine ⟨l[m], List.getElem_mem h, ?_⟩
  rw [← List.take_succ_eq_append_getElem h, List.reverse_take, List.reverse_reverse, List.length_reverse,
      show l.length-m=m+1 by omega, List.take_append_drop]

lemma middle_formula (u v : List ℕ) (a : ℕ) (huv : u.length = v.length) :
    Nat.ofDigits 4 ((u ++ [a]) ++ v.reverse) +
      Nat.ofDigits 4 ((u ++ [a]) ++ v.reverse).reverse =
    Nat.ofDigits 4 (((List.zipWith (· + ·) u v) ++ [2*a]) ++
      (List.zipWith (· + ·) u v).reverse) := by
  rw [List.reverse_append, List.reverse_reverse, List.reverse_append, List.reverse_singleton,
      ← List.append_assoc, List.reverse_zipWith huv, List.zipWith_comm_of_comm Nat.add_comm
        (l := u.reverse) (l' := v.reverse)]
  have hh := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 4) huv
  have hh' := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 4)
    (l1 := v.reverse) (l2 := u.reverse) (by simp [huv])
  simp only [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append, List.length_zipWith,
    List.length_singleton, huv, min_self, ← hh, ← hh']
  ring

/-- At the first odd-length visit the middle digit is redundant. The
outer pair sums and the congruence modulo 5 recover the next value. -/
lemma recover_step {x y m : ℕ} (hx : (Nat.digits 4 x).length = 2*m+1)
    (hy : (Nat.digits 4 y).length = 2*m+1) (hx5 : x%5=0) (hy5 : y%5=0)
    (he : List.zipWith (· + ·) ((Nat.digits 4 x).take m) ((Nat.digits 4 x).reverse.take m) =
          List.zipWith (· + ·) ((Nat.digits 4 y).take m) ((Nat.digits 4 y).reverse.take m)) :
    R x = R y := by
  have form (t : ℕ) (h : (Nat.digits 4 t).length = 2*m+1) :
      ∃ a < 4,
        let w := List.zipWith (· + ·) ((Nat.digits 4 t).take m) ((Nat.digits 4 t).reverse.take m)
        R t = Nat.ofDigits 4 ((w ++ [2*a]) ++ w.reverse) := by
    obtain ⟨a, ha, hsplit⟩ := divide_word _ m h
    refine ⟨a, Nat.digits_lt_base (by decide) ha, ?_⟩
    have hm := middle_formula ((Nat.digits 4 t).take m) ((Nat.digits 4 t).reverse.take m)
      a (by simp)
    rw [← hsplit, Nat.ofDigits_digits] at hm
    exact hm
  obtain ⟨a, ha, hxa⟩ := form x hx
  obtain ⟨b, hb, hyb⟩ := form y hy
  dsimp only at hxa hyb
  rw [he] at hxa
  have hm : R x ≡ R y [MOD 5] := Eq.trans (preserve_five hx5) (preserve_five hy5).symm
  simp only [hxa, hyb, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append,
    List.length_singleton] at hm
  have hc := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ hm)
  have hc' := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 5 4)) hc
  have hab := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 5 2) hc'
  have heq : a = b := hab.eq_of_lt_of_lt (by omega) (by omega)
  rw [hxa, hyb, heq]


lemma entry_facts (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x : ℕ} (hx : 0 < x) (i : ℕ) :
    0 < J^[i] x ∧ (Nat.digits 4 (J^[i] x)).length = (Nat.digits 4 x).length + i ∧
      ∃ t, J^[i] x = R^[t] x := by
  induction i with
  | zero => exact ⟨hx, rfl, 0, rfl⟩
  | succ i ih =>
    obtain ⟨hp, hl, t, ht⟩ := ih
    have hreach : ∃ u, J (J^[i] x) = R^[u] x := by
      rw [hJ, ht]
      split
      · exact ⟨t+1, (Function.iterate_succ_apply' R t x).symm⟩
      split
      · exact ⟨t+2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply' R t x]⟩
      · exact ⟨t+3, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply' R (t+1) x,
          Function.iterate_succ_apply' R t x]⟩
    rw [Function.iterate_succ_apply' J]
    refine ⟨?_, ?_, hreach⟩
    · obtain ⟨u, hu⟩ := hreach
      rw [hu]
      exact positive_iterate hx u
    · rw [(jump_spec J hJ hp).1, hl, Nat.add_assoc]

lemma odd_entry (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x m : ℕ} (hx : 0 < x) (hs : (Nat.digits 4 x).length < 2*m+1) :
    let z := J^[2*m+1 - (Nat.digits 4 x).length] x
    (Nat.digits 4 z).length = 2*m+1 ∧ z%5 = 0 ∧ ∃ t, z = R^[t] x := by
  obtain ⟨_, hl, ht⟩ := entry_facts J hJ hx (2*m+1 - (Nat.digits 4 x).length)
  rw [Nat.add_sub_of_le hs.le] at hl
  refine ⟨hl, ?_, ht⟩
  rw [show 2*m+1 - (Nat.digits 4 x).length = 2*m - (Nat.digits 4 x).length + 1 by omega,
    Function.iterate_succ_apply' J, hJ]
  have hlen := (entry_facts J hJ hx (2*m - (Nat.digits 4 x).length)).2.1
  rw [Nat.add_sub_of_le (by omega : (Nat.digits 4 x).length ≤ 2*m)] at hlen
  have hf := even_five hlen
  split
  · exact hf
  split
  · exact preserve_five hf
  · exact preserve_five (preserve_five hf)

lemma seed_bounds : ∀ x ∈ terms, 0 < x ∧ x < 4^7 := by decide +kernel

lemma seed_len {x : ℕ} (hx : x ∈ terms) : (Nat.digits 4 x).length ≤ 7 :=
  (Nat.digits_length_le_iff (by decide) x).mpr (seed_bounds x hx).2

/-- Exact synchronized criterion. Arbitrarily late differences of the
half words are necessary and sufficient. In fact, a single equality of
those words at any sampled length yields a genuine intersection. -/
lemma separated_iff (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) {x y : ℕ} (hx : x ∈ terms) (hy : y ∈ terms) :
    let key (k a : ℕ) :=
      let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
      List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
    (∀ i j : ℕ, R^[i] x ≠ R^[j] y) ↔ ∀ N : ℕ, ∃ k ≥ N, key k x ≠ key k y := by
  have hx0 := (seed_bounds _ hx).1
  have hy0 := (seed_bounds _ hy).1
  have hx7 := seed_len hx
  have hy7 := seed_len hy
  constructor
  · intro h N
    refine ⟨N, le_rfl, ?_⟩
    dsimp only
    rw [show 15 + 2*N = 2*(N+7)+1 by omega]
    obtain ⟨hxl, hx5, i, hi⟩ := odd_entry J hJ hx0 (m := N+7) (by omega)
    obtain ⟨hyl, hy5, j, hj⟩ := odd_entry J hJ hy0 (m := N+7) (by omega)
    intro hkey
    have he := recover_step hxl hyl hx5 hy5 hkey
    apply h (i+1) (j+1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hi, ← hj]
    exact he
  · intro h i j he
    obtain ⟨k, hk, hne⟩ := h (Nat.digits 4 (R^[i] x)).length
    have hsync := align_collision J hJ hx0 hy0 he (d := 15+2*k) (by omega)
    apply hne
    dsimp only
    rw [hsync]


/- A kernel-computable certificate for a long finite prefix. Swap adjacent
blocks of 1, 2, 4, ... base-four digits in parallel using alternating
masks. The result is the ordinary reversal, padded to a power of two. -/
lemma and_parts {a b v m n : ℕ} (hv : v = 2^n) (ha : a < v) (hm : m < v) :
    ((a + v*b) &&& (m + v*m)) = (a &&& m) + v * (b &&& m) := by
  subst v
  rw [← Nat.mod_add_div ((a+2^n*b) &&& (m+2^n*m)) (2^n)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm,
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hm, zero_add, zero_add]

lemma and_quotient {u i : ℕ} (hu : u = 2^i) (x m : ℕ) :
    ((x / u) &&& m) = (x &&& (u*m)) / u := by
  subst u
  rw [Nat.and_div_two_pow, Nat.mul_div_cancel_left _ (by positivity)]

lemma and_quotient_parts {a b u v i n m : ℕ} (hu : u = 2^i) (hv : v = 2^n)
    (ha : a < v) (hm : u*m < v) :
    (((a + v*b) / u) &&& (m + v*m)) = ((a/u) &&& m) + v * ((b/u) &&& m) := by
  have hd : u ∣ (b &&& (u*m)) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hu, Nat.and_mod_two_pow, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), Nat.and_zero]
  rw [and_quotient hu, and_quotient hu a, and_quotient hu b,
    show u * (m + v*m) = u*m + v*(u*m) by ring, and_parts hv ha hm]
  obtain ⟨t, ht⟩ := hd
  have hp : 0 < u := by rw [hu]; positivity
  rw [ht, Nat.mul_div_cancel_left _ hp, show v * (u*t) = u * (v*t) by ring, Nat.add_mul_div_left _ _ hp]

lemma mask_exists {k i : ℕ} (hi : i < k) :
    ∃ m : ℕ, m * (4^(2^i)+1) + 1 = 4^(2^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
    · subst i
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 4^(2^k) ≠ (0:ℕ) by positivity)
      refine ⟨t, ?_⟩
      rw [ht, Nat.succ_eq_add_one]
      ring
    · obtain ⟨m, hm⟩ := ih h
      refine ⟨m + 4^(2^k)*m, ?_⟩
      rw [← hm]
      ring

lemma mask_value {u v m : ℕ} (hm : m*(u+1)+1=v) : (v-1)/(u+1) = m :=
  Nat.div_eq_of_eq_mul_left (by omega) (Nat.sub_eq_of_eq_add hm.symm)

lemma swap_parts {a b u v m i n : ℕ} (hu : u = 2^i) (hv : v = 2^n)
    (ha : a < v) (hm : m*(u+1)+1=v) :
    let f (mask x : ℕ) := (x &&& mask) * u + ((x/u) &&& mask)
    f ((v^2-1)/(u+1)) (a+v*b) = f ((v-1)/(u+1)) a + v*f ((v-1)/(u+1)) b ∧
    f ((v-1)/(u+1)) a < v := by
  have hm2 : (m+v*m)*(u+1)+1=v^2 := by rw [← hm]; ring
  have hm' : m*u + m + 1 = v := by simpa only [mul_add, mul_one] using hm
  have hmul : u*m < v := by rw [mul_comm]; omega
  dsimp only
  rw [mask_value hm, mask_value hm2, and_parts hv ha (by omega : m < v),
    and_quotient_parts hu hv ha hmul]
  constructor
  · ring
  · have hle := Nat.mul_le_mul_right u (show (a &&& m) ≤ m from Nat.and_le_right)
    have hle' : (a/u &&& m) ≤ m := Nat.and_le_right
    omega

lemma swap_half {a b v n : ℕ} (hv : v = 2^n) (ha : a < v) (hb : b < v) :
    let m := (v^2-1)/(v+1)
    ((a+v*b) &&& m) * v + (((a+v*b)/v) &&& m) = b+v*a := by
  have hp : 0 < v := by omega
  have hm : (v-1)*(v+1)+1 = v^2 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [ht, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  dsimp only
  rw [mask_value hm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add]
  subst v
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  ring


lemma four_pow2 (k : ℕ) : 4^(2^k) = (2:ℕ)^(2*(2^k)) := by rw [pow_mul]; rfl

lemma fold_splits (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    {k a : ℕ} (ha : a < 4^(2^k)) (b r : ℕ) (hr : r ≤ k) :
    (List.range r).foldl (S (k+1)) (a + 4^(2^k)*b) =
      (List.range r).foldl (S k) a + 4^(2^k) * (List.range r).foldl (S k) b ∧
    (List.range r).foldl (S k) a < 4^(2^k) := by
  induction r with
  | zero => exact ⟨rfl, ha⟩
  | succ r ih =>
    obtain ⟨he, hlt⟩ := ih (by omega)
    obtain ⟨m, hm⟩ := mask_exists (show r < k by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, he, hS]
    rw [pow_succ 2 k, pow_mul 4 (2^k) 2]
    exact swap_parts (four_pow2 r) (four_pow2 k) hlt hm

lemma fold_reverse (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k : ℕ) (l : List ℕ) (hl : l.length = 2^k) (hd : ∀ a ∈ l, a < 4) :
    (List.range k).foldl (S k) (Nat.ofDigits 4 l) = Nat.ofDigits 4 l.reverse := by
  induction k generalizing l with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    rfl
  | succ k ih =>
    let a := l.take (2^k)
    let b := l.drop (2^k)
    have he : a ++ b = l := List.take_append_drop _ _
    rw [pow_succ] at hl
    have ha : a.length = 2^k := by dsimp [a]; rw [List.length_take]; omega
    have hb : b.length = 2^k := by dsimp [b]; rw [List.length_drop]; omega
    have hda : ∀ x ∈ a, x < 4 := fun x hx => hd x (List.mem_of_mem_take hx)
    have hdb : ∀ x ∈ b, x < 4 := fun x hx => hd x (List.mem_of_mem_drop hx)
    have hlo : Nat.ofDigits 4 a < 4^(2^k) := by
      simpa only [ha] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 4) hda
    have hra : Nat.ofDigits 4 a.reverse < 4^(2^k) := by
      simpa only [List.length_reverse, ha] using
        (Nat.ofDigits_lt_base_pow_length (l := a.reverse) (by decide : 1 < 4)
          (fun x hx => hda x (List.mem_reverse.mp hx)))
    have hrb : Nat.ofDigits 4 b.reverse < 4^(2^k) := by
      simpa only [List.length_reverse, hb] using
        (Nat.ofDigits_lt_base_pow_length (l := b.reverse) (by decide : 1 < 4)
          (fun x hx => hdb x (List.mem_reverse.mp hx)))
    rw [← he, List.reverse_append, Nat.ofDigits_append, Nat.ofDigits_append,
      ha, List.length_reverse, hb, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [(fold_splits S hS hlo (Nat.ofDigits 4 b) k le_rfl).1,
      ih a ha hda, ih b hb hdb, hS, pow_succ 2 k, pow_mul 4 (2^k) 2]
    exact swap_half (four_pow2 k) hra hrb

lemma padded_reverse (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k x : ℕ) (hx : x < 4^(2^k)) :
    ((List.range k).foldl (S k) x) / (4^(2^k) / 4^(Nat.digits 4 x).length) =
      Nat.ofDigits 4 (Nat.digits 4 x).reverse := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mpr hx
  let l := Nat.digits 4 x
  let s := 2^k-l.length
  have ha : (l ++ List.replicate s 0).length = 2^k := by
    rw [List.length_append, List.length_replicate]
    dsimp [s, l]
    omega
  have hd : ∀ a ∈ l ++ List.replicate s 0, a < 4 := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact Nat.digits_lt_base (by decide) h
    · rw [(List.mem_replicate.mp h).2]; decide
  have h := fold_reverse S hS k _ ha hd
  rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits,
      List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, zero_add, List.length_replicate] at h
  rw [h, Nat.pow_div hl (by decide)]
  exact Nat.mul_div_cancel_left _ (by positivity)


/-- The power of four just above the argument is carried with the
argument. The bound on length growth suffices to update it. -/
lemma update_power (x : ℕ) :
    (if R x < 4^(Nat.digits 4 x).length then 4^(Nat.digits 4 x).length
      else 4 * 4^(Nat.digits 4 x).length) = 4^(Nat.digits 4 (R x)).length := by
  have h := next_length x
  split
  · rename_i hlt
    have hle := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mpr hlt
    rw [Nat.le_antisymm hle h.1]
  · rename_i hlt
    have hle := (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mpr (le_of_not_gt hlt)
    rw [show (Nat.digits 4 (R x)).length = (Nat.digits 4 x).length + 1 by omega, pow_succ']

lemma fast_correct (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k : ℕ) (F : ℕ × ℕ → ℕ × ℕ)
    (hF : ∀ v, F v =
      if v.1 < 4^(2^k) then
        let y := v.1 + (List.range k).foldl (S k) v.1 / (4^(2^k) / v.2)
        (y, if y < v.2 then v.2 else 4*v.2)
      else v)
    (x : ℕ) (hx : x < 4^(2^k)) :
    F (x, 4^(Nat.digits 4 x).length) = (R x, 4^(Nat.digits 4 (R x)).length) := by
  rw [hF]
  dsimp only
  rw [if_pos hx, padded_reverse S hS k x hx]
  exact Prod.ext rfl (update_power x)

lemma fast_run (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k : ℕ) (F : ℕ × ℕ → ℕ × ℕ)
    (hF : ∀ v, F v =
      if v.1 < 4^(2^k) then
        let y := v.1 + (List.range k).foldl (S k) v.1 / (4^(2^k) / v.2)
        (y, if y < v.2 then v.2 else 4*v.2)
      else v)
    (x i : ℕ) (h : (F^[i] (x, 4^(Nat.digits 4 x).length)).1 < 4^(2^k)) :
    F^[i] (x, 4^(Nat.digits 4 x).length) = (R^[i] x, 4^(Nat.digits 4 (R^[i] x)).length) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply' F] at h ⊢
    have hi : (F^[i] (x, 4^(Nat.digits 4 x).length)).1 < 4^(2^k) := by
      by_contra hn
      rw [hF, if_neg hn] at h
      exact hn h
    have he := ih hi
    rw [he] at hi ⊢
    rw [Function.iterate_succ_apply' R]
    exact fast_correct S hS k F hF _ hi

lemma fast_crossing (S : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ k x i, S k x i =
      let u := 4^(2^i)
      let mask := (4^(2^k)-1)/(u+1)
      (x &&& mask)*u + ((x/u) &&& mask))
    (k : ℕ) (F : ℕ × ℕ → ℕ × ℕ)
    (hF : ∀ v, F v =
      if v.1 < 4^(2^k) then
        let y := v.1 + (List.range k).foldl (S k) v.1 / (4^(2^k) / v.2)
        (y, if y < v.2 then v.2 else 4*v.2)
      else v)
    {d x u i b : ℕ} (hd : d+1 ≤ 2^k) (hu : u = 4^(Nat.digits 4 x).length)
    (h : let z := F^[i] (x,u)
         z.1 < 4^d ∧ 4^d ≤ (F z).1 ∧ (F (F z)).1 % 65537 = b) :
    (Nat.digits 4 (R^[i] x)).length = d ∧ (Nat.digits 4 (R (R^[i] x))).length = d+1 ∧
    R (R (R^[i] x)) % 65537 = b := by
  subst u
  dsimp only at h
  have hp : 4^d ≤ (4:ℕ)^(2^k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj := fast_run S hS k F hF x i (h.1.trans_le hp)
  rw [hj] at h
  have hx : R^[i] x < 4^d := h.1
  rw [fast_correct S hS k F hF _ (hx.trans_le hp)] at h
  have he := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mpr hx
  have he' := (Nat.lt_digits_length_iff (by decide : 1 < 4) (R (R^[i] x))).mpr h.2.1
  have hlen := next_length (R^[i] x)
  have hy : R (R^[i] x) < 4^(2^k) :=
    (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp (by omega)
  rw [fast_correct S hS k F hF _ hy] at h
  exact ⟨by omega, by omega, h.2.2⟩

/- Each group of numerical checks is compiled on its own. The
abstract predicate lets us combine them without evaluating R. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_0 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1 4 1089 59556 ∧
    P 3 4 1511 31733 ∧
    P 21 64 1093 32741 ∧
    P 22 64 1070 18366 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1 4 1089 59556 (by decide +kernel), ?_⟩
  refine ⟨cert 3 4 1511 31733 (by decide +kernel), ?_⟩
  refine ⟨cert 21 64 1093 32741 (by decide +kernel), ?_⟩
  exact cert 22 64 1070 18366 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_4 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 26 64 1126 12065 ∧
    P 29 64 1153 22398 ∧
    P 31 64 1078 23727 ∧
    P 55 64 1096 28338 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 26 64 1126 12065 (by decide +kernel), ?_⟩
  refine ⟨cert 29 64 1153 22398 (by decide +kernel), ?_⟩
  refine ⟨cert 31 64 1078 23727 (by decide +kernel), ?_⟩
  exact cert 55 64 1096 28338 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_8 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 256 1024 1088 10880 ∧
    P 258 1024 1107 3338 ∧
    P 262 1024 1104 64554 ∧
    P 266 1024 1071 57509 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 256 1024 1088 10880 (by decide +kernel), ?_⟩
  refine ⟨cert 258 1024 1107 3338 (by decide +kernel), ?_⟩
  refine ⟨cert 262 1024 1104 64554 (by decide +kernel), ?_⟩
  exact cert 266 1024 1071 57509 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_12 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 269 1024 1101 12098 ∧
    P 271 1024 1081 19070 ∧
    P 282 1024 1130 26242 ∧
    P 286 1024 1044 36722 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 269 1024 1101 12098 (by decide +kernel), ?_⟩
  refine ⟨cert 271 1024 1081 19070 (by decide +kernel), ?_⟩
  refine ⟨cert 282 1024 1130 26242 (by decide +kernel), ?_⟩
  exact cert 286 1024 1044 36722 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_16 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 287 1024 1103 30333 ∧
    P 302 1024 1132 17910 ∧
    P 312 1024 1048 6360 ∧
    P 413 1024 1084 30332 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 287 1024 1103 30333 (by decide +kernel), ?_⟩
  refine ⟨cert 302 1024 1132 17910 (by decide +kernel), ?_⟩
  refine ⟨cert 312 1024 1048 6360 (by decide +kernel), ?_⟩
  exact cert 413 1024 1084 30332 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_20 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 479 1024 1058 40805 ∧
    P 511 1024 1113 26365 ∧
    P 519 1024 1087 15075 ∧
    P 551 1024 1098 59968 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 479 1024 1058 40805 (by decide +kernel), ?_⟩
  refine ⟨cert 511 1024 1113 26365 (by decide +kernel), ?_⟩
  refine ⟨cert 519 1024 1087 15075 (by decide +kernel), ?_⟩
  exact cert 551 1024 1098 59968 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_24 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 555 1024 1095 36906 ∧
    P 719 1024 1094 49603 ∧
    P 795 1024 1082 45487 ∧
    P 799 1024 1059 7369 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 555 1024 1095 36906 (by decide +kernel), ?_⟩
  refine ⟨cert 719 1024 1094 49603 (by decide +kernel), ?_⟩
  refine ⟨cert 795 1024 1082 45487 (by decide +kernel), ?_⟩
  exact cert 799 1024 1059 7369 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_28 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1026 4096 1097 52700 ∧
    P 1029 4096 1076 56392 ∧
    P 1034 4096 1123 22576 ∧
    P 1037 4096 1108 53340 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1026 4096 1097 52700 (by decide +kernel), ?_⟩
  refine ⟨cert 1029 4096 1076 56392 (by decide +kernel), ?_⟩
  refine ⟨cert 1034 4096 1123 22576 (by decide +kernel), ?_⟩
  exact cert 1037 4096 1108 53340 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_32 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1066 4096 1126 51676 ∧
    P 1549 4096 1103 58494 ∧
    P 1790 4096 1109 34448 ∧
    P 2863 4096 1118 63916 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1066 4096 1126 51676 (by decide +kernel), ?_⟩
  refine ⟨cert 1549 4096 1103 58494 (by decide +kernel), ?_⟩
  refine ⟨cert 1790 4096 1109 34448 (by decide +kernel), ?_⟩
  exact cert 2863 4096 1118 63916 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_36 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 3087 4096 1078 29520 ∧
    P 3119 4096 1070 23846 ∧
    P 4096 16384 1100 41609 ∧
    P 4098 16384 1076 61485 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 3087 4096 1078 29520 (by decide +kernel), ?_⟩
  refine ⟨cert 3119 4096 1070 23846 (by decide +kernel), ?_⟩
  refine ⟨cert 4096 16384 1100 41609 (by decide +kernel), ?_⟩
  exact cert 4098 16384 1076 61485 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_40 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4102 16384 1052 27746 ∧
    P 4104 16384 1075 10738 ∧
    P 4106 16384 1090 31690 ∧
    P 4108 16384 1087 39205 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 4102 16384 1052 27746 (by decide +kernel), ?_⟩
  refine ⟨cert 4104 16384 1075 10738 (by decide +kernel), ?_⟩
  refine ⟨cert 4106 16384 1090 31690 (by decide +kernel), ?_⟩
  exact cert 4108 16384 1087 39205 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_44 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4109 16384 1096 17257 ∧
    P 4113 16384 1072 15922 ∧
    P 4114 16384 1131 36724 ∧
    P 4116 16384 1087 65273 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 4109 16384 1096 17257 (by decide +kernel), ?_⟩
  refine ⟨cert 4113 16384 1072 15922 (by decide +kernel), ?_⟩
  refine ⟨cert 4114 16384 1131 36724 (by decide +kernel), ?_⟩
  exact cert 4116 16384 1087 65273 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma block_48 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4117 16384 1036 7440 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  exact cert 4117 16384 1036 7440 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma combine_rows (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^9) then
          let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      1036 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^510 ∧ 4^510 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    ∃ l : List (ℕ × ℕ × ℕ × ℕ), l.map Prod.fst = terms ∧
    (l.map fun z => z.2.2.2).Nodup ∧ ∀ z ∈ l, P z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let l : List (ℕ × ℕ × ℕ × ℕ) :=
    [(1, 4, 1089, 59556),
     (3, 4, 1511, 31733),
     (21, 64, 1093, 32741),
     (22, 64, 1070, 18366),
     (26, 64, 1126, 12065),
     (29, 64, 1153, 22398),
     (31, 64, 1078, 23727),
     (55, 64, 1096, 28338),
     (256, 1024, 1088, 10880),
     (258, 1024, 1107, 3338),
     (262, 1024, 1104, 64554),
     (266, 1024, 1071, 57509),
     (269, 1024, 1101, 12098),
     (271, 1024, 1081, 19070),
     (282, 1024, 1130, 26242),
     (286, 1024, 1044, 36722),
     (287, 1024, 1103, 30333),
     (302, 1024, 1132, 17910),
     (312, 1024, 1048, 6360),
     (413, 1024, 1084, 30332),
     (479, 1024, 1058, 40805),
     (511, 1024, 1113, 26365),
     (519, 1024, 1087, 15075),
     (551, 1024, 1098, 59968),
     (555, 1024, 1095, 36906),
     (719, 1024, 1094, 49603),
     (795, 1024, 1082, 45487),
     (799, 1024, 1059, 7369),
     (1026, 4096, 1097, 52700),
     (1029, 4096, 1076, 56392),
     (1034, 4096, 1123, 22576),
     (1037, 4096, 1108, 53340),
     (1066, 4096, 1126, 51676),
     (1549, 4096, 1103, 58494),
     (1790, 4096, 1109, 34448),
     (2863, 4096, 1118, 63916),
     (3087, 4096, 1078, 29520),
     (3119, 4096, 1070, 23846),
     (4096, 16384, 1100, 41609),
     (4098, 16384, 1076, 61485),
     (4102, 16384, 1052, 27746),
     (4104, 16384, 1075, 10738),
     (4106, 16384, 1090, 31690),
     (4108, 16384, 1087, 39205),
     (4109, 16384, 1096, 17257),
     (4113, 16384, 1072, 15922),
     (4114, 16384, 1131, 36724),
     (4116, 16384, 1087, 65273),
     (4117, 16384, 1036, 7440)]

  refine ⟨l, by decide +kernel, by decide +kernel, ?_⟩
  unfold l
  simp only [List.forall_mem_cons]
  obtain ⟨v1, v3, v21, v22⟩ := block_0 P ok
  refine ⟨v1, v3, v21, v22, ?_⟩
  obtain ⟨v26, v29, v31, v55⟩ := block_4 P ok
  refine ⟨v26, v29, v31, v55, ?_⟩
  obtain ⟨v256, v258, v262, v266⟩ := block_8 P ok
  refine ⟨v256, v258, v262, v266, ?_⟩
  obtain ⟨v269, v271, v282, v286⟩ := block_12 P ok
  refine ⟨v269, v271, v282, v286, ?_⟩
  obtain ⟨v287, v302, v312, v413⟩ := block_16 P ok
  refine ⟨v287, v302, v312, v413, ?_⟩
  obtain ⟨v479, v511, v519, v551⟩ := block_20 P ok
  refine ⟨v479, v511, v519, v551, ?_⟩
  obtain ⟨v555, v719, v795, v799⟩ := block_24 P ok
  refine ⟨v555, v719, v795, v799, ?_⟩
  obtain ⟨v1026, v1029, v1034, v1037⟩ := block_28 P ok
  refine ⟨v1026, v1029, v1034, v1037, ?_⟩
  obtain ⟨v1066, v1549, v1790, v2863⟩ := block_32 P ok
  refine ⟨v1066, v1549, v1790, v2863, ?_⟩
  obtain ⟨v3087, v3119, v4096, v4098⟩ := block_36 P ok
  refine ⟨v3087, v3119, v4096, v4098, ?_⟩
  obtain ⟨v4102, v4104, v4106, v4108⟩ := block_40 P ok
  refine ⟨v4102, v4104, v4106, v4108, ?_⟩
  obtain ⟨v4109, v4113, v4114, v4116⟩ := block_44 P ok
  refine ⟨v4109, v4113, v4114, v4116, ?_⟩
  have v4117 := block_48 P ok
  refine ⟨v4117, ?_⟩
  simp


/- The four columns are seed, initial power of four, last index below
the threshold, and the residue after two more ordinary updates. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma finite_table :
    ∃ l : List (ℕ × ℕ × ℕ × ℕ), l.map Prod.fst = terms ∧
    (l.map fun z => z.2.2.2).Nodup ∧
    ∀ z ∈ l, 1036 ≤ z.2.2.1 ∧
      (Nat.digits 4 (R^[z.2.2.1] z.1)).length = 510 ∧
      (Nat.digits 4 (R (R^[z.2.2.1] z.1))).length = 511 ∧
      R (R (R^[z.2.2.1] z.1)) % 65537 = z.2.2.2 := by

  refine combine_rows (fun a _ i b =>
    1036 ≤ i ∧ (Nat.digits 4 (R^[i] a)).length = 510 ∧
    (Nat.digits 4 (R (R^[i] a))).length = 511 ∧ R (R (R^[i] a)) % 65537 = b) ?_
  intro a u i b h
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^9) then
      let y := v.1 + (List.range 9).foldl (S 9) v.1 / (4^(2^9) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  obtain ⟨hi, hu, he⟩ := h
  exact ⟨hi, fast_crossing S (fun _ _ _ => rfl) 9 J (fun _ => rfl)
    (d := 510) (x := a) (i := i) (b := b) (u := u) (by decide) hu he⟩

/-- The verified crossing table gives both a bound on all earlier
visits and an injection at the first visit to the chosen length. -/
lemma certified_level (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) :
    let V (a : ℕ) := J^[511 - (Nat.digits 4 a).length] a
    (∀ x ∈ terms, ∀ i : ℕ, i ≤ 1036 → (Nat.digits 4 (R^[i] x)).length < 511) ∧
    (∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → R (V x) ≠ R (V y)) := by
  obtain ⟨l, hmap, hnod, hrows⟩ := finite_table
  have mem (z) (hz : z ∈ l) : z.1 ∈ terms := by
    rw [← hmap]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  have value : ∀ z ∈ l, R (J^[511 - (Nat.digits 4 z.1).length] z.1) % 65537 = z.2.2.2 := by
    intro z hz
    obtain ⟨_, hp, hq, hr⟩ := hrows z hz
    have hv := align_iterate J hJ (seed_bounds _ (mem z hz)).1 z.2.2.1 (d := 511) (by omega)
    have hlt : (Nat.digits 4 (R^[z.2.2.1] z.1)).length <
        (Nat.digits 4 (R (R^[z.2.2.1] z.1))).length := by omega
    rw [hv, hp, show (511 : ℕ) - 510 = 1 by decide, Function.iterate_one, hJ, if_pos hlt]
    exact hr
  constructor
  · intro x hx i hi
    rw [← hmap] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hle : ∀ j : ℕ, i ≤ j → R^[i] z.1 ≤ R^[j] z.1 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (R_ge _)
    have hlen := Nat.le_length_digits_le 4 _ _ (hle _ (hi.trans (hrows z hz).1))
    exact hlen.trans_lt (by rw [(hrows z hz).2.1]; decide)
  · intro x hx y hy hne he
    rw [← hmap] at hx hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    have eq : z.2.2.2 = w.2.2.2 := (value z hz).symm.trans
      ((congrArg (fun t : ℕ => t % 65537) he).trans (value w hw))
    exact hne (congrArg Prod.fst (List.inj_on_of_nodup_map hnod hz hw eq))

/-- A collision anywhere below the certified length would identify
the two entries at the certified length, even with unrelated times. -/
lemma short_disjoint {a b i j : ℕ} (ha : a ∈ terms) (hb : b ∈ terms) (hne : a ≠ b)
    (hi : (Nat.digits 4 (R^[i] a)).length < 511) : R^[i] a ≠ R^[j] b := by
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  intro he
  apply (certified_level J (fun _ => rfl)).2 a ha b hb hne
  exact congrArg R (align_collision J (fun _ => rfl) (seed_bounds _ ha).1
    (seed_bounds _ hb).1 he hi)

/-- Unconditional. If even one of two orbits is within its first
1036 steps, it cannot meet the other orbit at any time. -/
lemma initial_disjoint : ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b →
    ∀ i : ℕ, i ≤ 1036 → ∀ j : ℕ, R^[i] a ≠ R^[j] b := by
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  intro a ha b hb hne i hi j
  exact short_disjoint ha hb hne ((certified_level J (fun _ => rfl)).1 a ha i hi)

lemma base_separation (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x)))
    {x y : ℕ} (hx : x ∈ terms) (hy : y ∈ terms) (hne : x ≠ y) :
    let key (k a : ℕ) :=
      let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
      List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
    key 248 x ≠ key 248 y := by
  have hxs := seed_len hx
  have hys := seed_len hy
  obtain ⟨hxl, hx5, _⟩ := odd_entry J hJ (seed_bounds _ hx).1 (m := 255) (by omega)
  obtain ⟨hyl, hy5, _⟩ := odd_entry J hJ (seed_bounds _ hy).1 (m := 255) (by omega)
  intro key he
  exact (certified_level J hJ).2 x hx y hy hne (recover_step hxl hyl hx5 hy5 he)

lemma triple_invariant (x i : ℕ) : R^[i] x % 3 = 0 ↔ x % 3 = 0 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have hstep (t : ℕ) : R t % 3 = 0 ↔ t % 3 = 0 := by
      have aux (w : List ℕ) : Nat.ofDigits 4 w % 3 = w.sum % 3 := by
        rw [Nat.ofDigits_mod 4 3, show 4%3 = 1 by decide, Nat.ofDigits_one]
      have h := aux (Nat.digits 4 t).reverse
      have h' := aux (Nat.digits 4 t)
      rw [List.sum_reverse] at h
      rw [Nat.ofDigits_digits] at h'
      unfold R
      omega
    rw [Function.iterate_succ_apply', hstep, ih]

lemma avoid_three (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x)))
    (h : ∀ a ∈ terms, a ≠ 3 → a % 3 = 0 → ∀ k : ℕ, 249 ≤ k →
      J^[15+2*k - (Nat.digits 4 a).length] a ≠ 5*4^(k+6)*(4^(k+7)-1))
    {a : ℕ} (ha : a ∈ terms) (hne : a ≠ 3) (ha3 : a % 3 = 0) (i j : ℕ) :
    R^[i] a ≠ R^[j] 3 := by
  intro he
  let k := 249 + (Nat.digits 4 (R^[i] a)).length
  apply h a ha hne ha3 k (by unfold k; omega)
  rw [← anchor_three J hJ k]
  exact align_collision J hJ (seed_bounds _ ha).1 (by decide : 0 < 3) he (by unfold k; omega)

lemma propagate (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x)))
    {x y : ℕ} (hx : x ∈ terms) (hy : y ∈ terms) (hne : x ≠ y) :
    let key (k a : ℕ) :=
      let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
      List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
    (∀ k : ℕ, 248 ≤ k → key (k+1) x = key (k+1) y → key k x = key k y) →
      ∀ i j : ℕ, R^[i] x ≠ R^[j] y := by
  intro key hstep
  apply (separated_iff J hJ hx hy).mpr
  intro N
  refine ⟨N+248, by omega, ?_⟩
  change key (N+248) x ≠ key (N+248) y
  induction N with
  | zero => exact base_separation J hJ hx hy hne
  | succ n ih =>
    rw [show n.succ + 248 = n + 248 + 1 by omega]
    exact fun e => ih (hstep _ (by omega) e)

/-- A first failure of the local propagation rule is a certificate of
intersection. Conversely any intersection, even at unrelated times,
produces such a failure beyond the checked base. -/
lemma local_witness_iff (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x)))
    {x y : ℕ} (hx : x ∈ terms) (hy : y ∈ terms) (hne : x ≠ y) :
    let key (k a : ℕ) :=
      let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
      List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
    (∃ i j : ℕ, R^[i] x = R^[j] y) ↔
      ∃ k : ℕ, 248 ≤ k ∧ key k x ≠ key k y ∧ key (k+1) x = key (k+1) y := by
  intro key
  constructor
  · rintro ⟨i, j, he⟩
    by_contra hn
    apply propagate J hJ hx hy hne _ i j he
    intro k hk hnext
    by_contra hdiff
    exact hn ⟨k, hk, hdiff, hnext⟩
  · rintro ⟨k, _, _, he⟩
    have hx7 := seed_len hx
    have hy7 := seed_len hy
    obtain ⟨hxl, hx5, i, hi⟩ := odd_entry J hJ (seed_bounds _ hx).1 (m := (k+1)+7) (by omega)
    obtain ⟨hyl, hy5, j, hj⟩ := odd_entry J hJ (seed_bounds _ hy).1 (m := (k+1)+7) (by omega)
    dsimp only [key] at he
    rw [show 15+2*(k+1) = 2*((k+1)+7)+1 by omega] at he
    refine ⟨i+1, j+1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hi, ← hj]
    exact recover_step hxl hyl hx5 hy5 he

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a091675.main := by
  intro h1 h2 h3 a ha b hb hne i j he
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  have hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x)) := fun _ => rfl
  have he3 : a % 3 = 0 ↔ b % 3 = 0 := by
    rw [← triple_invariant a i, ← triple_invariant b j, he]
  by_cases ha3 : a % 3 = 0
  · have hb3 := he3.mp ha3
    by_cases ha' : a = 3
    · subst a
      exact avoid_three J hJ h1 hb (Ne.symm hne) hb3 j i he.symm
    by_cases hb' : b = 3
    · subst b
      exact avoid_three J hJ h1 ha hne ha3 i j he
    exact propagate J hJ ha hb hne (h2 a ha b hb ha' hb' ha3 hb3) i j he
  · exact propagate J hJ ha hb hne (h3 a ha b hb ha3 (mt he3.mpr ha3)) i j he

end OMA.R_oeis_a091675_R2
