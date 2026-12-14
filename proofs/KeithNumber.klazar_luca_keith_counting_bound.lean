import FormalConjectures.Wikipedia.KeithNumber

namespace OMA
open Finset Real

-- Problem: Keith numbers — klazar luca keith counting bound
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/KeithNumber.lean:180 (declaration KeithNumber.klazar_luca_keith_counting_bound)
-- Credit: @DomTheDeveloper (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Original proof (written for this submission).

A window of length `n` is a function `ℕ → ℕ` supported on `[0, n)`; `stp` is one step of the Keith
recurrence and `S n m w` is the sum of the window after `m` steps, which is the last entry after
`m + 1` steps.  A number `N` with `n` digits `d` is Keith iff `S n m d = N` for some `m`.

* `S n m` is additive, so `S n m d = ∑ d_j ω_j` with `ω_j = S n m (unit j)`, and
  `ω_0 ≤ ω_j ≤ 2 ω_0`, `ω_j` nondecreasing in `j`.
* For a fixed `m` the place values `10 ^ (n - 1 - j)` decrease while the `ω_j` increase, so on the
  top `h = (n - 1) / 2` positions or on the bottom `h` positions the differences have one strict
  sign.  Splitting the digits there as `2 e + b` and applying Sperner's theorem to the bits `b`
  shows that at most `C(h, h/2) 5 ^ h 10 ^ (n - h)` digit vectors solve `S n m d = value d`.
* If the digit sum is at least `n`, the index `m` satisfies `n ω_0 < 10 ^ n ≤ 180 n ω_0`, which
  leaves at most `16` values of `m` because `ω_0` doubles every two steps.  At most `4 ^ n` digit
  vectors have digit sum below `n`.
Hence there are `O(10 ^ n / √n)` Keith numbers with `n` digits, and summing over `n` gives the bound.
-/

/-- One step of the Keith recurrence on windows `ℕ → ℕ` supported on `[0, n)`. -/
def stp (n : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j + 1 < n then w (j + 1) else if j + 1 = n then ∑ t ∈ range n, w t else 0

/-- The sum of the window after `m` steps. -/
def S (n m : ℕ) (w : ℕ → ℕ) : ℕ := ∑ t ∈ range n, (stp n)^[m] w t

/-- The unit window. -/
def unit (i : ℕ) : ℕ → ℕ := fun j => if j = i then 1 else 0

/-- The value of a window read as base-10 digits, most significant first. -/
def valr : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, w => w n + 10 * valr n w

lemma stp_add (n : ℕ) (u v : ℕ → ℕ) :
    stp n (u + v) = stp n u + stp n v := by
  funext j
  simp only [stp, Pi.add_apply]
  split_ifs
  · rfl
  · exact sum_add_distrib
  · rfl

lemma stp_zero (n : ℕ) : stp n 0 = 0 := by
  funext j
  simp [stp]

lemma iter_add (n : ℕ) : ∀ (m : ℕ) (u v : ℕ → ℕ),
    (stp n)^[m] (u + v) = (stp n)^[m] u + (stp n)^[m] v := by
  intro m
  induction m with
  | zero => intro u v; rfl
  | succ m ih =>
    intro u v
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      stp_add, ih]

lemma S_add (n m : ℕ) (u v : ℕ → ℕ) : S n m (u + v) = S n m u + S n m v := by simp [S, iter_add, sum_add_distrib]

lemma S_zero (n m : ℕ) : S n m 0 = 0 := by
  unfold S
  rw [Function.iterate_fixed (stp_zero n)]
  simp

lemma S_sum {ι : Type} (n m : ℕ) (D : Finset ι) (f : ι → ℕ → ℕ) :
    S n m (∑ i ∈ D, f i) = ∑ i ∈ D, S n m (f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [S_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, S_add, ih]

lemma S_smul (n m c : ℕ) (v : ℕ → ℕ) : S n m (c • v) = c * S n m v := by
  induction c with
  | zero => simp [S_zero]
  | succ c ih =>
    rw [succ_nsmul, S_add, ih]
    ring

lemma S_mono (n m : ℕ) (u v : ℕ → ℕ) (huv : ∀ j, u j ≤ v j) : S n m u ≤ S n m v := by
  have h : v = u + fun j => v j - u j := by aesop
  rw [h, S_add]
  simp

lemma S_succ_eq (n m : ℕ) (v : ℕ → ℕ) : S n (m + 1) v = S n m (stp n v) := by tauto

lemma sum_stp (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) :
    (∑ t ∈ range n, stp n w t) + w 0 = 2 * ∑ t ∈ range n, w t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ t ∈ range k, stp (k + 1) w t = ∑ t ∈ range k, w (t + 1) := by
    refine sum_congr rfl fun t ht => ?_
    have ht' : t < k := mem_range.mp ht
    simp [stp, ht']
  have h2 : stp (k + 1) w k = ∑ t ∈ range (k + 1), w t := by
    simp [stp]
  have h3 := sum_range_succ' w k
  rw [sum_range_succ, h1, h2]
  omega

/-- `S (m+1) + W_m(0) = 2 S m`. -/
lemma S_rec (n m : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) :
    S n (m + 1) w + (stp n)^[m] w 0 = 2 * S n m w := by
  unfold S
  rw [Function.iterate_succ_apply']
  exact sum_stp n hn _

lemma S_double (n m : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) : S n (m + 1) w ≤ 2 * S n m w := by
  have := S_rec n m hn w
  omega

lemma S_le_succ (n m : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) : S n m w ≤ S n (m + 1) w := by
  have h1 := S_rec n m hn w
  have h2 : (stp n)^[m] w 0 ≤ S n m w := by
    unfold S
    exact single_le_sum (f := fun t => (stp n)^[m] w t) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hn)
  omega

lemma S_le_of_le (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) (m m' : ℕ) (h : m ≤ m') :
    S n m w ≤ S n m' w := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (S_le_succ n _ hn w)

/-- The window sum at least doubles every two steps. -/
lemma S_growth (n m : ℕ) (hn : 2 ≤ n) (w : ℕ → ℕ) :
    2 * S n m w ≤ S n (m + 2) w := by
  have h1 := S_rec n m (by omega) w
  have h2 : S n (m + 2) w + (stp n)^[m + 1] w 0 = 2 * S n (m + 1) w :=
    S_rec n (m + 1) (by omega) w
  have h3 : (stp n)^[m + 1] w 0 = (stp n)^[m] w 1 := by
    rw [Function.iterate_succ_apply']
    simp only [stp]
    grind
  have h4 : (stp n)^[m] w 0 + (stp n)^[m] w 1 ≤ S n m w := by
    unfold S
    have hsub : ({0, 1} : Finset ℕ) ⊆ range n := by grind
    have hpair : ∑ t ∈ ({0, 1} : Finset ℕ), (stp n)^[m] w t
        = (stp n)^[m] w 0 + (stp n)^[m] w 1 := sum_pair (by norm_num)
    rw [← hpair]
    exact sum_le_sum_of_subset hsub
  omega

lemma S_growth_pow (n : ℕ) (hn : 2 ≤ n) (w : ℕ → ℕ) (m : ℕ) :
    ∀ t, 2 ^ t * S n m w ≤ S n (m + 2 * t) w := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h := S_growth n (m + 2 * t) hn w
    have e : m + 2 * (t + 1) = m + 2 * t + 2 := by ring
    rw [e, pow_succ]
    calc 2 ^ t * 2 * S n m w = 2 * (2 ^ t * S n m w) := by ring
      _ ≤ 2 * S n (m + 2 * t) w := Nat.mul_le_mul_left 2 ih
      _ ≤ S n (m + 2 * t + 2) w := h

lemma sum_unit (n i : ℕ) (hi : i < n) : ∑ t ∈ range n, unit i t = 1 := by simp_all [unit]

lemma S_zero_unit (n i : ℕ) (hi : i < n) : S n 0 (unit i) = 1 := by
  unfold S
  exact sum_unit n i hi

lemma stp_unit_zero (n : ℕ) (hn : 1 ≤ n) : stp n (unit 0) = unit (n - 1) := by
  funext j
  unfold stp
  by_cases h1 : j + 1 < n
  · grind [unit]
  · rw [if_neg h1]
    by_cases h2 : j + 1 = n
    · rw [if_pos h2, sum_unit n 0 (by omega)]
      unfold unit
      split_ifs <;> omega
    · grind [unit]

lemma stp_unit_succ (n i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) :
    stp n (unit i) = unit (i - 1) + unit (n - 1) := by
  funext j
  rw [Pi.add_apply]
  unfold stp
  by_cases h1 : j + 1 < n
  · grind [unit]
  · rw [if_neg h1]
    by_cases h2 : j + 1 = n
    · rw [if_pos h2, sum_unit n i hin]
      unfold unit
      split_ifs <;> omega
    · grind [unit]

/-- `S n m (unit i)` is nondecreasing in `i`. -/
lemma S_unit_step (n : ℕ) : ∀ i, i + 1 < n → ∀ m,
    S n m (unit i) ≤ S n m (unit (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro hi m
    cases m with
    | zero =>
      exact le_of_eq (by rw [S_zero_unit n 0 (by omega), S_zero_unit n (0 + 1) (by omega)])
    | succ m =>
      rw [S_succ_eq, S_succ_eq, stp_unit_zero n (by omega),
        stp_unit_succ n (0 + 1) (by omega) (by omega), S_add]
      exact Nat.le_add_left _ _
  | succ i ih =>
    intro hi m
    cases m with
    | zero =>
      exact le_of_eq (by
        rw [S_zero_unit n (i + 1) (by omega), S_zero_unit n (i + 1 + 1) (by omega)])
    | succ m =>
      rw [S_succ_eq, S_succ_eq, stp_unit_succ n (i + 1) (by omega) (by omega),
        stp_unit_succ n (i + 1 + 1) (by omega) (by omega), S_add, S_add]
      have h := ih (by omega) m
      simp only [Nat.add_sub_cancel]
      exact Nat.add_le_add_right h _

lemma S_unit_mono (n m : ℕ) : ∀ i j, i ≤ j → j < n →
    S n m (unit i) ≤ S n m (unit j) := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_refl _
  | step hle ih =>
    intro hj
    exact le_trans (ih (by omega)) (S_unit_step n _ (by omega) m)

lemma S_unit_le (n m i : ℕ) (hi : i < n) :
    S n m (unit i) ≤ 2 * S n m (unit 0) := by
  have h1 := S_unit_mono n m i (n - 1) (by omega) (by omega)
  have h2 : S n m (unit (n - 1)) = S n (m + 1) (unit 0) := by
    rw [S_succ_eq, stp_unit_zero n (by omega)]
  have h3 := S_double n m (by omega) (unit 0)
  omega

/-- Expansion of `S n m` along the unit windows. -/
lemma S_expand (n m : ℕ) (v : ℕ → ℕ) (hv : ∀ j, n ≤ j → v j = 0) :
    S n m v = ∑ j ∈ range n, v j * S n m (unit j) := by
  have hv' : v = ∑ j ∈ range n, v j • unit j := by
    funext k
    rw [Finset.sum_apply]
    have hterm : ∀ j ∈ range n, (v j • unit j) k = if k = j then v j else 0 := by simp [unit]
    rw [sum_congr rfl hterm, sum_ite_eq]
    grind
  conv_lhs => rw [hv']
  rw [S_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [S_smul]

lemma valr_add (n : ℕ) (u v : ℕ → ℕ) : valr n (u + v) = valr n u + valr n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valr, ih, Pi.add_apply]
    ring

lemma valr_zero (n : ℕ) : valr n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [valr, ih]

lemma valr_sum {ι : Type} (n : ℕ) (D : Finset ι) (f : ι → ℕ → ℕ) :
    valr n (∑ i ∈ D, f i) = ∑ i ∈ D, valr n (f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [valr_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, valr_add, ih]

lemma valr_unit_ge (n i : ℕ) (hi : n ≤ i) : valr n (unit i) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valr, ih (by omega), unit]
    rw [if_neg (by omega)]

lemma valr_unit (n i : ℕ) (hi : i < n) : valr n (unit i) = 10 ^ (n - 1 - i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [valr]
    by_cases h : i = n
    · subst h
      rw [valr_unit_ge i i (le_refl i)]
      simp [unit]
    · have hi' : i < n := by omega
      rw [ih hi']
      have e : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [e, pow_succ]
      simp only [unit]
      rw [if_neg (by omega)]
      ring

lemma valr_lt (n : ℕ) (v : ℕ → ℕ) (hv : ∀ j, v j ≤ 9) : valr n v < 10 ^ n := by
  induction n with
  | zero => simp [valr]
  | succ n ih =>
    simp only [valr]
    have := hv n
    rw [pow_succ]
    omega

lemma list_sum_range (n : ℕ) (w : ℕ → ℕ) :
    ((List.range n).map w).sum = ∑ t ∈ range n, w t := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, ih, sum_range_succ]

lemma list_eq_map (L : List ℕ) :
    L = (List.range L.length).map (fun j => L.getD j 0) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h1 : ((fun j => (a :: t).getD j 0) ∘ Nat.succ) = fun j => t.getD j 0 := by grind
    rw [h1, ← ih]
    simp

lemma kws_map (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℕ) :
    KeithNumber.keithWindowStep ((List.range n).map w) = (List.range n).map (stp n w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold KeithNumber.keithWindowStep
  rw [list_sum_range]
  have h1 : ((List.range (k + 1)).map w).tail = (List.range k).map (fun j => w (j + 1)) := by simp [List.range_succ_eq_map]
  have h2 : (List.range (k + 1)).map (stp (k + 1) w)
      = (List.range k).map (fun j => w (j + 1)) ++ [∑ t ∈ range (k + 1), w t] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro j hj
      have hj' : j < k := List.mem_range.mp hj
      simp [stp, hj']
    · simp [stp]
  rw [h1, h2]

lemma kws_iter (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (w : ℕ → ℕ) :
    (KeithNumber.keithWindowStep^[m]) ((List.range n).map w)
      = (List.range n).map ((stp n)^[m] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, kws_map n hn, Function.iterate_succ_apply']

lemma getLast_map (k : ℕ) (u : ℕ → ℕ) :
    ((List.range (k + 1)).map u).getLast? = some (u k) := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]

lemma ofDigits_map (n : ℕ) (w : ℕ → ℕ) :
    Nat.ofDigits 10 ((List.range n).map w).reverse = valr n w := by
  induction n with
  | zero => simp [valr]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons, ih]
    simp [valr]

/-- A Keith number solves `S n m d = value d` for its own digit window `d`. -/
lemma keith_model (N : ℕ) (hK : KeithNumber.IsKeithNumber N) :
    (∃ m, S (Nat.digits 10 N).length m (fun j => (Nat.digits 10 N).reverse.getD j 0) = N) ∧
      valr (Nat.digits 10 N).length (fun j => (Nat.digits 10 N).reverse.getD j 0) = N := by
  obtain ⟨-, hN, m, hm, hlast⟩ := hK
  have hpos : 1 ≤ (Nat.digits 10 N).length := by
    have h1 := Nat.lt_base_pow_length_digits (b := 10) (m := N) (by norm_num)
    grind
  have hLmap : (Nat.digits 10 N).reverse
      = (List.range (Nat.digits 10 N).length).map (fun j => (Nat.digits 10 N).reverse.getD j 0) := by
    have h := list_eq_map (Nat.digits 10 N).reverse
    rw [List.length_reverse] at h
    exact h
  have hval : valr (Nat.digits 10 N).length (fun j => (Nat.digits 10 N).reverse.getD j 0)
      = N := by
    rw [← ofDigits_map, ← hLmap, List.reverse_reverse, Nat.ofDigits_digits]
  refine ⟨?_, hval⟩
  rw [hLmap, kws_iter _ hpos] at hlast
  obtain ⟨k, hk⟩ : ∃ k, (Nat.digits 10 N).length = k + 1 :=
    ⟨(Nat.digits 10 N).length - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨m', ?_⟩
  rw [hk] at hlast ⊢
  rw [getLast_map, Function.iterate_succ_apply'] at hlast
  have h3 := Option.some.inj hlast
  have h4 : ∀ W : ℕ → ℕ, stp (k + 1) W k = ∑ t ∈ range (k + 1), W t := by simp [stp]
  rw [h4] at h3
  unfold S
  exact h3

/-- A digit vector as a window. -/
def hat (n : ℕ) (d : Fin n → Fin 10) : ℕ → ℕ :=
  fun j => if h : j < n then ((d ⟨j, h⟩ : Fin 10) : ℕ) else 0

/-- Round a digit down to an even digit. -/
def evn (a : Fin 10) : Fin 10 := ⟨2 * ((a : ℕ) / 2), by have := a.isLt; omega⟩

/-- Round the digits in the block down to even digits. -/
def rho {n h : ℕ} (blk : Fin h → Fin n) (d : Fin n → Fin 10) : Fin n → Fin 10 :=
  fun j => if j ∈ univ.image blk then evn (d j) else d j

/-- The set of block positions carrying an odd digit. -/
def sig {n h : ℕ} (blk : Fin h → Fin n) (d : Fin n → Fin 10) : Finset (Fin h) :=
  univ.filter (fun i => ((d (blk i) : Fin 10) : ℕ) % 2 = 1)

lemma hat_lt (n : ℕ) (d : Fin n → Fin 10) (j : ℕ) (hj : j < n) :
    hat n d j = ((d ⟨j, hj⟩ : Fin 10) : ℕ) := by
  unfold hat
  rw [dif_pos hj]

lemma hat_ge (n : ℕ) (d : Fin n → Fin 10) (j : ℕ) (hj : n ≤ j) : hat n d j = 0 := by grind [hat]

lemma hat_le (n : ℕ) (d : Fin n → Fin 10) (j : ℕ) : hat n d j ≤ 9 := by
  by_cases hj : j < n
  · rw [hat_lt n d j hj]
    have := (d ⟨j, hj⟩).isLt
    omega
  · rw [hat_ge n d j (by omega)]
    omega

lemma hat_sum (n : ℕ) (d : Fin n → Fin 10) :
    ∑ j ∈ range n, hat n d j = ∑ j : Fin n, ((d j : Fin 10) : ℕ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => hat_lt n d j j.isLt

lemma rho_blk {n h : ℕ} (blk : Fin h → Fin n) (d : Fin n → Fin 10) (i : Fin h) :
    rho blk d (blk i) = evn (d (blk i)) := by
  unfold rho
  rw [if_pos (mem_image_of_mem blk (mem_univ i))]

lemma rho_not {n h : ℕ} (blk : Fin h → Fin n) (d : Fin n → Fin 10) (j : Fin n)
    (hj : j ∉ univ.image blk) : rho blk d j = d j := by
  unfold rho
  rw [if_neg hj]

lemma mem_sig {n h : ℕ} (blk : Fin h → Fin n) (d : Fin n → Fin 10) (i : Fin h) :
    i ∈ sig blk d ↔ ((d (blk i) : Fin 10) : ℕ) % 2 = 1 := by
  unfold sig
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩

lemma half_eq {n h : ℕ} (blk : Fin h → Fin n) (d d' : Fin n → Fin 10)
    (hrho : rho blk d = rho blk d') (i : Fin h) :
    ((d (blk i) : Fin 10) : ℕ) / 2 = ((d' (blk i) : Fin 10) : ℕ) / 2 := by
  have h1 := congrFun hrho (blk i)
  rw [rho_blk, rho_blk] at h1
  have h2 : 2 * (((d (blk i) : Fin 10) : ℕ) / 2) = 2 * (((d' (blk i) : Fin 10) : ℕ) / 2) :=
    congrArg Fin.val h1
  omega

/-- Two digit vectors in the same cube differ by the indicator of the new odd positions. -/
lemma hat_cube {n h : ℕ} (blk : Fin h → Fin n) (hblk : Function.Injective blk)
    (d d' : Fin n → Fin 10) (hrho : rho blk d = rho blk d')
    (hsub : sig blk d ⊆ sig blk d') :
    hat n d' = hat n d + ∑ i ∈ sig blk d' \ sig blk d, unit (blk i) := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply]
  by_cases hj : j < n
  · rw [hat_lt n d' j hj, hat_lt n d j hj]
    by_cases hex : ∃ i, i ∈ sig blk d' \ sig blk d ∧ ((blk i : Fin n) : ℕ) = j
    · obtain ⟨i, hi, hij⟩ := hex
      have hsum : ∑ i' ∈ sig blk d' \ sig blk d, unit (blk i') j = 1 := by
        rw [sum_eq_single_of_mem i hi]
        · grind [unit]
        · grind [= unit]
      rw [hsum]
      have he : (⟨j, hj⟩ : Fin n) = blk i := Fin.ext hij.symm
      rw [he]
      obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
      rw [mem_sig] at hi1 hi2
      have hhalf := half_eq blk d d' hrho i
      omega
    · have hsum : ∑ i' ∈ sig blk d' \ sig blk d, unit (blk i') j = 0 := by
        apply sum_eq_zero
        intro i' hi'
        unfold unit
        rw [if_neg]
        intro h'
        exact hex ⟨i', hi', h'.symm⟩
      rw [hsum, Nat.add_zero]
      by_cases himg : (⟨j, hj⟩ : Fin n) ∈ univ.image blk
      · obtain ⟨i, -, hi⟩ := mem_image.mp himg
        have hhalf := half_eq blk d d' hrho i
        have hpar : i ∈ sig blk d' → i ∈ sig blk d := by
          intro h1
          by_contra h2
          exact hex ⟨i, mem_sdiff.mpr ⟨h1, h2⟩, by rw [hi]⟩
        have hpar' : i ∈ sig blk d → i ∈ sig blk d' := fun h1 => hsub h1
        rw [mem_sig, mem_sig] at hpar hpar'
        rw [← hi]
        omega
      · have h1 := congrFun hrho ⟨j, hj⟩
        rw [rho_not blk d _ himg, rho_not blk d' _ himg] at h1
        rw [h1]
  · rw [hat_ge n d' j (by omega), hat_ge n d j (by omega)]
    symm
    rw [Nat.zero_add]
    apply sum_eq_zero
    intro i' _
    unfold unit
    rw [if_neg]
    have := (blk i').isLt
    omega

/-- In one cube the solutions form an antichain, so Sperner's theorem bounds their number. -/
lemma lo_fiber (n h : ℕ) (blk : Fin h → Fin n) (hblk : Function.Injective blk)
    (A B : (ℕ → ℕ) → ℕ)
    (hA : ∀ (D : Finset (Fin h)) (v : ℕ → ℕ),
      A (v + ∑ i ∈ D, unit (blk i)) = A v + ∑ i ∈ D, A (unit (blk i)))
    (hB : ∀ (D : Finset (Fin h)) (v : ℕ → ℕ),
      B (v + ∑ i ∈ D, unit (blk i)) = B v + ∑ i ∈ D, B (unit (blk i)))
    (hsign : (∀ i, B (unit (blk i)) < A (unit (blk i))) ∨
      (∀ i, A (unit (blk i)) < B (unit (blk i))))
    (F : Fin n → Fin 10) (fib : Finset (Fin n → Fin 10))
    (hfib : ∀ d ∈ fib, A (hat n d) = B (hat n d) ∧ rho blk d = F) :
    fib.card ≤ h.choose (h / 2) := by
  classical
  have hinj : Set.InjOn (sig blk) (fib : Set (Fin n → Fin 10)) := by
    intro d hd d' hd' hsig
    have hrho : rho blk d = rho blk d' :=
      (hfib d (mem_coe.mp hd)).2.trans (hfib d' (mem_coe.mp hd')).2.symm
    funext j
    by_cases hj : j ∈ univ.image blk
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hj
      have h1 := half_eq blk d d' hrho i
      have h2 : i ∈ sig blk d ↔ i ∈ sig blk d' := by rw [hsig]
      rw [mem_sig, mem_sig] at h2
      apply Fin.ext
      omega
    · have h1 := congrFun hrho j
      rw [rho_not blk d j hj, rho_not blk d' j hj] at h1
      exact h1
  rw [← card_image_of_injOn hinj]
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (fib.image (sig blk))) := by
    refine fun S hS S' hS' hne hsub => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp (mem_coe.mp hS)
    obtain ⟨d', hd', rfl⟩ := mem_image.mp (mem_coe.mp hS')
    obtain ⟨hsol, hdF⟩ := hfib d hd
    obtain ⟨hsol', hdF'⟩ := hfib d' hd'
    have hrho : rho blk d = rho blk d' := hdF.trans hdF'.symm
    have hcube := hat_cube blk hblk d d' hrho hsub
    have hne' : (sig blk d' \ sig blk d).Nonempty := by grind
    rw [hcube, hA, hB] at hsol'
    rcases hsign with hs | hs
    · have hlt := sum_lt_sum_of_nonempty hne' (fun i _ => hs i)
      omega
    · have hlt := sum_lt_sum_of_nonempty hne' (fun i _ => hs i)
      omega
  have h1 := hanti.sperner
  rwa [Fintype.card_fin] at h1

/-- Anti-concentration: few digit vectors solve `A d = B d`. -/
lemma lo (n h : ℕ) (blk : Fin h → Fin n) (hblk : Function.Injective blk)
    (A B : (ℕ → ℕ) → ℕ)
    (hA : ∀ (D : Finset (Fin h)) (v : ℕ → ℕ),
      A (v + ∑ i ∈ D, unit (blk i)) = A v + ∑ i ∈ D, A (unit (blk i)))
    (hB : ∀ (D : Finset (Fin h)) (v : ℕ → ℕ),
      B (v + ∑ i ∈ D, unit (blk i)) = B v + ∑ i ∈ D, B (unit (blk i)))
    (hsign : (∀ i, B (unit (blk i)) < A (unit (blk i))) ∨
      (∀ i, A (unit (blk i)) < B (unit (blk i)))) :
    (univ.filter (fun d : Fin n → Fin 10 => A (hat n d) = B (hat n d))).card
      ≤ h.choose (h / 2) * (5 ^ h * 10 ^ (n - h)) := by
  classical
  have hE : (univ.image evn : Finset (Fin 10)).card = 5 := by decide
  have himg : (univ.image blk).card = h := by
    rw [card_image_of_injective _ hblk, card_univ, Fintype.card_fin]
  have hT : (Fintype.piFinset (fun j : Fin n =>
      if j ∈ univ.image blk then (univ.image evn : Finset (Fin 10))
      else univ)).card = 5 ^ h * 10 ^ (n - h) := by
    rw [Fintype.card_piFinset]
    have hprod : ∀ j : Fin n, (if j ∈ univ.image blk
        then (univ.image evn : Finset (Fin 10)) else univ).card
        = if j ∈ univ.image blk then 5 else 10 := by
      intro j
      split_ifs
      · exact hE
      · simp
    rw [prod_congr rfl (fun j _ => hprod j), prod_ite, prod_const,
      prod_const]
    have h1 : (univ.filter (fun j : Fin n => j ∈ univ.image blk)).card = h := by aesop
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j : Fin n => j ∈ univ.image blk)
    rw [h1, card_univ, Fintype.card_fin] at h2
    have h3 : (univ.filter (fun j : Fin n => ¬ j ∈ univ.image blk)).card = n - h := by
      omega
    rw [h1, h3]
  rw [← hT]
  refine card_le_mul_card_image_of_maps_to (f := rho blk) ?_ (h.choose (h / 2)) ?_
  · grind [rho, Fintype.mem_piFinset]
  · intro F _
    exact lo_fiber n h blk hblk A B hA hB hsign F _ (fun d hd =>
      ⟨(mem_filter.mp (mem_filter.mp hd).1).2, (mem_filter.mp hd).2⟩)

/-- For each `m`, few digit vectors solve `S n m d = value d`. -/
lemma lo_main (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    (univ.filter (fun d : Fin n → Fin 10 =>
      S n m (hat n d) = valr n (hat n d))).card
      ≤ ((n - 1) / 2).choose ((n - 1) / 2 / 2) * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2)) := by
  have hh : 2 * ((n - 1) / 2) + 1 ≤ n := by omega
  have hadd : ∀ (blk : Fin ((n - 1) / 2) → Fin n) (D : Finset (Fin ((n - 1) / 2))) (v : ℕ → ℕ),
      S n m (v + ∑ i ∈ D, unit (blk i))
        = S n m v + ∑ i ∈ D, S n m (unit (blk i)) := by
    intro blk D v
    rw [S_add, S_sum]
  have hadd' : ∀ (blk : Fin ((n - 1) / 2) → Fin n) (D : Finset (Fin ((n - 1) / 2))) (v : ℕ → ℕ),
      valr n (v + ∑ i ∈ D, unit (blk i))
        = valr n v + ∑ i ∈ D, valr n (unit (blk i)) := by
    intro blk D v
    rw [valr_add, valr_sum]
  by_cases hmid : valr n (unit ((n - 1) / 2)) ≤ S n m (unit ((n - 1) / 2))
  · refine lo n ((n - 1) / 2)
      (fun i => ⟨n - (n - 1) / 2 + (i : ℕ), by have := i.isLt; omega⟩) ?_
      (S n m) (valr n) (hadd _) (hadd' _) (Or.inl ?_)
    · intro i i' hii
      have e : n - (n - 1) / 2 + (i : ℕ) = n - (n - 1) / 2 + (i' : ℕ) := congrArg Fin.val hii
      exact Fin.ext (by omega)
    · intro i
      show valr n (unit (n - (n - 1) / 2 + (i : ℕ)))
        < S n m (unit (n - (n - 1) / 2 + (i : ℕ)))
      have h1 : valr n (unit (n - (n - 1) / 2 + (i : ℕ)))
          < valr n (unit ((n - 1) / 2)) := by
        rw [valr_unit n _ (by omega), valr_unit n _ (by omega)]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 := S_unit_mono n m ((n - 1) / 2) (n - (n - 1) / 2 + (i : ℕ)) (by omega) (by omega)
      omega
  · refine lo n ((n - 1) / 2) (fun i => ⟨(i : ℕ), by have := i.isLt; omega⟩) ?_
      (S n m) (valr n) (hadd _) (hadd' _) (Or.inr ?_)
    · intro i i' hii
      have e : (i : ℕ) = (i' : ℕ) := congrArg (@Fin.val n) hii
      exact Fin.ext e
    · intro i
      show S n m (unit (i : ℕ)) < valr n (unit (i : ℕ))
      have h1 : valr n (unit ((n - 1) / 2)) < valr n (unit (i : ℕ)) := by
        rw [valr_unit n _ (by omega), valr_unit n _ (by omega)]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 := S_unit_mono n m (i : ℕ) ((n - 1) / 2) (by omega) (by omega)
      omega

/-- At most `4 ^ n` digit vectors have digit sum below `n`. -/
lemma card_atyp (n : ℕ) :
    (univ.filter (fun d : Fin n → Fin 10 => ∑ j, ((d j : Fin 10) : ℕ) < n)).card
      ≤ 4 ^ n := by
  have hw : ∑ a : Fin 10, 2 ^ (9 - (a : ℕ)) = 1023 := by decide
  have htot : ∑ d : Fin n → Fin 10, ∏ j, 2 ^ (9 - ((d j : Fin 10) : ℕ)) = 1023 ^ n := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 10)))
      (fun _ a => 2 ^ (9 - (a : ℕ)))
    rw [Fintype.piFinset_univ] at h
    rw [← h, prod_congr rfl (fun _ _ => hw), prod_const, card_univ,
      Fintype.card_fin]
  have hweight : ∀ d ∈ univ.filter (fun d : Fin n → Fin 10 =>
      ∑ j, ((d j : Fin 10) : ℕ) < n), 2 ^ (8 * n) ≤ ∏ j, 2 ^ (9 - ((d j : Fin 10) : ℕ)) := by
    intro d hd
    have hσ := (mem_filter.mp hd).2
    rw [prod_pow_eq_pow_sum]
    apply Nat.pow_le_pow_right (by norm_num)
    have hs : ∑ j : Fin n, (9 - ((d j : Fin 10) : ℕ)) + ∑ j : Fin n, ((d j : Fin 10) : ℕ)
        = 9 * n := by
      rw [← sum_add_distrib]
      have hj : ∀ j : Fin n, 9 - ((d j : Fin 10) : ℕ) + ((d j : Fin 10) : ℕ) = 9 := by omega
      rw [sum_congr rfl (fun j _ => hj j), sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have h1 := card_nsmul_le_sum _ _ _ hweight
  rw [smul_eq_mul] at h1
  have h2 : ∑ d ∈ univ.filter (fun d : Fin n → Fin 10 =>
      ∑ j, ((d j : Fin 10) : ℕ) < n), ∏ j, 2 ^ (9 - ((d j : Fin 10) : ℕ)) ≤ 1023 ^ n := by
    rw [← htot]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have h3 : (1023 : ℕ) ^ n ≤ 4 ^ n * 2 ^ (8 * n) := by
    have e : (4 : ℕ) ^ n * 2 ^ (8 * n) = 1024 ^ n := by
      rw [pow_mul, ← mul_pow]
      ring
    rw [e]
    exact Nat.pow_le_pow_left (by norm_num) n
  exact Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans h2 h3)) (by positivity)

/-- A nondecreasing sequence that doubles every two steps stays in a window of ratio `180` for at
most `16` indices. -/
lemma range_bound (n : ℕ) (U : ℕ → ℕ) (hmono : ∀ m, U m ≤ U (m + 1))
    (hgrow : ∀ m t, 2 ^ t * U m ≤ U (m + 2 * t)) :
    ∃ m₀, ∀ m, n * U m < 10 ^ n → 10 ^ (n - 1) ≤ 18 * n * U m → m₀ ≤ m ∧ m < m₀ + 16 := by
  classical
  by_cases hex : ∃ m, 10 ^ (n - 1) ≤ 18 * n * U m
  · refine ⟨Nat.find hex, fun m h1 h2 => ⟨Nat.find_min' hex h2, ?_⟩⟩
    by_contra hge
    have hm0 := Nat.find_spec hex
    have hle : U (Nat.find hex + 2 * 8) ≤ U m := monotone_nat_of_le_succ hmono (by omega)
    have hg := hgrow (Nat.find hex) 8
    have hn1 : 1 ≤ n := by grind
    have e : 10 ^ n = 10 * 10 ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      grind
    have h3 : 256 * (n * U (Nat.find hex)) ≤ n * U m := by nlinarith
    have h4 : 18 * n * U (Nat.find hex) = 18 * (n * U (Nat.find hex)) := by ring
    rw [h4] at hm0
    rw [e] at h1
    omega
  · aesop

/-- The index of a solution with digit sum at least `n` is confined by `ω_0`. -/
lemma index_bounds (n : ℕ) (d : Fin n → Fin 10) (m : ℕ)
    (hm : S n m (hat n d) = valr n (hat n d))
    (hσ : n ≤ ∑ j, ((d j : Fin 10) : ℕ))
    (hval : 10 ^ (n - 1) ≤ valr n (hat n d)) :
    n * S n m (unit 0) < 10 ^ n ∧ 10 ^ (n - 1) ≤ 18 * n * S n m (unit 0) := by
  have hexp := S_expand n m (hat n d) (fun j hj => hat_ge n d j hj)
  have hsum := hat_sum n d
  have hlt := valr_lt n (hat n d) (hat_le n d)
  have hlow : (∑ j ∈ range n, hat n d j) * S n m (unit 0)
      ≤ S n m (hat n d) := by
    rw [hexp, sum_mul]
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _
      (S_unit_mono n m 0 j (Nat.zero_le j) (mem_range.mp hj))
  have hup : S n m (hat n d)
      ≤ (∑ j ∈ range n, hat n d j) * (2 * S n m (unit 0)) := by
    rw [hexp, sum_mul]
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _
      (S_unit_le n m j (mem_range.mp hj))
  have hσ9 : ∑ j ∈ range n, hat n d j ≤ 9 * n := by
    calc ∑ j ∈ range n, hat n d j ≤ ∑ _j ∈ range n, 9 :=
          sum_le_sum fun j _ => hat_le n d j
      _ = 9 * n := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  rw [← hsum] at hσ
  constructor
  · nlinarith
  · nlinarith

/-- The number of digit vectors of length `n` that solve the Keith equation. -/
lemma card_keith_vec (n : ℕ) (hn : 2 ≤ n) (X : Finset (Fin n → Fin 10))
    (hX : ∀ d ∈ X, (∃ m, S n m (hat n d) = valr n (hat n d)) ∧
      10 ^ (n - 1) ≤ valr n (hat n d)) :
    X.card ≤ 4 ^ n + 16 * (((n - 1) / 2).choose ((n - 1) / 2 / 2)
      * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2))) := by
  classical
  obtain ⟨m₀, hm₀⟩ := range_bound n (fun m => S n m (unit 0))
    (fun m => S_le_succ n m (by omega) (unit 0))
    (fun m t => S_growth_pow n hn (unit 0) m t)
  have hcover : X ⊆ (univ.filter (fun d : Fin n → Fin 10 =>
      ∑ j, ((d j : Fin 10) : ℕ) < n)) ∪
      (range 16).biUnion (fun t => univ.filter (fun d : Fin n → Fin 10 =>
        S n (m₀ + t) (hat n d) = valr n (hat n d))) := by
    intro d hd
    obtain ⟨⟨m, hm⟩, hval⟩ := hX d hd
    by_cases hσ : ∑ j, ((d j : Fin 10) : ℕ) < n
    · grind
    · refine mem_union_right _ ?_
      have hidx := index_bounds n d m hm (by omega) hval
      obtain ⟨h1, h2⟩ := hm₀ m hidx.1 hidx.2
      refine mem_biUnion.mpr ⟨m - m₀, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [show m₀ + (m - m₀) = m by omega]
      exact hm
  refine le_trans (card_le_card hcover) (le_trans (card_union_le _ _) ?_)
  refine Nat.add_le_add (card_atyp n) ?_
  refine le_trans card_biUnion_le ?_
  exact le_trans (sum_le_sum (fun t _ => lo_main n hn (m₀ + t)))
    (le_of_eq (by rw [sum_const, card_range, smul_eq_mul]))

/-- The digit vector of `N`. -/
def dig (n N : ℕ) : Fin n → Fin 10 :=
  fun j => ⟨(Nat.digits 10 N).reverse.getD j 0 % 10, Nat.mod_lt _ (by norm_num)⟩

lemma hat_dig (n N : ℕ) (hlen : (Nat.digits 10 N).length = n) :
    hat n (dig n N) = fun j => (Nat.digits 10 N).reverse.getD j 0 := by
  funext j
  by_cases hj : j < n
  · rw [hat_lt n _ j hj]
    show (Nat.digits 10 N).reverse.getD j 0 % 10 = (Nat.digits 10 N).reverse.getD j 0
    apply Nat.mod_eq_of_lt
    rw [List.getD_reverse j (by rw [hlen]; exact hj), Nat.getD_digits _ _ (by norm_num)]
    exact Nat.mod_lt _ (by norm_num)
  · rw [hat_ge n _ j (by omega)]
    symm
    apply List.getD_eq_default
    rw [List.length_reverse, hlen]
    omega

/-- The number of Keith numbers with exactly `n` digits. -/
lemma card_keith_len (n : ℕ) (hn : 2 ≤ n) (K : Finset ℕ)
    (hK : ∀ N ∈ K, KeithNumber.IsKeithNumber N ∧ (Nat.digits 10 N).length = n) :
    K.card ≤ 4 ^ n + 16 * (((n - 1) / 2).choose ((n - 1) / 2 / 2)
      * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2))) := by
  classical
  have hvalN : ∀ N ∈ K, valr n (hat n (dig n N)) = N := by
    intro N hN
    obtain ⟨hk, hlen⟩ := hK N hN
    have h1 := (keith_model N hk).2
    rw [hlen, ← hat_dig n N hlen] at h1
    omega
  have hinj : Set.InjOn (dig n) (K : Set ℕ) := by
    intro N hN N' hN' hdd
    calc N = valr n (hat n (dig n N)) := (hvalN N (mem_coe.mp hN)).symm
      _ = valr n (hat n (dig n N')) := by rw [hdd]
      _ = N' := hvalN N' (mem_coe.mp hN')
  rw [← card_image_of_injOn hinj]
  apply card_keith_vec n hn
  intro d hd
  obtain ⟨N, hN, rfl⟩ := mem_image.mp hd
  obtain ⟨hk, hlen⟩ := hK N hN
  obtain ⟨m, hm⟩ := (keith_model N hk).1
  rw [hlen, ← hat_dig n N hlen] at hm
  have hval := hvalN N hN
  refine ⟨⟨m, by rw [hm, hval]⟩, ?_⟩
  rw [hval]
  have h10 := Nat.base_pow_length_digits_le 10 N (by norm_num) (by have := hk.2.1; omega)
  rw [hlen] at h10
  have e : 10 ^ n = 10 * 10 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    grind
  omega

lemma cb_bound (j : ℕ) : (2 * j + 1) * (Nat.centralBinom j) ^ 2 ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.succ_mul_centralBinom_succ j
    have key : (j + 1) ^ 2 * ((2 * (j + 1) + 1) * (Nat.centralBinom (j + 1)) ^ 2)
        ≤ (j + 1) ^ 2 * 16 ^ (j + 1) := by
      have e : (j + 1) ^ 2 * ((2 * (j + 1) + 1) * (Nat.centralBinom (j + 1)) ^ 2)
          = (2 * (j + 1) + 1) * ((j + 1) * Nat.centralBinom (j + 1)) ^ 2 := by ring
      have e2 : (2 * (j + 1) + 1) * (2 * (2 * j + 1) * Nat.centralBinom j) ^ 2
          = 4 * (2 * j + 3) * (2 * j + 1) * ((2 * j + 1) * (Nat.centralBinom j) ^ 2) := by ring
      have h3 : 4 * (2 * j + 3) * (2 * j + 1) ≤ 16 * (j + 1) ^ 2 := by nlinarith
      rw [e, h, e2]
      calc 4 * (2 * j + 3) * (2 * j + 1) * ((2 * j + 1) * (Nat.centralBinom j) ^ 2)
          ≤ 4 * (2 * j + 3) * (2 * j + 1) * 16 ^ j := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (j + 1) ^ 2 * 16 ^ j := Nat.mul_le_mul_right _ h3
        _ = (j + 1) ^ 2 * 16 ^ (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- The middle binomial coefficient is at most `2 ^ h / √(h + 1)`. -/
lemma mid_bound (h : ℕ) : (h + 1) * (h.choose (h / 2)) ^ 2 ≤ 4 ^ h := by
  have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' h
  · subst hj
    have h1 := cb_bound j
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    have e1 : 2 * j / 2 = j := by omega
    have e2 : (4 : ℕ) ^ (2 * j) = 16 ^ j := by rw [pow_mul, h16]
    rw [e1, e2]
    exact h1
  · subst hj
    have h1 := cb_bound (j + 1)
    have hcb : Nat.centralBinom (j + 1) = 2 * (2 * j + 1).choose j := by grind [Nat.centralBinom_eq_two_mul_choose, Nat.choose_succ_succ, Nat.choose_symm_half]
    have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : (4 : ℕ) ^ (2 * j + 1) = 4 * 16 ^ j := by rw [pow_succ, pow_mul, h16, mul_comm]
    have e3 : (16 : ℕ) ^ (j + 1) = 16 * 16 ^ j := by ring
    rw [e1, e2]
    rw [hcb, e3] at h1
    nlinarith [h1, Nat.zero_le (((2 * j + 1).choose j) ^ 2)]

lemma num_a (n : ℕ) : 16 ^ n * n ≤ 100 ^ n := by
  have h0 : n < 2 ^ n := Nat.lt_two_pow_self
  have h1 : n ≤ 6 ^ n := le_trans h0.le (Nat.pow_le_pow_left (by norm_num) n)
  calc 16 ^ n * n ≤ 16 ^ n * 6 ^ n := Nat.mul_le_mul_left _ h1
    _ = (16 * 6) ^ n := (mul_pow 16 6 n).symm
    _ ≤ 100 ^ n := Nat.pow_le_pow_left (by norm_num) n

lemma num_b (n : ℕ) (hn : 1 ≤ n) :
    (((n - 1) / 2).choose ((n - 1) / 2 / 2) * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2))) ^ 2 * n
      ≤ 4 * 100 ^ n := by
  have hmid := mid_bound ((n - 1) / 2)
  obtain ⟨h, hh⟩ : ∃ h, h = (n - 1) / 2 := ⟨_, rfl⟩
  rw [← hh] at hmid ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = h.choose (h / 2) := ⟨_, rfl⟩
  rw [← hC] at hmid ⊢
  have hn2 : n ≤ 2 * (h + 1) := by omega
  have e1 : (C * (5 ^ h * 10 ^ (n - h))) ^ 2 = C ^ 2 * (25 ^ h * 100 ^ (n - h)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul', pow_mul']
    ring
  have e2 : (4 : ℕ) ^ h * (25 ^ h * 100 ^ (n - h)) = 100 ^ n := by
    calc (4 : ℕ) ^ h * (25 ^ h * 100 ^ (n - h)) = (4 * 25) ^ h * 100 ^ (n - h) := by
          rw [mul_pow, mul_assoc]
      _ = 100 ^ h * 100 ^ (n - h) := by norm_num
      _ = 100 ^ (h + (n - h)) := (pow_add 100 h (n - h)).symm
      _ = 100 ^ n := by grind
  rw [e1]
  calc C ^ 2 * (25 ^ h * 100 ^ (n - h)) * n
      ≤ C ^ 2 * (25 ^ h * 100 ^ (n - h)) * (2 * (h + 1)) := Nat.mul_le_mul_left _ hn2
    _ = 2 * ((h + 1) * C ^ 2 * (25 ^ h * 100 ^ (n - h))) := by ring
    _ ≤ 2 * (4 ^ h * (25 ^ h * 100 ^ (n - h))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hmid)
    _ = 2 * 100 ^ n := by rw [e2]
    _ ≤ 4 * 100 ^ n := Nat.mul_le_mul_right _ (by norm_num)

lemma per_len_real (n : ℕ) (hn : 2 ≤ n) :
    ((4 ^ n + 16 * (((n - 1) / 2).choose ((n - 1) / 2 / 2)
      * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2))) : ℕ) : ℝ)
      ≤ 33 * ((10 : ℝ) ^ n / sqrt n) := by
  have ha := num_a n
  have hb := num_b n (by omega)
  generalize ((n - 1) / 2).choose ((n - 1) / 2 / 2)
    * (5 ^ ((n - 1) / 2) * 10 ^ (n - (n - 1) / 2)) = LO at hb ⊢
  have hr : (0 : ℝ) < sqrt n := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsq : sqrt (n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  have hA : (4 : ℝ) ^ n * sqrt n ≤ 10 ^ n := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    have h1 : ((4 : ℝ) ^ n * sqrt n) ^ 2 = (16 : ℝ) ^ n * n := by
      rw [mul_pow, hsq, ← pow_mul, mul_comm n 2, pow_mul]
      ring
    have h2 : ((10 : ℝ) ^ n) ^ 2 = (100 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      ring
    rw [h1, h2]
    exact_mod_cast ha
  have hB : (LO : ℝ) * sqrt n ≤ 2 * 10 ^ n := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    have h1 : ((LO : ℝ) * sqrt n) ^ 2 = (LO : ℝ) ^ 2 * n := by grind
    have h2 : (2 * (10 : ℝ) ^ n) ^ 2 = 4 * (100 : ℝ) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      ring
    rw [h1, h2]
    exact_mod_cast hb
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ hr]
  nlinarith [hA, hB]

lemma geo (L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Icc 1 L, (10 : ℝ) ^ n / sqrt n ≤ 2 * ((10 : ℝ) ^ L / sqrt L) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num [Icc_self]
  | succ L hL ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < sqrt L := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < L))
    have hpos' : (0 : ℝ) < sqrt ((L + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
    have hsq : sqrt ((L + 1 : ℕ) : ℝ) ≤ 5 * sqrt L := by
      rw [sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg L)]
      push_cast
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      grind
    have hstep : 2 * ((10 : ℝ) ^ L / sqrt L)
        ≤ (10 : ℝ) ^ (L + 1) / sqrt ((L + 1 : ℕ) : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hpos hpos', pow_succ]
      have h10 : (0 : ℝ) < 10 ^ L := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq h10.le]
    linarith

end OMA
open OMA Finset Real in
theorem OMA.solution : type_of% @KeithNumber.klazar_luca_keith_counting_bound := by
  classical
  refine ⟨1980, by norm_num, fun x hx => ?_⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Finset ℕ,
      K = (Icc 10 x).filter (fun N => KeithNumber.IsKeithNumber N) := ⟨_, rfl⟩
  have hmemK : ∀ N, N ∈ K ↔ (10 ≤ N ∧ N ≤ x) ∧ KeithNumber.IsKeithNumber N := by grind
  have hset : {N : ℕ | N ≤ x ∧ KeithNumber.IsKeithNumber N} = (K : Set ℕ) := by
    ext N
    rw [mem_coe, hmemK]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.2.1, h1⟩, h2⟩
    · grind
  rw [hset, Set.ncard_coe_finset]
  obtain ⟨L, hLdef⟩ : ∃ L, L = (Nat.digits 10 x).length := ⟨_, rfl⟩
  have hxL : x < 10 ^ L := by simp [hLdef, Nat.lt_base_pow_length_digits]
  have hL1 : 1 ≤ L := by grind
  have hlenN : ∀ N ∈ K, (Nat.digits 10 N).length ∈ Icc 2 L := by
    intro N hN
    obtain ⟨⟨h10, hNx⟩, -⟩ := (hmemK N).mp hN
    rw [mem_Icc]
    constructor
    · by_contra h
      have h1 : (Nat.digits 10 N).length ≤ 1 := by omega
      have h2 := Nat.lt_base_pow_length_digits (b := 10) (m := N) (by norm_num)
      have h3 : 10 ^ (Nat.digits 10 N).length ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
      omega
    · simp_all [Nat.le_length_digits_le]
  have hcard : K.card = ∑ n ∈ Icc 2 L,
      (K.filter (fun N => (Nat.digits 10 N).length = n)).card :=
    card_eq_sum_card_fiberwise hlenN
  have hper : ∀ n ∈ Icc 2 L,
      ((K.filter (fun N => (Nat.digits 10 N).length = n)).card : ℝ)
        ≤ 33 * ((10 : ℝ) ^ n / sqrt n) := by
    intro n hn
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    have h1 := card_keith_len n hn2 (K.filter (fun N => (Nat.digits 10 N).length = n))
      (fun N hN => ⟨((hmemK N).mp (mem_filter.mp hN).1).2, (mem_filter.mp hN).2⟩)
    exact le_trans (Nat.cast_le.mpr h1) (per_len_real n hn2)
  have hLpos : (0 : ℝ) < sqrt L := sqrt_pos.mpr (by exact_mod_cast hL1)
  have hcount : (K.card : ℝ) ≤ 66 * ((10 : ℝ) ^ L / sqrt L) := by
    rw [hcard]
    push_cast
    calc ∑ n ∈ Icc 2 L, ((K.filter (fun N => (Nat.digits 10 N).length = n)).card : ℝ)
        ≤ ∑ n ∈ Icc 2 L, 33 * ((10 : ℝ) ^ n / sqrt n) := sum_le_sum hper
      _ ≤ ∑ n ∈ Icc 1 L, 33 * ((10 : ℝ) ^ n / sqrt n) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by norm_num))
            (fun n _ _ => by positivity)
      _ = 33 * ∑ n ∈ Icc 1 L, (10 : ℝ) ^ n / sqrt n := by rw [mul_sum]
      _ ≤ 33 * (2 * ((10 : ℝ) ^ L / sqrt L)) :=
          mul_le_mul_of_nonneg_left (geo L hL1) (by norm_num)
      _ = 66 * ((10 : ℝ) ^ L / sqrt L) := by ring
  have hxpos : (0 : ℝ) < x := by positivity
  have hlogpos : 0 < log (x : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < x))
  have hspos : 0 < sqrt (log (x : ℝ)) := sqrt_pos.mpr hlogpos
  have h10L : (10 : ℝ) ^ L ≤ 10 * x := by
    have h := Nat.base_pow_length_digits_le 10 x (by norm_num) (by omega)
    rw [← hLdef] at h
    exact_mod_cast h
  have hlogle : log (x : ℝ) ≤ 9 * L := by
    have hxlt : (x : ℝ) ≤ (10 : ℝ) ^ L := by exact_mod_cast hxL.le
    have h1 := log_le_log hxpos hxlt
    rw [log_pow] at h1
    have h2 : log 10 ≤ 9 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      grind
    nlinarith
  have hs3 : sqrt (log (x : ℝ)) ≤ 3 * sqrt L := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg L)]
    grind
  have hfin : 66 * ((10 : ℝ) ^ L / sqrt L)
      ≤ 1980 * ((x : ℝ) / sqrt (log (x : ℝ))) := by
    have e1 : (10 : ℝ) ^ L / sqrt L ≤ 10 * x / sqrt L :=
      div_le_div_of_nonneg_right h10L hLpos.le
    have e2 : 10 * (x : ℝ) / sqrt L ≤ 30 * ((x : ℝ) / sqrt (log (x : ℝ))) := by
      rw [div_le_iff₀ hLpos]
      have h1 : (x : ℝ) / sqrt (log (x : ℝ)) * sqrt (log (x : ℝ)) = x :=
        div_mul_cancel₀ _ hspos.ne'
      nlinarith
    linarith
  grind

