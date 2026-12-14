import OMAReductions.R_oeis_a369615_R2

/- The certificates use a proper factor when available and otherwise test
   Fermat at base two. The exponent in each test is an exact power of
   three or a small multiple of a power of two, so only cubing or squaring
   modulo the candidate is needed. -/
lemma oma_factor (n d : ℕ) (h : 1 < d ∧ d < n ∧ n % d = 0) : ¬ n.Prime := by
  intro hn
  exact h.1.ne' ((Nat.prime_def_lt.mp hn).2 d h.2.1 (Nat.dvd_of_mod_eq_zero h.2.2))

def oma_sq (n x : ℕ) : ℕ := x * x % n

def oma_iter (n x k : ℕ) : ℕ := (oma_sq n)^[k] x

lemma oma_iter_eq (n x k : ℕ) (hx : x < n) :
    oma_iter n x k = x ^ (2 ^ k) % n := by
  unfold oma_iter
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, oma_sq, ← Nat.mul_mod,
      pow_succ 2 k, pow_mul, pow_two]

def oma_cube (n x : ℕ) : ℕ := x * x * x % n

def oma_ter (n x k : ℕ) : ℕ := (oma_cube n)^[k] x

lemma oma_ter_eq (n x k : ℕ) (hx : x < n) :
    oma_ter n x k = x ^ (3 ^ k) % n := by
  unfold oma_ter
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, oma_cube, ← pow_three',
      ← Nat.pow_mod, pow_succ 3 k, pow_mul]

lemma oma_witness (n b e a c : ℕ) (h : e + a = n * c) (hp : n.Prime) :
    b ^ e * b ^ a % n = b ^ c % n := by
  have : Fact n.Prime := ⟨hp⟩
  rw [← pow_add, h, pow_mul]
  apply (ZMod.natCast_eq_natCast_iff' _ _ n).mp
  simp only [Nat.cast_pow, ZMod.pow_card]

lemma oma_witness_plus (n b e c : ℕ) (h : e = n * c + 1) (hp : n.Prime) :
    b ^ e % n = b ^ (c + 1) % n := by
  have : Fact n.Prime := ⟨hp⟩
  rw [h, pow_succ, pow_mul, pow_succ]
  apply (ZMod.natCast_eq_natCast_iff' _ _ n).mp
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.pow_card]

def oma_test (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

lemma oma_bad (n d : ℕ) (h : oma_test n d = true) : ¬ n.Prime :=
  oma_factor n d (of_decide_eq_true h)

def oma_A (k v : ℕ) : Bool :=
  let u := if v % 2 = 0 then 3 else 6
  let n := u * 2^k + 1
  if v/2 = 1 then decide (2^u < n ∧ oma_iter n (2^u) k * 2 % n ≠ 2 % n)
  else oma_test n (v/2)

def oma_B (k v : ℕ) : Bool :=
  let u := if v % 2 = 0 then 3 else 6
  let n := u * 2^k - 1
  if v/2 = 1 then decide (2^u < n ∧ 1 ≤ u * 2^k ∧ oma_iter n (2^u) k ≠ 4 % n)
  else oma_test n (v/2)

def oma_C (k v : ℕ) : Bool :=
  let x := 3^k
  let n := (x-1)/2
  let m := (x+1)/4
  if 200000 ≤ v then oma_test k (v-200000)
  else if v = 2 then decide (2 < n ∧ x = n * 2 + 1 ∧ oma_ter n 2 k ≠ 8 % n)
  else if v = 3 then decide (2 < m ∧ x + 1 = m * 4 ∧ oma_ter m 2 k * 2 % m ≠ 16 % m)
  else oma_test (if v%2 = 0 then n else m) (v/2)

lemma oma_A_ok (k v : ℕ) (h : oma_A k v = true) :
    ¬ ((3*2^k+1).Prime ∧ (6*2^k+1).Prime) := by
  rintro ⟨ha,hb⟩
  let u := if v % 2 = 0 then 3 else 6
  let n := u * 2^k + 1
  have hp : n.Prime := by unfold n u; split <;> assumption
  change (if v/2 = 1 then decide (2^u < n ∧ oma_iter n (2^u) k * 2 % n ≠ 2 % n)
    else oma_test n (v/2)) = true at h
  split at h
  · obtain ⟨hx,hy⟩ := of_decide_eq_true h
    apply hy
    rw [oma_iter_eq _ _ _ hx, ← pow_mul, Nat.mod_mul_mod]
    exact oma_witness n 2 (u * 2^k) 1 1 (by simp [n]) hp
  · exact oma_bad _ _ h hp

lemma oma_B_ok (k v : ℕ) (h : oma_B k v = true) :
    ¬ ((3*2^k-1).Prime ∧ (6*2^k-1).Prime) := by
  rintro ⟨ha,hb⟩
  let u := if v % 2 = 0 then 3 else 6
  let n := u * 2^k - 1
  have hp : n.Prime := by unfold n u; split <;> assumption
  change (if v/2 = 1 then decide (2^u < n ∧ 1 ≤ u * 2^k ∧ oma_iter n (2^u) k ≠ 4 % n)
    else oma_test n (v/2)) = true at h
  split at h
  · obtain ⟨hx,hl,hy⟩ := of_decide_eq_true h
    apply hy
    rw [oma_iter_eq _ _ _ hx, ← pow_mul]
    exact oma_witness_plus n 2 (u * 2^k) 1 (by unfold n; omega) hp
  · exact oma_bad _ _ h hp

lemma oma_C_ok (k v : ℕ) (h : oma_C k v = true) (hk : k.Prime) :
    ¬ (((3^k-1)/2).Prime ∧ ((3^k+1)/4).Prime) := by
  rintro ⟨ha,hb⟩
  unfold oma_C at h
  dsimp only at h
  split at h
  · exact oma_bad _ _ h hk
  split at h
  · obtain ⟨hx,he,hy⟩ := of_decide_eq_true h
    apply hy
    rw [oma_ter_eq _ _ _ hx]
    exact oma_witness_plus _ 2 _ 2 he ha
  split at h
  · obtain ⟨hx,he,hy⟩ := of_decide_eq_true h
    apply hy
    rw [oma_ter_eq _ _ _ hx, Nat.mod_mul_mod]
    exact oma_witness _ 2 _ 1 4 he hb
  split at h
  · exact oma_bad _ _ h ha
  · exact oma_bad _ _ h hb

/- Blocks store certificates least significant first. A 7-bit digit of 127
   introduces an 18-bit entry. For a factor certificate the low bit selects
   the member of the pair. Codes 2 and 3 select Fermat tests. In the last
   range codes starting at 200000 instead certify a divisor of the index.
   All digits are checked in the kernel. -/
def oma_digit (v : ℕ) := if v%128 = 127 then v/128%262144 else v%128
def oma_tail (v : ℕ) := if v%128 = 127 then v/128/262144 else v/128

def oma_check (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m+1, k, v => f k (oma_digit v) && oma_check f m (k+1) (oma_tail v)

def oma_range (f : ℕ → ℕ → Bool) (l r : ℕ) : Prop :=
  ∀ k : ℕ, l ≤ k → k < r → ∃ d, f k d = true

lemma oma_checked (f : ℕ → ℕ → Bool) (l r v : ℕ)
    (h : oma_check f (r-l) l v = true) : oma_range f l r := by
  suffices hh : ∀ m i w, oma_check f m i w = true → oma_range f i (i+m) by
    intro k hl hr
    exact hh (r-l) l v h k hl (by omega)
  intro m
  induction m with
  | zero => intro i w _ k h₁ h₂; omega
  | succ m ih =>
    intro i w hw k h₁ h₂
    rw [oma_check, Bool.and_eq_true] at hw
    rcases eq_or_lt_of_le h₁ with rfl | hlt
    · exact ⟨_,hw.1⟩
    · exact ih (i+1) (oma_tail w) hw.2 k hlt (by omega)

lemma oma_join {f : ℕ → ℕ → Bool} {l m r : ℕ}
    (x : oma_range f l m) (y : oma_range f m r) : oma_range f l r := by
  intro k hl hr
  rcases lt_or_ge k m with h|h
  · exact x k hl h
  · exact y k h hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_128 : oma_range oma_A 128 328 :=
  oma_checked oma_A 128 328 0x142c70f142c7a6142cb0e142c70f142c780317fc50b043850b1c3c50b1e5c50b0030bf8e142c70f142c7a6142c00cafe3850b1c3c50b1e00d37f142f50e142c70f142c7bb142cb0e142c70f142c7a6142c00c2fe3850b1c3c50b1e5c50b743850b1c3c50b1e004f7f142c0a2ffe3850b1c3c50b1e9850b063850b1c3c50b1e0850b2c3850b1c3c50b1e0850b0027bf8e142c70f142c797142cc13bfe3850b1c3c50b1fac50b0099ff8e142c70f142c7f7142dd0e142c70f142c7a6142cb0e142c70f142c782 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_328 : oma_range oma_A 328 528 :=
  oma_checked oma_A 328 528 0x50b1e0ceb7f142c0087fe3850b1c3c50b1eec50b0063bf8e142c70f142c7a6142cb0e142c70f142c782142dd0e142c70f142c797142eabaafe3850b1c3c50b1e9850b0029bf8e142c70f142c782142c00cffe3850b1c3c50b1e0850b2c3850b1c3c50b1e9850bd43850b1c3c50b1e5c50b00b7ff8e142c70f142c78ceb7fc50b743850b1c3c50b1e9850b0021ff8e142c70f142c78013dfc50b2c3850b1c3c50b1e29bfff142c0267fe3850b1c3c50b1e5c50b0687ff8e142c70f142c7bb142c009efe3850b1c3c50b1e0850b03a8bf8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_528 : oma_range oma_A 528 728 :=
  oma_checked oma_A 528 728 0x50b0030bf8e142c70f142c797142c02b6fe3850b1c3c50b1e0067ff142c018afe3850b1c3c50b1e004f7f142c10e142c70f142c7a6142cb0e142c70f142c782142c268bfe3850b1c3c50b1e5c50b743850b1c3c50b1e9850b0465ff8e142c70f142c7eb142c00c2fe3850b1c3c50b1e02bdff142cb0e142c70f142c7a6142c27f2fe3850b1c3c50b1e5c50b00dbff8e142c70f142c782142f50e142c70f142c7a6142dd0e142c70f142c780437fc50b2c3850b1c3c50b1e08597f142c0e97fe3850b1c3c50b1e5c50b0030bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_728 : oma_range oma_A 728 928 :=
  oma_checked oma_A 728 928 0x50b1c3c50b1e0ae5ff142cb0e142c70f142c78019ffc50b743850b1c3c50b1e5c50bd43850b1c3c50b1e0850b0032bf8e142c70f142c78145ffc50b0030bf8e142c70f142c7a6142cb0e142c70f142c7bb142c10e142c70f142c797142c1606fe3850b1c3c50b1e9850b743850b1c3c50b1e01b7ff142c009efe3850b1c3c50b1e0293ff142cb0e142c70f142c7a6142c0087fe3850b1c3c50b1e5c50b0030bf8e142c70f142c7bb142c03e7fe3850b1c3c50b1e9850b06d5ff8e142c70f142c7806ddfc50b2c3850b1c3c50b1f02f5ff (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_928 : oma_range oma_A 928 1128 :=
  oma_checked oma_A 928 1128 0x50b1e10fdff142c009efe3850b1c3c50b1e9850b0030bf8e142c70f142c7bb142cb0e142c70f142c783617fc50b2a1bff8e142c70f142c797142dd0e142c70f142c7805d5fc50b0030bf8e142c70f142c782142f50e142c70f142c7a6142cb0e142c70f142c78f3c7fc50b043850b1c3c50b1e5c50b0030bf8e142c70f142c7a6142c0507fe3850b1c3c50b1e82cfff142dd0e142c70f142c780197fc50b2c3850b1c3c50b1e9850bec3850b1c3c50b1e5c50b0029bf8e142c70f142c7eb142c10e142c70f142c7a6142c10e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_1128 : oma_range oma_A 1128 1328 :=
  oma_checked oma_A 1128 1328 0x142dd0e142c70f142c797142fb0e142c70f142c784877fc50b0030bf8e142c70f142c7a6142c018afe3850b1c3c50b1e0053ff142cb0e142c70f142c7bb142c00cffe3850b1c3c50b1e5c50b0030bf8e142c70f142c7813f7fc50b743850b1c3c50b1e0850b00ddbf8e142c70f142c7a6142cb0e142c70f142c7a5ccdfc50bd43850b1c3c50b1e5c50b4c0abf8e142c70f142c7a6142c0087fe3850b1c3c50b1e013dff142d57e3fe3850b1c3c50b1e004f7f142cb0e142c70f142c7a6142c02dffe3850b1c3c50b1e5c50b0251bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_1328 : oma_range oma_A 1328 1528 :=
  oma_checked oma_A 1328 1528 0x142c70f142c7bb142cb0e142c70f142c7a6142c10e142c70f142c797142dd0e142c70f142c780317fc50b0032bf8e142c70f142c7a6142c00cffe3850b1c3c50b1e8c47ff142cb0e142c70f142c780497fc50b0021ff8e142c70f142c797142c009efe3850b1c3c50b1e0577ff142c021ffe3850b1c3c50b1fac50b743850b1c3c50b1e9850b2c3850b1c3c50b1e0850b0099ff8e142c70f142c797142c10e142c70f142c7a6142f50e142c70f142c7bb142c00c2fe3850b1c3c50b1e040f7f142cb0e142c70f142c7a6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_1528 : oma_range oma_A 1528 1728 :=
  oma_checked oma_A 1528 1728 0x50b1e9850b0596bf8e142c70f142c780f95fc50b0021ff8e142c70f142c782142cb0e142c70f142c7a6142c00c2fe3850b1c3c50b1e5c50bd43850b1c3c50b1e0850b743850b1c3c50b1e9850b0071bf8e142c70f142c786ab5fc50b2c3850b1c3c50b1e004f7f142c2307fe3850b1c3c50b1e5c50b043850b1c3c50b1eec50b0342ff8e142c70f142c7807cdfc50b0027bf8e142c70f142c7a6142cb0e142c70f142c7eb142c10e142c70f142c797142c0106fe3850b1c3c50b1e9850b0030bf8e142c70f142c78034dfc50b0105ff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_1728 : oma_range oma_A 1728 1928 :=
  oma_checked oma_A 1728 1928 0x142c00c2fe3850b1c3c50b1e5c50b743850b1c3c50b1e9850b0027bf8e142c70f142c7f7142c4ea6fe3850b1c3c50b1fac50b2c3850b1c3c50b1e9850b2102bf8e142c70f142c797142c24f2fe3850b1c3c50b1e10937f142c0087fe3850b1c3c50b1e9850b743850b1c3c50b1e10bbff142cb0e142c70f142c7805d5fc50b009ebf8e142c70f142c797142c0267fe3850b1c3c50b1e004f7f142c00c2fe3850b1c3c50b1eec50b00febf8e142c70f142c7a6142cb0e142c70f142c79303dfc50b743850b1c3c50b1e5c50b0030bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_1928 : oma_range oma_A 1928 2128 :=
  oma_checked oma_A 1928 2128 0x50b1c3c50b1e9850b2c3850b1c3c50b1eec50b0021ff8e142c70f142c797142c018efe3850b1c3c50b1e9850b743850b1c3c50b1e0083ff142c00c2fe3850b1c3c50b1e016fff142cb0e142c70f142c7a6142c039efe3850b1c3c50b1e5c50b0092bf8e142c70f142c7bb142c00c2fe3850b1c3c50b1e9850bec3850b1c3c50b1e0fd9ff142cb0e142c70f142c7875f5fc50bd43850b1c3c50b1e5c50b0021ff8e142c70f142c782142c021ffe3850b1c3c50b1e00d37f142c9627fe3850b1c3c50b1e9850b2c3850b1c3c50b1e0067ff (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_2128 : oma_range oma_A 2128 2328 :=
  oma_checked oma_A 2128 2328 0x142c780497fc50b11acbf8e142c70f142c780c05fc50b0030bf8e142c70f142c7a6142cb0e142c70f142c782142c00cffe3850b1c3c50b1e5c50b00dbbf8e142c70f142c7a6142c00c2fe3850b1c3c50b1e004f7f142dd0e142c70f142c7f7142cb0e142c70f142c7a6142c10e142c70f142c797142c009efe3850b1c3c50b1e0443ff142c0267fe3850b1c3c50b1e9850b1575ff8e142c70f142c780197fc50b2c3850b1c3c50b1e010dff142dd0e142c70f142c797142c10e142c70f142c782142f50e142c70f142c78019ffc50b09abff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_2328 : oma_range oma_A 2328 2528 :=
  oma_checked oma_A 2328 2528 0x50b0027bf8e142c70f142c797142c288afe3850b1c3c50b1fac50b743850b1c3c50b1e01b77f142c00cffe3850b1c3c50b1e9850b2c3850b1c3c50b1e0850b0062bf8e142c70f142c797142f50e142c70f142c7a6142c10e142c70f142c7c4795fc50b0029bf8e142c70f142c7801affc50b2c3850b1c3c50b1e9850b0030bf8e142c70f142c797142c10e142c70f142c79312dfc50b0032bf8e142c70f142c7a6142c0087fe3850b1c3c50b1eec50b2c3850b1c3c50b1fac50b00dbff8e142c70f142c797142dd0e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_2528 : oma_range oma_A 2528 2728 :=
  oma_checked oma_A 2528 2728 0x50b1c3c50b1e004f7f142cb0e142c70f142c780f95fc50bec3850b1c3c50b1e5c50b0030bf8e142c70f142c782165fc50b0027bf8e142c70f142c784ad5fc50b743850b1c3c50b1e9850b2c3850b1c3c50b1e0850b0030bf8e142c70f142c797142c0087fe3850b1c3c50b1e9850b04a4bf8e142c70f142c7bb142f50e142c70f142c782765fc50b2c3850b1c3c50b1e9850b743850b1c3c50b1e5c50b0105ff8e142c70f142c78013dfc50b0119bf8e142c70f142c7a6142c00c2fe3850b1c3c50b1e0067ff142cb0e142c70f142c7bb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_2728 : oma_range oma_A 2728 2928 :=
  oma_checked oma_A 2728 2928 0x142c7805d5fc50b743850b1c3c50b1e9850b0092bf8e142c70f142c789967fc50b2c3850b1c3c50b1e0850b0030bf8e142c70f142c797142caac7fe3850b1c3c50b1eec50b070bff8e142c70f142c78020ffc50b043850b1c3c50b1e9850b2c3850b1c3c50b1e00b3ff142c0a2ffe3850b1c3c50b1e5c50b0099ff8e142c70f142c7a6142c08bbfe3850b1c3c50b1e00d37f142c00c2fe3850b1c3c50b1eec50b2c3850b1c3c50b1e9850bd43850b1c3c50b1e5c50b743850b1c3c50b1e0067ff142c00c2fe3850b1c3c50b1e9850b0b0dff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_2928 : oma_range oma_A 2928 3128 :=
  oma_checked oma_A 2928 3128 0x50b0030bf8e142c70f142c797142c0106fe3850b1c3c50b1e07c97f142c00cffe3850b1c3c50b1e9850b743850b1c3c50b1e0065ff142cb0e142c70f142c7804f7fc50b043850b1c3c50b1e5c50bec3850b1c3c50b1e01d3ff142c021ffe3850b1c3c50b1eec50b0021ff8e142c70f142c7a6142cb0e142c70f142c7dd3adfc50b743850b1c3c50b1e5c50b0027bf8e142c70f142c7a6142c00c2fe3850b1c3c50b1fac50b00e7bf8e142c70f142c78a2f5fc50b2c3850b1c3c50b1e9850b043850b1c3c50b1e5c50b0030bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_3128 : oma_range oma_A 3128 3328 :=
  oma_checked oma_A 3128 3328 0x50b1c3c50b1e04ff7f142cb0e142c70f142c7a6142c009efe3850b1c3c50b1e5c50b0021ff8e142c70f142c7bb142c00cafe3850b1c3c50b1e9850b0030bf8e142c70f142c7a7f05fc50b2c3850b1c3c50b1e0053ff142c16f6fe3850b1c3c50b1e5c50bd43850b1c3c50b1e04277f142c00c2fe3850b1c3c50b1e00d37f142c10e142c70f142c7a6142cb0e142c70f142c78013dfc50b0059bf8e142c70f142c797142dd0e142c70f142c7a6142c0087fe3850b1c3c50b1e0067ff142c009efe3850b1c3c50b1e08f57f142cb0e142c70f142c7a6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_3328 : oma_range oma_A 3328 3528 :=
  oma_checked oma_A 3328 3528 0x50b1e9850b02bbff8e142c70f142c7b17bdfc50b743850b1c3c50b1e004f7f142cb0e142c70f142c7a6142cd95ffe3850b1c3c50b1e5c50b0234bf8e142c70f142c780c05fc50b0027bf8e142c70f142c7a6142c3526fe3850b1c3c50b1fac50b2c3850b1c3c50b1e0bdd7f142dd0e142c70f142c797142c00a6fe3850b1c3c50b1e0850bec3850b1c3c50b1e0850bd43850b1c3c50b1e9850b2c3850b1c3c50b1eec50b0030bf8e142c70f142c797142c1fb2fe3850b1c3c50b1e9850b743850b1c3c50b1e0850b01e3ff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_3528 : oma_range oma_A 3528 3728 :=
  oma_checked oma_A 3528 3728 0x50b043850b1c3c50b1e5c50b0033ff8e142c70f142c7a6142f50e142c70f142c7801affc50b0021ff8e142c70f142c780197fc50b2c3850b1c3c50b1e9850b0111ff8e142c70f142c797142c00c2fe3850b1c3c50b1e17a5ff142c018afe3850b1c3c50b1e9850b0099ff8e142c70f142c7bb142cb0e142c70f142c782142c00c2fe3850b1c3c50b1e5c50b743850b1c3c50b1e01f37f142c00cafe3850b1c3c50b1e0850b0141ff8e142c70f142c7a6142cb0e142c70f142c78079dfc50bd43850b1c3c50b1e5c50b04f1bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_3728 : oma_range oma_A 3728 3928 :=
  oma_checked oma_A 3728 3928 0x50b1c3c50b1e9850b2c3850b1c3c50b1fac50b0029bf8e142c70f142c797142c00c2fe3850b1c3c50b1e9850b0032bf8e142c70f142c7bb142c10e142c70f142c782765fc50b2c3850b1c3c50b1e9850b743850b1c3c50b1e5c50b0099ff8e142c70f142c782142c0087fe3850b1c3c50b1e9850b04a4bf8e142c70f142c7807f7fc50b2c3850b1c3c50b1eec50b0092bf8e142c70f142c797142c009efe3850b1c3c50b1e0067ff142dd0e142c70f142c7eb142fb0e142c70f142c7a6142cb0e142c70f142c782 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_3928 : oma_range oma_A 3928 4128 :=
  oma_checked oma_A 3928 4128 0x142c7bb142c00cffe3850b1c3c50b1e10877f142c373bfe3850b1c3c50b1e9850b2c3850b1c3c50b1e0850b0021ff8e142c70f142c797142c018efe3850b1c3c50b1e9850b074aff8e142c70f142c78034dfc50b03dabf8e142c70f142c7bb142cb0e142c70f142c7a6142c036efe3850b1c3c50b1e5c50b743850b1c3c50b1e0850b043850b1c3c50b1e9850b0030bf8e142c70f142c7f7142cb0e142c70f142c78013dfc50b043850b1c3c50b1e5c50b0021ff8e142c70f142c782142c00c2fe3850b1c3c50b1e0ed5ff142dd0e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_4128 : oma_range oma_A 4128 4328 :=
  oma_checked oma_A 4128 4328 0x50bd43850b1c3c50b1e5c50b0086bf8e142c70f142c785135fc50bc03ebf8e142c70f142c7bb142c0346fe3850b1c3c50b1e9850b2c3850b1c3c50b1e0850b743850b1c3c50b1e5c50b0059bf8e142c70f142c7a6142c009efe3850b1c3c50b1e0053ff142c00c2fe3850b1c3c50b1fac50b2c3850b1c3c50b1e9850b043850b1c3c50b1e5c50b9f06ff8e142c70f142c78880dfc50b743850b1c3c50b1e9850bd43850b1c3c50b1e0850b2c3850b1c3c50b1e0f317f142c066efe3850b1c3c50b1e5c50b0030bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_4328 : oma_range oma_A 4328 4528 :=
  oma_checked oma_A 4328 4528 0x142c70f142c78079dfc50b2c3850b1c3c50b1e40877f142c10e142c70f142c797142c10e142c70f142c784b35fc50bd43850b1c3c50b1e00d37f142c00c2fe3850b1c3c50b1e9850b2c3850b1c3c50b1e0a7b7f142fb0e142c70f142c797142dd0e142c70f142c7a6142c00c2fe3850b1c3c50b1e0083ff142c0627fe3850b1c3c50b1e0850b2c3850b1c3c50b1e9850b0221bf8e142c70f142c797142c00c2fe3850b1c3c50b1e51cbff142c01c6fe3850b1c3c50b1e9850b743850b1c3c50b1e6e93ff142cb0e142c70f142c7f7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_4528 : oma_range oma_A 4528 4728 :=
  oma_checked oma_A 4528 4728 0x142c78014ffc50b043850b1c3c50b1e9850b0027bf8e142c70f142c780f95fc50b2c3850b1c3c50b1fac50b743850b1c3c50b1e5c50b0041bf8e142c70f142c78385ffc50b0030bf8e142c70f142c7833dffc50b0099ff8e142c70f142c7a6142cb0e142c70f142c7bb142c4666fe3850b1c3c50b1e5c50b0021ff8e142c70f142c7a6142dd0e142c70f142c78013dfc50b043850b1c3c50b1e0065ff142cb0e142c70f142c7a6142c00c2fe3850b1c3c50b1e5c50b0027bf8e142c70f142c7bb142c00d6fe3850b1c3c50b1e9850b0033ff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_4728 : oma_range oma_A 4728 4928 :=
  oma_checked oma_A 4728 4928 0x142c1107fe3850b1c3c50b1e5c50b0879ff8e142c70f142c78013dfc50b0030bf8e142c70f142c7a6142c00a6fe3850b1c3c50b1eec50b2c3850b1c3c50b1e0850b0027bf8e142c70f142c797142dd0e142c70f142c7eb142c10e142c70f142c7a0e3dfc50b017aff8e142c70f142c7a6142cb0e142c70f142c7808cffc50b0030bf8e142c70f142c797142f50e142c70f142c7a6142c00cafe3850b1c3c50b1e067f7f142dd0e142c70f142c782142cb0e142c70f142c7a6142c0087fe3850b1c3c50b1e5c50b0033ff8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_4928 : oma_range oma_A 4928 5128 :=
  oma_checked oma_A 4928 5128 0x50b1c3c50b1e01b77f142cb0e142c70f142c7a6142dd0e142c70f142c797142c00c2fe3850b1c3c50b1e0850b0032bf8e142c70f142c7a6142dfdd3fe3850b1c3c50b1e004f7f142cb0e142c70f142c7bb142c00c2fe3850b1c3c50b1e5c50b022eff8e142c70f142c7f7142dd0e142c70f142c780317fc50b0021ff8e142c70f142c7a6142cb0e142c70f142c78019ffc50b043850b1c3c50b1e5c50b00dbff8e142c70f142c7a6142c10e142c70f142c780497fc50bd43850b1c3c50b1f27b77f142cb0e142c70f142c7a6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_5128 : oma_range oma_A 5128 5328 :=
  oma_checked oma_A 5128 5328 0x50b1e9850b0059bf8e142c70f142c7eb142c222afe3850b1c3c50b1eec50b2c3850b1c3c50b1e9850b0030bf8e142c70f142c797142dd0e142c70f142c78038ffc50bd43850b1c3c50b1e9850b00f3bf8e142c70f142c78208dfc50b2c3850b1c3c50b1e4111ff142c2997fe3850b1c3c50b1e5c50b090fbf8e142c70f142c782142c021ffe3850b1c3c50b1e0067ff142dd0e142c70f142c7a6142cb0e142c70f142c7a78b7fc50b0234bf8e142c70f142c797142c0aeefe3850b1c3c50b1e9850bec3850b1c3c50b1eec50b072cbf8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_5328 : oma_range oma_A 5328 5528 :=
  oma_checked oma_A 5328 5528 0x50b743850b1c3c50b1e5c50b043850b1c3c50b1e9850b031eff8e142c70f142c78079dfc50bec3850b1c3c50b1e0065ff142cb0e142c70f142c7a6142c0267fe3850b1c3c50b1e5c50b0041bf8e142c70f142c783cc5fc50b743850b1c3c50b1e9850b0030bf8e142c70f142c782142cb0e142c70f142c787c3ffc50b0021ff8e142c70f142c797142c1786fe3850b1c3c50b1eec50b0029bf8e142c70f142c7f7142d7026fe3850b1c3c50b1e9850b2c3850b1c3c50b1e04277f142c00cffe3850b1c3c50b1e5c50b0027bf8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_5528 : oma_range oma_A 5528 5728 :=
  oma_checked oma_A 5528 5728 0x142c70f142c7a6142cb0e142c70f142c78014ffc50b0105ff8e142c70f142c797142dd0e142c70f142c7a6142c00cafe3850b1c3c50b1e0850b0021ff8e142c70f142c782142cb0e142c70f142c7a6142c009efe3850b1c3c50b1e5c50b043850b1c3c50b1fac50b0030bf8e142c70f142c7a6142dd0e142c70f142c78019ffc50b2c3850b1c3c50b1e0850b016bff8e142c70f142c797142f50e142c70f142c79c295fc50b0f86bf8e142c70f142c7bb142c00cffe3850b1c3c50b1e9850b2c3850b1c3c50b1e004f7f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_5728 : oma_range oma_A 5728 5928 :=
  oma_checked oma_A 5728 5928 0x50b1e02837f142c021afe3850b1c3c50b1e013dff142c00c2fe3850b1c3c50b1e9850b2c3850b1c3c50b1eec50bd43850b1c3c50b1e5c50b0029bf8e142c70f142c7a6142dd0e142c70f142c7815ddfc50b00dbff8e142c70f142c78013dfc50b2c3850b1c3c50b1e9850b043850b1c3c50b1e5c50b0030bf8e142c70f142c7bb142c0087fe3850b1c3c50b1e9850b019bbf8e142c70f142c7eb142cb0e142c70f142c780c05fc50b0030bf8e142c70f142c797142c00cffe3850b1c3c50b1e03c7ff142c021ffe3850b1c3c50b1e00d37f142f50e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_5928 : oma_range oma_A 5928 6128 :=
  oma_checked oma_A 5928 6128 0x50b07feff8e142c70f142c797142dd0e142c70f142c782142c00c2fe3850b1c3c50b1fac50b043850b1c3c50b1e9850b2c3850b1c3c50b1fdc50b0021ff8e142c70f142c797142c00c2fe3850b1c3c50b1e9850bd43850b1c3c50b1e00b3ff142dd0e142c70f142c781ed7fc50b2c3850b1c3c50b1e9850b0030bf8e142c70f142c797142c018afe3850b1c3c50b1e0850b0032bf8e142c70f142c7a6142d49dffe3850b1c3c50b1e01a3ff142cb0e142c70f142c780b5ffc50b743850b1c3c50b1e5c50b0021ff8e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_6128 : oma_range oma_A 6128 6328 :=
  oma_checked oma_A 6128 6328 0x142c70f142c7cb5bdfc50b2c3850b1c3c50b1eec50b21d2ff8e142c70f142c797142c00c2fe3850b1c3c50b1e82157f142dd0e142c70f142c7805d5fc50b0027bf8e142c70f142c7a6142cb0e142c70f142c7eb142c00c2fe3850b1c3c50b1e5c50b0041bf8e142c70f142c7a6142c03cefe3850b1c3c50b1e0067ff142cf4bffe3850b1c3c50b1e0053ff142cb0e142c70f142c7a6142fb0e142c70f142c797142c4cb2fe3850b1c3c50b1eae05ff142c00cffe3850b1c3c50b1e9850b0030bf8e142c70f142c7bb142cb0e142c70f142c782 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_6328 : oma_range oma_A 6328 6528 :=
  oma_checked oma_A 6328 6528 0x142c782142e680bfe3850b1c3c50b1e9850bd43850b1c3c50b1e038b7f142cb0e142c70f142c782142c00c2fe3850b1c3c50b1e5c50b0222ff8e142c70f142c78013dfc50b0021ff8e142c70f142c7805bffc50b743850b1c3c50b1e9850b2c3850b1c3c50b1e0850b0027bf8e142c70f142c797142c024afe3850b1c3c50b1e9850b043850b1c3c50b1eec50b0030bf8e142c70f142c780197fc50b2c3850b1c3c50b1e9850b743850b1c3c50b1e5c50bd43850b1c3c50b1e1d63ff142c00c2fe3850b1c3c50b1e9850b0021ff8e (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_6528 : oma_range oma_A 6528 6728 :=
  oma_checked oma_A 6528 6728 0x50b0021ff8e142c70f142c797142d9cfbfe3850b1c3c50b1e0125ff142dd0e142c70f142c7a6142c0267fe3850b1c3c50b1e0065ff142cb0e142c70f142c782142f50e142c70f142c797142c036efe3850b1c3c50b1eec50b0465ff8e142c70f142c7d41cdfc50b0030bf8e142c70f142c7a6142cb0e142c70f142c782142c0d0bfe3850b1c3c50b1e5c50b0021ff8e142c70f142c7a6142c009efe3850b1c3c50b1e00d37f142c00cffe3850b1c3c50b1eec50b2c3850b1c3c50b1e9850b009ebf8e142c70f142c797142dd0e142c70f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_6728 : oma_range oma_A 6728 6928 :=
  oma_checked oma_A 6728 6928 0x142c70f142c780af7fc50b2c3850b1c3c50b1e9850b043850b1c3c50b1e5c50b0027bf8e142c70f142c7b23bdfc50bec3850b1c3c50b1e9850b743850b1c3c50b1e013dff142cb0e142c70f142c7807f7fc50b0063bf8e142c70f142c797142c138efe3850b1c3c50b1e0067ff142f50e142c70f142c7bb142c0fd6fe3850b1c3c50b1e9850b2c3850b1c3c50b1e585d7f142dd0e142c70f142c797142c00c2fe3850b1c3c50b1e9850b043850b1c3c50b1e0083ff142c0417fe3850b1c3c50b1e0f317f142cb0e142c70f142c7a6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_A_6928 : oma_range oma_A 6928 7000 :=
  oma_checked oma_A 6928 7000 0x50b1c3c50b1e00d37f142c0087fe3850b1c3c50b1e9850b2c3850b1c3c50b1e3dc9ff142c00c2fe3850b1c3c50b1e5c50b743850b1c3c50b1e9850b00adbf8e142c70f142c78013dfc50b0be5ff8e (by decide +kernel)
lemma oma_A_all : oma_range oma_A 128 7000 :=
  (oma_join (oma_join (oma_join (oma_join (oma_join oma_A_128 oma_A_328) (oma_join oma_A_528 oma_A_728)) (oma_join (oma_join oma_A_928 oma_A_1128) (oma_join oma_A_1328 oma_A_1528))) (oma_join (oma_join (oma_join oma_A_1728 oma_A_1928) (oma_join oma_A_2128 oma_A_2328)) (oma_join (oma_join oma_A_2528 oma_A_2728) (oma_join oma_A_2928 (oma_join oma_A_3128 oma_A_3328))))) (oma_join (oma_join (oma_join (oma_join oma_A_3528 oma_A_3728) (oma_join oma_A_3928 oma_A_4128)) (oma_join (oma_join oma_A_4328 oma_A_4528) (oma_join oma_A_4728 (oma_join oma_A_4928 oma_A_5128)))) (oma_join (oma_join (oma_join oma_A_5328 oma_A_5528) (oma_join oma_A_5728 oma_A_5928)) (oma_join (oma_join oma_A_6128 oma_A_6328) (oma_join oma_A_6528 (oma_join oma_A_6728 oma_A_6928))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_128 : oma_range oma_B 128 328 :=
  oma_checked oma_B 128 328 0x482ff7850b045850b3600837f142c0266fe0133ff142cba7142cd82177fc50b745850b5f2850b37ac50b2e0043ff142c035ffe0850b365850bbeb850b4c9c50b2e02bdff142d72f142c008ffe5850b362a6b7f142d7c6f85fc50b2e0850b36ec50bd45850b4c9c50b36b850b2e0065ff142c14a142cd96142dd3b142c10077dfc50b2f7c50b0441bf8220ffc50b4c5850b36017f7f142c017ffe00477f142cbae142cd82142c0482fe5850b5cbc50b37e850b2e01eb7f142d327142cd96142c0086fe0043ff142c6902ff2850b2e00c17f142c1772feb850b065850b37ac50b5cbc50b2e9c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_328 : oma_range oma_B 328 528 :=
  oma_checked oma_B 328 528 0x4c9c50b365850b5e0133ff142c14a142cbde142c1005d5fc50bd45850b36b850b0429bf80b3dfc50b2e9c50b36bc50b005aff96142c14a142cdfa142cbbb142c02cffe0283ff142cd96142c00d7fe0c50b4c9c50b2fac50b0041ff80fc7fc50b5c5850b360047ff142c034bfe0850b2e0065ff142cd802cdfc50b0021bf96142d327142cdbb142cbae142c018aff2850b365850b5cbc50bbd7c50b2e0850b5eec50b4c5850b3603557f142c124bfe01af7f142cbca142cdae142ca427fe5850b74ec50b36bc50b2e8281ff142d327142cd96142c135afe00537f142c2b37ff2850b2eec50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_528 : oma_range oma_B 528 728 :=
  oma_checked oma_B 528 728 0xd80305fc50b745850b0023bfae142cdfa142cbeb142d327142cd96142c014efe00a7ff142d7bb142cba2e4ffc50b0021bf8010ffc50b0023ff96142cd807cffc50b00d7bfae142cba7142cdbb142d716142f54a142cdfa142cb82142eff6142cd96142dd3b142d327142cbae142c06eefe0377ff142c03eefe5850b36bc50b0053ff8011dfc50b2eec50b37ac50b0059ff96142d327142cdfa142cb82142fbae142cd96142ef5f142d72f142cb80cedfc50b009cff801adfc50b4c5850b360850b74ec50b2f2850b3600a3ff142c008ffe5850b00adff82e37fc50b37e850b2ebc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_728 : oma_range oma_B 728 928 :=
  oma_checked oma_B 728 928 0x172f142d316142cdbb142d782142cbca142cd9b53dfc50b0077ff96142ce387ff595bff142cdae142cbbb142d327142cd96142c0273ff7850b052850b2e00a3ff142f56b142dd16142cd8011ffc50bbd7c50b2e9c50b3601afff142c016bfe5850b5cbc50b36ec50b2e00537f142d78059dfc50b365850bee0043ff142d327142cb82142dd2e142c035ffe5850b3600c5ff142d72f142cb8532ffc50b377850b5e5850b4c9c50b37e850b2e017fff142c0a4eff2850b365850b0120bf80907fc50b0400477f142cbaf142c00a7fe020bff142d316142cd80d6ffc50b00d1ffa1b3ffc50b2f2850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_928 : oma_range oma_B 928 1128 :=
  oma_checked oma_B 928 1128 0xd52850b365850b842fbf839f5fc50b74b850b2fd850bbe0850b4c5850b3600837f142c00d7fe0bcbff142cbca142cdbb142c0086fe5850b0403fb7f142cdeb142cbae142d327142cd96142d72f142c14a142cb802fffc50b5e0241ff142c4367fe5850b377c50b009cff8011dfc50b2e9c50b36b850bd45850b00d7bfca142cdaf142cb80497fc50b0069bf8034ffc50b365850b0023bf8011ffc50b4c9c50b2e006b7f142c10173dfc50b030bbf96142cd80ecdfc50b74ec50b2ebc50b3647edff142c008ffe5850b4c9c50b37e850b2e0043ff142dd3b142cd96142e4f77feb850bee0469ff142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_1128 : oma_range oma_B 1128 1328 :=
  oma_checked oma_B 1128 1328 0xd88a77fc50b5c5850b4c9c50b377c50b2eec50b0035ffca142cd96142c21e6fe10f3ff142c9c2efe4e17ff142cbae142d066bfe0850b4c5850b36bc50b00d2ff83142cbca142cd8442ffc50bc05dbf96142c102142cdbb142cb805d5fc50b4c9c50b365850b0029ff82142d72f142cbeb142dd3b142d796142cd826a7fc50b0021bf8010ffc50b2e9c50b3600c17f142c016bfe5850b74ec50b37e850b2ebc50b17f3bf8bf9ffc50b365850b5fac50b4c9c50b2eec50bee0850b045850b36b850b0119ffde142cb807adfc50b36bc50b745850b4c9c50b37e850b2f7c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_1328 : oma_range oma_B 1328 1528 :=
  oma_checked oma_B 1328 1528 0xedbbf802fdfc50b0023ff96142cd8028ffc50bee01fdff142cbae142cdbb142c0273fe5850b4c9c50b37e850b2fac50b5f2850b365850b74ec50bbe0850b2e1f4bff142c12e142d316142cdf6142d72f142cbbb142cd8029dfc50b5e5850bd5ac50b37e850b2f7850b4c9c50b365850b0023bf8011ffc50b044dbfca142cbaf142ef5f142c00a7fe5850b3600c17f142dd3b142cba7142cdeb142ef96142c01dffeb850b37e850b2e0dc77f142d72f142cd96142c34f7fe00837f142d327142cb80ff5fc50b0021bf8010ffc50b00bfff96142cdbb142f52e142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_1528 : oma_range oma_B 1528 1728 :=
  oma_checked oma_B 1528 1728 0x975afe017f7f142cd96142d72f142d327142cb924dffc50b5f7850b745850b37ac50b0053bf8029ffc50b2fd850b36b850bbc5850b4c9c50b36bc50b2e02bdff142c0b27ff2850b365850bbe0313ff142c104eedfc50b2e00537f142dd3b142d316142cd880a5fc50b040850b2ebc50b36006b7f142c0482fe5850b5eec50b377850b2e0043ff142d327142cd96142c4a9efeb850bd52850b2eec50b5cbc50b0062bf96142cd8056dfc50b5fd850b2e9c50b3606d3ff142dd16142c008eff2850b36b850b2e0850b0403e57f142cd96142c0266fe0133ff142d327142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_1728 : oma_range oma_B 1728 1928 :=
  oma_checked oma_B 1728 1928 0xdbb142c016bfe5850b04d1bfca142cdfa142cb80907fc50bd4b850b365850b74ec50b4c9c50b2f7850b0092bf80497fc50b5e5850b3600837f142c0086fe0043ff142cbbb142cddf142fb96142d327142cdeb142cbaf142c01a6ff2850b365850b5e0047ff142c035ffe3481ff142cb80197fc50b0446817f142d316142cdae142dd3b142cbca142cdaf142f516142c499bff7850b37e850b2e020bff142d327142cd96142c018afe00a77f142ef2e142cb82142c021afe010dff142d716142cdbb142c0446fe0223ff142cba7142cd8a00ffc50b0021bf96142c1a5bff2850b37e850b2eb850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_1928 : oma_range oma_B 1928 2128 :=
  oma_checked oma_B 1928 2128 0x9cffae142dd16142cd8011ffc50b5cbc50b2e9c50b360850b5e5850b0768bfca142cdbb142cb855adfc50b040f257f142cd96142c02cefe01377f142d327142cbaf142dd3b142f516142cd836f5fc50b010eff80907fc50b2f7c50b360463ff142c0c7bfe5850b4c9c50b37e850b2e0065ff142d72f142cd96142d4b53fe0850b5e00477f142cbbb142c0086fe0043ff142d316142cde1a0dfc50b04b850b2f2850b3679677f142d716142fb8011ffc50b37e850b2e09d97f142d327142cd96142ef5f142dd3b142cbae142c0266fe0133ff142c008ffe5850b36bc50bbe0850b2e9c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_2128 : oma_range oma_B 2128 2328 :=
  oma_checked oma_B 2128 2328 0x4c9c50b365850b74ec50b028dffca142cb88d8dfc50b06e6bf8014dfc50bbe5850b36017fff142c060afe00477f142cba7142cd802fdfc50b005aff96142d7ca142cdfa142cbeb142c0107fe00d3ff142cd96142c008efeb850b4c9c50b2ea5537f142d72f142c08bbfe5850b360fa7ff142d7bb142cb80197fc50b36201d7f142c008ffe5850b4c9c50b36b850b2e03e57f142dd3b142cd96142c0482fe0241ff142c1d2bfe098f7f142cb802fffc50b0288ff82142d316142cdbb142ce87ffe2ea57f142cbae142cdde142c16defe5850b5cbc50b37d850b2eec50b4c9c50b365850b0021bf8010ffc50b0311ffca142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_2328 : oma_range oma_B 2328 2528 :=
  oma_checked oma_B 2328 2528 0x36091dff142c035ffe5850b25b2bf8389dfc50b36ec50b2ebc50b4c9c50b365850b5e0dabff142c14a142cb8028ffc50b74ec50b045850b36b850b005fff801adfc50b2e9c50b36bc50b005aff96142dd3b142cdfa142cb803bffc50b042ebf80a4dfc50b365850b0071ff806bdfc50b4c9c50b2eec50bd5ac50b5c5850b377c50b15b4bf8ada7fc50b2e015d7f142cd8041dfc50b745850b4c9c50b37e850b2eb850b0029ffca142cd96142d72f142dd3b142cb80af7fc50b5e00c5ff142d316142cd8029ffc50b0099bf804cffc50b2f2850b36b850b0120bf96142c03e6fe01f3ff142cdaf142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_2528 : oma_range oma_B 2528 2728 :=
  oma_checked oma_B 2528 2728 0x419a37f142d316142cdde142c00a7fe00477f142cbbb142cd8566dfc50b0a35bf96142c12e142cddf142cb8029ffc50b4c9c50b365850b0023bf8011ffc50b5f2850b2e01f3ff142c0086fe0043ff142c116142cd8020dfc50b74b850b2e9c50b3600c17f142d716142eb0e3ff2850b37ac50b2e0065ff142dd3b142cd96142c03d7ffd850b4c9c50b2eb850b0053ff80a0ffc50bbc5850b36bc50b009cff804f7fc50b2e047fff142cd82142f516142d327142cdfa142cbbb142c035efeb850b365850bee0133ff142d72f142cb80305fc50b040850b4c5850b360047ff142c0086ff7850b2f2850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_2728 : oma_range oma_B 2728 2928 :=
  oma_checked oma_B 2728 2928 0x77bfca142cd96142c0482feb850b050fbf8287ffc50b2e013dff142d72f142d316142cd801adfc50b5fac50b2f2850b36017bff142c1136fe5850b74ec50b36b850b2e03b37f142d327142cd96142c313bfe02e77f142efca142cbbb142c0446fe0223ff142f516142cd80305fc50b0105bf8082ffc50b2e9c50b3601a37f142dd16142d72f142cdfa142cbde142d782142cd96142c0086fe0043ff142d327142cbeb142ef2e142c008ffe5850b3622e5ff142d72f142cb82142cdbb142d796142d327142cdfa142cb8110dfc50b052850b365850b74ec50b05d850b2ebc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_2928 : oma_range oma_B 2928 3128 :=
  oma_checked oma_B 2928 3128 0xdaf142c068ffe5850b4c9c50b37e850b2e006b7f142c01a6ff2850b365850b0023bf8011ffc50b0059ffae142cb82142c7b77ff7850b4c5850b36078d7f142dd3b142cbca142cd80c17fc50bbc5850b0493b57f142cdfa142cbae142d327142cd96142d72f142c0506ff2850b2e0065ff142d786667fc50bee5850b36ec50b0135bf809affc50b2e9c50b36b850b0035ff96142f54a142cdaf142cbbb142c102142cd96142c102142d327142cbdf142c0266ffd850b745850b360047ff142c018afe00c5ff142cbaf142cdeb142c116142d327142cdbb142cb8010ffc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_3128 : oma_range oma_B 3128 3328 :=
  oma_checked oma_B 3128 3328 0x74ec50b0083bf96142cd80305fc50bbeb850b2fac50b36035f7f142d716142d327142cdfa142cb8014dfc50b124dffca142cd96142c10074dfc50b0400477f142cbae142c1196fe08cbff142d316142cdaf142fb805fdfc50b2f2850b377c50b745850b0023bf8011ffc50b37e850b2e0065ff142d327142cd96142c0273fe01bb7f142d72f142cb82142f56b142d796142cdf6142c0086fe0043ff142cba7142cdbb142c016bfe5850b0ce3ffca142cdfa142cbaf142c1011fdfc50b365850b5eec50b4c9c50b2e00c5ff142c1772fe0bb9ff142c3333fe5850b36b850b010eff8011dfc50b2eec50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_3328 : oma_range oma_B 3328 3528 :=
  oma_checked oma_B 3328 3528 0x69bf8034ffc50b365850bd5ac50b4c9c50b2e00c17f142c4edbfe0850b10b9bf96142cd8668dfc50b74ec50b2eb850b363455ff142c008ffe5850b4c9c50b37e850b2e01af7f142d7bb142cd96142c0086fe0043ff142d1583ff7850b2e03d77f142c12e142d316142cdbb142d72f142cbca142cd802fdfc50b5e5850b04afff82142cdeb142cbbb142d327142cd96142cbb82fe5dc1ff142c14a142cbaf142c102142dd16142cd8011ffc50b0086bf80437fc50b2e9c50b3602cf7f142f516142c08bbfeb850b36ec50b2e0241ff142d72f142cd96142ef5f142d327142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_3528 : oma_range oma_B 3528 3728 :=
  oma_checked oma_B 3528 3728 0x37ac50b0021bf96142dd3b142cdfa142cbae142ef5f142cd96142d72f142d327142cbbb142d78029ffc50bbe5850b36146fff142f56b142cb82142cdae142dd16142d327142cdaf142cb850effc50b02cfbfca142cd96142c00d7ff7850b74ec50b2e0065ff142c026ffe0b6f7f142d316142cd8014dfc50bbd7c50b2ebc50b36ec50bee5850b5e01afff142cdfa142cb8010ffc50b4c9c50b365850b74b850b052850b2fac50b5cbc50b045850b3602657f142d78011dfc50b2e9c50b377850b005aff96142c14a142cdae142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_3728 : oma_range oma_B 3728 3928 :=
  oma_checked oma_B 3728 3928 0x120bf80907fc50b04f7bf96142cdaf142dd3b142cba7142cdbf65ffc50b0023ff96142c035fff2850b37d850b2f7c50b74b850b365850b0077bf803bffc50b4c9c50b2e03e57f142ef8460ffc50b5e5850b36ec50b0021bf8010ffc50b2e0850b360107ff142c0273fe5850b4c9c50b37e850b2ebc50b0041ffca142cd96142d782142c0767fe01af7f142cb82142c0167fe00bf7f142d316142cdae142c01c7fe906d7f142cbca142cdaf142c0266fe5850bd5ac50b36ec50b2e00a77f142d327142cd96142c01dffe09857f142c08d2feb850b2e2fcf7f142dd3b142d716142cd80317fc50b60f0bfb0787fc50b2e9c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_3928 : oma_range oma_B 3928 4128 :=
  oma_checked oma_B 3928 4128 0x1327142cd96142c0086fe0043ff142c035eff2850b2eec50b0222ffae142c0d0bfe5850b377850b5cbc50b2e9c50b3600c17f142d796142c008eff2850b377c50b2e0241ff142fb86a27fc50b365850b040850b4c9c50b2ebc50b00b3ff82a67fc50b0023ff96142cdeb142c1e2efe0f17ff142cb80197fc50b36ec50b1401bf96142d327142cdfa142cbf6142d72f142cd96142dd3b142d783b47fc50b2e00c17f142f56b142d316142cd8041dfc50b01f8bfae142cbbb142cd808cdfc50b5c5850bbe006b7f142cdfa142cb82015fc50b4c9c50b365850b0023bf8011ffc50bd52850b2eb850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_4128 : oma_range oma_B 4128 4328 :=
  oma_checked oma_B 4128 4328 0xdae142c008ffe5850b0141bf80a0ffc50b36bc50b2e02577f142d327142cd96142f56b142c6122ff2850b2e0463ff142c035efe01afff142c116142cdbb142c00d7fe00537f142cba7142cd8ada7fc50b005aff96142d7ca142cdfa142cbbb142f56b142cd96142c020ffeb850b4c9c50b2e0065ff142d72f142dd16142cd8011ffc50b5e0241ff142cb8074dfc50b3609777f142c116142d327142cdae142cbde142c1ea7ff2850b365850b0086bf80437fc50b009ebf804f7fc50b2e006b7f142dd3b142d316142cd806bdfc50b009cff82142cbae142cd82142ef96142d72f142cdfa142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_4328 : oma_range oma_B 4328 4528 :=
  oma_checked oma_B 4328 4528 0x467fe0850b4c5850b360850b0021bf8010ffc50b2f2850b37ac50b745850b0023bf8011ffc50b37e850b2ebc50b4c9c50b365850b5e00837f142dd3b142cb802fffc50b009cffde142c008ffe5850b36b850bd5ac50b2e9c50b36bc50bbc5850b353affca142cdfa142cb80197fc50b88feff82142cd96142dd3b142d327142cb80ff5fc50b11eabf8059dfc50b5c5850b36017bff142c0266fe00477f142cbbb142cd8c667fc50b0021bf96142d327142cdde142cbae142c01a6ff2850b365850b5cbc50b0029ff803bffc50b2f7c50b5e015b7f142d316142cd8230dfc50b74ec50b2f2850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_4528 : oma_range oma_B 4528 4728 :=
  oma_checked oma_B 4528 4728 0x1d3b142cd96142ef5f142f56b142cbaf142c176142d316142cdbb142ef9bfd7fc50b2f2850b36078b7f142c00a7fe5850b0e5abfae142cdfa142cbbb142d327142cd96142ca70ffe0850b5f2850b2f7850bee0043ff142dd16142cd8011ffc50b00d2ffae142cba7142cddf142d716142c0e9fff2850b36ec50b2fac50b0041ff82142cd96142c014ffe0133ff142d327142cbae142dd3b142c46b2fe5850b36bc50b48a2ffc5e47fc50b2e036d7f142cd802fdfc50b00febf96142d327142cdfa142cb82142c3333feb850b365850b8a24ff82e4dfc50b5cbc50b2eec50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_4728 : oma_range oma_B 4728 4928 :=
  oma_checked oma_B 4728 4928 0xdde142dd16142d327142cdfa142cb8010ffc50b012bffca142cd96142c26dafeb850b74ec50b2e01f77f142d72f142d316142cd8185dfc50b5e2b977f142cbca142cdbb142c116142c123afe091dff142cdae142cb802fffc50b4c9c50b365850b74ec50b0222ffca142cb80197fc50bb829bf839f5fc50b045850b37ac50b0400477f142cba7142cd801adfc50b005aff96142d72f142cdfa142cb80907fc50b5e00d3ff142cd96142c0086fe0043ff142d327142cb8844ffc50bd4b850bee5850b3600a3ff142d72f142cb80ff5fc50b360283ff142d796142d327142cdfa142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_4928 : oma_range oma_B 4928 5128 :=
  oma_checked oma_B 4928 5128 0x41ffb107ffc50b0035ff96142cdae142c106395fc50b2f7850b36bc50b00d7ff96142d327142cdfa142cbbb142ef4a142cd96142f56b142c2b37feb850b2e01eb7f142c104ad5fc50b4c5850b360047ff142c034bffd850b2f2850b3600c17f142c0086fe5850b04015b7f142cdbb142cbae142d327142cd96142d72f142c014eff2850b2e078d7f142d7bb142c116142cd8020dfc50bbd7c50b2e9c50b36b850b005aff96142dd3b142cdaf142cb805d5fc50b134dbf89a6ffc50b365850b0c4eff8353dfc50b4c9c50b2eec50b0400bf7f142c02cefe5850b37d850b009cff80907fc50b2ebc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_5128 : oma_range oma_B 5128 5328 :=
  oma_checked oma_B 5128 5328 0x172f142cd96142c035efe01afff142d327142cbd6837fc50b0021bf8010ffc50b0023ff96142cd82142c043bfeb850b2e09adff142cdbb142d716142d327142cdfa142cbdf142c14a142cd96142dd3b142c118b75fc50b2eb850bbeabddff142d316142cdaf142f56b142cbbb142cd97abffc50b0120bf96142c068efe0347ff142cdfa142cb804cffc50b4c9c50b365850b0023bf8011ffc50b5cbc50b2e01af7f142c01dffe64c7ff142d796142cddf142dd3b142cba7142cddb685fc50b0023ff96142c14a142cdfa142cbaf142dd3b142cd96142d783ae5fc50b4c9c50b2fac50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_5328 : oma_range oma_B 5328 5528 :=
  oma_checked oma_B 5328 5528 0x3600c17f142ef96142c021aff2850b36b850b2eec50b3f23ff8095dfc50b365850b01bbff9a00dfc50b4c9c50b2e01afff142c026ffe026bff142dd16142cdde142c034bfe14a17f142cbae142cd811fdfc50b9159bf96142d327142cdbb142cb81a0dfc50b5f2850b365850b0021bf8010ffc50b0482bf82417fc50b2e0065ff142dd2e142d316142cd8041ffc50b5cbc50b2f2850b3600a3ff142d796142dd3b142cdfa142cbeb142d327142cd96142c0a4ffe00e37f142c0e3fff2850b2ebc50b0120bf80907fc50bbc5850b360850b00bfbf805fffc50b2e9c50b3600a7ff142dd16142efae142cdfa142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_5528 : oma_range oma_B 5528 5728 :=
  oma_checked oma_B 5528 5728 0x45effe0850b5c5850b3600c17f142c0273fe01757f142cba7142cdbb142f516142c018aff2850b37e850b2eb850b0b36bf859b7fc50b365850b5cbc50b4c9c50b2e0850b5e5149ff142c01dffe5850b360167ff142c0482fe00477f142cbbb142cdae142c026efe5850b4c9c50b36bc50b2e0065ff142c01a6ff2850b365850b0023bf8011ffc50bbe0850b2e00bfff142c03a7fe0850b4c5850b37ac50b74ec50b2ebc50b3600537f142c008ffe5850b5e01fdff142cdfa142cbde142d327142cd96142c0273feb850b03a7bfca142cb8041dfc50b5cbc50b1e8fff96142cdbb142d7806bdfc50b2e9c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_5728 : oma_range oma_B 5728 5928 :=
  oma_checked oma_B 5728 5928 0x1327142cd96142c7c52fe1cc97f142ef4a142cbae142c0107fe0850b745850b36bc50b005fff80317fc50b2e9c50b36035bff142c016bfe5850b0167bfca142cdbb142cb806edfc50b04b850b365850bd5ac50b4c9c50b2e0850b74ec50b5e5850b3601677f142c0086fe0043ff142cb80197fc50b3602e77f142ef16142d327142cdfa142cbaf142f54a142cd96142d7804ddfc50b03f5ff8011dfc50b2eec50b0086bf80437fc50b4c5850b36b850b08e8ff82142cbca142cdaf142dd16142c008efe0047ff142cdde142cbf6142d327142cd96142c13b795fc50b74b850b2f7c50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_5928 : oma_range oma_B 5928 6128 :=
  oma_checked oma_B 5928 6128 0xdbb142c0446fe5850b5cbc50b37e850b2e03fd7f142d327142cd96142dd3b142c14a142cb80317fc50b00febfae142cce8bfe5850b3600537f142d72f142cba7142cdeb142d796142c0ba2ff2850b37e850b2e01af7f142c01a6fe00d3ff142cd96142fb8011ffc50b4c9c50b2ebc50b0099bf804cffc50b045850b360850b74ec50b2e00a7ff142cddf142c008ffe5850b4c9c50b37e850b2e00bfff142d72f142cd96142c102142d780497fc50b2e20ffff142c0086fe0043ff142d316142cdbb142c8dabfeb850b2f2850b3605937f142d716142c066aff7850b37e850b2eec50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_6128 : oma_range oma_B 6128 6328 :=
  oma_checked oma_B 6128 6328 0x17eb142d316142cd8011ffc50b00d2ff82142cbca142cdae142c3332fe5850b0059ff8020dfc50b36bc50b2e006b7f142d327142cd96142c1b0afe0d85ff142f54a142cb8de35fc50b74ec50b009bbf96142cd803bffc50b0eedff82142cba7142cd82142c016bfe5850b5eec50b37e850b2e0043ff142c19c7fe0850b365850b04b850b4c9c50b2eec50b5cbc50b0d35bf96142cd80305fc50b5e03e57f142cbdf142cd8173ffc50b745850b4c9c50b36b850b2fac50bbf2850b365850b0029ff86dcffc50b74ec50b2e0850b05dcbf82ee7fc50b4c5850b360850b00d7ff8400ffc50b2eb850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_6328 : oma_range oma_B 6328 6528 :=
  oma_checked oma_B 6328 6528 0x4b850b365850b74ec50b5cbc50b2e42197f142c01c7fe0e597f142d316142cd85a5dfc50b0021bf8010ffc50b2eec50b3600c17f142f516142c035ffe00b37f142cdfa142cbaf142d327142cd96142d78011ffc50b052850b2e03fd7f142c0b5bffd850bbe5850b36b850b74ec50b2e9c50b36bc50b0023ff96142c3333ff2850b37e850b2e0850b74ec50b365850b057850b4c9c50b2e00c17f142fb804f7fc50b5c5850b36ec50bbd7c50b2e00bfff142cd88af5fc50b0021bf96142d327142cdfa142cbae142c14a142cd96142d72f142c020ffe0850b2fd850b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_6528 : oma_range oma_B 6528 6728 :=
  oma_checked oma_B 6528 6728 0xd82177fc50b5e5850b4c9c50b36ec50b2e2867ff142c08bbff2850b365850b0405277f142c035efe01afff142cbaf142dd3b142d316142cdf6142c014eff7850b2f2850b36017bff142c0482fe5850b74b850b37e850b2f7c50b4c9c50b365850bd5ac50b5f2850b2eec50bbe0043ff142c8ac3fe5850b3602657f142c01dffeb850b2e9c50b360850b5c5850b0023bfca142cdfa142cb80437fc50bd5ac50b365850b0461ff823d5fc50b4c9c50b2eb850b0173ff806bdfc50b0023ff96142cdaf142c10059dfc50b2e0850b36ec50b06e9ff96142d327142cdeb142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_6728 : oma_range oma_B 6728 6928 :=
  oma_checked oma_B 6728 6928 0x2f5f142c014ffe5850b3736c97f142c043bfe00477f142cbaf142cd8077dfc50bbe5850b4c9c50b37e850b2e0043ff142c01a6ff2850b365850b0023bfae142c018afe00c5ff142cb80305fc50b5cbc50b4c5850b377850b5eec50b2f2850b37ac50b0023ff96142c6a5afe352dff142cdae142cb80197fc50b4c9c50b365850b0035ff8020dfc50b0029ffca142cb87d2ffc50b009cff80907fc50b02e8bf96142cdbb142f56b142cba7142cd82142c016bfe5850b5cbc50b37e850b2eec50b5f7850b365850b0021bf8010ffc50b4c9c50b2e00bfff142c098efeb850b745850b360047ff142d72f142cb80197fc50b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_B_6928 : oma_range oma_B 6928 7000 :=
  oma_checked oma_B 6928 7000 0x172f142dd3b142cb8041ffc50b5e01f3ff142c008ffe5850b360850b093cbf8449dfc50b2e9c50b36b850b005aff96142c01c7ff2850b36bc50b2f7850b0041ff82142cd96142dd3b142d327142cb80197fc50b (by decide +kernel)
lemma oma_B_all : oma_range oma_B 128 7000 :=
  (oma_join (oma_join (oma_join (oma_join (oma_join oma_B_128 oma_B_328) (oma_join oma_B_528 oma_B_728)) (oma_join (oma_join oma_B_928 oma_B_1128) (oma_join oma_B_1328 oma_B_1528))) (oma_join (oma_join (oma_join oma_B_1728 oma_B_1928) (oma_join oma_B_2128 oma_B_2328)) (oma_join (oma_join oma_B_2528 oma_B_2728) (oma_join oma_B_2928 (oma_join oma_B_3128 oma_B_3328))))) (oma_join (oma_join (oma_join (oma_join oma_B_3528 oma_B_3728) (oma_join oma_B_3928 oma_B_4128)) (oma_join (oma_join oma_B_4328 oma_B_4528) (oma_join oma_B_4728 (oma_join oma_B_4928 oma_B_5128)))) (oma_join (oma_join (oma_join oma_B_5328 oma_B_5528) (oma_join oma_B_5728 oma_B_5928)) (oma_join (oma_join oma_B_6128 oma_B_6328) (oma_join oma_B_6528 (oma_join oma_B_6728 oma_B_6928))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_128 : oma_range oma_C 128 328 :=
  oma_checked oma_C 128 328 0x30d43ff86a17fc3517fe1a85ff0d51ff86a17fc350ffe1a85ff0d4bff86a17f0586a17fc350ffe1a85fc0eafff86a17f03a5ffe1a85ff0d43ff86a17f0e64ffe1a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85fc0496ff86a17fc350ffe1a85ff0d51ff86a17fc351ffe1a85ff0d43ff86a17f0586a17f0119bfe1a85ff0d43ff86a17f19f8ffe1a85ff0d45ff86a17fc350ffe1a85fc196aff86a17f13f7bfe1a85ff0d43ff86a17fc3517fe1a85fda32aff86a17fc350ffe1a85ff0d47ff86a17f0303ffe1a85ff0d43ff86a17fc352ffe1a85fc03eeff86a17fc350ffe1a85ff0d4dff86a17fc3517fe1a85ff0d43ff86a17f0879ffe1a85fc03beff86a17fc350ffe1a85ff0d45ff86a17f00e9bfe1a85ff0d43ff86a17f0586a17f37ddffe1a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fc107eff86a17fc352ffe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc12abff86a17f133dbfe1a85ff0d43ff86a17f0cd1bfe1a85fc02feff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17f63b1ffe1a85fc02ceff86a17fc350ffe1a85ff0d45ff86a17f00adbfe1a85ff0d43ff86a17fc3537fe1a85fdc8a6ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85fc499aff86a17fc3517fe1a85ff0d43ff86a17f02f3bfe1a85fc3a36ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17f0342bfe1a85fc268aff86a17fc350ffe1a85ff0d47ff86a17f0083bfe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_328 : oma_range oma_C 328 528 :=
  oma_checked oma_C 328 528 0xc3547fe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc07f6ff86a17fc350ffe1a85ff0d45ff86a17f05e5ffe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc3547fe1a85fc07aeff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d4dff86a17f0586a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc351ffe1a85fc15e7ff86a17fc350ffe1a85fc56d2ff86a17f1769bfe1a85ff0d43ff86a17f1ac7ffe1a85ff0d45ff86a17fc350ffe1a85ff0d4bff86a17f0586a17fc350ffe1a85ff0d45ff86a17f01bbbfe1a85ff0d43ff86a17f19b9ffe1a85ff0d53ff86a17fc350ffe1a85fc289bff86a17f01afbfe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc068eff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f0586a17fc352ffe1a85ff0d43ff86a17fc3537fe1a85fe0e53ff86a17fc350ffe1a85fc129fff86a17fc3517fe1a85ff0d43ff86a17fc3547fe1a85fd912aff86a17fc350ffe1a85ff0d45ff86a17f1f6bffe1a85ff0d43ff86a17f6a98ffe1a85ff0d4dff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85fc1137ff86a17fc3517fe1a85ff0d43ff86a17fc354ffe1a85fc059eff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85fc161a85fc30cfff86a17fc350ffe1a85ff0d47ff86a17fc352ffe1a85ff0d43ff86a17f0bd9ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_528 : oma_range oma_C 528 728 :=
  oma_checked oma_C 528 728 0x161a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f02cfbfe1a85ff0d43ff86a17fc3517fe1a85ff0d57ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d53ff86a17f314abfe1a85ff0d43ff86a17fc3547fe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d4dff86a17fc350ffe1a85ff0d45ff86a17f02abbfe1a85ff0d43ff86a17fc351ffe1a85fd0876ff86a17fc350ffe1a85fd1befff86a17fc352ffe1a85ff0d43ff86a17fc355ffe1a85ff0d45ff86a17fc350ffe1a85fc1effff86a17f0293bfe1a85ff0d43ff86a17fc3517fe1a85fc0a36ff86a17fc350ffe1a85ff0d4bff86a17f11b1bfe1a85ff0d43ff86a17f0f12bfe1a85fc0a06ff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17f0c53bfe1a85ff0d51ff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f1a99bfe1a85fcb72eff86a17fc350ffe1a85fc161a85ff0d4dff86a17fc350ffe1a85fdaacfff86a17fc3517fe1a85ff0d43ff86a17f070bffe1a85fc161a85ff0d43ff86a17fc3517fe1a85fc0946ff86a17fc350ffe1a85ff0d53ff86a17f0586a17fc350ffe1a85ff0d4bff86a17fc351ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17f1401ffe1a85ff0d43ff86a17fc3517fe1a85fc6993ff86a17fc350ffe1a85ff0d4dff86a17f0687ffe1a85ff0d43ff86a17fc351ffe1a85ff0d53ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fe2debff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85ff0d4dff86a17fc350ffe1a85ff0d57ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_728 : oma_range oma_C 728 928 :=
  oma_checked oma_C 728 928 0x30d43ff86a17fc3517fe1a85ff0d4dff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d4bff86a17f038fbfe1a85ff0d43ff86a17f74ebffe1a85ff0d45ff86a17fc350ffe1a85ff0d51ff86a17fc3577fe1a85ff0d43ff86a17fc3517fe1a85ff0d53ff86a17fc350ffe1a85ff0d47ff86a17f0a65ffe1a85ff0d43ff86a17f113fbfe1a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc3537fe1a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17f0a1dffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85fc161a85ff0d57ff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17fc3577fe1a85fc161a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc4dbbff86a17f50c3bfe1a85ff0d43ff86a17f0586a17f29b1bfe1a85ff0d43ff86a17fc354ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc0ca6ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc3547fe1a85fc255fff86a17fc350ffe1a85ff0d4dff86a17fc351ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85ff0d53ff86a17fc350ffe1a85ff0d45ff86a17f121ebfe1a85ff0d43ff86a17f240cbfe1a85ff0d4dff86a17fc350ffe1a85ff0d47ff86a17f02f9bfe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc0b9eff86a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85fc3946ff86a17fc3547fe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_928 : oma_range oma_C 928 1128 :=
  oma_checked oma_C 928 1128 0xc351ffe1a85ff0d43ff86a17f1a52bfe1a85ff0d53ff86a17fc350ffe1a85fc345fff86a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85fc161a85ff0d43ff86a17fc3517fe1a85fc113eff86a17fc350ffe1a85ff0d47ff86a17f516bbfe1a85ff0d43ff86a17f99b4bfe1a85fc1e1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc355ffe1a85ff0d4dff86a17fc350ffe1a85ff0d45ff86a17fc3577fe1a85ff0d43ff86a17fbbe9ffe1a85ff0d4bff86a17fc350ffe1a85fc63aaff86a17f0586a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17f0586a17f0419bfe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d51ff86a17fc350ffe1a85fcc1b2ff86a17f0407bfe1a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85fdcea6ff86a17f03fbbfe1a85ff0d43ff86a17fc3517fe1a85fc0fd6ff86a17fc350ffe1a85fc4ed6ff86a17fc354ffe1a85ff0d43ff86a17fc3547fe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d57ff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d4bff86a17f0586a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d5fff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc0ee6ff86a17fc350ffe1a85ff0d4dff86a17f0586a17fc350ffe1a85ff0d57ff86a17f0586a17fc350ffe1a85fc2befff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc571aff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_1128 : oma_range oma_C 1128 1328 :=
  oma_checked oma_C 1128 1328 0xf8dffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc3517fe1a85ff0d4dff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17f0509bfe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17f68ebffe1a85fcef73ff86a17fc350ffe1a85ff0d53ff86a17fc357ffe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85ff0d4dff86a17f5d71bfe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fcafa7ff86a17fc3577fe1a85ff0d43ff86a17fc352ffe1a85ff0d51ff86a17fc350ffe1a85fdcfe2ff86a17fc3517fe1a85ff0d43ff86a17f0586a17f04cdbfe1a85ff0d43ff86a17fc3517fe1a85fc131eff86a17fc350ffe1a85ff0d57ff86a17f0586a17fc350ffe1a85fc71bbff86a17fc351ffe1a85ff0d43ff86a17fc3547fe1a85ff0d45ff86a17fc350ffe1a85fcce6eff86a17fc352ffe1a85ff0d43ff86a17fc3517fe1a85fc827eff86a17fc350ffe1a85ff0d5dff86a17f0586a17fc350ffe1a85ff0d47ff86a17f1baebfe1a85ff0d43ff86a17fc352ffe1a85ff0d45ff86a17fc350ffe1a85fc36e7ff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fc354ffe1a85ff0d4dff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc357ffe1a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17fc3547fe1a85ff0d43ff86a17fc3517fe1a85ff0d4bff86a17fc350ffe1a85fd7277ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_1328 : oma_range oma_C 1328 1528 :=
  oma_checked oma_C 1328 1528 0xc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d47ff86a17fc3597fe1a85ff0d43ff86a17fc3547fe1a85fc179eff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc354ffe1a85fc176eff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17f05c9bfe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fd9dbaff86a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d5fff86a17fc350ffe1a85fc161a85fc16aeff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d4bff86a17f059fbfe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fa1e1bfe1a85fc161a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85ff0d51ff86a17f0581bfe1a85ff0d43ff86a17fc3517fe1a85ff0d57ff86a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85ff0d47ff86a17fc3537fe1a85ff0d43ff86a17fc354ffe1a85ff0d45ff86a17fc350ffe1a85fc817aff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc80bbff86a17fc350ffe1a85ff0d65ff86a17f0786a17fc350ffe1a85ff0d5dff86a17f0586a17fc350ffe1a85ff0d57ff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85ff0d53ff86a17fc350ffe1a85ff0d45ff86a17fc3547fe1a85ff0d43ff86a17fc3537fe1a85ff0d47ff86a17fc350ffe1a85ff0d5fff86a17fc352ffe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_1528 : oma_range oma_C 1528 1728 :=
  oma_checked oma_C 1528 1728 0xc352ffe1a85ff0d43ff86a17f4a09bfe1a85fe8563ff86a17fc350ffe1a85ff0d51ff86a17fc3517fe1a85ff0d43ff86a17fc3577fe1a85fc161a85ff0d43ff86a17fc3517fe1a85ff0d4dff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17fc354ffe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85ff0d69ff86a17fc355ffe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc161a85febf47ff86a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d4dff86a17fc3547fe1a85ff0d43ff86a17fc3517fe1a85ff0d5fff86a17fc350ffe1a85ff0d4bff86a17f9978ffe1a85ff0d43ff86a17fc355ffe1a85ff0d47ff86a17fc350ffe1a85fce4cfff86a17fc3517fe1a85ff0d43ff86a17f38fdffe1a85fc161a85ff0d43ff86a17fc3517fe1a85fd2e72ff86a17fc350ffe1a85fed916ff86a17f4b54bfe1a85ff0d43ff86a17fc351ffe1a85fc1906ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d65ff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc18beff86a17fc350ffe1a85fc161a85ff0d53ff86a17fc350ffe1a85ff0d4bff86a17f0586a17fc350ffe1a85fc7a6eff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc185eff86a17fc350ffe1a85ff0d45ff86a17f2466bfe1a85ff0d43ff86a17f9138bfe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d57ff86a17fc350ffe1a85ff0d5dff86a17fc3517fe1a85ff0d43ff86a17f7d97ffe1a85ff0d4bff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_1728 : oma_range oma_C 1728 1928 :=
  oma_checked oma_C 1728 1928 0xc35a7fe1a85ff0d45ff86a17fc350ffe1a85ff0d51ff86a17fc354ffe1a85ff0d43ff86a17fc3517fe1a85feeb46ff86a17fc350ffe1a85ff0d57ff86a17f0586a17fc350ffe1a85ff0d4bff86a17f076dbfe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85ff0d5fff86a17f0761bfe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85fc91deff86a17fc3517fe1a85ff0d43ff86a17fae78bfe1a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17fc3547fe1a85ff0d43ff86a17fc35affe1a85fc5697ff86a17fc350ffe1a85ff0d53ff86a17fc351ffe1a85ff0d43ff86a17fc352ffe1a85ff0d45ff86a17fc350ffe1a85fc55d7ff86a17fc357ffe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fc3547fe1a85ff0d57ff86a17fc350ffe1a85ff0d47ff86a17f0713bfe1a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85fca72aff86a17fc3537fe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85ff0d5dff86a17fc350ffe1a85ff0d45ff86a17fc35a7fe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17f0586a17fc3547fe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17fc3597fe1a85ff0d43ff86a17fc3517fe1a85fc1b16ff86a17fc350ffe1a85ff0d47ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_1928 : oma_range oma_C 1928 2128 :=
  oma_checked oma_C 1928 2128 0xc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc3537fe1a85ff0d5dff86a17fc350ffe1a85feb557ff86a17f0586a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85fce596ff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85feec96ff86a17f0586a17fc350ffe1a85ff0d5fff86a17fc3517fe1a85ff0d43ff86a17fc354ffe1a85fc2056ff86a17fc350ffe1a85ff0d45ff86a17f080fbfe1a85ff0d43ff86a17fc3577fe1a85ff0d4bff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d57ff86a17fc3517fe1a85ff0d43ff86a17fc3537fe1a85fc1fdeff86a17fc350ffe1a85ff0d45ff86a17fc354ffe1a85ff0d43ff86a17f0586a17f17c1ffe1a85ff0d43ff86a17fc351ffe1a85ff0d6bff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fe93dfff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc1f4eff86a17fc350ffe1a85fc9c2eff86a17f0586a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85fc5d27ff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17fc3517fe1a85fc1ed6ff86a17fc350ffe1a85ff0d4bff86a17fc351ffe1a85ff0d43ff86a17fc3537fe1a85ff0d65ff86a17fc350ffe1a85ff0d53ff86a17fc3517fe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d45ff86a17fc3577fe1a85ff0d43ff86a17fc351ffe1a85ff0d4dff86a17fc350ffe1a85fcb53bff86a17f078bbfe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_2128 : oma_range oma_C 2128 2328 :=
  oma_checked oma_C 2128 2328 0xc3537fe1a85ff0d43ff86a17fc355ffe1a85ff0d4bff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17fc352ffe1a85fdd296ff86a17fc350ffe1a85fc6b7fff86a17fc3577fe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17fc35affe1a85ff0d43ff86a17fc3517fe1a85fc2386ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc357ffe1a85ff0d47ff86a17fc350ffe1a85ff0d65ff86a17fc3517fe1a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d47ff86a17fc355ffe1a85ff0d43ff86a17fc3547fe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17f3c83bfe1a85ff0d43ff86a17fc35bffe1a85fc161a85ff0d43ff86a17f2b07bfe1a85ff0d5fff86a17fc350ffe1a85ff0d4dff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17fc3597fe1a85ff0d43ff86a17f7fadffe1a85ff0d47ff86a17fc350ffe1a85ff0d69ff86a17fc3537fe1a85ff0d43ff86a17fc352ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d51ff86a17fc350ffe1a85ff0d45ff86a17f193bffe1a85ff0d43ff86a17fc351ffe1a85ff0d53ff86a17fc350ffe1a85fc161a85fc2176ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85fc2146ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_2328 : oma_range oma_C 2328 2528 :=
  oma_checked oma_C 2328 2528 0xc351ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17fc3537fe1a85ff0d57ff86a17fc350ffe1a85fc161a85ff0d69ff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc35bffe1a85ff0d53ff86a17fc350ffe1a85ff0d45ff86a17fc3537fe1a85ff0d43ff86a17fc3597fe1a85fd0eeeff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d57ff86a17f099bbfe1a85ff0d43ff86a17fc3517fe1a85ff0d4bff86a17fc350ffe1a85ff0d5fff86a17f0586a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85fcbe66ff86a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d69ff86a17f0586a17fc350ffe1a85ff0d53ff86a17f54c3ffe1a85ff0d43ff86a17fc3577fe1a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f095fbfe1a85ff0d43ff86a17fc3517fe1a85fc2566ff86a17fc350ffe1a85fd4ff7ff86a17fc351ffe1a85ff0d43ff86a17f37daffe1a85fcdf3aff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d57ff86a17fc350ffe1a85ff0d45ff86a17fc3547fe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17fc3537fe1a85fc24beff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85fc248eff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d51ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_2528 : oma_range oma_C 2528 2728 :=
  oma_checked oma_C 2528 2728 0xc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f7f74ffe1a85ff0d4bff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc3597fe1a85fc2a2eff86a17fc350ffe1a85ff0d45ff86a17f0a85bfe1a85ff0d43ff86a17f738bbfe1a85fc161a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17f1f5fffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d51ff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc351ffe1a85ff0d4bff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d53ff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fc352ffe1a85ff0d65ff86a17fc350ffe1a85ff0d6bff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85ff0d45ff86a17fc354ffe1a85ff0d43ff86a17fc355ffe1a85ff0d47ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85ff0d5dff86a17f3c72ffe1a85ff0d43ff86a17fc3517fe1a85ff0d5fff86a17fc350ffe1a85ff0d47ff86a17fc3547fe1a85ff0d43ff86a17fc352ffe1a85ff0d4dff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85fc27d6ff86a17fc350ffe1a85ff0d45ff86a17f09efbfe1a85ff0d43ff86a17f7704ffe1a85ff0d6bff86a17fc350ffe1a85ff0d51ff86a17f1da9ffe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_2728 : oma_range oma_C 2728 2928 :=
  oma_checked oma_C 2728 2928 0x586a17fc350ffe1a85ff0d65ff86a17fc355ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc35a7fe1a85fc161a85ff0d43ff86a17fc3517fe1a85fc2d5eff86a17fc350ffe1a85ff0d4dff86a17f21f3ffe1a85ff0d43ff86a17fc352ffe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d6bff86a17f437affe1a85ff0d43ff86a17fc3517fe1a85ff0d4dff86a17fc350ffe1a85ff0d53ff86a17fc35bffe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fc3547fe1a85fc161a85ff0d43ff86a17f84ccffe1a85ff0d53ff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc2c0eff86a17fc350ffe1a85ff0d45ff86a17fc3577fe1a85ff0d43ff86a17fc35d7fe1a85ff0d47ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f20b5ffe1a85fd057bff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17fc35bffe1a85ff0d51ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d4bff86a17fc357ffe1a85ff0d43ff86a17fc3517fe1a85fc2b06ff86a17fc350ffe1a85fc161a85ff0d69ff86a17fc350ffe1a85ff0d4dff86a17f0ab5bfe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fdd566ff86a17f0586a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_2928 : oma_range oma_C 2928 3128 :=
  oma_checked oma_C 2928 3128 0xc35d7fe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc3517fe1a85ff0d4bff86a17fc350ffe1a85fcf2e6ff86a17fc3537fe1a85ff0d43ff86a17fc3577fe1a85ff0d47ff86a17fc350ffe1a85ff0d53ff86a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85fc161a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17f0586a17fc3547fe1a85ff0d43ff86a17fc351ffe1a85ff0d65ff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc35affe1a85ff0d43ff86a17f0586a17fc352ffe1a85ff0d43ff86a17fc3547fe1a85fd1d1aff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85fc2f3eff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d57ff86a17f0586a17fc350ffe1a85ff0d5fff86a17fc3517fe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d45ff86a17fc35a7fe1a85ff0d43ff86a17fc351ffe1a85ff0d5dff86a17fc350ffe1a85ff0d53ff86a17fc352ffe1a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc2e66ff86a17fc350ffe1a85ff0d45ff86a17f0b93bfe1a85ff0d43ff86a17fc352ffe1a85fc161a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85ff0d51ff86a17f0b7bbfe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85ff0d5dff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_3128 : oma_range oma_C 3128 3328 :=
  oma_checked oma_C 3128 3328 0xc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85fd034eff86a17fc357ffe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17f26c1ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc338eff86a17fc350ffe1a85ff0d45ff86a17fc3597fe1a85ff0d43ff86a17fc352ffe1a85ff0d53ff86a17fc350ffe1a85ff0d47ff86a17fc3547fe1a85ff0d43ff86a17fc3577fe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc3537fe1a85ff0d43ff86a17f0586a17fbed7ffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d51ff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85ff0d69ff86a17fc350ffe1a85ff0d45ff86a17fc35d7fe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc352ffe1a85fc161a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc3537fe1a85fe59b2ff86a17fc350ffe1a85ff0d45ff86a17f2589ffe1a85ff0d43ff86a17fc351ffe1a85ff0d57ff86a17fc350ffe1a85ff0d5fff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc951fff86a17fc352ffe1a85ff0d43ff86a17fc3517fe1a85ff0d53ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17f2511ffe1a85ff0d5dff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17fc355ffe1a85ff0d6fff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17fc35affe1a85fdb927ff86a17fc350ffe1a85ff0d4dff86a17fc357ffe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_3328 : oma_range oma_C 3328 3528 :=
  oma_checked oma_C 3328 3528 0x586a17fc350ffe1a85ff0d4dff86a17fc351ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f2925ffe1a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17fc357ffe1a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc351ffe1a85fc368eff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc35effe1a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc355ffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85fd0e8eff86a17f0586a17fc350ffe1a85fca20fff86a17fc3517fe1a85ff0d43ff86a17fc351ffe1a85fc35e6ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc354ffe1a85ff0d47ff86a17fc350ffe1a85fc161a85ff0d6fff86a17fc350ffe1a85ff0d57ff86a17fc3517fe1a85ff0d43ff86a17fc352ffe1a85ff0d4dff86a17fc350ffe1a85ff0d45ff86a17f0d55bfe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17fc35a7fe1a85ff0d53ff86a17fc350ffe1a85ff0d6bff86a17fc3517fe1a85ff0d43ff86a17f4f7abfe1a85fc34f6ff86a17fc350ffe1a85ff0d45ff86a17fc3547fe1a85ff0d43ff86a17fc357ffe1a85ff0d4bff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc347eff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17fc3547fe1a85fc161a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc35bffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fc3406ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_3528 : oma_range oma_C 3528 3728 :=
  oma_checked oma_C 3528 3728 0x586a17fc3517fe1a85ff0d43ff86a17fc35f7fe1a85fc161a85ff0d43ff86a17fc3517fe1a85ff0d6fff86a17fc350ffe1a85fc161a85ff0d4bff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fcad07ff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85ff0d5dff86a17fc350ffe1a85ff0d4dff86a17f2b17ffe1a85ff0d43ff86a17f2b0bffe1a85fc161a85ff0d43ff86a17fc354ffe1a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85ff0d45ff86a17fc3537fe1a85ff0d43ff86a17fc35a7fe1a85ff0d47ff86a17fc350ffe1a85fcaac7ff86a17fc352ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f2a8dffe1a85ff0d53ff86a17fc350ffe1a85ff0d45ff86a17f0e27bfe1a85ff0d43ff86a17fc351ffe1a85fc161a85ff0d43ff86a17f0586a17fc355ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc3537fe1a85ff0d7bff86a17fc350ffe1a85ff0d45ff86a17f0e09bfe1a85ff0d43ff86a17fc3597fe1a85ff0d51ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d6bff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f4583bfe1a85fc161a85ff0d43ff86a17fc352ffe1a85ff0d75ff86a17fc350ffe1a85fca647ff86a17fc3517fe1a85ff0d43ff86a17f0586a17f0dd3bfe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17f0586a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_3728 : oma_range oma_C 3728 3928 :=
  oma_checked oma_C 3728 3928 0xc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85fc161a85fede73ff86a17fc350ffe1a85ff0d47ff86a17f0f47bfe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc35bffe1a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc3547fe1a85ff0d43ff86a17f4bf5bfe1a85ff0d4dff86a17fc350ffe1a85ff0d4bff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17fc35d7fe1a85ff0d43ff86a17fc3517fe1a85fc3c5eff86a17fc350ffe1a85ff0d51ff86a17fc351ffe1a85ff0d43ff86a17f0586a17f0f0bbfe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc355ffe1a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d47ff86a17fc35affe1a85ff0d43ff86a17f0586a17f0eedbfe1a85ff0d43ff86a17fc352ffe1a85ff0d45ff86a17fc350ffe1a85ff0d65ff86a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85fc3b6eff86a17fc350ffe1a85ff0d5dff86a17f0586a17fc350ffe1a85fc161a85ff0d51ff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17fc354ffe1a85fc3b0eff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d75ff86a17f0eb1bfe1a85ff0d43ff86a17fc3537fe1a85ff0d45ff86a17fc350ffe1a85ff0d4bff86a17fc355ffe1a85ff0d43ff86a17fc3517fe1a85ff0d53ff86a17fc350ffe1a85fc161a85ff0d65ff86a17fc350ffe1a85fd5dfbff86a17fc351ffe1a85ff0d43ff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_3928 : oma_range oma_C 3928 4128 :=
  oma_checked oma_C 3928 4128 0x586a17fc350ffe1a85ff0d47ff86a17fc3537fe1a85ff0d43ff86a17fc355ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc024bfe1a85ff0d51ff86a17fc350ffe1a85fd7fbaff86a17f2ff1ffe1a85ff0d43ff86a17fc35f7fe1a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85ff0d45ff86a17f0fe9bfe1a85ff0d43ff86a17fc3537fe1a85ff0d47ff86a17fc350ffe1a85ff0d51ff86a17fc357ffe1a85ff0d43ff86a17fbe2cbfe1a85ff0d45ff86a17fc350ffe1a85fc161a85fd7b9bff86a17fc350ffe1a85ff0d45ff86a17fc3537fe1a85ff0d43ff86a17fc351ffe1a85ff0d4bff86a17fc350ffe1a85ff0d65ff86a17fc3577fe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17f0586a17f0fb3bfe1a85ff0d43ff86a17fc3517fe1a85fd783aff86a17fc350ffe1a85ff0d53ff86a17f0586a17fc350ffe1a85fc161a85fcbb8fff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17fc3537fe1a85fd75faff86a17fc350ffe1a85ff0d45ff86a17fc351ffe1a85ff0d43ff86a17fc355ffe1a85ff0d69ff86a17fc350ffe1a85ff0d5dff86a17fc352ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc3547fe1a85ff0d65ff86a17fc350ffe1a85ff0d45ff86a17fc35effe1a85ff0d43ff86a17fc352ffe1a85fc161a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17fc357ffe1a85ff0d45ff86a17fc350ffe1a85fc161a85fd705bff86a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_4128 : oma_range oma_C 4128 4328 :=
  oma_checked oma_C 4128 4328 0x5483bfe1a85ff0d45ff86a17fc350ffe1a85ff0d5dff86a17fc351ffe1a85ff0d43ff86a17fc3517fe1a85ff0d53ff86a17fc350ffe1a85ff0d5fff86a17fc35effe1a85ff0d43ff86a17fc3537fe1a85ff0d4bff86a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d4bff86a17fc351ffe1a85ff0d43ff86a17f0586a17f10afbfe1a85ff0d43ff86a17fc3547fe1a85ff0d45ff86a17fc350ffe1a85fd8f7bff86a17f63d2bfe1a85ff0d43ff86a17fc3517fe1a85fc161a85ff0d43ff86a17fc351ffe1a85ff0d5fff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc354ffe1a85ff0d45ff86a17fc350ffe1a85fd8caaff86a17f73a3bfe1a85ff0d43ff86a17fc3517fe1a85ff0d69ff86a17fc350ffe1a85fc161a85fc161a85ff0d43ff86a17fc352ffe1a85fc41ceff86a17fc350ffe1a85ff0d47ff86a17fc3517fe1a85ff0d43ff86a17f0586a17fc3537fe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85ff0d7bff86a17fc35d7fe1a85ff0d43ff86a17fc35bffe1a85ff0d65ff86a17fc350ffe1a85fc1e1a85ff0d45ff86a17fc350ffe1a85ff0d6bff86a17fc352ffe1a85ff0d43ff86a17fc3517fe1a85ff0d57ff86a17fc350ffe1a85fc161a85fcc2dfff86a17fc350ffe1a85fc161a85ff0d47ff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc35a7fe1a85fd840bff86a17fc350ffe1a85ff0d45ff86a17f306fffe1a85ff0d43ff86a17f0586a17f (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma oma_C_4328 : oma_range oma_C 4328 4501 :=
  oma_checked oma_C 4328 4501 0x61a85ff0d4bff86a17fc350ffe1a85ff0d45ff86a17f34a7ffe1a85ff0d43ff86a17fc360ffe1a85ff0d47ff86a17fc350ffe1a85fc161a85fc4606ff86a17fc350ffe1a85ff0d4bff86a17fc3517fe1a85ff0d43ff86a17fc3547fe1a85ff0d69ff86a17fc350ffe1a85ff0d45ff86a17f0586a17fc350ffe1a85ff0d47ff86a17f0586a17fc350ffe1a85ff0d7dff86a17f0586a17fc350ffe1a85fc161a85ff0d45ff86a17fc350ffe1a85fc161a85ff0d57ff86a17fc350ffe1a85ff0d45ff86a17fc352ffe1a85ff0d43ff86a17fc35affe1a85ff0d53ff86a17fc350ffe1a85fccf57ff86a17f9b6dffe1a85ff0d43ff86a17fc351ffe1a85ff0d45ff86a17fc350ffe1a85ff0d4bff86a17f1139bfe1a85ff0d43ff86a17fc3517fe1a85ff0d47ff86a17fc350ffe1a85ff0d75ff86a17f0586a17fc350ffe1a85ff0d57ff86a17f1127bfe1a85ff0d43ff86a17fc35a7fe1a85ff0d45ff86a17fc350ffe1a85ff0d4dff86a17fc3577fe1a85ff0d43ff86a17fc3517fe1a85fc4456ff86a17fc350ffe1a85ff0d51ff86a17fc352ffe1a85ff0d43ff86a17f0586a17fc351ffe1a85ff0d43ff86a17f0586a17fc3517fe1a85ff0d43ff86a17fc354ffe1a85fc43f6ff86a17fc350ffe1a85ff0d45ff86a17fc35affe1a85ff0d43ff86a17f0586a17f0586a17fc350ffe1a85ff0d47ff86a17fc35f7fe1a85ff0d43ff86a17f (by decide +kernel)
lemma oma_C_all : oma_range oma_C 128 4501 :=
  (oma_join (oma_join (oma_join (oma_join oma_C_128 oma_C_328) (oma_join oma_C_528 (oma_join oma_C_728 oma_C_928))) (oma_join (oma_join oma_C_1128 (oma_join oma_C_1328 oma_C_1528)) (oma_join oma_C_1728 (oma_join oma_C_1928 oma_C_2128)))) (oma_join (oma_join (oma_join oma_C_2328 oma_C_2528) (oma_join oma_C_2728 (oma_join oma_C_2928 oma_C_3128))) (oma_join (oma_join oma_C_3328 (oma_join oma_C_3528 oma_C_3728)) (oma_join oma_C_3928 (oma_join oma_C_4128 oma_C_4328)))))

theorem OMA.solution : OMA.R_oeis_a369615_R2.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨v,hv⟩ := oma_A_all k.val hk k.isLt
    exact oma_A_ok k.val v hv
  · intro k hk
    obtain ⟨v,hv⟩ := oma_B_all k.val hk k.isLt
    exact oma_B_ok k.val v hv
  · intro k hk
    obtain ⟨v,hv⟩ := oma_C_all k.val hk k.isLt
    exact oma_C_ok k.val v hv
