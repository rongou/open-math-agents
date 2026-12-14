import OMAStatements.S_oeis_a179118
/- References:
Dmitry Kamenetsky, Comment on OEIS A179118 (2016), https://oeis.org/A179118
Left to Solve, Worker notes on OEIS A179118 (2026), https://lefttosolve.com/p/oeis-a179118
-/
import Mathlib

namespace A179118
open OMA.S_oeis_a179118

def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def block (k r : Nat) : Nat × Nat :=
  match k with
  | 0 => (0, r)
  | k + 1 =>
    let (odds, tail) := block k (shortcut r)
    (r % 2 + odds, tail)

lemma repeat_add (a b x : Nat) :
    repeatCollatz (a + b) x = repeatCollatz b (repeatCollatz a x) := by
  induction a generalizing x with
  | zero => simp [repeatCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (collatzStep x)

lemma shift_one (m r : Nat) :
    repeatCollatz (1 + r % 2) (2 * m + r) = 3 ^ (r % 2) * m + shortcut r := by
  have hmod : (2 * m + r) % 2 = r % 2 := by omega
  by_cases h : r % 2 = 0
  · simp only [h, Nat.add_zero, pow_zero, one_mul, shortcut, if_true]
    change collatzStep (2 * m + r) = m + r / 2
    simp only [collatzStep, hmod, h, if_true]
    omega
  · have h1 : r % 2 = 1 := by omega
    simp only [h1, pow_one, shortcut, if_false, Nat.one_ne_zero]
    change collatzStep (collatzStep (2 * m + r)) = 3 * m + (3 * r + 1) / 2
    have h2 : (3 * (2 * m + r) + 1) % 2 = 0 := by omega
    simp only [collatzStep, hmod, h1, Nat.one_ne_zero, if_false, h2, if_true]
    omega

lemma block_sound (k q r : Nat) :
    repeatCollatz (k + (block k r).1) (2 ^ k * q + r) =
      3 ^ (block k r).1 * q + (block k r).2 := by
  induction k generalizing q r with
  | zero => simp [block, repeatCollatz]
  | succ k ih =>
    change repeatCollatz (k + 1 + (r % 2 + (block k (shortcut r)).1))
      (2 ^ (k + 1) * q + r) = _
    rw [show k + 1 + (r % 2 + (block k (shortcut r)).1) =
        (1 + r % 2) + (k + (block k (shortcut r)).1) by omega, repeat_add]
    rw [show 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r by ring, shift_one]
    rw [show 3 ^ (r % 2) * (2 ^ k * q) = 2 ^ k * (3 ^ (r % 2) * q) by ring, ih]
    change 3 ^ (block k (shortcut r)).1 * (3 ^ (r % 2) * q) +
      (block k (shortcut r)).2 =
      3 ^ (r % 2 + (block k (shortcut r)).1) * q + (block k (shortcut r)).2
    rw [pow_add]
    ring

lemma prefix_three (a : Nat) :
    repeatCollatz 3 (4 * a + 1) = 3 * a + 1 := by
  change collatzStep (collatzStep (collatzStep (4 * a + 1))) = _
  have h1 : collatzStep (4 * a + 1) = 12 * a + 4 := by
    unfold collatzStep
    split <;> omega
  have h2 : collatzStep (12 * a + 4) = 6 * a + 2 := by
    unfold collatzStep
    split <;> omega
  have h3 : collatzStep (6 * a + 2) = 3 * a + 1 := by
    unfold collatzStep
    split <;> omega
  rw [h1, h2, h3]

lemma collatz_prefix (k e a : Nat) :
    repeatCollatz (3 * k) (2 ^ (2 * k + e) * a + 1) = 2 ^ e * (3 ^ k * a) + 1 := by
  induction k generalizing a with
  | zero => simp [repeatCollatz]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by omega, repeat_add]
    rw [show 2 ^ (2 * (k + 1) + e) * a + 1 = 4 * (2 ^ (2 * k + e) * a) + 1 by
      rw [show 2 * (k + 1) + e = (2 * k + e) + 2 by omega, pow_add]
      ring, prefix_three]
    rw [show 3 * (2 ^ (2 * k + e) * a) + 1 = 2 ^ (2 * k + e) * (3 * a) + 1 by ring, ih, pow_succ]
    ring


-- Each 17-bit row stores the odd-step count in four bits and the residual value above it.
def table : Nat := 0xcd042229c5b0c2d86167b03c941dca0f25076283b140a080504074a83a5403460504401b81310098804c415130068c538c01a314ab01290094804a400410020850ec01a313f309f9808e80474068a811d002e604740672833940104008206528329408680082128b0945802c60163020a0058c0808016305f2801c800e4007205e282f1407c80082334382d9416ca0b65059a8050c07680143057a82bd4028601430099804cc02660143053a80e1007080384052280084b62e00210efb02854142a0a1501aa00d50136a00212abb82614130a09850deb0044c0628011300818040c02260113017a00bd005e80113044a8225400a40052043280148316c0052015a00b10058802c400718038c0faa0021222b85b180f2a079503b280a102bcc028401320099001a600d3012a00950008400d309fb01ad40d6a06b5033a801080caa00421bd3802cc016600b30059802cc0bca004202da816d4014600a3083b0028c03a800a300e20071000220011079303c980a0a0011026281314034801a400418069008ea01a406730020c0106008300b20059000e6001105b302d9802880144009a00510070a0144050b0285800440022008a0045002280022044b0014c00a600530072000880f2c002201328035001a800d400218010c0168002202db00290014800a4079380048034a00120042002100024001200a28051400460012002a001500046002300220008c014a002300428004c0026001300120009000280000

def row (r : Nat) : Nat := (table >>> (17*r)) % 131072

lemma row_sound (r : Nat) (hr : r < 256) :
    ((row r) % 16, (row r) / 16) = block 8 r := by
  interval_cases r <;> rfl

def fast (x : Nat) : Nat × Nat :=
  let v := row (x % 256)
  (8 + v % 16, 3 ^ (v % 16) * (x / 256) + v / 16)

def slow (x : Nat) : Nat × Nat := (1 + x % 2, shortcut x)

lemma slow_sound (x : Nat) : repeatCollatz (slow x).1 x = (slow x).2 := by
  simpa [slow] using shift_one 0 x

lemma fast_sound (x : Nat) : repeatCollatz (fast x).1 x = (fast x).2 := by
  have e : 2^8 * (x / 256) + x % 256 = x := by
    norm_num
    exact Nat.div_add_mod x 256
  have h := block_sound 8 (x / 256) (x % 256)
  rw [e, ← row_sound _ (Nat.mod_lt _ (by decide))] at h
  exact h

def sequence (f : Nat → Nat × Nat) (n x : Nat) : Nat × Nat :=
  match n with
  | 0 => (0, x)
  | n + 1 =>
    let (a, y) := f x
    let (b, z) := sequence f n y
    (a+b, z)

lemma sequence_sound (f : Nat → Nat × Nat)
    (hf : ∀ x, repeatCollatz (f x).1 x = (f x).2) (n x : Nat) :
    repeatCollatz (sequence f n x).1 x = (sequence f n x).2 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [sequence]
    cases he : f x with
    | mk a y =>
      have h1 := hf x
      rw [he] at h1
      cases he' : sequence f n y with
      | mk b z =>
        have h2 := ih y
        rw [he'] at h2
        simp only [he']
        rw [repeat_add, h1]
        exact h2

def powerThree (k : Nat) : Nat := (3^128)^ (k / 128) * 3 ^ (k % 128)

lemma powerThree_eq (k : Nat) : powerThree k = 3^k := by
  unfold powerThree
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

def reduced (n : Nat) : Nat × Nat :=
  let k := (n - 1) / 2
  (3*k, 2 ^ (n-2*k) * powerThree k + 1)

lemma reduced_sound (n : Nat) : repeatCollatz (reduced n).1 (2^n+1) = (reduced n).2 := by
  unfold reduced
  have e : 2 * ((n-1)/2) + (n-2*((n-1)/2)) = n := by omega
  simpa only [e, mul_one, powerThree_eq] using collatz_prefix ((n-1)/2) (n-2*((n-1)/2)) 1

def evalTail (k x : Nat) : Nat × Nat :=
  let (a, y) := sequence (sequence fast 64) (k / 512) x
  let (b, z) := sequence fast (k % 512 / 8) y
  let (c, w) := sequence slow (k % 8) z
  (a+b+c,w)

lemma evalTail_sound (k x : Nat) :
    repeatCollatz (evalTail k x).1 x = (evalTail k x).2 := by
  have h1 := sequence_sound (sequence fast 64) (sequence_sound fast fast_sound 64) (k/512) x
  cases e1 : sequence (sequence fast 64) (k / 512) x with
  | mk a y =>
    rw [e1] at h1
    have h2 := sequence_sound fast fast_sound (k%512/8) y
    cases e2 : sequence fast (k % 512 / 8) y with
    | mk b z =>
      rw [e2] at h2
      have h3 := sequence_sound slow slow_sound (k%8) z
      cases e3 : sequence slow (k % 8) z with
      | mk c w =>
        rw [e3] at h3
        simp only [evalTail, e1, e2, e3]
        rw [repeat_add, repeat_add, h1, h2]
        exact h3

def evaluate (n k : Nat) : Nat × Nat :=
  let (a,x) := reduced n
  let (b,y) := evalTail k x
  (a+b,y)

lemma evaluate_sound (n k : Nat) :
    repeatCollatz (evaluate n k).1 (2^n+1) = (evaluate n k).2 := by
  unfold evaluate
  have h := reduced_sound n
  generalize reduced n = p at h ⊢
  obtain ⟨a,x⟩ := p
  change repeatCollatz (a+(evalTail k x).1) (2^n+1) = (evalTail k x).2
  rw [repeat_add, h, evalTail_sound]


lemma cycle (t : Nat) :
    repeatCollatz t 1 = 1 ∨ repeatCollatz t 1 = 2 ∨ repeatCollatz t 1 = 4 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [repeat_add]
    rcases ih with h | h | h <;> rw [h]
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

lemma not_hit_before_large {x t s : Nat} (hle : s ≤ t) (hx : 4 < repeatCollatz t x) :
    repeatCollatz s x ≠ 1 := by
  intro he
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, repeat_add, he] at hx
  rcases cycle d with h | h | h <;> omega

lemma hit_of_eight {n a : Nat} (hs : repeatCollatz a (2^n+1) = 8) :
    hasHeight n (a+3) := by
  refine ⟨?_, ?_⟩
  · rw [repeat_add, hs]
    rfl
  · intro t ht
    by_cases hle : t ≤ a
    · apply not_hit_before_large hle
      rw [hs]
      decide
    · have cases_t : t = a + 1 ∨ t = a + 2 := by omega
      rcases cases_t with rfl | rfl <;> rw [repeat_add, hs] <;> decide

def hitCheck (n k h : Nat) : Bool :=
  let (a,x) := evaluate n k
  (a+3 == h) && (x == 8)

lemma hit_sound {n k h : Nat} (hc : hitCheck n k h = true) : hasHeight n h := by
  have hs := evaluate_sound n k
  cases he : evaluate n k with
  | mk a x =>
    rw [he] at hs
    simp [hitCheck, he] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact hit_of_eight hs

def joinCheck (n k l : Nat) : Bool :=
  let (a,x) := evaluate n k
  let (b,y) := evaluate (n+1) l
  (a+1 == b) && (x == y) && (4 < x)

def endpointCheck (n k a x : Nat) : Bool :=
  let (t,y) := evaluate n k
  (t == a) && (y == x)

lemma endpoint_sound {n k a x : Nat} (h : endpointCheck n k a x = true) :
    evaluate n k = (a,x) := by
  cases he : evaluate n k with
  | mk t y =>
    simp [endpointCheck, he] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

def tailCheck (k x b y : Nat) : Bool :=
  let (t,z) := evalTail k x
  (t == b) && (z == y)

lemma tail_sound {k x b y : Nat} (h : tailCheck k x b y = true) :
    repeatCollatz b x = y := by
  cases he : evalTail k x with
  | mk t z =>
    simp [tailCheck, he] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa only [he] using evalTail_sound k x

lemma start_path {n k a x : Nat} (h : endpointCheck n k a x = true) :
    repeatCollatz a (2^n+1) = x := by
  simpa only [endpoint_sound h] using evaluate_sound n k

lemma extend_path {n a x k b y : Nat} (h : repeatCollatz a (2^n+1) = x)
    (hc : tailCheck k x b y = true) : repeatCollatz (a+b) (2^n+1) = y := by
  rw [repeat_add,h]
  exact tail_sound hc

lemma joined_evaluations {n k l a x : Nat} (ha : endpointCheck n k a x = true)
    (hb : endpointCheck (n+1) l (a+1) x = true) (hx : 4 < x) : joinCheck n k l = true := by
  simp [joinCheck, endpoint_sound ha, endpoint_sound hb, hx]

lemma first_hit_transfer {x y a h z : Nat}
    (hx : repeatCollatz a x = z) (hy : repeatCollatz (a+1) y = z) (hz : 4 < z)
    (hh : repeatCollatz h x = 1) (hfirst : ∀ t < h, repeatCollatz t x ≠ 1) :
    repeatCollatz (h+1) y = 1 ∧ ∀ t < h+1, repeatCollatz t y ≠ 1 := by
  have ha : a < h := by
    by_contra! hle
    apply not_hit_before_large hle _ hh
    rwa [hx]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ha)
  refine ⟨?_, ?_⟩
  · rw [repeat_add, hx] at hh
    rwa [show a+d+1 = a+1+d by omega, repeat_add, hy]
  · intro t ht
    by_cases hle : t ≤ a+1
    · apply not_hit_before_large hle
      rwa [hy]
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ t by omega)
      have he := hfirst (a+e) (by omega)
      rw [repeat_add, hx] at he
      rwa [repeat_add, hy]

lemma join_sound {n k l h : Nat} (hc : joinCheck n k l = true)
    (hh : hasHeight n h) : hasHeight (n+1) (h+1) := by
  have ha := evaluate_sound n k
  have hb := evaluate_sound (n+1) l
  cases he : evaluate n k with
  | mk a x =>
    cases hf : evaluate (n+1) l with
    | mk b y =>
      rw [he] at ha
      rw [hf] at hb
      simp [joinCheck, he, hf] at hc
      obtain ⟨⟨rfl,rfl⟩,hg⟩ := hc
      exact first_hit_transfer ha hb hg hh.1 hh.2

lemma height_unique {n h k : Nat} (h1 : hasHeight n h) (h2 : hasHeight n k) : h = k := by
  rcases lt_trichotomy h k with hl | he | hg
  · exact False.elim (h2.2 h hl h1.1)
  · exact he
  · exact False.elim (h1.2 k hg h2.1)

def broken (n : Nat) : Prop := ∀ h, ¬ (hasHeight n h ∧ hasHeight (n+1) (h+1))

lemma broken_of_heights {n h k : Nat} (h1 : hasHeight n h) (h2 : hasHeight (n+1) k)
    (hne : k ≠ h+1) : broken n := by
  intro m hm
  have hm1 := height_unique h1 hm.1
  have hm2 := height_unique h2 hm.2
  exact hne (hm2.trans (congrArg (·+1) hm1.symm))

lemma covers_of_break {start edge : Nat} (h1 : start ≤ edge) (h2 : edge < start + 1030)
    (hbreak : broken edge) : ∃ offset < 1030, broken (start + offset) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact ⟨offset, by omega, hbreak⟩

-- Each certificate joins the trajectories at ordinary times that differ by one.
set_option maxRecDepth 50000 in
lemma join_33237 : joinCheck 33237 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33238 : joinCheck 33238 335 334 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33239 : joinCheck 33239 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33240 : joinCheck 33240 336 335 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33241 : joinCheck 33241 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33242 : joinCheck 33242 214 213 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33243 : joinCheck 33243 25 26 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33244 : joinCheck 33244 332 331 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33245 : joinCheck 33245 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33246 : joinCheck 33246 126 125 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33247 : joinCheck 33247 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33248 : joinCheck 33248 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33249 : joinCheck 33249 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33250 : joinCheck 33250 6747 6746 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33251 : joinCheck 33251 6746 6747 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33252 : joinCheck 33252 6742 6741 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33253 : joinCheck 33253 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33254 : joinCheck 33254 74 73 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33255 : joinCheck 33255 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33256 : joinCheck 33256 6743 6742 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33257 : joinCheck 33257 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33258 : joinCheck 33258 6744 6743 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33259 : joinCheck 33259 38 39 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33260 : joinCheck 33260 6745 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33261 : joinCheck 33261 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33262 : joinCheck 33262 6745 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33263 : joinCheck 33263 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33264 : joinCheck 33264 6746 6745 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33265 : joinCheck 33265 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33266 : joinCheck 33266 6747 6746 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33267 : joinCheck 33267 6746 6747 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33268 : joinCheck 33268 6742 6741 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33269 : joinCheck 33269 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33270 : joinCheck 33270 6743 6742 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33271 : joinCheck 33271 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33272 : joinCheck 33272 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33273 : joinCheck 33273 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33274 : joinCheck 33274 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33275 : joinCheck 33275 700 701 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33276 : joinCheck 33276 6745 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33277 : joinCheck 33277 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33278 : joinCheck 33278 6745 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33279 : joinCheck 33279 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33280 : joinCheck 33280 266 265 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33281 : joinCheck 33281 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33282 : joinCheck 33282 6747 6746 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33283 : joinCheck 33283 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33284 : joinCheck 33284 51767 51766 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33285 : joinCheck 33285 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33286 : joinCheck 33286 51768 51767 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33287 : joinCheck 33287 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33288 : joinCheck 33288 27 26 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33289 : joinCheck 33289 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33290 : joinCheck 33290 6744 6743 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33291 : joinCheck 33291 6743 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33292 : joinCheck 33292 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33293 : joinCheck 33293 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33294 : joinCheck 33294 6745 6744 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33295 : joinCheck 33295 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33296 : joinCheck 33296 310 309 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33297 : joinCheck 33297 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33298 : joinCheck 33298 126 125 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33299 : joinCheck 33299 125 126 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33300 : joinCheck 33300 51767 51766 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33301 : joinCheck 33301 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33302 : joinCheck 33302 268 267 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33303 : joinCheck 33303 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33304 : joinCheck 33304 51769 51768 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33305 : joinCheck 33305 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33306 : joinCheck 33306 51770 51769 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33307 : joinCheck 33307 113 114 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33308 : joinCheck 33308 270 269 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33309 : joinCheck 33309 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33310 : joinCheck 33310 271 270 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33311 : joinCheck 33311 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33312 : joinCheck 33312 111 110 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33313 : joinCheck 33313 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33314 : joinCheck 33314 51772 51771 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33315 : joinCheck 33315 16 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33316 : joinCheck 33316 51767 51766 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33317 : joinCheck 33317 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33318 : joinCheck 33318 51768 51767 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33319 : joinCheck 33319 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33320 : joinCheck 33320 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33321 : joinCheck 33321 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33322 : joinCheck 33322 1120 1119 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33323 : joinCheck 33323 1119 1120 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33324 : joinCheck 33324 1121 1120 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33325 : joinCheck 33325 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33326 : joinCheck 33326 1122 1121 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33327 : joinCheck 33327 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33328 : joinCheck 33328 1123 1122 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33329 : joinCheck 33329 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33330 : joinCheck 33330 191 190 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33331 : joinCheck 33331 190 191 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33332 : joinCheck 33332 192 191 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33333 : joinCheck 33333 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33334 : joinCheck 33334 156 155 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33335 : joinCheck 33335 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33336 : joinCheck 33336 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33337 : joinCheck 33337 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33338 : joinCheck 33338 157 156 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33339 : joinCheck 33339 124 125 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33340 : joinCheck 33340 126 125 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33341 : joinCheck 33341 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33342 : joinCheck 33342 127 126 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33343 : joinCheck 33343 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33344 : joinCheck 33344 190 189 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33345 : joinCheck 33345 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33346 : joinCheck 33346 1372 1371 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33347 : joinCheck 33347 1371 1372 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33348 : joinCheck 33348 783 782 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33349 : joinCheck 33349 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33350 : joinCheck 33350 1367 1366 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33351 : joinCheck 33351 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33352 : joinCheck 33352 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33353 : joinCheck 33353 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33354 : joinCheck 33354 1369 1368 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33355 : joinCheck 33355 1368 1369 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33356 : joinCheck 33356 51770 51769 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33357 : joinCheck 33357 6 7 = true := rfl

def join_state_33358 : Nat := 0x14b68aa63e9ab31d020c61eea062aacc4ac6ca03990268e153f4f5b8090b80298a50677d4ce2a4ae3914201f37ef40c6f148e318aaf087d84b976d7863d44104b601b9796f30bca529fe80edfff57d120da775ad8b09599c215ad9051103879251efb4e019444352f8c01df4f8fac3a4f434a4267f4659892aaef70b176ecde25e902a19b85e2d7259b6e731466450e16d48f9b113df7f00c997d4f2e77ffd040ed0a6ad9af4d258387b85e3cf7c301856b9d504c9338894cb8d5c09a2c2ca47d73d10a3e5d57486b3530d693629c8d25b3d6b81f5c79c326fb2b4cd58f69413901876c90d51ec5da03a72634ffda35d100da9f6ce3db09ceb97a3c350da7e932304766293abbbc6cf616487484edf254dc01e8dc355d8e27d2f2a8649b93fe18f244e05f84736f69acda44924df5611b5b6eb599e002b197f932d2d543116abbe457be104a2141c2bbe86a1b96d37f36f38b5d378a13543f79200edc011dc32cb6111e091675f26ce0ea8684048b0305cba27048851135969019f6bca9a7b56d5608f45f7e8f035319a7b0b81e77729f3ca2b40b84395e1feee38e2580206f30ab0d25212d3e0daab9c8cbbb84000af7b344aef3e5f63e4116fdfa7cf8ab37742c29c55117835cf3c7059e390e9ccf85ad17268d362d99147388654043a3db9e047be12c9d56d854c4d64e4398f82145c2203696a7bb209d990c9704c5927cf5c443f53e171b42c26390b78c29716ef2e6bdf5c24dbe38ff7dd8297818b3698cd3315cd006c5309d45ab39ff02a86713271144fad0a7ea36e9d693c09d025565b0d327c935b6ef587e5850a654f9e4ef748a438157faca7eec4c33b146f1832545f4bccead1656e207846441066454cfbcafa6ea291c1a2bf291dfa6032e5e9e0e06a7abd91bf3c79ac6315930f3cf5fbf206ba871d0d1eb6a17e497ebff1853febc64cf70e681d991cb40535a9f15d4de729f538d7d8ac850bd9d9f04daf761dc29676f0c694bb3f25129eea38e1b99f29608bd4790df04e9c548c3df7a0171b7c0a93b1e6c865700c96e5ad623997841663949ff85b17f1ab4e76f7cf160b1dcc9e0a5b3c3a8c5185ef56883c875a5aaec6df1fedbb868dd5d073d0354662601668c2da42053b0221ccee5b278d438a19c8cff3a796c079a0e99797b0b19df493ebaa22b5ba6734d124fce5333460dea9074a3c189b6233e45a7212271ea8106b4a74fcdcbe3db9adfb3b11eec9dde38b9faca3c9c16e56812fb143efcccc5ae140b9d8856be19d5e5fadaebe048a179fcdeda336c4c095d02b492900a0fcf00777d7887a8f3547da50367afed428094b14b0529ff8c04d8f1eca7cb09b1f85d90ac35c9b4893db5d58be511e0fcfa5c84e854d8d40363c4e56c594dd91fcff26cd5ba082073ec8c06df8822c2c02119fb0bdb5081534fdcc45fff6e32e7768e0cce0f17236c38f7a1b0440149e19239f0bbcbfdca5e74bda2f89bb125a813c4b8cf16f267901fa93b244e48d2e0131d0d81a9c16db77ea82a6cdcdcad1599ffc49dae15a7856fbf3cd4d23101f72ad4cc5b7302e88868960c13f042f0c48448ed36824fa611f72849dc94f869c5a0bf2f28df79215b73d4ff6ab81adfd0e9e6e12e6874b27e3741feb6bb3e7c4e8bb564f886d8868fbc58f5b7b53f23a6d344375f158e420b1e4cae7370a18c13a9788947dc55a0704c69fe593a49ea7971612aa9b514ab33284f1532448b8202d8d6df4f3b78336c69ec9ed9700812d069cca6ba18e8df004a4714704dd660548dfa9f04105d3138ac5a6f80bcd3040022f86dbd505909bc1098a9abd429334f42fb8a546ffb243f1f73cef2eb6d5e7576245de69d9480c896989a755ba1f2210adf6dc384cd198a6cf43fa3c80a57425598d894f0e59f46f5cbaaef287ad7536b90fe5c25fcedc0c2fe03c93f13c338889e609ad8e9c4e92cbe85525f819a409803f011a56f728a8f3cf6245039fd11138b9ee8ae550c2cf8f40f49d71b10935bb4cdef878f09a08c6ee722e2c0fc1cd5dd39ef0e983266f0679fa1421f88e7d22e62346837adf9601102e3375736870847fb25a94f4bc6a75b281ad3ec04861eee8489347d010ce392b42724f511b10c2dc3f4b5ac03fcdbc91defa123d4378bf69abfefafd1200aca749246abbdcf4137fa14ae3bca99e4e0d1ba281cdea341f6724020dc41d9b91659ab7b8387abdc22011e3947add43358096e41f7b145931a6abbb2bad1550f81d73005460390a44c678fc7e0afebb04f4cd18654e47314f781dd7f40d6eb01242bd5ae422c9731d946610b8e3f9231c48190fe3d2f68e4c5efe2176b71b6b7a264ebab458fb61629e449ac5077e3cee50a75aeb483d7a4e15ac7dc64268377c9ea8584ce3e99227cb82166b679951f2d02deb70f25fbdfb6e720f59dd3d78f5fd40c4b9c688b2faa87d631438ffeeeed07a8aa6f72aa3a93709ebdf58463bf727e73fe0e2481b8d8117c03f2f6dd35774c50f1ca0d89cc358c6463fc5ce0ef39d7a313e276c4ef07a1eeb49522b8bea92e52e16488c4543783ee26ae6a01f8b1d83f1202be76159834d52467d0c89c275151b3c76d4c7f9d35a9f0434fb1c745be2c466e779af5d978c65e04d88d39c4fc1772602c7cf96eeda13a857007de9c60d92d0ac810508a29332a355ab9bbb89b0a1822f62c6006682677ca9076c7add24710e130cc2fb72e51357850a0859f0d1a2f0ae1db32da26e8c583f70e60d849e624643a9454db668c1e953709775dfe033dd4088d0d33d3141670db585e56c84d08b93e3027292048bda5db2ff9de773ee

set_option maxRecDepth 50000 in
lemma join_left_33358 : endpointCheck 33358 51771 127862 join_state_33358 = true := rfl

set_option maxRecDepth 50000 in
lemma join_right_33358 : endpointCheck 33359 51770 127863 join_state_33358 = true := rfl

lemma join_33358 : joinCheck 33358 51771 51770 = true :=
  joined_evaluations (n := 33358) (k := 51771) (l := 51770) (a := 127862)
    join_left_33358 join_right_33358 (by decide)

set_option maxRecDepth 50000 in
lemma join_33359 : joinCheck 33359 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33360 : joinCheck 33360 1371 1370 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33361 : joinCheck 33361 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33362 : joinCheck 33362 51772 51771 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33363 : joinCheck 33363 51771 51772 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33364 : joinCheck 33364 1372 1371 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33365 : joinCheck 33365 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33366 : joinCheck 33366 1367 1366 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33367 : joinCheck 33367 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33368 : joinCheck 33368 1368 1367 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33369 : joinCheck 33369 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33370 : joinCheck 33370 1369 1368 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33371 : joinCheck 33371 48 49 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33372 : joinCheck 33372 108 107 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33373 : joinCheck 33373 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33374 : joinCheck 33374 34 33 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33375 : joinCheck 33375 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33376 : joinCheck 33376 1371 1370 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33377 : joinCheck 33377 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33378 : joinCheck 33378 23 22 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33379 : joinCheck 33379 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33380 : joinCheck 33380 45 44 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33381 : joinCheck 33381 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33382 : joinCheck 33382 56 55 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33383 : joinCheck 33383 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33384 : joinCheck 33384 1368 1367 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33385 : joinCheck 33385 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33386 : joinCheck 33386 1369 1368 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33387 : joinCheck 33387 33 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33388 : joinCheck 33388 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33389 : joinCheck 33389 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33390 : joinCheck 33390 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33391 : joinCheck 33391 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33392 : joinCheck 33392 51771 51770 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33393 : joinCheck 33393 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33394 : joinCheck 33394 319 318 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33395 : joinCheck 33395 51771 51772 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33396 : joinCheck 33396 51767 51766 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33397 : joinCheck 33397 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33398 : joinCheck 33398 2662 2661 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33399 : joinCheck 33399 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33400 : joinCheck 33400 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33401 : joinCheck 33401 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33402 : joinCheck 33402 41 40 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33403 : joinCheck 33403 315 316 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33404 : joinCheck 33404 2659 2658 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33405 : joinCheck 33405 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33406 : joinCheck 33406 45 44 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33407 : joinCheck 33407 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33408 : joinCheck 33408 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33409 : joinCheck 33409 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33410 : joinCheck 33410 76 75 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33411 : joinCheck 33411 28 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33412 : joinCheck 33412 202 201 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33413 : joinCheck 33413 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33414 : joinCheck 33414 2662 2661 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33415 : joinCheck 33415 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33416 : joinCheck 33416 27 26 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33417 : joinCheck 33417 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33418 : joinCheck 33418 2658 2657 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33419 : joinCheck 33419 2657 2658 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33420 : joinCheck 33420 2659 2658 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33421 : joinCheck 33421 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33422 : joinCheck 33422 8143 8142 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33423 : joinCheck 33423 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33424 : joinCheck 33424 8144 8143 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33425 : joinCheck 33425 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33426 : joinCheck 33426 8144 8143 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33427 : joinCheck 33427 145 146 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33428 : joinCheck 33428 505 504 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33429 : joinCheck 33429 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33430 : joinCheck 33430 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33431 : joinCheck 33431 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33432 : joinCheck 33432 63 62 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33433 : joinCheck 33433 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33434 : joinCheck 33434 8146 8145 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33435 : joinCheck 33435 8145 8146 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33436 : joinCheck 33436 8142 8141 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33437 : joinCheck 33437 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33438 : joinCheck 33438 8143 8142 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33439 : joinCheck 33439 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33440 : joinCheck 33440 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33441 : joinCheck 33441 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33442 : joinCheck 33442 8144 8143 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33443 : joinCheck 33443 12 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33444 : joinCheck 33444 69 68 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33445 : joinCheck 33445 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33446 : joinCheck 33446 8145 8144 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33447 : joinCheck 33447 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33448 : joinCheck 33448 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33449 : joinCheck 33449 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33450 : joinCheck 33450 859 858 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33451 : joinCheck 33451 858 859 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33452 : joinCheck 33452 52 51 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33453 : joinCheck 33453 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33454 : joinCheck 33454 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33455 : joinCheck 33455 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33456 : joinCheck 33456 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33457 : joinCheck 33457 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33458 : joinCheck 33458 857 856 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33459 : joinCheck 33459 856 857 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33460 : joinCheck 33460 857 856 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33461 : joinCheck 33461 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33462 : joinCheck 33462 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33463 : joinCheck 33463 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33464 : joinCheck 33464 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33465 : joinCheck 33465 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33466 : joinCheck 33466 240 239 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33467 : joinCheck 33467 22 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33468 : joinCheck 33468 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33469 : joinCheck 33469 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33470 : joinCheck 33470 445 444 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33471 : joinCheck 33471 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33472 : joinCheck 33472 55 54 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33473 : joinCheck 33473 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33474 : joinCheck 33474 67 66 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33475 : joinCheck 33475 66 67 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33476 : joinCheck 33476 169 168 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33477 : joinCheck 33477 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33478 : joinCheck 33478 51768 51767 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33479 : joinCheck 33479 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33480 : joinCheck 33480 51769 51768 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33481 : joinCheck 33481 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33482 : joinCheck 33482 218 217 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33483 : joinCheck 33483 217 218 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33484 : joinCheck 33484 29 28 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33485 : joinCheck 33485 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33486 : joinCheck 33486 51 50 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33487 : joinCheck 33487 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33488 : joinCheck 33488 84 83 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33489 : joinCheck 33489 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33490 : joinCheck 33490 140 139 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33491 : joinCheck 33491 139 140 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33492 : joinCheck 33492 803 802 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33493 : joinCheck 33493 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33494 : joinCheck 33494 804 803 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33495 : joinCheck 33495 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33496 : joinCheck 33496 804 803 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33497 : joinCheck 33497 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33498 : joinCheck 33498 51770 51769 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33499 : joinCheck 33499 696 697 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33500 : joinCheck 33500 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33501 : joinCheck 33501 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33502 : joinCheck 33502 51771 51770 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33503 : joinCheck 33503 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33504 : joinCheck 33504 51771 51770 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33505 : joinCheck 33505 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33506 : joinCheck 33506 51772 51771 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33507 : joinCheck 33507 45 46 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33508 : joinCheck 33508 47 46 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33509 : joinCheck 33509 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33510 : joinCheck 33510 51768 51767 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33511 : joinCheck 33511 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33512 : joinCheck 33512 83 82 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33513 : joinCheck 33513 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33514 : joinCheck 33514 754 753 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33515 : joinCheck 33515 753 754 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33516 : joinCheck 33516 755 754 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33517 : joinCheck 33517 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33518 : joinCheck 33518 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33519 : joinCheck 33519 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33520 : joinCheck 33520 97 96 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33521 : joinCheck 33521 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33522 : joinCheck 33522 169 168 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33523 : joinCheck 33523 168 169 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33524 : joinCheck 33524 790 789 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33525 : joinCheck 33525 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33526 : joinCheck 33526 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33527 : joinCheck 33527 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33528 : joinCheck 33528 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33529 : joinCheck 33529 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33530 : joinCheck 33530 49 48 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33531 : joinCheck 33531 38 39 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33532 : joinCheck 33532 40 39 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33533 : joinCheck 33533 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33534 : joinCheck 33534 36 35 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33535 : joinCheck 33535 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33536 : joinCheck 33536 789 788 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33537 : joinCheck 33537 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33538 : joinCheck 33538 54 53 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33539 : joinCheck 33539 53 54 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33540 : joinCheck 33540 1522 1521 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33541 : joinCheck 33541 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33542 : joinCheck 33542 57 56 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33543 : joinCheck 33543 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33544 : joinCheck 33544 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33545 : joinCheck 33545 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33546 : joinCheck 33546 1518 1517 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33547 : joinCheck 33547 1517 1518 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33548 : joinCheck 33548 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33549 : joinCheck 33549 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33550 : joinCheck 33550 73 72 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33551 : joinCheck 33551 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33552 : joinCheck 33552 73 72 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33553 : joinCheck 33553 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33554 : joinCheck 33554 1521 1520 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33555 : joinCheck 33555 1520 1521 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33556 : joinCheck 33556 1522 1521 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33557 : joinCheck 33557 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33558 : joinCheck 33558 758 757 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33559 : joinCheck 33559 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33560 : joinCheck 33560 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33561 : joinCheck 33561 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33562 : joinCheck 33562 64 63 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33563 : joinCheck 33563 753 754 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33564 : joinCheck 33564 1519 1518 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33565 : joinCheck 33565 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33566 : joinCheck 33566 64 63 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33567 : joinCheck 33567 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33568 : joinCheck 33568 1521 1520 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33569 : joinCheck 33569 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33570 : joinCheck 33570 73 72 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33571 : joinCheck 33571 2575 2576 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33572 : joinCheck 33572 2577 2576 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33573 : joinCheck 33573 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33574 : joinCheck 33574 25 24 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33575 : joinCheck 33575 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33576 : joinCheck 33576 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33577 : joinCheck 33577 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33578 : joinCheck 33578 17575 17574 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33579 : joinCheck 33579 17574 17575 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33580 : joinCheck 33580 2580 2579 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33581 : joinCheck 33581 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33582 : joinCheck 33582 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33583 : joinCheck 33583 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33584 : joinCheck 33584 2575 2574 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33585 : joinCheck 33585 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33586 : joinCheck 33586 2576 2575 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33587 : joinCheck 33587 2575 2576 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33588 : joinCheck 33588 17578 17577 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33589 : joinCheck 33589 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33590 : joinCheck 33590 17579 17578 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33591 : joinCheck 33591 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33592 : joinCheck 33592 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33593 : joinCheck 33593 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33594 : joinCheck 33594 83 82 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33595 : joinCheck 33595 82 83 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33596 : joinCheck 33596 83 82 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33597 : joinCheck 33597 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33598 : joinCheck 33598 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33599 : joinCheck 33599 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33600 : joinCheck 33600 17577 17576 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33601 : joinCheck 33601 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33602 : joinCheck 33602 299 298 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33603 : joinCheck 33603 17576 17577 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33604 : joinCheck 33604 17578 17577 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33605 : joinCheck 33605 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33606 : joinCheck 33606 294 293 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33607 : joinCheck 33607 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33608 : joinCheck 33608 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33609 : joinCheck 33609 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33610 : joinCheck 33610 296 295 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33611 : joinCheck 33611 295 296 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33612 : joinCheck 33612 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33613 : joinCheck 33613 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33614 : joinCheck 33614 297 296 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33615 : joinCheck 33615 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33616 : joinCheck 33616 105 104 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33617 : joinCheck 33617 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33618 : joinCheck 33618 17577 17576 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33619 : joinCheck 33619 17576 17577 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33620 : joinCheck 33620 9881 9880 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33621 : joinCheck 33621 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33622 : joinCheck 33622 9882 9881 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33623 : joinCheck 33623 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33624 : joinCheck 33624 17574 17573 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33625 : joinCheck 33625 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33626 : joinCheck 33626 17575 17574 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33627 : joinCheck 33627 9883 9884 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33628 : joinCheck 33628 9879 9878 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33629 : joinCheck 33629 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33630 : joinCheck 33630 9880 9879 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33631 : joinCheck 33631 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33632 : joinCheck 33632 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33633 : joinCheck 33633 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33634 : joinCheck 33634 108 107 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33635 : joinCheck 33635 107 108 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33636 : joinCheck 33636 108 107 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33637 : joinCheck 33637 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33638 : joinCheck 33638 9882 9881 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33639 : joinCheck 33639 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33640 : joinCheck 33640 29 28 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33641 : joinCheck 33641 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33642 : joinCheck 33642 204 203 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33643 : joinCheck 33643 203 204 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33644 : joinCheck 33644 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33645 : joinCheck 33645 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33646 : joinCheck 33646 206 205 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33647 : joinCheck 33647 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33648 : joinCheck 33648 517 516 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33649 : joinCheck 33649 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33650 : joinCheck 33650 159 158 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33651 : joinCheck 33651 517 518 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33652 : joinCheck 33652 518 517 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33653 : joinCheck 33653 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33654 : joinCheck 33654 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33655 : joinCheck 33655 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33656 : joinCheck 33656 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33657 : joinCheck 33657 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33658 : joinCheck 33658 423 422 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33659 : joinCheck 33659 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33660 : joinCheck 33660 125 124 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33661 : joinCheck 33661 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33662 : joinCheck 33662 121 120 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33663 : joinCheck 33663 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33664 : joinCheck 33664 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33665 : joinCheck 33665 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33666 : joinCheck 33666 421 420 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33667 : joinCheck 33667 44 45 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33668 : joinCheck 33668 46 45 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33669 : joinCheck 33669 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33670 : joinCheck 33670 44130 44129 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33671 : joinCheck 33671 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33672 : joinCheck 33672 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33673 : joinCheck 33673 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33674 : joinCheck 33674 44131 44130 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33675 : joinCheck 33675 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33676 : joinCheck 33676 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33677 : joinCheck 33677 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33678 : joinCheck 33678 987 986 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33679 : joinCheck 33679 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33680 : joinCheck 33680 39 38 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33681 : joinCheck 33681 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33682 : joinCheck 33682 44133 44132 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33683 : joinCheck 33683 44132 44133 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33684 : joinCheck 33684 154 153 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33685 : joinCheck 33685 6 7 = true := rfl

def join_state_33686 : Nat := 0x12109bd1a9bb4ef77cbdab7cd918f9f1d5376934a2a0e3b37a116f7b8f5d14872cf8ae8dfb9c726cc9024afa3c1b8c6f6c83fc2c02dcbc85e6b4d6ec84cf1df6d013ee2aa8ce35c4cf95739cb43227cd9dd05069a0d904b2ba7ad31fe6151a773751083daf9bb399ee9521b099331257c9138f113d0d5174e30216b078565ff5d72dd60d21f19f31397fdf16a488fe5b8f460ac367faa773fd27b682da47f36233df458416c85e8c10f0c05e2ab552340614ed95a611986b20790c8f030ef6ebd17b698fc87b8a22c98e8ec72b948f5eea033c3cab7d87b97f04c3b9dd806ab757bf8438ac9590874a8c6403f3e7e1354a307f39a3cb23941e3f48558e7ed8edc94cb4075c6aa8da04c1a94b14ff1b5b7175c6206fff024c80d89ad59c5b90bd44e4b5b9cc908ac68745d1312ed1857efd8c0d68c68535ccdff50100c5c133347f0a9b6e092de6449aad4417c7a6f48558f1f9466dc92c2cda4d0acf6f24286ed1ffed4bf439476a6d8a67b2e6eeaf12223f62a329b949cbfbc314c20ccb1ab5f424942609e2b929e4bbc7402c3f5d08dd2591e02c20b9af896d61527281f304726f285277eedc97865cc77fcb8c17922f2550dd244568bcec6f7695f2fb258b1eb4dd2ae7e2fac9ee4a0c6bb95e98c26109f0a81929a4d20614c4c18c831053e528c8fd9d09697dd4f032cf0929616116a6b0d7eadf46b515764a6e4541c0fa453d5cef3381ef71c1d01a8df0a42b7ab0e1fcc2ad2783d09c3cf81e12ab2a189033638565d633b087f499d30468a6d4380ffeaf38df40a2308b48b5ae481e3e7b338e492cacfadeb506efc8dff27932f9b7d51c07f4368717e60cbc610397ad175d297ac33640ce76d0333deb5665f05efdcb74b71cae2f10404f9ae332d6235fe738d235a0fd068b68a9362bf343543076ed1aefed63686fde8181aebd250ba8ef8d77044f036ffa6a9fbbab3e7679ada6e5c5f87211753889535a248844a1933884ae41c7c67bb70426ce973b9602e473c0ace8f58c9ea315995b13625982ac95521a6e491928489170e0ed61c107122ee3d7989156c03e8528e8b794b11a7019541857505129d37110103e44eeeedaaaab393a5795edb8b3a7da5f34f97a2a2c7688150b9a315a1dda97d634af4d012a61613569ee95341fcef7984d04b22c13ecacba702b6b0def46fba53e8244a783a9066173cd734d751c251182845bdb8d1a32e781b91c4fe9c35b4042dfa9f096bec4b61606817f5164c037116e6845560ffa3f8bbada2457324618fbe38addd952900166b0bf09bc66e280a42e22b7a68d995e8064daca32ba9ce3b9eaa7e3509b3766528641fba21e7ccd9ce9011d2e350a0312a6936e4932e5b13cbdc5c61979482c715cb2c944a39d54da83e631720753afa68f64b558dec9cae1136274ad4574990f2baf717a7257a52f8537fa2aab4790141684655101de59368090862cc84505b3386738ccc2b4c6c4ffe14c5344f50819862d90e7934429e350dadc693718497e099ea2bb2430d5ca571d0403c66cb4427310a8b9a6512741fb417f4873c7a9c257a48c76e58ddeb6de1425e89daf059237fe41b222bcf2c6c824d91e3502e0f17f7dbbf88b922ff5304f6bd99db22caf28a732261a5228c1a3a855ccf982acc95013341b11c7628563ac6fe6f1a18131c92ff8a4f2c5bf74867c5c97f826addb440d725e9ba2e5f627e16ad4d72ed6cb8d85e1a023202bb17bf9c2d9e3ea07067bf84be542f7ae71a9e8165be74a9b4028a6bfc5127d9dc124ae2f40e79301b9e4b68758937cc633d7307440bf9fc1c9335d56564e2fba39667406fc558e6cf3bd8f0cd7a2b81e5b56ebdfa2013acf21dfa5881545e7a38e44bd4d6222fd47faafa2cbb073af6275146bfa7a48415475effb1c604545f9a896b31dd8f7182fc52101bb83784c1a0024a8e687eaa828ce496efac3a9ec2ab8a8f72f43c96d901acdcfe4142b3b5e7c6e854dc51fddab0397786d413569e74a7675a43252e1d58005f672174da2b9bfeaaef229a59bd14b6edef04cc8f1e18b321ffc496a2e346e6ed5db0ac4bd78a36ed00af8bc564828907a6ded2daa8580acacca1812f5886a84143ba64ac932be7d6b803d8de3e8fd2045c5a9ab2e1bcd9fecf4a4b5ba712dbd9928f264a5538d2dabae2522f0e81ac30198fab62272d3b2be3f9316fc2e5aa22e5b11f38af694079c904940d31aec24062179c1d69bb675df525ee5afb51023a49451aafa6a3aed5d1271c824d5b5137190233ac6e9e786a83518933de8583d9738ebdb102e70073e8c5beed04dc458de301158600d6de9feef3064fce6e309604ac7d81078d683db7eae8fbd7d8385c9e67fd81ce4383168993ce0eeb909f84b72cecdfbded3d623781d61d26007e1733c5554ad8d6602709fcd67294df16bea30a3d13647dcd58b25c3f571aebcc243a832fbab30a9d67b5773f579026574c194cb104fa4598cc062c7d09b4a241d5c009f34b68805093a100056b7632e4894bbf9864182c437fe9558c11ca87b87f1fe8b702a1fd2a4217bb49c9fef8899c976f8a3c361a08d04b844b861281c0f73455b6c7297d8ac0fd9282e93213a6e359d49d67d4b08b197c07ea785f3d630e29e4c6ec4d722eb696fe9b2632dd21de03c0c99bb12b98a16077453a69fa2a263c22c662b008c5f8f83b234b5f3652de5a6f3be568b37697c53220de5f6dcb152fa94e5737801a0c9357112f66f921861cbe8bf7dc643d509a15bd2b818b85d0b050bef27ba63a96813241a69b2978ea08109493821b4c3a451730daad403baec0c4ef3de64bf3461d2e70ad4ef72fa187d1de2ba1b2ef15cffe02d51d025a295539b6fa9965661fbb9a6615bcbf1b9f49be865c522832d938f0e95d85c7a64029f82b662d4ad2859298bc05450cdafe4a662d9a85d03b8d38a8e0040265ba2e55de7da226e264dfecfe1bf445daab3c8b3edc397aca00d150479ed75287a2aafc4b8f055736f7e6d6743ac115e51cf19aa026e07d7bda13b3fc65dc7ebb58dc682d784c85531c5adb5e8f2917e916d99ce24bcd252f28c106aef6ff6a932587fe91fca78715c5fe317b40c7b4c7

set_option maxRecDepth 50000 in
lemma join_left_33686 : endpointCheck 33686 44130 116745 join_state_33686 = true := rfl

set_option maxRecDepth 50000 in
lemma join_right_33686 : endpointCheck 33687 44129 116746 join_state_33686 = true := rfl

lemma join_33686 : joinCheck 33686 44130 44129 = true :=
  joined_evaluations (n := 33686) (k := 44130) (l := 44129) (a := 116745)
    join_left_33686 join_right_33686 (by decide)

set_option maxRecDepth 50000 in
lemma join_33687 : joinCheck 33687 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33688 : joinCheck 33688 101 100 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33689 : joinCheck 33689 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33690 : joinCheck 33690 101 100 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33691 : joinCheck 33691 617 618 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33692 : joinCheck 33692 618 617 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33693 : joinCheck 33693 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33694 : joinCheck 33694 339 338 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33695 : joinCheck 33695 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33696 : joinCheck 33696 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33697 : joinCheck 33697 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33698 : joinCheck 33698 341 340 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33699 : joinCheck 33699 51 52 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33700 : joinCheck 33700 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33701 : joinCheck 33701 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33702 : joinCheck 33702 41 40 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33703 : joinCheck 33703 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33704 : joinCheck 33704 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33705 : joinCheck 33705 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33706 : joinCheck 33706 343 342 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33707 : joinCheck 33707 342 343 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33708 : joinCheck 33708 338 337 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33709 : joinCheck 33709 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33710 : joinCheck 33710 272 271 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33711 : joinCheck 33711 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33712 : joinCheck 33712 268 267 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33713 : joinCheck 33713 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33714 : joinCheck 33714 1740 1739 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33715 : joinCheck 33715 1739 1740 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33716 : joinCheck 33716 1741 1740 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33717 : joinCheck 33717 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33718 : joinCheck 33718 29 28 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33719 : joinCheck 33719 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33720 : joinCheck 33720 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33721 : joinCheck 33721 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33722 : joinCheck 33722 2211 2210 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33723 : joinCheck 33723 2210 2211 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33724 : joinCheck 33724 2212 2211 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33725 : joinCheck 33725 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33726 : joinCheck 33726 43 42 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33727 : joinCheck 33727 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33728 : joinCheck 33728 2208 2207 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33729 : joinCheck 33729 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33730 : joinCheck 33730 2208 2207 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33731 : joinCheck 33731 2207 2208 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33732 : joinCheck 33732 1741 1740 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33733 : joinCheck 33733 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33734 : joinCheck 33734 40 39 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33735 : joinCheck 33735 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33736 : joinCheck 33736 41 40 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33737 : joinCheck 33737 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33738 : joinCheck 33738 1217 1216 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33739 : joinCheck 33739 1216 1217 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33740 : joinCheck 33740 25 24 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33741 : joinCheck 33741 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33742 : joinCheck 33742 1213 1212 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33743 : joinCheck 33743 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33744 : joinCheck 33744 813 812 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33745 : joinCheck 33745 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33746 : joinCheck 33746 2208 2207 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33747 : joinCheck 33747 2207 2208 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33748 : joinCheck 33748 815 814 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33749 : joinCheck 33749 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33750 : joinCheck 33750 22 21 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33751 : joinCheck 33751 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33752 : joinCheck 33752 2210 2209 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33753 : joinCheck 33753 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33754 : joinCheck 33754 2211 2210 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33755 : joinCheck 33755 2210 2211 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33756 : joinCheck 33756 2212 2211 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33757 : joinCheck 33757 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33758 : joinCheck 33758 2207 2206 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33759 : joinCheck 33759 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33760 : joinCheck 33760 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33761 : joinCheck 33761 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33762 : joinCheck 33762 2208 2207 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33763 : joinCheck 33763 2207 2208 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33764 : joinCheck 33764 26 25 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33765 : joinCheck 33765 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33766 : joinCheck 33766 2209 2208 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33767 : joinCheck 33767 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33768 : joinCheck 33768 49 48 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33769 : joinCheck 33769 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33770 : joinCheck 33770 279 278 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33771 : joinCheck 33771 44376 44377 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33772 : joinCheck 33772 44377 44376 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33773 : joinCheck 33773 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33774 : joinCheck 33774 76 75 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33775 : joinCheck 33775 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33776 : joinCheck 33776 280 279 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33777 : joinCheck 33777 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33778 : joinCheck 33778 281 280 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33779 : joinCheck 33779 280 281 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33780 : joinCheck 33780 282 281 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33781 : joinCheck 33781 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33782 : joinCheck 33782 750 749 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33783 : joinCheck 33783 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33784 : joinCheck 33784 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33785 : joinCheck 33785 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33786 : joinCheck 33786 220 219 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33787 : joinCheck 33787 44376 44377 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33788 : joinCheck 33788 44377 44376 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33789 : joinCheck 33789 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33790 : joinCheck 33790 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33791 : joinCheck 33791 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33792 : joinCheck 33792 117 116 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33793 : joinCheck 33793 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33794 : joinCheck 33794 44379 44378 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33795 : joinCheck 33795 44378 44379 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33796 : joinCheck 33796 44379 44378 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33797 : joinCheck 33797 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33798 : joinCheck 33798 123 122 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33799 : joinCheck 33799 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33800 : joinCheck 33800 44376 44375 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33801 : joinCheck 33801 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33802 : joinCheck 33802 44377 44376 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33803 : joinCheck 33803 281 282 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33804 : joinCheck 33804 283 282 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33805 : joinCheck 33805 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33806 : joinCheck 33806 283 282 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33807 : joinCheck 33807 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33808 : joinCheck 33808 284 283 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33809 : joinCheck 33809 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33810 : joinCheck 33810 2404 2403 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33811 : joinCheck 33811 2403 2404 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33812 : joinCheck 33812 280 279 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33813 : joinCheck 33813 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33814 : joinCheck 33814 2405 2404 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33815 : joinCheck 33815 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33816 : joinCheck 33816 79 78 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33817 : joinCheck 33817 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33818 : joinCheck 33818 147 146 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33819 : joinCheck 33819 33 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33820 : joinCheck 33820 2563 2562 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33821 : joinCheck 33821 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33822 : joinCheck 33822 27 26 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33823 : joinCheck 33823 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33824 : joinCheck 33824 2557 2556 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33825 : joinCheck 33825 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33826 : joinCheck 33826 815 814 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33827 : joinCheck 33827 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33828 : joinCheck 33828 816 815 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33829 : joinCheck 33829 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33830 : joinCheck 33830 47 46 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33831 : joinCheck 33831 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33832 : joinCheck 33832 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33833 : joinCheck 33833 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33834 : joinCheck 33834 2562 2561 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33835 : joinCheck 33835 2561 2562 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33836 : joinCheck 33836 44377 44376 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33837 : joinCheck 33837 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33838 : joinCheck 33838 44378 44377 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33839 : joinCheck 33839 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33840 : joinCheck 33840 44378 44377 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33841 : joinCheck 33841 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33842 : joinCheck 33842 44379 44378 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33843 : joinCheck 33843 44378 44379 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33844 : joinCheck 33844 44 43 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33845 : joinCheck 33845 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33846 : joinCheck 33846 44380 44379 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33847 : joinCheck 33847 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33848 : joinCheck 33848 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33849 : joinCheck 33849 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33850 : joinCheck 33850 51 50 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33851 : joinCheck 33851 44376 44377 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33852 : joinCheck 33852 44377 44376 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33853 : joinCheck 33853 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33854 : joinCheck 33854 58 57 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33855 : joinCheck 33855 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33856 : joinCheck 33856 488 487 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33857 : joinCheck 33857 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33858 : joinCheck 33858 488 487 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33859 : joinCheck 33859 487 488 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33860 : joinCheck 33860 489 488 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33861 : joinCheck 33861 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33862 : joinCheck 33862 489 488 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33863 : joinCheck 33863 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33864 : joinCheck 33864 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33865 : joinCheck 33865 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33866 : joinCheck 33866 1618 1617 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33867 : joinCheck 33867 1617 1618 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33868 : joinCheck 33868 1619 1618 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33869 : joinCheck 33869 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33870 : joinCheck 33870 23 22 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33871 : joinCheck 33871 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33872 : joinCheck 33872 175 174 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33873 : joinCheck 33873 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33874 : joinCheck 33874 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33875 : joinCheck 33875 29 30 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33876 : joinCheck 33876 1621 1620 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33877 : joinCheck 33877 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33878 : joinCheck 33878 1621 1620 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33879 : joinCheck 33879 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33880 : joinCheck 33880 42 41 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33881 : joinCheck 33881 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33882 : joinCheck 33882 708 707 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33883 : joinCheck 33883 16848 16849 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33884 : joinCheck 33884 16849 16848 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33885 : joinCheck 33885 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33886 : joinCheck 33886 1619 1618 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33887 : joinCheck 33887 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33888 : joinCheck 33888 17 16 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33889 : joinCheck 33889 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33890 : joinCheck 33890 1620 1619 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33891 : joinCheck 33891 21 22 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33892 : joinCheck 33892 29 28 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33893 : joinCheck 33893 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33894 : joinCheck 33894 260 259 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33895 : joinCheck 33895 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33896 : joinCheck 33896 260 259 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33897 : joinCheck 33897 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33898 : joinCheck 33898 16849 16848 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33899 : joinCheck 33899 366 367 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33900 : joinCheck 33900 23 22 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33901 : joinCheck 33901 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33902 : joinCheck 33902 16844 16843 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33903 : joinCheck 33903 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33904 : joinCheck 33904 16845 16844 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33905 : joinCheck 33905 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33906 : joinCheck 33906 1187 1186 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33907 : joinCheck 33907 1186 1187 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33908 : joinCheck 33908 1188 1187 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33909 : joinCheck 33909 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33910 : joinCheck 33910 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33911 : joinCheck 33911 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33912 : joinCheck 33912 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33913 : joinCheck 33913 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33914 : joinCheck 33914 1185 1184 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33915 : joinCheck 33915 16 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33916 : joinCheck 33916 55 54 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33917 : joinCheck 33917 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33918 : joinCheck 33918 61 60 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33919 : joinCheck 33919 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33920 : joinCheck 33920 17 16 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33921 : joinCheck 33921 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33922 : joinCheck 33922 56 55 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33923 : joinCheck 33923 55 56 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33924 : joinCheck 33924 57 56 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33925 : joinCheck 33925 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33926 : joinCheck 33926 1188 1187 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33927 : joinCheck 33927 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33928 : joinCheck 33928 21 20 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33929 : joinCheck 33929 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33930 : joinCheck 33930 309 308 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33931 : joinCheck 33931 308 309 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33932 : joinCheck 33932 8043 8042 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33933 : joinCheck 33933 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33934 : joinCheck 33934 8044 8043 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33935 : joinCheck 33935 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33936 : joinCheck 33936 306 305 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33937 : joinCheck 33937 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33938 : joinCheck 33938 1187 1186 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33939 : joinCheck 33939 1186 1187 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33940 : joinCheck 33940 1188 1187 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33941 : joinCheck 33941 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33942 : joinCheck 33942 129 128 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33943 : joinCheck 33943 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33944 : joinCheck 33944 1184 1183 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33945 : joinCheck 33945 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33946 : joinCheck 33946 8042 8041 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33947 : joinCheck 33947 8041 8042 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33948 : joinCheck 33948 8043 8042 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33949 : joinCheck 33949 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33950 : joinCheck 33950 27 26 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33951 : joinCheck 33951 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33952 : joinCheck 33952 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33953 : joinCheck 33953 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33954 : joinCheck 33954 80 79 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33955 : joinCheck 33955 12 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33956 : joinCheck 33956 574 573 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33957 : joinCheck 33957 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33958 : joinCheck 33958 8041 8040 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33959 : joinCheck 33959 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33960 : joinCheck 33960 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33961 : joinCheck 33961 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33962 : joinCheck 33962 8042 8041 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33963 : joinCheck 33963 910 911 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33964 : joinCheck 33964 8043 8042 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33965 : joinCheck 33965 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33966 : joinCheck 33966 8044 8043 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33967 : joinCheck 33967 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33968 : joinCheck 33968 297 296 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33969 : joinCheck 33969 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33970 : joinCheck 33970 908 907 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33971 : joinCheck 33971 907 908 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33972 : joinCheck 33972 8040 8039 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33973 : joinCheck 33973 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33974 : joinCheck 33974 8041 8040 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33975 : joinCheck 33975 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33976 : joinCheck 33976 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33977 : joinCheck 33977 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33978 : joinCheck 33978 71 70 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33979 : joinCheck 33979 22 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33980 : joinCheck 33980 71 70 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33981 : joinCheck 33981 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33982 : joinCheck 33982 1166 1165 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33983 : joinCheck 33983 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33984 : joinCheck 33984 913 912 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33985 : joinCheck 33985 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33986 : joinCheck 33986 8046 8045 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33987 : joinCheck 33987 8045 8046 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33988 : joinCheck 33988 1168 1167 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33989 : joinCheck 33989 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33990 : joinCheck 33990 8041 8040 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33991 : joinCheck 33991 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33992 : joinCheck 33992 8042 8041 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33993 : joinCheck 33993 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33994 : joinCheck 33994 1170 1169 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33995 : joinCheck 33995 1169 1170 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33996 : joinCheck 33996 799 798 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33997 : joinCheck 33997 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33998 : joinCheck 33998 1166 1165 = true := rfl

set_option maxRecDepth 50000 in
lemma join_33999 : joinCheck 33999 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34000 : joinCheck 34000 18 17 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34001 : joinCheck 34001 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34002 : joinCheck 34002 1167 1166 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34003 : joinCheck 34003 1166 1167 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34004 : joinCheck 34004 93 92 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34005 : joinCheck 34005 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34006 : joinCheck 34006 8041 8040 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34007 : joinCheck 34007 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34008 : joinCheck 34008 8042 8041 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34009 : joinCheck 34009 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34010 : joinCheck 34010 157 156 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34011 : joinCheck 34011 91 92 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34012 : joinCheck 34012 741 740 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34013 : joinCheck 34013 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34014 : joinCheck 34014 742 741 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34015 : joinCheck 34015 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34016 : joinCheck 34016 23 22 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34017 : joinCheck 34017 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34018 : joinCheck 34018 666 665 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34019 : joinCheck 34019 7379 7380 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34020 : joinCheck 34020 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34021 : joinCheck 34021 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34022 : joinCheck 34022 432 431 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34023 : joinCheck 34023 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34024 : joinCheck 34024 7382 7381 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34025 : joinCheck 34025 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34026 : joinCheck 34026 78 77 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34027 : joinCheck 34027 8041 8042 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34028 : joinCheck 34028 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34029 : joinCheck 34029 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34030 : joinCheck 34030 8044 8043 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34031 : joinCheck 34031 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34032 : joinCheck 34032 73 72 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34033 : joinCheck 34033 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34034 : joinCheck 34034 431 430 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34035 : joinCheck 34035 430 431 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34036 : joinCheck 34036 432 431 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34037 : joinCheck 34037 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34038 : joinCheck 34038 307 306 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34039 : joinCheck 34039 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34040 : joinCheck 34040 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34041 : joinCheck 34041 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34042 : joinCheck 34042 8042 8041 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34043 : joinCheck 34043 28 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34044 : joinCheck 34044 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34045 : joinCheck 34045 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34046 : joinCheck 34046 79 78 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34047 : joinCheck 34047 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34048 : joinCheck 34048 8045 8044 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34049 : joinCheck 34049 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34050 : joinCheck 34050 8046 8045 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34051 : joinCheck 34051 8045 8046 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34052 : joinCheck 34052 2917 2916 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34053 : joinCheck 34053 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34054 : joinCheck 34054 2918 2917 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34055 : joinCheck 34055 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34056 : joinCheck 34056 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34057 : joinCheck 34057 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34058 : joinCheck 34058 214 213 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34059 : joinCheck 34059 82 83 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34060 : joinCheck 34060 84 83 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34061 : joinCheck 34061 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34062 : joinCheck 34062 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34063 : joinCheck 34063 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34064 : joinCheck 34064 783 782 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34065 : joinCheck 34065 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34066 : joinCheck 34066 1328 1327 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34067 : joinCheck 34067 1327 1328 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34068 : joinCheck 34068 785 784 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34069 : joinCheck 34069 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34070 : joinCheck 34070 1329 1328 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34071 : joinCheck 34071 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34072 : joinCheck 34072 1329 1328 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34073 : joinCheck 34073 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34074 : joinCheck 34074 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34075 : joinCheck 34075 2918 2919 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34076 : joinCheck 34076 2920 2919 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34077 : joinCheck 34077 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34078 : joinCheck 34078 2914 2913 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34079 : joinCheck 34079 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34080 : joinCheck 34080 2915 2914 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34081 : joinCheck 34081 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34082 : joinCheck 34082 1328 1327 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34083 : joinCheck 34083 18 19 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34084 : joinCheck 34084 20 19 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34085 : joinCheck 34085 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34086 : joinCheck 34086 422 421 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34087 : joinCheck 34087 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34088 : joinCheck 34088 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34089 : joinCheck 34089 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34090 : joinCheck 34090 1330 1329 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34091 : joinCheck 34091 142 143 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34092 : joinCheck 34092 45 44 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34093 : joinCheck 34093 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34094 : joinCheck 34094 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34095 : joinCheck 34095 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34096 : joinCheck 34096 1327 1326 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34097 : joinCheck 34097 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34098 : joinCheck 34098 145 144 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34099 : joinCheck 34099 50 51 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34100 : joinCheck 34100 145 144 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34101 : joinCheck 34101 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34102 : joinCheck 34102 146 145 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34103 : joinCheck 34103 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34104 : joinCheck 34104 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34105 : joinCheck 34105 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34106 : joinCheck 34106 727 726 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34107 : joinCheck 34107 726 727 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34108 : joinCheck 34108 728 727 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34109 : joinCheck 34109 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34110 : joinCheck 34110 2914 2913 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34111 : joinCheck 34111 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34112 : joinCheck 34112 30 29 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34113 : joinCheck 34113 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34114 : joinCheck 34114 2916 2915 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34115 : joinCheck 34115 2915 2916 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34116 : joinCheck 34116 1121 1120 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34117 : joinCheck 34117 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34118 : joinCheck 34118 38 37 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34119 : joinCheck 34119 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34120 : joinCheck 34120 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34121 : joinCheck 34121 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34122 : joinCheck 34122 2919 2918 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34123 : joinCheck 34123 48 49 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34124 : joinCheck 34124 2920 2919 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34125 : joinCheck 34125 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34126 : joinCheck 34126 2914 2913 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34127 : joinCheck 34127 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34128 : joinCheck 34128 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34129 : joinCheck 34129 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34130 : joinCheck 34130 730 729 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34131 : joinCheck 34131 729 730 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34132 : joinCheck 34132 2917 2916 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34133 : joinCheck 34133 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34134 : joinCheck 34134 2918 2917 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34135 : joinCheck 34135 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34136 : joinCheck 34136 726 725 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34137 : joinCheck 34137 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34138 : joinCheck 34138 2919 2918 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34139 : joinCheck 34139 1122 1123 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34140 : joinCheck 34140 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34141 : joinCheck 34141 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34142 : joinCheck 34142 1119 1118 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34143 : joinCheck 34143 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34144 : joinCheck 34144 34 33 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34145 : joinCheck 34145 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34146 : joinCheck 34146 65033 65032 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34147 : joinCheck 34147 65032 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34148 : joinCheck 34148 65033 65032 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34149 : joinCheck 34149 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34150 : joinCheck 34150 65034 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34151 : joinCheck 34151 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34152 : joinCheck 34152 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34153 : joinCheck 34153 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34154 : joinCheck 34154 1113 1112 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34155 : joinCheck 34155 1122 1123 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34156 : joinCheck 34156 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34157 : joinCheck 34157 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34158 : joinCheck 34158 1119 1118 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34159 : joinCheck 34159 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34160 : joinCheck 34160 1115 1114 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34161 : joinCheck 34161 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34162 : joinCheck 34162 1110 1109 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34163 : joinCheck 34163 272 273 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34164 : joinCheck 34164 2917 2916 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34165 : joinCheck 34165 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34166 : joinCheck 34166 40 39 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34167 : joinCheck 34167 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34168 : joinCheck 34168 15 14 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34169 : joinCheck 34169 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34170 : joinCheck 34170 36 35 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34171 : joinCheck 34171 102 103 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34172 : joinCheck 34172 65030 65029 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34173 : joinCheck 34173 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34174 : joinCheck 34174 65031 65030 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34175 : joinCheck 34175 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34176 : joinCheck 34176 2915 2914 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34177 : joinCheck 34177 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34178 : joinCheck 34178 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34179 : joinCheck 34179 65032 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34180 : joinCheck 34180 638 637 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34181 : joinCheck 34181 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34182 : joinCheck 34182 65034 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34183 : joinCheck 34183 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34184 : joinCheck 34184 1112 1111 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34185 : joinCheck 34185 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34186 : joinCheck 34186 1113 1112 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34187 : joinCheck 34187 1112 1113 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34188 : joinCheck 34188 14 13 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34189 : joinCheck 34189 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34190 : joinCheck 34190 1114 1113 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34191 : joinCheck 34191 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34192 : joinCheck 34192 1115 1114 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34193 : joinCheck 34193 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34194 : joinCheck 34194 65033 65032 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34195 : joinCheck 34195 65032 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34196 : joinCheck 34196 52 51 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34197 : joinCheck 34197 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34198 : joinCheck 34198 65034 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34199 : joinCheck 34199 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34200 : joinCheck 34200 65035 65034 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34201 : joinCheck 34201 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34202 : joinCheck 34202 61 60 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34203 : joinCheck 34203 65034 65035 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34204 : joinCheck 34204 65030 65029 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34205 : joinCheck 34205 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34206 : joinCheck 34206 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34207 : joinCheck 34207 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34208 : joinCheck 34208 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34209 : joinCheck 34209 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34210 : joinCheck 34210 65033 65032 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34211 : joinCheck 34211 65032 65033 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34212 : joinCheck 34212 65033 65032 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34213 : joinCheck 34213 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34214 : joinCheck 34214 689 688 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34215 : joinCheck 34215 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34216 : joinCheck 34216 13 12 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34217 : joinCheck 34217 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34218 : joinCheck 34218 103 102 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34219 : joinCheck 34219 85 86 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34220 : joinCheck 34220 691 690 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34221 : joinCheck 34221 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34222 : joinCheck 34222 357 356 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34223 : joinCheck 34223 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34224 : joinCheck 34224 353 352 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34225 : joinCheck 34225 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34226 : joinCheck 34226 693 692 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34227 : joinCheck 34227 426 427 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34228 : joinCheck 34228 50 49 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34229 : joinCheck 34229 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34230 : joinCheck 34230 689 688 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34231 : joinCheck 34231 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34232 : joinCheck 34232 12 11 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34233 : joinCheck 34233 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34234 : joinCheck 34234 691 690 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34235 : joinCheck 34235 17 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34236 : joinCheck 34236 19 18 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34237 : joinCheck 34237 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34238 : joinCheck 34238 1329 1328 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34239 : joinCheck 34239 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34240 : joinCheck 34240 1330 1329 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34241 : joinCheck 34241 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34242 : joinCheck 34242 92 91 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34243 : joinCheck 34243 91 92 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34244 : joinCheck 34244 99 98 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34245 : joinCheck 34245 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34246 : joinCheck 34246 35 34 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34247 : joinCheck 34247 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34248 : joinCheck 34248 355 354 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34249 : joinCheck 34249 7 8 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34250 : joinCheck 34250 1327 1326 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34251 : joinCheck 34251 1326 1327 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34252 : joinCheck 34252 24 23 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34253 : joinCheck 34253 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34254 : joinCheck 34254 472 471 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34255 : joinCheck 34255 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34256 : joinCheck 34256 1330 1329 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34257 : joinCheck 34257 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34258 : joinCheck 34258 85 84 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34259 : joinCheck 34259 84 85 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34260 : joinCheck 34260 1331 1330 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34261 : joinCheck 34261 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34262 : joinCheck 34262 358 357 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34263 : joinCheck 34263 6 7 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34264 : joinCheck 34264 1332 1331 = true := rfl

set_option maxRecDepth 50000 in
lemma join_34265 : joinCheck 34265 7 8 = true := rfl

lemma edge_33237 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33237 + j) h) : hasHeight (33237 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33237 hh
  · exact join_sound join_33238 hh
  · exact join_sound join_33239 hh
  · exact join_sound join_33240 hh
  · exact join_sound join_33241 hh
  · exact join_sound join_33242 hh
  · exact join_sound join_33243 hh
  · exact join_sound join_33244 hh
  · exact join_sound join_33245 hh
  · exact join_sound join_33246 hh
  · exact join_sound join_33247 hh
  · exact join_sound join_33248 hh
  · exact join_sound join_33249 hh
  · exact join_sound join_33250 hh
  · exact join_sound join_33251 hh
  · exact join_sound join_33252 hh
  · exact join_sound join_33253 hh
  · exact join_sound join_33254 hh
  · exact join_sound join_33255 hh
  · exact join_sound join_33256 hh
  · exact join_sound join_33257 hh
  · exact join_sound join_33258 hh
  · exact join_sound join_33259 hh
  · exact join_sound join_33260 hh

lemma edge_33261 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33261 + j) h) : hasHeight (33261 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33261 hh
  · exact join_sound join_33262 hh
  · exact join_sound join_33263 hh
  · exact join_sound join_33264 hh
  · exact join_sound join_33265 hh
  · exact join_sound join_33266 hh
  · exact join_sound join_33267 hh
  · exact join_sound join_33268 hh
  · exact join_sound join_33269 hh
  · exact join_sound join_33270 hh
  · exact join_sound join_33271 hh
  · exact join_sound join_33272 hh
  · exact join_sound join_33273 hh
  · exact join_sound join_33274 hh
  · exact join_sound join_33275 hh
  · exact join_sound join_33276 hh
  · exact join_sound join_33277 hh
  · exact join_sound join_33278 hh
  · exact join_sound join_33279 hh
  · exact join_sound join_33280 hh
  · exact join_sound join_33281 hh
  · exact join_sound join_33282 hh
  · exact join_sound join_33283 hh
  · exact join_sound join_33284 hh

lemma edge_33285 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33285 + j) h) : hasHeight (33285 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33285 hh
  · exact join_sound join_33286 hh
  · exact join_sound join_33287 hh
  · exact join_sound join_33288 hh
  · exact join_sound join_33289 hh
  · exact join_sound join_33290 hh
  · exact join_sound join_33291 hh
  · exact join_sound join_33292 hh
  · exact join_sound join_33293 hh
  · exact join_sound join_33294 hh
  · exact join_sound join_33295 hh
  · exact join_sound join_33296 hh
  · exact join_sound join_33297 hh
  · exact join_sound join_33298 hh
  · exact join_sound join_33299 hh
  · exact join_sound join_33300 hh
  · exact join_sound join_33301 hh
  · exact join_sound join_33302 hh
  · exact join_sound join_33303 hh
  · exact join_sound join_33304 hh
  · exact join_sound join_33305 hh
  · exact join_sound join_33306 hh
  · exact join_sound join_33307 hh
  · exact join_sound join_33308 hh

lemma edge_33309 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33309 + j) h) : hasHeight (33309 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33309 hh
  · exact join_sound join_33310 hh
  · exact join_sound join_33311 hh
  · exact join_sound join_33312 hh
  · exact join_sound join_33313 hh
  · exact join_sound join_33314 hh
  · exact join_sound join_33315 hh
  · exact join_sound join_33316 hh
  · exact join_sound join_33317 hh
  · exact join_sound join_33318 hh
  · exact join_sound join_33319 hh
  · exact join_sound join_33320 hh
  · exact join_sound join_33321 hh
  · exact join_sound join_33322 hh
  · exact join_sound join_33323 hh
  · exact join_sound join_33324 hh
  · exact join_sound join_33325 hh
  · exact join_sound join_33326 hh
  · exact join_sound join_33327 hh
  · exact join_sound join_33328 hh
  · exact join_sound join_33329 hh
  · exact join_sound join_33330 hh
  · exact join_sound join_33331 hh
  · exact join_sound join_33332 hh

lemma edge_33333 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33333 + j) h) : hasHeight (33333 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33333 hh
  · exact join_sound join_33334 hh
  · exact join_sound join_33335 hh
  · exact join_sound join_33336 hh
  · exact join_sound join_33337 hh
  · exact join_sound join_33338 hh
  · exact join_sound join_33339 hh
  · exact join_sound join_33340 hh
  · exact join_sound join_33341 hh
  · exact join_sound join_33342 hh
  · exact join_sound join_33343 hh
  · exact join_sound join_33344 hh
  · exact join_sound join_33345 hh
  · exact join_sound join_33346 hh
  · exact join_sound join_33347 hh
  · exact join_sound join_33348 hh
  · exact join_sound join_33349 hh
  · exact join_sound join_33350 hh
  · exact join_sound join_33351 hh
  · exact join_sound join_33352 hh
  · exact join_sound join_33353 hh
  · exact join_sound join_33354 hh
  · exact join_sound join_33355 hh
  · exact join_sound join_33356 hh

lemma edge_33357 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33357 + j) h) : hasHeight (33357 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33357 hh
  · exact join_sound join_33358 hh
  · exact join_sound join_33359 hh
  · exact join_sound join_33360 hh
  · exact join_sound join_33361 hh
  · exact join_sound join_33362 hh
  · exact join_sound join_33363 hh
  · exact join_sound join_33364 hh
  · exact join_sound join_33365 hh
  · exact join_sound join_33366 hh
  · exact join_sound join_33367 hh
  · exact join_sound join_33368 hh
  · exact join_sound join_33369 hh
  · exact join_sound join_33370 hh
  · exact join_sound join_33371 hh
  · exact join_sound join_33372 hh
  · exact join_sound join_33373 hh
  · exact join_sound join_33374 hh
  · exact join_sound join_33375 hh
  · exact join_sound join_33376 hh
  · exact join_sound join_33377 hh
  · exact join_sound join_33378 hh
  · exact join_sound join_33379 hh
  · exact join_sound join_33380 hh

lemma edge_33381 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33381 + j) h) : hasHeight (33381 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33381 hh
  · exact join_sound join_33382 hh
  · exact join_sound join_33383 hh
  · exact join_sound join_33384 hh
  · exact join_sound join_33385 hh
  · exact join_sound join_33386 hh
  · exact join_sound join_33387 hh
  · exact join_sound join_33388 hh
  · exact join_sound join_33389 hh
  · exact join_sound join_33390 hh
  · exact join_sound join_33391 hh
  · exact join_sound join_33392 hh
  · exact join_sound join_33393 hh
  · exact join_sound join_33394 hh
  · exact join_sound join_33395 hh
  · exact join_sound join_33396 hh
  · exact join_sound join_33397 hh
  · exact join_sound join_33398 hh
  · exact join_sound join_33399 hh
  · exact join_sound join_33400 hh
  · exact join_sound join_33401 hh
  · exact join_sound join_33402 hh
  · exact join_sound join_33403 hh
  · exact join_sound join_33404 hh

lemma edge_33405 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33405 + j) h) : hasHeight (33405 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33405 hh
  · exact join_sound join_33406 hh
  · exact join_sound join_33407 hh
  · exact join_sound join_33408 hh
  · exact join_sound join_33409 hh
  · exact join_sound join_33410 hh
  · exact join_sound join_33411 hh
  · exact join_sound join_33412 hh
  · exact join_sound join_33413 hh
  · exact join_sound join_33414 hh
  · exact join_sound join_33415 hh
  · exact join_sound join_33416 hh
  · exact join_sound join_33417 hh
  · exact join_sound join_33418 hh
  · exact join_sound join_33419 hh
  · exact join_sound join_33420 hh
  · exact join_sound join_33421 hh
  · exact join_sound join_33422 hh
  · exact join_sound join_33423 hh
  · exact join_sound join_33424 hh
  · exact join_sound join_33425 hh
  · exact join_sound join_33426 hh
  · exact join_sound join_33427 hh
  · exact join_sound join_33428 hh

lemma edge_33429 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33429 + j) h) : hasHeight (33429 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33429 hh
  · exact join_sound join_33430 hh
  · exact join_sound join_33431 hh
  · exact join_sound join_33432 hh
  · exact join_sound join_33433 hh
  · exact join_sound join_33434 hh
  · exact join_sound join_33435 hh
  · exact join_sound join_33436 hh
  · exact join_sound join_33437 hh
  · exact join_sound join_33438 hh
  · exact join_sound join_33439 hh
  · exact join_sound join_33440 hh
  · exact join_sound join_33441 hh
  · exact join_sound join_33442 hh
  · exact join_sound join_33443 hh
  · exact join_sound join_33444 hh
  · exact join_sound join_33445 hh
  · exact join_sound join_33446 hh
  · exact join_sound join_33447 hh
  · exact join_sound join_33448 hh
  · exact join_sound join_33449 hh
  · exact join_sound join_33450 hh
  · exact join_sound join_33451 hh
  · exact join_sound join_33452 hh

lemma edge_33453 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33453 + j) h) : hasHeight (33453 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33453 hh
  · exact join_sound join_33454 hh
  · exact join_sound join_33455 hh
  · exact join_sound join_33456 hh
  · exact join_sound join_33457 hh
  · exact join_sound join_33458 hh
  · exact join_sound join_33459 hh
  · exact join_sound join_33460 hh
  · exact join_sound join_33461 hh
  · exact join_sound join_33462 hh
  · exact join_sound join_33463 hh
  · exact join_sound join_33464 hh
  · exact join_sound join_33465 hh
  · exact join_sound join_33466 hh
  · exact join_sound join_33467 hh
  · exact join_sound join_33468 hh
  · exact join_sound join_33469 hh
  · exact join_sound join_33470 hh
  · exact join_sound join_33471 hh
  · exact join_sound join_33472 hh
  · exact join_sound join_33473 hh
  · exact join_sound join_33474 hh
  · exact join_sound join_33475 hh
  · exact join_sound join_33476 hh

lemma edge_33477 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33477 + j) h) : hasHeight (33477 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33477 hh
  · exact join_sound join_33478 hh
  · exact join_sound join_33479 hh
  · exact join_sound join_33480 hh
  · exact join_sound join_33481 hh
  · exact join_sound join_33482 hh
  · exact join_sound join_33483 hh
  · exact join_sound join_33484 hh
  · exact join_sound join_33485 hh
  · exact join_sound join_33486 hh
  · exact join_sound join_33487 hh
  · exact join_sound join_33488 hh
  · exact join_sound join_33489 hh
  · exact join_sound join_33490 hh
  · exact join_sound join_33491 hh
  · exact join_sound join_33492 hh
  · exact join_sound join_33493 hh
  · exact join_sound join_33494 hh
  · exact join_sound join_33495 hh
  · exact join_sound join_33496 hh
  · exact join_sound join_33497 hh
  · exact join_sound join_33498 hh
  · exact join_sound join_33499 hh
  · exact join_sound join_33500 hh

lemma edge_33501 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33501 + j) h) : hasHeight (33501 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33501 hh
  · exact join_sound join_33502 hh
  · exact join_sound join_33503 hh
  · exact join_sound join_33504 hh
  · exact join_sound join_33505 hh
  · exact join_sound join_33506 hh
  · exact join_sound join_33507 hh
  · exact join_sound join_33508 hh
  · exact join_sound join_33509 hh
  · exact join_sound join_33510 hh
  · exact join_sound join_33511 hh
  · exact join_sound join_33512 hh
  · exact join_sound join_33513 hh
  · exact join_sound join_33514 hh
  · exact join_sound join_33515 hh
  · exact join_sound join_33516 hh
  · exact join_sound join_33517 hh
  · exact join_sound join_33518 hh
  · exact join_sound join_33519 hh
  · exact join_sound join_33520 hh
  · exact join_sound join_33521 hh
  · exact join_sound join_33522 hh
  · exact join_sound join_33523 hh
  · exact join_sound join_33524 hh

lemma edge_33525 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33525 + j) h) : hasHeight (33525 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33525 hh
  · exact join_sound join_33526 hh
  · exact join_sound join_33527 hh
  · exact join_sound join_33528 hh
  · exact join_sound join_33529 hh
  · exact join_sound join_33530 hh
  · exact join_sound join_33531 hh
  · exact join_sound join_33532 hh
  · exact join_sound join_33533 hh
  · exact join_sound join_33534 hh
  · exact join_sound join_33535 hh
  · exact join_sound join_33536 hh
  · exact join_sound join_33537 hh
  · exact join_sound join_33538 hh
  · exact join_sound join_33539 hh
  · exact join_sound join_33540 hh
  · exact join_sound join_33541 hh
  · exact join_sound join_33542 hh
  · exact join_sound join_33543 hh
  · exact join_sound join_33544 hh
  · exact join_sound join_33545 hh
  · exact join_sound join_33546 hh
  · exact join_sound join_33547 hh
  · exact join_sound join_33548 hh

lemma edge_33549 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33549 + j) h) : hasHeight (33549 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33549 hh
  · exact join_sound join_33550 hh
  · exact join_sound join_33551 hh
  · exact join_sound join_33552 hh
  · exact join_sound join_33553 hh
  · exact join_sound join_33554 hh
  · exact join_sound join_33555 hh
  · exact join_sound join_33556 hh
  · exact join_sound join_33557 hh
  · exact join_sound join_33558 hh
  · exact join_sound join_33559 hh
  · exact join_sound join_33560 hh
  · exact join_sound join_33561 hh
  · exact join_sound join_33562 hh
  · exact join_sound join_33563 hh
  · exact join_sound join_33564 hh
  · exact join_sound join_33565 hh
  · exact join_sound join_33566 hh
  · exact join_sound join_33567 hh
  · exact join_sound join_33568 hh
  · exact join_sound join_33569 hh
  · exact join_sound join_33570 hh
  · exact join_sound join_33571 hh
  · exact join_sound join_33572 hh

lemma edge_33573 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33573 + j) h) : hasHeight (33573 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33573 hh
  · exact join_sound join_33574 hh
  · exact join_sound join_33575 hh
  · exact join_sound join_33576 hh
  · exact join_sound join_33577 hh
  · exact join_sound join_33578 hh
  · exact join_sound join_33579 hh
  · exact join_sound join_33580 hh
  · exact join_sound join_33581 hh
  · exact join_sound join_33582 hh
  · exact join_sound join_33583 hh
  · exact join_sound join_33584 hh
  · exact join_sound join_33585 hh
  · exact join_sound join_33586 hh
  · exact join_sound join_33587 hh
  · exact join_sound join_33588 hh
  · exact join_sound join_33589 hh
  · exact join_sound join_33590 hh
  · exact join_sound join_33591 hh
  · exact join_sound join_33592 hh
  · exact join_sound join_33593 hh
  · exact join_sound join_33594 hh
  · exact join_sound join_33595 hh
  · exact join_sound join_33596 hh

lemma edge_33597 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33597 + j) h) : hasHeight (33597 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33597 hh
  · exact join_sound join_33598 hh
  · exact join_sound join_33599 hh
  · exact join_sound join_33600 hh
  · exact join_sound join_33601 hh
  · exact join_sound join_33602 hh
  · exact join_sound join_33603 hh
  · exact join_sound join_33604 hh
  · exact join_sound join_33605 hh
  · exact join_sound join_33606 hh
  · exact join_sound join_33607 hh
  · exact join_sound join_33608 hh
  · exact join_sound join_33609 hh
  · exact join_sound join_33610 hh
  · exact join_sound join_33611 hh
  · exact join_sound join_33612 hh
  · exact join_sound join_33613 hh
  · exact join_sound join_33614 hh
  · exact join_sound join_33615 hh
  · exact join_sound join_33616 hh
  · exact join_sound join_33617 hh
  · exact join_sound join_33618 hh
  · exact join_sound join_33619 hh
  · exact join_sound join_33620 hh

lemma edge_33621 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33621 + j) h) : hasHeight (33621 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33621 hh
  · exact join_sound join_33622 hh
  · exact join_sound join_33623 hh
  · exact join_sound join_33624 hh
  · exact join_sound join_33625 hh
  · exact join_sound join_33626 hh
  · exact join_sound join_33627 hh
  · exact join_sound join_33628 hh
  · exact join_sound join_33629 hh
  · exact join_sound join_33630 hh
  · exact join_sound join_33631 hh
  · exact join_sound join_33632 hh
  · exact join_sound join_33633 hh
  · exact join_sound join_33634 hh
  · exact join_sound join_33635 hh
  · exact join_sound join_33636 hh
  · exact join_sound join_33637 hh
  · exact join_sound join_33638 hh
  · exact join_sound join_33639 hh
  · exact join_sound join_33640 hh
  · exact join_sound join_33641 hh
  · exact join_sound join_33642 hh
  · exact join_sound join_33643 hh
  · exact join_sound join_33644 hh

lemma edge_33645 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33645 + j) h) : hasHeight (33645 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33645 hh
  · exact join_sound join_33646 hh
  · exact join_sound join_33647 hh
  · exact join_sound join_33648 hh
  · exact join_sound join_33649 hh
  · exact join_sound join_33650 hh
  · exact join_sound join_33651 hh
  · exact join_sound join_33652 hh
  · exact join_sound join_33653 hh
  · exact join_sound join_33654 hh
  · exact join_sound join_33655 hh
  · exact join_sound join_33656 hh
  · exact join_sound join_33657 hh
  · exact join_sound join_33658 hh
  · exact join_sound join_33659 hh
  · exact join_sound join_33660 hh
  · exact join_sound join_33661 hh
  · exact join_sound join_33662 hh
  · exact join_sound join_33663 hh
  · exact join_sound join_33664 hh
  · exact join_sound join_33665 hh
  · exact join_sound join_33666 hh
  · exact join_sound join_33667 hh
  · exact join_sound join_33668 hh

lemma edge_33669 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33669 + j) h) : hasHeight (33669 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33669 hh
  · exact join_sound join_33670 hh
  · exact join_sound join_33671 hh
  · exact join_sound join_33672 hh
  · exact join_sound join_33673 hh
  · exact join_sound join_33674 hh
  · exact join_sound join_33675 hh
  · exact join_sound join_33676 hh
  · exact join_sound join_33677 hh
  · exact join_sound join_33678 hh
  · exact join_sound join_33679 hh
  · exact join_sound join_33680 hh
  · exact join_sound join_33681 hh
  · exact join_sound join_33682 hh
  · exact join_sound join_33683 hh
  · exact join_sound join_33684 hh
  · exact join_sound join_33685 hh
  · exact join_sound join_33686 hh
  · exact join_sound join_33687 hh
  · exact join_sound join_33688 hh
  · exact join_sound join_33689 hh
  · exact join_sound join_33690 hh
  · exact join_sound join_33691 hh
  · exact join_sound join_33692 hh

lemma edge_33693 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33693 + j) h) : hasHeight (33693 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33693 hh
  · exact join_sound join_33694 hh
  · exact join_sound join_33695 hh
  · exact join_sound join_33696 hh
  · exact join_sound join_33697 hh
  · exact join_sound join_33698 hh
  · exact join_sound join_33699 hh
  · exact join_sound join_33700 hh
  · exact join_sound join_33701 hh
  · exact join_sound join_33702 hh
  · exact join_sound join_33703 hh
  · exact join_sound join_33704 hh
  · exact join_sound join_33705 hh
  · exact join_sound join_33706 hh
  · exact join_sound join_33707 hh
  · exact join_sound join_33708 hh
  · exact join_sound join_33709 hh
  · exact join_sound join_33710 hh
  · exact join_sound join_33711 hh
  · exact join_sound join_33712 hh
  · exact join_sound join_33713 hh
  · exact join_sound join_33714 hh
  · exact join_sound join_33715 hh
  · exact join_sound join_33716 hh

lemma edge_33717 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33717 + j) h) : hasHeight (33717 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33717 hh
  · exact join_sound join_33718 hh
  · exact join_sound join_33719 hh
  · exact join_sound join_33720 hh
  · exact join_sound join_33721 hh
  · exact join_sound join_33722 hh
  · exact join_sound join_33723 hh
  · exact join_sound join_33724 hh
  · exact join_sound join_33725 hh
  · exact join_sound join_33726 hh
  · exact join_sound join_33727 hh
  · exact join_sound join_33728 hh
  · exact join_sound join_33729 hh
  · exact join_sound join_33730 hh
  · exact join_sound join_33731 hh
  · exact join_sound join_33732 hh
  · exact join_sound join_33733 hh
  · exact join_sound join_33734 hh
  · exact join_sound join_33735 hh
  · exact join_sound join_33736 hh
  · exact join_sound join_33737 hh
  · exact join_sound join_33738 hh
  · exact join_sound join_33739 hh
  · exact join_sound join_33740 hh

lemma edge_33741 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33741 + j) h) : hasHeight (33741 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33741 hh
  · exact join_sound join_33742 hh
  · exact join_sound join_33743 hh
  · exact join_sound join_33744 hh
  · exact join_sound join_33745 hh
  · exact join_sound join_33746 hh
  · exact join_sound join_33747 hh
  · exact join_sound join_33748 hh
  · exact join_sound join_33749 hh
  · exact join_sound join_33750 hh
  · exact join_sound join_33751 hh
  · exact join_sound join_33752 hh
  · exact join_sound join_33753 hh
  · exact join_sound join_33754 hh
  · exact join_sound join_33755 hh
  · exact join_sound join_33756 hh
  · exact join_sound join_33757 hh
  · exact join_sound join_33758 hh
  · exact join_sound join_33759 hh
  · exact join_sound join_33760 hh
  · exact join_sound join_33761 hh
  · exact join_sound join_33762 hh
  · exact join_sound join_33763 hh
  · exact join_sound join_33764 hh

lemma edge_33765 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33765 + j) h) : hasHeight (33765 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33765 hh
  · exact join_sound join_33766 hh
  · exact join_sound join_33767 hh
  · exact join_sound join_33768 hh
  · exact join_sound join_33769 hh
  · exact join_sound join_33770 hh
  · exact join_sound join_33771 hh
  · exact join_sound join_33772 hh
  · exact join_sound join_33773 hh
  · exact join_sound join_33774 hh
  · exact join_sound join_33775 hh
  · exact join_sound join_33776 hh
  · exact join_sound join_33777 hh
  · exact join_sound join_33778 hh
  · exact join_sound join_33779 hh
  · exact join_sound join_33780 hh
  · exact join_sound join_33781 hh
  · exact join_sound join_33782 hh
  · exact join_sound join_33783 hh
  · exact join_sound join_33784 hh
  · exact join_sound join_33785 hh
  · exact join_sound join_33786 hh
  · exact join_sound join_33787 hh
  · exact join_sound join_33788 hh

lemma edge_33789 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33789 + j) h) : hasHeight (33789 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33789 hh
  · exact join_sound join_33790 hh
  · exact join_sound join_33791 hh
  · exact join_sound join_33792 hh
  · exact join_sound join_33793 hh
  · exact join_sound join_33794 hh
  · exact join_sound join_33795 hh
  · exact join_sound join_33796 hh
  · exact join_sound join_33797 hh
  · exact join_sound join_33798 hh
  · exact join_sound join_33799 hh
  · exact join_sound join_33800 hh
  · exact join_sound join_33801 hh
  · exact join_sound join_33802 hh
  · exact join_sound join_33803 hh
  · exact join_sound join_33804 hh
  · exact join_sound join_33805 hh
  · exact join_sound join_33806 hh
  · exact join_sound join_33807 hh
  · exact join_sound join_33808 hh
  · exact join_sound join_33809 hh
  · exact join_sound join_33810 hh
  · exact join_sound join_33811 hh
  · exact join_sound join_33812 hh

lemma edge_33813 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33813 + j) h) : hasHeight (33813 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33813 hh
  · exact join_sound join_33814 hh
  · exact join_sound join_33815 hh
  · exact join_sound join_33816 hh
  · exact join_sound join_33817 hh
  · exact join_sound join_33818 hh
  · exact join_sound join_33819 hh
  · exact join_sound join_33820 hh
  · exact join_sound join_33821 hh
  · exact join_sound join_33822 hh
  · exact join_sound join_33823 hh
  · exact join_sound join_33824 hh
  · exact join_sound join_33825 hh
  · exact join_sound join_33826 hh
  · exact join_sound join_33827 hh
  · exact join_sound join_33828 hh
  · exact join_sound join_33829 hh
  · exact join_sound join_33830 hh
  · exact join_sound join_33831 hh
  · exact join_sound join_33832 hh
  · exact join_sound join_33833 hh
  · exact join_sound join_33834 hh
  · exact join_sound join_33835 hh
  · exact join_sound join_33836 hh

lemma edge_33837 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33837 + j) h) : hasHeight (33837 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33837 hh
  · exact join_sound join_33838 hh
  · exact join_sound join_33839 hh
  · exact join_sound join_33840 hh
  · exact join_sound join_33841 hh
  · exact join_sound join_33842 hh
  · exact join_sound join_33843 hh
  · exact join_sound join_33844 hh
  · exact join_sound join_33845 hh
  · exact join_sound join_33846 hh
  · exact join_sound join_33847 hh
  · exact join_sound join_33848 hh
  · exact join_sound join_33849 hh
  · exact join_sound join_33850 hh
  · exact join_sound join_33851 hh
  · exact join_sound join_33852 hh
  · exact join_sound join_33853 hh
  · exact join_sound join_33854 hh
  · exact join_sound join_33855 hh
  · exact join_sound join_33856 hh
  · exact join_sound join_33857 hh
  · exact join_sound join_33858 hh
  · exact join_sound join_33859 hh
  · exact join_sound join_33860 hh

lemma edge_33861 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33861 + j) h) : hasHeight (33861 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33861 hh
  · exact join_sound join_33862 hh
  · exact join_sound join_33863 hh
  · exact join_sound join_33864 hh
  · exact join_sound join_33865 hh
  · exact join_sound join_33866 hh
  · exact join_sound join_33867 hh
  · exact join_sound join_33868 hh
  · exact join_sound join_33869 hh
  · exact join_sound join_33870 hh
  · exact join_sound join_33871 hh
  · exact join_sound join_33872 hh
  · exact join_sound join_33873 hh
  · exact join_sound join_33874 hh
  · exact join_sound join_33875 hh
  · exact join_sound join_33876 hh
  · exact join_sound join_33877 hh
  · exact join_sound join_33878 hh
  · exact join_sound join_33879 hh
  · exact join_sound join_33880 hh
  · exact join_sound join_33881 hh
  · exact join_sound join_33882 hh
  · exact join_sound join_33883 hh
  · exact join_sound join_33884 hh

lemma edge_33885 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33885 + j) h) : hasHeight (33885 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33885 hh
  · exact join_sound join_33886 hh
  · exact join_sound join_33887 hh
  · exact join_sound join_33888 hh
  · exact join_sound join_33889 hh
  · exact join_sound join_33890 hh
  · exact join_sound join_33891 hh
  · exact join_sound join_33892 hh
  · exact join_sound join_33893 hh
  · exact join_sound join_33894 hh
  · exact join_sound join_33895 hh
  · exact join_sound join_33896 hh
  · exact join_sound join_33897 hh
  · exact join_sound join_33898 hh
  · exact join_sound join_33899 hh
  · exact join_sound join_33900 hh
  · exact join_sound join_33901 hh
  · exact join_sound join_33902 hh
  · exact join_sound join_33903 hh
  · exact join_sound join_33904 hh
  · exact join_sound join_33905 hh
  · exact join_sound join_33906 hh
  · exact join_sound join_33907 hh
  · exact join_sound join_33908 hh

lemma edge_33909 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33909 + j) h) : hasHeight (33909 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33909 hh
  · exact join_sound join_33910 hh
  · exact join_sound join_33911 hh
  · exact join_sound join_33912 hh
  · exact join_sound join_33913 hh
  · exact join_sound join_33914 hh
  · exact join_sound join_33915 hh
  · exact join_sound join_33916 hh
  · exact join_sound join_33917 hh
  · exact join_sound join_33918 hh
  · exact join_sound join_33919 hh
  · exact join_sound join_33920 hh
  · exact join_sound join_33921 hh
  · exact join_sound join_33922 hh
  · exact join_sound join_33923 hh
  · exact join_sound join_33924 hh
  · exact join_sound join_33925 hh
  · exact join_sound join_33926 hh
  · exact join_sound join_33927 hh
  · exact join_sound join_33928 hh
  · exact join_sound join_33929 hh
  · exact join_sound join_33930 hh
  · exact join_sound join_33931 hh
  · exact join_sound join_33932 hh

lemma edge_33933 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33933 + j) h) : hasHeight (33933 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33933 hh
  · exact join_sound join_33934 hh
  · exact join_sound join_33935 hh
  · exact join_sound join_33936 hh
  · exact join_sound join_33937 hh
  · exact join_sound join_33938 hh
  · exact join_sound join_33939 hh
  · exact join_sound join_33940 hh
  · exact join_sound join_33941 hh
  · exact join_sound join_33942 hh
  · exact join_sound join_33943 hh
  · exact join_sound join_33944 hh
  · exact join_sound join_33945 hh
  · exact join_sound join_33946 hh
  · exact join_sound join_33947 hh
  · exact join_sound join_33948 hh
  · exact join_sound join_33949 hh
  · exact join_sound join_33950 hh
  · exact join_sound join_33951 hh
  · exact join_sound join_33952 hh
  · exact join_sound join_33953 hh
  · exact join_sound join_33954 hh
  · exact join_sound join_33955 hh
  · exact join_sound join_33956 hh

lemma edge_33957 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33957 + j) h) : hasHeight (33957 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33957 hh
  · exact join_sound join_33958 hh
  · exact join_sound join_33959 hh
  · exact join_sound join_33960 hh
  · exact join_sound join_33961 hh
  · exact join_sound join_33962 hh
  · exact join_sound join_33963 hh
  · exact join_sound join_33964 hh
  · exact join_sound join_33965 hh
  · exact join_sound join_33966 hh
  · exact join_sound join_33967 hh
  · exact join_sound join_33968 hh
  · exact join_sound join_33969 hh
  · exact join_sound join_33970 hh
  · exact join_sound join_33971 hh
  · exact join_sound join_33972 hh
  · exact join_sound join_33973 hh
  · exact join_sound join_33974 hh
  · exact join_sound join_33975 hh
  · exact join_sound join_33976 hh
  · exact join_sound join_33977 hh
  · exact join_sound join_33978 hh
  · exact join_sound join_33979 hh
  · exact join_sound join_33980 hh

lemma edge_33981 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (33981 + j) h) : hasHeight (33981 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_33981 hh
  · exact join_sound join_33982 hh
  · exact join_sound join_33983 hh
  · exact join_sound join_33984 hh
  · exact join_sound join_33985 hh
  · exact join_sound join_33986 hh
  · exact join_sound join_33987 hh
  · exact join_sound join_33988 hh
  · exact join_sound join_33989 hh
  · exact join_sound join_33990 hh
  · exact join_sound join_33991 hh
  · exact join_sound join_33992 hh
  · exact join_sound join_33993 hh
  · exact join_sound join_33994 hh
  · exact join_sound join_33995 hh
  · exact join_sound join_33996 hh
  · exact join_sound join_33997 hh
  · exact join_sound join_33998 hh
  · exact join_sound join_33999 hh
  · exact join_sound join_34000 hh
  · exact join_sound join_34001 hh
  · exact join_sound join_34002 hh
  · exact join_sound join_34003 hh
  · exact join_sound join_34004 hh

lemma edge_34005 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34005 + j) h) : hasHeight (34005 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34005 hh
  · exact join_sound join_34006 hh
  · exact join_sound join_34007 hh
  · exact join_sound join_34008 hh
  · exact join_sound join_34009 hh
  · exact join_sound join_34010 hh
  · exact join_sound join_34011 hh
  · exact join_sound join_34012 hh
  · exact join_sound join_34013 hh
  · exact join_sound join_34014 hh
  · exact join_sound join_34015 hh
  · exact join_sound join_34016 hh
  · exact join_sound join_34017 hh
  · exact join_sound join_34018 hh
  · exact join_sound join_34019 hh
  · exact join_sound join_34020 hh
  · exact join_sound join_34021 hh
  · exact join_sound join_34022 hh
  · exact join_sound join_34023 hh
  · exact join_sound join_34024 hh
  · exact join_sound join_34025 hh
  · exact join_sound join_34026 hh
  · exact join_sound join_34027 hh
  · exact join_sound join_34028 hh

lemma edge_34029 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34029 + j) h) : hasHeight (34029 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34029 hh
  · exact join_sound join_34030 hh
  · exact join_sound join_34031 hh
  · exact join_sound join_34032 hh
  · exact join_sound join_34033 hh
  · exact join_sound join_34034 hh
  · exact join_sound join_34035 hh
  · exact join_sound join_34036 hh
  · exact join_sound join_34037 hh
  · exact join_sound join_34038 hh
  · exact join_sound join_34039 hh
  · exact join_sound join_34040 hh
  · exact join_sound join_34041 hh
  · exact join_sound join_34042 hh
  · exact join_sound join_34043 hh
  · exact join_sound join_34044 hh
  · exact join_sound join_34045 hh
  · exact join_sound join_34046 hh
  · exact join_sound join_34047 hh
  · exact join_sound join_34048 hh
  · exact join_sound join_34049 hh
  · exact join_sound join_34050 hh
  · exact join_sound join_34051 hh
  · exact join_sound join_34052 hh

lemma edge_34053 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34053 + j) h) : hasHeight (34053 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34053 hh
  · exact join_sound join_34054 hh
  · exact join_sound join_34055 hh
  · exact join_sound join_34056 hh
  · exact join_sound join_34057 hh
  · exact join_sound join_34058 hh
  · exact join_sound join_34059 hh
  · exact join_sound join_34060 hh
  · exact join_sound join_34061 hh
  · exact join_sound join_34062 hh
  · exact join_sound join_34063 hh
  · exact join_sound join_34064 hh
  · exact join_sound join_34065 hh
  · exact join_sound join_34066 hh
  · exact join_sound join_34067 hh
  · exact join_sound join_34068 hh
  · exact join_sound join_34069 hh
  · exact join_sound join_34070 hh
  · exact join_sound join_34071 hh
  · exact join_sound join_34072 hh
  · exact join_sound join_34073 hh
  · exact join_sound join_34074 hh
  · exact join_sound join_34075 hh
  · exact join_sound join_34076 hh

lemma edge_34077 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34077 + j) h) : hasHeight (34077 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34077 hh
  · exact join_sound join_34078 hh
  · exact join_sound join_34079 hh
  · exact join_sound join_34080 hh
  · exact join_sound join_34081 hh
  · exact join_sound join_34082 hh
  · exact join_sound join_34083 hh
  · exact join_sound join_34084 hh
  · exact join_sound join_34085 hh
  · exact join_sound join_34086 hh
  · exact join_sound join_34087 hh
  · exact join_sound join_34088 hh
  · exact join_sound join_34089 hh
  · exact join_sound join_34090 hh
  · exact join_sound join_34091 hh
  · exact join_sound join_34092 hh
  · exact join_sound join_34093 hh
  · exact join_sound join_34094 hh
  · exact join_sound join_34095 hh
  · exact join_sound join_34096 hh
  · exact join_sound join_34097 hh
  · exact join_sound join_34098 hh
  · exact join_sound join_34099 hh
  · exact join_sound join_34100 hh

lemma edge_34101 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34101 + j) h) : hasHeight (34101 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34101 hh
  · exact join_sound join_34102 hh
  · exact join_sound join_34103 hh
  · exact join_sound join_34104 hh
  · exact join_sound join_34105 hh
  · exact join_sound join_34106 hh
  · exact join_sound join_34107 hh
  · exact join_sound join_34108 hh
  · exact join_sound join_34109 hh
  · exact join_sound join_34110 hh
  · exact join_sound join_34111 hh
  · exact join_sound join_34112 hh
  · exact join_sound join_34113 hh
  · exact join_sound join_34114 hh
  · exact join_sound join_34115 hh
  · exact join_sound join_34116 hh
  · exact join_sound join_34117 hh
  · exact join_sound join_34118 hh
  · exact join_sound join_34119 hh
  · exact join_sound join_34120 hh
  · exact join_sound join_34121 hh
  · exact join_sound join_34122 hh
  · exact join_sound join_34123 hh
  · exact join_sound join_34124 hh

lemma edge_34125 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34125 + j) h) : hasHeight (34125 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34125 hh
  · exact join_sound join_34126 hh
  · exact join_sound join_34127 hh
  · exact join_sound join_34128 hh
  · exact join_sound join_34129 hh
  · exact join_sound join_34130 hh
  · exact join_sound join_34131 hh
  · exact join_sound join_34132 hh
  · exact join_sound join_34133 hh
  · exact join_sound join_34134 hh
  · exact join_sound join_34135 hh
  · exact join_sound join_34136 hh
  · exact join_sound join_34137 hh
  · exact join_sound join_34138 hh
  · exact join_sound join_34139 hh
  · exact join_sound join_34140 hh
  · exact join_sound join_34141 hh
  · exact join_sound join_34142 hh
  · exact join_sound join_34143 hh
  · exact join_sound join_34144 hh
  · exact join_sound join_34145 hh
  · exact join_sound join_34146 hh
  · exact join_sound join_34147 hh
  · exact join_sound join_34148 hh

lemma edge_34149 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34149 + j) h) : hasHeight (34149 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34149 hh
  · exact join_sound join_34150 hh
  · exact join_sound join_34151 hh
  · exact join_sound join_34152 hh
  · exact join_sound join_34153 hh
  · exact join_sound join_34154 hh
  · exact join_sound join_34155 hh
  · exact join_sound join_34156 hh
  · exact join_sound join_34157 hh
  · exact join_sound join_34158 hh
  · exact join_sound join_34159 hh
  · exact join_sound join_34160 hh
  · exact join_sound join_34161 hh
  · exact join_sound join_34162 hh
  · exact join_sound join_34163 hh
  · exact join_sound join_34164 hh
  · exact join_sound join_34165 hh
  · exact join_sound join_34166 hh
  · exact join_sound join_34167 hh
  · exact join_sound join_34168 hh
  · exact join_sound join_34169 hh
  · exact join_sound join_34170 hh
  · exact join_sound join_34171 hh
  · exact join_sound join_34172 hh

lemma edge_34173 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34173 + j) h) : hasHeight (34173 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34173 hh
  · exact join_sound join_34174 hh
  · exact join_sound join_34175 hh
  · exact join_sound join_34176 hh
  · exact join_sound join_34177 hh
  · exact join_sound join_34178 hh
  · exact join_sound join_34179 hh
  · exact join_sound join_34180 hh
  · exact join_sound join_34181 hh
  · exact join_sound join_34182 hh
  · exact join_sound join_34183 hh
  · exact join_sound join_34184 hh
  · exact join_sound join_34185 hh
  · exact join_sound join_34186 hh
  · exact join_sound join_34187 hh
  · exact join_sound join_34188 hh
  · exact join_sound join_34189 hh
  · exact join_sound join_34190 hh
  · exact join_sound join_34191 hh
  · exact join_sound join_34192 hh
  · exact join_sound join_34193 hh
  · exact join_sound join_34194 hh
  · exact join_sound join_34195 hh
  · exact join_sound join_34196 hh

lemma edge_34197 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34197 + j) h) : hasHeight (34197 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34197 hh
  · exact join_sound join_34198 hh
  · exact join_sound join_34199 hh
  · exact join_sound join_34200 hh
  · exact join_sound join_34201 hh
  · exact join_sound join_34202 hh
  · exact join_sound join_34203 hh
  · exact join_sound join_34204 hh
  · exact join_sound join_34205 hh
  · exact join_sound join_34206 hh
  · exact join_sound join_34207 hh
  · exact join_sound join_34208 hh
  · exact join_sound join_34209 hh
  · exact join_sound join_34210 hh
  · exact join_sound join_34211 hh
  · exact join_sound join_34212 hh
  · exact join_sound join_34213 hh
  · exact join_sound join_34214 hh
  · exact join_sound join_34215 hh
  · exact join_sound join_34216 hh
  · exact join_sound join_34217 hh
  · exact join_sound join_34218 hh
  · exact join_sound join_34219 hh
  · exact join_sound join_34220 hh

lemma edge_34221 (j h : Nat) (hj : j < 24)
    (hh : hasHeight (34221 + j) h) : hasHeight (34221 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34221 hh
  · exact join_sound join_34222 hh
  · exact join_sound join_34223 hh
  · exact join_sound join_34224 hh
  · exact join_sound join_34225 hh
  · exact join_sound join_34226 hh
  · exact join_sound join_34227 hh
  · exact join_sound join_34228 hh
  · exact join_sound join_34229 hh
  · exact join_sound join_34230 hh
  · exact join_sound join_34231 hh
  · exact join_sound join_34232 hh
  · exact join_sound join_34233 hh
  · exact join_sound join_34234 hh
  · exact join_sound join_34235 hh
  · exact join_sound join_34236 hh
  · exact join_sound join_34237 hh
  · exact join_sound join_34238 hh
  · exact join_sound join_34239 hh
  · exact join_sound join_34240 hh
  · exact join_sound join_34241 hh
  · exact join_sound join_34242 hh
  · exact join_sound join_34243 hh
  · exact join_sound join_34244 hh

lemma edge_34245 (j h : Nat) (hj : j < 21)
    (hh : hasHeight (34245 + j) h) : hasHeight (34245 + j + 1) (h+1) := by
  interval_cases j
  · exact join_sound join_34245 hh
  · exact join_sound join_34246 hh
  · exact join_sound join_34247 hh
  · exact join_sound join_34248 hh
  · exact join_sound join_34249 hh
  · exact join_sound join_34250 hh
  · exact join_sound join_34251 hh
  · exact join_sound join_34252 hh
  · exact join_sound join_34253 hh
  · exact join_sound join_34254 hh
  · exact join_sound join_34255 hh
  · exact join_sound join_34256 hh
  · exact join_sound join_34257 hh
  · exact join_sound join_34258 hh
  · exact join_sound join_34259 hh
  · exact join_sound join_34260 hh
  · exact join_sound join_34261 hh
  · exact join_sound join_34262 hh
  · exact join_sound join_34263 hh
  · exact join_sound join_34264 hh
  · exact join_sound join_34265 hh

lemma record_edge (n h : Nat) (hlo : 33237 ≤ n) (hhi : n < 34266)
    (hh : hasHeight n h) : hasHeight (n+1) (h+1) := by
  by_cases hn_0 : n < 33261
  · have hend : n = 33237 + (n - 33237) := by omega
    rw [hend] at hh ⊢
    exact edge_33237 (n - 33237) h (by omega) hh
  by_cases hn_1 : n < 33285
  · have hend : n = 33261 + (n - 33261) := by omega
    rw [hend] at hh ⊢
    exact edge_33261 (n - 33261) h (by omega) hh
  by_cases hn_2 : n < 33309
  · have hend : n = 33285 + (n - 33285) := by omega
    rw [hend] at hh ⊢
    exact edge_33285 (n - 33285) h (by omega) hh
  by_cases hn_3 : n < 33333
  · have hend : n = 33309 + (n - 33309) := by omega
    rw [hend] at hh ⊢
    exact edge_33309 (n - 33309) h (by omega) hh
  by_cases hn_4 : n < 33357
  · have hend : n = 33333 + (n - 33333) := by omega
    rw [hend] at hh ⊢
    exact edge_33333 (n - 33333) h (by omega) hh
  by_cases hn_5 : n < 33381
  · have hend : n = 33357 + (n - 33357) := by omega
    rw [hend] at hh ⊢
    exact edge_33357 (n - 33357) h (by omega) hh
  by_cases hn_6 : n < 33405
  · have hend : n = 33381 + (n - 33381) := by omega
    rw [hend] at hh ⊢
    exact edge_33381 (n - 33381) h (by omega) hh
  by_cases hn_7 : n < 33429
  · have hend : n = 33405 + (n - 33405) := by omega
    rw [hend] at hh ⊢
    exact edge_33405 (n - 33405) h (by omega) hh
  by_cases hn_8 : n < 33453
  · have hend : n = 33429 + (n - 33429) := by omega
    rw [hend] at hh ⊢
    exact edge_33429 (n - 33429) h (by omega) hh
  by_cases hn_9 : n < 33477
  · have hend : n = 33453 + (n - 33453) := by omega
    rw [hend] at hh ⊢
    exact edge_33453 (n - 33453) h (by omega) hh
  by_cases hn_10 : n < 33501
  · have hend : n = 33477 + (n - 33477) := by omega
    rw [hend] at hh ⊢
    exact edge_33477 (n - 33477) h (by omega) hh
  by_cases hn_11 : n < 33525
  · have hend : n = 33501 + (n - 33501) := by omega
    rw [hend] at hh ⊢
    exact edge_33501 (n - 33501) h (by omega) hh
  by_cases hn_12 : n < 33549
  · have hend : n = 33525 + (n - 33525) := by omega
    rw [hend] at hh ⊢
    exact edge_33525 (n - 33525) h (by omega) hh
  by_cases hn_13 : n < 33573
  · have hend : n = 33549 + (n - 33549) := by omega
    rw [hend] at hh ⊢
    exact edge_33549 (n - 33549) h (by omega) hh
  by_cases hn_14 : n < 33597
  · have hend : n = 33573 + (n - 33573) := by omega
    rw [hend] at hh ⊢
    exact edge_33573 (n - 33573) h (by omega) hh
  by_cases hn_15 : n < 33621
  · have hend : n = 33597 + (n - 33597) := by omega
    rw [hend] at hh ⊢
    exact edge_33597 (n - 33597) h (by omega) hh
  by_cases hn_16 : n < 33645
  · have hend : n = 33621 + (n - 33621) := by omega
    rw [hend] at hh ⊢
    exact edge_33621 (n - 33621) h (by omega) hh
  by_cases hn_17 : n < 33669
  · have hend : n = 33645 + (n - 33645) := by omega
    rw [hend] at hh ⊢
    exact edge_33645 (n - 33645) h (by omega) hh
  by_cases hn_18 : n < 33693
  · have hend : n = 33669 + (n - 33669) := by omega
    rw [hend] at hh ⊢
    exact edge_33669 (n - 33669) h (by omega) hh
  by_cases hn_19 : n < 33717
  · have hend : n = 33693 + (n - 33693) := by omega
    rw [hend] at hh ⊢
    exact edge_33693 (n - 33693) h (by omega) hh
  by_cases hn_20 : n < 33741
  · have hend : n = 33717 + (n - 33717) := by omega
    rw [hend] at hh ⊢
    exact edge_33717 (n - 33717) h (by omega) hh
  by_cases hn_21 : n < 33765
  · have hend : n = 33741 + (n - 33741) := by omega
    rw [hend] at hh ⊢
    exact edge_33741 (n - 33741) h (by omega) hh
  by_cases hn_22 : n < 33789
  · have hend : n = 33765 + (n - 33765) := by omega
    rw [hend] at hh ⊢
    exact edge_33765 (n - 33765) h (by omega) hh
  by_cases hn_23 : n < 33813
  · have hend : n = 33789 + (n - 33789) := by omega
    rw [hend] at hh ⊢
    exact edge_33789 (n - 33789) h (by omega) hh
  by_cases hn_24 : n < 33837
  · have hend : n = 33813 + (n - 33813) := by omega
    rw [hend] at hh ⊢
    exact edge_33813 (n - 33813) h (by omega) hh
  by_cases hn_25 : n < 33861
  · have hend : n = 33837 + (n - 33837) := by omega
    rw [hend] at hh ⊢
    exact edge_33837 (n - 33837) h (by omega) hh
  by_cases hn_26 : n < 33885
  · have hend : n = 33861 + (n - 33861) := by omega
    rw [hend] at hh ⊢
    exact edge_33861 (n - 33861) h (by omega) hh
  by_cases hn_27 : n < 33909
  · have hend : n = 33885 + (n - 33885) := by omega
    rw [hend] at hh ⊢
    exact edge_33885 (n - 33885) h (by omega) hh
  by_cases hn_28 : n < 33933
  · have hend : n = 33909 + (n - 33909) := by omega
    rw [hend] at hh ⊢
    exact edge_33909 (n - 33909) h (by omega) hh
  by_cases hn_29 : n < 33957
  · have hend : n = 33933 + (n - 33933) := by omega
    rw [hend] at hh ⊢
    exact edge_33933 (n - 33933) h (by omega) hh
  by_cases hn_30 : n < 33981
  · have hend : n = 33957 + (n - 33957) := by omega
    rw [hend] at hh ⊢
    exact edge_33957 (n - 33957) h (by omega) hh
  by_cases hn_31 : n < 34005
  · have hend : n = 33981 + (n - 33981) := by omega
    rw [hend] at hh ⊢
    exact edge_33981 (n - 33981) h (by omega) hh
  by_cases hn_32 : n < 34029
  · have hend : n = 34005 + (n - 34005) := by omega
    rw [hend] at hh ⊢
    exact edge_34005 (n - 34005) h (by omega) hh
  by_cases hn_33 : n < 34053
  · have hend : n = 34029 + (n - 34029) := by omega
    rw [hend] at hh ⊢
    exact edge_34029 (n - 34029) h (by omega) hh
  by_cases hn_34 : n < 34077
  · have hend : n = 34053 + (n - 34053) := by omega
    rw [hend] at hh ⊢
    exact edge_34053 (n - 34053) h (by omega) hh
  by_cases hn_35 : n < 34101
  · have hend : n = 34077 + (n - 34077) := by omega
    rw [hend] at hh ⊢
    exact edge_34077 (n - 34077) h (by omega) hh
  by_cases hn_36 : n < 34125
  · have hend : n = 34101 + (n - 34101) := by omega
    rw [hend] at hh ⊢
    exact edge_34101 (n - 34101) h (by omega) hh
  by_cases hn_37 : n < 34149
  · have hend : n = 34125 + (n - 34125) := by omega
    rw [hend] at hh ⊢
    exact edge_34125 (n - 34125) h (by omega) hh
  by_cases hn_38 : n < 34173
  · have hend : n = 34149 + (n - 34149) := by omega
    rw [hend] at hh ⊢
    exact edge_34149 (n - 34149) h (by omega) hh
  by_cases hn_39 : n < 34197
  · have hend : n = 34173 + (n - 34173) := by omega
    rw [hend] at hh ⊢
    exact edge_34173 (n - 34173) h (by omega) hh
  by_cases hn_40 : n < 34221
  · have hend : n = 34197 + (n - 34197) := by omega
    rw [hend] at hh ⊢
    exact edge_34197 (n - 34197) h (by omega) hh
  by_cases hn_41 : n < 34245
  · have hend : n = 34221 + (n - 34221) := by omega
    rw [hend] at hh ⊢
    exact edge_34221 (n - 34221) h (by omega) hh
  have hend : n = 34245 + (n - 34245) := by omega
  rw [hend] at hh ⊢
  exact edge_34245 (n - 34245) h (by omega) hh

set_option maxRecDepth 50000 in
lemma record_start : hasHeight 33237 244868 :=
  hit_sound (n := 33237) (k := 129759) (h := 244868) rfl

set_option maxRecDepth 50000 in
lemma hit_bool_1022 : hitCheck 1022 3830 7270 = true := rfl

lemma hit_1022 : hasHeight 1022 7270 := hit_sound hit_bool_1022

set_option maxRecDepth 50000 in
lemma hit_bool_1023 : hitCheck 1023 3940 7452 = true := rfl

lemma hit_1023 : hasHeight 1023 7452 := hit_sound hit_bool_1023

lemma broken_1022 : broken 1022 :=
  broken_of_heights hit_1022 hit_1023 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_2012 : hitCheck 2012 7802 14738 = true := rfl

lemma hit_2012 : hasHeight 2012 14738 := hit_sound hit_bool_2012

set_option maxRecDepth 50000 in
lemma hit_bool_2013 : hitCheck 2013 8118 15256 = true := rfl

lemma hit_2013 : hasHeight 2013 15256 := hit_sound hit_bool_2013

lemma broken_2012 : broken 2012 :=
  broken_of_heights hit_2012 hit_2013 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_3042 : hitCheck 3042 11644 22034 = true := rfl

lemma hit_3042 : hasHeight 3042 22034 := hit_sound hit_bool_3042

set_option maxRecDepth 50000 in
lemma hit_bool_3043 : hitCheck 3043 11093 21138 = true := rfl

lemma hit_3043 : hasHeight 3043 21138 := hit_sound hit_bool_3043

lemma broken_3042 : broken 3042 :=
  broken_of_heights hit_3042 hit_3043 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_3904 : hitCheck 3904 15245 28769 = true := rfl

lemma hit_3904 : hasHeight 3904 28769 := hit_sound hit_bool_3904

set_option maxRecDepth 50000 in
lemma hit_bool_3905 : hitCheck 3905 15572 29305 = true := rfl

lemma hit_3905 : hasHeight 3905 29305 := hit_sound hit_bool_3905

lemma broken_3904 : broken 3904 :=
  broken_of_heights hit_3904 hit_3905 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_4934 : hitCheck 4934 17445 33387 = true := rfl

lemma hit_4934 : hasHeight 4934 33387 := hit_sound hit_bool_4934

set_option maxRecDepth 50000 in
lemma hit_bool_4935 : hitCheck 4935 18956 35854 = true := rfl

lemma hit_4935 : hasHeight 4935 35854 := hit_sound hit_bool_4935

lemma broken_4934 : broken 4934 :=
  broken_of_heights hit_4934 hit_4935 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_5956 : hitCheck 5956 22352 42412 = true := rfl

lemma hit_5956 : hasHeight 5956 42412 := hit_sound hit_bool_5956

set_option maxRecDepth 50000 in
lemma hit_bool_5957 : hitCheck 5957 24665 46187 = true := rfl

lemma hit_5957 : hasHeight 5957 46187 := hit_sound hit_bool_5957

lemma broken_5956 : broken 5956 :=
  broken_of_heights hit_5956 hit_5957 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_6494 : hitCheck 6494 24685 46755 = true := rfl

lemma hit_6494 : hasHeight 6494 46755 := hit_sound hit_bool_6494

set_option maxRecDepth 50000 in
lemma hit_bool_6495 : hitCheck 6495 25738 48475 = true := rfl

lemma hit_6495 : hasHeight 6495 48475 := hit_sound hit_bool_6495

lemma broken_6494 : broken 6494 :=
  broken_of_heights hit_6494 hit_6495 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_7386 : hitCheck 7386 27183 51721 = true := rfl

lemma hit_7386 : hasHeight 7386 51721 := hit_sound hit_bool_7386

set_option maxRecDepth 50000 in
lemma hit_bool_7387 : hitCheck 7387 28843 54431 = true := rfl

lemma hit_7387 : hasHeight 7387 54431 := hit_sound hit_bool_7387

lemma broken_7386 : broken 7386 :=
  broken_of_heights hit_7386 hit_7387 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_8226 : hitCheck 8226 31372 59393 = true := rfl

lemma hit_8226 : hasHeight 8226 59393 := hit_sound hit_bool_8226

set_option maxRecDepth 50000 in
lemma hit_bool_8227 : hitCheck 8227 31669 59880 = true := rfl

lemma hit_8227 : hasHeight 8227 59880 := hit_sound hit_bool_8227

lemma broken_8226 : broken 8226 :=
  broken_of_heights hit_8226 hit_8227 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_9238 : hitCheck 9238 34114 64877 = true := rfl

lemma hit_9238 : hasHeight 9238 64877 := hit_sound hit_bool_9238

set_option maxRecDepth 50000 in
lemma hit_bool_9239 : hitCheck 9239 36668 69045 = true := rfl

lemma hit_9239 : hasHeight 9239 69045 := hit_sound hit_bool_9239

lemma broken_9238 : broken 9238 :=
  broken_of_heights hit_9238 hit_9239 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_10148 : hitCheck 10148 38246 72526 = true := rfl

lemma hit_10148 : hasHeight 10148 72526 := hit_sound hit_bool_10148

set_option maxRecDepth 50000 in
lemma hit_bool_10149 : hitCheck 10149 40448 76120 = true := rfl

lemma hit_10149 : hasHeight 10149 76120 := hit_sound hit_bool_10149

lemma broken_10148 : broken 10148 :=
  broken_of_heights hit_10148 hit_10149 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_11178 : hitCheck 11178 41755 79279 = true := rfl

lemma hit_11178 : hasHeight 11178 79279 := hit_sound hit_bool_11178

set_option maxRecDepth 50000 in
lemma hit_bool_11179 : hitCheck 11179 43445 82038 = true := rfl

lemma hit_11179 : hasHeight 11179 82038 := hit_sound hit_bool_11179

lemma broken_11178 : broken 11178 :=
  broken_of_heights hit_11178 hit_11179 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_11998 : hitCheck 11998 43947 83674 = true := rfl

lemma hit_11998 : hasHeight 11998 83674 := hit_sound hit_bool_11998

set_option maxRecDepth 50000 in
lemma hit_bool_11999 : hitCheck 11999 45585 86348 = true := rfl

lemma hit_11999 : hasHeight 11999 86348 := hit_sound hit_bool_11999

lemma broken_11998 : broken 11998 :=
  broken_of_heights hit_11998 hit_11999 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_13024 : hitCheck 13024 50084 94709 = true := rfl

lemma hit_13024 : hasHeight 13024 94709 := hit_sound hit_bool_13024

set_option maxRecDepth 50000 in
lemma hit_bool_13025 : hitCheck 13025 49549 93839 = true := rfl

lemma hit_13025 : hasHeight 13025 93839 := hit_sound hit_bool_13025

lemma broken_13024 : broken 13024 :=
  broken_of_heights hit_13024 hit_13025 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_13988 : hitCheck 13988 53818 101763 = true := rfl

lemma hit_13988 : hasHeight 13988 101763 := hit_sound hit_bool_13988

set_option maxRecDepth 50000 in
lemma hit_bool_13989 : hitCheck 13989 55464 104450 = true := rfl

lemma hit_13989 : hasHeight 13989 104450 := hit_sound hit_bool_13989

lemma broken_13988 : broken 13988 :=
  broken_of_heights hit_13988 hit_13989 (by decide)

def hit_state_14714_0 : Nat := 0x260747aa82df8b3fb349e8512bfd9601356abe25f2b5fec705e8289ef4c764cbd5402bc0a4416c5f41ed6aaf47b606aca9ab2e142eb64d569e2295cfca88132a8ce0d73aab6837a8d7d007eb7f4f994ef40e026a06d5834c6595820525b13ec9e5bcb3b0492efc75ea37e45ae9d62becd5c6f3ee2f2b9b973ad344b6ebb34aeb4ae9bb9b3620531029ebdf3eb3f2066d172a351f2978abb182d6ec6ccb95ea480d33312d7016ff25de53a91ed9343a1e7411b5a1fc50901655bc0fb87d354191496d177eda5603709a17642e77551b246e824efbb08506e551ca843914d3e6925832dfd992a9ef689cb25d9e6678a85930b8ae2135f440cf4aa2cab764f7e0da5503b9f6eccadcfd4d3d75914e604b01328e8073e098e8056eaf9c69199887e77906b160acf52a2bdd195dc0a917303c79179b49158ecddf1afa0a890671c87f6fda46a0c090680d7d94eedde724e4a3e1626b80778d2359ac8fe9c9a544b18f3619edaccbfd050bc545fa8aef6bd1912b162301f64040041b6eea5ad2f6dee4bfc082facededbbbbe63f8cd3e5b6ad92a50cb2de15e8f93b298928be5492a99ea5b9e95aa808da8c0afbc02dee8d7767dc54f3db8e3e62426e368550663f01fecf05ac6865c984c368ed556eb2bf19dcde6e4dc44849ccbc6e4951eceec29027c8a10a379533fb89aec37912082278bcab0a049be85a395df115eafcf72e56ca832e11278f18ce8fc1c9f7667e3afb409c42e7e810e15cec4f5b40a76e2c5a4697a087f3e14d6c558093517d28a285b61e3fe5892b82ed21b1a32279929c04d9526da11d33f5dbdeada6989c451ca93b4cef88df391755b1724920e3de9fbbdabf17d791fbbf2396bbd1aab62dad272ec64fe2da4c399f418feac90a845811dd93e4d85005775fbce7f313d92bc4747eb19a2dbec44801dc724ab838d9461f8f4a2fbbb9b07bfaf310ee986ba25cc95c36952a5f4354a20127ef51b220bfc4703a31bcc445322e1c8f325ec7fb2b0a909355aec550fed4d851a17bc667c7af5d169ea11b86dbf4f516a6d7ddc4a1eca009d383d7ba1f4819f83f7a2836efa609651812c7624bf7c2898b27f5d6e4e660f4a8f9972a92765a4ccb0e4852c74776df231b8788981c1ca686757be63d6388c90094eb9c6e7ab628ea1c4ee0f034c772f0513d98f4120796f080c3bfa379bd3ff19103ff6a0f2ef98ee9568ae8f08279b15cab5696c4ab0cf37a0fae703e1a821e7c19c040ea2a60ccd8978c2014350a09df0122febad449faae27b62042d0d601e4692cdaffe5ed14baa3b38043f1a2e4c8331838ab17e3a52297309d112f94501c926208a1571473aa438d7aadc234a727df5498261015b513f617c52c2e490df494221209dcbfaa5e659aad6f31f9b3e6814065e2c280beab1cbf96ec1cc43c0c1669e78ec9636cd15fff4321a4c334aed8c4b1eb7e6cad90c20e198d728be3f0fbfe87f3f08b208c5fb068802652d3dad88064a4cd8f5fdd4ac60cac035b5080d9a5945496102f240610a177a00c9fb3cbac62333bfb582312d466042b022012bda0ee85fe61c5284fb467b80fc7f58eca37669b84957308192073e6feebefe656fc7cf6e633e2daa26180aaf8d10b40f5ba83bf8af0d2e351b213a900ba3c9410e9501ae5fe8865ab3fa85b4b7b150d22bb861cec0b70206b4af9a91bb619d5be09bc2bb2f1c0b2bb6243a8f65da8261baf6d03df2b7d77c72894f33bc0ea84bc6dbabdadd44429a6eaa2dee27babd357aa367b936990cafcaa449fccbfc23e8566f44284d39f20e628beb909c8710c85cb58273608bf3145fadd852d2b58fbff7e30978c0b0b675e4a2049c287e0fd1b1b3d41271c879fd623bf835fa47c35b5741c080024344f76b710f

set_option maxRecDepth 50000 in
lemma hit_part_14714_0 : endpointCheck 14714 4096 28168 hit_state_14714_0 = true := rfl

lemma hit_path_14714_0 : repeatCollatz 28168 (2^14714+1) = hit_state_14714_0 :=
  start_path (n := 14714) (k := 4096) (a := 28168) hit_part_14714_0

def hit_state_14714_1 : Nat := 0xdb91478ce4c8711b130f34f117087346c05e5ff630b84543501b7bffbd54f4a60ff69477058be1831997861b8aa2526f28a4f1acd46d15b06385637f654b3d6a3d4d7a304cfb34f6fe8b802d93d4fa120f430403a9539b5a21a97844d44b778c235fcda64c115b9102c2995385d097e284b32615fba74c7ef34d6c93f0b305b960cd7ba6295703e373a48b8455f24a986f81a42e27ffedfa9ad271c3201b6fabb1e5ccbab35da3327bdb76a49140334cee8f6d9d261e8d36d60cb0d99975e3f25257588d8320e4023c19b49c060a6ea7f537e1e9f9c67e8cfeffffc05e29df1122f5ef343ea0116aafeda2429417f037f26d191dfb2149c64633c0eec723c06266420e7f3ae899bf9d9a875d5bf10ac465934dbc9090b803091d2e7cde1b394cd825dfdba7c53cd341da7c8e8b237c720d3d7911ae52a266a9935a389593a5e638a6136987e0e82625c3136ffdb27c81b4f06a2f12f7ae5876f4f4c838cae1a8b3469cfafe76ae9a3be21c32cc0b7e05f3cdb92fc952ba3a27378145174e2595379488fdbc176694273877d1ae73faeef55c355cfd09011e5291d1cf19402d01a8eaee347bd76c7262c730d68ec0eafb178cf01c665d7a9d03696fd59a5ad10ecf07225119faec9b1fe8ac4b8e9e6260bdcbd7ca49db1c09c7fe3b62332e442ae02ada0dc97983ae829731c72538ee5cad4c5f122fd1b40afe128103754646eef11d825a29db731bf9a63e3b7d524dd04d728f940a61715fb079530b4f341cf8fb12d9d17c0c34ef2ee29b5c33a45a2853a8f06814a8737633aed4e62776655dd49dece72e13267633b1a6287c27174bcec7cedb7f391592045e1d34e98b67c2a269d71bfed44fc0e1dd1aca4ce179a3c91f7d12a9e753da1c8a993a9255b3a18be0fe8aeb22b0c308135e88fa769b018deab29e1dbc5526c4c64b30c68cd0112f3735ed876e98fe447e3b63f639d0883ada2b77b6bc385b31a8f41cc49d710503db34a19978cd96989ee7027e70c12c37816b49fca4b774f3142b688e2486b94984446da57a3809a40f6c350c44258eb1230c98122c094533937fa22fc743bd2746ffb04a76b901d0a8f16da7ca5fb0bd4faab42d9b42c2ac4f05aa297bc8e63136de8411dde6fce560a8a56ca34021b05589d2be5277ceccdcd6a223b48363cd0b0dc10d1ebef233a7461dd98e19c3418bde3ea4d82c69f8a13d4da2da8f0010d4219e3986d2291374f06ac4eebb864e5a25fa8a9468a11abd2c8eacbd7729cf971f3242fffd4cb8e77356c8923e9b8423e1802b2b035512364a021a287da640d753c8371842f2f9a159485b901322ef2bd34b8ac11e53a1d967a390856a18eb6907595b92347ac5240ce5923039f40a5ec073cf44f3eae2f01c1702f7c09906e2d3ddd6ea11095c1e004e615fe356475a2635d32c92d0571fa919c47ae0f89ced4c7471bdc20647965d4f9afd7f18d8614bd39259885584bc1e2cefbca491522636fadc6b126ac4c62daf49e3eb9983a4ce2188209509e38232231a933ebb14aad9730f975694c2a57407817ceafa9af93e7aba6239413110ca85a667efd512c6c336cd45bc5c6dacc9d2b6d4a74496d9a1a82e1b4029db29563685f74cb29a1408c42d65a3f0b868fcb3354ab7c8f7b793218c2b334ea2a9fa03a3af75f4763a0e6efc8dcc18ba25d83ca61a288733e19c013f86bad917d712e24e6d7664778be3921ab6311f0997c158bdb

set_option maxRecDepth 50000 in
lemma hit_part_14714_1 : tailCheck 4096 hit_state_14714_0 6109 hit_state_14714_1 = true := rfl

lemma hit_path_14714_1 : repeatCollatz 34277 (2^14714+1) = hit_state_14714_1 :=
  extend_path (n := 14714) (a := 28168) (k := 4096) (b := 6109)
    hit_path_14714_0 hit_part_14714_1

def hit_state_14714_2 : Nat := 0x53a5866969dbfd34d475d0028b495a671e1a9aa0677f1e370b41463b55b803e540ad0507c81cfe763eb67951bae7d9fe2f6b8a77297ab165069fa276ead0a6d62346812abf0c40c1fdcd6e4db9358639e0788da6a72b7c6719afe844f1614d4042f0575e240300d274d9ca9f8a4ecd42ecd9ac959b405e04929a9bdde510c513fe0a49d1f9929e6c086b9c99e86de61035185a97ce8a48c0ee7154710a257fb75fb2ec9ae2af29038bd4db87f088e97103c34ae37bc17fe4dfe255cb385a4cc8416f74a5e83547d00c0107b65efc3f8514f30b05065473a422a858b7b05230d054170ff2893a5c094cf14a07c8279a983a67de0bfcbc780da84610928d340c0abd476b69fffafe53fb865d39cb3160c86894d4d5f7e9e91e711711df69b97025d923d34bb701942835fcd0c035a583fbd762ea8ec1ce1b4f71102c1c5f750205ddcd6e58145cdf26d63ccf336f1ec378f61cbe2c8e758d7934e7ae8765ccfa057358e0227d76fc5da21046e177b11f1ec53dda078e6ae8f06a7514711f9015e05ff402bc81debf0ea73d3cbae551b5b5b23c767b526168f42a7acde0e92960899da0ec3b071333ebf7b8c05b94f062189471991e71bb7de1170515ad3a3cc51f6cbf60e7d866b19bc7d44a4a8ad4c666eb727e41228513b23c01b9ed8977785b2f96a020249fcb616f0228b440529930e500dcf5a3124b7532eb6e4770b8696c9a6242edd009f130aaeb5d758703585475c0e097f3e97119d1fe990fa28bb62c5facc5dd5a0001713848f1c5067bb255f99799d6c7fb9681fcb5e0b6e745d270e857aa52395e918e9e76cb7701f444e43e34654f0ccd54adb387a85ede6eea723f0eb7a109d236ab15620909c1e9f772aba840368ba262c1e80a3c29eb579f8c5307ab0326b31a5292f86062d08c0eb102c9cd4869d851fa2341f606dafce6a49ebc14a6a119bc2c30e771afe86dcbd3e369440fca5e9778f3c0c7d90ae323bb694c886c6fe78603af33a3f2ee0712878baabde6bd43a5668552592221d64d10247dc7cbb24560e19fcdac797b803f50c0ca2ab9cc56836e6cef2cad88505a0598353576686c8d656a08b94b58a0ca07be4468eb6a511c3748caa445389d7fadfd6a7dd9b5ea8b2babeaac005581cc0c9f00f714fdec0822fce3e0ac226e84a3dee55f14bcd6306d01d49a469fe311b1776972c7b8639f368b69e3db2fa0b6b17bf1016f802d9b07168eee46ab694768806f35145396b76dd808a4ba54f4b65416f683c4466dee6a2a05f33365aac9ad8703ca2d5443b008404a024b5a70b31840b061ffa047cbea5d7c0746d7581060a2e0c3adb3b15e8ac1b4cc4ea344d625de624f7d8c7e5ec0dc57ccc96c4f6cc3b7748fc6ae2190d74fd44f4bc84fa4b45d47a5cbc165671ea77b0b1b555c89320d930862051371e38aac48f5938ae20746d16ef544d25165d2b07302fff26c50065e07ff1e5f6831029f157c0fcf9ad134b193534e000b8514523cee71cc41407bce028cfbbee7877563d191b9d7cf96f7e676c13c9bd4aa2155e45f3bbfba590a69bca854be739f18c7be4262a66db10c9a14dd1e96

set_option maxRecDepth 50000 in
lemma hit_part_14714_2 : tailCheck 4096 hit_state_14714_1 6157 hit_state_14714_2 = true := rfl

lemma hit_path_14714_2 : repeatCollatz 40434 (2^14714+1) = hit_state_14714_2 :=
  extend_path (n := 14714) (a := 34277) (k := 4096) (b := 6157)
    hit_path_14714_1 hit_part_14714_2

def hit_state_14714_3 : Nat := 0x7c50bdefcb1eb207d69822b8f73e5c6734ee5341125d7eba2eb52be3117380d0b3e7df4596c7e2fc6c18071b52b73d6e98eb5ed2e28389b1d39fa0750b10aeedfcf928d532471fe090b674119ce8199b0272de0ef850c718b86c267fe7773cf55a525825275349de3e28e5e3215c9889b54b40e2b18a00d7f1a3cc2809fe9816737e1d5d57e23e4ca06a04076e4db058dd28b11919448c6f59de7d074444329187c2998fdddeb1ad7246bd3d695985c63dea15b36aeb1fbc043d0e73f9447e4abd44a677d854832720c9ecf8444d87491aa706479e54e153f3ce4a88ad061291470db75f59e1133de97120eaf75ad01371bbc3532655665b24312b24645af57105e9cd22868ce8185b41335bc8c171b1fc1cdc9472bfeaf2e7c20dc18548e6c169d37eab84a5a93ea7befa1a9211c4acd9ec8984e3a747806488f73b1452a6456ab4ca8d9308908de44b066e80fa91d77632bf689dc528a88a5ee06e0600cac60453c4d6d8e22a18582131cdaa3aaaf3291f7f709361d90d54c3404aea6bb5461402f36429d5bb64a7d0cdab358e586c5ee7b31777943d12a8893774c45179baf4302fcf86a66dc237c4f21c5cc4c2d0b18a26afe4f0be64e43c766a3148a15ffa16a855cac4064129685647a4f8f3bbc928681353f8da6b0e825efb3cd7c9ee53e9cb3a38a41ec3521dac09ccaa918dbcec1bb3d9a5f0ed16a88e4d0bf63d2b6fec162809f789183c204f05706077866d92e4035b2f6feb6a16d71ef0999e0bc05977cba68f89fa9e22031e5476d6147b01f667abf453f54780ea5a948cad5e6611df7cfa2d1bdb5668fe94ab5310354fa31c33c5e7910437280572b18752eef7b1e2d29075862ebd66f1cb6af21aa0b6097b967a653db215a67cc71a3be52d6f4e9544917730e7bc18a16a1ad510ebaa3c0ce470731e503dd0d9a2e92f02661fec5fa39376cb9d95a387314e9c11351a1e641560e9cdbb689957da1afb19de00e05337c04cb828be89a4c698b38630525499918cbcf16aa73aa0f9e668bf98bebe139b6cc4d5d8e6b00ae5c2842b1ab66058b32cd3ef55f3a9f233789782c2a5cdb96732fa88d69fb7120b25af01b648ab1445e328ded5883853121faac7f6de1c1d5efeace9073cf64ead5791023fabbea3cb8caeb637037ee58b506a9d44328c23a604f5e769e389784e85f99a98e1e421e8ab0a372143517ee568df717a4af35442a9c543daa6b40ea7c106c2f00c6133d84612600101b9aeed2d307a0069439199c3bb5a862895e7227b647c52a4713c02443762b7fe2d87afc877f83c3741e3c74eadb981c9fde24f1779acc98d036661ce1c5b85bf910e33c17ae15d8891d48216f219a703340482b026bb891bae0c3db79a6a38fcb7a060c146e08ebd5afeb3b2c15a3a63a536acadfd58190a32c9e0e6a4cfbb4836aa97b95cdd1e17f82fa8

set_option maxRecDepth 50000 in
lemma hit_part_14714_3 : tailCheck 4096 hit_state_14714_2 6186 hit_state_14714_3 = true := rfl

lemma hit_path_14714_3 : repeatCollatz 46620 (2^14714+1) = hit_state_14714_3 :=
  extend_path (n := 14714) (a := 40434) (k := 4096) (b := 6186)
    hit_path_14714_2 hit_part_14714_3

def hit_state_14714_4 : Nat := 0x1275403048d3de720db30918af0820815e32ea33a6b88cd66139e89acedcaf8a504e8b7537f853e35a0c60bc5f9949b116cdc47b10056aada38a8ebb40a3a2ed8bb4f781ce67dabedf42d1eff4d85d6645039a100c0ac9271c8d1250490a8f69270445c3ec45d4e33f1c7257752dbc1967ba14034b868b7cb2b9025d8dfac6d79ad401b451fbf0b8dc5251fdd439ace92b8e8a319211c3e1a4581acac2a1e813060e9d20867ce0102ed93926c062dd470bede448a9e56b9e7af64913568656f50e0c83ab6abd6fc923280f1bfb09c9be361e11b52371fc46ffd3313073b73f77b61fc7268f2dc1a3288bb5de548cd9130db32dd225ac7d3bdaf9ed55a3fde543ee734fea6922b0ba6cc3f73e1f19d5f6f66f632c8200187d3425f3e40cbe28c99206e4548a8fd15ffcae17ca89b9016a4755850ae0c79384c40490a3f1f024e1f42ef194f7a4360c3d50642b98b9756e0aaabbb4de39e1b8b44d31cdb6aebada08930c2e8524b20f35ecfd43a2468caa2ba7775603c9aa42947d4acc651c4857cfccb0647589a3c0a8bc8579972287571356b9d82c13f19acfab6fcbc35f4b21df0d1c8db58758d53de6d77e95696234ea2b7982976a01a3ff196693aff75db64f8bd93452228cadb4401c34ee8d0b4c61145f967d707294dc54b61599a9d5a757c871151d205a82dc48f0824778647ca5c537512e4007949a3952a9a9bb14bf8e29731a6e931cfe61592b3285baaf1069c22cd452488e586ec0cae42f98eba46fa751f042a33b6d2b2542facdac73d6fda7315d8dd246f726362a456a00ad7e18d71c2ebd88c981711a7a07b1058fa6deaf4995bfc390a47372ef8875b02c85299bcebf15ea2e4efc24ca6c0895cd3e949fdaf7243dbb9a6176404807dceafe8767d958eabac145d530ba454f8bdba15eee022cb01e601b3d1c0f25d1ed12525d01ebdf4d539da49e902fbac8763fe00d583e263390ffc7507911b47543944040faf96d1d4025a89a695efe7646476b90438182a978f7378111224f2b7826e690240c9d5b4242464387709618d5d6273bfd413f5aa282c9c09706a6de19c7b19ad9765672b0e81fdedef53141d195fc85f47a920d859277a2dcc5b00ae4de1fcc0c004a36905eedb1a7c06d37870a9605ca0dc637bd7f08d0ccd3dac30710c1a713bee9e596427f076af3264538bd9c16b315cbf2e669c8512ce45903d097f5397697643d8b9017923db3fffbbbb6cb9be412b083c9f3d49ed036f90dd70632903c2fc3e93ca37f292928554d50f340aff144dd0e36810ac4b

set_option maxRecDepth 50000 in
lemma hit_part_14714_4 : tailCheck 4096 hit_state_14714_3 6141 hit_state_14714_4 = true := rfl

lemma hit_path_14714_4 : repeatCollatz 52761 (2^14714+1) = hit_state_14714_4 :=
  extend_path (n := 14714) (a := 46620) (k := 4096) (b := 6141)
    hit_path_14714_3 hit_part_14714_4

def hit_state_14714_5 : Nat := 0x12011f8cfd13ef6136fa9c6d30d1e8a9317122c5e134305b81a24455d56277b7d8ba576feb0d0aa3d00ce3a23d6d940394c716b9dd8118df15f58d594ab63ae4e326af754ab865a4f4b386ff252af0e7293a7953f6d49171776857983f4941db12ecbd78946347313ee5e4a72ee96c397ca62aaeb1a0fd61c79c56d6858467708dde93717bfea2a534455e099ff251876d79db9f97b11b481725814e30e9c8be533c085dbdab986d48e385b373d5910a9c5a9d90db431332e95292e61080d5648d16fe13b5e8797bac220a524f73d51203991bca2863df5deed347a00fdde083c0563f843335acb077313624f24153ec29591701238f978fd6e17e419d584e70d308ba4f4a6ad63b8bfa477a3cd3e64f89d856509591b17ec04182a6efaaa7450efd32ce3083dcbae9b819333915b894303874de05dbe9916a54778981b8309bdf0826997b2c35ecac78a3946b07e56811a22b7e02aa5caad6a100892440eb754734cacd07999d7a1c0170175b7d26e7fafe4d31ea2c3656a91f90dd027a9993a1d52193788bab88e658a9d16092688c851985cf0647eac194e4a165a86cf7a4d6eb0918b798f8a90cd0069fb47e3dc6a63e6591da6e9f385df95257fc0e4c303d96abceffc5b1b5b24705c94ab5e67d355d6138c84586a4f35894804bf46fff9ca6f0fd8706fb99e977729f36a67664f107a25780d993557b875f539b7de9a1c0aea81b0268eaf11581f8fe39db75b76984873c169af3c95a3768cef8343fb2faf2137dc3155f9314991c791d00b168b8c0d63667aeef15800aec8869a2dc4087c8f2da65ec6f9ec6c23d8fdbbe339863c43518cb3ddf9e879296076291844da5850f6de66a1f355ebb067bab9a8da82eb2ef12200d3a3c49a19ca22038422417460e44b961305fe8e31ff6f5ecf619812f317470e3886ed25cc564b27233cefc48049e7e35ed3681018900c729bd531c0f47615393d9b2d5559e5ec2775bea7a45ca5bdba3dae65fea44a9243cb0991cbcdf845fe27463fa6649805ae6440c5f800cd4c6743463a93191e6b0def819c2f5db100925b39add68f7e911266e53566a9bf0d68c81b5c778244ddf39223eefa179c3f17e36f6495c42e72b54672241e7775a2fbad3614bf8f

set_option maxRecDepth 50000 in
lemma hit_part_14714_5 : tailCheck 4096 hit_state_14714_4 6120 hit_state_14714_5 = true := rfl

lemma hit_path_14714_5 : repeatCollatz 58881 (2^14714+1) = hit_state_14714_5 :=
  extend_path (n := 14714) (a := 52761) (k := 4096) (b := 6120)
    hit_path_14714_4 hit_part_14714_5

def hit_state_14714_6 : Nat := 0xf05208e9546fb499fd5d5f191c10e5ca06a9b0c47c5477f46a1ee2e3367e0cb1cf93c1cf0774b1c6dc2e02749900f4570d705943c707ac352ff6ecdcc0ed7aa86b3649386329ebc7f0e2a7aab02b009e8f870e1bbddd33062ce3356d08ea43bf83d3bd67cd97ba523c00127253ca66d2beef8caad857dd018a14adaf40d789f47d0ca6eb0e85ceb803c83663e082edb57f9a89356298817f556bb444572732b265c8befbce043c96ba8d707984866f98c9796b3c15f7e2e68de5019b7a00c34a264afe2fafc2ed071f62f822166a3d30fec5ff1aadeb1cabefe6b4bda449b6ba62f2d89ff888ea57790a1d1b3c0f895feac3c4c18de3c41509593bf0e299aedd44980b2510f03797daa1a67d30bb9ea84b840619ae9708f6b04f18a8c75c830f303a0da01fb57f5b3f234b854ddcfdba9d012b9a620ee35a5ad0f2f5a5c888a956444b87fcfc05cbe83dfd50d6c90d46ed02404daab19c7ba15f178ae05fc7338fc0e93fa80d4f7acecdd15daec0ddcbbce0cc7491680034ebf285addde36360c41a52946a3dfcf5df9143bbc6630737c0e0605b5c29a8d0ce4a76fcdb90b50973053712cb7bfbb216a1d14d337e1d0f7eee28f4fa35ea3b8c590a4137f151c70a0f139853115ba349471399634cadf8c6138af44d1268551c90245bc212a0312b79139ce5d0e8358534ea5b05ff6c124cac9f7bcba0e4cad40e3f76d045f183a6986d4bc44aa9c2937c88048a29d17f88dda0dfff9f2715726b35fff5348b211d161a08f30162d956b9aaabfb8ce4aa026f5431d1e5d376c1cba624e412029d9f68817e8cf820e3ce92111efd01423bcf433ea85ffdc74dcf259781b50f7e980f302bbab763af2b5eba29da78c210433588ef6c85c770087358fd06ff83758677899830870b94891dfc805544e9f9a65fcc72906856bfe8d535207cd53e6bec4f51a2900d531a256d5c8ab77f4327599185e353b422628016525106a1aa

set_option maxRecDepth 50000 in
lemma hit_part_14714_6 : tailCheck 4096 hit_state_14714_5 6135 hit_state_14714_6 = true := rfl

lemma hit_path_14714_6 : repeatCollatz 65016 (2^14714+1) = hit_state_14714_6 :=
  extend_path (n := 14714) (a := 58881) (k := 4096) (b := 6135)
    hit_path_14714_5 hit_part_14714_6

def hit_state_14714_7 : Nat := 0x39467c702a666fc9d2d8b10929041a11c7748e0e3d5256f1e6ad8f5f2e268e5ba63dbaebb03aee6032bc6df63a660615f83c4a461b1c11f88499528b05beea80851c0b8d2e13a41b8eb9f68ca91f94788358a7165368f6b5ae4f30670be02e854fd67f31f9510b82765ba5bbef92a55b48114a81011131d60189c98117e14cba000d83ba84cf66b904196e93f5234b1df92912aee701884314c8b03eb2e5ab362503b0dc9fa022157e9d05f7358f96695324042e18e2afc99d1978e81723f2aa2760543edf11d0873cebab82d6cb1827308691db8566569b989b5a5a0eb3b6d239af0b3c32c0e96fa0153a8c82fb8a4ad2e4fc4b6398bae5d47371696be9960476e77e217bb500957e607bdaee55092add01798df7a1a31d3b95f2e0b3eba60d7dbd69633941624f99d557da11aa00f2656ac5bff9a82466c6234416a33f968e24d722a6ba51bc8129564fc40c86e820205db7197c3a1d2d075f9b24b181b7df1cca727c3b03795847b63347bae7e492e7f1a5aaa94801e35921d836379fb86855f2f8cb79a79e0ba52cafecb119fb32be3ef4a17838e620b860bff6a506907f881409538f8e4bc3f9205ff48f7fba1c4033d5883360a262ca1e47b7082e7bed7481a55d1df97c91e5b68eef4f3dda72064c9e0be532e341b2a7b4905ac1a2b75981cbc39a791ab231dbec9df4920f9f58ee6fa356d78f65edfc3320b2f2cc315daf1685d304a8d653c8dddbba2ee157934f93693ba0ca3147704bc23c856641b94002578d4835775f3eac998105c71eef784c9627cfe56bc734d59103d48c98ed8c787190657e3a8e07120bbf7ecc448000ffe61085eab435dbf5720448fab

set_option maxRecDepth 50000 in
lemma hit_part_14714_7 : tailCheck 4096 hit_state_14714_6 6202 hit_state_14714_7 = true := rfl

lemma hit_path_14714_7 : repeatCollatz 71218 (2^14714+1) = hit_state_14714_7 :=
  extend_path (n := 14714) (a := 65016) (k := 4096) (b := 6202)
    hit_path_14714_6 hit_part_14714_7

def hit_state_14714_8 : Nat := 0xa79a6cccf848ae90a3be9e1a7bd8ef2da050ac85b0ad0038e8bee55769d46904caf9e2dc905afe8364cfe346e52ff696f00917ef9f7d71f7bc6e34ec0217df1bcdeafa4690c319366e5b638bef324358538401e326b10fe57eebf58b32a155c67a8ea7009e189836d479014d970ded6610f86bce6b64c2834cc44bc2f56b6b7f5245365520e013df56f753963947668af0b96c2cb530383d8d00f607498af4e431fc4d16fda4b96694577d499f865a7541e890a23ac5f0dd1b3a6b10512e0ee5840060c1e790a2cb9009714179a9e2015d3403700e389386882336ff2abb12e72edb6bbb7716d75436f3039b2f87e8ae73ae63809359ebfa38412d383c1ea10ee17ae21c173dbb8958bd4f725a62a9933a3beed1f418f3ee1aa504869416d358afe471473463745156645dadcb14438412c9ce00e488099a4e66bd77a44331a0d28f2576e1365d725a61d43aca27658af199c8baaed37d251955aa03ab39e7fb33138bead869494e9f682fc89b9241680fbfe7e70908aeda49850dd56a574eb5b0a7de55b34091b80d43f22f28f0470e1397bf3d62ae737b97fca38bf179e9182fcd70b092628801e8a1c9dd667dae226e4b327084a3fba193cffcd1f80e4c09cb0c1ee9b0882e4dbee47f3638518d9718cfcfd748e9b97e09c9759510bd5d75c7d6237022ac9ba8b2daadcc15597ec1f

set_option maxRecDepth 50000 in
lemma hit_part_14714_8 : tailCheck 4096 hit_state_14714_7 6121 hit_state_14714_8 = true := rfl

lemma hit_path_14714_8 : repeatCollatz 77339 (2^14714+1) = hit_state_14714_8 :=
  extend_path (n := 14714) (a := 71218) (k := 4096) (b := 6121)
    hit_path_14714_7 hit_part_14714_8

def hit_state_14714_9 : Nat := 0x179f1eca0ab4a18a323a9d5313920d7997e639c92e5c94e4de7f257f29d8292266fcb6b93962e1240557305eab34239c867b6f26b4852732c4fcace5f4e5554d4ff11c01c975f3ed126fbebe65c92c7b87be8e79658877f5be000c71465a73237205baba91276f8f40c96ba7ba891d45c4150f277306960c76e284480e2ff9310a5e7ebb7dda67cd8dc37cfda888624c4a82a8293beb5fa0e61e53f7006af80f21021568f3a2f2b5036ac6599c2e6624d20596f31ebd721f14bb33a52520b7cc7f8c70da0bedff8f05660b0c87c4ee76b798783a2206ddfe43dab14afc434704255d3da45cdf1ca89caefacf6d111eee793c617da304e71fbcc81a1ea24fae60bed9d39b9b689b195118bc1008c8551e425909fb606bad952da9b8bf99fc0834e8d8cde2eea3348e5e35ce213df968dd4bb66c226497079e8447282597516ddfb041f59d532beb269ddc32e1f60bd8230f0b37ceb7ace747394d1c85db589ecbebc5c7dfe1953a3023cd364b2c7eb5f673a1d9219f71cc744c63f212b7c00b74fb308540cba3c1

set_option maxRecDepth 50000 in
lemma hit_part_14714_9 : tailCheck 4096 hit_state_14714_8 6146 hit_state_14714_9 = true := rfl

lemma hit_path_14714_9 : repeatCollatz 83485 (2^14714+1) = hit_state_14714_9 :=
  extend_path (n := 14714) (a := 77339) (k := 4096) (b := 6146)
    hit_path_14714_8 hit_part_14714_9

def hit_state_14714_10 : Nat := 0x59e32ac85e2ac61ba613cc738a25f0f3bb255a8d4c17d37a08d3d7f4c3b3781c59e369c37394262bc49ee16a81004845e02be746226cab661e269cc083abce787d3bc9a0430dde58b0d839590a74bb63b9e814166c35aac43f14c1a5907286c1b9bd582b32cfe8a6bccaa432e3c764ac872473efe039dcd389ab1040ccbca4e089e38d8c1a43e0a2e3f29ef4d6b34e151bc3c7b47986e73b182276dede212e20b6351ff579393f9c319efbc367df18232c4f4ebe984e84aca46822fa40d57e1a90607206dcb681f97137b082507fd082a3f96c5eca0c5e3c8bb5a70d33699caa2ef860271ca58d539a6d09ebd57637f556ff165447dfb618da7c33577ac18677bb3937438aa5d86c48c8f39c8f24eaaf314254990de4c0664cccdeb0907

set_option maxRecDepth 50000 in
lemma hit_part_14714_10 : tailCheck 4096 hit_state_14714_9 6149 hit_state_14714_10 = true := rfl

lemma hit_path_14714_10 : repeatCollatz 89634 (2^14714+1) = hit_state_14714_10 :=
  extend_path (n := 14714) (a := 83485) (k := 4096) (b := 6149)
    hit_path_14714_9 hit_part_14714_10

def hit_state_14714_11 : Nat := 0x6c00336baacbaddc9b93567896c7e18396881d271e9066b7a83cb8ed940b0651000de8627ad9c073e07ee2db702bdefd2c267ef64123733fac23e4c8f9a1a687033f8837e4fba85712e166467ef9c0e96d848364d9fbd830f0216f9f6853c2c591e7211ec97aeb9cd272ec83a168040e4c29e0ecdc33351bbb200da45f838ce5b53d25d0d1965d680bd84d97afb06d50b4c3f27db680a1bb59d1f983af9a4bff218e5ac7308f21829b373

set_option maxRecDepth 50000 in
lemma hit_part_14714_11 : tailCheck 4096 hit_state_14714_10 6100 hit_state_14714_11 = true := rfl

lemma hit_path_14714_11 : repeatCollatz 95734 (2^14714+1) = hit_state_14714_11 :=
  extend_path (n := 14714) (a := 89634) (k := 4096) (b := 6100)
    hit_path_14714_10 hit_part_14714_11

def hit_state_14714_12 : Nat := 0x48fe0e2eb3362727931b8ee2f07430b0be2a7324b6442d71ace3e9fe74eca7b00e841495da2894e2a89fc83c626356eeeeaf3f9d5134e91f

set_option maxRecDepth 50000 in
lemma hit_part_14714_12 : tailCheck 4096 hit_state_14714_11 6102 hit_state_14714_12 = true := rfl

lemma hit_path_14714_12 : repeatCollatz 101836 (2^14714+1) = hit_state_14714_12 :=
  extend_path (n := 14714) (a := 95734) (k := 4096) (b := 6102)
    hit_path_14714_11 hit_part_14714_12

set_option maxRecDepth 50000 in
lemma hit_part_14714_13 : tailCheck 2361 hit_state_14714_12 3571 8 = true := rfl

lemma hit_path_14714_13 : repeatCollatz 105407 (2^14714+1) = 8 :=
  extend_path (n := 14714) (a := 101836) (k := 2361) (b := 3571)
    hit_path_14714_12 hit_part_14714_13

lemma hit_14714 : hasHeight 14714 105410 :=
  hit_of_eight (n := 14714) (a := 105407) hit_path_14714_13

set_option maxRecDepth 50000 in
lemma hit_bool_14715 : hitCheck 14715 56995 107673 = true := rfl

lemma hit_14715 : hasHeight 14715 107673 := hit_sound hit_bool_14715

lemma broken_14714 : broken 14714 :=
  broken_of_heights hit_14714 hit_14715 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_15558 : hitCheck 15558 58871 111574 = true := rfl

lemma hit_15558 : hasHeight 15558 111574 := hit_sound hit_bool_15558

set_option maxRecDepth 50000 in
lemma hit_bool_15559 : hitCheck 15559 60794 114713 = true := rfl

lemma hit_15559 : hasHeight 15559 114713 := hit_sound hit_bool_15559

lemma broken_15558 : broken 15558 :=
  broken_of_heights hit_15558 hit_15559 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_16587 : hitCheck 16587 64614 121971 = true := rfl

lemma hit_16587 : hasHeight 16587 121971 := hit_sound hit_bool_16587

set_option maxRecDepth 50000 in
lemma hit_bool_16588 : hitCheck 16588 60795 115742 = true := rfl

lemma hit_16588 : hasHeight 16588 115742 := hit_sound hit_bool_16588

lemma broken_16587 : broken 16587 :=
  broken_of_heights hit_16587 hit_16588 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_17220 : hitCheck 17220 64615 122604 = true := rfl

lemma hit_17220 : hasHeight 17220 122604 := hit_sound hit_bool_17220

set_option maxRecDepth 50000 in
lemma hit_bool_17221 : hitCheck 17221 66050 124947 = true := rfl

lemma hit_17221 : hasHeight 17221 124947 := hit_sound hit_bool_17221

lemma broken_17220 : broken 17220 :=
  broken_of_heights hit_17220 hit_17221 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_17866 : hitCheck 17866 66051 125592 = true := rfl

lemma hit_17866 : hasHeight 17866 125592 := hit_sound hit_bool_17866

set_option maxRecDepth 50000 in
lemma hit_bool_17867 : hitCheck 17867 68524 129628 = true := rfl

lemma hit_17867 : hasHeight 17867 129628 := hit_sound hit_bool_17867

lemma broken_17866 : broken 17866 :=
  broken_of_heights hit_17866 hit_17867 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_18870 : hitCheck 18870 70118 133229 = true := rfl

lemma hit_18870 : hasHeight 18870 133229 := hit_sound hit_bool_18870

set_option maxRecDepth 50000 in
lemma hit_bool_18871 : hitCheck 18871 73526 138790 = true := rfl

lemma hit_18871 : hasHeight 18871 138790 := hit_sound hit_bool_18871

lemma broken_18870 : broken 18870 :=
  broken_of_heights hit_18870 hit_18871 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_19760 : hitCheck 19760 74754 141680 = true := rfl

lemma hit_19760 : hasHeight 19760 141680 := hit_sound hit_bool_19760

set_option maxRecDepth 50000 in
lemma hit_bool_19761 : hitCheck 19761 76276 144165 = true := rfl

lemma hit_19761 : hasHeight 19761 144165 := hit_sound hit_bool_19761

lemma broken_19760 : broken 19760 :=
  broken_of_heights hit_19760 hit_19761 (by decide)

def hit_state_20786_0 : Nat := 0x4ce248a4d072bf8c2a3e575d3c979381e51b2ea22cc7c028216d1b5ae68fdf9588d05e9865e626f32ca62ab1aeb724f37d9a1a24d25ef3ac6658644c1463f1fbf0b12ef78c45b86377939ecb1614d8186a0a281cd6de2f3cb7cb3d67a8da0495fe3593dac7c75eca56de8528f8581ef1f742f00b96b6cb9360596eaeb9d6a6880f7b3d6dac386588a7679cb25b9573e2e3b3d09db52c6cac25d9bc6ae77c47d701fed8623f11b3541cee4ca83de160a13e2049c823f09e338c6c26bc62567f811eaf17033c955c84961053f21e4cac3e725a6d67f12c79bebfe3fc1f8fa37b376aead19e38365923611c0e72952338f925616167bd26a2f6d09f25734104c6ebff422c455008cc10ba87a02d67793369106eadb4cb02931e4e4e30f4911e64ed8ff864a2799d94a39d1fb003f24deb9819cb0ecd13e8e1768932542a944c959d9bfb0a488d20235cd4261f971fcb289e36e0e18ff96b46415959fd036940f6d36b9bab3afe536e2229193c40e7f4624a10ff411d2985966f30a9948f3445e9cefee11c1845eb91285d909cd920a886deaa7fa6e0234bafeeee222441377ba91edc57563b8a733f236966700c9d44bb3b1bae72669d7c925172b5c6a9cc9409fbe831cc902590e24404f543a835e57568fc40beab814a400a50ececcccddcc37895055a8b7aa4a753faf7cde3b1baae68c1486393222a0c11d8a37d8370f713850dd7d237c58dc88fab771f351d22663e02fa05f398b228661410ff70fc1349c3f07994ce7c1c8af015482c20032ce49d69413b409257f8668f43512ef5477c6fefe28dd9ecc82226476b9389ea014220ab5e7ee38fd65b94c8b3a0708d93982c088d7a9958a87ddba3b638c39750ed86be2d5a9a4b04788e73c69277f5acd02140172d3f25930bbada52310b5dc6725efb075dd4d3e3f87664eaf237adf863d39849ecd03506dea30f84c00cf802d2cd78b4c7baab4b64dd52eab3c202cd510b77dd4ad7a9c5dc94565f8bad4e5ab3e26ff1023c9044206c6d7f0c6b1125c5b944415caa8e9388dd8de6cc2233da3f71af9956a61893ccfacf21dbcd0315319083073eedc1579d2f5080ca73099a3ed7e9cf3b4c034a5d0c4f0c94d52e7b15dfce863e44cb1760cd198ed679f62d5f911de7b97e1d734a6fca2d61c4cd2fcee438c99af6186b0ca34a917de79b6f80afed6c5ea4920af08f8c32904b516edf3c32083d039337cd0b8acb01a7a775edfe7fff3602bb601e6ef747dc23abc8a93d4ea9e8f37b530c196689a28e32ba9a25d40138091312178194936184eb105efc06ed5a5677277d9874f13e7f875048f45636925706aefbcb041f55a61f86c1cb6dea5787c23129331152bad03936bb7ac9cdeb4f22400920f565b72527e2a497e410705af4bbca3768fab6720f872fa5166fb6dbf2ebdfe3d748f5c476f9ad86c2ce630ee996181affda4531f1c41a9244fa9e31ffa4d498b4cc7044cd860417ff38dd9cb2dffc77

set_option maxRecDepth 50000 in
lemma hit_part_20786_0 : endpointCheck 20786 40960 92955 hit_state_20786_0 = true := rfl

lemma hit_path_20786_0 : repeatCollatz 92955 (2^20786+1) = hit_state_20786_0 :=
  start_path (n := 20786) (k := 40960) (a := 92955) hit_part_20786_0

def hit_state_20786_1 : Nat := 0x132ab3276827d4a

set_option maxRecDepth 50000 in
lemma hit_part_20786_1 : tailCheck 40960 hit_state_20786_0 61469 hit_state_20786_1 = true := rfl

lemma hit_path_20786_1 : repeatCollatz 154424 (2^20786+1) = hit_state_20786_1 :=
  extend_path (n := 20786) (a := 92955) (k := 40960) (b := 61469)
    hit_path_20786_0 hit_part_20786_1

set_option maxRecDepth 50000 in
lemma hit_part_20786_2 : tailCheck 212 hit_state_20786_1 312 8 = true := rfl

lemma hit_path_20786_2 : repeatCollatz 154736 (2^20786+1) = 8 :=
  extend_path (n := 20786) (a := 154424) (k := 212) (b := 312)
    hit_path_20786_1 hit_part_20786_2

lemma hit_20786 : hasHeight 20786 154739 :=
  hit_of_eight (n := 20786) (a := 154736) hit_path_20786_2

set_option maxRecDepth 50000 in
lemma hit_bool_20787 : hitCheck 20787 78129 148213 = true := rfl

lemma hit_20787 : hasHeight 20787 148213 := hit_sound hit_bool_20787

lemma broken_20786 : broken 20786 :=
  broken_of_heights hit_20786 hit_20787 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_21352 : hitCheck 21352 80108 152004 = true := rfl

lemma hit_21352 : hasHeight 21352 152004 := hit_sound hit_bool_21352

set_option maxRecDepth 50000 in
lemma hit_bool_21353 : hitCheck 21353 82131 155306 = true := rfl

lemma hit_21353 : hasHeight 21353 155306 := hit_sound hit_bool_21353

lemma broken_21352 : broken 21352 :=
  broken_of_heights hit_21352 hit_21353 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_22292 : hitCheck 22292 84118 159484 = true := rfl

lemma hit_22292 : hasHeight 22292 159484 := hit_sound hit_bool_22292

set_option maxRecDepth 50000 in
lemma hit_bool_22293 : hitCheck 22293 87244 164585 = true := rfl

lemma hit_22293 : hasHeight 22293 164585 := hit_sound hit_bool_22293

lemma broken_22292 : broken 22292 :=
  broken_of_heights hit_22292 hit_22293 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_23315 : hitCheck 23315 90154 170353 = true := rfl

lemma hit_23315 : hasHeight 23315 170353 := hit_sound hit_bool_23315

set_option maxRecDepth 50000 in
lemma hit_bool_23316 : hitCheck 23316 89380 169090 = true := rfl

lemma hit_23316 : hasHeight 23316 169090 := hit_sound hit_bool_23316

lemma broken_23315 : broken 23315 :=
  broken_of_heights hit_23315 hit_23316 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_24078 : hitCheck 24078 90778 172132 = true := rfl

lemma hit_24078 : hasHeight 24078 172132 := hit_sound hit_bool_24078

set_option maxRecDepth 50000 in
lemma hit_bool_24079 : hitCheck 24079 92262 174555 = true := rfl

lemma hit_24079 : hasHeight 24079 174555 := hit_sound hit_bool_24079

lemma broken_24078 : broken 24078 :=
  broken_of_heights hit_24078 hit_24079 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_24970 : hitCheck 24970 94157 178535 = true := rfl

lemma hit_24970 : hasHeight 24970 178535 := hit_sound hit_bool_24970

set_option maxRecDepth 50000 in
lemma hit_bool_24971 : hitCheck 24971 96746 182760 = true := rfl

lemma hit_24971 : hasHeight 24971 182760 := hit_sound hit_bool_24971

lemma broken_24970 : broken 24970 :=
  broken_of_heights hit_24970 hit_24971 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_25971 : hitCheck 25971 98930 187322 = true := rfl

lemma hit_25971 : hasHeight 25971 187322 := hit_sound hit_bool_25971

set_option maxRecDepth 50000 in
lemma hit_bool_25972 : hitCheck 25972 97980 185772 = true := rfl

lemma hit_25972 : hasHeight 25972 185772 := hit_sound hit_bool_25972

lemma broken_25971 : broken 25971 :=
  broken_of_heights hit_25971 hit_25972 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_26266 : hitCheck 26266 99695 188863 = true := rfl

lemma hit_26266 : hasHeight 26266 188863 := hit_sound hit_bool_26266

set_option maxRecDepth 50000 in
lemma hit_bool_26267 : hitCheck 26267 102165 192894 = true := rfl

lemma hit_26267 : hasHeight 26267 192894 := hit_sound hit_bool_26267

lemma broken_26266 : broken 26266 :=
  broken_of_heights hit_26266 hit_26267 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_27290 : hitCheck 27290 105228 198911 = true := rfl

lemma hit_27290 : hasHeight 27290 198911 := hit_sound hit_bool_27290

set_option maxRecDepth 50000 in
lemma hit_bool_27291 : hitCheck 27291 103875 196707 = true := rfl

lemma hit_27291 : hasHeight 27291 196707 := hit_sound hit_bool_27291

lemma broken_27290 : broken 27290 :=
  broken_of_heights hit_27290 hit_27291 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_28212 : hitCheck 28212 105228 199833 = true := rfl

lemma hit_28212 : hasHeight 28212 199833 := hit_sound hit_bool_28212

set_option maxRecDepth 50000 in
lemma hit_bool_28213 : hitCheck 28213 106216 201447 = true := rfl

lemma hit_28213 : hasHeight 28213 201447 := hit_sound hit_bool_28213

lemma broken_28212 : broken 28212 :=
  broken_of_heights hit_28212 hit_28213 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_29142 : hitCheck 29142 110235 208929 = true := rfl

lemma hit_29142 : hasHeight 29142 208929 := hit_sound hit_bool_29142

set_option maxRecDepth 50000 in
lemma hit_bool_29143 : hitCheck 29143 112567 212735 = true := rfl

lemma hit_29143 : hasHeight 29143 212735 := hit_sound hit_bool_29143

lemma broken_29142 : broken 29142 :=
  broken_of_heights hit_29142 hit_29143 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_30004 : hitCheck 30004 114012 215951 = true := rfl

lemma hit_30004 : hasHeight 30004 215951 := hit_sound hit_bool_30004

set_option maxRecDepth 50000 in
lemma hit_bool_30005 : hitCheck 30005 114079 216063 = true := rfl

lemma hit_30005 : hasHeight 30005 216063 := hit_sound hit_bool_30005

lemma broken_30004 : broken 30004 :=
  broken_of_heights hit_30004 hit_30005 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_30772 : hitCheck 30772 114080 216830 = true := rfl

lemma hit_30772 : hasHeight 30772 216830 := hit_sound hit_bool_30772

set_option maxRecDepth 50000 in
lemma hit_bool_30773 : hitCheck 30773 117837 222960 = true := rfl

lemma hit_30773 : hasHeight 30773 222960 := hit_sound hit_bool_30773

lemma broken_30772 : broken 30772 :=
  broken_of_heights hit_30772 hit_30773 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_31802 : hitCheck 31802 117838 223989 = true := rfl

lemma hit_31802 : hasHeight 31802 223989 := hit_sound hit_bool_31802

set_option maxRecDepth 50000 in
lemma hit_bool_31803 : hitCheck 31803 122248 231184 = true := rfl

lemma hit_31803 : hasHeight 31803 231184 := hit_sound hit_bool_31803

lemma broken_31802 : broken 31802 :=
  broken_of_heights hit_31802 hit_31803 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_32478 : hitCheck 32478 124208 235054 = true := rfl

lemma hit_32478 : hasHeight 32478 235054 := hit_sound hit_bool_32478

set_option maxRecDepth 50000 in
lemma hit_bool_32479 : hitCheck 32479 125475 237123 = true := rfl

lemma hit_32479 : hasHeight 32479 237123 := hit_sound hit_bool_32479

lemma broken_32478 : broken 32478 :=
  broken_of_heights hit_32478 hit_32479 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_33236 : hitCheck 33236 125476 237880 = true := rfl

lemma hit_33236 : hasHeight 33236 237880 := hit_sound hit_bool_33236

set_option maxRecDepth 50000 in
lemma hit_bool_33237 : hitCheck 33237 129759 244868 = true := rfl

lemma hit_33237 : hasHeight 33237 244868 := hit_sound hit_bool_33237

lemma broken_33236 : broken 33236 :=
  broken_of_heights hit_33236 hit_33237 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_34266 : hitCheck 34266 129760 245897 = true := rfl

lemma hit_34266 : hasHeight 34266 245897 := hit_sound hit_bool_34266

set_option maxRecDepth 50000 in
lemma hit_bool_34267 : hitCheck 34267 132498 250365 = true := rfl

lemma hit_34267 : hasHeight 34267 250365 := hit_sound hit_bool_34267

lemma broken_34266 : broken 34266 :=
  broken_of_heights hit_34266 hit_34267 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_35252 : hitCheck 35252 132827 251885 = true := rfl

lemma hit_35252 : hasHeight 35252 251885 := hit_sound hit_bool_35252

set_option maxRecDepth 50000 in
lemma hit_bool_35253 : hitCheck 35253 135262 255859 = true := rfl

lemma hit_35253 : hasHeight 35253 255859 := hit_sound hit_bool_35253

lemma broken_35252 : broken 35252 :=
  broken_of_heights hit_35252 hit_35253 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_35872 : hitCheck 35872 136306 258179 = true := rfl

lemma hit_35872 : hasHeight 35872 258179 := hit_sound hit_bool_35872

set_option maxRecDepth 50000 in
lemma hit_bool_35873 : hitCheck 35873 138226 261313 = true := rfl

lemma hit_35873 : hasHeight 35873 261313 := hit_sound hit_bool_35873

lemma broken_35872 : broken 35872 :=
  broken_of_heights hit_35872 hit_35873 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_36606 : hitCheck 36606 138227 262046 = true := rfl

lemma hit_36606 : hasHeight 36606 262046 := hit_sound hit_bool_36606

set_option maxRecDepth 50000 in
lemma hit_bool_36607 : hitCheck 36607 143038 269895 = true := rfl

lemma hit_36607 : hasHeight 36607 269895 := hit_sound hit_bool_36607

lemma broken_36606 : broken 36606 :=
  broken_of_heights hit_36606 hit_36607 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_37179 : hitCheck 37179 143038 270467 = true := rfl

lemma hit_37179 : hasHeight 37179 270467 := hit_sound hit_bool_37179

set_option maxRecDepth 50000 in
lemma hit_bool_37180 : hitCheck 37180 143879 271838 = true := rfl

lemma hit_37180 : hasHeight 37180 271838 := hit_sound hit_bool_37180

lemma broken_37179 : broken 37179 :=
  broken_of_heights hit_37179 hit_37180 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_38076 : hitCheck 38076 144906 274409 = true := rfl

lemma hit_38076 : hasHeight 38076 274409 := hit_sound hit_bool_38076

set_option maxRecDepth 50000 in
lemma hit_bool_38077 : hitCheck 38077 147414 278502 = true := rfl

lemma hit_38077 : hasHeight 38077 278502 := hit_sound hit_bool_38077

lemma broken_38076 : broken 38076 :=
  broken_of_heights hit_38076 hit_38077 (by decide)

set_option maxRecDepth 50000 in
lemma hit_bool_39018 : hitCheck 39018 148263 280826 = true := rfl

lemma hit_39018 : hasHeight 39018 280826 := hit_sound hit_bool_39018

set_option maxRecDepth 50000 in
lemma hit_bool_39019 : hitCheck 39019 150785 284942 = true := rfl

lemma hit_39019 : hasHeight 39019 284942 := hit_sound hit_bool_39019

lemma broken_39018 : broken 39018 :=
  broken_of_heights hit_39018 hit_39019 (by decide)

-- The break indices meet every candidate window of 1031 consecutive indices.
lemma covered (start : Nat) (hstart : start ≤ 38969) :
    ∃ offset < 1030, broken (start + offset) := by
  by_cases hs_0 : start ≤ 1022
  · exact covers_of_break (by omega) (by omega) broken_1022
  by_cases hs_1 : start ≤ 2012
  · exact covers_of_break (by omega) (by omega) broken_2012
  by_cases hs_2 : start ≤ 3042
  · exact covers_of_break (by omega) (by omega) broken_3042
  by_cases hs_3 : start ≤ 3904
  · exact covers_of_break (by omega) (by omega) broken_3904
  by_cases hs_4 : start ≤ 4934
  · exact covers_of_break (by omega) (by omega) broken_4934
  by_cases hs_5 : start ≤ 5956
  · exact covers_of_break (by omega) (by omega) broken_5956
  by_cases hs_6 : start ≤ 6494
  · exact covers_of_break (by omega) (by omega) broken_6494
  by_cases hs_7 : start ≤ 7386
  · exact covers_of_break (by omega) (by omega) broken_7386
  by_cases hs_8 : start ≤ 8226
  · exact covers_of_break (by omega) (by omega) broken_8226
  by_cases hs_9 : start ≤ 9238
  · exact covers_of_break (by omega) (by omega) broken_9238
  by_cases hs_10 : start ≤ 10148
  · exact covers_of_break (by omega) (by omega) broken_10148
  by_cases hs_11 : start ≤ 11178
  · exact covers_of_break (by omega) (by omega) broken_11178
  by_cases hs_12 : start ≤ 11998
  · exact covers_of_break (by omega) (by omega) broken_11998
  by_cases hs_13 : start ≤ 13024
  · exact covers_of_break (by omega) (by omega) broken_13024
  by_cases hs_14 : start ≤ 13988
  · exact covers_of_break (by omega) (by omega) broken_13988
  by_cases hs_15 : start ≤ 14714
  · exact covers_of_break (by omega) (by omega) broken_14714
  by_cases hs_16 : start ≤ 15558
  · exact covers_of_break (by omega) (by omega) broken_15558
  by_cases hs_17 : start ≤ 16587
  · exact covers_of_break (by omega) (by omega) broken_16587
  by_cases hs_18 : start ≤ 17220
  · exact covers_of_break (by omega) (by omega) broken_17220
  by_cases hs_19 : start ≤ 17866
  · exact covers_of_break (by omega) (by omega) broken_17866
  by_cases hs_20 : start ≤ 18870
  · exact covers_of_break (by omega) (by omega) broken_18870
  by_cases hs_21 : start ≤ 19760
  · exact covers_of_break (by omega) (by omega) broken_19760
  by_cases hs_22 : start ≤ 20786
  · exact covers_of_break (by omega) (by omega) broken_20786
  by_cases hs_23 : start ≤ 21352
  · exact covers_of_break (by omega) (by omega) broken_21352
  by_cases hs_24 : start ≤ 22292
  · exact covers_of_break (by omega) (by omega) broken_22292
  by_cases hs_25 : start ≤ 23315
  · exact covers_of_break (by omega) (by omega) broken_23315
  by_cases hs_26 : start ≤ 24078
  · exact covers_of_break (by omega) (by omega) broken_24078
  by_cases hs_27 : start ≤ 24970
  · exact covers_of_break (by omega) (by omega) broken_24970
  by_cases hs_28 : start ≤ 25971
  · exact covers_of_break (by omega) (by omega) broken_25971
  by_cases hs_29 : start ≤ 26266
  · exact covers_of_break (by omega) (by omega) broken_26266
  by_cases hs_30 : start ≤ 27290
  · exact covers_of_break (by omega) (by omega) broken_27290
  by_cases hs_31 : start ≤ 28212
  · exact covers_of_break (by omega) (by omega) broken_28212
  by_cases hs_32 : start ≤ 29142
  · exact covers_of_break (by omega) (by omega) broken_29142
  by_cases hs_33 : start ≤ 30004
  · exact covers_of_break (by omega) (by omega) broken_30004
  by_cases hs_34 : start ≤ 30772
  · exact covers_of_break (by omega) (by omega) broken_30772
  by_cases hs_35 : start ≤ 31802
  · exact covers_of_break (by omega) (by omega) broken_31802
  by_cases hs_36 : start ≤ 32478
  · exact covers_of_break (by omega) (by omega) broken_32478
  by_cases hs_37 : start ≤ 33236
  · exact covers_of_break (by omega) (by omega) broken_33236
  by_cases hs_38 : start ≤ 34266
  · exact covers_of_break (by omega) (by omega) broken_34266
  by_cases hs_39 : start ≤ 35252
  · exact covers_of_break (by omega) (by omega) broken_35252
  by_cases hs_40 : start ≤ 35872
  · exact covers_of_break (by omega) (by omega) broken_35872
  by_cases hs_41 : start ≤ 36606
  · exact covers_of_break (by omega) (by omega) broken_36606
  by_cases hs_42 : start ≤ 37179
  · exact covers_of_break (by omega) (by omega) broken_37179
  by_cases hs_43 : start ≤ 38076
  · exact covers_of_break (by omega) (by omega) broken_38076
  exact covers_of_break (by omega) (by omega) broken_39018

lemma record_at (d : Nat) (hd : d < 1030) : hasHeight (33237 + d) (244868 + d) := by
  induction d with
  | zero => exact record_start
  | succ d ih =>
    exact record_edge (33237 + d) (244868 + d) (by omega) (by omega) (ih (by omega))

end A179118

open A179118 OMA.S_oeis_a179118

theorem OMA.solution : type_of% @OMA.S_oeis_a179118.main := by
  refine ⟨⟨by decide, by decide, record_at⟩, record_at 1029 (by decide), ?_⟩
  intro start length height hr
  obtain ⟨_, hbound, hheight⟩ := hr
  by_contra! hlength
  obtain ⟨offset, hoff, hb⟩ := covered start (by omega)
  apply hb (height + offset)
  exact ⟨hheight offset (by omega), by
    simpa only [Nat.add_assoc] using hheight (offset + 1) (by omega)⟩
