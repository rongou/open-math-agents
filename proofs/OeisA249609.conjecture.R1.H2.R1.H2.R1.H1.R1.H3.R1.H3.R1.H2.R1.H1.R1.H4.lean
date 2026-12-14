import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
The falling factorials are binary concatenations of constant digits and uniform
runs. Long division propagates the remainder between these blocks and adds the
parities of the successive quotient blocks.

The binary XOR parity argument is from
OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.
-/

namespace A249609H4

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1 (count_ones_append)

private def parity (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + n % 2 := by
  have hh := count_ones_append (n / 2) 1 (n % 2)
    (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  rw [hh]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem parity_xor (a b : ℕ) : parity (a ^^^ b) = (parity a + parity b) % 2 := by
  unfold parity
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      rfl
    have half := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private theorem parity_append (v w c : ℕ) (hc : c < 2 ^ w) :
    parity (v * 2 ^ w + c) = (parity v + parity c) % 2 := by
  simp only [parity, count_ones_append v w c hc]
  exact Nat.add_mod _ _ _

private def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | j + 1 => f (j + 1)

private theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    withNat n f = f n := by
  cases n <;> rfl

/-- XOR the two halves of each quotient block until only one byte remains. -/
private def foldParity : ℕ → ℕ → ℕ
  | 0, v => parity v
  | j + 1, v =>
    let w := 8 * 2 ^ j
    withNat ((v >>> w) ^^^ (v &&& ((1 <<< w) - 1))) (foldParity j)

private theorem foldParity_eq (j v : ℕ) : foldParity j v = parity v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    change withNat ((v >>> (8 * 2 ^ j)) ^^^ (v &&& ((1 <<< (8 * 2 ^ j)) - 1)))
      (foldParity j) = _
    rw [withNat_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, ih, parity_xor, ← parity_append _ _ _ (Nat.mod_lt _ (by positivity)),
      Nat.div_add_mod']

private def divisionState (d n : ℕ) : ℕ × ℕ := (n % d, parity (n / d))

private theorem divisionState_append (d n w c : ℕ) (hd : 0 < d) (hc : c < 2 ^ w) :
    divisionState d (n * 2 ^ w + c) =
      let part := n % d * 2 ^ w + c
      (part % d, (parity (n / d) + parity (part / d)) % 2) := by
  let part := n % d * 2 ^ w + c
  have hpart : part / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul, Nat.mul_comm d] at h
    dsimp only [part]
    omega
  have hjoin : n * 2 ^ w + c = part + (n / d * 2 ^ w) * d := by
    conv_lhs => rw [← Nat.mod_add_div n d]
    dsimp only [part]
    ring
  change ((n * 2 ^ w + c) % d, parity ((n * 2 ^ w + c) / d)) = _
  rw [hjoin, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
    Nat.add_comm (part / d), parity_append _ _ _ hpart]

private def fill (b : Bool) (w : ℕ) : ℕ := if b then 2 ^ w - 1 else 0

private theorem fill_lt (b : Bool) (w : ℕ) : fill b w < 2 ^ w := by
  cases b
  · exact Nat.two_pow_pos w
  · exact Nat.sub_lt (Nat.two_pow_pos w) (by decide)

private theorem append_fill (n : ℕ) (b : Bool) (w u : ℕ) :
    (n * 2 ^ w + fill b w) * 2 ^ u + fill b u = n * 2 ^ (w + u) + fill b (w + u) := by
  rw [pow_add]
  cases b
  · simp [fill, Nat.mul_assoc]
  · simp only [fill, if_true, pow_add]
    have hw := Nat.sub_add_cancel (Nat.one_le_two_pow (n := w))
    have hu := Nat.sub_add_cancel (Nat.one_le_two_pow (n := u))
    have hwu : 1 ≤ 2 ^ w * 2 ^ u := Nat.succ_le_of_lt (by positivity)
    have h := congrArg (· * 2 ^ u) hw
    simp only [Nat.add_mul, Nat.one_mul] at h ⊢
    rw [Nat.mul_assoc]
    omega

/-- Compute a power of two modulo the divisor by repeated squaring. -/
private def twoPowMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | j + 1, w =>
    let x := twoPowMod d j (w / 2)
    (x * x * (if w % 2 = 0 then 1 else 2)) % d

private theorem twoPowMod_eq (d j w : ℕ) (hw : w < 2 ^ j) : twoPowMod d j w = 2 ^ w % d := by
  induction j generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w
    rfl
  | succ j ih =>
    have hhalf : w / 2 < 2 ^ j := by rw [pow_succ] at hw; omega
    have hexp : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w / 2) * (if w % 2 = 0 then 1 else 2) := by
      conv_lhs => rw [show w = w / 2 + w / 2 + w % 2 by omega, pow_add, pow_add]
      rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h | h <;> simp [h]
    rw [twoPowMod, ih _ hhalf, hexp]
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)

private def uniformRemainder (d w : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  ((r + (if b then 1 else 0)) * twoPowMod d 35 w + (if b then d - 1 else 0)) % d

private theorem uniformRemainder_eq (d w n : ℕ) (b : Bool) (hd : 0 < d)
    (hw : w < 2 ^ 35) :
    uniformRemainder d w b (n % d) = (n * 2 ^ w + fill b w) % d := by
  unfold uniformRemainder
  rw [twoPowMod_eq _ _ _ hw]
  have hm := (((Nat.mod_modEq n d).add (Nat.ModEq.refl (if b then 1 else 0))).mul
    (Nat.mod_modEq (2 ^ w) d)).add (Nat.ModEq.refl (if b then d - 1 else 0))
  refine hm.trans ?_
  cases b
  · simp [Nat.ModEq, fill]
  · simp only [if_true, fill, Nat.ModEq]
    have h : (n + 1) * 2 ^ w + (d - 1) = (n * 2 ^ w + (2 ^ w - 1)) + d := by
      rw [Nat.add_mul, Nat.one_mul]
      have hp := Nat.one_le_two_pow (n := w)
      omega
    rw [h, Nat.add_mod_right]

/-- Two repeats of a remainder period return both the remainder and the parity. -/
private theorem uniform_period (d l n : ℕ) (b : Bool) (hd : 0 < d)
    (hp : 2 ^ l ≡ 1 [MOD d]) :
    divisionState d (n * 2 ^ (l + l) + fill b (l + l)) = divisionState d n := by
  have hdiv : d ∣ 2 ^ l - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hp.symm
  have hz : fill b l ≡ 0 [MOD d] := by
    cases b <;> simp [fill, Nat.ModEq, Nat.mod_eq_zero_of_dvd hdiv]
  have hrem (x : ℕ) : (x * 2 ^ l + fill b l) % d = x % d := by
    simpa [Nat.ModEq] using ((Nat.ModEq.refl x).mul hp).add hz
  have he := congrArg Prod.snd (divisionState_append d n l (fill b l) hd (fill_lt _ _))
  change parity ((n * 2 ^ l + fill b l) / d) =
    (parity (n / d) + parity ((n % d * 2 ^ l + fill b l) / d)) % 2 at he
  rw [← append_fill n b l l, divisionState_append _ _ _ _ hd (fill_lt _ _), hrem]
  dsimp only
  rw [hrem, Nat.mod_mod, he]
  unfold divisionState
  congr 1
  unfold parity
  omega

private def runValue (w : ℕ) (s : ℕ × Bool) : ℕ := s.1 * 2 ^ w + fill s.2 w

private def runRemainder (d w : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  ((runValue w s) % d, s.2)

private def runParity (d w : ℕ) (s : ℕ × Bool) : ℕ := parity (runValue w s / d)

private def totalParity (d w : ℕ) (runs : List (ℕ × Bool)) : ℕ :=
  runs.foldr (fun s p => (runParity d w s + p) % 2) 0

private theorem runParity_append (d w u : ℕ) (s : ℕ × Bool) (hd : 0 < d) :
    runParity d (w + u) s =
      (runParity d w s + runParity d u (runRemainder d w s)) % 2 := by
  unfold runParity runRemainder runValue
  rw [← append_fill s.1 s.2 w u]
  exact congrArg Prod.snd
    (divisionState_append d (s.1 * 2 ^ w + fill s.2 w) u _ hd (fill_lt _ _))

private theorem totalParity_append (d w u : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d) :
    totalParity d (w + u) runs =
      (totalParity d w runs + totalParity d u (runs.map (runRemainder d w))) % 2 := by
  induction runs with
  | nil => rfl
  | cons s runs ih =>
    simp only [totalParity, List.foldr_cons, List.map_cons] at ih ⊢
    rw [runParity_append _ _ _ _ hd, ih]
    omega

private theorem runRemainder_append (d w u : ℕ) (s : ℕ × Bool) :
    runRemainder d (w + u) s = runRemainder d u (runRemainder d w s) := by
  unfold runRemainder runValue
  rw [← append_fill s.1 s.2 w u]
  congr 1
  exact (((Nat.mod_modEq _ d).mul (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)).symm

private def shorterWidth (l w : ℕ) : ℕ := if w ≤ l then w else l + l - w

private theorem shorterWidth_le (l w : ℕ) : shorterWidth l w ≤ w := by
  unfold shorterWidth
  split <;> omega

private theorem runParity_shorter (d l w n : ℕ) (b : Bool) (hd : 0 < d)
    (hp : 2 ^ l ≡ 1 [MOD d]) (hw : w ≤ l + l) :
    runParity d w (n % d, b) =
      runParity d (shorterWidth l w) (if w ≤ l then n % d else (runValue w (n, b)) % d, b) := by
  by_cases h : w ≤ l
  · simp [shorterWidth, h]
  · have hwu : w + (l + l - w) = l + l := by omega
    let u := l + l - w
    have hc := uniform_period d l n b hd hp
    rw [← hwu] at hc
    change divisionState d (runValue (w + u) (n, b)) = divisionState d n at hc
    have hs := congrArg Prod.snd hc
    change runParity d (w + u) (n, b) = parity (n / d) at hs
    rw [runParity_append _ _ _ _ hd] at hs
    have hv := runParity_append d 0 w (n,b) hd
    simp only [Nat.zero_add] at hv
    have ht : runRemainder d 0 (n, b) = (n % d, b) := by
      cases b <;> simp [runRemainder, runValue, fill]
    have hzero : runParity d 0 (n, b) = parity (n / d) := by
      cases b <;> simp [runParity, runValue, fill]
    rw [ht, hzero] at hv
    simp only [shorterWidth, if_neg h]
    change runParity d w (n % d, b) = runParity d u (runRemainder d w (n,b))
    unfold runParity parity at hs hv ⊢
    omega

/-- The state consists of the remainder, the parity from the constant digits,
and the incoming remainders for the uniform runs. -/
private def prepareDigit (d l w : ℕ) (s : Bool × ℕ)
    (state : ℕ × ℕ × List (ℕ × Bool)) : ℕ × ℕ × List (ℕ × Bool) :=
  withNat (uniformRemainder d w s.1 state.1) fun rem =>
    let part := (rem <<< 90) + s.2
    let start := if w ≤ l then state.1 else rem
    (part % d, (state.2.1 + foldParity 4 (part / d)) % 2, (start, s.1) :: state.2.2)

private def prepare (d l w : ℕ) (ds : List (Bool × ℕ)) : ℕ × ℕ × List (ℕ × Bool) :=
  ds.foldr (prepareDigit d l w) (0, 0, [])

private def numerator (w : ℕ) (ds : List (Bool × ℕ)) : ℕ :=
  ds.foldr (fun s n => (n * 2 ^ w + fill s.1 w) * 2 ^ 90 + s.2) 0

private theorem prepare_eq (d l w : ℕ) (ds : List (Bool × ℕ)) (hd : 0 < d)
    (hs : ∀ s ∈ ds, s.2 < 2 ^ 90) (hp : 2 ^ l ≡ 1 [MOD d])
    (hw : w ≤ l + l) (hlarge : w < 2 ^ 35) :
    let data := prepare d l w ds
    let num := numerator w ds
    data.1 = num % d ∧ parity (num / d) =
      (data.2.1 + totalParity d (shorterWidth l w) data.2.2) % 2 := by
  induction ds with
  | nil => simp [prepare, numerator, parity, totalParity]
  | cons s ds ih =>
    let data := prepare d l w ds
    let n := numerator w ds
    let run := runValue w (n, s.1)
    let part := run % d * 2 ^ 90 + s.2
    have ⟨hr, hpar⟩ := ih (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
    change data.1 = n % d at hr
    change parity (n / d) = (data.2.1 + totalParity d (shorterWidth l w) data.2.2) % 2 at hpar
    have hc := hs s List.mem_cons_self
    have hr' : uniformRemainder d w s.1 data.1 = run % d := by
      rw [hr, uniformRemainder_eq _ _ _ _ hd hlarge]
      rfl
    have hh := divisionState_append d run 90 s.2 hd hc
    have hrun := runParity_append d 0 w (n, s.1) hd
    simp only [Nat.zero_add] at hrun
    have ht : runRemainder d 0 (n, s.1) = (n % d, s.1) := by
      cases s.1 <;> simp [runRemainder, runValue, fill, *]
    have hz : runParity d 0 (n, s.1) = parity (n / d) := by
      cases s.1 <;> simp [runParity, runValue, fill, *]
    rw [ht, hz, runParity_shorter d l w n s.1 hd hp hw] at hrun
    have hport : parity (run / d) =
        (parity (n / d) +
          runParity d (shorterWidth l w) (if w ≤ l then n % d else run % d, s.1)) % 2 := hrun
    have hrem : (run * 2 ^ 90 + s.2) % d = part % d := congrArg Prod.fst hh
    have hfinal : parity ((run * 2 ^ 90 + s.2) / d) =
        (parity (run / d) + parity (part / d)) % 2 := congrArg Prod.snd hh
    have he : prepare d l w (s :: ds) =
        (part % d, (data.2.1 + parity (part / d)) % 2,
          (if w ≤ l then n % d else run % d, s.1) :: data.2.2) := by
      change prepareDigit d l w s data = _
      simp only [prepareDigit, withNat_eq, Nat.shiftLeft_eq, hr', foldParity_eq, part]
      rw [hr]
    change (prepare d l w (s :: ds)).1 = (run * 2 ^ 90 + s.2) % d ∧
      parity ((run * 2 ^ 90 + s.2) / d) =
        ((prepare d l w (s :: ds)).2.1 +
          totalParity d (shorterWidth l w) (prepare d l w (s :: ds)).2.2) % 2
    rw [he, hrem, hfinal, hport]
    refine ⟨rfl, ?_⟩
    let a := runParity d (shorterWidth l w) (if w ≤ l then n % d else run % d, s.1)
    let b := totalParity d (shorterWidth l w) data.2.2
    let c := parity (part / d)
    change ((parity (n / d) + a) % 2 + c) % 2 = ((data.2.1 + c) % 2 + (a + b) % 2) % 2
    change parity (n / d) = (data.2.1 + b) % 2 at hpar
    rw [hpar]
    omega

/-- Evaluate one window in every run and XOR the quotient windows before
computing their combined parity. -/
private def windowWord (d q m : ℕ) (s : ℕ × Bool) : ℕ :=
  let scale := s.1 + (if s.2 then 1 else 0)
  scale * q + (scale * m + s.1) / d

private theorem windowWord_eq (d w : ℕ) (s : ℕ × Bool) (hd : 0 < d) :
    windowWord d ((2 ^ w - 1) / d) ((2 ^ w - 1) % d) s = runValue w s / d := by
  let a := 2 ^ w - 1
  let scale := s.1 + (if s.2 then 1 else 0)
  let low := scale * (a % d) + s.1
  have ha : a + 1 = 2 ^ w := Nat.sub_add_cancel Nat.one_le_two_pow
  have hpart : runValue w s = low + (scale * (a / d)) * d := by
    calc
      _ = scale * a + s.1 := by
        change s.1 * 2 ^ w + (if s.2 then a else 0) = (s.1 + (if s.2 then 1 else 0)) * a + s.1
        rw [← ha]
        cases s.2 <;> simp <;> ring
      _ = _ := by
        conv_lhs => rw [← Nat.mod_add_div a d]
        dsimp only [low]
        ring
  change scale * (a / d) + low / d = _
  rw [hpart, Nat.add_mul_div_right _ _ hd, Nat.add_comm (low / d)]

private def windowParity (d w : ℕ) (runs : List (ℕ × Bool)) : ℕ :=
  let word := (1 <<< w) - 1
  withNat (word / d) fun q =>
    withNat (word % d) fun m =>
      withNat (runs.foldr (fun s acc => windowWord d q m s ^^^ acc) 0) (foldParity 23)

private theorem windowParity_eq (d w : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d) :
    windowParity d w runs = totalParity d w runs := by
  simp only [windowParity, withNat_eq, Nat.shiftLeft_eq, Nat.one_mul, foldParity_eq]
  induction runs with
  | nil => rfl
  | cons s runs ih =>
    simp only [List.foldr_cons, parity_xor]
    rw [ih, windowWord_eq _ _ _ hd]
    rfl

private def jump (d w : ℕ) (runs : List (ℕ × Bool)) : List (ℕ × Bool) :=
  runs.map fun s => (uniformRemainder d w s.2 s.1, s.2)

private theorem jump_eq (d w : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d)
    (hw : w < 2 ^ 35) (hr : ∀ s ∈ runs, s.1 < d) :
    jump d w runs = runs.map (runRemainder d w) := by
  unfold jump
  apply List.map_congr_left
  intro s hs
  have h := uniformRemainder_eq d w s.1 s.2 hd hw
  rw [Nat.mod_eq_of_lt (hr s hs)] at h
  simp [runRemainder, runValue, h]

private theorem prepare_remainders (d l w : ℕ) (ds : List (Bool × ℕ)) (hd : 0 < d) :
    let data := prepare d l w ds
    data.1 < d ∧ ∀ s ∈ data.2.2, s.1 < d := by
  induction ds with
  | nil => simpa [prepare]
  | cons s ds ih =>
    change (prepareDigit d l w s (prepare d l w ds)).1 < d ∧
      ∀ v ∈ (prepareDigit d l w s (prepare d l w ds)).2.2, v.1 < d
    simp only [prepareDigit, withNat_eq, List.mem_cons]
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    rintro v (rfl | hv)
    · split
      · exact ih.1
      · exact Nat.mod_lt _ hd
    · exact ih.2 v hv

private def windowWidth : ℕ := 67108864

private def windowChecks (d : ℕ) (runs : List (ℕ × Bool)) : ℕ → List ℕ → Prop
  | _, [] => True
  | w, p :: ps =>
    windowParity d (min windowWidth w) (jump d (w - windowWidth) runs) = p ∧
      windowChecks d runs (w - windowWidth) ps

private theorem totalParity_zero (d : ℕ) (runs : List (ℕ × Bool))
    (hr : ∀ s ∈ runs, s.1 < d) : totalParity d 0 runs = 0 := by
  induction runs with
  | nil => rfl
  | cons s runs ih =>
    have hv : runValue 0 s = s.1 := by
      obtain ⟨r, b⟩ := s
      cases b <;> simp [runValue, fill]
    change (runParity d 0 s + totalParity d 0 runs) % 2 = 0
    rw [runParity, hv, Nat.div_eq_of_lt (hr s List.mem_cons_self),
      ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))]
    rfl

private theorem windowChecks_eq (d : ℕ) (runs : List (ℕ × Bool)) (w : ℕ) (ps : List ℕ)
    (hd : 0 < d) (hr : ∀ s ∈ runs, s.1 < d) (hw : w < 2 ^ 35)
    (hcover : w ≤ windowWidth * ps.length) (hc : windowChecks d runs w ps) :
    totalParity d w runs = ps.sum % 2 := by
  induction ps generalizing w with
  | nil =>
    have hz : w = 0 := by simpa using hcover
    subst w
    exact totalParity_zero d runs hr
  | cons p ps ih =>
    let off := w - windowWidth
    let size := min windowWidth w
    have hlen : off + size = w := by dsimp [off, size]; omega
    have hoff : off < 2 ^ 35 := lt_of_le_of_lt (Nat.sub_le ..) hw
    have hcover' : off ≤ windowWidth * ps.length := by
      rw [List.length_cons, Nat.mul_succ] at hcover
      dsimp [off]
      omega
    change windowParity d size (jump d off runs) = p ∧ windowChecks d runs off ps at hc
    calc
      _ = totalParity d (off + size) runs := by rw [hlen]
      _ = (totalParity d off runs + totalParity d size (runs.map (runRemainder d off))) % 2 :=
        totalParity_append d off size runs hd
      _ = _ := by
        rw [← jump_eq _ _ _ hd hoff hr, ← windowParity_eq d size (jump d off runs) hd,
          hc.1, ih off hoff hcover' hc.2]
        simp only [List.sum_cons]
        omega

private def rowChecks (d l : ℕ) (ds : List (Bool × ℕ)) (r : ℕ) (ps : List ℕ) : Prop :=
  windowChecks d (prepare d l (r - 90) ds).2.2 (shorterWidth l (r - 90)) ps

private theorem row_certificate {d k l : ℕ} (ds : List (Bool × ℕ)) (hd : 0 < d)
    (hs : ∀ s ∈ ds, s.2 < 2 ^ 90) (hp : 2 ^ l ≡ 1 [MOD d])
    (hf : ∀ w, numerator w ds = (2 ^ (w + 90)).descFactorial k)
    (r : ℕ) (ps : List ℕ) (hr : 90 ≤ r ∧ r - 90 ≤ l + l ∧ r - 90 < 2 ^ 35)
    (hcover : shorterWidth l (r - 90) ≤ windowWidth * ps.length)
    (hpar : ((prepare d l (r - 90) ds).2.1 + ps.sum) % 2 = 0)
    (hc : rowChecks d l ds r ps) :
    (Nat.digits 2 ((2 ^ r).descFactorial k / d)).count 1 % 2 = 0 := by
  have hwidth := lt_of_le_of_lt (shorterWidth_le l (r - 90)) hr.2.2
  have hrem := (prepare_remainders d l (r - 90) ds hd).2
  have hparts := (prepare_eq d l (r - 90) ds hd hs hp hr.2.1 hr.2.2).2
  have hwindow := windowChecks_eq d _ _ ps hd hrem hwidth hcover hc
  rw [hf, Nat.sub_add_cancel hr.1, hwindow] at hparts
  change parity ((2 ^ r).descFactorial k / d) = 0
  rw [hparts]
  omega

/- The three falling factorial expansions are from
   OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1. -/

private def digits22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224),
   (false, 186244810780170239999), (true, 1237939740653477411682740224),
   (false, 284093315901811468799), (true, 1237939857620400754202048128),
   (false, 83637381699544802975), (true, 1237940010345796877563676464),
   (false, 7744654310169576799), (true, 1237940037650399577652540768),
   (false, 276019109275035345), (true, 1237940039247779739812264479),
   (false, 4154823851430524), (true, 1237940039285007173899321693),
   (false, 27188611869880), (true, 1237940039285378675180735494),
   (false, 75289668849), (true, 1237940039285380272106956538),
   (false, 79721795), (true, 1237940039285380274897434459),
   (false, 25024), (true, 1237940039285380274899123993),
   (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    digits22.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]
        simp only [Nat.succ_sub_one]
        ring

private def digits23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000),
   (true, 1237935890808600939444404224), (false, 6756146673770930687999),
   (true, 1237933490600527571830426624), (false, 4280722865357147142911),
   (true, 1237938017598003364216382656), (false, 720308216440924653695),
   (true, 1237939839963402053832986864), (false, 43714229649594412831),
   (true, 1237940031577979173601763156), (false, 1103230881185949735),
   (true, 1237940039156373615080792929), (false, 12363045847086206),
   (true, 1237940039284409024438184311), (false, 62382416421940),
   (true, 1237940039285377018808020794), (false, 136717357941),
   (true, 1237940039285380270353077026), (false, 116896625),
   (true, 1237940039285380274896883909), (false, 30106),
   (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    digits23.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]
        simp only [Nat.succ_sub_one]
        ring

private def digits24 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237914187268641389922484224),
   (false, 96538966652493066239999), (true, 1237780499435104208038580224),
   (false, 157375898285941510732799), (true, 1237835033974624357446139648),
   (false, 50779532534302850198975), (true, 1237921450509025222949347648),
   (false, 5304713715525445812975), (true, 1237938834536120113161491728),
   (false, 220984454979433717395), (true, 1237940006203668906324919228),
   (false, 4070384057007569520), (true, 1237940038872023560597810168),
   (false, 34701806448704205), (true, 1237940039282974228860479668),
   (false, 137272511800830), (true, 1237940039285373874308788128),
   (false, 241276443495), (true, 1237940039285380267664454628),
   (false, 168423870), (true, 1237940039285380274896191448),
   (false, 35925), (true, 1237940039285380274899123948),
   (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    digits24.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]
        simp only [Nat.succ_sub_one]
        ring

private theorem certify22 (r : ℕ) (ps : List ℕ)
    (hr : 90 ≤ r ∧ r - 90 ≤ 3536379000 + 3536379000 ∧ r - 90 < 2 ^ 35)
    (hcover : shorterWidth 3536379000 (r - 90) ≤ windowWidth * ps.length)
    (hpar : ((prepare 2143861251406875 3536379000 (r - 90) digits22).2.1 + ps.sum) % 2 = 0)
    (hc : rowChecks 2143861251406875 3536379000 digits22 r ps) :
    (Nat.digits 2 ((2 ^ r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  apply row_certificate digits22 (by decide) (by decide) ?_ ?_ r ps hr hcover hpar hc
  · change 2 ^ 3536379000 % 2143861251406875 = 1 % 2143861251406875
    rw [← twoPowMod_eq _ 35 _ (by decide)]
    decide +kernel
  · intro w
    rw [pow_add]
    exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private theorem certify23 (r : ℕ) (ps : List ℕ)
    (hr : 90 ≤ r ∧ r - 90 ≤ 3536379000 + 3536379000 ∧ r - 90 < 2 ^ 35)
    (hcover : shorterWidth 3536379000 (r - 90) ≤ windowWidth * ps.length)
    (hpar : ((prepare 49308808782358125 3536379000 (r - 90) digits23).2.1 + ps.sum) % 2 = 0)
    (hc : rowChecks 49308808782358125 3536379000 digits23 r ps) :
    (Nat.digits 2 ((2 ^ r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  apply row_certificate digits23 (by decide) (by decide) ?_ ?_ r ps hr hcover hpar hc
  · change 2 ^ 3536379000 % 49308808782358125 = 1 % 49308808782358125
    rw [← twoPowMod_eq _ 35 _ (by decide)]
    decide +kernel
  · intro w
    rw [pow_add]
    exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private theorem certify24 (r : ℕ) (ps : List ℕ)
    (hr : 90 ≤ r ∧ r - 90 ≤ 10609137000 + 10609137000 ∧ r - 90 < 2 ^ 35)
    (hcover : shorterWidth 10609137000 (r - 90) ≤ windowWidth * ps.length)
    (hpar : ((prepare 147926426347074375 10609137000 (r - 90) digits24).2.1 + ps.sum) % 2 = 0)
    (hc : rowChecks 147926426347074375 10609137000 digits24 r ps) :
    (Nat.digits 2 ((2 ^ r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  apply row_certificate digits24 (by decide) (by decide) ?_ ?_ r ps hr hcover hpar hc
  · change 2 ^ 10609137000 % 147926426347074375 = 1 % 147926426347074375
    rw [← twoPowMod_eq _ 35 _ (by decide)]
    decide +kernel
  · intro w
    rw [pow_add]
    exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

/- Each certificate lists the parities of the quotient windows from right to left. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem column22 :
    ∀ r ∈ ([93350345, 368912345, 583238345, 981272345, 1042508345, 1471160345, 1501778345,
      1654868345, 1807958345, 2267228345, 2328464345, 2971442345, 3308240345, 3430712345,
      3614420345, 3798128345, 3981836345, 4839140345, 4869758345, 4992230345, 5267792345,
      5482118345, 5543354345, 6094478345, 6155714345, 6737456345, 6768074345, 6951782345,
      7013018345, 7043636345] : List ℕ),
      (Nat.digits 2 ((2 ^ r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply certify22 93350345
      [1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 368912345
      [1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 583238345
      [1, 1, 0, 1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 981272345
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 1042508345
      [0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 1471160345
      [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 1501778345
      [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 1654868345
      [0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 1807958345
      [1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 2267228345
      [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0,
       1, 1, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 2328464345
      [0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
       0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 2971442345
      [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0,
       0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 3308240345
      [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0,
       0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 3430712345
      [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0,
       0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 3614420345
      [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1,
       1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 3798128345
      [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1,
       1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 3981836345
      [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1,
       1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 4839140345
      [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0,
       0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 4869758345
      [1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1,
       0, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 4992230345
      [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1,
       0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 5267792345
      [0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 5482118345
      [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 5543354345
      [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 6094478345
      [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 6155714345
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 6737456345
      [1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 6768074345
      [1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 6951782345
      [0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 7013018345
      [1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify22 7043636345
      [0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem column23 :
    ∀ r ∈ ([215822345, 828182345, 1379306345, 2818352345, 3736892345, 4257398345, 4441106345,
      5390264345, 5512736345] : List ℕ),
      (Nat.digits 2 ((2 ^ r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply certify23 215822345
      [1, 0, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 828182345
      [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 1379306345
      [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 2818352345
      [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0,
       1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 3736892345
      [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0,
       0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 4257398345
      [0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1,
       0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 4441106345
      [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0,
       1, 0, 0, 1, 1, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 5390264345
      [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify23 5512736345
      [1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem column24 :
    ∀ r ∈ ([1164980345, 2757116345, 3706274345, 4226780345, 6186332345, 9309368345, 9982964345,
      12187460345, 13442798345, 15310496345, 15402350345, 20117522345, 20423702345, 21066680345] : List ℕ),
      (Nat.digits 2 ((2 ^ r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply certify24 1164980345
      [0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 2757116345
      [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1,
       1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 3706274345
      [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0,
       0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 4226780345
      [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1,
       0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0,
       0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 6186332345
      [0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0,
       1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0,
       1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0,
       1, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 9309368345
      [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0,
       0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1,
       0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0,
       0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1,
       1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 9982964345
      [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0,
       0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1,
       0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1,
       0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0,
       0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 12187460345
      [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0,
       1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0,
       0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1,
       0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0,
       1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 13442798345
      [0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1,
       1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1,
       0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0,
       0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 15310496345
      [0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
       1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1,
       0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 15402350345
      [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0,
       0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1,
       0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 20117522345
      [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 20423702345
      [0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · apply certify24 21066680345
      [0, 1, 1] (by decide) (by decide) (by decide +kernel)
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel

end A249609H4

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 :=
  ⟨A249609H4.column22, A249609H4.column23, A249609H4.column24⟩
