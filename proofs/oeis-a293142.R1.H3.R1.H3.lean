import OMAReductions.R_oeis_a293142_R1_H3_R1

-- Step oeis-a293142.R1.H3.R1.H3: hypothesis H3 of reduction oeis-a293142.R1.H3.R1
-- Credit: @emirhanbakir
-- H3 := ∀ p : ℕ, p ∈ S 5 → p < 5 ^ 12 → p ≤ 3121


namespace A293142H3

open OMA.S_oeis_a293142

/-! ### Part 1: Kernel-fast bitmask sieve engine -/

private inductive BTree where
  | leaf (v : ℕ)
  | node (l r : BTree)

private def bget : BTree → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, i =>
    match Nat.beq (Nat.land i 1) 0 with
    | true => bget l (Nat.shiftRight i 1)
    | false => bget r (Nat.shiftRight i 1)

private def bbuild (f : ℕ → ℕ) : ℕ → ℕ → ℕ → BTree
  | 0, base, _ => .leaf (f base)
  | d + 1, base, stride =>
    .node (bbuild f d base (Nat.mul stride 2))
          (bbuild f d (Nat.add base stride) (Nat.mul stride 2))

private def bitDepth (p : ℕ) : ℕ :=
  match Nat.ble p 4 with
  | true => 2
  | false =>
    match Nat.ble p 8 with
    | true => 3
    | false =>
      match Nat.ble p 16 with
      | true => 4
      | false =>
        match Nat.ble p 32 with
        | true => 5
        | false =>
          match Nat.ble p 64 with
          | true => 6
          | false =>
            match Nat.ble p 128 with
            | true => 7
            | false => 8

private def stepKeep (p wmod sh : ℕ) (prev : BTree) : BTree :=
  let depth := bitDepth p
  bbuild (fun r =>
    match Nat.ble p r with
    | true => 0
    | false =>
      let r1 := Nat.mod (Nat.add r wmod) p
      let r2 := Nat.mod (Nat.add r1 wmod) p
      let r3 := Nat.mod (Nat.add r2 wmod) p
      let r4 := Nat.mod (Nat.add r3 wmod) p
      let v1 := bget prev r1
      let v2 := Nat.shiftLeft (bget prev r2) sh
      let v3 := Nat.shiftLeft (bget prev r3) (Nat.mul 2 sh)
      let v4 := Nat.shiftLeft (bget prev r4) (Nat.mul 3 sh)
      Nat.lor (Nat.lor v1 v2) (Nat.lor v3 v4)
  ) depth 0 1

private def buildKeepGo (p : ℕ) : List ℕ → ℕ → BTree → BTree
  | [], _, cur => cur
  | w :: ws, sh, cur => buildKeepGo p ws (Nat.mul 4 sh) (stepKeep p (Nat.mod w p) sh cur)

private def buildKeep (p : ℕ) (ws : List ℕ) : BTree :=
  let init := bbuild (fun r => match Nat.beq r 0 with | true => 0 | false => 1) (bitDepth p) 0 1
  buildKeepGo p ws 1 init

private def buildMinMask (d0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | s + 1, sh, m =>
    let v1 := match Nat.ble d0 1 with | true => m | false => 0
    let v2 := match Nat.ble d0 2 with | true => Nat.shiftLeft m sh | false => 0
    let v3 := match Nat.ble d0 3 with | true => Nat.shiftLeft m (Nat.mul 2 sh) | false => 0
    let v4 := Nat.shiftLeft m (Nat.mul 3 sh)
    buildMinMask d0 s (Nat.mul 4 sh) (Nat.lor (Nat.lor v1 v2) (Nat.lor v3 v4))

private def buildParMask : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, me, mo => (me, mo)
  | s + 1, sh, me, mo =>
    let ne := Nat.lor (Nat.lor mo (Nat.shiftLeft me sh))
                      (Nat.lor (Nat.shiftLeft mo (Nat.mul 2 sh)) (Nat.shiftLeft me (Nat.mul 3 sh)))
    let no := Nat.lor (Nat.lor me (Nat.shiftLeft mo sh))
                      (Nat.lor (Nat.shiftLeft me (Nat.mul 2 sh)) (Nat.shiftLeft mo (Nat.mul 3 sh)))
    buildParMask s (Nat.mul 4 sh) ne no

private def valBOfIdx : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | s + 1, k, p, acc =>
    let d := Nat.add (Nat.land k 3) 1
    valBOfIdx s (Nat.shiftRight k 2) (Nat.mul p 5) (Nat.add acc (Nat.mul d p))

private def stepRot (p5m1 v : ℕ) : ℕ := Nat.add (Nat.div v 5) (Nat.mul (Nat.mod v 5) p5m1)

private def rotN (p5m1 : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | j + 1, v => rotN p5m1 j (stepRot p5m1 v)

private def checkWits (splitB p5A p5m1 maxQ accA : ℕ) : List ℕ → ℕ → ℕ
  | [], km => km
  | w :: ws, km =>
    let bit := Nat.shiftRight w 16
    let rot := Nat.land (Nat.shiftRight w 12) 15
    let q := Nat.land w 4095
    match Nat.ble 2 q with
    | false => 0
    | true =>
      match Nat.ble q maxQ with
      | false => 0
      | true =>
        let v := Nat.add accA (Nat.mul p5A (valBOfIdx splitB bit 1 0))
        let rv := rotN p5m1 rot v
        match Nat.beq (Nat.mod rv q) 0 with
        | false => 0
        | true => checkWits splitB p5A p5m1 maxQ accA ws (Nat.lor km (Nat.shiftLeft 1 bit))

private def w0List (splitA splitB : ℕ) : List ℕ :=
  (List.range splitB).map (fun i => 5 ^ (splitA + i))

private def rotWList (L splitB k : ℕ) : List ℕ :=
  (List.range splitB).map (fun i => if k ≤ i then 5 ^ (i - k) else 5 ^ (L - k + i))

private def applyInv (accA : ℕ) : List (ℕ × BTree) → ℕ → ℕ
  | [], alive => alive
  | (p, t) :: rest, alive =>
    let a2 := Nat.land alive (bget t (Nat.mod accA p))
    match Nat.beq a2 0 with
    | true => 0
    | false => applyInv accA rest a2

private def applyLows (p c accA : ℕ) (t : BTree) : List ℕ → ℕ → ℕ
  | [], alive => alive
  | lv :: lvs, alive =>
    let r := Nat.mod (Nat.add accA (Nat.mul c lv)) p
    let a2 := Nat.land alive (bget t r)
    match Nat.beq a2 0 with
    | true => 0
    | false => applyLows p c accA t lvs a2

private def applyRotBs (p accA : ℕ) : List (ℕ × BTree) → ℕ → ℕ
  | [], alive => alive
  | (mul5, t) :: rest, alive =>
    let r := Nat.mod (Nat.mul mul5 accA) p
    let a2 := Nat.land alive (bget t r)
    match Nat.beq a2 0 with
    | true => 0
    | false => applyRotBs p accA rest a2

private def applyRotFull (accA : ℕ) (lows : List ℕ) : List (ℕ × ℕ × BTree × List (ℕ × BTree)) → ℕ → ℕ
  | [], alive => alive
  | (p, c, tA, tBs) :: rest, alive =>
    let a1 := applyLows p c accA tA lows alive
    match Nat.beq a1 0 with
    | true => 0
    | false =>
      let a2 := applyRotBs p accA tBs a1
      match Nat.beq a2 0 with
      | true => 0
      | false => applyRotFull accA lows rest a2

private def applyRotHalf (accA : ℕ) (lows : List ℕ) : List (ℕ × ℕ × BTree) → ℕ → ℕ
  | [], alive => alive
  | (p, c, tA) :: rest, alive =>
    let a1 := applyLows p c accA tA lows alive
    match Nat.beq a1 0 with
    | true => 0
    | false => applyRotHalf accA lows rest a1

private def pickMinM (m1 m2 m3 m4 d0 : ℕ) : ℕ :=
  match d0 with | 1 => m1 | 2 => m2 | 3 => m3 | _ => m4

private def checkPrefixCore (splitB p5A p5m1 maxQ : ℕ)
    (minM1 minM2 minM3 minM4 : ℕ) (parM : ℕ × ℕ)
    (invT : List (ℕ × BTree))
    (rotFT : List (ℕ × ℕ × BTree × List (ℕ × BTree)))
    (rotHT : List (ℕ × ℕ × BTree))
    (d0 accA parA : ℕ) (lows : List ℕ) (all1A : Bool) (wits : List ℕ) : Bool :=
  let mm := pickMinM minM1 minM2 minM3 minM4 d0
  let pm := match Nat.beq parA 1 with | true => parM.1 | false => parM.2
  let a0 := Nat.land mm pm
  let a0 := match all1A with | true => Nat.sub a0 (Nat.land a0 1) | false => a0
  let a1 := applyInv accA invT a0
  match Nat.beq a1 0 with
  | true => true
  | false =>
    let a2 := applyRotFull accA lows rotFT a1
    match Nat.beq a2 0 with
    | true => true
    | false =>
      let a3 := applyRotHalf accA lows rotHT a2
      match Nat.beq a3 0 with
      | true => true
      | false =>
        let km := checkWits splitB p5A p5m1 maxQ accA wits 0
        Nat.beq (Nat.land a3 km) a3

private def runStep (f : List (List ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Option (List (List ℕ)))
    (idx d0 accA parA : ℕ) (lows : List ℕ) (all1A : Bool)
    (d : ℕ) (cur : Option (List (List ℕ))) : Option (List (List ℕ)) :=
  match cur with
  | none => none
  | some wcur =>
    let lo := match Nat.beq idx 0 with | true => 1 | false => d0
    match Nat.ble lo d with
    | false => some wcur
    | true =>
      let nd0 := match Nat.beq idx 0 with | true => d | false => d0
      let nacc := Nat.add accA (Nat.mul d (Nat.pow 5 idx))
      let npar := Nat.mod (Nat.add parA d) 2
      let nall1 := match all1A with | true => Nat.beq d 1 | false => false
      f wcur (Nat.add idx 1) nd0 nacc npar (nacc :: lows) nall1

private def runAll (chk : ℕ → ℕ → ℕ → List ℕ → Bool → List ℕ → Bool) :
    ℕ → List (List ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Option (List (List ℕ))
  | 0, ws, _, d0, accA, parA, lows, all1A =>
    match ws with
    | [] => none
    | w :: rest =>
      match chk d0 accA parA lows all1A w with
      | true => some rest
      | false => none
  | rem + 1, ws, idx, d0, accA, parA, lows, all1A =>
    let s := runStep (runAll chk rem) idx d0 accA parA lows all1A
    s 4 (s 3 (s 2 (s 1 (some ws))))

private def verifyLen (L splitA splitB maxQ : ℕ)
    (invPs rotFullPs rotHalfPs : List ℕ) (wits : List (List ℕ)) : Bool :=
  let w0 := w0List splitA splitB
  let c5L := 5 ^ L - 1
  let invT := invPs.map (fun p => (p, buildKeep p w0))
  let rotFT := rotFullPs.map (fun p =>
    (p, Nat.mod c5L p, buildKeep p w0,
     (List.range (splitB - 1)).map (fun i =>
       (5 ^ (splitB - (i + 1)), buildKeep p (rotWList L splitB (i + 1))))))
  let rotHT := rotHalfPs.map (fun p => (p, Nat.mod c5L p, buildKeep p w0))
  let minM1 := buildMinMask 1 splitB 1 1
  let minM2 := buildMinMask 2 splitB 1 1
  let minM3 := buildMinMask 3 splitB 1 1
  let minM4 := buildMinMask 4 splitB 1 1
  let parM := buildParMask splitB 1 1 0
  let chk := checkPrefixCore splitB (5 ^ splitA) (5 ^ (L - 1)) maxQ
    minM1 minM2 minM3 minM4 parM invT rotFT rotHT
  match runAll chk splitA wits 0 1 0 0 [0] true with
  | some _ => true
  | none => false

/-! ### Part 2: Core bit & Nat helpers -/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

private lemma nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; simp
private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro ht; exact h (Nat.eq_of_beq_eq_true ht)
private lemma nat_ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h
private lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro ht; have := Nat.le_of_ble_eq_true ht; omega

private lemma testBit_lor_left {a b i : ℕ} (h : a.testBit i = true) :
    (Nat.lor a b).testBit i = true := by
  rw [nat_lor_eq, Nat.testBit_lor, h]; rfl

private lemma testBit_lor_right {a b i : ℕ} (h : b.testBit i = true) :
    (Nat.lor a b).testBit i = true := by
  rw [nat_lor_eq, Nat.testBit_lor, h]; simp

private lemma testBit_land_true {a b i : ℕ} (ha : a.testBit i = true) (hb : b.testBit i = true) :
    (Nat.land a b).testBit i = true := by
  rw [nat_land_eq, Nat.testBit_and, ha, hb]; rfl

private lemma testBit_shiftLeft_add (m s k : ℕ) :
    (Nat.shiftLeft m s).testBit (k + s) = m.testBit k := by
  rw [nat_shl_eq, Nat.testBit_shiftLeft]; simp

private lemma ne_zero_of_testBit {a i : ℕ} (h : a.testBit i = true) : a ≠ 0 := by
  intro ha; subst ha; simp at h

private lemma testBit_clear_zero {a k : ℕ} (hk : k ≠ 0) (ha : a.testBit k = true) :
    (Nat.sub a (Nat.land a 1)).testBit k = true := by
  rw [nat_sub_eq, nat_land_eq]
  have h1 : a &&& 1 = a % 2 := by simp [Nat.and_two_pow_sub_one_eq_mod a 1]
  rw [h1, show a - a % 2 = 2 * (a / 2) by omega]
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨k', rfl⟩
  rw [Nat.testBit_succ] at ha
  simpa [Nat.testBit_succ] using ha

private lemma not_prime_of_mod_zero {v p : ℕ} (hp2 : 2 ≤ p) (hpv : p < v) (hmod : v % p = 0) :
    ¬ v.Prime := by
  intro hv
  have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero hmod
  rcases hv.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

/-! ### Part 3: Digit indexing, `bget`/`bbuild`, `buildKeep`, masks -/

private def idxOfDigits : List ℕ → ℕ
  | [] => 0
  | d :: ds => (d - 1) + 4 * idxOfDigits ds

private lemma idxOfDigits_append_singleton (ts : List ℕ) (d : ℕ) :
    idxOfDigits (ts ++ [d]) = idxOfDigits ts + (d - 1) * 4 ^ ts.length := by
  induction ts with
  | nil => simp [idxOfDigits]
  | cons a as ih =>
    simp only [List.cons_append, idxOfDigits, ih, List.length_cons, pow_succ]
    ring

private lemma idxOfDigits_eq_zero_iff (B : List ℕ) (hB : ∀ d ∈ B, 1 ≤ d ∧ d ≤ 4) :
    idxOfDigits B = 0 ↔ ∀ d ∈ B, d = 1 := by
  induction B with
  | nil => simp [idxOfDigits]
  | cons d ds ih =>
    have hd := hB d (by simp)
    have hds := ih (fun x hx => hB x (by simp [hx]))
    simp only [idxOfDigits, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      exact ⟨by omega, hds.mp (by omega)⟩
    · rintro ⟨rfl, hrest⟩
      have h2 := hds.mpr hrest
      omega

private lemma valBOfIdx_idxOfDigits (B : List ℕ) (hB : ∀ d ∈ B, 1 ≤ d ∧ d ≤ 4) (p acc : ℕ) :
    valBOfIdx B.length (idxOfDigits B) p acc = acc + p * Nat.ofDigits 5 B := by
  induction B generalizing p acc with
  | nil => simp [valBOfIdx]
  | cons d ds ih =>
    have hd := hB d (by simp)
    have hds : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 4 := fun x hx => hB x (by simp [hx])
    simp only [List.length_cons, valBOfIdx, idxOfDigits, nat_land_eq, nat_shr_eq, nat_add_eq, nat_mul_eq]
    have hland : (d - 1 + 4 * idxOfDigits ds) &&& 3 = d - 1 := by
      have h3 : (3 : ℕ) = 2 ^ 2 - 1 := by decide
      rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hshr : (d - 1 + 4 * idxOfDigits ds) >>> 2 = idxOfDigits ds := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hland, hshr, show d - 1 + 1 = d by omega, ih hds]
    simp only [Nat.ofDigits_cons]
    ring

private lemma bget_bbuild (f : ℕ → ℕ) (depth base stride i : ℕ) (hi : i < 2 ^ depth) :
    bget (bbuild f depth base stride) i = f (base + stride * i) := by
  induction depth generalizing base stride i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [bbuild, bget]
  | succ d ih =>
    simp only [bbuild, bget, nat_land_eq, nat_shr_eq, nat_add_eq, nat_mul_eq]
    have hland : i &&& 1 = i % 2 := by simp [Nat.and_two_pow_sub_one_eq_mod i 1]
    have hshr : i >>> 1 = i / 2 := by simpa using Nat.shiftRight_eq_div_pow i 1
    rw [hland, hshr]
    have hdiv_lt : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    by_cases hpar : i % 2 = 0
    · rw [nat_beq_true hpar]
      simp only []
      rw [ih base (stride * 2) (i / 2) hdiv_lt]
      congr 1; nlinarith [Nat.div_add_mod i 2]
    · have hpar1 : i % 2 = 1 := by omega
      rw [nat_beq_false (by omega : i % 2 ≠ 0)]
      simp only []
      rw [ih (base + stride) (stride * 2) (i / 2) hdiv_lt]
      congr 1; nlinarith [Nat.div_add_mod i 2]

private lemma bitDepth_spec {p : ℕ} (hp : p ≤ 256) : p ≤ 2 ^ bitDepth p := by
  unfold bitDepth
  by_cases h1 : p ≤ 4
  · rw [nat_ble_true h1]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []
  by_cases h2 : p ≤ 8
  · rw [nat_ble_true h2]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []
  by_cases h3 : p ≤ 16
  · rw [nat_ble_true h3]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []
  by_cases h4 : p ≤ 32
  · rw [nat_ble_true h4]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []
  by_cases h5 : p ≤ 64
  · rw [nat_ble_true h5]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []
  by_cases h6 : p ≤ 128
  · rw [nat_ble_true h6]; simp; omega
  rw [nat_ble_false (by omega)]; simp only []; omega

private def wsum : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, d :: ds => w * d + wsum ws ds

private lemma wsum_append_singleton (ws ds : List ℕ) (w d : ℕ) (hlen : ds.length = ws.length) :
    wsum (ws ++ [w]) (ds ++ [d]) = wsum ws ds + w * d := by
  induction ws generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [wsum]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ds with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.cons_append, wsum, ih bs (by simpa using hlen)]
      ring

private lemma testBit_stepKeep {p w sh : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    {prev : BTree} {P : List ℕ} {wsP : List ℕ}
    (hsh : sh = 4 ^ P.length)
    (hprev : ∀ r < p, (r + wsum wsP P) % p ≠ 0 → (bget prev r).testBit (idxOfDigits P) = true)
    {r d : ℕ} (hr : r < p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hnz : (r + (wsum wsP P + w * d)) % p ≠ 0) :
    (bget (stepKeep p (Nat.mod w p) sh prev) r).testBit (idxOfDigits (P ++ [d])) = true := by
  have hr_bd : r < 2 ^ bitDepth p := lt_of_lt_of_le hr (bitDepth_spec hp256)
  unfold stepKeep
  rw [bget_bbuild _ _ 0 1 r hr_bd]
  simp only [Nat.zero_add, Nat.one_mul]
  rw [nat_ble_false hr]
  simp only []
  rw [idxOfDigits_append_singleton, ← hsh]
  set r1 := Nat.mod (Nat.add r (Nat.mod w p)) p
  set r2 := Nat.mod (Nat.add r1 (Nat.mod w p)) p
  set r3 := Nat.mod (Nat.add r2 (Nat.mod w p)) p
  set r4 := Nat.mod (Nat.add r3 (Nat.mod w p)) p
  have hr1_eq : r1 = (r + w * 1) % p := by
    change (r + w % p) % p = (r + w * 1) % p
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; simp
  have hr2_eq : r2 = (r + w * 2) % p := by
    change (r1 + w % p) % p = (r + w * 2) % p
    rw [hr1_eq, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
  have hr3_eq : r3 = (r + w * 3) % p := by
    change (r2 + w % p) % p = (r + w * 3) % p
    rw [hr2_eq, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
  have hr4_eq : r4 = (r + w * 4) % p := by
    change (r3 + w % p) % p = (r + w * 4) % p
    rw [hr3_eq, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
  have hcheck : ((r + w * d) % p + wsum wsP P) % p ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : r + w * d + wsum wsP P = r + (wsum wsP P + w * d) := by ring
    rwa [this]
  interval_cases d
  · have hb := hprev r1 (by rw [hr1_eq]; exact Nat.mod_lt _ (by omega)) (by rwa [hr1_eq])
    rw [show idxOfDigits P + (1 - 1) * sh = idxOfDigits P by simp]
    exact testBit_lor_left (testBit_lor_left hb)
  · have hb := hprev r2 (by rw [hr2_eq]; exact Nat.mod_lt _ (by omega)) (by rwa [hr2_eq])
    rw [show idxOfDigits P + (2 - 1) * sh = idxOfDigits P + sh by simp]
    exact testBit_lor_left (testBit_lor_right ((testBit_shiftLeft_add _ sh _).trans hb))
  · have hb := hprev r3 (by rw [hr3_eq]; exact Nat.mod_lt _ (by omega)) (by rwa [hr3_eq])
    rw [show idxOfDigits P + (3 - 1) * sh = idxOfDigits P + Nat.mul 2 sh by simp]
    exact testBit_lor_right (testBit_lor_left ((testBit_shiftLeft_add _ (Nat.mul 2 sh) _).trans hb))
  · have hb := hprev r4 (by rw [hr4_eq]; exact Nat.mod_lt _ (by omega)) (by rwa [hr4_eq])
    rw [show idxOfDigits P + (4 - 1) * sh = idxOfDigits P + Nat.mul 3 sh by simp]
    exact testBit_lor_right (testBit_lor_right ((testBit_shiftLeft_add _ (Nat.mul 3 sh) _).trans hb))

private lemma testBit_buildKeepGo {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) :
    ∀ (wsRem wsPref P BRem : List ℕ) (cur : BTree),
    P.length = wsPref.length →
    BRem.length = wsRem.length →
    (∀ d ∈ BRem, 1 ≤ d ∧ d ≤ 4) →
    (∀ r < p, (r + wsum wsPref P) % p ≠ 0 → (bget cur r).testBit (idxOfDigits P) = true) →
    ∀ r < p, (r + wsum (wsPref ++ wsRem) (P ++ BRem)) % p ≠ 0 →
      (bget (buildKeepGo p wsRem (4 ^ P.length) cur) r).testBit (idxOfDigits (P ++ BRem)) = true := by
  intro wsRem
  induction wsRem with
  | nil =>
    intro wsPref P BRem cur _ hlen _ hcur r hr hnz
    cases BRem with
    | nil =>
      simp only [List.append_nil, buildKeepGo] at hnz ⊢
      exact hcur r hr hnz
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    intro wsPref P BRem cur hP hB hBd hcur r hr hnz
    cases BRem with
    | nil => simp at hB
    | cons d ds =>
      have hd := hBd d (by simp)
      have hds : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 4 := fun x hx => hBd x (by simp [hx])
      have hstep : ∀ r' < p, (r' + wsum (wsPref ++ [w]) (P ++ [d])) % p ≠ 0 →
          (bget (stepKeep p (Nat.mod w p) (4 ^ P.length) cur) r').testBit (idxOfDigits (P ++ [d])) = true := by
        intro r' hr' hnz'
        rw [wsum_append_singleton wsPref P w d hP] at hnz'
        exact testBit_stepKeep hp2 hp256 rfl hcur hr' hd.1 hd.2 hnz'
      have hpow : Nat.mul 4 (4 ^ P.length) = 4 ^ (P ++ [d]).length := by
        simp [pow_succ, mul_comm]
      simp only [buildKeepGo]
      rw [hpow]
      have hassoc1 : wsPref ++ w :: ws = (wsPref ++ [w]) ++ ws := by simp
      have hassoc2 : P ++ d :: ds = (P ++ [d]) ++ ds := by simp
      rw [hassoc2]
      rw [hassoc1, hassoc2] at hnz
      exact ih (wsPref ++ [w]) (P ++ [d]) ds _ (by simp [hP]) (by simpa using hB) hds hstep r hr hnz

private lemma testBit_buildKeep {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (ws B : List ℕ) (hlen : B.length = ws.length) (hB : ∀ d ∈ B, 1 ≤ d ∧ d ≤ 4)
    (r : ℕ) (hr : r < p) (hnz : (r + wsum ws B) % p ≠ 0) :
    (bget (buildKeep p ws) r).testBit (idxOfDigits B) = true := by
  unfold buildKeep
  have hinit : ∀ r' < p, (r' + wsum [] []) % p ≠ 0 →
      (bget (bbuild (fun r => match Nat.beq r 0 with | true => 0 | false => 1) (bitDepth p) 0 1) r').testBit (idxOfDigits []) = true := by
    intro r' hr' hnz'
    have hr'_bd : r' < 2 ^ bitDepth p := lt_of_lt_of_le hr' (bitDepth_spec hp256)
    rw [bget_bbuild _ _ 0 1 r' hr'_bd]
    simp only [Nat.zero_add, Nat.one_mul, idxOfDigits]
    have hr0 : r' ≠ 0 := by intro h; subst h; simp [wsum] at hnz'
    rw [nat_beq_false hr0]; decide
  simpa using testBit_buildKeepGo hp2 hp256 ws [] [] B _ rfl hlen hB hinit r hr (by simpa using hnz)

private lemma testBit_buildMinMask {d0 : ℕ} (hd0 : 1 ≤ d0) :
    ∀ (s : ℕ) (P BRem : List ℕ) (m : ℕ),
    BRem.length = s →
    (∀ d ∈ BRem, d0 ≤ d ∧ d ≤ 4) →
    m.testBit (idxOfDigits P) = true →
    (buildMinMask d0 s (4 ^ P.length) m).testBit (idxOfDigits (P ++ BRem)) = true := by
  intro s
  induction s with
  | zero =>
    intro P BRem m hlen _ hm
    cases BRem with
    | nil => simpa [buildMinMask] using hm
    | cons _ _ => simp at hlen
  | succ s ih =>
    intro P BRem m hlen hBd hm
    cases BRem with
    | nil => simp at hlen
    | cons d ds =>
      have hd := hBd d (by simp)
      have hds : ∀ x ∈ ds, d0 ≤ x ∧ x ≤ 4 := fun x hx => hBd x (by simp [hx])
      simp only [buildMinMask]
      have hpow : Nat.mul 4 (4 ^ P.length) = 4 ^ (P ++ [d]).length := by
        simp [pow_succ, mul_comm]
      rw [hpow, show P ++ d :: ds = (P ++ [d]) ++ ds by simp]
      apply ih (P ++ [d]) ds _ (by simpa using hlen) hds
      rw [idxOfDigits_append_singleton]
      have hd1 : 1 ≤ d := by omega
      have hd4 : d ≤ 4 := hd.2
      interval_cases d
      · rw [nat_ble_true (by omega : d0 ≤ 1)]
        rw [show idxOfDigits P + (1 - 1) * 4 ^ P.length = idxOfDigits P by simp]
        exact testBit_lor_left (testBit_lor_left hm)
      · rw [nat_ble_true (by omega : d0 ≤ 2)]
        rw [show idxOfDigits P + (2 - 1) * 4 ^ P.length = idxOfDigits P + 4 ^ P.length by simp]
        exact testBit_lor_left (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans hm))
      · rw [nat_ble_true (by omega : d0 ≤ 3)]
        rw [show idxOfDigits P + (3 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 2 (4 ^ P.length) by simp]
        exact testBit_lor_right (testBit_lor_left ((testBit_shiftLeft_add _ _ _).trans hm))
      · rw [show idxOfDigits P + (4 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 3 (4 ^ P.length) by simp]
        exact testBit_lor_right (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans hm))

private lemma testBit_buildParMask :
    ∀ (s : ℕ) (P BRem : List ℕ) (me mo : ℕ),
    BRem.length = s →
    (∀ d ∈ BRem, 1 ≤ d ∧ d ≤ 4) →
    (P.sum % 2 = 0 → me.testBit (idxOfDigits P) = true) →
    (P.sum % 2 = 1 → mo.testBit (idxOfDigits P) = true) →
    ((P ++ BRem).sum % 2 = 0 → (buildParMask s (4 ^ P.length) me mo).1.testBit (idxOfDigits (P ++ BRem)) = true) ∧
    ((P ++ BRem).sum % 2 = 1 → (buildParMask s (4 ^ P.length) me mo).2.testBit (idxOfDigits (P ++ BRem)) = true) := by
  intro s
  induction s with
  | zero =>
    intro P BRem me mo hlen _ hme hmo
    cases BRem with
    | nil => simpa [buildParMask] using And.intro hme hmo
    | cons _ _ => simp at hlen
  | succ s ih =>
    intro P BRem me mo hlen hBd hme hmo
    cases BRem with
    | nil => simp at hlen
    | cons d ds =>
      have hd := hBd d (by simp)
      have hds : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 4 := fun x hx => hBd x (by simp [hx])
      simp only [buildParMask]
      have hpow : Nat.mul 4 (4 ^ P.length) = 4 ^ (P ++ [d]).length := by
        simp [pow_succ, mul_comm]
      rw [hpow, show P ++ d :: ds = (P ++ [d]) ++ ds by simp]
      apply ih (P ++ [d]) ds _ _ (by simpa using hlen) hds
      · intro hsum
        rw [idxOfDigits_append_singleton]
        simp only [List.sum_append, List.sum_singleton] at hsum
        rcases hd with ⟨hd1, hd4⟩
        interval_cases d
        · have : P.sum % 2 = 1 := by omega
          rw [show idxOfDigits P + (1 - 1) * 4 ^ P.length = idxOfDigits P by simp]
          exact testBit_lor_left (testBit_lor_left (hmo this))
        · have : P.sum % 2 = 0 := by omega
          rw [show idxOfDigits P + (2 - 1) * 4 ^ P.length = idxOfDigits P + 4 ^ P.length by simp]
          exact testBit_lor_left (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans (hme this)))
        · have : P.sum % 2 = 1 := by omega
          rw [show idxOfDigits P + (3 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 2 (4 ^ P.length) by simp]
          exact testBit_lor_right (testBit_lor_left ((testBit_shiftLeft_add _ _ _).trans (hmo this)))
        · have : P.sum % 2 = 0 := by omega
          rw [show idxOfDigits P + (4 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 3 (4 ^ P.length) by simp]
          exact testBit_lor_right (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans (hme this)))
      · intro hsum
        rw [idxOfDigits_append_singleton]
        simp only [List.sum_append, List.sum_singleton] at hsum
        rcases hd with ⟨hd1, hd4⟩
        interval_cases d
        · have : P.sum % 2 = 0 := by omega
          rw [show idxOfDigits P + (1 - 1) * 4 ^ P.length = idxOfDigits P by simp]
          exact testBit_lor_left (testBit_lor_left (hme this))
        · have : P.sum % 2 = 1 := by omega
          rw [show idxOfDigits P + (2 - 1) * 4 ^ P.length = idxOfDigits P + 4 ^ P.length by simp]
          exact testBit_lor_left (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans (hmo this)))
        · have : P.sum % 2 = 0 := by omega
          rw [show idxOfDigits P + (3 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 2 (4 ^ P.length) by simp]
          exact testBit_lor_right (testBit_lor_left ((testBit_shiftLeft_add _ _ _).trans (hme this)))
        · have : P.sum % 2 = 1 := by omega
          rw [show idxOfDigits P + (4 - 1) * 4 ^ P.length = idxOfDigits P + Nat.mul 3 (4 ^ P.length) by simp]
          exact testBit_lor_right (testBit_lor_right ((testBit_shiftLeft_add _ _ _).trans (hmo this)))

/-! ### Part 4: Rotation identities & witness soundness -/

private lemma ofDigits_lower_bound {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) :
    5 ^ u.length ≤ 4 * Nat.ofDigits 5 u + 1 := by
  induction u with
  | nil => simp
  | cons d t ih =>
    have hd : 1 ≤ d := hu d (by simp)
    have ht := ih (fun x hx => hu x (by simp [hx]))
    simp only [List.length_cons, Nat.ofDigits_cons, pow_succ]
    omega

private lemma ofDigits_mod_two (u : List ℕ) : Nat.ofDigits 5 u % 2 = u.sum % 2 := by
  induction u with
  | nil => simp
  | cons d t ih => simp only [Nat.ofDigits_cons, List.sum_cons]; omega

private lemma ofDigits_rotate_one_eq (d : ℕ) (t : List ℕ) :
    Nat.ofDigits 5 ((d :: t).rotate 1) = Nat.ofDigits 5 t + d * 5 ^ t.length := by
  rw [List.rotate_cons_succ, List.rotate_zero, Nat.ofDigits_append]
  simp [Nat.mul_comm]

private lemma five_mul_ofDigits_rotate_one {u : List ℕ} (hu : u ≠ []) :
    5 * Nat.ofDigits 5 (u.rotate 1) = Nat.ofDigits 5 u + u.head hu * (5 ^ u.length - 1) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons d t =>
    rw [ofDigits_rotate_one_eq]
    simp only [List.head_cons, List.length_cons, Nat.ofDigits_cons, pow_succ]
    have hpow : 1 ≤ 5 ^ t.length * 5 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    zify [hpow]
    ring

private lemma stepRot_ofDigits {u : List ℕ} (hu : u ≠ []) (hlt : ∀ d ∈ u, d < 5) :
    stepRot (5 ^ (u.length - 1)) (Nat.ofDigits 5 u) = Nat.ofDigits 5 (u.rotate 1) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons d t =>
    have hd : d < 5 := hlt d (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel, stepRot, Nat.ofDigits_cons, nat_add_eq, nat_div_eq, nat_mul_eq, nat_mod_eq]
    rw [ofDigits_rotate_one_eq]
    have hdiv : (d + 5 * Nat.ofDigits 5 t) / 5 = Nat.ofDigits 5 t := by omega
    have hmod : (d + 5 * Nat.ofDigits 5 t) % 5 = d := by omega
    rw [hdiv, hmod]

private lemma rotN_ofDigits {u : List ℕ} (hu : u ≠ []) (hlt : ∀ d ∈ u, d < 5) (j : ℕ) :
    rotN (5 ^ (u.length - 1)) j (Nat.ofDigits 5 u) = Nat.ofDigits 5 (u.rotate j) := by
  induction j generalizing u with
  | zero => simp [rotN]
  | succ j ih =>
    simp only [rotN]
    rw [stepRot_ofDigits hu hlt]
    have hne : u.rotate 1 ≠ [] := by intro h; exact hu (by simpa using congrArg List.length h)
    have hlen : (u.rotate 1).length = u.length := List.length_rotate u 1
    have hlt' : ∀ d ∈ u.rotate 1, d < 5 := fun d hd => hlt d (List.mem_rotate.mp hd)
    rw [← hlen, ih hne hlt', List.rotate_rotate, Nat.add_comm]

private lemma wsum_w0List (splitA : ℕ) (B : List ℕ) :
    wsum (w0List splitA B.length) B = 5 ^ splitA * Nat.ofDigits 5 B := by
  induction B generalizing splitA with
  | nil => simp [w0List, wsum]
  | cons d ds ih =>
    simp only [List.length_cons, w0List, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : List.map ((fun i => 5 ^ (splitA + i)) ∘ Nat.succ) (List.range ds.length) =
        w0List (splitA + 1) ds.length := by
      unfold w0List
      apply List.map_congr_left
      intro i _; simp only [Function.comp_apply]; congr 1; omega
    rw [hmap, wsum, ih (splitA + 1), Nat.ofDigits_cons, pow_succ]
    ring

private lemma five_pow_mul_rotate_eq (A B : List ℕ) (j : ℕ) (hj : j ≤ A.length) :
    5 ^ j * Nat.ofDigits 5 ((A ++ B).rotate j) =
      Nat.ofDigits 5 A + (5 ^ (A ++ B).length - 1) * Nat.ofDigits 5 (A.take j) +
      wsum (w0List A.length B.length) B := by
  induction j with
  | zero =>
    simp [Nat.ofDigits_append, wsum_w0List]
  | succ j ih =>
    have hjlt : j < A.length := by omega
    have hAB_ne : (A ++ B).rotate j ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [List.length_rotate, List.length_append, List.length_nil] at hlen
      omega
    have hhead : ((A ++ B).rotate j).head hAB_ne = A[j]'hjlt := by
      rw [List.head_eq_getElem_zero]
      rw [List.getElem_rotate]
      have hlt_ab : 0 + j < (A ++ B).length := by rw [List.length_append]; omega
      have hmod : (0 + j) % (A ++ B).length = j := by rw [Nat.mod_eq_of_lt hlt_ab, Nat.zero_add]
      simp only [hmod]
      exact List.getElem_append_left hjlt
    have hrot : (A ++ B).rotate (j + 1) = ((A ++ B).rotate j).rotate 1 := by
      rw [List.rotate_rotate]
    have hmul := five_mul_ofDigits_rotate_one hAB_ne
    rw [List.length_rotate, hhead] at hmul
    have htake : Nat.ofDigits 5 (A.take (j + 1)) = Nat.ofDigits 5 (A.take j) + 5 ^ j * A[j]'hjlt := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some, Nat.ofDigits_append]
      simp [List.length_take, Nat.min_eq_left hjlt.le]
    calc 5 ^ (j + 1) * Nat.ofDigits 5 ((A ++ B).rotate (j + 1))
        = 5 ^ j * (5 * Nat.ofDigits 5 (((A ++ B).rotate j).rotate 1)) := by
            rw [hrot, pow_succ]; ring
      _ = 5 ^ j * (Nat.ofDigits 5 ((A ++ B).rotate j) + A[j]'hjlt * (5 ^ (A ++ B).length - 1)) := by
            rw [hmul]
      _ = 5 ^ j * Nat.ofDigits 5 ((A ++ B).rotate j) + (5 ^ (A ++ B).length - 1) * (5 ^ j * A[j]'hjlt) := by
            ring
      _ = Nat.ofDigits 5 A + (5 ^ (A ++ B).length - 1) * Nat.ofDigits 5 (A.take (j + 1)) +
          wsum (w0List A.length B.length) B := by
            rw [ih hjlt.le, htake]; ring

private lemma wsum_map_range (f : ℕ → ℕ) (B : List ℕ) :
    wsum ((List.range B.length).map f) B = ∑ i ∈ Finset.range B.length, f i * B.getD i 0 := by
  induction B generalizing f with
  | nil => simp [wsum]
  | cons d ds ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, wsum,
      Finset.sum_range_succ']
    have h1 : List.map (f ∘ Nat.succ) (List.range ds.length) = (List.range ds.length).map (fun i => f (i + 1)) := rfl
    rw [h1, ih (fun i => f (i + 1))]
    simp [add_comm]

private lemma ofDigits_eq_sum_range (u : List ℕ) :
    Nat.ofDigits 5 u = ∑ i ∈ Finset.range u.length, 5 ^ i * u.getD i 0 := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', pow_zero, one_mul,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

private lemma ofDigits_rotate_B_eq (A B : List ℕ) (k : ℕ) (hk : k < B.length) :
    Nat.ofDigits 5 ((A ++ B).rotate (A.length + k)) =
      5 ^ (B.length - k) * Nat.ofDigits 5 A + wsum (rotWList (A.length + B.length) B.length k) B := by
  have hrot : (A ++ B).rotate (A.length + k) = B.drop k ++ A ++ B.take k := by
    rw [← List.rotate_rotate, List.rotate_append_length_eq]
    rw [List.rotate_eq_drop_append_take (by simp; omega)]
    rw [List.drop_append_of_le_length hk.le, List.take_append_of_le_length hk.le, List.append_assoc]
  rw [hrot, Nat.ofDigits_append, Nat.ofDigits_append]
  have hlen_drop : (B.drop k).length = B.length - k := List.length_drop
  rw [hlen_drop]
  have hpow_eq : (B.drop k ++ A).length = B.length - k + A.length := by simp [hlen_drop]
  rw [hpow_eq, show B.length - k + A.length = A.length + B.length - k by omega]
  suffices h : wsum (rotWList (A.length + B.length) B.length k) B =
      Nat.ofDigits 5 (B.drop k) + 5 ^ (A.length + B.length - k) * Nat.ofDigits 5 (B.take k) by
    rw [h]; ring
  rw [rotWList, wsum_map_range, ofDigits_eq_sum_range (B.drop k), ofDigits_eq_sum_range (B.take k)]
  rw [Finset.mul_sum]
  have hsplit : B.length = k + (B.length - k) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  rw [add_comm]
  congr 1
  · rw [hlen_drop]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < B.length - k := Finset.mem_range.mp hi
    have hge : k ≤ k + i := Nat.le_add_right k i
    simp only [hge, ite_true, Nat.add_sub_cancel_left]
    have hget : (B.drop k).getD i 0 = B.getD (k + i) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hget]
  · rw [List.length_take, Nat.min_eq_left hk.le]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have hnot : ¬ k ≤ i := by omega
    simp only [hnot, ite_false]
    have hget : (B.take k).getD i 0 = B.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
    rw [hget, ← mul_assoc, ← pow_add, show A.length + (k + (B.length - k)) = A.length + B.length by omega]

/-! ### Part 5: `apply*`, `checkWits`, `runAll`, `verifyLen` soundness -/

private lemma applyInv_testBit {accA kB : ℕ} {ts : List (ℕ × BTree)} {alive : ℕ}
    (ha : alive.testBit kB = true)
    (hts : ∀ x ∈ ts, (bget x.2 (Nat.mod accA x.1)).testBit kB = true) :
    (applyInv accA ts alive).testBit kB = true := by
  induction ts generalizing alive with
  | nil => simpa [applyInv] using ha
  | cons x rest ih =>
    rcases x with ⟨p, t⟩
    simp only [applyInv]
    have h1 := hts (p, t) (by simp)
    have ha2 : (Nat.land alive (bget t (Nat.mod accA p))).testBit kB = true := testBit_land_true ha h1
    rw [nat_beq_false (ne_zero_of_testBit ha2)]
    exact ih ha2 (fun y hy => hts y (by simp [hy]))

private lemma applyLows_testBit {p c accA kB : ℕ} {t : BTree} {lows : List ℕ} {alive : ℕ}
    (ha : alive.testBit kB = true)
    (hlows : ∀ lv ∈ lows, (bget t (Nat.mod (Nat.add accA (Nat.mul c lv)) p)).testBit kB = true) :
    (applyLows p c accA t lows alive).testBit kB = true := by
  induction lows generalizing alive with
  | nil => simpa [applyLows] using ha
  | cons lv lvs ih =>
    simp only [applyLows]
    have h1 := hlows lv (by simp)
    have ha2 : (Nat.land alive (bget t (Nat.mod (Nat.add accA (Nat.mul c lv)) p))).testBit kB = true :=
      testBit_land_true ha h1
    rw [nat_beq_false (ne_zero_of_testBit ha2)]
    exact ih ha2 (fun x hx => hlows x (by simp [hx]))

private lemma applyRotBs_testBit {p accA kB : ℕ} {ts : List (ℕ × BTree)} {alive : ℕ}
    (ha : alive.testBit kB = true)
    (hts : ∀ x ∈ ts, (bget x.2 (Nat.mod (Nat.mul x.1 accA) p)).testBit kB = true) :
    (applyRotBs p accA ts alive).testBit kB = true := by
  induction ts generalizing alive with
  | nil => simpa [applyRotBs] using ha
  | cons x rest ih =>
    rcases x with ⟨mul5, t⟩
    simp only [applyRotBs]
    have h1 := hts (mul5, t) (by simp)
    have ha2 : (Nat.land alive (bget t (Nat.mod (Nat.mul mul5 accA) p))).testBit kB = true :=
      testBit_land_true ha h1
    rw [nat_beq_false (ne_zero_of_testBit ha2)]
    exact ih ha2 (fun y hy => hts y (by simp [hy]))

private lemma applyRotFull_testBit {accA kB : ℕ} {lows : List ℕ}
    {ts : List (ℕ × ℕ × BTree × List (ℕ × BTree))} {alive : ℕ}
    (ha : alive.testBit kB = true)
    (hts : ∀ x ∈ ts,
      (∀ lv ∈ lows, (bget x.2.2.1 (Nat.mod (Nat.add accA (Nat.mul x.2.1 lv)) x.1)).testBit kB = true) ∧
      (∀ y ∈ x.2.2.2, (bget y.2 (Nat.mod (Nat.mul y.1 accA) x.1)).testBit kB = true)) :
    (applyRotFull accA lows ts alive).testBit kB = true := by
  induction ts generalizing alive with
  | nil => simpa [applyRotFull] using ha
  | cons x rest ih =>
    rcases x with ⟨p, c, tA, tBs⟩
    simp only [applyRotFull]
    obtain ⟨hL, hB⟩ := hts (p, c, tA, tBs) (by simp)
    have ha1 := applyLows_testBit ha hL
    rw [nat_beq_false (ne_zero_of_testBit ha1)]
    have ha2 := applyRotBs_testBit ha1 hB
    rw [nat_beq_false (ne_zero_of_testBit ha2)]
    exact ih ha2 (fun y hy => hts y (by simp [hy]))

private lemma applyRotHalf_testBit {accA kB : ℕ} {lows : List ℕ}
    {ts : List (ℕ × ℕ × BTree)} {alive : ℕ}
    (ha : alive.testBit kB = true)
    (hts : ∀ x ∈ ts,
      ∀ lv ∈ lows, (bget x.2.2 (Nat.mod (Nat.add accA (Nat.mul x.2.1 lv)) x.1)).testBit kB = true) :
    (applyRotHalf accA lows ts alive).testBit kB = true := by
  induction ts generalizing alive with
  | nil => simpa [applyRotHalf] using ha
  | cons x rest ih =>
    rcases x with ⟨p, c, tA⟩
    simp only [applyRotHalf]
    have ha1 := applyLows_testBit ha (hts (p, c, tA) (by simp))
    rw [nat_beq_false (ne_zero_of_testBit ha1)]
    exact ih ha1 (fun y hy => hts y (by simp [hy]))

private lemma checkWits_sound {splitB p5A p5m1 maxQ accA kB : ℕ} {wits : List ℕ} {km : ℕ}
    (hkm : km.testBit kB = false)
    (hres : (checkWits splitB p5A p5m1 maxQ accA wits km).testBit kB = true) :
    ∃ rot q, 2 ≤ q ∧ q ≤ maxQ ∧
      (rotN p5m1 rot (accA + p5A * valBOfIdx splitB kB 1 0)) % q = 0 := by
  induction wits generalizing km with
  | nil =>
    simp [checkWits] at hres
    rw [hkm] at hres; exact absurd hres (by decide)
  | cons w ws ih =>
    simp only [checkWits] at hres
    set bit := Nat.shiftRight w 16
    set rot := Nat.land (Nat.shiftRight w 12) 15
    set q := Nat.land w 4095
    cases hq2 : Nat.ble 2 q
    · rw [hq2] at hres; simp at hres
    rw [hq2] at hres; simp only [] at hres
    cases hqm : Nat.ble q maxQ
    · rw [hqm] at hres; simp at hres
    rw [hqm] at hres; simp only [] at hres
    cases hmod : Nat.beq (Nat.mod (rotN p5m1 rot (Nat.add accA (Nat.mul p5A (valBOfIdx splitB bit 1 0)))) q) 0
    · rw [hmod] at hres; simp at hres
    rw [hmod] at hres; simp only [] at hres
    by_cases hbit : bit = kB
    · subst hbit
      exact ⟨rot, q, Nat.le_of_ble_eq_true hq2, Nat.le_of_ble_eq_true hqm, Nat.eq_of_beq_eq_true hmod⟩
    · apply ih _ hres
      rw [nat_lor_eq, Nat.testBit_lor, hkm, nat_shl_eq, Nat.testBit_shiftLeft]
      simp only [Bool.false_or]
      by_cases hle : bit ≤ kB
      · have hpos : kB - bit ≠ 0 := by omega
        have h1 : (1 : ℕ).testBit (kB - bit) = false := by
          rcases Nat.exists_eq_succ_of_ne_zero hpos with ⟨m, hm⟩
          rw [hm, Nat.testBit_succ]; simp
        simp [hle, h1]
      · simp [hle]

private lemma runStep_isSome_arg {f : List (List ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Option (List (List ℕ))}
    {idx d0 accA parA : ℕ} {lows : List ℕ} {all1A : Bool} {d : ℕ} {cur : Option (List (List ℕ))}
    (h : (runStep f idx d0 accA parA lows all1A d cur).isSome = true) : cur.isSome = true := by
  cases cur with
  | none => simp [runStep] at h
  | some _ => rfl

private lemma runStep_extract {f : List (List ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Option (List (List ℕ))}
    {idx d0 accA parA : ℕ} {lows : List ℕ} {all1A : Bool} {d : ℕ} {cur : Option (List (List ℕ))}
    (hlo : (if idx = 0 then 1 else d0) ≤ d)
    (h : (runStep f idx d0 accA parA lows all1A d cur).isSome = true) :
    ∃ wcur ws'',
      f wcur (idx + 1) (if idx = 0 then d else d0) (accA + d * 5 ^ idx) ((parA + d) % 2)
        ((accA + d * 5 ^ idx) :: lows) (if all1A then Nat.beq d 1 else false) = some ws'' := by
  cases cur with
  | none => simp [runStep] at h
  | some wcur =>
    simp only [runStep] at h
    have hlo_eq : (match Nat.beq idx 0 with | true => 1 | false => d0) = if idx = 0 then 1 else d0 := by
      by_cases hi : idx = 0
      · subst hi; rfl
      · rw [nat_beq_false hi]; simp [hi]
    have hnd0_eq : (match Nat.beq idx 0 with | true => d | false => d0) = if idx = 0 then d else d0 := by
      by_cases hi : idx = 0
      · subst hi; rfl
      · rw [nat_beq_false hi]; simp [hi]
    rw [hlo_eq, nat_ble_true hlo, hnd0_eq] at h
    cases all1A
    · simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, nat_pow_eq] at h
      obtain ⟨ws'', hws''⟩ := Option.isSome_iff_exists.mp h
      exact ⟨wcur, ws'', by simpa using hws''⟩
    · simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, nat_pow_eq] at h
      obtain ⟨ws'', hws''⟩ := Option.isSome_iff_exists.mp h
      exact ⟨wcur, ws'', by simpa using hws''⟩

private lemma runAll_sound (chk : ℕ → ℕ → ℕ → List ℕ → Bool → List ℕ → Bool) :
    ∀ (rem : ℕ) (ws : List (List ℕ)) (P ARem : List ℕ) (d0 : ℕ) (lows : List ℕ) (all1A : Bool),
    ARem.length = rem →
    P ++ ARem ≠ [] →
    (∀ d ∈ ARem, 1 ≤ d ∧ d ≤ 4) →
    (P = [] → ARem ≠ [] → ∀ d ∈ ARem, ARem.getD 0 0 ≤ d) →
    (P ≠ [] → ∀ d ∈ ARem, d0 ≤ d) →
    (∀ lv ∈ lows, ∃ j ≤ P.length, lv = Nat.ofDigits 5 (P.take j)) →
    all1A = P.all (· == 1) →
    (runAll chk rem ws P.length d0 (Nat.ofDigits 5 P) (P.sum % 2) lows all1A).isSome = true →
    ∃ w : List ℕ, ∃ lowsF : List ℕ,
      (∀ lv ∈ lowsF, ∃ j ≤ (P ++ ARem).length, lv = Nat.ofDigits 5 ((P ++ ARem).take j)) ∧
      chk (if P = [] then (P ++ ARem).getD 0 0 else d0)
        (Nat.ofDigits 5 (P ++ ARem)) ((P ++ ARem).sum % 2) lowsF
        ((P ++ ARem).all (· == 1)) w = true := by
  intro rem
  induction rem with
  | zero =>
    intro ws P ARem d0 lows all1A hlen hne _ _ _ hlows hall1 hrun
    cases ARem with
    | nil =>
      have hPne : P ≠ [] := by simpa using hne
      simp only [runAll] at hrun
      cases ws with
      | nil => simp at hrun
      | cons w rest =>
        dsimp only at hrun
        cases hc : chk d0 (Nat.ofDigits 5 P) (P.sum % 2) lows all1A w
        · rw [hc] at hrun; simp at hrun
        · rw [hall1] at hc
          exact ⟨w, lows, by simpa using hlows, by simpa [hPne] using hc⟩
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro ws P ARem d0 lows all1A hlen _ hAd hPnil hPne hlows hall1 hrun
    cases ARem with
    | nil => simp at hlen
    | cons d ds =>
      have hd := hAd d (by simp)
      have hds : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 4 := fun x hx => hAd x (by simp [hx])
      have hlo : (if P.length = 0 then 1 else d0) ≤ d := by
        by_cases hP : P = []
        · subst hP; simp [hd.1]
        · have hne0 : P.length ≠ 0 := by intro h; exact hP (List.eq_nil_of_length_eq_zero h)
          simp only [hne0, ite_false]
          exact hPne hP d (by simp)
      simp only [runAll] at hrun
      have h4 := hrun
      have h3 := runStep_isSome_arg h4
      have h2 := runStep_isSome_arg h3
      have h1 := runStep_isSome_arg h2
      have hpick : ∃ ws' ws'',
          runAll chk rem ws' (P.length + 1) (if P.length = 0 then d else d0)
            (Nat.ofDigits 5 P + d * 5 ^ P.length) ((P.sum % 2 + d) % 2)
            ((Nat.ofDigits 5 P + d * 5 ^ P.length) :: lows)
            (if all1A then Nat.beq d 1 else false) = some ws'' := by
        rcases hd with ⟨hd1, hd4⟩
        interval_cases d
        · exact runStep_extract hlo h1
        · exact runStep_extract hlo h2
        · exact runStep_extract hlo h3
        · exact runStep_extract hlo h4
      obtain ⟨ws', ws'', hnext⟩ := hpick
      have hlen_next : P.length + 1 = (P ++ [d]).length := by simp
      have hacc_next : Nat.ofDigits 5 P + d * 5 ^ P.length = Nat.ofDigits 5 (P ++ [d]) := by
        rw [Nat.ofDigits_append]; simp [mul_comm]
      have hpar_next : (P.sum % 2 + d) % 2 = (P ++ [d]).sum % 2 := by
        simp [List.sum_append, Nat.add_mod]
      have hall1_next : (if all1A then Nat.beq d 1 else false) = (P ++ [d]).all (· == 1) := by
        rw [hall1, List.all_append]
        cases h1 : P.all (· == 1)
        · simp
        · simp only [ite_true, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
          by_cases hd1 : d = 1
          · subst hd1; rfl
          · simp [nat_beq_false hd1, hd1]
      have hlows_next : ∀ lv ∈ Nat.ofDigits 5 (P ++ [d]) :: lows,
          ∃ j ≤ (P ++ [d]).length, lv = Nat.ofDigits 5 ((P ++ [d]).take j) := by
        intro lv hlv
        rcases List.mem_cons.mp hlv with rfl | hmem
        · exact ⟨(P ++ [d]).length, le_rfl, by rw [List.take_of_length_le le_rfl]⟩
        · obtain ⟨j, hj, rfl⟩ := hlows lv hmem
          exact ⟨j, by simp; omega, by rw [List.take_append_of_le_length hj]⟩
      rw [hlen_next, hacc_next, hpar_next, hall1_next] at hnext
      have hPne_next : P ++ [d] ≠ [] := by simp
      have hd0_next : ∀ x ∈ ds, (if P.length = 0 then d else d0) ≤ x := by
        intro x hx
        by_cases hP : P = []
        · subst hP; simp only [List.length_nil, ite_true]
          exact hPnil rfl (by simp) x (by simp [hx])
        · have hne0 : P.length ≠ 0 := by intro h; exact hP (List.eq_nil_of_length_eq_zero h)
          simp only [hne0, ite_false]
          exact hPne hP x (by simp [hx])
      have hsub := ih ws' (P ++ [d]) ds (if P.length = 0 then d else d0)
        (Nat.ofDigits 5 (P ++ [d]) :: lows) ((P ++ [d]).all (· == 1))
        (by simpa using hlen) (by simp) hds (fun h => absurd h hPne_next) (fun _ => hd0_next)
        hlows_next rfl (by rw [hnext]; rfl)
      obtain ⟨w, lowsF, hlowsF, hchk⟩ := hsub
      have heq_app : (P ++ [d]) ++ ds = P ++ d :: ds := by simp
      rw [heq_app] at hlowsF hchk
      refine ⟨w, lowsF, hlowsF, ?_⟩
      simp only [hPne_next, ite_false] at hchk
      by_cases hP : P = []
      · subst hP; simpa using hchk
      · have hne0 : P.length ≠ 0 := by intro h; exact hP (List.eq_nil_of_length_eq_zero h)
        simpa [hP, hne0] using hchk

private lemma verifyLen_sound {L splitA splitB maxQ : ℕ}
    {invPs rotFullPs rotHalfPs : List ℕ} {wits : List (List ℕ)}
    (hsplit : splitA + splitB = L) (hApos : 1 ≤ splitA) (hBpos : 1 ≤ splitB)
    (hmaxQ : maxQ < 5 ^ (L - 1))
    (hinvP : ∀ p ∈ invPs, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (L - 1))
    (hrotFP : ∀ p ∈ rotFullPs, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (L - 1))
    (hrotHP : ∀ p ∈ rotHalfPs, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (L - 1))
    (hver : verifyLen L splitA splitB maxQ invPs rotFullPs rotHalfPs wits = true)
    {r : List ℕ} (hL : r.length = L)
    (hr : ∀ d ∈ r, 1 ≤ d ∧ d ≤ 4)
    (hnot1 : ¬ ∀ d ∈ r, d = 1)
    (hprime : ∀ j : ℕ, (Nat.ofDigits 5 (r.rotate j)).Prime)
    (hmin : ∀ d ∈ r, r.getD 0 0 ≤ d) :
    False := by
  have hgt_pow : ∀ j, 5 ^ (L - 1) ≤ Nat.ofDigits 5 (r.rotate j) := by
    intro j
    have hpos : ∀ d ∈ r.rotate j, 1 ≤ d := fun d hd => (hr d (List.mem_rotate.mp hd)).1
    have hlb := ofDigits_lower_bound hpos
    rw [List.length_rotate, hL] at hlb
    have h5L : 5 ^ L = 5 * 5 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega
  set A := r.take splitA
  set B := r.drop splitA
  have hAB : A ++ B = r := List.take_append_drop splitA r
  have hAlen : A.length = splitA := by simp [A, hL]; omega
  have hBlen : B.length = splitB := by simp [B, hL]; omega
  have hAd : ∀ d ∈ A, 1 ≤ d ∧ d ≤ 4 := fun d hd => hr d (hAB ▸ List.mem_append_left B hd)
  have hBd : ∀ d ∈ B, 1 ≤ d ∧ d ≤ 4 := fun d hd => hr d (hAB ▸ List.mem_append_right A hd)
  have hAne : A ≠ [] := by intro h; simp [h] at hAlen; omega
  have hd0_eq : A.getD 0 0 = r.getD 0 0 := by
    have h0A : 0 < A.length := by omega
    have h0r : 0 < r.length := by omega
    simp [A, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < splitA)]
  have hd0_mem : A.getD 0 0 ∈ r := by
    rw [hd0_eq]
    have h0r : 0 < r.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0r, Option.getD_some]
    exact List.getElem_mem h0r
  have hd0_b := hr _ hd0_mem
  have hAmin : ∀ d ∈ A, A.getD 0 0 ≤ d := fun d hd => hd0_eq ▸ hmin d (hAB ▸ List.mem_append_left B hd)
  have hBmin : ∀ d ∈ B, A.getD 0 0 ≤ d := fun d hd => hd0_eq ▸ hmin d (hAB ▸ List.mem_append_right A hd)
  -- Unpack verifyLen
  unfold verifyLen at hver
  dsimp only at hver
  set w0 := w0List splitA splitB
  set c5L := 5 ^ L - 1
  set invT := invPs.map (fun p => (p, buildKeep p w0))
  set rotFT := rotFullPs.map (fun p =>
    (p, Nat.mod c5L p, buildKeep p w0,
     (List.range (splitB - 1)).map (fun i =>
       (5 ^ (splitB - (i + 1)), buildKeep p (rotWList L splitB (i + 1))))))
  set rotHT := rotHalfPs.map (fun p => (p, Nat.mod c5L p, buildKeep p w0))
  set minM1 := buildMinMask 1 splitB 1 1
  set minM2 := buildMinMask 2 splitB 1 1
  set minM3 := buildMinMask 3 splitB 1 1
  set minM4 := buildMinMask 4 splitB 1 1
  set parM := buildParMask splitB 1 1 0
  set chk := checkPrefixCore splitB (5 ^ splitA) (5 ^ (L - 1)) maxQ
    minM1 minM2 minM3 minM4 parM invT rotFT rotHT
  have hrun_some : (runAll chk splitA wits 0 1 0 0 [0] true).isSome = true := by
    cases hr_eq : runAll chk splitA wits 0 1 0 0 [0] true
    · rw [hr_eq] at hver; simp at hver
    · rfl
  have hlow0 : ∀ lv ∈ ([0] : List ℕ), ∃ j ≤ ([] : List ℕ).length, lv = Nat.ofDigits 5 (([] : List ℕ).take j) := by
    intro lv hlv; simp at hlv; subst hlv; exact ⟨0, le_rfl, by simp⟩
  have hres := runAll_sound chk splitA wits [] A 1 [0] true hAlen (by simpa using hAne) hAd
    (fun _ _ => hAmin) (fun h => absurd rfl h) hlow0 rfl (by simpa using hrun_some)
  obtain ⟨w, lowsF, hlowsF, hchk⟩ := hres
  simp only [List.nil_append, ite_true] at hlowsF hchk
  set d0 := A.getD 0 0
  set accA := Nat.ofDigits 5 A
  set parA := A.sum % 2
  set all1A := A.all (· == 1)
  set kB := idxOfDigits B
  -- Prove bit kB survives every stage of checkPrefixCore!
  have hmm_eq : pickMinM minM1 minM2 minM3 minM4 d0 = buildMinMask d0 splitB 1 1 := by
    rcases hd0_b with ⟨h1, h4⟩
    have : ∀ x, 1 ≤ x → x ≤ 4 → pickMinM minM1 minM2 minM3 minM4 x = buildMinMask x splitB 1 1 := by
      intro x hx1 hx4; interval_cases x <;> rfl
    exact this d0 h1 h4
  have hbit_mm : (pickMinM minM1 minM2 minM3 minM4 d0).testBit kB = true := by
    rw [hmm_eq]
    simpa using testBit_buildMinMask hd0_b.1 splitB [] B 1 hBlen
      (fun d hd => ⟨hBmin d hd, (hBd d hd).2⟩) (by simp [idxOfDigits])
  have hr_odd : r.sum % 2 = 1 := by
    have hp0 := hprime 0
    rw [List.rotate_zero] at hp0
    have hgt2 : 2 < Nat.ofDigits 5 r := by
      have := hgt_pow 0; rw [List.rotate_zero] at this
      have : 5 ^ 1 ≤ 5 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hmod2 : Nat.ofDigits 5 r % 2 = 1 := by have := hp0.eq_two_or_odd; omega
    rwa [ofDigits_mod_two] at hmod2
  have hsum_AB : A.sum + B.sum = r.sum := by rw [← List.sum_append, hAB]
  have hbit_pm : (match Nat.beq parA 1 with | true => parM.1 | false => parM.2).testBit kB = true := by
    have hpar := testBit_buildParMask splitB [] B 1 0 hBlen hBd
      (fun _ => by simp [idxOfDigits]) (fun h => by simp at h)
    simp only [List.nil_append, List.length_nil, pow_zero] at hpar
    by_cases hpA : parA = 1
    · rw [nat_beq_true hpA]
      exact hpar.1 (by omega)
    · rw [nat_beq_false hpA]
      exact hpar.2 (by omega)
  set a0_init := Nat.land (pickMinM minM1 minM2 minM3 minM4 d0)
      (match Nat.beq parA 1 with | true => parM.1 | false => parM.2)
  have hbit_a0 : a0_init.testBit kB = true := testBit_land_true hbit_mm hbit_pm
  set a0 := match all1A with | true => Nat.sub a0_init (Nat.land a0_init 1) | false => a0_init
  have hbit_a0' : a0.testBit kB = true := by
    change (match all1A with | true => Nat.sub a0_init (Nat.land a0_init 1) | false => a0_init).testBit kB = true
    cases ha1 : all1A
    · exact hbit_a0
    · apply testBit_clear_zero _ hbit_a0
      intro hk0
      have hallB : ∀ d ∈ B, d = 1 := (idxOfDigits_eq_zero_iff B hBd).mp hk0
      have hallA : ∀ d ∈ A, d = 1 := by
        intro d hd
        have := (List.all_eq_true.mp ha1) d hd
        exact beq_iff_eq.mp this
      apply hnot1
      intro d hd
      rw [← hAB, List.mem_append] at hd
      rcases hd with hA | hB
      · exact hallA d hA
      · exact hallB d hB
  -- Helper: prime p != 5 and p < 5^(L-1) implies p does not divide 5^j * ofDigits(r.rotate j)
  have hp_ndvd_rot : ∀ p j, p.Prime → p ≠ 5 → p < 5 ^ (L - 1) →
      (5 ^ j * Nat.ofDigits 5 (r.rotate j)) % p ≠ 0 := by
    intro p j hp hp5 hplt hmod
    have hdvd : p ∣ 5 ^ j * Nat.ofDigits 5 (r.rotate j) := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.dvd_mul.mp hdvd with h5 | hrj
    · have h5' : p ∣ 5 := hp.dvd_of_dvd_pow h5
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h5' with h1 | h5eq
      · exact hp.ne_one h1
      · exact hp5 h5eq
    · exact not_prime_of_mod_zero hp.two_le (lt_of_lt_of_le hplt (hgt_pow j))
        (Nat.mod_eq_zero_of_dvd hrj) (hprime j)
  have hlow_keep : ∀ p, p.Prime → p ≠ 5 → p ≤ 256 → p < 5 ^ (L - 1) →
      ∀ lv ∈ lowsF, (bget (buildKeep p w0) (Nat.mod (Nat.add accA (Nat.mul (Nat.mod c5L p) lv)) p)).testBit kB = true := by
    intro p hp hp5 hp256 hplt lv hlv
    obtain ⟨j, hj, rfl⟩ := hlowsF lv hlv
    have hrot_eq := five_pow_mul_rotate_eq A B j hj
    rw [hAB, hL, hAlen, hBlen] at hrot_eq
    have hnz := hp_ndvd_rot p j hp hp5 hplt
    rw [hrot_eq] at hnz
    apply testBit_buildKeep hp.two_le hp256 w0 B (by simp [w0, w0List, hBlen]) hBd _ (Nat.mod_lt _ hp.pos)
    intro hzero
    apply hnz
    have h1 : (accA.add ((c5L.mod p).mul (Nat.ofDigits 5 (A.take j))) % p + wsum w0 B) % p =
        (accA + c5L * Nat.ofDigits 5 (A.take j) + wsum w0 B) % p := by
      simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      simp [Nat.add_mod, Nat.mul_mod]
    rwa [h1] at hzero
  have hinv_ok : ∀ x ∈ invT, (bget x.2 (Nat.mod accA x.1)).testBit kB = true := by
    intro x hx
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, hp5, hp256, hplt⟩ := hinvP p hp_mem
    have hrot0 := five_pow_mul_rotate_eq A B 0 (Nat.zero_le _)
    rw [hAB, hAlen, hBlen] at hrot0
    simp only [pow_zero, one_mul, List.rotate_zero, List.take_zero, Nat.ofDigits_nil, mul_zero, add_zero] at hrot0
    have hnz : (accA + wsum w0 B) % p ≠ 0 := by
      rw [← hrot0]
      exact fun hm => not_prime_of_mod_zero hp.two_le (lt_of_lt_of_le hplt (by simpa using hgt_pow 0)) hm (by simpa using hprime 0)
    apply testBit_buildKeep hp.two_le hp256 w0 B (by simp [w0, w0List, hBlen]) hBd _ (Nat.mod_lt _ hp.pos)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hnz
  have hrotF_ok : ∀ x ∈ rotFT,
      (∀ lv ∈ lowsF, (bget x.2.2.1 (Nat.mod (Nat.add accA (Nat.mul x.2.1 lv)) x.1)).testBit kB = true) ∧
      (∀ y ∈ x.2.2.2, (bget y.2 (Nat.mod (Nat.mul y.1 accA) x.1)).testBit kB = true) := by
    intro x hx
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, hp5, hp256, hplt⟩ := hrotFP p hp_mem
    refine ⟨hlow_keep p hp hp5 hp256 hplt, ?_⟩
    intro y hy
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hy
    have hi : i < splitB - 1 := List.mem_range.mp hi_mem
    have hk : i + 1 < B.length := by omega
    have hrotB := ofDigits_rotate_B_eq A B (i + 1) hk
    rw [hAB, hAlen, hBlen, hsplit] at hrotB
    have hnz : (5 ^ (splitB - (i + 1)) * accA + wsum (rotWList L splitB (i + 1)) B) % p ≠ 0 := by
      rw [← hrotB]
      exact fun hm => not_prime_of_mod_zero hp.two_le (lt_of_lt_of_le hplt (hgt_pow (splitA + (i + 1)))) hm (hprime (splitA + (i + 1)))
    apply testBit_buildKeep hp.two_le hp256 (rotWList L splitB (i + 1)) B (by simp [rotWList, hBlen]) hBd _ (Nat.mod_lt _ hp.pos)
    dsimp only
    rw [nat_mul_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hnz
  have hrotH_ok : ∀ x ∈ rotHT,
      ∀ lv ∈ lowsF, (bget x.2.2 (Nat.mod (Nat.add accA (Nat.mul x.2.1 lv)) x.1)).testBit kB = true := by
    intro x hx
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, hp5, hp256, hplt⟩ := hrotHP p hp_mem
    exact hlow_keep p hp hp5 hp256 hplt
  -- Now trace checkPrefixCore = true
  unfold chk checkPrefixCore at hchk
  dsimp only at hchk
  change (let a1 := applyInv accA invT a0;
    match Nat.beq a1 0 with
    | true => true
    | false =>
      let a2 := applyRotFull accA lowsF rotFT a1
      match Nat.beq a2 0 with
      | true => true
      | false =>
        let a3 := applyRotHalf accA lowsF rotHT a2
        match Nat.beq a3 0 with
        | true => true
        | false =>
          let km := checkWits splitB (5 ^ splitA) (5 ^ (L - 1)) maxQ accA w 0
          Nat.beq (Nat.land a3 km) a3) = true at hchk
  dsimp only at hchk
  have ha1 := applyInv_testBit hbit_a0' hinv_ok
  rw [nat_beq_false (ne_zero_of_testBit ha1)] at hchk
  dsimp only at hchk
  have ha2 := applyRotFull_testBit ha1 hrotF_ok
  rw [nat_beq_false (ne_zero_of_testBit ha2)] at hchk
  dsimp only at hchk
  have ha3 := applyRotHalf_testBit ha2 hrotH_ok
  rw [nat_beq_false (ne_zero_of_testBit ha3)] at hchk
  dsimp only at hchk
  set a3 := applyRotHalf accA lowsF rotHT (applyRotFull accA lowsF rotFT (applyInv accA invT a0))
  set km := checkWits splitB (5 ^ splitA) (5 ^ (L - 1)) maxQ accA w 0
  have hland_eq : Nat.land a3 km = a3 := Nat.eq_of_beq_eq_true hchk
  have hkm_bit : km.testBit kB = true := by
    have h1 := congrArg (fun x => x.testBit kB) hland_eq
    rw [nat_land_eq, Nat.testBit_and, ha3] at h1
    simpa using h1
  obtain ⟨rot, q, hq2, hqmax, hqmod⟩ := checkWits_sound (by simp : (0 : ℕ).testBit kB = false) hkm_bit
  have hvalB : valBOfIdx splitB kB 1 0 = Nat.ofDigits 5 B := by
    rw [← hBlen]; simpa using valBOfIdx_idxOfDigits B hBd 1 0
  have hval_r : accA + 5 ^ splitA * valBOfIdx splitB kB 1 0 = Nat.ofDigits 5 r := by
    rw [hvalB, ← hAB, Nat.ofDigits_append, hAlen]
  rw [hval_r] at hqmod
  have hr_ne : r ≠ [] := by intro h; simp [h] at hL; omega
  have hr_lt5 : ∀ d ∈ r, d < 5 := fun d hd => by have := (hr d hd).2; omega
  have hrot_eq : rotN (5 ^ (L - 1)) rot (Nat.ofDigits 5 r) = Nat.ofDigits 5 (r.rotate rot) := by
    rw [← hL]; exact rotN_ofDigits hr_ne hr_lt5 rot
  rw [hrot_eq] at hqmod
  exact not_prime_of_mod_zero hq2 (lt_of_le_of_lt hqmax (lt_of_lt_of_le hmaxQ (hgt_pow rot))) hqmod (hprime rot)

/-! ### Part 6: Digit bounds and canonical rotation -/

private lemma eq_zero_of_list_sum_eq_zero {xs : List ℕ} (h : xs.sum = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ hx; simp at hx
  | cons y ys ih =>
    simp only [List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact ih (by omega) x hmem

private lemma no_zero_digit {p : ℕ} (hp : p.Prime) (hgt : 5 ^ 5 ≤ p)
    (hcirc : IsCircPrime 5 p) : ∀ d ∈ Nat.digits 5 p, 1 ≤ d := by
  set l := Nat.digits 5 p
  have hp0 : p ≠ 0 := hp.ne_zero
  have hl_ne : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp0
  have hlen : 6 ≤ l.length := by
    by_contra h
    have hlt := Nat.ofDigits_lt_base_pow_length (b := 5) (l := l) (by decide)
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits] at hlt
    have : 5 ^ l.length ≤ 5 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro d hd
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hd
  set u := l.rotate i
  have hu_prime : (Nat.ofDigits 5 u).Prime := hcirc i hi
  have hu_len : u.length = l.length := List.length_rotate l i
  have hu_head : u.head (by intro h; simp [h] at hu_len; omega) = 0 := by
    rw [List.head_eq_getElem_zero]
    simpa [u, List.getElem_rotate, Nat.mod_eq_of_lt hi] using hli
  have h5_dvd : 5 ∣ Nat.ofDigits 5 u := by
    cases hu_eq : u with
    | nil => simp [hu_eq] at hu_len; omega
    | cons a t =>
      simp only [hu_eq, List.head_cons] at hu_head
      subst hu_head
      simp [Nat.ofDigits_cons]
  have hu_eq5 : Nat.ofDigits 5 u = 5 := by
    rcases hu_prime.eq_one_or_self_of_dvd 5 h5_dvd with h1 | h5
    · omega
    · exact h5.symm
  have hu_lt5 : ∀ x ∈ u, x < 5 := fun x hx =>
    Nat.digits_lt_base (by decide) (List.mem_rotate.mp hx)
  have hsum_u : u.sum = 1 := by
    cases hu_eq : u with
    | nil => simp [hu_eq] at hu_eq5
    | cons a t =>
      have ha : a < 5 := hu_lt5 a (by simp [hu_eq])
      simp only [hu_eq, Nat.ofDigits_cons] at hu_eq5
      have ha0 : a = 0 := by omega
      have ht1 : Nat.ofDigits 5 t = 1 := by omega
      cases ht_eq : t with
      | nil => simp [ht_eq] at ht1
      | cons b t' =>
        have hb : b < 5 := hu_lt5 b (by simp [hu_eq, ht_eq])
        simp only [ht_eq, Nat.ofDigits_cons] at ht1
        have hb1 : b = 1 := by omega
        have ht'0 : Nat.ofDigits 5 t' = 0 := by omega
        have hall0 : ∀ x ∈ t', x = 0 := by
          clear hu_prime hu_head h5_dvd hli hcirc hu_lt5 hu_len hu_eq ht_eq ha hb ha0 hb1 ht1
          induction t' with
          | nil => intro _ hx; simp at hx
          | cons y ys ih =>
            simp only [Nat.ofDigits_cons] at ht'0
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxs
            · omega
            · exact ih (by omega) x hxs
        have hsum0 : t'.sum = 0 := List.sum_eq_zero hall0
        simp [ha0, hb1, hsum0]
  have hsum_l : l.sum = 1 := by
    have hp_perm : u.Perm l := List.rotate_perm l i
    rw [← hp_perm.sum_eq, hsum_u]
  have hl_last : l.getLast hl_ne ≠ 0 := Nat.getLast_digit_ne_zero 5 hp0
  have hl_first : l.head hl_ne = 0 := by
    have hsplit := List.dropLast_append_getLast hl_ne
    have hsum_split : l.dropLast.sum + l.getLast hl_ne = 1 := by
      have := congrArg List.sum hsplit
      simpa using this.trans hsum_l
    have hdl_sum : l.dropLast.sum = 0 := by omega
    have hdl_len : 0 < l.dropLast.length := by simp; omega
    have hhead_eq : l[0]'(List.length_pos_of_ne_nil hl_ne) = l.dropLast[0]'hdl_len := by
      have h0 : (l.dropLast ++ [l.getLast hl_ne])[0]'(by rw [hsplit]; exact List.length_pos_of_ne_nil hl_ne) =
          l.dropLast[0]'hdl_len := List.getElem_append_left hdl_len
      simp only [hsplit] at h0
      exact h0
    rw [List.head_eq_getElem_zero, hhead_eq]
    exact eq_zero_of_list_sum_eq_zero hdl_sum _ (List.getElem_mem hdl_len)
  have h5_dvd_p : 5 ∣ p := by
    have hdig : Nat.ofDigits 5 l = p := Nat.ofDigits_digits 5 p
    rw [← hdig]
    cases hl_eq : l with
    | nil => exact absurd hl_eq hl_ne
    | cons a t =>
      simp only [hl_eq, List.head_cons] at hl_first
      subst hl_first
      exact ⟨Nat.ofDigits 5 t, by simp [Nat.ofDigits_cons]⟩
  exact not_prime_of_mod_zero (by decide) (by omega) (Nat.mod_eq_zero_of_dvd h5_dvd_p) hp

private lemma exists_canonical_rot {p : ℕ} (hpS : p ∈ S 5) (hgt : 3121 < p) (hlt : p < 5 ^ 12) :
    ∃ r : List ℕ,
      6 ≤ r.length ∧ r.length ≤ 12 ∧
      (∀ d ∈ r, 1 ≤ d ∧ d ≤ 4) ∧
      (¬ ∀ d ∈ r, d = 1) ∧
      (∀ j : ℕ, (Nat.ofDigits 5 (r.rotate j)).Prime) ∧
      (∀ d ∈ r, r.getD 0 0 ≤ d) := by
  rcases hpS with ⟨hp, hcirc, hnot1⟩
  have hge55 : 5 ^ 5 ≤ p := by
    by_contra h
    have : p = 3122 ∨ p = 3123 ∨ p = 3124 := by omega
    rcases this with rfl | rfl | rfl
    · exact not_prime_of_mod_zero (by decide) (by decide) (by decide : 3122 % 2 = 0) hp
    · exact not_prime_of_mod_zero (by decide) (by decide) (by decide : 3123 % 3 = 0) hp
    · exact not_prime_of_mod_zero (by decide) (by decide) (by decide : 3124 % 2 = 0) hp
  set l := Nat.digits 5 p
  have hL6 : 6 ≤ l.length := by
    by_contra h
    have hlt' := Nat.ofDigits_lt_base_pow_length (b := 5) (l := l) (by decide)
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits] at hlt'
    have : 5 ^ l.length ≤ 5 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hL12 : l.length ≤ 12 := (Nat.digits_length_le_iff (by decide : 1 < 5) p).mpr hlt
  have hpos := no_zero_digit hp hge55 hcirc
  have hbounds : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 4 := fun d hd =>
    ⟨hpos d hd, by have := Nat.digits_lt_base (by decide : 1 < 5) hd; omega⟩
  have hne_range : (Finset.range l.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image (Finset.range l.length) (fun i => l.getD i 0) hne_range
  have hi0 : i0 < l.length := Finset.mem_range.mp hi0_mem
  refine ⟨l.rotate i0, by rw [List.length_rotate]; exact hL6, by rw [List.length_rotate]; exact hL12,
    fun d hd => hbounds d (List.mem_rotate.mp hd),
    fun hall => hnot1 (fun d hd => hall d (List.mem_rotate.mpr hd)), ?_, ?_⟩
  · intro j
    rw [List.rotate_rotate, ← List.rotate_mod]
    exact hcirc ((i0 + j) % l.length) (Nat.mod_lt _ (by omega))
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_rotate.mp hd)
    have hle := hi0_min k (Finset.mem_range.mpr hk)
    have h0 : 0 < (l.rotate i0).length := by rw [List.length_rotate]; omega
    have hget0 : (l.rotate i0).getD 0 0 = l.getD i0 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem hi0, List.getElem_rotate, Nat.mod_eq_of_lt hi0]
    have hgetk : l.getD k 0 = l[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hget0, ← hgetk]
    exact hle

/-! ### Part 7: Per-length witness tables and kernel certificates -/

private def invPs6 : List ℕ := [3, 7, 31]
private def rotFPs6 : List ℕ := [11, 13, 17, 19, 23, 29]
private def rotHPs6 : List ℕ := [37]

private def wits6_0 : List (List ℕ) :=
  [[],
   [],
   [1708079, 3809323, 4001833],
   [1265711],
   [3936303],
   [2048101],
   [4071483],
   [4018217, 4128835],
   [3166245],
   [983081],
   [393263, 921643, 1908779, 2687043],
   [],
   [3088437],
   [],
   [1986643, 3543087],
   [278575, 2048041, 2707503, 3276853],
   [4083749],
   [2048037],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits6 : List (List ℕ) := wits6_0

private lemma invPs6_ok : ∀ p ∈ invPs6, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (6 - 1) := by decide
private lemma rotFPs6_ok : ∀ p ∈ rotFPs6, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (6 - 1) := by decide
private lemma rotHPs6_ok : ∀ p ∈ rotHPs6, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (6 - 1) := by decide
private theorem cert6 : verifyLen 6 3 3 500 invPs6 rotFPs6 rotHPs6 wits6 = true := by decide +kernel


private def invPs7 : List ℕ := []
private def rotFPs7 : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29]
private def rotHPs7 : List ℕ := [31, 37]

private def wits7_0 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [16662569],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits7 : List (List ℕ) := wits7_0

private lemma invPs7_ok : ∀ p ∈ invPs7, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (7 - 1) := by decide
private lemma rotFPs7_ok : ∀ p ∈ rotFPs7, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (7 - 1) := by decide
private lemma rotHPs7_ok : ∀ p ∈ rotHPs7, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (7 - 1) := by decide
private theorem cert7 : verifyLen 7 3 4 500 invPs7 rotFPs7 rotHPs7 wits7 = true := by decide +kernel


private def invPs8 : List ℕ := [3, 13]
private def rotFPs8 : List ℕ := [7, 11, 17, 19, 23, 29, 31]
private def rotHPs8 : List ℕ := [37, 41, 43, 47]

private def wits8_0 : List (List ℕ) :=
  [[],
   [],
   [7954511],
   [5775653, 16199807],
   [8847433],
   [],
   [],
   [12021807],
   [10317861],
   [1986639],
   [],
   [],
   [1446181, 12329013, 15880295],
   [],
   [],
   [4006015, 4653117, 12742709],
   [8331325],
   [16478449],
   [16609321],
   [2191433, 7151669, 9793573, 11300917],
   [14442537],
   [],
   [],
   [6688839],
   [],
   [7954475],
   [],
   [],
   [],
   [14098493]]

private def wits8_1 : List (List ℕ) :=
  [[5198065],
   [2973743],
   [7413833, 15552549],
   [2580517],
   [],
   [12787815],
   [],
   [7299109, 12607781],
   [475215],
   [5197865],
   [],
   [6893641],
   [],
   [],
   [],
   [6836265],
   [12804133],
   [],
   [3084341],
   [],
   [327973, 3948647],
   [4870197, 5967955, 9896025],
   [4345929, 7274729],
   [4804645, 10055727],
   [],
   [4587573],
   [6225993],
   [],
   [7811185, 12857397],
   [11423823]]

private def wits8_2 : List (List ℕ) :=
  [[9175143],
   [987263, 11620425, 13197401, 16064571],
   [3170357, 7426281, 12939347],
   [1142845],
   [],
   [],
   [],
   [],
   [],
   [15421529],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [15626293],
   [15155253],
   [8011865],
   [],
   [],
   [14381097],
   [],
   [],
   [],
   [],
   [14503977]]

private def wits8_3 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits8 : List (List ℕ) := wits8_0 ++ wits8_1 ++ wits8_2 ++ wits8_3

private lemma invPs8_ok : ∀ p ∈ invPs8, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (8 - 1) := by decide
private lemma rotFPs8_ok : ∀ p ∈ rotFPs8, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (8 - 1) := by decide
private lemma rotHPs8_ok : ∀ p ∈ rotHPs8, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (8 - 1) := by decide
private theorem cert8 : verifyLen 8 4 4 500 invPs8 rotFPs8 rotHPs8 wits8 = true := by decide +kernel


private def invPs9 : List ℕ := [19, 31]
private def rotFPs9 : List ℕ := [3, 7, 11, 13, 17, 23, 29]
private def rotHPs9 : List ℕ := [37, 41, 43, 47]

private def wits9 : List (List ℕ) := List.replicate 100 []

private lemma invPs9_ok : ∀ p ∈ invPs9, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (9 - 1) := by decide
private lemma rotFPs9_ok : ∀ p ∈ rotFPs9, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (9 - 1) := by decide
private lemma rotHPs9_ok : ∀ p ∈ rotHPs9, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (9 - 1) := by decide
private theorem cert9 : verifyLen 9 4 5 500 invPs9 rotFPs9 rotHPs9 wits9 = true := by decide +kernel


private def invPs10 : List ℕ := [3, 11]
private def rotFPs10 : List ℕ := [7, 13, 17, 19, 23, 29, 31, 37]
private def rotHPs10 : List ℕ := [41, 43, 47, 53, 59, 61, 67]

private def wits10_0 : List (List ℕ) :=
  [[],
   [],
   [],
   [17600559],
   [],
   [31850605],
   [19693735],
   [],
   [61493385],
   [],
   [],
   [],
   [4423727],
   [42741897],
   [],
   [23666771],
   [],
   [17797181],
   [46727239],
   [45117519],
   [29593643],
   [30216275],
   [7966829],
   [66125903],
   [4944039, 40079439],
   [],
   [],
   [],
   [],
   []]

private def wits10_1 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [15351945],
   [],
   [1806397, 56397865],
   [44666987],
   [5738543, 19173423],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [32518241],
   [],
   [31416403],
   [],
   [33513513, 49561881],
   [10690697, 25661499],
   [],
   [42229813, 42872905],
   [],
   [48627885],
   [23695407],
   [49442877, 51388495],
   [21565579]]

private def wits10_2 : List (List ℕ) :=
  [[21590057, 30175273, 54419515],
   [5902419, 22642731, 65044577],
   [],
   [22450229],
   [46727335],
   [],
   [],
   [],
   [],
   [36114895],
   [],
   [4423741],
   [38502527, 65695791],
   [11665479],
   [],
   [],
   [11296847, 23359529],
   [42823721, 61763637, 62201929],
   [],
   [],
   [21717035, 41631883, 42885163],
   [46239787],
   [],
   [7372843],
   [],
   [7536723],
   [],
   [],
   [53768239],
   [1998957]]

private def wits10_3 : List (List ℕ) :=
  [[49897531],
   [],
   [],
   [16552015, 19042767, 32071843],
   [],
   [],
   [],
   [26615909, 46665855],
   [],
   [1204391, 9994319, 31293507],
   [44261429],
   [38178917, 42426411],
   [],
   [],
   [],
   [],
   [27885831],
   [24150059],
   [],
   [48840867],
   [],
   [],
   [],
   [],
   [],
   [42606729],
   [47325263],
   [],
   [],
   []]

private def wits10_4 : List (List ℕ) :=
  [[35479631],
   [],
   [],
   [],
   [17063997],
   [50802771],
   [53514521],
   [],
   [57569323],
   [],
   [],
   [],
   [41234895],
   [],
   [],
   [30572623],
   [],
   [],
   [3813513],
   [26763343],
   [],
   [],
   [19161215],
   [25722933],
   [14123049],
   [],
   [19103785, 26570795],
   [426045, 49369197],
   [],
   [11173995]]

private def wits10_5 : List (List ℕ) :=
  [[59605053],
   [],
   [4816943, 17498183, 52703311],
   [33058889, 59248719],
   [],
   [1409071, 46293165],
   [23818349],
   [],
   [],
   [],
   [19370037, 52191369, 61300809],
   [30838827, 45305993],
   [],
   [],
   [51863649],
   [],
   [],
   [42364975],
   [],
   [26566739],
   [33755273, 62062663],
   [],
   [],
   [],
   [45879445],
   [],
   [],
   [],
   [35209295],
   []]

private def wits10_6 : List (List ℕ) :=
  [[],
   [],
   [],
   [28008491],
   [],
   [30576693],
   [],
   [],
   [8134753],
   [24346721, 26746953],
   [27131975, 44666939],
   [23400521],
   [],
   [],
   [],
   [17449039, 65241147],
   [22700085],
   [54693935],
   [],
   [7819347, 51056921],
   [],
   [37900367],
   [24215649, 29393033],
   [],
   [12398873],
   [],
   [],
   [],
   [55918675],
   []]

private def wits10_7 : List (List ℕ) :=
  [[],
   [2625673, 6389819, 25895021, 30502955],
   [27467873, 58597473],
   [20643913],
   [],
   [],
   [],
   [39284777],
   [10690633],
   [],
   [],
   [47018081],
   [32604201],
   [54951997],
   [39911495],
   [34750591, 37761191],
   [12161197],
   [56426593],
   [],
   [5931055],
   [62623805],
   [],
   [12849231, 55218313],
   [56701037],
   [12345405],
   [],
   [61472839],
   [5374091],
   [],
   []]

private def wits10_8 : List (List ℕ) :=
  [[7561257],
   [5398569],
   [35151925],
   [30703669],
   [16281697],
   [5664811, 61698137],
   [1441875],
   [],
   [29790317],
   [],
   [48783509],
   [25047113],
   [17207355, 30687311],
   [],
   [5603381],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [31035445],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits10_9 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [24543285],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [31883323]]

private def wits10_10 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [49635375],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits10_11 : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits10 : List (List ℕ) := wits10_0 ++ wits10_1 ++ wits10_2 ++ wits10_3 ++ wits10_4 ++ wits10_5 ++ wits10_6 ++ wits10_7 ++ wits10_8 ++ wits10_9 ++ wits10_10 ++ wits10_11

private lemma invPs10_ok : ∀ p ∈ invPs10, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (10 - 1) := by decide
private lemma rotFPs10_ok : ∀ p ∈ rotFPs10, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (10 - 1) := by decide
private lemma rotHPs10_ok : ∀ p ∈ rotHPs10, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (10 - 1) := by decide
private theorem cert10 : verifyLen 10 5 5 500 invPs10 rotFPs10 rotHPs10 wits10 = true := by decide +kernel


private def invPs11 : List ℕ := []
private def rotFPs11 : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def rotHPs11 : List ℕ := [41, 43, 47, 53, 59, 61, 67]

private def wits11 : List (List ℕ) := List.replicate 354 []

private lemma invPs11_ok : ∀ p ∈ invPs11, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (11 - 1) := by decide
private lemma rotFPs11_ok : ∀ p ∈ rotFPs11, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (11 - 1) := by decide
private lemma rotHPs11_ok : ∀ p ∈ rotHPs11, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (11 - 1) := by decide
private theorem cert11 : verifyLen 11 5 6 500 invPs11 rotFPs11 rotHPs11 wits11 = true := by decide +kernel


private def invPs12 : List ℕ := [3, 7, 13, 31]
private def rotFPs12 : List ℕ := [11, 17, 19, 23, 29, 37, 41, 43, 47]
private def rotHPs12 : List ℕ := [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def wits12_0 : List (List ℕ) :=
  [[487682221, 710086889],
   [121921709, 243560537, 514306149, 686592061, 920129843],
   [356933789, 429760591, 984547677],
   [81375333, 177471721, 375689277, 388595765, 702128225, 762339395, 766926907, 886607951],
   [30494893, 60907609, 171671613, 230031667, 571101357, 751935589, 759935073],
   [208445499, 442728605, 643260613, 660648067, 828088393],
   [251441291, 332296371, 449287157, 661418253, 773693511, 845193295, 884891701, 909549621],
   [128557157, 369532999, 543055985, 837649433, 951689299],
   [375894105, 481992777, 505651259, 694005819, 753827971, 830021843, 876261435, 944930955],
   [107450447, 142258259, 550199393, 760771221],
   [89215133, 573481013, 600612965, 651518089, 775000131, 856252499, 875278395, 921518321],
   [55881801, 246133085, 421556333, 526090307, 778698901, 853127505, 933974165],
   [44413161, 93945917, 221675599, 360997093, 370454589, 613187693, 700424275, 880619851],
   [20357221, 175542369, 334123265, 345673781, 573145155, 618164291, 642159115, 900694077, 916758755, 1019895917],
   [254259307, 332570737, 446337091, 764715067],
   [169508947, 312049773, 533741849, 563327065, 714961005, 791449653, 791842875, 814252085],
   [628584521, 636051557, 728260721, 831041597, 831340695],
   [7618733, 187994213, 316321875, 384282685, 558269275, 567771197, 670330977, 761311389],
   [57520435, 142753965, 300646479, 328826953, 369139765, 806691045, 1019961397, 1055073799],
   [42889277, 189964385, 334921817, 367812661, 392929341, 420978755, 744722581, 967614543, 1022648469, 1024696423],
   [52138043, 52211785, 165191811, 481955997, 594907233, 754098339, 836534345, 878477425, 993865901],
   [614756413, 810836099, 832155701, 893022269],
   [321925301, 788177005],
   [20811849, 110653597, 147894343, 160780485, 316043461, 318812213, 463974563, 500269207, 618798537, 959099071],
   [1290301, 62890123, 165372173, 199127111, 211325007, 352153671, 553148523, 795258983, 995274865],
   [107180111, 193433671, 330002521, 332034119, 599003333, 834314349, 869699817],
   [9543753, 83058867, 209809479, 293036111, 574206011, 801869895, 836603965, 916947003, 966688829, 971739189],
   [112296949, 160673851, 244625461, 467697735, 894799955, 976949405],
   [281415831, 314794057, 506814615, 684810343, 854954067, 924020795, 985964605, 1044357203],
   [209417241, 237932627, 297898043, 309305405, 328306755, 436998311, 455110709, 569217083, 592408649, 814510273]]

private def wits12_1 : List (List ℕ) :=
  [[92377159, 274571403, 361177237, 499351625, 517742819, 731787475, 739344533, 854605975, 965115963, 1035886743, 1043828845],
   [10203189, 377659529, 994968115, 1007137049, 1068671079],
   [397709425, 525480109, 562393201, 606773307, 642670645, 853053537, 1040814187],
   [161722447, 207491283, 545063085, 582258791, 599298119, 831500361, 974024783],
   [120492105, 188444803, 219062331, 236220555, 441004213, 634618023, 675324077, 817131593, 853192981, 1067212883],
   [93954137, 126390331, 458776647, 515072059, 655667331, 797798467],
   [190210709, 750063789, 863985761, 926249057, 928100411],
   [285958301, 474648683, 579579975, 758472771, 970035349],
   [35561555, 64725051, 141336635, 435728455, 456953917, 500596875, 635863119, 735862837, 762085435, 963969173, 972030599],
   [26837071, 44478523, 210612291, 295542947, 336158851, 584278083, 631677007, 833986787, 865599685, 1014382749],
   [150179941, 600027335, 694792281, 730697855, 891777295, 1017548949],
   [22298781, 193757251, 230371569, 429277395, 481698109, 586063925, 739942471, 835739815],
   [420634685, 496914643, 584151099, 1031123171],
   [218800187, 354725941, 442658965, 501133413, 575565891, 723492953, 776122429, 889946215, 1056079925],
   [14000201, 304054361, 348913821, 561615027, 717991997, 892039227],
   [213295441, 419385843, 826437691, 981115029],
   [194687125, 343912501, 377335867, 441098379, 883912843, 1029410917],
   [61514077, 131493955, 233455765, 300912737, 432386299, 432582783, 493240499, 534282293, 779456583, 1009811835],
   [90263781, 92643389, 153317485, 353734787, 589144257, 734879797, 757243977, 766013493, 897671235, 1041183099],
   [11116777, 23490621, 172011587, 213610569, 220143947, 407478361, 690970683, 694579289, 753627203, 791380021, 810262581, 824016969, 844001333, 1035673791, 1049178479],
   [55406671, 278442045, 455454793, 569791401, 734355523, 782078109, 920170939],
   [175083603, 269131847, 362381421, 541962301, 620269621, 621035701, 642547771, 798646325, 834625615, 880504885, 887980085, 940867741, 1000181827],
   [154558531, 229216483, 327774275, 335769673, 997023811],
   [143290435, 408137795, 692559925, 919761003, 1026465865],
   [5083237, 43876449, 83509505, 86409269, 160530955, 750678129, 790732871, 833003579, 1024561291, 1042903107],
   [279162963, 474718291, 644972597, 883056753, 909336647, 935489589, 960794677, 1009225831],
   [297009301, 437620795, 592539779, 637841461, 756117577, 842367059, 843214907, 856129609, 900632643],
   [331526203, 366456939, 387215461, 766537795, 808554563, 882344087, 903512125, 948789331, 951033983, 1038524469],
   [98394179, 111575107, 372203593, 870953019],
   [63545451, 588886083, 639336507, 723562575, 790077507, 1067622479]]

private def wits12_2 : List (List ℕ) :=
  [[133443865, 197886005, 203583541, 365629697, 627941473, 821559675, 847401159, 935035689, 977514567, 983130173],
   [78016621, 178741357, 303514327, 534818877, 580087987, 638481031],
   [42365011, 197951547, 481796205, 632991797, 755806359, 781037671, 884305973, 900051117],
   [349532243, 597205051, 853241935, 859213975, 967454947],
   [207790141, 574189669, 698327149, 716402767, 785354805, 808026179, 1021939891, 1051160833],
   [207827095, 290762805, 393904207, 471314491, 515416143, 707965037, 741572681, 762155205, 856248501, 881242173, 957853763, 966303817, 985043033, 1017548871, 1055744083, 1064083545],
   [280330397, 433914019, 520073313, 569614425, 590700617, 661368929, 830103623, 889823285, 922185799, 1036488771],
   [157114441, 457318549, 561472215, 757039163, 835809333, 949063747],
   [1913005, 47022181, 167600225, 190357661, 356429891],
   [336101429, 418680999, 421113909, 457486409, 498753625, 530808893, 766144579, 792113241, 825516115, 845525045, 1036357711],
   [79077459, 139555675, 367419453, 386035773, 629895307, 903847989, 915562557, 968331347, 970879077, 1033932913, 1041703069, 1042378813],
   [268505261, 271343717, 387809353, 421433427, 545939559, 614748323, 756777043, 966496567],
   [92311605, 625184827, 702316641, 759791675, 877367375, 1012428927],
   [14393651, 82210889, 201658597, 882970775, 908693557, 938061927, 990814269],
   [35664045, 139178043, 448639103, 515158249, 942059599],
   [35500103, 75133007, 263722503, 290689091, 346796085, 387346499, 459763765, 526020687, 546201671, 600076341, 686796867, 773042259, 781586851, 824938605, 971542589],
   [241930319, 255676565, 477540545, 488345701, 757362755, 826224791, 1036628021, 1060204695],
   [516854041, 666071129, 773800165],
   [10707005, 47485025, 83718233, 657023077, 766263865, 1063682119, 1069461797],
   [98209853, 105222211, 186155157, 256151655, 341323969, 489848891, 668479639, 676032565, 904003735],
   [13082697, 41324675, 209154121, 219639921, 856567965, 936931465, 1061789767],
   [148734049, 248455341, 294613159, 297046089, 346517571, 373055681, 390754377, 417824839, 431378779, 650612789, 680763565, 701603907, 800301165],
   [120455325, 188518563, 236171325, 420483931, 715423811, 732475445, 783573089, 1026854991],
   [13008955, 381251637, 587509819, 728064089, 734175285, 839475331],
   [153706557, 454135945, 525557821, 530866243, 924680419, 969637995, 1067274407],
   [208052277, 214872165, 333213775, 354586685, 419053837, 436252829, 482316347, 730828997, 850350739],
   [223240253, 282488903, 294752309, 358985909, 451031279, 713400469, 854417467],
   [58552381, 395907425, 869228633, 939548745],
   [80486581, 381120571, 618307667, 709988405, 785428589, 821690735],
   [317952089, 372215861, 412790845, 599617615, 765489231, 1032196287]]

private def wits12_3 : List (List ℕ) :=
  [[183152713, 197038189, 360210503, 397635691, 514551861, 642687035, 700211267, 717262949, 805466345, 851026059, 912752693, 956522549],
   [157786165, 569675829, 659337305, 973058119],
   [27680925, 37003335, 79732789, 301621309, 656978191, 715305027, 757239867, 761098313, 855408707, 874389655, 1016279333, 1041211471],
   [5210185, 40190149, 125071511, 603488327, 677154979, 859856975, 862421051, 908894399, 915546533, 953180233],
   [78995653, 154668489, 175288379, 239771839, 383287433, 405573805, 560963655, 603201919, 604217405, 689799221, 696033359, 847667289, 936476755, 970301499, 992514299, 997879947, 1055162579],
   [115974307, 184131645, 464433205, 545362093, 569860479, 582979687, 584683587, 601002051, 641310877, 704622695, 720188101, 759341109, 762536039, 768028845, 783122545, 934916175],
   [52854863, 333082737, 689283133, 759410741, 951406025],
   [88039495, 364613693, 691306659, 754409711, 793411637, 1014071423, 1024892981],
   [42426429, 72593547, 198811751, 248815729, 686710855, 858759269, 877805741, 1019965519],
   [303165, 15700107, 41308429, 43561021, 72388681, 475107387, 618307643, 826110005, 861114661, 862810171, 987213937],
   [149749957, 200978491, 277173083, 345157763, 383164487, 551596141, 555130933, 755937389, 774987847, 879587381],
   [411344949, 459878591, 497791049, 745480653],
   [82993223, 208572525, 217415913, 334340157, 432022027, 588476469, 589066341, 726700085, 781030023, 788832345],
   [26763343, 48332871, 82468953, 258191497, 342237531, 570130511, 661413949, 848982515, 1052025005],
   [554860627, 597663815, 796880955, 875663491, 877199523, 918786127, 935465139, 978165839, 1026687187],
   [2396233, 52453447, 143564859, 209158205, 273383507, 323465287, 546213947, 639664309, 659784101, 818655299, 850681929, 955609171],
   [241659965, 382885967, 470634723, 513507389, 702328903],
   [11567187, 20730035, 200441927, 229208123, 242909237, 376723435, 643137639, 647737417, 685662335, 757362741, 849129539, 1031282929],
   [61186101, 116944967, 120303669, 609771581, 632053819, 718549183, 774537277, 988975187, 997171337, 1003331715, 1044930643],
   [28079093, 223707219, 315457589, 328953939, 333512861, 416387145, 498434109, 540123347, 762880113, 941707443],
   [225423413, 418099259, 418156627, 553812081, 662929481, 760164563, 766402619, 963084467, 968728689, 989376583],
   [40149051, 244187293, 289714279, 324894773, 385720381, 466788405, 483946567, 565342267, 706908263, 762339387, 971731051],
   [19574851, 105951291, 246517821, 386248817, 525099339, 536313957, 635154583, 683118705, 732278843, 737058955, 799313973, 973631547],
   [126701719, 213745747, 306852003, 346189997, 603222087, 676872343, 691691599, 725065855],
   [70320279, 392921399, 539394127, 579231985, 580366493, 684372027, 791253075, 861167719, 954818717],
   [230973499, 261066835, 348024941, 448831541, 462053449, 503353475, 546156597, 586195017, 779915331, 923709553, 960192643, 987000893, 1036660935],
   [109248679, 113795125, 203645121, 285257901, 355942627, 482050109, 734474391, 795742387, 906145889],
   [74481723, 142311483, 308125767, 346460239, 803373127, 804696135, 945266855, 948052135, 973107307],
   [59474003, 83656763, 356454567, 360919189, 448114749, 588021819, 607166577, 628002877, 942379117, 945516597, 947286089, 977602539, 980725839, 985628743, 1043963957],
   [52323353, 77303869, 148070473, 241479741, 292642889, 416645199, 454520893, 471375931, 481329223, 490807447, 615723247, 720605321, 775528717, 833986633, 847929415, 871604375, 883716223, 895451285, 927899709]]

private def wits12_4 : List (List ℕ) :=
  [[129437923, 213659799, 288141385, 316973117, 364154933, 495497283, 607236163, 662609973, 817983541, 895000643],
   [20426831, 23101511, 68653195, 184840341, 347705433, 541495355, 940277833, 971939923, 1009082465],
   [182919379, 241266747, 258953367, 410685543, 468676877, 675766505, 763588739, 795709511, 911167661],
   [90247317, 124809289, 260931693, 294744147, 368271469, 419987653, 432742551, 510685311, 655654965, 777105469, 821473471, 915513423, 1003508275, 1062961213],
   [339456173, 340148391, 366911555, 524984517, 549879881, 646738021, 747008131, 753377353, 823070869, 841564371, 916627527, 964649019],
   [68595819, 437559369, 494432323, 574591043, 687091909, 808759627],
   [94408841, 248754739, 315711571, 328823095, 415215705, 445014069, 494178365, 523407439, 666607743, 689475637, 829927575, 1022398517],
   [2531381, 251765017, 353669193, 556314703, 658485357, 759730559, 784625761, 1001566281],
   [99450993, 213287009, 274231349, 547451053, 580362307, 753168443, 766418997],
   [140599409, 260210795, 342139739, 517451835, 888639561, 928100449, 994455749],
   [131342509, 395554995, 407933041, 564297799, 619614275, 725921895, 759005251, 798519409, 1009914055],
   [312303713, 526939049, 691507379, 835715265, 890409091, 1034858549],
   [145588327, 149848135, 394035927, 456421437, 596676709, 861438025, 1011781685, 1063825475],
   [136294573, 528449919, 607875185, 709328993, 738177127, 904683633, 1003917391, 1061896575],
   [51839187, 149336123, 243490895, 271294577, 287481939, 315908155, 420769923, 456101947, 532521039, 835293285, 955539563],
   [40411215, 73838651, 207855689, 351559759, 402485345, 439578737, 603435075, 677937393, 694005839, 695734429, 818520123, 970358837, 1061457991],
   [59072651, 168857773, 204300361, 438870087, 506339711, 656498801, 868577407, 956412005],
   [110239925, 281702479, 701329475, 750219325, 819691963, 926367893, 957780069],
   [30113865, 32682045, 54759483, 213295381, 216752211, 469524569, 781815879, 1026973767],
   [47079555, 158625959, 319463497, 447631697, 568459647, 676048985, 730767497, 734883929, 771719227],
   [31621179, 163946627, 174370877, 307523643, 449675317, 453349447, 691896531, 792490043, 994345049],
   [23498841, 199450691, 373334083, 904638531, 954622005, 1004437563, 1040605311, 1073021091],
   [228307003, 323252303, 674332731, 697200743, 880767035, 982843591],
   [36745283, 338452643, 380788837, 622489667],
   [1071546867],
   [187498669, 231563361, 232038459, 453931069, 639660105, 778346623, 897036367, 970043463, 1024721063, 1049981197],
   [47534741, 440578127, 505307287, 711237691, 734371899, 807833661],
   [488800315, 621187133, 785281511, 798982203, 873500823, 1003118681, 1010970773, 1014407269],
   [323661975, 598057021, 619876419, 690131005, 702173335, 743813187, 840130621, 880709685, 1011196097],
   [83136565, 242516117, 281063653, 355242055, 384966829, 403382933, 412790887, 516976789, 655974513]]

private def wits12_5 : List (List ℕ) :=
  [[122007611, 325218357, 327061607, 502444111, 658665581, 812417097, 996646979],
   [70299715, 71454877, 144875591, 265199669, 351441005, 420896839],
   [35360827, 108961863, 114262077, 190541883, 243053191, 316059715, 358772837, 531001397, 541503561, 543752373, 644837435, 854557135, 935358525, 953774163, 972365981],
   [241021077, 268197949, 526483739, 596734053, 607088743, 632987827, 1056677955],
   [125137035, 158953551, 675041429, 737583157, 780210325, 884760659, 887304349, 889266333, 967663695],
   [92188725, 330334269, 488013885, 635338945, 906784965],
   [216445125, 459645001, 594239559, 745873599, 762732633],
   [6713423, 40480851, 52666435, 73896099, 208507107, 293560421, 354517045, 431046949, 565092419, 594747541, 817520797, 823947457, 963682383, 980647995, 1072005187],
   [11116603, 157913167, 253571229, 269320499, 484220987, 588079547, 628842777, 807444553, 1029152895, 1061990479],
   [326803553, 375464219, 429154495, 700624975, 1005748297, 1011458199],
   [270667949, 409567311, 877498471],
   [173711449, 182681727, 237072437, 300650729, 318545973, 368992315, 370372759, 387776675, 467623995, 617681069, 783970377, 934973567, 1003520067, 1025466565, 1061707855],
   [254378133, 439660785, 444235855, 735744083, 957050941],
   [37519461, 149987527, 222912783, 450146393, 729067591, 760103163, 935178301],
   [5583005, 208949415, 744386711, 748974133, 789803087, 813277243, 869445745, 881471729],
   [569880713, 636465249, 969379977, 1012621569],
   [107294931, 120394045, 146509877, 658083899, 748785743, 808480821, 904765549, 1031364787],
   [57549041, 296456319, 318271559, 371789975, 390836295, 511410273, 599879753, 699363399, 714772551, 755793979, 814162857, 860987475, 884301895, 907190325],
   [493793339, 748060745, 883130427, 956522593],
   [146038843, 220573755, 257794275, 359096379, 364408945, 497971339, 550207765, 625246339, 676900923, 750284873, 1023381571],
   [124207315, 199340145, 374616213, 403157071, 705855541],
   [514490439],
   [6140011, 88711221, 239644751, 799170657, 1004818589],
   [410529943, 493445187, 629383269, 727019573, 835555441, 884445267, 959815733],
   [50167867, 54693947, 110649493, 125280357, 143876163, 174305333, 194027581, 264007733, 337416349, 534016061, 538730569, 559644731, 749314197, 912532103, 920883289, 934961331, 969650235],
   [180850777, 222457959, 295350343, 420180027, 444047413, 623935855],
   [87273629, 344502411, 422408301, 593203283, 962232379],
   [3510345, 47951945, 140411059, 339247165, 366416039, 497524809, 546787495, 605126795, 759332297, 764567665, 851738683, 963280985, 979603613],
   [284931591, 329150525, 721518645, 910794835, 966561845, 1006604347, 1014956183, 1025806443],
   [75984985, 179478589, 480677941, 811573345]]

private def wits12_6 : List (List ℕ) :=
  [[512139415, 774005119, 892641431],
   [439103639, 789799063, 881492125, 889040949, 978292977],
   [53317969, 206594107, 245272725, 783396965, 970354755],
   [104808947, 270635079, 777752635, 1047101493],
   [372674619, 495022217, 527532261, 572432767, 644509749, 823763015, 848461885, 970793229],
   [94347323, 100700213, 317305251, 489656499, 706572347, 717590607, 754937927, 784085761, 796274869, 1053458589],
   [48668821, 110268555, 461213799, 513179929, 556826697, 623022141, 693211375, 701931573, 853323847, 878530871, 1028923589, 1054969929],
   [85958709, 220946571, 257327205, 507027523, 564801873, 582516873, 620392519, 943949319],
   [108175487, 252473723, 286617667, 316772435, 395403421, 534749243, 698134595, 929996853, 984576113, 1051488317],
   [108110075, 194871367, 560963637, 637952071, 711336099, 757555253, 787443795, 828334133, 984977461],
   [15372637, 32858179, 58339477, 123285683, 319975533, 327782489, 373850165, 484217025, 579113049, 598368309, 602120265, 672694325, 776888391, 803910279, 1023123517],
   [51884085, 75202657, 311332931, 420130889, 454971559, 866628141, 955211835, 955355287],
   [143630389, 191520821, 395460819, 517841945, 765333841, 815431763, 880304259],
   [22560997, 88440963, 147296449, 361738293, 416309399, 500871229, 599023705, 605118537, 789274775, 794013779, 1010462791, 1030140137],
   [189304905, 459079907, 486965415, 498622517, 752640101, 763408481, 765989141, 853696565, 938573921, 965550277],
   [38297709, 51818563, 260252027, 299147337, 396918843, 469532751, 592617555, 606244923, 673411271, 812818505, 862957719, 881553481, 998875215],
   [43032643, 315011161, 334712983, 344752187, 396918855, 604008509, 815009973, 906919995],
   [2789609, 101879897, 206008393, 262283631, 303083587, 547127427, 565211207, 678133849, 720728723, 820007069, 872906831, 913809467, 1023246425],
   [210985013, 333221941, 361390177, 699240947, 726040649, 733909045, 893169957, 920424507],
   [53370953, 54989131, 202543157, 258871487, 284373141, 393941143, 564944949, 580083923, 682459207, 764371023, 893943911, 961110105, 1028952123, 1060962455],
   [69640253, 230072763, 479834213, 487334081, 538861627, 897687625, 1012043903, 1072918629],
   [13852751, 40415293, 113877065, 195526813, 240037959, 298291393, 556892221, 787653071],
   [142427049, 458928187, 459366479, 483897457],
   [368541749, 690135101, 737194051, 742694971, 981406253],
   [155090997, 155267253, 235237533, 513433661, 571830325, 774406197, 922488983],
   [90599533, 221999157, 250052675, 593653843],
   [67276871, 283537487, 298938469, 674791503, 698835081],
   [43745363, 87011387, 320016535, 395026539, 665362485, 700412007, 700493933, 772845621, 884564035],
   [560234563, 765088061, 780484765],
   [57311459, 81944643, 495722689, 587309135, 741847111, 757563445, 784838717, 910073927]]

private def wits12_7 : List (List ℕ) :=
  [[656039989, 698720315, 925827265, 1032814653, 1063358565],
   [83910729, 237404219, 489402519, 693198945, 927445059],
   [201420859, 342667365, 383889475, 491405475, 810192957],
   [603955363, 753950977],
   [35807299, 229924971, 256610377, 1020428367],
   [102015043, 173117493, 295678013, 597467195, 913735741],
   [425107569, 445095989, 537817149, 555917425, 674574607, 687255611, 699506789],
   [1278053, 10973281, 40137227, 86143049, 197693511, 256147595, 260726851, 400572667, 538341465, 800354455],
   [20852993, 21590069, 187654257, 704151623, 978083907],
   [300708121, 500998211, 599613499, 670072933, 708735055, 988639389],
   [237404221, 240222261, 487915747, 797393089, 880967733, 929202325, 996909115, 1065066549],
   [709517383, 820928579],
   [295735349, 357998665, 485191747, 526737481, 534020269, 593399875, 616210499, 668442755, 730619975, 755470563, 913801353],
   [69771347, 118657107, 133410875, 252280935, 316743909, 685670461, 724861127],
   [74297493, 347041845, 418447509, 517431369, 720531509, 759578797, 799514737, 998813827, 1015353507],
   [109412411, 148136067, 210595923, 215003209, 271413345, 358244405, 446390325, 467030477, 563060867, 1037209839],
   [210788411, 278224949, 394698903, 491606207, 629846089, 711856277, 746876989, 765173821, 769171517, 773496905, 803184743, 847470671, 956342331, 1031368757],
   [316285497, 469000319, 479109229, 526479413, 555917373, 734748835, 924880997, 1008046337],
   [96821349, 191651907, 412377149, 519999655, 528515181, 544518197, 579035195, 873639997, 921796687],
   [202145859, 499056807, 504332341, 598319303, 712683581, 945725543, 1026588743],
   [82878523, 225865789, 272003175, 392274213, 677290073, 775663677, 917659811, 997634115, 1052598351, 1067229251],
   [91594859, 220557463, 237736063, 418476133, 604578061, 779903037, 970944585, 1055621191],
   [482447419, 489062527, 534540347, 888602823, 921608263, 956788789],
   [7442491, 334913607, 507519989, 530485387, 613642299, 699596963, 743158329, 872656969, 1053335605],
   [27881539, 337227837, 966959163],
   [335253797, 717385799],
   [180920399, 414925287, 682955003, 745697389, 886866033, 1024749741],
   [15896683, 147234883, 294756455, 693919805, 708730939, 766337077, 833138747, 901095513, 924934211, 969154841],
   [252612709, 266899535, 827420775, 991429095, 1010254633],
   [159805499, 197496899, 446345277, 697663639, 699928733, 739283003, 843079733, 897167443, 1004937395]]

private def wits12_8 : List (List ℕ) :=
  [[33366297, 205435259, 498495645, 539201603, 696909973, 849121389, 853643317, 893280335, 1026658453],
   [156995681, 284455015, 369664127, 475181183, 617439525, 804155481, 853712975, 977273011],
   [211828935, 280060053, 289738945, 310186135, 383160577, 398356551, 534982807, 918061135],
   [49442869, 91357441, 233730857, 244359239, 382898243, 557990051, 969175129, 994144315, 1062514777],
   [344621117, 484278339],
   [24293513, 275017795, 510943293, 619413617],
   [19488877, 105885757, 159605383, 390103107, 524451901, 987144275, 1028104245],
   [75838167, 144990387, 504537141, 785948755, 1042243643],
   [49508411, 188981399, 320516175, 324968599, 447184993, 480665659, 749678755, 1009954875, 1031827509],
   [195272807, 221077557, 225026221, 363438133, 526873019, 618045523, 627146925, 655470653, 920756283, 960192649, 1060466771],
   [10575955, 158244917, 274559037, 372289603, 407285849, 420831335, 462136065, 477397143, 573272135, 645345933, 791457955, 875606069, 929984573, 935227913, 1020104793],
   [120426605, 482041935, 506441829, 640827855, 723038297, 778928265, 1013231687],
   [149327931, 825340055, 876503123, 1037254807],
   [58691673, 87384147, 781033545, 1043034165],
   [214794391, 241836259, 354639945, 604201099, 770400353, 793342005, 829980779, 882487399, 895979581],
   [213278799, 460173371, 696754249, 781627463, 810717243],
   [],
   [],
   [666472501],
   [766222419],
   [],
   [733889131, 760975413],
   [367702069],
   [897028227],
   [981164099],
   [],
   [799379685],
   [459968595],
   [],
   [904503357]]

private def wits12_9 : List (List ℕ) :=
  [[643514597],
   [494579839, 989683773],
   [451883627],
   [458653749],
   [],
   [360357941, 704073885],
   [635404341],
   [661479483],
   [],
   [492667011],
   [],
   [],
   [719753283, 901423157],
   [],
   [633233637, 699293755, 719941699],
   [],
   [468287717, 1040093257],
   [],
   [668954697, 798888085],
   [],
   [383418451],
   [],
   [1038581917],
   [732270651],
   [],
   [494571581, 732381347],
   [],
   [767520835, 894791733, 999952551, 1073590385],
   [1005953091],
   [916889763]]

private def wits12_10 : List (List ℕ) :=
  [[429273317, 735805547],
   [],
   [],
   [719224893, 900145309],
   [1035821127],
   [787185723, 787980467],
   [381362795, 653897877, 732520615, 1065259069],
   [],
   [383086645, 963223649, 999907477],
   [920236091],
   [393982083, 768962619],
   [912945205],
   [],
   [],
   [358518837, 711655587],
   [444416157],
   [],
   [644591675, 716861499, 995520565],
   [427257909],
   [1031635003],
   [804954179],
   [396079163, 894804027],
   [980836419],
   [627925075],
   [],
   [391606403, 989294695],
   [912691259],
   [],
   [1072529487],
   [794529863, 970371229]]

private def wits12_11 : List (List ℕ) :=
  [[],
   [761167931],
   [],
   [779456651, 988168371],
   [],
   [448364611, 493785141],
   [983523441],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

private def wits12 : List (List ℕ) := wits12_0 ++ wits12_1 ++ wits12_2 ++ wits12_3 ++ wits12_4 ++ wits12_5 ++ wits12_6 ++ wits12_7 ++ wits12_8 ++ wits12_9 ++ wits12_10 ++ wits12_11

private lemma invPs12_ok : ∀ p ∈ invPs12, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (12 - 1) := by decide
private lemma rotFPs12_ok : ∀ p ∈ rotFPs12, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (12 - 1) := by decide
private lemma rotHPs12_ok : ∀ p ∈ rotHPs12, p.Prime ∧ p ≠ 5 ∧ p ≤ 256 ∧ p < 5 ^ (12 - 1) := by
  intro p hp
  simp only [rotHPs12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num
private theorem cert12 : verifyLen 12 5 7 3600 invPs12 rotFPs12 rotHPs12 wits12 = true := by decide +kernel

end A293142H3

theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H3 := by
  intro p hpS hlt
  by_contra hle
  obtain ⟨r, hL6, hL12, hr, hnot1, hprime, hmin⟩ :=
    A293142H3.exists_canonical_rot hpS (by omega) hlt
  generalize hL_eq : r.length = L at hL6 hL12
  interval_cases L
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs6_ok A293142H3.rotFPs6_ok A293142H3.rotHPs6_ok A293142H3.cert6
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs7_ok A293142H3.rotFPs7_ok A293142H3.rotHPs7_ok A293142H3.cert7
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs8_ok A293142H3.rotFPs8_ok A293142H3.rotHPs8_ok A293142H3.cert8
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs9_ok A293142H3.rotFPs9_ok A293142H3.rotHPs9_ok A293142H3.cert9
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs10_ok A293142H3.rotFPs10_ok A293142H3.rotHPs10_ok A293142H3.cert10
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs11_ok A293142H3.rotFPs11_ok A293142H3.rotHPs11_ok A293142H3.cert11
      hL_eq hr hnot1 hprime hmin
  · exact A293142H3.verifyLen_sound (by decide) (by decide) (by decide) (by decide)
      A293142H3.invPs12_ok A293142H3.rotFPs12_ok A293142H3.rotHPs12_ok A293142H3.cert12
      hL_eq hr hnot1 hprime hmin
