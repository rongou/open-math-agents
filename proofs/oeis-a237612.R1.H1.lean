import OMAReductions.R_oeis_a237612_R1

open OMA.S_oeis_a237612

private def smallFactorial : ℕ := 2658271574788448768043625811014615890319638528000000000
private def p1 : ℕ := 614889782588491410
private def pbig : ℕ := 7624200173320403897504286745749650255095759025347776922657422634298565764905878862858307779171302185030329055209750539933896519712606390721674257279789943738220680052233833376447174073226191036222488642803882838749555593455756328656285083754828818646141590026255798320203085605378107186551655036797191687985456886520048300501345370538396602096934136672547465676136365608069823409380976691599334098319889357096363152548442232081217449797361176816281551114297472384938498051043879819383727187473456838968725364566648654550874812463699656014156347641428554789139716381161111176689760871451297344400838964561384342636498462548326191880915968581431763197189831787141511596016652742208710041697039007028531867182744564877159385199747301167235601373409672783762950250262681263829524261907831294725088644051009257

private def lowPrime (x : ℕ) : Bool :=
  if x < 45 then decide x.Prime else Nat.gcd x smallFactorial == 1

private theorem smallFactorial_eq : smallFactorial = Nat.factorial 44 := by decide +kernel

private theorem lowPrime_eq (x : ℕ) (hx : x < 1964) : lowPrime x = decide x.Prime := by
  unfold lowPrime
  split
  · rfl
  · rw [smallFactorial_eq]
    by_cases hp : x.Prime
    · have hc : Nat.gcd x (Nat.factorial 44) = 1 :=
        hp.coprime_iff_not_dvd.mpr fun h => by have := hp.dvd_factorial.mp h; omega
      simp [hc, hp]
    · have hmin := Nat.minFac_sq_le_self (by omega) hp
      have hle : x.minFac ≤ 44 := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 45 ≤ x.minFac by omega) 2
        omega
      have hpr := Nat.minFac_prime (show x ≠ 1 by omega)
      have hne : Nat.gcd x (Nat.factorial 44) ≠ 1 := fun he =>
        hpr.ne_one (Nat.dvd_one.mp (he ▸ Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hpr.pos hle)))
      simp [hp, hne]

private def prodPrimes : ℕ → ℕ
  | 0 => 1
  | n + 1 => if lowPrime n then n * prodPrimes n else prodPrimes n

private theorem prime_dvd_prodPrimes {n p : ℕ} (hn : n ≤ 1964) (hp : p.Prime) (hlt : p < n) :
    p ∣ prodPrimes n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prodPrimes]
    by_cases he : p = n
    · subst he; rw [lowPrime_eq p (by omega), decide_eq_true hp]; exact dvd_mul_right _ _
    · have hd := ih (by omega) (by omega)
      split
      · exact dvd_mul_of_dvd_right hd _
      · exact hd

private theorem prime_not_dvd_prodPrimes {n p : ℕ} (hp : p.Prime) (hle : n ≤ p) :
    ¬ p ∣ prodPrimes n := by
  induction n with
  | zero => intro h; exact hp.ne_one (Nat.dvd_one.mp h)
  | succ n ih =>
    simp only [prodPrimes]
    split
    · next hlp =>
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp [lowPrime] at hlp; exact Nat.not_prime_zero hlp
        · exact absurd (Nat.le_of_dvd hpos h1) (by omega)
      · exact ih (by omega) h2
    · exact ih (by omega)

private theorem prod_eq : p1 * pbig = prodPrimes 1964 := by decide +kernel

private def quickPrime (x : ℕ) : Bool :=
  if x < 1964 then lowPrime x else (Nat.gcd x p1 == 1) && (Nat.gcd x pbig == 1)

private theorem quickPrime_eq (x : ℕ) (hx : x < 3854400) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · exact lowPrime_eq x (by omega)
  · by_cases hp : x.Prime
    · have hnd : ¬ x ∣ p1 * pbig := prod_eq ▸ prime_not_dvd_prodPrimes hp (by omega)
      have g1 : Nat.gcd x p1 = 1 := hp.coprime_iff_not_dvd.mpr fun h => hnd (h.mul_right _)
      have g2 : Nat.gcd x pbig = 1 := hp.coprime_iff_not_dvd.mpr fun h => hnd (h.mul_left _)
      simp [hp, g1, g2]
    · have hmin := Nat.minFac_sq_le_self (by omega) hp
      have hlt : x.minFac < 1964 := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have hpr := Nat.minFac_prime (show x ≠ 1 by omega)
      have hd : x.minFac ∣ p1 * pbig := prod_eq ▸ prime_dvd_prodPrimes le_rfl hpr hlt
      have aux : ∀ m, x.minFac ∣ m → Nat.gcd x m ≠ 1 := fun m hm he =>
        hpr.ne_one (Nat.dvd_one.mp (he ▸ Nat.dvd_gcd (Nat.minFac_dvd x) hm))
      simp only [decide_eq_false hp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases hpr.dvd_mul.mp hd with h1 | h2
      · exact Or.inl (aux p1 h1)
      · exact Or.inr (aux pbig h2)

private def wheelValue (x : ℕ) : ℕ :=
  (if x = 0 then 3 else 0) +
    (quickPrime (x + 1)).toNat + (quickPrime (x + 7)).toNat +
    (quickPrime (x + 11)).toNat + (quickPrime (x + 13)).toNat +
    (quickPrime (x + 17)).toNat + (quickPrime (x + 19)).toNat +
    (quickPrime (x + 23)).toNat + (quickPrime (x + 29)).toNat

private theorem qf {x d : ℕ} (h : x < 3854400) (hd : d ∣ x) (h1 : 1 < d) (h2 : d < x) :
    (quickPrime x).toNat = 0 := by
  rw [quickPrime_eq x h]
  have hn : ¬ x.Prime := fun hp => by rcases (Nat.dvd_prime hp).mp hd with rfl | rfl <;> omega
  simp [hn]

private theorem pc_succ (x : ℕ) (hx : x < 3854400) :
    Nat.primeCounting' (x + 1) = Nat.primeCounting' x + (quickPrime x).toNat := by
  rw [Nat.primeCounting', Nat.count_succ, quickPrime_eq x hx]
  by_cases hp : x.Prime <;> simp [hp]

private theorem pc_30 (x : ℕ) (hm : x % 30 = 0) (hx : x + 30 ≤ 3854400) :
    Nat.primeCounting' (x + 30) = Nat.primeCounting' x + wheelValue x := by
  have step : ∀ k, k < 30 →
      Nat.primeCounting' (x + k + 1) = Nat.primeCounting' (x + k) + (quickPrime (x + k)).toNat :=
    fun k hk => pc_succ (x + k) (by omega)
  have hsum : Nat.primeCounting' (x + 30) = Nat.primeCounting' x +
      (quickPrime x).toNat + (quickPrime (x + 1)).toNat +
      (quickPrime (x + 2)).toNat + (quickPrime (x + 3)).toNat +
      (quickPrime (x + 4)).toNat + (quickPrime (x + 5)).toNat +
      (quickPrime (x + 6)).toNat + (quickPrime (x + 7)).toNat +
      (quickPrime (x + 8)).toNat + (quickPrime (x + 9)).toNat +
      (quickPrime (x + 10)).toNat + (quickPrime (x + 11)).toNat +
      (quickPrime (x + 12)).toNat + (quickPrime (x + 13)).toNat +
      (quickPrime (x + 14)).toNat + (quickPrime (x + 15)).toNat +
      (quickPrime (x + 16)).toNat + (quickPrime (x + 17)).toNat +
      (quickPrime (x + 18)).toNat + (quickPrime (x + 19)).toNat +
      (quickPrime (x + 20)).toNat + (quickPrime (x + 21)).toNat +
      (quickPrime (x + 22)).toNat + (quickPrime (x + 23)).toNat +
      (quickPrime (x + 24)).toNat + (quickPrime (x + 25)).toNat +
      (quickPrime (x + 26)).toNat + (quickPrime (x + 27)).toNat +
      (quickPrime (x + 28)).toNat + (quickPrime (x + 29)).toNat := by
    simp only [step 29 (by omega), step 28 (by omega), step 27 (by omega), step 26 (by omega),
      step 25 (by omega), step 24 (by omega), step 23 (by omega), step 22 (by omega),
      step 21 (by omega), step 20 (by omega), step 19 (by omega), step 18 (by omega),
      step 17 (by omega), step 16 (by omega), step 15 (by omega), step 14 (by omega),
      step 13 (by omega), step 12 (by omega), step 11 (by omega), step 10 (by omega),
      step 9 (by omega), step 8 (by omega), step 7 (by omega), step 6 (by omega),
      step 5 (by omega), step 4 (by omega), step 3 (by omega), step 2 (by omega),
      step 1 (by omega), step 0 (by omega), Nat.add_zero]
  rw [hsum]
  by_cases hz : x = 0
  · subst hz
    have h0 : wheelValue 0 =
        (quickPrime 0).toNat + (quickPrime 1).toNat + (quickPrime 2).toNat +
        (quickPrime 3).toNat + (quickPrime 4).toNat + (quickPrime 5).toNat +
        (quickPrime 6).toNat + (quickPrime 7).toNat + (quickPrime 8).toNat +
        (quickPrime 9).toNat + (quickPrime 10).toNat + (quickPrime 11).toNat +
        (quickPrime 12).toNat + (quickPrime 13).toNat + (quickPrime 14).toNat +
        (quickPrime 15).toNat + (quickPrime 16).toNat + (quickPrime 17).toNat +
        (quickPrime 18).toNat + (quickPrime 19).toNat + (quickPrime 20).toNat +
        (quickPrime 21).toNat + (quickPrime 22).toNat + (quickPrime 23).toNat +
        (quickPrime 24).toNat + (quickPrime 25).toNat + (quickPrime 26).toNat +
        (quickPrime 27).toNat + (quickPrime 28).toNat + (quickPrime 29).toNat := by decide +kernel
    simp only [Nat.zero_add] at h0 ⊢
    omega
  · have z00 : (quickPrime x).toNat = 0 :=
      qf (d := 2) (by omega) (by omega) (by decide) (by omega)
    have z0 : ∀ k, k < 30 → (2 ∣ k ∨ 3 ∣ k ∨ 5 ∣ k) → (quickPrime (x + k)).toNat = 0 := by
      intro k hk hdiv
      rcases hdiv with h2 | h3 | h5
      · exact qf (d := 2) (by omega) (by omega) (by decide) (by omega)
      · exact qf (d := 3) (by omega) (by omega) (by decide) (by omega)
      · exact qf (d := 5) (by omega) (by omega) (by decide) (by omega)
    simp only [wheelValue, hz, if_false, z00,
      z0 2 (by omega) (by decide), z0 3 (by omega) (by decide),
      z0 4 (by omega) (by decide), z0 5 (by omega) (by decide), z0 6 (by omega) (by decide),
      z0 8 (by omega) (by decide), z0 9 (by omega) (by decide), z0 10 (by omega) (by decide),
      z0 12 (by omega) (by decide), z0 14 (by omega) (by decide), z0 15 (by omega) (by decide),
      z0 16 (by omega) (by decide), z0 18 (by omega) (by decide), z0 20 (by omega) (by decide),
      z0 21 (by omega) (by decide), z0 22 (by omega) (by decide), z0 24 (by omega) (by decide),
      z0 25 (by omega) (by decide), z0 26 (by omega) (by decide), z0 27 (by omega) (by decide),
      z0 28 (by omega) (by decide), Nat.add_zero, Nat.zero_add]
    omega

private def wheelOnly : ℕ → ℕ → ℕ → ℕ
  | _, c, 0 => c
  | x, c, b + 1 => wheelOnly (x + 30) (c + wheelValue x) b

private theorem wheelOnly_sound {x c b : ℕ}
    (hc : Nat.primeCounting' x = c) (hm : x % 30 = 0) (hx : x + 30 * b ≤ 3854400) :
    Nat.primeCounting' (x + 30 * b) = wheelOnly x c b := by
  induction b generalizing x c with
  | zero => simpa [wheelOnly] using hc
  | succ b ih =>
    simp only [wheelOnly]
    have hc1 : Nat.primeCounting' (x + 30) = c + wheelValue x := by
      rw [pc_30 x hm (by omega), hc]
    have hce := ih hc1 (by omega) (by omega)
    rwa [show x + 30 + 30 * b = x + 30 * (b + 1) by omega] at hce

private def isSq (m : ℕ) : Bool :=
  let r := Nat.sqrt m
  r * r == m

private theorem isSq_sound {m : ℕ} (h : isSq m = true) : IsSquare m :=
  ⟨Nat.sqrt m, (beq_iff_eq.mp h).symm⟩

private def checkAt (x c : ℕ) : List ℕ → Option (List ℕ)
  | q :: rest => if q == x then (if isSq c then checkAt x c rest else none) else some (q :: rest)
  | [] => some []

private theorem checkAt_sound {x c : ℕ} {qs qs' : List ℕ}
    (h : checkAt x c qs = some qs') :
    ∀ q ∈ qs, q ∈ qs' ∨ (q = x ∧ IsSquare c) := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    simp only [checkAt] at h
    split at h
    · next hq =>
      split at h
      · next hsq =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr ⟨beq_iff_eq.mp hq, isSq_sound hsq⟩
        · exact ih h y hy
      · simp at h
    · injection h with h'; subst h'
      intro y hy; exact Or.inl hy

private def sweep1 : ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, c, 0, qs => some (c, qs)
  | x, c, n + 1, qs =>
    match checkAt x c qs with
    | none => none
    | some qs' => sweep1 (x + 1) (c + (quickPrime x).toNat) n qs'

private theorem sweep1_sound {x c n c' : ℕ} {qs qs' : List ℕ}
    (hc : Nat.primeCounting' x = c) (hx : x + n ≤ 3854400)
    (h : sweep1 x c n qs = some (c', qs')) :
    Nat.primeCounting' (x + n) = c' ∧ ∀ q ∈ qs, q ∈ qs' ∨ IsSquare (Nat.primeCounting' q) := by
  induction n generalizing x c qs with
  | zero =>
    simp only [sweep1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hc, fun q hq => Or.inl hq⟩
  | succ n ih =>
    simp only [sweep1] at h
    cases hca : checkAt x c qs with
    | none => simp [hca] at h
    | some qs1 =>
      simp only [hca] at h
      have hc1 : Nat.primeCounting' (x + 1) = c + (quickPrime x).toNat := by
        rw [pc_succ x (by omega), hc]
      obtain ⟨hce, hq1⟩ := ih hc1 (by omega) h
      refine ⟨by rwa [show x + 1 + n = x + (n + 1) by omega] at hce, fun q hq => ?_⟩
      rcases checkAt_sound hca q hq with hq' | ⟨rfl, hsq⟩
      · exact hq1 q hq'
      · exact Or.inr (hc.symm ▸ hsq)

private def wheelSweep : ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, c, 0, qs => some (c, qs)
  | x, c, b + 1, [] => some (wheelOnly x c (b + 1), [])
  | x, c, b + 1, q :: rest =>
    if q < x + 30 then
      match sweep1 x c 30 (q :: rest) with
      | none => none
      | some (c', qs') => wheelSweep (x + 30) c' b qs'
    else
      wheelSweep (x + 30) (c + wheelValue x) b (q :: rest)

private theorem wheelSweep_sound {x c b c' : ℕ} {qs qs' : List ℕ}
    (hc : Nat.primeCounting' x = c) (hm : x % 30 = 0) (hx : x + 30 * b ≤ 3854400)
    (h : wheelSweep x c b qs = some (c', qs')) :
    Nat.primeCounting' (x + 30 * b) = c' ∧ ∀ q ∈ qs, q ∈ qs' ∨ IsSquare (Nat.primeCounting' q) := by
  induction b generalizing x c qs with
  | zero =>
    simp only [wheelSweep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hc, fun q hq => Or.inl hq⟩
  | succ b ih =>
    cases qs with
    | nil =>
      simp only [wheelSweep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨wheelOnly_sound hc hm hx, by simp⟩
    | cons q0 rest =>
      simp only [wheelSweep] at h
      split at h
      · cases hs : sweep1 x c 30 (q0 :: rest) with
        | none => simp [hs] at h
        | some p =>
          obtain ⟨c1, qs1⟩ := p
          simp only [hs] at h
          obtain ⟨hc1, hq1⟩ := sweep1_sound hc (by omega) hs
          obtain ⟨hce, hq2⟩ := ih hc1 (by omega) (by omega) h
          refine ⟨by rwa [show x + 30 + 30 * b = x + 30 * (b + 1) by omega] at hce, fun q hq => ?_⟩
          rcases hq1 q hq with hq' | hsq
          · exact hq2 q hq'
          · exact Or.inr hsq
      · have hc1 : Nat.primeCounting' (x + 30) = c + wheelValue x := by
          rw [pc_30 x hm (by omega), hc]
        obtain ⟨hce, hq2⟩ := ih hc1 (by omega) (by omega) h
        exact ⟨by rwa [show x + 30 + 30 * b = x + 30 * (b + 1) by omega] at hce, hq2⟩

private def splitList {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t => let p := splitList t; (a :: p.1, b :: p.2)

private theorem mem_splitList {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    x ∈ (splitList l).1 ∨ x ∈ (splitList l).2 := by
  match l with
  | [] => cases h
  | [a] => exact Or.inl h
  | a :: b :: t =>
    rcases List.mem_cons.mp h with rfl | h1
    · exact Or.inl List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr List.mem_cons_self
      · rcases mem_splitList h2 with h3 | h3
        · exact Or.inl (List.mem_cons_of_mem _ h3)
        · exact Or.inr (List.mem_cons_of_mem _ h3)

private def mergeBy {α : Type} (key : α → ℕ) : ℕ → List α → List α → List α
  | 0, a, b => a ++ b
  | _, [], b => b
  | _, a, [] => a
  | f + 1, x :: xs, y :: ys =>
    if key x ≤ key y then x :: mergeBy key f xs (y :: ys)
    else y :: mergeBy key f (x :: xs) ys

private theorem mem_mergeBy {α : Type} {key : α → ℕ} {f : ℕ} {z : α} {a b : List α}
    (h : z ∈ a ∨ z ∈ b) : z ∈ mergeBy key f a b := by
  induction f generalizing a b with
  | zero => exact List.mem_append.mpr h
  | succ f ih =>
    cases a with
    | nil =>
      rcases h with h | h
      · cases h
      · exact h
    | cons x xs =>
      cases b with
      | nil =>
        rcases h with h | h
        · exact h
        · cases h
      | cons y ys =>
        simp only [mergeBy]
        split
        · rcases h with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih (Or.inl h))
          · exact List.mem_cons_of_mem _ (ih (Or.inr h))
        · rcases h with h | h
          · exact List.mem_cons_of_mem _ (ih (Or.inl h))
          · rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih (Or.inr h))

private def msort {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0, l => l
  | _, [] => []
  | _, [a] => [a]
  | fuel + 1, l => let p := splitList l; mergeBy key l.length (msort key fuel p.1) (msort key fuel p.2)

private theorem mem_msort {α : Type} {key : α → ℕ} {fuel : ℕ} {x : α} {l : List α}
    (h : x ∈ l) : x ∈ msort key fuel l := by
  induction fuel generalizing l with
  | zero => exact h
  | succ fuel ih =>
    match l with
    | [] => cases h
    | [a] => exact h
    | a :: b :: t =>
      simp only [msort]
      rcases mem_splitList h with h1 | h1
      · exact mem_mergeBy (Or.inl (ih h1))
      · exact mem_mergeBy (Or.inr (ih h1))

private def checkPrAt (x c : ℕ) : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | (q, n) :: rest => if q == x then (if c < n then checkPrAt x c rest else none) else some ((q, n) :: rest)
  | [] => some []

private theorem checkPrAt_sound {x c : ℕ} {qs qs' : List (ℕ × ℕ)}
    (h : checkPrAt x c qs = some qs') :
    ∀ p ∈ qs, p ∈ qs' ∨ (p.1 = x ∧ c < p.2) := by
  induction qs with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨q, n⟩ := p
    simp only [checkPrAt] at h
    split at h
    · next hq =>
      split at h
      · next hlt =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr ⟨beq_iff_eq.mp hq, hlt⟩
        · exact ih h y hy
      · simp at h
    · injection h with h'; subst h'
      intro y hy; exact Or.inl hy

private def sweepPr : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | _, _, 0, qs => some qs
  | x, c, n + 1, qs =>
    match checkPrAt x c qs with
    | none => none
    | some qs' => sweepPr (x + 1) (c + (quickPrime x).toNat) n qs'

private theorem sweepPr_sound {x c n : ℕ} {qs qs' : List (ℕ × ℕ)}
    (hc : Nat.primeCounting' x = c) (hx : x + n ≤ 3854400)
    (h : sweepPr x c n qs = some qs') :
    ∀ p ∈ qs, p ∈ qs' ∨ Nat.primeCounting' p.1 < p.2 := by
  induction n generalizing x c qs with
  | zero =>
    simp only [sweepPr, Option.some.injEq] at h
    subst h; exact fun p hp => Or.inl hp
  | succ n ih =>
    simp only [sweepPr] at h
    cases hca : checkPrAt x c qs with
    | none => simp [hca] at h
    | some qs1 =>
      simp only [hca] at h
      have hc1 : Nat.primeCounting' (x + 1) = c + (quickPrime x).toNat := by
        rw [pc_succ x (by omega), hc]
      have hq1 := ih hc1 (by omega) h
      intro p hp
      rcases checkPrAt_sound hca p hp with hp' | ⟨heq, hlt⟩
      · exact hq1 p hp'
      · exact Or.inr (heq.symm ▸ hc.symm ▸ hlt)

private theorem lt_pr_of_primeCounting'_lt {n k : ℕ} (hn : 0 < n)
    (h : Nat.primeCounting' (k + 1) < n) : k < pr n := by
  by_contra hle
  push Not at hle
  have hpr : (pr n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hcnt : Nat.count Nat.Prime (pr n) = n - 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have h1 : Nat.primeCounting' (pr n + 1) = n := by
    rw [Nat.primeCounting', Nat.count_succ, if_pos hpr, hcnt]; exact Nat.sub_add_cancel hn
  have h2 : Nat.primeCounting' (pr n + 1) ≤ Nat.primeCounting' (k + 1) :=
    Nat.monotone_primeCounting' (by omega)
  omega

private def ks : List ℕ := [1,1,3,2,2,4,1,1,1,1,5,2,2,2,28,34,9,3,3,5,20,7,1,1,1,1,1,1,2,14,5,17,3,16,12,23,18,4,4,30,46,10,50,23,36,18,40,14,2,2,3,3,1,1,1,1,1,1,32,7,11,68,19,79,29,267,10,8,12,6,115,53,185,9,16,2,2,2,64,15,20,23,8,5,142,25,280,137,161,18,6,9,41,20,7,7,1,1,1,1,10,14,37,3,4,23,134,15,5,59,6,6,19,2,48,104,36,16,12,10,238,20,31,34,56,133,30,112,77,354,92,140,5,5,12,4,88,6,309,3,27,70,15,69,13,153,21,119,76,8,1,1,1,1,1,1,12,32,24,180,89,10,31,570,13,4,4,4,67,71,7,322,22,140,40,105,64,99,12,9,3,3,15,30,73,120,154,10,159,46,20,59,16,115,11,14,177,89,6,6,19,5,91,7,95,99,4,58,9,2,13,18,216,67,10,46,94,197,102,84,3,3,3,3,60,133,1,1,12,24,43,52,129,18,8,8,57,6,5,5,47,119,59,10,194,49,634,17,135,28,89,226,4,15,50,56,12,103,68,177,149,46,67,70,57,19,66,8,7,6,2,2,2,44,317,3,194,1355,80,25,15,23,90,35,53,78,42,81,92,77,709,95,13,41,22,323,181,38,4,4,14,88,25,376,8,37,7,60,21,72,1,1,59,6,115,16,12,12,70,90,411,172,296,5,764,37,39,285,62,56,2,2,2,2,2,2,3,66,168,568,114,49,8,161,16,11,11,70,48,20,12,122,166,32,23,125,4,6,116,62,14,51,532,118,37,61,48,15,198,480,22,60,228,77,34,5,5,155,76,23,10,10,11,75,48,8,499,151,13,118,68,7,47,109,334,180,40,3,3,3,134,30,163,133,4,55,89,161,65,85,321,173,59,2,81,29,103,93,1,1,12,32,9,9,30,108,507,94,5,5,28,23,446,47,56,414,20,51,470,42,7,68,55,400,100,433,27,32,218,30,102,126,25,122,377,205,6,6,2544,12,462,40,14,26,48,102,34,9,745,4,4,4,21,131,41,3,8,30,84,60,494,25,75,155,46,38,179,5,91,97,71,190,109,317,144,45,20,70,13,14,174,142,516,113,2,2,44,225,122,25,90,28,36,6,375,446,89,34,18,698,144,167,19,23,69,623,8,35,198,189,24,101,192,33,86,4,4,4,285,3,1,1,1,1,1,1,330,22,5,199,89,10,177,97,320,1011,433,40,794,33,82,9,24,660,580,45,53,81,41,164,97,39,191,21,63,50,6,46,820,42,26,446,14,217,149,64,23,323,66,11,59,300,147,120,1063,19,2,2,2,2,10,7,20,44,124,555,21,188,40,4,343,53,80,22,152,30,5,33,65,36,16,643,23,81,86,46,3,3,3,73,66,8,42,6,6,6,29,35,72,45,67,504,21,86,898,148,561,36,10,382,90,1591,286,109,315,156,34,31,59,28,1,1,1,1,1,1,1,1,1,1,1,1,698,123,20,33,33,84,70,284,128,57,44,27,185,4,4,2018,78,8,607,103,87,45,75,35,50,24,43,10,444,6,124,61,46,83,33,16,17,14,19,370,733,2,3,3,3,58,64,31,9,7,359,168,216,266,512,59,32,38,472,122,41,24,209,368,262,99,25,240,409,11,66,30,117,114,45,83,26,17,8,152,204,16,15,428,71,38,138,123,5,5,5,5,169,23,56,165,472,24,4,4,6,293,434,847,694,67,25,59,1719,34,77,397,207,31,736,395,1077,167,38,90,58,20,19,18,16,21,489,36,22,67,23,15,45,256,57,239,14,2,8,30,3,480,245,899,76,336,432,114,566,251,35,315,413,52,1,1,100,42,442,123,228,674,158,231,70,104,18,22,985,6,5,16,153,440,34,610,30,15,305,54,63,374,747,47,560,26,26,853,14,14,101,27,561,223,62,53,1019,28,13,207,957,10,8,554,350,235,254,21,20,19,532,34,52,30,70,200,461,50,80,258,25,39,290,16,230,109,745,15,36,51,11,63,228,254,9,61,169,281,14,579,68,3,3,3,225,1272,55,6,224,231,609,20,137,7,7,13,31,24,18,51,207,17,519,54,26,4108,32,2,2,2,2,2,62,513,8,118,328,421,4,4,4,4,4,15,63,42,383,30,166,247,137,381,14,68,66,352,196,23,9,19,303,307,525,44,55,1246,18,428,13,58,33,95,142,111,38,926,56,72,1401,208,29,10,110,35,39,337,491,7]

private def cps : List ℕ := [0,11338,21295,30849,40145,49268,58237,67121,75885,84567,93247,101798,110300,118777,127183,135541,143919,152234,160496,168725,176896,185078,193250,201366,209504,217574,225635,233719,241711,249693,257655,265670,273603]

private def allEps : List ℕ :=
  ((List.range 1000).zip ks).map (fun p => p.2 * (p.1 + 1) + 1)

private def qsOf (i : ℕ) : List ℕ :=
  msort id 12 (allEps.filter (fun q => 120450 * i ≤ q && q < 120450 * (i + 1)))

private def prQs : List (ℕ × ℕ) :=
  msort Prod.fst 12 ((((List.range 1000).zip ks).filter (fun p => p.1 + 1 < p.2)).map (fun p => (p.2 + 1, p.1 + 1)))

private def chunkOk (i : ℕ) : Bool :=
  wheelSweep (120450 * i) (cps.getD i 0) 4015 (qsOf i) ==
    some (cps.getD (i + 1) 0, [])

private theorem ks_len : ks.length = 1000 := by decide +kernel
private theorem ks_pos : ks.all (· > 0) = true := by decide +kernel
private theorem allEps_lt : allEps.all (· < 3854400) = true := by decide +kernel
private theorem pr_ok : sweepPr 0 0 4110 prQs = some [] := by decide +kernel

private theorem ck0 : chunkOk 0 = true ∧ chunkOk 1 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck1 : chunkOk 2 = true ∧ chunkOk 3 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck2 : chunkOk 4 = true ∧ chunkOk 5 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck3 : chunkOk 6 = true ∧ chunkOk 7 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck4 : chunkOk 8 = true ∧ chunkOk 9 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck5 : chunkOk 10 = true ∧ chunkOk 11 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck6 : chunkOk 12 = true ∧ chunkOk 13 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck7 : chunkOk 14 = true ∧ chunkOk 15 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck8 : chunkOk 16 = true ∧ chunkOk 17 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck9 : chunkOk 18 = true ∧ chunkOk 19 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck10 : chunkOk 20 = true ∧ chunkOk 21 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck11 : chunkOk 22 = true ∧ chunkOk 23 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck12 : chunkOk 24 = true ∧ chunkOk 25 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck13 : chunkOk 26 = true ∧ chunkOk 27 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck14 : chunkOk 28 = true ∧ chunkOk 29 = true := ⟨by decide +kernel, by decide +kernel⟩
private theorem ck15 : chunkOk 30 = true ∧ chunkOk 31 = true := ⟨by decide +kernel, by decide +kernel⟩

private theorem allChunks (i : ℕ) (hi : i < 32) : chunkOk i = true := by
  interval_cases i
  exacts [ck0.1, ck0.2, ck1.1, ck1.2, ck2.1, ck2.2, ck3.1, ck3.2, ck4.1, ck4.2, ck5.1, ck5.2, ck6.1, ck6.2, ck7.1, ck7.2, ck8.1, ck8.2, ck9.1, ck9.2, ck10.1, ck10.2, ck11.1, ck11.2, ck12.1, ck12.2, ck13.1, ck13.2, ck14.1, ck14.2, ck15.1, ck15.2]

private theorem cp_eq (m : ℕ) (hm : m ≤ 32) :
    Nat.primeCounting' (120450 * m) = cps.getD m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hok := beq_iff_eq.mp (allChunks m (by omega))
    obtain ⟨hce, _⟩ := wheelSweep_sound (ih (by omega)) (by omega) (by omega) hok
    rwa [show 120450 * m + 30 * 4015 = 120450 * (m + 1) by omega] at hce

private theorem ep_sq {q : ℕ} (hq : q ∈ allEps) : IsSquare (Nat.primeCounting' q) := by
  have hlt : q < 3854400 := of_decide_eq_true (List.all_eq_true.mp allEps_lt q hq)
  let i := q / 120450
  have hi : i < 32 := by omega
  have hok := beq_iff_eq.mp (allChunks i hi)
  obtain ⟨_, hall⟩ := wheelSweep_sound (cp_eq i (by omega)) (by omega) (by omega) hok
  have hmem : q ∈ qsOf i := mem_msort (List.mem_filter.mpr ⟨hq, by simp [i]; omega⟩)
  rcases hall q hmem with hnil | hsq
  · simp at hnil
  · exact hsq

theorem OMA.solution : OMA.R_oeis_a237612_R1.H1 := by
  intro n hn hmax
  have hi : n - 1 < ks.length := by rw [ks_len]; omega
  let k := ks[n - 1]
  have hk_mem : k ∈ ks := List.getElem_mem hi
  have hk_pos : 0 < k := of_decide_eq_true (List.all_eq_true.mp ks_pos k hk_mem)
  have hzip : (n - 1, k) ∈ (List.range 1000).zip ks := by
    refine List.mem_iff_getElem.mpr ⟨n - 1, by simp [ks_len]; omega, ?_⟩
    simp [k]
  have hk_pr : k < pr n := by
    by_cases hkn : k ≤ n
    · have := Nat.add_two_le_nth_prime (n - 1)
      unfold pr; omega
    · have hmem : (k + 1, n) ∈ prQs := by
        apply mem_msort
        refine List.mem_map.mpr ⟨(n - 1, k), List.mem_filter.mpr ⟨hzip, by simp; omega⟩, ?_⟩
        simp [Nat.sub_add_cancel hn]
      rcases sweepPr_sound (x := 0) (c := 0) rfl (by omega) pr_ok (k + 1, n) hmem with hnil | hlt
      · simp at hnil
      · exact lt_pr_of_primeCounting'_lt hn hlt
  have hep : k * n + 1 ∈ allEps :=
    List.mem_map.mpr ⟨(n - 1, k), hzip, by simp [Nat.sub_add_cancel hn]⟩
  exact ⟨k, hk_pos, hk_pr, ep_sq hep⟩
