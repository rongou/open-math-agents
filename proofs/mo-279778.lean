import OMAStatements.S_mo_279778

namespace OMA.S_mo_279778.Proof

open OMA.S_mo_279778

/-! ## Section 1: Constructive bijection between AdmissibleCycleIdeal and KupischSeries -/

private theorem acc_of_exists_true (p : Nat → Bool) {N : Nat} (hN : p N = true) :
    ∀ k, k ≤ N → Acc (fun b a => b = a + 1 ∧ p a = false) k := by
  intro k hk
  induction d : N - k generalizing k with
  | zero =>
    have hEq : k = N := by omega
    subst hEq
    refine Acc.intro k (fun b hb => ?_)
    rw [hN] at hb
    exact False.elim (Bool.noConfusion hb.2)
  | succ d ih =>
    refine Acc.intro k (fun b hb => ?_)
    have hbEq : b = k + 1 := hb.1
    subst hbEq
    exact ih (k + 1) (by omega) (by omega)

private def findTrueAcc (p : Nat → Bool) :
    (k : Nat) → Acc (fun b a => b = a + 1 ∧ p a = false) k →
    { m : Nat // k ≤ m ∧ p m = true ∧ ∀ j, k ≤ j → j < m → p j = false } :=
  fun k hAcc =>
    @Acc.rec Nat (fun b a => b = a + 1 ∧ p a = false)
      (fun x _ => { m : Nat // x ≤ m ∧ p m = true ∧ ∀ j, x ≤ j → j < m → p j = false })
      (fun x _ ih =>
        match hpx : p x with
        | true => ⟨x, Nat.le_refl x, hpx, fun _ hj1 hj2 => False.elim (Nat.not_lt_of_ge hj1 hj2)⟩
        | false =>
          let res := ih (x + 1) ⟨rfl, hpx⟩
          ⟨res.val, Nat.le_trans (Nat.le_succ x) res.property.1, res.property.2.1, fun j hj1 hj2 => by
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
            · exact hpx
            · exact res.property.2.2 j hgt hj2⟩)
      k hAcc

private theorem ideal_acc {n : Nat} (I : AdmissibleCycleIdeal n) (v : Fin n) :
    Acc (fun b a => b = a + 1 ∧ I.inIdeal v a = false) 0 := by
  obtain ⟨N, hN⟩ := I.nilpotent
  exact acc_of_exists_true (I.inIdeal v) (hN v N (Nat.le_refl N)) 0 (Nat.zero_le N)

private def minLen {n : Nat} (I : AdmissibleCycleIdeal n) (v : Fin n) : Nat :=
  (findTrueAcc (I.inIdeal v) 0 (ideal_acc I v)).val

private theorem minLen_true {n : Nat} (I : AdmissibleCycleIdeal n) (v : Fin n) :
    I.inIdeal v (minLen I v) = true :=
  (findTrueAcc (I.inIdeal v) 0 (ideal_acc I v)).property.2.1

private theorem minLen_lt_false {n : Nat} (I : AdmissibleCycleIdeal n) (v : Fin n)
    {j : Nat} (hj : j < minLen I v) : I.inIdeal v j = false :=
  (findTrueAcc (I.inIdeal v) 0 (ideal_acc I v)).property.2.2 j (Nat.zero_le j) hj

private theorem ideal_closed_right_le {n : Nat} (I : AdmissibleCycleIdeal n) (v : Fin n)
    {a b : Nat} (ha : I.inIdeal v a = true) (hab : a ≤ b) : I.inIdeal v b = true := by
  induction hab with
  | refl => exact ha
  | step _ ih => exact I.closed_right v _ ih

private def idealToKupisch {n : Nat} (I : AdmissibleCycleIdeal n) : KupischSeries n where
  val := minLen I
  ge_two := fun v => I.admissible_len v (minLen I v) (minLen_true I v)
  step_le := fun v => by
    have hnext : I.inIdeal v (minLen I (nextVert n v) + 1) = true :=
      I.closed_left v (minLen I (nextVert n v)) (minLen_true I (nextVert n v))
    rcases Decidable.em (minLen I v ≤ minLen I (nextVert n v) + 1) with hle | hle
    · exact hle
    · have hlt : minLen I (nextVert n v) + 1 < minLen I v := Nat.lt_of_not_le hle
      have hf := minLen_lt_false I v hlt
      rw [hnext] at hf
      exact False.elim (Bool.noConfusion hf)

private theorem idealMatches_idealToKupisch {n : Nat} (I : AdmissibleCycleIdeal n) :
    IdealMatchesKupisch I (idealToKupisch I) := by
  intro v l
  change I.inIdeal v l = decide (minLen I v ≤ l)
  rcases Decidable.em (minLen I v ≤ l) with hle | hle
  · rw [decide_eq_true hle]
    exact ideal_closed_right_le I v (minLen_true I v) hle
  · rw [decide_eq_false hle]
    exact minLen_lt_false I v (Nat.lt_of_not_le hle)

private theorem ideal_ext {n : Nat} {I1 I2 : AdmissibleCycleIdeal n}
    (h : ∀ v l, I1.inIdeal v l = I2.inIdeal v l) : I1 = I2 := by
  cases I1
  cases I2
  congr
  funext v l
  exact h v l

private theorem kupisch_ext {n : Nat} {c1 c2 : KupischSeries n}
    (h : ∀ v, c1.val v = c2.val v) : c1 = c2 := by
  cases c1
  cases c2
  congr
  funext v
  exact h v

private def cycleIdealEquiv (n : Nat) : AdmissibleCycleIdeal n ≃ KupischSeries n where
  toFun := idealToKupisch
  invFun := kupischToIdeal
  left_inv := fun I => by
    apply ideal_ext
    intro v l
    exact (idealMatches_idealToKupisch I v l).symm
  right_inv := fun c => by
    apply kupisch_ext
    intro v
    have h1 : c.val v ≤ minLen (kupischToIdeal c) v :=
      of_decide_eq_true (minLen_true (kupischToIdeal c) v)
    have h2 : minLen (kupischToIdeal c) v ≤ c.val v := by
      rcases Decidable.em (minLen (kupischToIdeal c) v ≤ c.val v) with hle | hle
      · exact hle
      · have hlt : c.val v < minLen (kupischToIdeal c) v := Nat.lt_of_not_le hle
        have hf := minLen_lt_false (kupischToIdeal c) v hlt
        have ht : (kupischToIdeal c).inIdeal v (c.val v) = true :=
          decide_eq_true (Nat.le_refl _)
        rw [ht] at hf
        exact False.elim (Bool.noConfusion hf)
    exact Nat.le_antisymm h2 h1

private theorem part1 :
    ∀ (n : Nat) (_hn : 0 < n),
      ∃ e : AdmissibleCycleIdeal n ≃ KupischSeries n,
        (∀ c : KupischSeries n, e.symm c = kupischToIdeal c) ∧
        (∀ I : AdmissibleCycleIdeal n, IdealMatchesKupisch I (e I)) := by
  intro n _
  exact ⟨cycleIdealEquiv n, fun _ => rfl, idealMatches_idealToKupisch⟩

/-! ## Section 2: Finite Boolean counting helpers -/

private def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyBelow k p

private def countTrue : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => countTrue k p + if p k then 1 else 0

private theorem anyBelow_true_iff (m : Nat) (p : Nat → Bool) :
    anyBelow m p = true ↔ ∃ j, j < m ∧ p j = true := by
  induction m with
  | zero =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro ⟨j, hj, _⟩; exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hm | ⟨j, hj, hp⟩
      · exact ⟨m, Nat.lt_succ_self m, hm⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
    · intro ⟨j, hj, hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Or.inr ⟨j, hlt, hp⟩
      · exact Or.inl hp

private theorem anyBelow_false_iff (m : Nat) (p : Nat → Bool) :
    anyBelow m p = false ↔ ∀ j, j < m → p j = false := by
  constructor
  · intro h j hj
    cases hp : p j
    · rfl
    · have ht : anyBelow m p = true := (anyBelow_true_iff m p).mpr ⟨j, hj, hp⟩
      rw [h] at ht
      exact False.elim (Bool.noConfusion ht)
  · intro h
    cases ha : anyBelow m p
    · rfl
    · obtain ⟨j, hj, hp⟩ := (anyBelow_true_iff m p).mp ha
      rw [h j hj] at hp
      exact False.elim (Bool.noConfusion hp)

private theorem countTrue_congr (n : Nat) (p q : Nat → Bool) (h : ∀ i, i < n → p i = q i) :
    countTrue n p = countTrue n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countTrue]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem countTrue_le_of_imp (n : Nat) (p q : Nat → Bool)
    (h : ∀ i, i < n → p i = true → q i = true) :
    countTrue n p ≤ countTrue n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue]
    have ih' := ih (fun i hi hp => h i (Nat.lt_succ_of_lt hi) hp)
    cases hp : p n
    · simp; omega
    · have hq := h n (Nat.lt_succ_self n) hp
      rw [hq]; simp; omega

private theorem countTrue_eq_imp_eq (n : Nat) (p q : Nat → Bool)
    (himp : ∀ i, i < n → p i = true → q i = true)
    (heq : countTrue n p = countTrue n q) :
    ∀ i, i < n → p i = q i := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have hle := countTrue_le_of_imp n p q (fun i hi hp => himp i (Nat.lt_succ_of_lt hi) hp)
    simp only [countTrue] at heq
    have hlast : p n = q n := by
      cases hp : p n <;> cases hq : q n
      · rfl
      · rw [hp, hq] at heq; simp at heq; omega
      · have := himp n (Nat.lt_succ_self n) hp
        rw [this] at hq; exact False.elim (Bool.noConfusion hq)
      · rfl
    have heq' : countTrue n p = countTrue n q := by
      rw [hlast] at heq; omega
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih (fun j hj hp => himp j (Nat.lt_succ_of_lt hj) hp) heq' i hlt
    · exact hlast

private theorem countTrue_false (n : Nat) : countTrue n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countTrue, ih]

private theorem countTrue_true (n : Nat) : countTrue n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countTrue, ih]

private theorem countTrue_pos_of_true (n : Nat) (p : Nat → Bool) {i : Nat} (hi : i < n)
    (hp : p i = true) : 1 ≤ countTrue n p := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    simp only [countTrue]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · have := ih hlt; omega
    · rw [hp]; simp

private theorem countTrue_or_single_le (n : Nat) (p : Nat → Bool) (a : Nat) :
    countTrue n (fun r => (a == r) || p r) ≤ countTrue n p + 1 := by
  induction n with
  | zero => simp [countTrue]
  | succ n ih =>
    simp only [countTrue]
    rcases Decidable.em (a = n) with hna | hna
    · subst hna
      have hcongr : countTrue a (fun r => (a == r) || p r) = countTrue a p := by
        apply countTrue_congr
        intro i hi
        have hne : (a == i) = false := beq_false_of_ne (by omega)
        rw [hne]; rfl
      rw [hcongr]
      simp
    · have hne : (a == n) = false := beq_false_of_ne hna
      simp [hne]
      omega

private theorem countTrue_img_le (m n : Nat) (p : Nat → Bool) (f : Nat → Nat) :
    countTrue n (fun r => anyBelow m (fun j => p j && (f j == r))) ≤ countTrue m p := by
  induction m with
  | zero =>
    simp [anyBelow, countTrue_false, countTrue]
  | succ m ih =>
    simp only [countTrue]
    cases hpm : p m
    · have hcongr : countTrue n (fun r => anyBelow (m + 1) (fun j => p j && (f j == r))) =
          countTrue n (fun r => anyBelow m (fun j => p j && (f j == r))) := by
        apply countTrue_congr
        intro r _
        simp [anyBelow, hpm]
      rw [hcongr]
      simpa using ih
    · have hcongr : countTrue n (fun r => anyBelow (m + 1) (fun j => p j && (f j == r))) =
          countTrue n (fun r => (f m == r) || anyBelow m (fun j => p j && (f j == r))) := by
        apply countTrue_congr
        intro r _
        simp [anyBelow, hpm]
      rw [hcongr]
      have hstep := countTrue_or_single_le n
        (fun r => anyBelow m (fun j => p j && (f j == r))) (f m)
      simp
      omega

private theorem countTrue_erase (n : Nat) (p : Nat → Bool) {b : Nat} (hb : b < n)
    (hpb : p b = true) :
    countTrue n (fun j => p j && decide (j ≠ b)) + 1 = countTrue n p := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ n ih =>
    simp only [countTrue]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | rfl
    · have ih' := ih hlt
      have hne : decide (n ≠ b) = true := decide_eq_true (by omega)
      simp only [hne, Bool.and_true]
      omega
    · have hcongr : countTrue b (fun j => p j && decide (j ≠ b)) = countTrue b p := by
        apply countTrue_congr
        intro i hi
        have hne : decide (i ≠ b) = true := decide_eq_true (by omega)
        rw [hne, Bool.and_true]
      rw [hcongr]
      simp [hpb]

private theorem countTrue_add_compl (n : Nat) (p : Nat → Bool) :
    countTrue n p + countTrue n (fun i => !p i) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countTrue]
    rcases Decidable.em (p n = true) with hp | hp
    · simp [hp]; omega
    · have hpf : p n = false := by cases h : p n <;> simp_all
      simp [hpf]; omega

private theorem countTrue_eq_one_unique (n : Nat) (p : Nat → Bool)
    (h1 : countTrue n p = 1) {a b : Nat} (ha : a < n) (hb : b < n)
    (hpa : p a = true) (hpb : p b = true) : a = b := by
  rcases Decidable.em (a = b) with hab | hab
  · exact hab
  · have herase := countTrue_erase n p hb hpb
    have hpos : 1 ≤ countTrue n (fun j => p j && decide (j ≠ b)) := by
      apply countTrue_pos_of_true n (fun j => p j && decide (j ≠ b)) ha
      rw [hpa, decide_eq_true hab]; rfl
    omega

private theorem countTrue_pos_exists (n : Nat) (p : Nat → Bool) (h : 1 ≤ countTrue n p) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [countTrue] at h
  | succ n ih =>
    simp only [countTrue] at h
    cases hpn : p n
    · simp [hpn] at h
      obtain ⟨i, hi, hp⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨n, Nat.lt_succ_self n, hpn⟩

private theorem pigeonhole_surj_inj (n : Nat) (p : Nat → Bool) (f : Nat → Nat)
    (hsurj : ∀ r, r < n → p r = true → ∃ j, j < n ∧ p j = true ∧ f j = r)
    {a b : Nat} (ha : a < n) (hb : b < n) (hpa : p a = true) (hpb : p b = true)
    (hfab : f a = f b) : a = b := by
  rcases Decidable.em (a = b) with hab | hab
  · exact hab
  · let p' : Nat → Bool := fun j => p j && decide (j ≠ b)
    have hcov : ∀ r, r < n → p r = true →
        anyBelow n (fun j => p' j && (f j == r)) = true := by
      intro r hr hpr
      obtain ⟨j, hj, hpj, hfj⟩ := hsurj r hr hpr
      rw [anyBelow_true_iff]
      rcases Decidable.em (j = b) with hjb | hjb
      · subst hjb
        refine ⟨a, ha, ?_⟩
        simp only [p', hpa, decide_eq_true hab, Bool.and_true, hfab, hfj, beq_self_eq_true]
      · refine ⟨j, hj, ?_⟩
        simp only [p', hpj, decide_eq_true hjb, Bool.and_true, hfj, beq_self_eq_true]
    have h1 : countTrue n p ≤ countTrue n (fun r => anyBelow n (fun j => p' j && (f j == r))) :=
      countTrue_le_of_imp n p _ hcov
    have h2 : countTrue n (fun r => anyBelow n (fun j => p' j && (f j == r))) ≤ countTrue n p' :=
      countTrue_img_le n n p' f
    have h3 : countTrue n p' + 1 = countTrue n p := countTrue_erase n p hb hpb
    omega

/-! ## Section 3: Loop obstruction on C_1 and acyclic linear quiver A_n -/

private theorem cycle_path_build (n : Nat) (hn : 1 ≤ n) :
    ∀ k, k ≤ n →
      ∃ p : List (Fin n), p.length = k ∧
        IsValidPath (cycleQuiver n) ⟨0, hn⟩ ⟨k % n, Nat.mod_lt k hn⟩ p := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hlen, hp⟩ := ih (Nat.le_of_succ_le hk)
    have hkn : k < n := hk
    have hkmod : k % n = k := Nat.mod_eq_of_lt hkn
    have hstep : ∀ (u v w : Fin n) (q : List (Fin n)) (a : Fin n),
        IsValidPath (cycleQuiver n) u v q →
        (cycleQuiver n).src a = v → (cycleQuiver n).tgt a = w →
        IsValidPath (cycleQuiver n) u w (q ++ [a]) := by
      intro u v w q a hq hsrc htgt
      induction q generalizing u with
      | nil =>
        cases hq
        exact ⟨hsrc, by rw [htgt]; rfl⟩
      | cons b rest ihq =>
        exact ⟨hq.1, ihq _ hq.2⟩
    refine ⟨p ++ [⟨k, hkn⟩], by simp [hlen], ?_⟩
    apply hstep ⟨0, hn⟩ ⟨k % n, Nat.mod_lt k hn⟩ ⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩ p ⟨k, hkn⟩ hp
    · apply Fin.ext; simp [cycleQuiver, hkmod]
    · apply Fin.ext; simp [cycleQuiver, nextVert]

private theorem linear_path_end (n : Nat) :
    ∀ (u v : Fin n) (p : List (Fin (n - 1))),
      IsValidPath (linearQuiver n) u v p → v.val = u.val + p.length := by
  intro u v p
  induction p generalizing u with
  | nil =>
    intro h
    cases h
    simp
  | cons a rest ih =>
    intro h
    have hsrc : a.val = u.val := congrArg Fin.val h.1
    have hrest := ih ((linearQuiver n).tgt a) h.2
    simp only [linearQuiver] at hrest
    simp only [List.length_cons]
    omega

private theorem linearStep_mono {n : Nat} (c : LinearKupisch n) {a b : Nat} (hab : a ≤ b) :
    linearStep c a ≤ linearStep c b := by
  unfold linearStep
  rcases Decidable.em (a < n) with ha | ha
  · rcases Decidable.em (b < n) with hb | hb
    · rw [dif_pos ha, dif_pos hb]
      induction hab with
      | refl => exact Nat.le_refl _
      | @step m hm ih =>
        have hm_lt : m < n := Nat.lt_of_succ_lt hb
        have h1 := ih hm_lt
        have h2 := c.step_le m hb
        change a + c.val ⟨a, ha⟩ ≤ m + 1 + c.val ⟨m + 1, hb⟩
        omega
    · rw [dif_pos ha, dif_neg hb]
      have := c.le_rem ⟨a, ha⟩
      dsimp only at this
      omega
  · have hb : ¬ b < n := fun h => ha (Nat.lt_of_le_of_lt hab h)
    rw [dif_neg ha, dif_neg hb]
    exact Nat.le_refl n

private theorem linearStep_le_n {n : Nat} (c : LinearKupisch n) (a : Nat) :
    linearStep c a ≤ n := by
  unfold linearStep
  rcases Decidable.em (a < n) with ha | ha
  · rw [dif_pos ha]
    have := c.le_rem ⟨a, ha⟩
    dsimp only at this
    omega
  · rw [dif_neg ha]
    exact Nat.le_refl n

private theorem linearSyzygy_le_n {n : Nat} (c : LinearKupisch n) {x : Nat} (hx : x < n) :
    ∀ m, linearSyzygySeq c x m ≤ n
  | 0 => Nat.le_of_lt hx
  | 1 => hx
  | m + 2 => linearStep_le_n c (linearSyzygySeq c x m)

private theorem linearSyzygy_mono {n : Nat} (c : LinearKupisch n) {x : Nat} (hx : x < n) :
    ∀ m, linearSyzygySeq c x m ≤ linearSyzygySeq c x (m + 1)
  | 0 => Nat.le_succ x
  | 1 => by
    change x + 1 ≤ linearStep c x
    unfold linearStep
    rw [dif_pos hx]
    have := c.pos ⟨x, hx⟩
    omega
  | m + 2 => linearStep_mono c (linearSyzygy_mono c hx m)

private theorem linear_glDim_le {n : Nat} (hn : 1 ≤ n) (c : LinearKupisch n) :
    linearGlDimLe c (n - 1) := by
  intro v
  let p : Nat → Bool := fun m => linearSyzygySeq c v.val m == linearSyzygySeq c v.val (m + 1)
  cases h : anyBelow (n + 1) p
  · have hall : ∀ m, m < n + 1 →
        linearSyzygySeq c v.val m < linearSyzygySeq c v.val (m + 1) := by
      intro m hm
      have hf : p m = false := (anyBelow_false_iff (n + 1) p).mp h m hm
      have hne : linearSyzygySeq c v.val m ≠ linearSyzygySeq c v.val (m + 1) :=
        ne_of_beq_false hf
      have hle := linearSyzygy_mono c v.isLt m
      omega
    have hgrow : ∀ m, m ≤ n + 1 → m ≤ linearSyzygySeq c v.val m := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hall m hm
        omega
    have hbig := hgrow (n + 1) (Nat.le_refl (n + 1))
    have hle := linearSyzygy_le_n c v.isLt (n + 1)
    omega
  · obtain ⟨m, hm, hpm⟩ := (anyBelow_true_iff (n + 1) p).mp h
    exact ⟨m, by omega, eq_of_beq hpm⟩

private theorem constKupisch_no_finite_gldim {n : Nat} (hn : 0 < n) (k : Nat) (hk : 2 ≤ k) :
    ¬ HasFiniteGlDim hn (constKupisch n k hk) := by
  have hstep : ∀ x, stepMap hn (constKupisch n k hk) x = x + k := fun _ => rfl
  have hpair : ∀ m,
      syzygySeq hn (constKupisch n k hk) 0 m < syzygySeq hn (constKupisch n k hk) 0 (m + 1) ∧
      syzygySeq hn (constKupisch n k hk) 0 (m + 1) < syzygySeq hn (constKupisch n k hk) 0 (m + 2) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [syzygySeq]
      · simp only [syzygySeq, hstep]; omega
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      simp only [syzygySeq, hstep]
      have := ih.1
      omega
  intro ⟨d, hd⟩
  obtain ⟨m, _, hm⟩ := hd ⟨0, hn⟩
  dsimp only at hm
  have hlt := (hpair m).1
  omega

private theorem loop_C1_no_finite_gldim (c : KupischSeries 1) :
    ¬ HasFiniteGlDim (by decide : 0 < 1) c := by
  have hstep : ∀ x, stepMap (by decide : 0 < 1) c x = x + c.val ⟨0, by decide⟩ := by
    intro x
    unfold stepMap
    congr 2
    apply Fin.ext
    exact Nat.mod_one x
  have hpair : ∀ m,
      syzygySeq (by decide : 0 < 1) c 0 m < syzygySeq (by decide : 0 < 1) c 0 (m + 1) ∧
      syzygySeq (by decide : 0 < 1) c 0 (m + 1) < syzygySeq (by decide : 0 < 1) c 0 (m + 2) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [syzygySeq]
      · simp only [syzygySeq, hstep]
        have := c.ge_two ⟨0, by decide⟩
        omega
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      simp only [syzygySeq, hstep]
      have := ih.1
      omega
  intro ⟨d, hd⟩
  obtain ⟨m, _, hm⟩ := hd ⟨0, by decide⟩
  dsimp only at hm
  have hlt := (hpair m).1
  omega

private theorem part2 :
    HasLoop (cycleQuiver 1) ∧
    (∀ n, 2 ≤ n → ¬ HasLoop (cycleQuiver n)) ∧
    (∀ n, 1 ≤ n → ¬ IsAcyclic (cycleQuiver n)) ∧
    (∀ c : KupischSeries 1, ¬ HasFiniteGlDim (by decide : 0 < 1) c) ∧
    (∀ n, 1 ≤ n → IsAcyclic (linearQuiver n)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n) (c : LinearKupisch n), linearGlDimLe c (n - 1)) := by
  refine ⟨?_, ?_, ?_, loop_C1_no_finite_gldim, ?_, fun _ hn c => linear_glDim_le hn c⟩
  · exact ⟨⟨0, by decide⟩, by apply Fin.ext; simp [cycleQuiver, nextVert]⟩
  · intro n hn ⟨a, ha⟩
    have ha_lt : a.val < n := a.isLt
    have hval : a.val = (a.val + 1) % n := congrArg Fin.val ha
    rcases Decidable.em (a.val + 1 < n) with hlast | hlast
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have haEq : a.val + 1 = n := by omega
      rw [haEq, Nat.mod_self] at hval; omega
  · intro n hn hacyc
    obtain ⟨p, hlen, hp⟩ := cycle_path_build n hn n (Nat.le_refl n)
    have hne : p ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    have hmod : (⟨n % n, Nat.mod_lt n hn⟩ : Fin (cycleQuiver n).numVerts) = ⟨0, hn⟩ :=
      Fin.ext (Nat.mod_self n)
    rw [hmod] at hp
    exact hacyc ⟨0, hn⟩ p hne hp
  · intro n _ v p hne hp
    have hend := linear_path_end n v v p hp
    cases p with
    | nil => exact hne rfl
    | cons _ rest =>
      have h1 : v.val = v.val + (rest.length + 1) := hend
      omega

/-! ## Section 4: Core stepMap / iterG / imgCard theory and Part 3 -/

private theorem stepMap_add_n {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) :
    stepMap hn c (x + n) = stepMap hn c x + n := by
  unfold stepMap
  have hmod : (x + n) % n = x % n := Nat.add_mod_right x n
  have hfin : (⟨(x + n) % n, Nat.mod_lt (x + n) hn⟩ : Fin n) = ⟨x % n, Nat.mod_lt x hn⟩ :=
    Fin.ext hmod
  rw [hfin]
  omega

private theorem stepMap_add_mul_n {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x q : Nat) :
    stepMap hn c (x + q * n) = stepMap hn c x + q * n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : x + (q + 1) * n = (x + q * n) + n := by
      rw [Nat.succ_mul]; omega
    rw [h1, stepMap_add_n, ih, Nat.succ_mul]
    omega

private theorem stepMap_ge {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) :
    x + 2 ≤ stepMap hn c x := by
  unfold stepMap
  have := c.ge_two ⟨x % n, Nat.mod_lt x hn⟩
  omega

private theorem stepMap_succ_le {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) :
    stepMap hn c x ≤ stepMap hn c (x + 1) := by
  unfold stepMap
  have hnext : nextVert n ⟨x % n, Nat.mod_lt x hn⟩ = ⟨(x + 1) % n, Nat.mod_lt (x + 1) hn⟩ := by
    apply Fin.ext
    simp only [nextVert]
    rw [Nat.mod_add_mod]
  have hstep := c.step_le ⟨x % n, Nat.mod_lt x hn⟩
  rw [hnext] at hstep
  omega

private theorem stepMap_mono {n : Nat} (hn : 0 < n) (c : KupischSeries n) {x y : Nat}
    (hxy : x ≤ y) : stepMap hn c x ≤ stepMap hn c y := by
  induction hxy with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (stepMap_succ_le hn c _)

private theorem iterG_add_n {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k x : Nat) :
    iterG hn c k (x + n) = iterG hn c k x + n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterG, ih, stepMap_add_n]

private theorem iterG_add_mul_n {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k x q : Nat) :
    iterG hn c k (x + q * n) = iterG hn c k x + q * n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterG, ih, stepMap_add_mul_n]

private theorem iterG_mono {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Nat)
    {x y : Nat} (hxy : x ≤ y) : iterG hn c k x ≤ iterG hn c k y := by
  induction k with
  | zero => exact hxy
  | succ k ih => exact stepMap_mono hn c ih

private theorem iterG_add {n : Nat} (hn : 0 < n) (c : KupischSeries n) (a b x : Nat) :
    iterG hn c (a + b) x = iterG hn c a (iterG hn c b x) := by
  induction a with
  | zero => simp [iterG]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [iterG, ih]

private theorem iterG_succ_right {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k x : Nat) :
    iterG hn c (k + 1) x = iterG hn c k (stepMap hn c x) := by
  have h := iterG_add hn c k 1 x
  simpa [iterG] using h

private theorem iterG_mod_eq {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k x : Nat) :
    iterG hn c k x % n = iterG hn c k (x % n) % n := by
  have hdiv : x = x % n + (x / n) * n := by
    have := Nat.div_add_mod x n
    rw [Nat.mul_comm] at this
    omega
  have h1 : iterG hn c k x = iterG hn c k (x % n) + (x / n) * n := by
    rw [← iterG_add_mul_n, ← hdiv]
  rw [h1, Nat.add_mul_mod_self_right]

private theorem nat_even_or_odd (m : Nat) : (∃ k, m = 2 * k) ∨ (∃ k, m = 2 * k + 1) := by
  rcases Decidable.em (m % 2 = 0) with h | h
  · exact Or.inl ⟨m / 2, by omega⟩
  · exact Or.inr ⟨m / 2, by omega⟩

private theorem syzygySeq_even {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x k : Nat) :
    syzygySeq hn c x (2 * k) = iterG hn c k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h]
    simp only [syzygySeq, iterG, ih]

private theorem syzygySeq_odd {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x k : Nat) :
    syzygySeq hn c x (2 * k + 1) = iterG hn c k (x + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h]
    simp only [syzygySeq, iterG, ih]

private theorem syzygySeq_mono {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) :
    ∀ m, syzygySeq hn c x m ≤ syzygySeq hn c x (m + 1)
  | 0 => Nat.le_succ x
  | 1 => by
    simp only [syzygySeq]
    have := stepMap_ge hn c x
    omega
  | m + 2 => stepMap_mono hn c (syzygySeq_mono hn c x m)

private def inImg {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k r : Nat) : Bool :=
  anyBelow n (fun i => iterG hn c k i % n == r)

private def imgCard {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Nat) : Nat :=
  countTrue n (inImg hn c k)

private theorem inImg_true_iff {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k r : Nat) :
    inImg hn c k r = true ↔ ∃ i, i < n ∧ iterG hn c k i % n = r := by
  unfold inImg
  rw [anyBelow_true_iff]
  constructor
  · intro ⟨i, hi, heq⟩; exact ⟨i, hi, eq_of_beq heq⟩
  · intro ⟨i, hi, heq⟩; exact ⟨i, hi, beq_iff_eq.mpr heq⟩

private theorem inImg_of_any {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k x : Nat) :
    inImg hn c k (iterG hn c k x % n) = true := by
  rw [inImg_true_iff]
  exact ⟨x % n, Nat.mod_lt x hn, (iterG_mod_eq hn c k x).symm⟩

private theorem inImg_mono {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k r : Nat) :
    inImg hn c (k + 1) r = true → inImg hn c k r = true := by
  rw [inImg_true_iff, inImg_true_iff]
  intro ⟨i, _, hi⟩
  rw [iterG_succ_right] at hi
  refine ⟨stepMap hn c i % n, Nat.mod_lt _ hn, ?_⟩
  rw [← iterG_mod_eq hn c k (stepMap hn c i), hi]

private theorem imgCard_antitone {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Nat) :
    imgCard hn c (k + 1) ≤ imgCard hn c k :=
  countTrue_le_of_imp n _ _ (fun r _ hr => inImg_mono hn c k r hr)

private theorem imgCard_zero {n : Nat} (hn : 0 < n) (c : KupischSeries n) :
    imgCard hn c 0 = n := by
  unfold imgCard
  have hcongr : countTrue n (inImg hn c 0) = countTrue n (fun _ => true) := by
    apply countTrue_congr
    intro i hi
    rw [inImg_true_iff]
    exact ⟨i, hi, Nat.mod_eq_of_lt hi⟩
  rw [hcongr, countTrue_true]

private theorem imgCard_pos {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Nat) :
    1 ≤ imgCard hn c k :=
  countTrue_pos_of_true n (inImg hn c k) (Nat.mod_lt _ hn) (inImg_of_any hn c k 0)

private theorem exists_stab_index {n : Nat} (hn : 0 < n) (c : KupischSeries n) :
    ∃ r, r + imgCard hn c r ≤ n ∧ imgCard hn c (r + 1) = imgCard hn c r := by
  suffices h : ∀ k, k ≤ n →
      (∃ r, r ≤ k ∧ r + imgCard hn c r ≤ n ∧ imgCard hn c (r + 1) = imgCard hn c r) ∨
      k + imgCard hn c k ≤ n by
    rcases h n (Nat.le_refl n) with ⟨r, _, h1, h2⟩ | hle
    · exact ⟨r, h1, h2⟩
    · have hpos := imgCard_pos hn c n
      omega
  intro k
  induction k with
  | zero =>
    intro _
    exact Or.inr (by rw [imgCard_zero]; omega)
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨r, hrk, h1, h2⟩ | hle
    · exact Or.inl ⟨r, Nat.le_succ_of_le hrk, h1, h2⟩
    · have hanti := imgCard_antitone hn c k
      rcases Decidable.em (imgCard hn c (k + 1) = imgCard hn c k) with heq | heq
      · exact Or.inl ⟨k, Nat.le_succ k, hle, heq⟩
      · exact Or.inr (by omega)

private theorem stab_surj_on_img {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r) :
    ∀ y, y < n → inImg hn c r y = true →
      ∃ j, j < n ∧ inImg hn c r j = true ∧ stepMap hn c j % n = y := by
  have heq : ∀ y, y < n → inImg hn c (r + 1) y = inImg hn c r y :=
    countTrue_eq_imp_eq n _ _ (fun y _ hy => inImg_mono hn c r y hy) hstab
  intro y hy hiy
  have hy1 : inImg hn c (r + 1) y = true := by rw [heq y hy]; exact hiy
  obtain ⟨i, _, hi⟩ := (inImg_true_iff hn c (r + 1) y).mp hy1
  refine ⟨iterG hn c r i % n, Nat.mod_lt _ hn, inImg_of_any hn c r i, ?_⟩
  have h1 : stepMap hn c (iterG hn c r i % n) % n = stepMap hn c (iterG hn c r i) % n := by
    simpa [iterG] using (iterG_mod_eq hn c 1 (iterG hn c r i)).symm
  rw [h1]
  exact hi

private theorem stab_gBar_inj {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r)
    {a b : Nat} (ha : a < n) (hb : b < n)
    (hia : inImg hn c r a = true) (hib : inImg hn c r b = true)
    (heq : stepMap hn c a % n = stepMap hn c b % n) : a = b :=
  pigeonhole_surj_inj n (inImg hn c r) (fun j => stepMap hn c j % n)
    (stab_surj_on_img hn c hstab) ha hb hia hib heq

private theorem stab_stepMap_inj_on_img {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r)
    {x y : Nat} (hx : inImg hn c r (x % n) = true) (hy : inImg hn c r (y % n) = true)
    (hxy : stepMap hn c x = stepMap hn c y) : x = y := by
  have hmod_eq : stepMap hn c (x % n) % n = stepMap hn c (y % n) % n := by
    have hx1 : stepMap hn c x % n = stepMap hn c (x % n) % n := by
      simpa [iterG] using iterG_mod_eq hn c 1 x
    have hy1 : stepMap hn c y % n = stepMap hn c (y % n) % n := by
      simpa [iterG] using iterG_mod_eq hn c 1 y
    rw [← hx1, ← hy1, hxy]
  have hxm : x % n = y % n :=
    stab_gBar_inj hn c hstab (Nat.mod_lt x hn) (Nat.mod_lt y hn) hx hy hmod_eq
  have hxdiv : x = x % n + (x / n) * n := by
    have := Nat.div_add_mod x n; rw [Nat.mul_comm] at this; omega
  have hydiv : y = y % n + (y / n) * n := by
    have := Nat.div_add_mod y n; rw [Nat.mul_comm] at this; omega
  rw [hxdiv, hydiv, stepMap_add_mul_n, stepMap_add_mul_n, hxm] at hxy
  have hq : x / n = y / n := by
    have hmul : (x / n) * n = (y / n) * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn hmul
  rw [hxdiv, hydiv, hxm, hq]

private theorem stab_stepMap_strict_on_img {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r)
    {x y : Nat} (hx : inImg hn c r (x % n) = true) (hy : inImg hn c r (y % n) = true)
    (hlt : x < y) : stepMap hn c x < stepMap hn c y := by
  have hle := stepMap_mono hn c (Nat.le_of_lt hlt)
  rcases Decidable.em (stepMap hn c x = stepMap hn c y) with heq | heq
  · have := stab_stepMap_inj_on_img hn c hstab hx hy heq
    omega
  · omega

private theorem inImg_iterG_ge {n : Nat} (hn : 0 < n) (c : KupischSeries n)
    {r k : Nat} (hrk : r ≤ k) (x : Nat) :
    inImg hn c r (iterG hn c k x % n) = true := by
  have hsub : k = r + (k - r) := by omega
  rw [hsub, iterG_add]
  exact inImg_of_any hn c r _

private theorem stab_iterG_inj_on_img {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r) (t : Nat) :
    ∀ {x y : Nat}, inImg hn c r (x % n) = true → inImg hn c r (y % n) = true →
      iterG hn c t x = iterG hn c t y → x = y := by
  induction t with
  | zero => intro _ _ _ _ h; exact h
  | succ t ih =>
    intro x y hx hy heq
    simp only [iterG_succ_right] at heq
    have hgx : inImg hn c r (stepMap hn c x % n) = true := by
      have : inImg hn c (r + 1) (stepMap hn c x % n) = true := by
        obtain ⟨i, _, hi⟩ := (inImg_true_iff hn c r (x % n)).mp hx
        rw [inImg_true_iff]
        refine ⟨i, ‹i < n›, ?_⟩
        simp only [iterG]
        have h1 : stepMap hn c (iterG hn c r i) % n = stepMap hn c (iterG hn c r i % n) % n := by
          simpa [iterG] using iterG_mod_eq hn c 1 (iterG hn c r i)
        have h2 : stepMap hn c x % n = stepMap hn c (x % n) % n := by
          simpa [iterG] using iterG_mod_eq hn c 1 x
        rw [h1, hi, ← h2]
      exact inImg_mono hn c r _ this
    have hgy : inImg hn c r (stepMap hn c y % n) = true := by
      have : inImg hn c (r + 1) (stepMap hn c y % n) = true := by
        obtain ⟨i, _, hi⟩ := (inImg_true_iff hn c r (y % n)).mp hy
        rw [inImg_true_iff]
        refine ⟨i, ‹i < n›, ?_⟩
        simp only [iterG]
        have h1 : stepMap hn c (iterG hn c r i) % n = stepMap hn c (iterG hn c r i % n) % n := by
          simpa [iterG] using iterG_mod_eq hn c 1 (iterG hn c r i)
        have h2 : stepMap hn c y % n = stepMap hn c (y % n) % n := by
          simpa [iterG] using iterG_mod_eq hn c 1 y
        rw [h1, hi, ← h2]
      exact inImg_mono hn c r _ this
    have hstep := ih hgx hgy heq
    exact stab_stepMap_inj_on_img hn c hstab hx hy hstep

private theorem stab_iterG_strict_on_img {n : Nat} (hn : 0 < n) (c : KupischSeries n) {r : Nat}
    (hstab : imgCard hn c (r + 1) = imgCard hn c r) (t : Nat)
    {x y : Nat} (hx : inImg hn c r (x % n) = true) (hy : inImg hn c r (y % n) = true)
    (hlt : x < y) : iterG hn c t x < iterG hn c t y := by
  have hle := iterG_mono hn c t (Nat.le_of_lt hlt)
  rcases Decidable.em (iterG hn c t x = iterG hn c t y) with heq | heq
  · have := stab_iterG_inj_on_img hn c hstab t hx hy heq
    omega
  · omega

private theorem syzygySeq_eq_add_two {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x m : Nat)
    (h : syzygySeq hn c x m = syzygySeq hn c x (m + 1)) :
    syzygySeq hn c x (m + 2) = syzygySeq hn c x (m + 3) := by
  simp only [syzygySeq]
  exact congrArg (stepMap hn c) h

private theorem syzygySeq_eq_add_even {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x m t : Nat)
    (h : syzygySeq hn c x m = syzygySeq hn c x (m + 1)) :
    syzygySeq hn c x (m + 2 * t) = syzygySeq hn c x (m + 2 * t + 1) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 : m + 2 * (t + 1) = (m + 2 * t) + 2 := by omega
    rw [h1]
    exact syzygySeq_eq_add_two hn c x (m + 2 * t) ih

/-- Pullback lemma: under HasFiniteGlDim, at the stabilization index r,
    whenever g^r(x) < g^r(x + 1), we MUST have g^r(x + 1) = g^{r + 1}(x). -/
private theorem pullback_at_stab {n : Nat} (hn : 0 < n) (c : KupischSeries n)
    (hfin : HasFiniteGlDim hn c) {r : Nat} (hstab : imgCard hn c (r + 1) = imgCard hn c r)
    (x : Nat) (hlt : iterG hn c r x < iterG hn c r (x + 1)) :
    iterG hn c r (x + 1) = iterG hn c (r + 1) x := by
  obtain ⟨d, hd⟩ := hfin
  obtain ⟨m, _, hm⟩ := hd ⟨x % n, Nat.mod_lt x hn⟩
  -- Shift equality from x % n to x
  have hmx : syzygySeq hn c x m = syzygySeq hn c x (m + 1) := by
    have hdiv : x = x % n + (x / n) * n := by
      have := Nat.div_add_mod x n; rw [Nat.mul_comm] at this; omega
    have hshift : ∀ k, syzygySeq hn c (x % n + (x / n) * n) k =
        syzygySeq hn c (x % n) k + (x / n) * n := by
      intro k
      rcases nat_even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [syzygySeq_even, syzygySeq_even, iterG_add_mul_n]
      · rw [syzygySeq_odd, syzygySeq_odd]
        have hadd : x % n + (x / n) * n + 1 = (x % n + 1) + (x / n) * n := by omega
        rw [hadd, iterG_add_mul_n]
    rw [hdiv, hshift m, hshift (m + 1), hm]
  -- Push m past 2 * r by adding 2 * r
  have hm' := syzygySeq_eq_add_even hn c x m r hmx
  rcases nat_even_or_odd (m + 2 * r) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even index 2 * k >= 2 * r: impossible since g^k(x) < g^k(x+1)
    have hrk : r ≤ k := by omega
    rw [hk, syzygySeq_even, syzygySeq_odd] at hm'
    have hsub : k = (k - r) + r := by omega
    rw [hsub, iterG_add, iterG_add] at hm'
    have hstrict := stab_iterG_strict_on_img hn c hstab (k - r)
      (inImg_of_any hn c r x) (inImg_of_any hn c r (x + 1)) hlt
    omega
  · -- Odd index 2 * k + 1 >= 2 * r: gives g^k(x+1) = g^{k+1}(x), pull back to r!
    have hrk : r ≤ k := by omega
    have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hk, hsucc, syzygySeq_odd, syzygySeq_even] at hm'
    have hsub1 : k = (k - r) + r := by omega
    have hsub2 : (k - r) + r + 1 = (k - r) + (r + 1) := by omega
    rw [hsub1, iterG_add, hsub2, iterG_add] at hm'
    exact stab_iterG_inj_on_img hn c hstab (k - r)
      (inImg_of_any hn c r (x + 1)) (inImg_iterG_ge hn c (Nat.le_succ r) x) hm'

private theorem glDimLe_two_mul_stab {n : Nat} (hn : 0 < n) (c : KupischSeries n)
    (hfin : HasFiniteGlDim hn c) {r : Nat} (hstab : imgCard hn c (r + 1) = imgCard hn c r) :
    glDimLe hn c (2 * r) := by
  intro v
  rcases Decidable.em (iterG hn c r v.val = iterG hn c r (v.val + 1)) with heq | heq
  · refine ⟨2 * r, by omega, ?_⟩
    rw [syzygySeq_even, syzygySeq_odd]
    exact heq
  · have hle : iterG hn c r v.val ≤ iterG hn c r (v.val + 1) := iterG_mono hn c r (by omega)
    have hlt : iterG hn c r v.val < iterG hn c r (v.val + 1) := by omega
    have hpull := pullback_at_stab hn c hfin hstab v.val hlt
    refine ⟨2 * r + 1, Nat.le_refl _, ?_⟩
    have h2 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    rw [h2, syzygySeq_odd, syzygySeq_even]
    exact hpull

private theorem exists_jump_below {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Nat) :
    ∃ x, x < n ∧ iterG hn c k x < iterG hn c k (x + 1) := by
  let p : Nat → Bool := fun x => decide (iterG hn c k x < iterG hn c k (x + 1))
  cases h : anyBelow n p
  · have hall : ∀ x, x < n → iterG hn c k x = iterG hn c k (x + 1) := by
      intro x hx
      have hf := (anyBelow_false_iff n p).mp h x hx
      have hnot : ¬ (iterG hn c k x < iterG hn c k (x + 1)) := of_decide_eq_false hf
      have hle := iterG_mono hn c k (by omega : x ≤ x + 1)
      omega
    have hconst : ∀ m, m ≤ n → iterG hn c k m = iterG hn c k 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [← hall m hm, ih (Nat.le_of_succ_le hm)]
    have hn_eq := hconst n (Nat.le_refl n)
    have hn_add : iterG hn c k n = iterG hn c k 0 + n := by
      simpa using iterG_add_n hn c k 0
    omega
  · obtain ⟨x, hx, hpx⟩ := (anyBelow_true_iff n p).mp h
    exact ⟨x, hx, of_decide_eq_true hpx⟩

private theorem kupisch_walk_bound {n : Nat} (hn : 0 < n) (c : KupischSeries n) (v0 : Fin n) :
    ∀ d, c.val ⟨(v0.val + d) % n, Nat.mod_lt _ hn⟩ ≤ c.val v0 + (n - 1) := by
  -- Actually walk backwards: c(v) <= c(v+1) + 1 gives c(x) <= c((x + t) % n) + t!
  intro d
  have hwalk : ∀ t (x : Nat),
      c.val ⟨x % n, Nat.mod_lt x hn⟩ ≤ c.val ⟨(x + t) % n, Nat.mod_lt _ hn⟩ + t := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      have h1 := c.step_le ⟨x % n, Nat.mod_lt x hn⟩
      have hnext : nextVert n ⟨x % n, Nat.mod_lt x hn⟩ =
          ⟨(x + 1) % n, Nat.mod_lt (x + 1) hn⟩ := by
        apply Fin.ext; simp [nextVert, Nat.mod_add_mod]
      rw [hnext] at h1
      have h2 := ih (x + 1)
      have hadd : x + 1 + t = x + (t + 1) := by omega
      rw [hadd] at h2
      omega
  -- Choose t = (n - d % n) % n <= n - 1 so ((v0 + d) + t) % n = v0
  let t := (n - d % n) % n
  have ht_le : t ≤ n - 1 := by
    have := Nat.mod_lt (n - d % n) hn
    omega
  have hsum : ((v0.val + d) % n + t) % n = v0.val := by
    dsimp only [t]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have hdiv : d = d % n + (d / n) * n := by
      have := Nat.div_add_mod d n; rw [Nat.mul_comm] at this; omega
    have hdm_lt : d % n < n := Nat.mod_lt d hn
    have h2 : v0.val + d + (n - d % n) = v0.val + (d / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v0.isLt]
  have hw := hwalk t ((v0.val + d) % n)
  have hfin0 : (⟨(v0.val + d) % n % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨(v0.val + d) % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hn))
  rw [hfin0] at hw
  have hfin : (⟨((v0.val + d) % n + t) % n, Nat.mod_lt _ hn⟩ : Fin n) = v0 :=
    Fin.ext hsum
  rw [hfin] at hw
  omega

private theorem part3 :
    ∀ (n : Nat) (hn : 2 ≤ n) (c : KupischSeries n),
      HasFiniteGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c →
        (∃ v : Fin n, c.val v ≤ n) ∧
        (∀ v : Fin n, c.val v ≤ 2 * n - 1) ∧
        glDimLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (2 * n - 2) := by
  intro n hn c hfin
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  obtain ⟨r, hr_bound, hstab⟩ := exists_stab_index hn0 c
  have hpos := imgCard_pos hn0 c r
  have hr_le : r ≤ n - 1 := by omega
  have hgldim_r := glDimLe_two_mul_stab hn0 c hfin hstab
  have hgldim : glDimLe hn0 c (2 * n - 2) := by
    intro v
    obtain ⟨m, hm, heq⟩ := hgldim_r v
    exact ⟨m, by omega, heq⟩
  obtain ⟨x, _, hlt⟩ := exists_jump_below hn0 c r
  have hpull := pullback_at_stab hn0 c hfin hstab x hlt
  have hle_n : iterG hn0 c r (x + 1) ≤ iterG hn0 c r x + n := by
    have h1 : x + 1 ≤ x + n := by omega
    have h2 := iterG_mono hn0 c r h1
    rw [iterG_add_n] at h2
    exact h2
  have hv0 : c.val ⟨iterG hn0 c r x % n, Nat.mod_lt _ hn0⟩ ≤ n := by
    have hstep : iterG hn0 c (r + 1) x = iterG hn0 c r x + c.val ⟨iterG hn0 c r x % n, Nat.mod_lt _ hn0⟩ := rfl
    omega
  refine ⟨⟨⟨iterG hn0 c r x % n, Nat.mod_lt _ hn0⟩, hv0⟩, ?_, hgldim⟩
  intro v
  let v0 : Fin n := ⟨iterG hn0 c r x % n, Nat.mod_lt _ hn0⟩
  let d := (v.val + n - v0.val) % n
  have hvd : (v0.val + d) % n = v.val := by
    have h1 : (v0.val + (v.val + n - v0.val) % n) % n = (v0.val + (v.val + n - v0.val)) % n :=
      Nat.add_mod_mod _ _ _
    have h2 : v0.val + (v.val + n - v0.val) = v.val + n := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hwb := kupisch_walk_bound hn0 c v0 d
  have hfin_eq : (⟨(v0.val + d) % n, Nat.mod_lt _ hn0⟩ : Fin n) = v := Fin.ext hvd
  rw [hfin_eq] at hwb
  dsimp only [v0] at hwb
  omega

/-! ## Section 5: Part 4 — Extremal algebra existence and uniqueness up to cyclic rotation -/

private theorem extremal_step_zero {n : Nat} (hn : 2 ≤ n) (q : Nat) :
    stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) (q * n) =
      (q + 1) * n := by
  unfold stepMap extremalKupisch
  simp only [Nat.mul_mod_left, ↓reduceIte]
  rw [Nat.succ_mul]

private theorem extremal_step_pos {n : Nat} (hn : 2 ≤ n) (q j : Nat) (hj1 : 1 ≤ j) (hj2 : j < n) :
    stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) (q * n + j) =
      (q + 1) * n + (j + 1) := by
  unfold stepMap extremalKupisch
  have hmod : (q * n + j) % n = j := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj2]
  have hne : j ≠ 0 := by omega
  simp only [hmod, hne, ↓reduceIte]
  rw [Nat.succ_mul]
  omega

private theorem extremal_iterG_zero {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    iterG (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) k 0 = k * n := by
  induction k with
  | zero => simp [iterG]
  | succ k ih =>
    simp only [iterG, ih]
    exact extremal_step_zero hn k

private theorem extremal_iterG_pos {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    ∀ j, 1 ≤ j → j ≤ n →
      iterG (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) k j =
        k * n + if j + k ≤ n then j + k else n := by
  induction k with
  | zero =>
    intro j _ hj2
    simp [iterG, hj2]
  | succ k ih =>
    intro j hj1 hj2
    simp only [iterG, ih j hj1 hj2]
    rcases Decidable.em (j + k < n) with h1 | h1
    · have h1le : j + k ≤ n := by omega
      rw [if_pos h1le]
      have hstep := extremal_step_pos hn k (j + k) (by omega) h1
      rw [hstep]
      have h2le : j + (k + 1) ≤ n := by omega
      rw [if_pos h2le]
      omega
    · rcases Decidable.em (j + k = n) with h1eq | h1eq
      · rw [if_pos (by omega : j + k ≤ n), h1eq]
        have hmul : k * n + n = (k + 1) * n := by rw [Nat.succ_mul]
        rw [hmul, extremal_step_zero hn (k + 1)]
        rw [if_neg (by omega : ¬ j + (k + 1) ≤ n)]
        rw [Nat.succ_mul]
      · rw [if_neg (by omega : ¬ j + k ≤ n)]
        have hmul : k * n + n = (k + 1) * n := by rw [Nat.succ_mul]
        rw [hmul, extremal_step_zero hn (k + 1)]
        rw [if_neg (by omega : ¬ j + (k + 1) ≤ n)]
        rw [Nat.succ_mul]

private theorem extremal_exact_glDim (n : Nat) (hn : 2 ≤ n) :
    ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) (2 * n - 2) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  constructor
  · intro v
    rcases Decidable.em (v.val = 0) with hv | hv
    · refine ⟨2 * n - 1, by omega, ?_⟩
      have h1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      have h2 : 2 * (n - 1) + 1 + 1 = 2 * n := by omega
      rw [hv, h1, h2, syzygySeq_odd, syzygySeq_even]
      rw [extremal_iterG_pos hn (n - 1) 1 (Nat.le_refl 1) (by omega)]
      rw [extremal_iterG_zero hn n]
      rw [if_pos (by omega : 1 + (n - 1) ≤ n)]
      have h1' : 1 + (n - 1) = n := by omega
      have hsub : (n - 1).succ = n := by omega
      rw [h1', ← Nat.succ_mul, hsub]
    · refine ⟨2 * (n - 1), by omega, ?_⟩
      rw [syzygySeq_even, syzygySeq_odd]
      rw [extremal_iterG_pos hn (n - 1) v.val (by omega) (Nat.le_of_lt v.isLt)]
      rw [extremal_iterG_pos hn (n - 1) (v.val + 1) (by omega) v.isLt]
      have hif1 : (if v.val + (n - 1) ≤ n then v.val + (n - 1) else n) = n := by split <;> omega
      have hif2 : (if v.val + 1 + (n - 1) ≤ n then v.val + 1 + (n - 1) else n) = n := by split <;> omega
      rw [hif1, hif2]
  · right
    intro hle
    obtain ⟨m, hm, heq⟩ := hle ⟨0, hn0⟩
    rcases nat_even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [syzygySeq_even, syzygySeq_odd] at heq
      rw [extremal_iterG_zero hn k, extremal_iterG_pos hn k 1 (Nat.le_refl 1) (by omega)] at heq
      rw [if_pos (by omega : 1 + k ≤ n)] at heq
      omega
    · have h2k1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2k1, syzygySeq_odd, syzygySeq_even] at heq
      rw [extremal_iterG_pos hn k 1 (Nat.le_refl 1) (by omega), extremal_iterG_zero hn (k + 1)] at heq
      rw [if_pos (by omega : 1 + k ≤ n)] at heq
      rw [Nat.succ_mul] at heq
      omega

/-- Secondary candidate c2(0) = n, c2(j) = n - 1 for j > 0 (for n >= 3),
    which has glDim <= 2n - 3 (ruling out Case 2 in uniqueness). -/
private def subExtremalKupisch (n : Nat) (hn : 3 ≤ n) : KupischSeries n where
  val := fun v => if v.val = 0 then n else n - 1
  ge_two := fun v => by
    rcases Decidable.em (v.val = 0) with h | h <;> simp [h] <;> omega
  step_le := fun v => by
    rcases Decidable.em (v.val = 0) with h1 | h1 <;> rcases Decidable.em ((nextVert n v).val = 0) with h2 | h2 <;> simp [h1, h2] <;> omega

private theorem subExtremal_step_zero {n : Nat} (hn : 3 ≤ n) (q : Nat) :
    stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) (subExtremalKupisch n hn) (q * n) =
      (q + 1) * n := by
  unfold stepMap subExtremalKupisch
  simp only [Nat.mul_mod_left, ↓reduceIte]
  rw [Nat.succ_mul]

private theorem subExtremal_step_pos {n : Nat} (hn : 3 ≤ n) (q j : Nat) (hj1 : 1 ≤ j) (hj2 : j < n) :
    stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) (subExtremalKupisch n hn) (q * n + j) =
      (q + 1) * n + (j - 1) := by
  unfold stepMap subExtremalKupisch
  have hmod : (q * n + j) % n = j := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj2]
  have hne : j ≠ 0 := by omega
  simp only [hmod, hne, ↓reduceIte]
  rw [Nat.succ_mul]
  omega

private theorem subExtremal_iterG {n : Nat} (hn : 3 ≤ n) (k : Nat) :
    ∀ j, j < n →
      iterG (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) (subExtremalKupisch n hn) k j =
        k * n + (j - k) := by
  induction k with
  | zero =>
    intro j _
    simp [iterG]
  | succ k ih =>
    intro j hj
    simp only [iterG, ih j hj]
    rcases Decidable.em (j ≤ k) with hjk | hjk
    · have hsub : j - k = 0 := by omega
      have hsub1 : j - (k + 1) = 0 := by omega
      rw [hsub, hsub1, Nat.add_zero, Nat.add_zero]
      exact subExtremal_step_zero hn k
    · have h1 : 1 ≤ j - k := by omega
      have h2 : j - k < n := by omega
      rw [subExtremal_step_pos hn k (j - k) h1 h2]
      have hsub : j - k - 1 = j - (k + 1) := by omega
      rw [hsub]

private theorem subExtremal_glDim_le {n : Nat} (hn : 3 ≤ n) :
    glDimLe (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) (subExtremalKupisch n hn) (2 * n - 3) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  intro v
  rcases Decidable.em (v.val + 1 < n) with hlast | hlast
  · refine ⟨2 * (n - 1), by omega, ?_⟩
    rw [syzygySeq_even, syzygySeq_odd]
    rw [subExtremal_iterG hn (n - 1) v.val v.isLt]
    rw [subExtremal_iterG hn (n - 1) (v.val + 1) hlast]
    have h1 : v.val - (n - 1) = 0 := by omega
    have h2 : v.val + 1 - (n - 1) = 0 := by omega
    rw [h1, h2]
  · have hv : v.val = n - 1 := by omega
    refine ⟨2 * (n - 2) + 1, by omega, ?_⟩
    have h2 : 2 * (n - 2) + 1 + 1 = 2 * (n - 1) := by omega
    rw [h2, syzygySeq_odd, syzygySeq_even]
    have hvn : v.val + 1 = n := by omega
    rw [hvn]
    have hgn : iterG hn0 (subExtremalKupisch n hn) (n - 2) n =
        iterG hn0 (subExtremalKupisch n hn) (n - 2) 0 + n := by
      simpa using iterG_add_n hn0 (subExtremalKupisch n hn) (n - 2) 0
    rw [hgn, subExtremal_iterG hn (n - 2) 0 hn0, subExtremal_iterG hn (n - 1) v.val v.isLt]
    have h1 : v.val - (n - 1) = 0 := by omega
    rw [h1]
    simp only [Nat.zero_sub, Nat.add_zero]
    have hmul : (n - 2) * n + n = (n - 1) * n := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, Nat.succ_mul]
    exact hmul

/-- Rotating a Kupisch series preserves glDimLe. -/
private theorem rotate_stepMap {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Fin n) (x : Nat) :
    stepMap hn (rotateKupisch c k) x + k.val = stepMap hn c (x + k.val) := by
  simp only [stepMap, rotateKupisch, shiftVert]
  have hfin : (⟨(x % n + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨(x + k.val) % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    exact Nat.mod_add_mod x n k.val
  rw [hfin]
  omega

private theorem rotate_iterG {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Fin n) (t x : Nat) :
    iterG hn (rotateKupisch c k) t x + k.val = iterG hn c t (x + k.val) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iterG]
    rw [rotate_stepMap, ih]

private theorem rotate_syzygySeq {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Fin n) (x m : Nat) :
    syzygySeq hn (rotateKupisch c k) x m + k.val = syzygySeq hn c (x + k.val) m := by
  rcases nat_even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [syzygySeq_even, syzygySeq_even, rotate_iterG]
  · rw [syzygySeq_odd, syzygySeq_odd]
    have hadd : x + 1 + k.val = x + k.val + 1 := by omega
    rw [rotate_iterG, hadd]

private theorem rotate_glDimLe {n : Nat} (hn : 0 < n) (c : KupischSeries n) (k : Fin n) (d : Nat)
    (h : glDimLe hn c d) : glDimLe hn (rotateKupisch c k) d := by
  intro v
  obtain ⟨m, hm, heq⟩ := h (shiftVert n k v)
  refine ⟨m, hm, ?_⟩
  have hdiv : v.val + k.val = (shiftVert n k v).val + ((v.val + k.val) / n) * n := by
    simp only [shiftVert]
    have := Nat.div_add_mod (v.val + k.val) n
    rw [Nat.mul_comm] at this
    omega
  have hshift : ∀ t, syzygySeq hn c ((shiftVert n k v).val + ((v.val + k.val) / n) * n) t =
      syzygySeq hn c (shiftVert n k v).val t + ((v.val + k.val) / n) * n := by
    intro t
    rcases nat_even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [syzygySeq_even, syzygySeq_even, iterG_add_mul_n]
    · rw [syzygySeq_odd, syzygySeq_odd]
      have hadd : (shiftVert n k v).val + ((v.val + k.val) / n) * n + 1 =
          ((shiftVert n k v).val + 1) + ((v.val + k.val) / n) * n := by omega
      rw [hadd, iterG_add_mul_n]
  have h1 := rotate_syzygySeq hn c k v.val m
  have h2 := rotate_syzygySeq hn c k v.val (m + 1)
  rw [hdiv, hshift m] at h1
  rw [hdiv, hshift (m + 1)] at h2
  omega

/-- Every residue x has a plateau endpoint j < n with g(j) < g(j+1) and g(j) = g(x) mod n. -/
private theorem plateau_endpoint {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) :
    ∃ j, j < n ∧ stepMap hn c j < stepMap hn c (j + 1) ∧
      stepMap hn c j % n = stepMap hn c x % n := by
  -- Search k in 0..n-1 for first k with g(x + k) < g(x + k + 1)
  suffices h : ∀ d, d ≤ n →
      (∃ k, k < d ∧ stepMap hn c (x + k) < stepMap hn c (x + k + 1) ∧
        stepMap hn c (x + k) = stepMap hn c x) ∨
      stepMap hn c (x + d) = stepMap hn c x by
    rcases h n (Nat.le_refl n) with ⟨k, _, hlt, heq⟩ | hconst
    · refine ⟨(x + k) % n, Nat.mod_lt _ hn, ?_, ?_⟩
      · have hdiv : x + k = (x + k) % n + ((x + k) / n) * n := by
          have := Nat.div_add_mod (x + k) n; rw [Nat.mul_comm] at this; omega
        have hcomm : (x + k) % n + ((x + k) / n) * n + 1 =
            ((x + k) % n + 1) + ((x + k) / n) * n := by omega
        rw [hdiv, hcomm, stepMap_add_mul_n, stepMap_add_mul_n] at hlt
        omega
      · have hmod : stepMap hn c (x + k) % n = stepMap hn c ((x + k) % n) % n := by
          simpa [iterG] using iterG_mod_eq hn c 1 (x + k)
        rw [← hmod, heq]
    · rw [stepMap_add_n] at hconst
      omega
  intro d
  induction d with
  | zero => intro _; exact Or.inr rfl
  | succ d ih =>
    intro hd
    rcases ih (Nat.le_of_succ_le hd) with ⟨k, hkd, hlt, heq⟩ | hconst
    · exact Or.inl ⟨k, Nat.lt_succ_of_lt hkd, hlt, heq⟩
    · rcases Decidable.em (stepMap hn c (x + d) < stepMap hn c (x + d + 1)) with hlt | hlt
      · exact Or.inl ⟨d, Nat.lt_succ_self d, hlt, hconst⟩
      · have hle := stepMap_succ_le hn c (x + d)
        have hadd : x + (d + 1) = x + d + 1 := by omega
        exact Or.inr (by rw [hadd]; omega)

/-- imgCard c 1 = n - 1 implies there is a unique drop index a < n with g(a) = g(a + 1). -/
private theorem unique_drop_of_imgCard1 {n : Nat} (hn : 2 ≤ n) (c : KupischSeries n)
    (hcard1 : imgCard (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c 1 = n - 1) :
    ∃ a, a < n ∧ stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c a =
        stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (a + 1) ∧
      ∀ x, x < n → x ≠ a →
        stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c x <
          stepMap (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (x + 1) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  let strictP : Nat → Bool := fun j => decide (stepMap hn0 c j < stepMap hn0 c (j + 1))
  let dropP : Nat → Bool := fun j => !strictP j
  -- Every residue in I_1 is hit by some j with strictP j = true
  have hcov : ∀ r, r < n → inImg hn0 c 1 r = true →
      anyBelow n (fun j => strictP j && (stepMap hn0 c j % n == r)) = true := by
    intro r _ hr
    obtain ⟨x, _, hx⟩ := (inImg_true_iff hn0 c 1 r).mp hr
    obtain ⟨j, hj, hlt, hmod⟩ := plateau_endpoint hn0 c x
    rw [anyBelow_true_iff]
    refine ⟨j, hj, ?_⟩
    simp only [strictP, decide_eq_true hlt, Bool.true_and]
    exact beq_iff_eq.mpr (by rw [hmod]; exact hx)
  have hle1 : imgCard hn0 c 1 ≤
      countTrue n (fun r => anyBelow n (fun j => strictP j && (stepMap hn0 c j % n == r))) :=
    countTrue_le_of_imp n _ _ hcov
  have hle2 : countTrue n (fun r => anyBelow n (fun j => strictP j && (stepMap hn0 c j % n == r))) ≤
      countTrue n strictP :=
    countTrue_img_le n n strictP (fun j => stepMap hn0 c j % n)
  have hsum := countTrue_add_compl n strictP
  have hdrop_le : countTrue n dropP ≤ 1 := by
    change countTrue n (fun i => !strictP i) ≤ 1
    omega
  -- If dropP has 0 trues, then g(x+1) = g(x) + 1 for all x < n, forcing imgCard c 1 = n!
  have hdrop_pos : 1 ≤ countTrue n dropP := by
    rcases Decidable.em (countTrue n dropP = 0) with h0 | h0
    · have hall_strict : ∀ x, x < n → stepMap hn0 c x < stepMap hn0 c (x + 1) := by
        intro x hx
        cases hs : strictP x
        · have hdp : dropP x = true := by simp [dropP, hs]
          have hpos := countTrue_pos_of_true n dropP hx hdp
          omega
        · exact of_decide_eq_true hs
      have hgrow : ∀ m, m ≤ n → stepMap hn0 c 0 + m ≤ stepMap hn0 c m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h1 := ih (Nat.le_of_succ_le hm)
          have h2 := hall_strict m hm
          omega
      have hexact : ∀ m, m ≤ n → stepMap hn0 c m = stepMap hn0 c 0 + m := by
        intro m hm
        have hlo := hgrow m hm
        have hhi : stepMap hn0 c m + (n - m) ≤ stepMap hn0 c n := by
          have hstep_up : ∀ t, m + t ≤ n → stepMap hn0 c m + t ≤ stepMap hn0 c (m + t) := by
            intro t
            induction t with
            | zero => intro _; simp
            | succ t iht =>
              intro ht
              have h1 := iht (by omega)
              have h2 := hall_strict (m + t) ht
              have hadd : m + (t + 1) = m + t + 1 := by omega
              rw [hadd]
              omega
          have := hstep_up (n - m) (by omega)
          have hmn : m + (n - m) = n := by omega
          rw [hmn] at this
          exact this
        have hn_add : stepMap hn0 c n = stepMap hn0 c 0 + n := by
          simpa using stepMap_add_n hn0 c 0
        omega
      have hfull : ∀ r, r < n → inImg hn0 c 1 r = true := by
        intro r hr
        rw [inImg_true_iff]
        let x := (r + n - stepMap hn0 c 0 % n) % n
        refine ⟨x, Nat.mod_lt _ hn0, ?_⟩
        simp only [iterG]
        rw [hexact x (Nat.le_of_lt (Nat.mod_lt _ hn0))]
        have h1 : (stepMap hn0 c 0 + (r + n - stepMap hn0 c 0 % n) % n) % n =
            (stepMap hn0 c 0 % n + (r + n - stepMap hn0 c 0 % n)) % n := by
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hlt_m : stepMap hn0 c 0 % n < n := Nat.mod_lt _ hn0
        have h2 : stepMap hn0 c 0 % n + (r + n - stepMap hn0 c 0 % n) = r + n := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hcard_n : imgCard hn0 c 1 = n := by
        unfold imgCard
        rw [countTrue_congr n (inImg hn0 c 1) (fun _ => true) hfull, countTrue_true]
      omega
    · omega
  have hdrop_eq1 : countTrue n dropP = 1 := by omega
  obtain ⟨a, ha, hda⟩ := countTrue_pos_exists n dropP (by omega)
  have hga : stepMap hn0 c a = stepMap hn0 c (a + 1) := by
    have hsf : strictP a = false := by
      cases hs : strictP a
      · rfl
      · simp [dropP, hs] at hda
    have hnot : ¬ (stepMap hn0 c a < stepMap hn0 c (a + 1)) := of_decide_eq_false hsf
    have hle := stepMap_succ_le hn0 c a
    omega
  refine ⟨a, ha, hga, ?_⟩
  intro x hx hxa
  cases hs : strictP x
  · have hdx : dropP x = true := by simp [dropP, hs]
    have heq := countTrue_eq_one_unique n dropP hdrop_eq1 hx ha hdx hda
    exact False.elim (hxa heq)
  · exact of_decide_eq_true hs

private theorem fixed_point_in_all_img {n : Nat} (hn : 0 < n) (c : KupischSeries n)
    {v : Nat} (hv : v < n) (hfix : stepMap hn c v % n = v) :
    ∀ k, inImg hn c k v = true := by
  intro k
  rw [inImg_true_iff]
  refine ⟨v, hv, ?_⟩
  induction k with
  | zero => exact Nat.mod_eq_of_lt hv
  | succ k ih =>
    simp only [iterG]
    have h1 : stepMap hn c (iterG hn c k v) % n = stepMap hn c (iterG hn c k v % n) % n := by
      simpa [iterG] using iterG_mod_eq hn c 1 (iterG hn c k v)
    rw [h1, ih, hfix]

private theorem extremal_unique (n : Nat) (hn : 2 ≤ n) (c : KupischSeries n)
    (hfin : HasFiniteGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c)
    (hexact : ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (2 * n - 2)) :
    ∃ k : Fin n, ∀ v : Fin n, c.val v = (rotateKupisch (extremalKupisch n hn) k).val v := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hnot_prev : ¬ glDimLe hn0 c (2 * n - 3) := by
    rcases hexact.2 with h0 | hnp
    · omega
    · exact hnp
  obtain ⟨r, hr_bound, hstab⟩ := exists_stab_index hn0 c
  have hpos := imgCard_pos hn0 c r
  have hgldim_r := glDimLe_two_mul_stab hn0 c hfin hstab
  -- Must have imgCard c r = 1 and r = n - 1, otherwise 2*r <= 2*n - 4 <= 2*n - 3
  have hs1 : imgCard hn0 c r = 1 := by
    rcases Decidable.em (2 ≤ imgCard hn0 c r) with hge2 | hge2
    · exfalso
      apply hnot_prev
      intro v
      obtain ⟨m, hm, heq⟩ := hgldim_r v
      exact ⟨m, by omega, heq⟩
    · omega
  have hr_eq : r = n - 1 := by
    rcases Decidable.em (r < n - 1) with hlt | hlt
    · exfalso
      apply hnot_prev
      intro v
      obtain ⟨m, hm, heq⟩ := hgldim_r v
      exact ⟨m, by omega, heq⟩
    · omega
  -- Since imgCard c 0 = n, imgCard c (n-1) = 1, and imgCard is antitone,
  -- if imgCard c 1 < n - 1 then stabilization happens earlier than n - 1, impossible!
  -- Actually check directly: r = n - 1 and imgCard c 1 = n - 1:
  have hcard1 : imgCard hn0 c 1 = n - 1 := by
    -- If imgCard c 1 = n, then imgCard c 1 = imgCard c 0, so r' = 0 stabilizes -> glDimLe 0!
    -- If imgCard c 1 <= n - 2, then from k = 1 to k = r there are r - 1 = n - 2 steps
    -- and imgCard drops from <= n - 2 to 1, so some k in [1, r-1] must have imgCard(k+1) = imgCard(k)!
    have hnot_n : imgCard hn0 c 1 ≠ n := by
      intro h1n
      have hstab0 : imgCard hn0 c 1 = imgCard hn0 c 0 := by rw [h1n, imgCard_zero]
      have hgl0 := glDimLe_two_mul_stab hn0 c hfin hstab0
      apply hnot_prev
      intro v
      obtain ⟨m, hm, heq⟩ := hgl0 v
      exact ⟨m, by omega, heq⟩
    have hnot_le : ¬ imgCard hn0 c 1 ≤ n - 2 := by
      intro hle2
      -- Find a stabilization index r' with 1 <= r' <= n - 2
      suffices hfind : ∀ k, 1 ≤ k → k ≤ n - 1 →
          (∃ r', r' < k ∧ imgCard hn0 c (r' + 1) = imgCard hn0 c r') ∨
          imgCard hn0 c k + k ≤ n - 1 by
        rcases hfind (n - 1) (by omega) (Nat.le_refl _) with ⟨r', hr'lt, hst⟩ | hbad
        · have hgl' := glDimLe_two_mul_stab hn0 c hfin hst
          apply hnot_prev
          intro v
          obtain ⟨m, hm, heq⟩ := hgl' v
          exact ⟨m, by omega, heq⟩
        · have := imgCard_pos hn0 c (n - 1)
          omega
      intro k
      induction k with
      | zero => intro h1; omega
      | succ k ih =>
        intro hk1 hk2
        rcases Decidable.em (k = 0) with hk0 | hk0
        · subst hk0; exact Or.inr (by simp only [Nat.zero_add]; omega)
        · rcases ih (by omega) (by omega) with ⟨r', hr'lt, hst⟩ | hbound
          · exact Or.inl ⟨r', Nat.lt_succ_of_lt hr'lt, hst⟩
          · rcases Decidable.em (imgCard hn0 c (k + 1) = imgCard hn0 c k) with heq | heq
            · exact Or.inl ⟨k, Nat.lt_succ_self k, heq⟩
            · have hanti := imgCard_antitone hn0 c k
              exact Or.inr (by omega)
    have hanti0 := imgCard_antitone hn0 c 0
    simp only [Nat.zero_add, imgCard_zero] at hanti0
    omega
  -- Unique residue y0 in I_r, with c(y0) = n!
  obtain ⟨y0, hy0, hiy0⟩ := countTrue_pos_exists n (inImg hn0 c r) hpos
  have hy0_all : ∀ x, iterG hn0 c r x % n = y0 := by
    intro x
    exact countTrue_eq_one_unique n (inImg hn0 c r) hs1
      (Nat.mod_lt _ hn0) hy0 (inImg_of_any hn0 c r x) hiy0
  -- Jump x0 with g^r(x0) < g^r(x0 + 1) forces c(y0) = n
  obtain ⟨x0, _, hx0_lt⟩ := exists_jump_below hn0 c r
  have hpull0 := pullback_at_stab hn0 c hfin hstab x0 hx0_lt
  have hx0_mod : iterG hn0 c r x0 % n = y0 := hy0_all x0
  have hx01_mod : iterG hn0 c r (x0 + 1) % n = y0 := hy0_all (x0 + 1)
  have hx0_le : iterG hn0 c r (x0 + 1) ≤ iterG hn0 c r x0 + n := by
    have h1 := iterG_mono hn0 c r (by omega : x0 + 1 ≤ x0 + n)
    rw [iterG_add_n] at h1
    exact h1
  have hdiff_n : iterG hn0 c r (x0 + 1) = iterG hn0 c r x0 + n := by
    have hdiv1 : iterG hn0 c r x0 = y0 + (iterG hn0 c r x0 / n) * n := by
      have := Nat.div_add_mod (iterG hn0 c r x0) n
      rw [hx0_mod, Nat.mul_comm] at this; omega
    have hdiv2 : iterG hn0 c r (x0 + 1) = y0 + (iterG hn0 c r (x0 + 1) / n) * n := by
      have := Nat.div_add_mod (iterG hn0 c r (x0 + 1)) n
      rw [hx01_mod, Nat.mul_comm] at this; omega
    have hq_lt : iterG hn0 c r x0 / n < iterG hn0 c r (x0 + 1) / n := by
      rcases Decidable.em (iterG hn0 c r (x0 + 1) / n ≤ iterG hn0 c r x0 / n) with hle | hle
      · have : (iterG hn0 c r (x0 + 1) / n) * n ≤ (iterG hn0 c r x0 / n) * n :=
          Nat.mul_le_mul_right n hle
        omega
      · omega
    have hq_le : iterG hn0 c r (x0 + 1) / n ≤ iterG hn0 c r x0 / n + 1 := by
      rcases Decidable.em (iterG hn0 c r x0 / n + 2 ≤ iterG hn0 c r (x0 + 1) / n) with hge | hge
      · have : (iterG hn0 c r x0 / n + 2) * n ≤ (iterG hn0 c r (x0 + 1) / n) * n :=
          Nat.mul_le_mul_right n hge
        rw [Nat.add_mul] at this
        omega
      · omega
    have hq_eq : iterG hn0 c r (x0 + 1) / n = iterG hn0 c r x0 / n + 1 := by omega
    rw [hdiv2, hq_eq, Nat.succ_mul]
    omega
  have hcy0 : c.val ⟨y0, hy0⟩ = n := by
    have hstep : iterG hn0 c (r + 1) x0 = iterG hn0 c r x0 + c.val ⟨iterG hn0 c r x0 % n, Nat.mod_lt _ hn0⟩ := rfl
    have hfin : (⟨iterG hn0 c r x0 % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨y0, hy0⟩ := Fin.ext hx0_mod
    rw [hfin] at hstep
    omega
  -- Fixed-point uniqueness: if c(v) = n then v = y0!
  have huniq_n : ∀ v : Fin n, c.val v = n → v.val = y0 := by
    intro v hcv
    have hfix : stepMap hn0 c v.val % n = v.val := by
      unfold stepMap
      have hfin : (⟨v.val % n, Nat.mod_lt v.val hn0⟩ : Fin n) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      rw [hfin, hcv, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hiv := fixed_point_in_all_img hn0 c v.isLt hfix r
    exact countTrue_eq_one_unique n (inImg hn0 c r) hs1 v.isLt hy0 hiv hiy0
  -- Unique drop index a < n with g(a) = g(a + 1), i.e. c(a) = c(a+1) + 1
  obtain ⟨a, ha, hga, hstrict_other⟩ := unique_drop_of_imgCard1 hn c hcard1
  have hca_drop : c.val ⟨a, ha⟩ = c.val (nextVert n ⟨a, ha⟩) + 1 := by
    unfold stepMap at hga
    have hfin1 : (⟨a % n, Nat.mod_lt a hn0⟩ : Fin n) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
    have hfin2 : (⟨(a + 1) % n, Nat.mod_lt (a + 1) hn0⟩ : Fin n) = nextVert n ⟨a, ha⟩ :=
      Fin.ext rfl
    rw [hfin1, hfin2] at hga
    omega
  have hc_le_next : ∀ (x : Nat) (hx : x < n), x ≠ a →
      c.val ⟨x, hx⟩ ≤ c.val (nextVert n ⟨x, hx⟩) := by
    intro x hx hxa
    have hlt := hstrict_other x hx hxa
    unfold stepMap at hlt
    have hfin1 : (⟨x % n, Nat.mod_lt x hn0⟩ : Fin n) = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
    have hfin2 : (⟨(x + 1) % n, Nat.mod_lt (x + 1) hn0⟩ : Fin n) = nextVert n ⟨x, hx⟩ :=
      Fin.ext rfl
    rw [hfin1, hfin2] at hlt
    omega
  -- Walking forward from a + 1 to a: c is non-decreasing, so every c(v) is in {c(a+1), c(a+1)+1}
  let a1 : Fin n := nextVert n ⟨a, ha⟩
  have hchain : ∀ t, t < n →
      c.val a1 ≤ c.val ⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ ∧
      c.val ⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ ≤ c.val ⟨a, ha⟩ := by
    have hmono_walk : ∀ t, t < n →
        c.val a1 ≤ c.val ⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        have hfin : (⟨(a1.val + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = a1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt a1.isLt])
        rw [hfin]
        exact Nat.le_refl _
      | succ t ih =>
        intro ht
        have h1 := ih (Nat.lt_of_succ_lt ht)
        let u := (a1.val + t) % n
        have hu_lt : u < n := Nat.mod_lt _ hn0
        have hu_ne : u ≠ a := by
          intro hua
          have h1' : (a + 1 + t) % n = a := by
            have : (a1.val + t) % n = (a + 1 + t) % n := by
              simp only [a1, nextVert]
              exact Nat.mod_add_mod (a + 1) n t
            rw [← this]; exact hua
          have h2' : (a + (t + 1)) % n = a := by
            have : a + 1 + t = a + (t + 1) := by omega
            rw [← this]; exact h1'
          rcases Decidable.em (a + (t + 1) < n) with hsum | hsum
          · rw [Nat.mod_eq_of_lt hsum] at h2'; omega
          · have hadd : a + (t + 1) = (a + (t + 1) - n) + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2'
            omega
        have hstep := hc_le_next u hu_lt hu_ne
        have hnext_eq : nextVert n ⟨u, hu_lt⟩ = ⟨(a1.val + (t + 1)) % n, Nat.mod_lt _ hn0⟩ := by
          apply Fin.ext
          simp only [nextVert, u]
          exact Nat.mod_add_mod (a1.val + t) n 1
        rw [hnext_eq] at hstep
        exact Nat.le_trans h1 hstep
    have hupper_walk : ∀ t, t < n →
        c.val ⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ ≤ c.val ⟨a, ha⟩ := by
      intro t ht
      suffices hrem : ∀ d, t + d = n - 1 →
          c.val ⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ ≤ c.val ⟨a, ha⟩ by
        exact hrem (n - 1 - t) (by omega)
      intro d
      induction d generalizing t with
      | zero =>
        intro htd
        have ht_eq : t = n - 1 := by omega
        subst ht_eq
        have hfin : (⟨(a1.val + (n - 1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨a, ha⟩ := by
          apply Fin.ext
          simp only [a1, nextVert]
          rw [Nat.mod_add_mod]
          have : a + 1 + (n - 1) = a + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        rw [hfin]
        exact Nat.le_refl _
      | succ d ih =>
        intro htd
        let u := (a1.val + t) % n
        have hu_lt : u < n := Nat.mod_lt _ hn0
        have hu_ne : u ≠ a := by
          intro hua
          have h1' : (a + (t + 1)) % n = a := by
            have : (a1.val + t) % n = (a + (t + 1)) % n := by
              simp only [a1, nextVert]
              rw [Nat.mod_add_mod]; congr 1; omega
            rw [← this]; exact hua
          rcases Decidable.em (a + (t + 1) < n) with hsum | hsum
          · rw [Nat.mod_eq_of_lt hsum] at h1'; omega
          · have hadd : a + (t + 1) = (a + (t + 1) - n) + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'
            omega
        have hstep := hc_le_next u hu_lt hu_ne
        have hnext_eq : nextVert n ⟨u, hu_lt⟩ = ⟨(a1.val + (t + 1)) % n, Nat.mod_lt _ hn0⟩ := by
          apply Fin.ext
          simp only [nextVert, u]
          exact Nat.mod_add_mod (a1.val + t) n 1
        rw [hnext_eq] at hstep
        exact Nat.le_trans hstep (ih (t + 1) (by omega) (by omega))
    intro t ht
    exact ⟨hmono_walk t ht, hupper_walk t ht⟩
  have hbounds : ∀ v : Fin n, c.val a1 ≤ c.val v ∧ c.val v ≤ c.val a1 + 1 := by
    intro v
    let t := (v.val + n - a1.val) % n
    have ht : t < n := Nat.mod_lt _ hn0
    have hfin : (⟨(a1.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n) = v := by
      apply Fin.ext
      dsimp only [t]
      have h1 : (a1.val + (v.val + n - a1.val) % n) % n = (a1.val + (v.val + n - a1.val)) % n :=
        Nat.add_mod_mod _ _ _
      have h2 : a1.val + (v.val + n - a1.val) = v.val + n := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hc := hchain t ht
    rw [hfin, hca_drop] at hc
    exact hc
  -- Since c(y0) = n, either c(a1) = n or c(a1) = n - 1!
  have hy0_b := hbounds ⟨y0, hy0⟩
  rw [hcy0] at hy0_b
  rcases Decidable.em (c.val a1 = n) with hcase | hcase
  · -- Case 1: c(v) in {n, n+1} and y0 is the unique vertex with c(v) = n!
    let k : Fin n := ⟨(n - y0) % n, Nat.mod_lt _ hn0⟩
    refine ⟨k, fun v => ?_⟩
    unfold rotateKupisch extremalKupisch shiftVert
    have hshift_zero : (v.val + k.val) % n = 0 ↔ v.val = y0 := by
      have h1 : (v.val + (n - y0) % n) % n = (v.val + (n - y0)) % n :=
        Nat.add_mod_mod _ _ _
      simp only [k]
      rw [h1]
      constructor
      · intro h0
        rcases Decidable.em (v.val + (n - y0) < n) with hsum | hsum
        · rw [Nat.mod_eq_of_lt hsum] at h0; omega
        · have hadd : v.val + (n - y0) = (v.val + (n - y0) - n) + n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · intro hvy
        rw [hvy]
        have : y0 + (n - y0) = n := by omega
        rw [this, Nat.mod_self]
    rcases Decidable.em (v.val = y0) with hv | hv
    · have hz : (v.val + k.val) % n = 0 := hshift_zero.mpr hv
      simp only [hz, ↓reduceIte]
      have hfin : v = ⟨y0, hy0⟩ := Fin.ext hv
      rw [hfin]; exact hcy0
    · have hnz : (v.val + k.val) % n ≠ 0 := fun h => hv (hshift_zero.mp h)
      simp only [hnz, ↓reduceIte]
      have hbv := hbounds v
      rcases Decidable.em (c.val v = n) with hcvn | hcvn
      · exact False.elim (hv (huniq_n v hcvn))
      · omega
  · -- Case 2: c(a1) = n - 1, so c(v) in {n - 1, n} and y0 is the unique vertex with c(v) = n!
    have hca1 : c.val a1 = n - 1 := by omega
    have hn3 : 3 ≤ n := by
      have := c.ge_two a1
      omega
    -- Show c = rotateKupisch (subExtremalKupisch n hn3) k, contradicting ¬ glDimLe (2n - 3)
    exfalso
    let k : Fin n := ⟨(n - y0) % n, Nat.mod_lt _ hn0⟩
    have hc_eq : c = rotateKupisch (subExtremalKupisch n hn3) k := by
      apply kupisch_ext
      intro v
      unfold rotateKupisch subExtremalKupisch shiftVert
      have hshift_zero : (v.val + k.val) % n = 0 ↔ v.val = y0 := by
        have h1 : (v.val + (n - y0) % n) % n = (v.val + (n - y0)) % n :=
          Nat.add_mod_mod _ _ _
        simp only [k]
        rw [h1]
        constructor
        · intro h0
          rcases Decidable.em (v.val + (n - y0) < n) with hsum | hsum
          · rw [Nat.mod_eq_of_lt hsum] at h0; omega
          · have hadd : v.val + (n - y0) = (v.val + (n - y0) - n) + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · intro hvy
          rw [hvy]
          have : y0 + (n - y0) = n := by omega
          rw [this, Nat.mod_self]
      rcases Decidable.em (v.val = y0) with hv | hv
      · have hz : (v.val + k.val) % n = 0 := hshift_zero.mpr hv
        simp only [hz, ↓reduceIte]
        have hfin : v = ⟨y0, hy0⟩ := Fin.ext hv
        rw [hfin]; exact hcy0
      · have hnz : (v.val + k.val) % n ≠ 0 := fun h => hv (hshift_zero.mp h)
        simp only [hnz, ↓reduceIte]
        have hbv := hbounds v
        rcases Decidable.em (c.val v = n) with hcvn | hcvn
        · exact False.elim (hv (huniq_n v hcvn))
        · omega
    have hgl_sub := rotate_glDimLe hn0 (subExtremalKupisch n hn3) k (2 * n - 3)
      (subExtremal_glDim_le hn3)
    rw [← hc_eq] at hgl_sub
    exact hnot_prev hgl_sub

private theorem part4 :
    ∀ (n : Nat) (hn : 2 ≤ n),
      ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) (2 * n - 2) ∧
      (∀ c : KupischSeries n,
        HasFiniteGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c →
        ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (2 * n - 2) →
        ∃ k : Fin n, ∀ v : Fin n, c.val v = (rotateKupisch (extremalKupisch n hn) k).val v) := by
  intro n hn
  exact ⟨extremal_exact_glDim n hn, extremal_unique n hn⟩

/-! ## Section 6: Part 5 — Infinite family of infinite-glDim algebras & C_3 witnesses -/

private theorem witnessC3_223_exact :
    ExactGlDim (by decide : 0 < 3) witnessC3_223 3 := by
  constructor
  · intro v
    rcases v with ⟨v, hv⟩
    have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨4, by decide, by simp [syzygySeq, stepMap, witnessC3_223]⟩
    · exact ⟨3, by decide, by simp [syzygySeq, stepMap, witnessC3_223]⟩
    · exact ⟨2, by decide, by simp [syzygySeq, stepMap, witnessC3_223]⟩
  · right
    intro hle
    obtain ⟨m, hm, heq⟩ := hle ⟨0, by decide⟩
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd heq (by decide)

private theorem part5 :
    (∀ (n : Nat) (hn : 0 < n) (k : Nat) (hk : 2 ≤ k),
      ¬ HasFiniteGlDim hn (constKupisch n k hk)) ∧
    (∀ (n : Nat) (_hn : 0 < n) (k1 k2 : Nat) (h1 : 2 ≤ k1) (h2 : 2 ≤ k2) (s : Fin n),
      (∀ v : Fin n, (constKupisch n k1 h1).val v = (rotateKupisch (constKupisch n k2 h2) s).val v) →
      k1 = k2) ∧
    ExactGlDim (by decide : 0 < 3) (extremalKupisch 3 (by decide)) 4 ∧
    ExactGlDim (by decide : 0 < 3) witnessC3_223 3 ∧
    ¬ HasFiniteGlDim (by decide : 0 < 3) (constKupisch 3 2 (by decide)) := by
  refine ⟨fun _ hn k hk => constKupisch_no_finite_gldim hn k hk, ?_, ?_, witnessC3_223_exact, ?_⟩
  · intro n hn k1 k2 h1 h2 s h
    exact h ⟨0, hn⟩
  · exact extremal_exact_glDim 3 (by decide)
  · exact constKupisch_no_finite_gldim (by decide : 0 < 3) 2 (by decide)

end OMA.S_mo_279778.Proof

theorem OMA.solution : type_of% @OMA.S_mo_279778.main :=
  ⟨OMA.S_mo_279778.Proof.part1,
   OMA.S_mo_279778.Proof.part2,
   OMA.S_mo_279778.Proof.part3,
   OMA.S_mo_279778.Proof.part4,
   OMA.S_mo_279778.Proof.part5⟩
