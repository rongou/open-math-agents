import OMAReductions.R_oeis_a306462_R1

open OMA.S_oeis_a306462

private def maskCap : ℕ := (1 <<< 10001) - 1

private def maskAll : ℕ := ((1 <<< 10000) - 1) <<< 1

private def excList : List ℕ := [1, 4, 5, 14, 19]

private def listMask : List ℕ → ℕ
  | [] => 0
  | e :: es => (1 <<< e) ||| listMask es

private def conv (w : ℕ → ℕ) (b1 b2 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | k :: ks =>
    let acc := conv w b1 b2 ks
    let sh1 := (b1 <<< w k) &&& maskCap
    let sh2 := (b2 <<< w k) &&& maskCap
    (acc.1 ||| sh1, acc.2 ||| sh2 ||| (acc.1 &&& sh1))

private def Sound {α : Type} (ok : α → Prop) (s : α → ℕ) (b : ℕ × ℕ) : Prop :=
  (∀ n, b.1.testBit n = true → ∃ t, ok t ∧ s t = n) ∧
  (∀ n, b.2.testBit n = true → ∃ t₁ t₂, ok t₁ ∧ ok t₂ ∧ t₁ ≠ t₂ ∧ s t₁ = n ∧ s t₂ = n)

private theorem testBit_shift_left {a k n : ℕ} (h : (a <<< k).testBit n = true) :
    k ≤ n ∧ a.testBit (n - k) = true := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem testBit_shift_and {a k n : ℕ} (h : ((a <<< k) &&& maskCap).testBit n = true) :
    k ≤ n ∧ a.testBit (n - k) = true := by
  rw [Nat.testBit_land, Bool.and_eq_true] at h
  exact testBit_shift_left h.1

private theorem conv_sound {α : Type} {ok : α → Prop} {s : α → ℕ} {b : ℕ × ℕ}
    (hb : Sound ok s b) (w : ℕ → ℕ) (ks : List ℕ) (hnd : ks.Nodup) :
    Sound (fun p : ℕ × α => p.1 ∈ ks ∧ ok p.2) (fun p => w p.1 + s p.2) (conv w b.1 b.2 ks) := by
  induction ks with
  | nil =>
    constructor <;> (intro n h; simp [conv] at h)
  | cons k ks ih =>
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2⟩ := ih hnd'
    constructor
    · intro n hn
      simp only [conv, Nat.testBit_lor, Bool.or_eq_true] at hn
      rcases hn with h1 | h2
      · obtain ⟨⟨k', t⟩, ⟨hk', hot⟩, hs⟩ := ih1 n h1
        exact ⟨(k', t), ⟨List.mem_cons_of_mem k hk', hot⟩, hs⟩
      · obtain ⟨hle, hbt⟩ := testBit_shift_and h2
        obtain ⟨t, hot, hs⟩ := hb.1 (n - w k) hbt
        exact ⟨(k, t), ⟨List.mem_cons_self, hot⟩, by dsimp only; omega⟩
    · intro n hn
      simp only [conv, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true] at hn
      rcases hn with (h1 | h2) | ⟨h1, h2⟩
      · obtain ⟨⟨k₁, t₁⟩, ⟨k₂, t₂⟩, ⟨hk₁, ho₁⟩, ⟨hk₂, ho₂⟩, hne, hs₁, hs₂⟩ := ih2 n h1
        exact ⟨(k₁, t₁), (k₂, t₂), ⟨List.mem_cons_of_mem k hk₁, ho₁⟩,
          ⟨List.mem_cons_of_mem k hk₂, ho₂⟩, hne, hs₁, hs₂⟩
      · obtain ⟨hle, hbt⟩ := testBit_shift_left h2.1
        obtain ⟨t₁, t₂, ho₁, ho₂, hne, hs₁, hs₂⟩ := hb.2 (n - w k) hbt
        refine ⟨(k, t₁), (k, t₂), ⟨List.mem_cons_self, ho₁⟩, ⟨List.mem_cons_self, ho₂⟩, ?_, by dsimp only; omega, by dsimp only; omega⟩
        intro heq
        exact hne (congrArg Prod.snd heq)
      · obtain ⟨⟨k₁, t₁⟩, ⟨hk₁, ho₁⟩, hs₁⟩ := ih1 n h1
        obtain ⟨hle, hbt⟩ := testBit_shift_left h2.1
        obtain ⟨t₂, ho₂, hs₂⟩ := hb.1 (n - w k) hbt
        refine ⟨(k₁, t₁), (k, t₂), ⟨List.mem_cons_of_mem k hk₁, ho₁⟩, ⟨List.mem_cons_self, ho₂⟩, ?_, hs₁, by dsimp only; omega⟩
        intro heq
        have hkeq : k₁ = k := congrArg Prod.fst heq
        exact hk (hkeq ▸ hk₁)

private def b0 : ℕ × ℕ := (1, 0)
private def b1 : ℕ × ℕ := conv (fun z => Nat.choose (z + 4) 5) b0.1 b0.2 (List.range 17)
private def b2 : ℕ × ℕ := conv (fun y => Nat.choose (y + 3) 4) b1.1 b1.2 (List.range 23)
private def b3 : ℕ × ℕ := conv (fun x => Nat.choose (x + 2) 3) b2.1 b2.2 (List.range 40)
private def b4 : ℕ × ℕ := conv (fun w => Nat.choose (2 * w) 2) b3.1 b3.2 ((List.range 71).map (· + 1))

private def checkCov : Bool :=
  let r := b4
  ((r.1 &&& maskAll) == maskAll) && (((r.2 ||| listMask excList) &&& maskAll) == maskAll)

private theorem checkCov_true : checkCov = true := by decide +kernel

private theorem sound0 : Sound (fun _ : Unit => True) (fun _ => 0) b0 := by
  constructor
  · intro n hn
    cases n with
    | zero => exact ⟨(), trivial, rfl⟩
    | succ m => simp [b0, Nat.testBit_one_eq_true_iff_self_eq_zero] at hn
  · intro n hn
    simp [b0] at hn

private theorem sound4 :
    Sound (fun t : ℕ × ℕ × ℕ × ℕ × Unit =>
        t.1 ∈ (List.range 71).map (· + 1) ∧
        t.2.1 ∈ List.range 40 ∧
        t.2.2.1 ∈ List.range 23 ∧
        t.2.2.2.1 ∈ List.range 17 ∧ True)
      (fun t => Nat.choose (2 * t.1) 2 + (Nat.choose (t.2.1 + 2) 3 +
        (Nat.choose (t.2.2.1 + 3) 4 + (Nat.choose (t.2.2.2.1 + 4) 5 + 0))))
      b4 := by
  have s1 := conv_sound sound0 (fun z => Nat.choose (z + 4) 5) (List.range 17) List.nodup_range
  have s2 := conv_sound s1 (fun y => Nat.choose (y + 3) 4) (List.range 23) List.nodup_range
  have s3 := conv_sound s2 (fun x => Nat.choose (x + 2) 3) (List.range 40) List.nodup_range
  exact conv_sound s3 (fun w => Nat.choose (2 * w) 2) ((List.range 71).map (· + 1))
    (List.nodup_range.map (fun _ _ h => Nat.succ.inj h))

private theorem maskAll_bit {n : ℕ} (h1 : 0 < n) (h2 : n ≤ 10000) : maskAll.testBit n = true := by
  unfold maskAll
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem listMask_mem {l : List ℕ} {n : ℕ} (h : (listMask l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [listMask] at h
  | cons e es ih =>
    simp only [listMask, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.testBit_shiftLeft] at h1
      simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h1
      have h0 : n - e = 0 := by
        cases hm : n - e with
        | zero => rfl
        | succ m =>
          rw [hm] at h1
          simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      have heq : n = e := by omega
      exact heq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem e (ih h2)

private theorem choose_add_ge (k m : ℕ) : m ≤ Nat.choose (m + k + 1) (k + 2) := by
  induction k with
  | zero =>
    rw [Nat.choose_two_right]
    have hmul : m * 2 ≤ (m + 1) * m := by
      rcases m with _ | m
      · simp
      · nlinarith
    have hle : m ≤ (m + 1) * m / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
    simpa [Nat.add_sub_cancel] using hle
  | succ k ih =>
    have hstep : Nat.choose (m + (k + 1) + 1) (k + 1 + 2) =
        Nat.choose (m + k + 1) (k + 2) + Nat.choose (m + k + 1) (k + 3) := by
      simpa [Nat.add_assoc] using Nat.choose_succ_succ (m + k + 1) (k + 2)
    omega

private theorem to_P {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ × Unit}
    (hok : t.1 ∈ (List.range 71).map (· + 1) ∧ t.2.1 ∈ List.range 40 ∧
      t.2.2.1 ∈ List.range 23 ∧ t.2.2.2.1 ∈ List.range 17 ∧ True)
    (hs : Nat.choose (2 * t.1) 2 + (Nat.choose (t.2.1 + 2) 3 +
      (Nat.choose (t.2.2.1 + 3) 4 + (Nat.choose (t.2.2.2.1 + 4) 5 + 0))) = n) :
    P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  obtain ⟨k, _, hk⟩ := List.mem_map.mp hok.1
  exact ⟨by omega, by omega⟩

private theorem finite_reps (n : ℕ) :
    Set.Finite {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  intro ⟨w, x, y, z⟩ ⟨hw, he⟩
  dsimp only at hw he
  have hw1 : w ≤ Nat.choose (2 * w) 2 := by
    rw [Nat.choose_two_right]
    have h2w : 1 ≤ 2 * w - 1 := by omega
    have hmul : w * 2 ≤ 2 * w * (2 * w - 1) := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
  have hx1 : x ≤ Nat.choose (x + 2) 3 := choose_add_ge 1 x
  have hy1 : y ≤ Nat.choose (y + 3) 4 := choose_add_ge 2 y
  have hz1 : z ≤ Nat.choose (z + 4) 5 := choose_add_ge 3 z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_Iic] <;> omega

theorem OMA.solution : OMA.R_oeis_a306462_R1.H1 := by
  intro n h1 h2
  have hc := checkCov_true
  simp only [checkCov, Bool.and_eq_true, beq_iff_eq] at hc
  have hm := maskAll_bit h1 h2
  have hfin := finite_reps n
  constructor
  · have hb1 : b4.1.testBit n = true := by
      have h := congrArg (fun x => x.testBit n) hc.1
      rw [hm, Nat.testBit_land, hm, Bool.and_true] at h
      exact h
    obtain ⟨t, hok, hs⟩ := sound4.1 n hb1
    unfold a
    exact (Set.ncard_pos hfin).2 ⟨(t.1, t.2.1, t.2.2.1, t.2.2.2.1), to_P hok hs⟩
  · intro ha1
    have hb2 : ((b4.2 ||| listMask excList).testBit n) = true := by
      have h := congrArg (fun x => x.testBit n) hc.2
      rw [hm, Nat.testBit_land, hm, Bool.and_true] at h
      exact h
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb2
    rcases hb2 with htwo | hexc
    · obtain ⟨t₁, t₂, ho₁, ho₂, hne, hs₁, hs₂⟩ := sound4.2 n htwo
      let p₁ : ℕ × ℕ × ℕ × ℕ := (t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2.1)
      let p₂ : ℕ × ℕ × ℕ × ℕ := (t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2.1)
      have hpne : p₁ ≠ p₂ := by
        intro heq
        apply hne
        rcases t₁ with ⟨a1, b1, c1, d1, ⟨⟩⟩
        rcases t₂ with ⟨a2, b2, c2, d2, ⟨⟩⟩
        simp only [p₁, p₂, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        rfl
      have hsub : ({p₁, p₂} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
          {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
        intro x hx
        rcases hx with rfl | rfl
        · exact to_P ho₁ hs₁
        · exact to_P ho₂ hs₂
      have hle : 2 ≤ a n := by
        unfold a
        calc 2 = ({p₁, p₂} : Set (ℕ × ℕ × ℕ × ℕ)).ncard := (Set.ncard_pair hpne).symm
          _ ≤ _ := Set.ncard_le_ncard hsub hfin
      omega
    · have hmem := listMask_mem hexc
      simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem
