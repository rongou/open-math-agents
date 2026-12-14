import OMAStatements.S_arxiv_2003_04990


open OMA.S_arxiv_2003_04990

def cap (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | r + 1 => cap d r ^ d + 1

lemma q1 (d r : ℕ) : 2 ≤ cap d r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := Nat.one_le_pow d (cap d r) (by omega)
    change 2 ≤ cap d r ^ d + 1
    omega

lemma q2 {d : ℕ} (hd : 2 ≤ d) : Monotone (cap d) := by
  apply monotone_nat_of_le_succ
  intro r
  have h := Nat.le_pow (a := cap d r) (show 0 < d by omega)
  change cap d r ≤ cap d r ^ d + 1
  omega

lemma q3 {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : cap d r + 1 ≤ 2 ^ (d ^ (r + 1)) := by
  induction r with
  | zero =>
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hd
    simpa [cap] using (show 3 ≤ 2 ^ d by omega)
  | succ r ih =>
    let a := cap d r
    have ha : 2 ≤ a := q1 d r
    have hn : d - 1 + 1 = d := by omega
    have hp : 2 ≤ a ^ (d - 1) := ha.trans (Nat.le_pow (by omega))
    calc
      cap d (r + 1) + 1 = a ^ d + 2 := by simp [cap, a, Nat.add_assoc]
      _ ≤ a ^ d + a ^ (d - 1) := Nat.add_le_add_left hp _
      _ = a ^ (d - 1) * (a + 1) := by rw [Nat.mul_add, Nat.mul_one, ← pow_succ, hn]
      _ ≤ (a + 1) ^ (d - 1) * (a + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (a + 1) ^ d := by rw [← pow_succ, hn]
      _ ≤ (2 ^ (d ^ (r + 1))) ^ d := Nat.pow_le_pow_left ih _
      _ = 2 ^ (d ^ (r + 1 + 1)) := by rw [← pow_mul, pow_succ d (r + 1)]

lemma q4 {n d D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 2 ≤ d) (hw : ∀ v, (leftNeighbors G v).card ≤ d)
    (hD : ∀ r v, ForwardPath G r v → r ≤ D) (hq : 2 ^ (d ^ (D + 1)) ≤ q)
    (guess : HatStrategy G q) :
    ∃ z2 : Fin n → Fin q, ∀ v, guess v (fun u => z2 u.val) ≠ z2 v := by
  classical
  let z10 (v : Fin n) := (Finset.range (D + 1)).filter (fun r => ForwardPath G r v)
  have z8 (v : Fin n) : (z10 v).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), .single v⟩⟩
  let z0 (v : Fin n) := (z10 v).max' (z8 v)
  have z7 (v) : ForwardPath G (z0 v) v :=
    (Finset.mem_filter.mp (Finset.max'_mem (z10 v) (z8 v))).2
  have z15 {u v : Fin n} (ho : u < v) (ha : G.Adj u v) : z0 u < z0 v := by
    have z21 : ForwardPath G (z0 u + 1) v := .extend (z7 u) ho ha
    have z29 := hD _ _ z21
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z21⟩)
  have z4 (v : Fin n) : cap d (z0 v) ≤ q := by
    have h := q2 hd (hD _ _ (z7 v))
    exact h.trans ((Nat.le_succ _).trans ((q3 hd D).trans hq))
  let z1 (v : Fin n) := if z0 v = 0 then 1 else cap d (z0 v - 1)
  have z11 (v) : 0 < z1 v := by
    dsimp [z1]
    split
    · decide
    · have h := q1 d (z0 v - 1)
      omega
  have z13 (v) : z1 v ≤ q := by
    dsimp [z1]
    split
    · have h := (q1 d (z0 v)).trans (z4 v)
      omega
    · exact (q2 hd (Nat.sub_le _ _)).trans (z4 v)
  have z24 {u v : Fin n} (hu : u ∈ leftNeighbors G v) :
      cap d (z0 u) ≤ z1 v := by
    have he : G.Adj v u ∧ u < v := by simpa [leftNeighbors] using hu
    have h := z15 he.2 he.1.symm
    have z16 : z0 v ≠ 0 := by omega
    simp only [z1, z16, if_false]
    exact q2 hd (by omega)
  have z9 (v : Fin n) :
      Fintype.card (↥(leftNeighbors G v) → Fin (z1 v)) < cap d (z0 v) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    cases h : z0 v with
    | zero => simp [z1, h, cap]
    | succ r =>
      have z22 := Nat.pow_le_pow_right (z11 v) (hw v)
      simpa [z1, h, cap] using Nat.lt_succ_of_le z22
  -- Fix a suffix so that every vertex there loses for any allowed assignment on the prefix.
  let Reserve (m : ℕ) : Prop :=
    ∃ z3 : Fin n → Fin q, (∀ v, (z3 v).val < cap d (z0 v)) ∧
    ∀ z2 : Fin n → Fin q,
      (∀ v, (z2 v).val < cap d (z0 v)) →
      (∀ v : Fin n, m ≤ v.val → z2 v = z3 v) →
      ∀ v : Fin n, m ≤ v.val → guess v (fun u => z2 u.val) ≠ z2 v
  have z26 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have z27 (m : ℕ) (hm : m < n) (h : Reserve (m + 1)) : Reserve m := by
    obtain ⟨z3, hallowed, hfixed⟩ := h
    let v : Fin n := ⟨m, hm⟩
    let z12 (a : ↥(leftNeighbors G v) → Fin (z1 v)) (u : {u // G.Adj v u}) :
        Fin q :=
      if ho : u.val < v then
        Fin.castLE (z13 v) (a ⟨u.val, by simp [leftNeighbors, u.property, ho]⟩)
      else z3 u.val
    let z17 : Finset (Fin q) := Finset.univ.image (fun a => guess v (z12 a))
    have z25 : z17.card < cap d (z0 v) := by
      exact Finset.card_image_le.trans_lt (by simpa using z9 v)
    obtain ⟨c, hc⟩ : ∃ c : Fin (cap d (z0 v)), Fin.castLE (z4 v) c ∉ z17 := by
      by_contra! hf
      have z28 : Finset.univ.map (Fin.castLEEmb (z4 v)) ⊆ z17 := by
        intro u hu
        obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hu
        exact hf c
      have le := Finset.card_le_card z28
      simp at le
      omega
    let z5 := Function.update z3 v (Fin.castLE (z4 v) c)
    refine ⟨z5, ?_, ?_⟩
    · intro w
      by_cases hw : w = v
      · subst w
        simp [z5, c.isLt]
      · rw [show z5 w = z3 w from Function.update_of_ne hw _ _]
        exact hallowed w
    intro z2 z18 z14 w hw
    have z6 (u : Fin n) (hu : m + 1 ≤ u.val) : z2 u = z3 u := by
      rw [z14 u (by omega)]
      exact Function.update_of_ne (fun eq => by
        have he := congrArg Fin.val eq
        change u.val = m at he
        omega) _ _
    by_cases hvw : w = v
    · subst w
      have z19 : z2 v = Fin.castLE (z4 v) c := by
        rw [z14 v (by rfl)]
        simp [z5]
      let a (u : ↥(leftNeighbors G v)) : Fin (z1 v) :=
        ⟨(z2 u.val).val, (z18 u.val).trans_le (z24 u.property)⟩
      have z23 : (fun u : {u // G.Adj v u} => z2 u.val) = z12 a := by
        funext u
        by_cases hlt : u.val < v
        · simp [z12, hlt, a]
        · have z16 : u.val ≠ v := by
            intro eq
            have ha := u.property
            rw [eq] at ha
            exact G.loopless.irrefl v ha
          have z30 : u.val.val ≠ m := fun eq => z16 (Fin.ext eq)
          have z20 : m + 1 ≤ u.val.val := by
            have hh : ¬u.val.val < m := hlt
            omega
          simpa [z12, hlt] using z6 u.val z20
      rw [z23, z19]
      intro eq
      exact hc (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, eq⟩)
    · have z16 : w.val ≠ m := fun eq => hvw (Fin.ext eq)
      exact hfixed z2 z18 z6 w (by omega)
  have hn : Reserve n := ⟨fun _ => ⟨0, z26⟩, fun v => by
    change 0 < cap d (z0 v)
    have h := q1 d (z0 v)
    omega, fun _ _ _ v hv => by
    have h := v.isLt
    omega⟩
  obtain ⟨z3, hallowed, hfixed⟩ : Reserve 0 :=
    Nat.decreasingInduction' (fun m hm _ => z27 m hm) (Nat.zero_le _) hn
  exact ⟨z3, fun v => hfixed z3 hallowed (fun _ _ => rfl) v (Nat.zero_le _)⟩


theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04990.main := by
  intro n d D q G z1 hd _ hw hD hq z0
  exact q4 G hd hw hD hq z0
