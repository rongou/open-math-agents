import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H2
-- (3-adic Affine Word-Family Source Injection: Mazur AffineIdentity + Admissible + DistinctSources)
-- Credit: @Twalways

/-!
# Proof of 3-adic Affine Word-Family Source Injection

For any odd non-Syracuse-periodic `M > 0` and any finite set `F` of positive-entry words `w`
satisfying the pure 3-adic affine divisibility and window inequalities:
1. **3-adic admissibility ⇒ forward Syracuse validity**: by induction on `w`,
   `3^|w| * m + off(w) = 2^(∑ w) * M` implies `w.foldl syrStep (m, true) = (M, true)`.
2. **Forward Syracuse validity ⇒ 3-adic affine identity**: conversely, every valid forward
   trajectory `u.foldl syrStep (x, true) = (y, true)` satisfies `3^|u| * x + off(u) = 2^(∑ u) * y`.
3. **Distinct sources (`src` is injective on `F`)**: if `src w1 = src w2 = m`, equal-length
   determinism of odd Syracuse steps forces `w1 = w2` when `|w1| = |w2|`, while `|w1| < |w2|`
   makes `w2.drop |w1|` a non-empty Syracuse cycle on `M`, contradicting non-periodicity.
4. **Exact weight preservation**: `S := F.image src` preserves `∑ w ∈ F, 3^|w| / 2^(∑ w)` verbatim.
-/

open CollatzConjecture

private def syrStep (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

private def affPair (w : List ℕ) : ℕ × ℕ :=
  w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)

private lemma affPair_fst (w : List ℕ) : (affPair w).1 = 3 ^ w.length := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [affPair, List.foldr_cons, List.length_cons, pow_succ']
    exact congrArg (3 * ·) ih

private lemma affPair_snd_cons (e : ℕ) (es : List ℕ) :
    (affPair (e :: es)).2 = 3 ^ es.length + 2 ^ e * (affPair es).2 := by
  simp only [affPair, List.foldr_cons]
  rw [show (es.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).1 = 3 ^ es.length
    from affPair_fst es]

private lemma syrStep_foldl_false (l : List ℕ) (a : ℕ) :
    (l.foldl syrStep (a, false)).2 = false := by
  induction l generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp [syrStep]
    exact ih 0

private lemma syrStep_foldl_cons_spec {e : ℕ} {es : List ℕ} {m b : ℕ}
    (h : (e :: es).foldl syrStep (m, true) = (b, true)) :
    m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1) ∧
      es.foldl syrStep ((3 * m + 1) / 2 ^ e, true) = (b, true) := by
  simp only [List.foldl_cons] at h
  by_cases hc : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
  · have hs : syrStep (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by simp [syrStep, hc]
    rw [hs] at h
    exact ⟨hc.1, hc.2.1, hc.2.2, h⟩
  · have hs : syrStep (m, true) e = (0, false) := by simp [syrStep, hc]
    rw [hs] at h
    have hf := syrStep_foldl_false es 0
    rw [h] at hf
    simp at hf

private lemma syrStep_foldl_odd_start (l : List ℕ) {m b : ℕ} (hb : b % 2 = 1)
    (h : l.foldl syrStep (m, true) = (b, true)) : m % 2 = 1 := by
  cases l with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    omega
  | cons e es =>
    exact (syrStep_foldl_cons_spec h).1

private lemma two_pow_mul_odd_inj {e1 e2 m1 m2 : ℕ}
    (h1 : m1 % 2 = 1) (h2 : m2 % 2 = 1) (heq : 2 ^ e1 * m1 = 2 ^ e2 * m2) :
    e1 = e2 ∧ m1 = m2 := by
  rcases lt_trichotomy e1 e2 with hlt | rfl | hgt
  · exfalso
    have hsplit : 2 ^ e2 = 2 ^ e1 * 2 ^ (e2 - e1) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplit, mul_assoc] at heq
    have hm : m1 = 2 ^ (e2 - e1) * m2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have h2d : 2 ∣ 2 ^ (e2 - e1) * m2 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m2
    omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩
  · exfalso
    have hsplit : 2 ^ e1 = 2 ^ e2 * 2 ^ (e1 - e2) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
    rw [hsplit, mul_assoc] at heq
    have hm : 2 ^ (e1 - e2) * m1 = m2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have h2d : 2 ∣ 2 ^ (e1 - e2) * m1 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m1
    omega

private lemma affine_implies_syrFold (w : List ℕ) :
    ∀ m M : ℕ, M % 2 = 1 → (∀ e ∈ w, 1 ≤ e) →
      3 ^ w.length * m + (affPair w).2 = 2 ^ w.sum * M →
      w.foldl syrStep (m, true) = (M, true) := by
  induction w with
  | nil =>
    intro m M _ _ heq
    simp only [affPair, List.foldr_nil, List.length_nil, List.sum_nil, pow_zero, one_mul,
      add_zero] at heq
    subst heq
    rfl
  | cons e es ih =>
    intro m M hModd hall heq
    have he1 : 1 ≤ e := hall e (List.mem_cons_self)
    have hes : ∀ a ∈ es, 1 ≤ a := fun a ha => hall a (List.mem_cons_of_mem e ha)
    rw [affPair_snd_cons, List.length_cons, List.sum_cons, pow_succ', pow_add] at heq
    have hrewrite : 3 ^ es.length * (3 * m + 1) + 2 ^ e * (affPair es).2 =
        2 ^ e * (2 ^ es.sum * M) := by
      linarith only [heq]
    have hdvd_mul : 2 ^ e ∣ 3 ^ es.length * (3 * m + 1) := by
      have hsub : 3 ^ es.length * (3 * m + 1) = 2 ^ e * (2 ^ es.sum * M) - 2 ^ e * (affPair es).2 := by
        omega
      rw [hsub, ← Nat.mul_sub_left_distrib]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime (2 ^ e) (3 ^ es.length) :=
      (show Nat.Coprime 2 3 by decide).pow e es.length
    have hdvd : 2 ^ e ∣ (3 * m + 1) := hcop.dvd_of_dvd_mul_left hdvd_mul
    have hmodd : m % 2 = 1 := by
      have h2d : 2 ∣ (3 * m + 1) := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
      omega
    set m1 : ℕ := (3 * m + 1) / 2 ^ e
    have hm1_eq : 3 * m + 1 = 2 ^ e * m1 := (Nat.mul_div_cancel' hdvd).symm
    have hnext : 3 ^ es.length * m1 + (affPair es).2 = 2 ^ es.sum * M := by
      have hmul : 2 ^ e * (3 ^ es.length * m1 + (affPair es).2) = 2 ^ e * (2 ^ es.sum * M) := by
        calc 2 ^ e * (3 ^ es.length * m1 + (affPair es).2)
            = 3 ^ es.length * (2 ^ e * m1) + 2 ^ e * (affPair es).2 := by ring
          _ = 3 ^ es.length * (3 * m + 1) + 2 ^ e * (affPair es).2 := by rw [← hm1_eq]
          _ = 2 ^ e * (2 ^ es.sum * M) := hrewrite
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    simp only [List.foldl_cons]
    have hs : syrStep (m, true) e = (m1, true) := by simp [syrStep, hmodd, he1, hdvd, m1]
    rw [hs]
    exact ih m1 M hModd hes hnext

private lemma syrFold_implies_affine (u : List ℕ) :
    ∀ x y : ℕ, u.foldl syrStep (x, true) = (y, true) →
      (∀ e ∈ u, 1 ≤ e) ∧ 3 ^ u.length * x + (affPair u).2 = 2 ^ u.sum * y := by
  induction u with
  | nil =>
    intro x y h
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    subst h
    refine ⟨fun _ hmem => by simp at hmem, ?_⟩
    simp [affPair]
  | cons e es ih =>
    intro x y h
    obtain ⟨_, he1, hdvd, hrest⟩ := syrStep_foldl_cons_spec h
    obtain ⟨hes_pos, hes_aff⟩ := ih ((3 * x + 1) / 2 ^ e) y hrest
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact he1
      · exact hes_pos a hmem
    · rw [affPair_snd_cons, List.length_cons, List.sum_cons, pow_succ', pow_add]
      have hdiv : 2 ^ e * ((3 * x + 1) / 2 ^ e) = 3 * x + 1 := Nat.mul_div_cancel' hdvd
      calc 3 * 3 ^ es.length * x + (3 ^ es.length + 2 ^ e * (affPair es).2)
          = 3 ^ es.length * (3 * x + 1) + 2 ^ e * (affPair es).2 := by ring
        _ = 3 ^ es.length * (2 ^ e * ((3 * x + 1) / 2 ^ e)) + 2 ^ e * (affPair es).2 := by
            conv_lhs => rw [← hdiv]
        _ = 2 ^ e * (3 ^ es.length * ((3 * x + 1) / 2 ^ e) + (affPair es).2) := by ring
        _ = 2 ^ e * (2 ^ es.sum * y) := by rw [hes_aff]
        _ = 2 ^ e * 2 ^ es.sum * y := by ring

private lemma syrFold_prefix_eq :
    ∀ (w1 w2 : List ℕ) (m M : ℕ), M % 2 = 1 →
      w1.length ≤ w2.length →
      w1.foldl syrStep (m, true) = (M, true) →
      w2.foldl syrStep (m, true) = (M, true) →
      w2.take w1.length = w1 ∧ (w2.drop w1.length).foldl syrStep (M, true) = (M, true) := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 m M _ _ h1 h2
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h1
    subst h1
    exact ⟨rfl, h2⟩
  | cons e1 es1 ih =>
    intro w2 m M hModd hlen h1 h2
    cases w2 with
    | nil => simp at hlen
    | cons e2 es2 =>
      obtain ⟨_, _, hdvd1, hrest1⟩ := syrStep_foldl_cons_spec h1
      obtain ⟨_, _, hdvd2, hrest2⟩ := syrStep_foldl_cons_spec h2
      set m1 := (3 * m + 1) / 2 ^ e1
      set m2 := (3 * m + 1) / 2 ^ e2
      have hm1_odd : m1 % 2 = 1 := syrStep_foldl_odd_start es1 hModd hrest1
      have hm2_odd : m2 % 2 = 1 := syrStep_foldl_odd_start es2 hModd hrest2
      have hmul : 2 ^ e1 * m1 = 2 ^ e2 * m2 := by
        rw [Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2]
      obtain ⟨he_eq, hm_eq⟩ := two_pow_mul_odd_inj hm1_odd hm2_odd hmul
      subst he_eq
      rw [← hm_eq] at hrest2
      obtain ⟨htake, hdrop⟩ := ih es2 m1 M hModd (by simpa using hlen) hrest1 hrest2
      exact ⟨by simp [htake], by simpa using hdrop⟩

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1.H2 := by
  classical
  intro M j W c F _ hModd _ _ _ hMnp hFadm hFmass
  let src : List ℕ → ℕ := fun w => (2 ^ w.sum * M - (affPair w).2) / 3 ^ w.length
  have hsrc_spec : ∀ w ∈ F,
      2 ^ (j - W) ≤ src w ∧ src w < 2 ^ j ∧
      w.foldl syrStep (src w, true) = (M, true) := by
    intro w hw
    obtain ⟨hpos, hlo, hhi, hdvd⟩ := hFadm w hw
    change 3 ^ w.length * 2 ^ (j - W) + (affPair w).2 ≤ 2 ^ w.sum * M at hlo
    change 2 ^ w.sum * M < 3 ^ w.length * 2 ^ j + (affPair w).2 at hhi
    change 3 ^ w.length ∣ (2 ^ w.sum * M - (affPair w).2) at hdvd
    have hoff_le : (affPair w).2 ≤ 2 ^ w.sum * M := by omega
    have hmul : 3 ^ w.length * src w = 2 ^ w.sum * M - (affPair w).2 :=
      Nat.mul_div_cancel' hdvd
    have haff : 3 ^ w.length * src w + (affPair w).2 = 2 ^ w.sum * M := by omega
    have h3pos : 0 < 3 ^ w.length := by positivity
    have hlo' : 2 ^ (j - W) ≤ src w := by
      have : 3 ^ w.length * 2 ^ (j - W) ≤ 3 ^ w.length * src w := by omega
      exact Nat.le_of_mul_le_mul_left this h3pos
    have hhi' : src w < 2 ^ j := by
      have : 3 ^ w.length * src w < 3 ^ w.length * 2 ^ j := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    exact ⟨hlo', hhi', affine_implies_syrFold w (src w) M hModd hpos haff⟩
  have hinj : Set.InjOn src (F : Set (List ℕ)) := by
    intro w1 hw1 w2 hw2 heq
    have hf1 := (hsrc_spec w1 hw1).2.2
    have hf2 := (hsrc_spec w2 hw2).2.2
    rw [heq] at hf1
    rcases lt_trichotomy w1.length w2.length with hlt | hlen_eq | hgt
    · exfalso
      obtain ⟨_, hdrop⟩ := syrFold_prefix_eq w1 w2 (src w2) M hModd hlt.le hf1 hf2
      have hne : w2.drop w1.length ≠ [] := by
        intro hnil
        have : (w2.drop w1.length).length = 0 := by rw [hnil]; rfl
        rw [List.length_drop] at this
        omega
      obtain ⟨hpos, haff⟩ := syrFold_implies_affine (w2.drop w1.length) M M hdrop
      exact hMnp (w2.drop w1.length) hne hpos haff
    · obtain ⟨htake, _⟩ := syrFold_prefix_eq w1 w2 (src w2) M hModd hlen_eq.le hf1 hf2
      rw [← htake, hlen_eq, List.take_length]
    · exfalso
      obtain ⟨_, hdrop⟩ := syrFold_prefix_eq w2 w1 (src w2) M hModd hgt.le hf2 hf1
      have hne : w1.drop w2.length ≠ [] := by
        intro hnil
        have : (w1.drop w2.length).length = 0 := by rw [hnil]; rfl
        rw [List.length_drop] at this
        omega
      obtain ⟨hpos, haff⟩ := syrFold_implies_affine (w1.drop w2.length) M M hdrop
      exact hMnp (w1.drop w2.length) hne hpos haff
  let S : Finset ℕ := F.image src
  have hpre : ∀ m ∈ S, ∃ w ∈ F, src w = m := fun m hm => Finset.mem_image.mp hm
  let inv : ℕ → List ℕ := fun m => if hm : m ∈ S then (hpre m hm).choose else []
  have hinv_mem : ∀ m ∈ S, inv m ∈ F ∧ src (inv m) = m := by
    intro m hm
    simp only [inv, dif_pos hm]
    exact (hpre m hm).choose_spec
  have hinv_src : ∀ w ∈ F, inv (src w) = w := by
    intro w hw
    have hm : src w ∈ S := Finset.mem_image_of_mem src hw
    obtain ⟨hmem, hsrc_eq⟩ := hinv_mem (src w) hm
    exact hinj hmem hw hsrc_eq
  refine ⟨S, inv, ?_, ?_⟩
  · intro m hm
    obtain ⟨hwF, hwsrc⟩ := hinv_mem m hm
    have hs := hsrc_spec (inv m) hwF
    rwa [hwsrc] at hs
  · have hsum_eq :
        ∑ m ∈ S, ((3 ^ (inv m).length : ℕ) : ℚ) / ((2 ^ (inv m).sum : ℕ) : ℚ) =
        ∑ w ∈ F, ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ) := by
      dsimp only [S]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hinv_src w hw]
    rw [hsum_eq]
    exact hFmass
