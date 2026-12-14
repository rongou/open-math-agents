import OMAReductions.R_mo_379086_R1

namespace OMA.P_mo_379086_R1_H3

open OMA.S_mo_379086
open DieStopped DieStream DieAnswer DieFinite DieExtinction MeasureTheory Filter
open scoped ENNReal Topology

/-! ## Section 1: Stopped payoff, integer values, and excursion decomposition -/

private lemma pay_append {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (N M s : ℕ) (ω : ℕ → Fin n) :
    pay k f (N + M) s ω =
      pay k f N s ω +
      pay k f M (remaining k N s (initialWord N ω)) (fun j => ω (N + j)) := by
  induction N generalizing s ω with
  | zero =>
    rw [Nat.zero_add]
    simp [pay, remaining, pathPay]
  | succ N ih =>
    rw [Nat.succ_add]
    let v := fun j : ℕ => ω (j + 1)
    change alive s * f ((ω 0).val + 1) + pay k f (N + M) (move k s ((ω 0).val + 1)) v =
      (alive s * f ((ω 0).val + 1) + pay k f N (move k s ((ω 0).val + 1)) v) +
      pay k f M (remaining k N (move k s ((ω 0).val + 1)) (initialWord N v))
        (fun j => ω ((N + 1) + j))
    rw [ih]
    simp only [v, Nat.add_right_comm N 1, add_assoc]

private lemma pay_eq_cash_of_emptyAt {n : ℕ} (k N : ℕ) {ω : ℕ → Fin n}
    (hN : ω ∈ emptyAt k N 1) :
    pay k (gain k) N 1 ω = cash k ω := by
  have hrem : remaining k N 1 (initialWord N ω) = 0 := hN
  obtain ⟨m, hm, _⟩ := OMA.R_mo_379086_R1.terminal_word k N 1 ω hrem
  have hl : lifetime k 1 ω = m := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rw [hm]
      simpa only [ENNReal.ofReal_natCast] using
        (Nat.cast_le.mpr (min_le_right i m) : ((min i m : ℕ) : ℝ≥0∞) ≤ m)
    · have he := le_iSup (fun i => ENNReal.ofReal (pay k (fun _ => 1) i 1 ω)) m
      simpa only [hm m, min_self, ENNReal.ofReal_natCast, lifetime] using he
  have hhit : firstHit k 1 ω = m := by simp [firstHit, hl]
  have hm_le_N : m ≤ N := by
    have h1 : (min (N + m) m : ℝ) = (min N m : ℝ) := by
      have hp := pay_append k (fun _ => 1) N m 1 ω
      rw [hrem] at hp
      have hz : pay k (fun _ => 1) m 0 (fun j => ω (N + j)) = 0 :=
        OMA.R_mo_379086_R1.empty_pay k (fun _ => 1) m _
      rw [hz, add_zero, hm (N + m), hm N] at hp
      exact_mod_cast hp
    have h2 : min (N + m) m = min N m := by exact_mod_cast h1
    rw [min_eq_right (Nat.le_add_left m N)] at h2
    exact h2 ▸ min_le_left N m
  rw [cash, hhit]
  have hrem_m : remaining k m 1 (initialWord m ω) = 0 := by
    by_contra hne
    have hpos : 1 ≤ remaining k m 1 (initialWord m ω) := Nat.pos_of_ne_zero hne
    have hg := OMA.R_mo_379086_R1.guaranteed k 1
      (remaining k m 1 (initialWord m ω)) (initialWord 1 (fun j => ω (m + j)))
    rw [min_eq_left hpos] at hg
    have hp := pay_append k (fun _ => 1) m 1 1 ω
    rw [hm (m + 1), hm m, min_eq_right (Nat.le_succ m), min_self] at hp
    change ((m : ℕ) : ℝ) = ((m : ℕ) : ℝ) + pay k (fun _ => 1) 1
      (remaining k m 1 (initialWord m ω)) (fun j => ω (m + j)) at hp
    push_cast at hg
    change (1 : ℝ) ≤ pay k (fun _ => 1) 1
      (remaining k m 1 (initialWord m ω)) (fun j => ω (m + j)) at hg
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_le_N
  rw [pay_append k (gain k) m d 1 ω, hrem_m]
  have hz : pay k (gain k) d 0 (fun j => ω (m + j)) = 0 :=
    OMA.R_mo_379086_R1.empty_pay k (gain k) d _
  rw [hz, add_zero]

private lemma pathPay_int {n : ℕ} (k N s : ℕ) (w : Word n N) :
    ∃ m : ℤ, pathPay k (gain k) N s w = (m : ℝ) := by
  induction N generalizing s with
  | zero => exact ⟨0, by simp [pathPay]⟩
  | succ N ih =>
    obtain ⟨m₂, hm₂⟩ := ih (move k s ((w 0).val + 1)) (Fin.tail w)
    have h1 : ∃ m₁ : ℤ, alive s * gain k ((w 0).val + 1) = (m₁ : ℝ) := by
      unfold alive gain
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨((w 0).val + 1 : ℕ), by push_cast; ring⟩
      · exact ⟨-(((w 0).val + 1 : ℕ) : ℤ), by push_cast; ring⟩
    obtain ⟨m₁, hm₁⟩ := h1
    refine ⟨m₁ + m₂, ?_⟩
    simp only [pathPay]
    rw [hm₁, hm₂]
    push_cast
    ring

private lemma cash_int {n : ℕ} (k : ℕ) (ω : ℕ → Fin n) :
    ∃ m : ℤ, cash k ω = (m : ℝ) :=
  pathPay_int k (firstHit k 1 ω) 1 (initialWord (firstHit k 1 ω) ω)

private lemma measurableSet_emptyAt {n : ℕ} (k N s : ℕ) :
    MeasurableSet (emptyAt (n := n) k N s) := by
  have hm : Measurable (@initialWord n N) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ((measurable_of_finite (remaining k N s (n := n))).comp hm) (measurableSet_singleton 0)

private lemma measurableSet_terminates {n : ℕ} (k s : ℕ) :
    MeasurableSet (terminates (n := n) k s) :=
  MeasurableSet.iUnion fun N => measurableSet_emptyAt k N s

private def hitAt {n : ℕ} (k : ℕ) : (m s : ℕ) → Word n m → Prop
  | 0, s, _ => s = 0
  | _ + 1, 0, _ => False
  | m + 1, s + 1, u => hitAt k m (s + children k ((u 0).val + 1)) (Fin.tail u)

private instance decidableHitAt {n : ℕ} (k : ℕ) :
    ∀ (m s : ℕ) (u : Word n m), Decidable (hitAt k m s u)
  | 0, s, _ => inferInstanceAs (Decidable (s = 0))
  | _ + 1, 0, _ => isFalse id
  | m + 1, s + 1, u => decidableHitAt k m (s + children k ((u 0).val + 1)) (Fin.tail u)

private def hitTimeWord {n : ℕ} (k : ℕ) : (N s : ℕ) → Word n N → Option (Fin (N + 1))
  | _, 0, _ => some 0
  | 0, _ + 1, _ => none
  | N + 1, s + 1, w =>
      Option.map Fin.succ
        (hitTimeWord k N (s + children k ((w 0).val + 1)) (Fin.tail w))

private def prefixWord {n m N : ℕ} (h : m ≤ N) (w : Word n N) : Word n m :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def suffixWord {n : ℕ} (m M : ℕ) (w : Word n (m + M)) : Word n M :=
  fun j => w ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

private def joinWord {n : ℕ} (m M : ℕ) (u : Word n m) (v : Word n M) : Word n (m + M) :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by omega⟩

private def splitWordEquiv (n m M : ℕ) : Word n (m + M) ≃ Word n m × Word n M where
  toFun w := (prefixWord (Nat.le_add_right m M) w, suffixWord m M w)
  invFun p := joinWord m M p.1 p.2
  left_inv w := by
    funext i
    dsimp only [joinWord, prefixWord, suffixWord]
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨u, v⟩ => by
    apply Prod.ext
    · funext i
      dsimp only [prefixWord, joinWord]
      rw [dif_pos i.isLt]
    · funext j
      dsimp only [suffixWord, joinWord]
      have hnot : ¬(m + j.val < m) := by omega
      rw [dif_neg hnot]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma remaining_mono_s {n : ℕ} (k N : ℕ) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (w : Word n N) :
    remaining k N s₁ w ≤ remaining k N s₂ w := by
  induction N generalizing s₁ s₂ with
  | zero => exact hle
  | succ N ih =>
    have hm : move k s₁ ((w 0).val + 1) ≤ move k s₂ ((w 0).val + 1) := by
      cases s₁ with
      | zero => simp [move]
      | succ s₁' =>
        cases s₂ with
        | zero => omega
        | succ s₂' => simp only [move]; omega
    exact ih hm (Fin.tail w)

private lemma hitTimeWord_isSome_iff {n : ℕ} (k N s : ℕ) (w : Word n N) :
    (hitTimeWord k N s w).isSome ↔ remaining k N s w = 0 := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => simp [hitTimeWord, remaining]
    | succ s => simp [hitTimeWord, remaining]
  | succ N ih =>
    cases s with
    | zero =>
      simp [hitTimeWord, OMA.R_mo_379086_R1.queue_zero]
    | succ s =>
      simp only [hitTimeWord, Option.isSome_map, remaining, move]
      exact ih (s + children k ((w 0).val + 1)) (Fin.tail w)

private lemma hitTimeWord_eq_some_iff {n : ℕ} (k N s : ℕ) (w : Word n N) (i : Fin (N + 1)) :
    hitTimeWord k N s w = some i ↔
      hitAt k i.val s (prefixWord (Nat.le_of_lt_succ i.isLt) w) := by
  induction N generalizing s with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    cases s with
    | zero => simp [hitTimeWord, hitAt]
    | succ s => simp [hitTimeWord, hitAt]
  | succ N ih =>
    cases s with
    | zero =>
      by_cases hi : i = 0
      · subst hi; simp [hitTimeWord, hitAt]
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        exact ⟨fun h => False.elim (Fin.succ_ne_zero j (Option.some.inj h).symm),
          fun h => False.elim h⟩
    | succ s =>
      by_cases hi : i = 0
      · subst hi
        constructor
        · simp only [hitTimeWord, Option.map_eq_some_iff]
          rintro ⟨j, _, hsucc⟩
          exact False.elim (Fin.succ_ne_zero j hsucc)
        · intro h0
          simp only [Fin.val_zero, hitAt] at h0
          exact False.elim (Nat.succ_ne_zero s h0)
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        simp only [hitTimeWord, Option.map_eq_some_iff]
        have hinj : ∀ a : Fin (N + 1), a.succ = j.succ ↔ a = j :=
          fun a => ⟨Fin.succ_inj.mp, fun h => h ▸ rfl⟩
        simp only [hinj, exists_eq_right]
        rw [ih (s + children k ((w 0).val + 1)) (Fin.tail w) j]
        have htail_pref :
            Fin.tail (prefixWord (Nat.le_of_lt_succ j.succ.isLt) w) =
              prefixWord (Nat.le_of_lt_succ j.isLt) (Fin.tail w) := by
          funext r
          rfl
        simp only [Fin.val_succ, hitAt, prefixWord, htail_pref]
        rfl

private lemma joinWord_hitAt_props {n : ℕ} (k : ℕ) (f : ℕ → ℝ) :
    ∀ (m M s₁ s₂ : ℕ) (u : Word n m) (v : Word n M),
      hitAt k m s₁ u →
      remaining k (m + M) (s₁ + s₂) (joinWord m M u v) = remaining k M s₂ v ∧
      pathPay k f (m + M) (s₁ + s₂) (joinWord m M u v) =
        pathPay k f m s₁ u + pathPay k f M s₂ v
  | 0, M, s₁, s₂, u, v, hhit => by
      change s₁ = 0 at hhit
      subst hhit
      have heq_len : 0 + M = M := Nat.zero_add M
      have hcast : ∀ (N' : ℕ) (h : N' = M) (w : Word n N'),
          remaining k N' (0 + s₂) w = remaining k M s₂ (fun j => w ⟨j.val, by omega⟩) ∧
          pathPay k f N' (0 + s₂) w = pathPay k f M s₂ (fun j => w ⟨j.val, by omega⟩) := by
        rintro N' rfl w
        rw [Nat.zero_add]
        exact ⟨rfl, rfl⟩
      obtain ⟨hr, hp⟩ := hcast (0 + M) heq_len (joinWord 0 M u v)
      have hjv : (fun j : Fin M => joinWord 0 M u v ⟨j.val, by omega⟩) = v := by
        funext j
        dsimp only [joinWord]
        have hnot : ¬(j.val < 0) := Nat.not_lt_zero _
        rw [dif_neg hnot]
        congr 1
      rw [hjv] at hr hp
      have hp0 : pathPay k f 0 0 u = 0 := rfl
      rw [hp0, zero_add (pathPay k f M s₂ v)]
      exact ⟨hr, hp⟩
  | _ + 1, _, 0, _, _, _, hhit => False.elim hhit
  | m + 1, M, s + 1, s₂, u, v, hhit => by
      have heq_add : (m + 1) + M = (m + M) + 1 := Nat.succ_add m M
      let x := (u 0).val + 1
      have h0 : (joinWord (m + 1) M u v 0).val + 1 = x := by
        have hz0 : (0 : Fin (m + 1 + M)).val < m + 1 := by simp
        have hfin0 : (⟨(0 : Fin (m + 1 + M)).val, hz0⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
        dsimp only [joinWord, x]
        rw [dif_pos hz0, hfin0]
      have hmove : move k ((s + 1) + s₂) x = (s + children k x) + s₂ := by
        rw [Nat.succ_add]
        dsimp only [move]
        omega
      let w_step : Word n (m + 1 + M) := joinWord (m + 1) M u v
      have hrem_step :
          remaining k (m + 1 + M) ((s + 1) + s₂) w_step =
            remaining k (m + M) ((s + children k x) + s₂) (joinWord m M (Fin.tail u) v) := by
        have hcast : ∀ (N' L : ℕ) (h : N' = L + 1) (w : Word n N'),
            remaining k N' ((s + 1) + s₂) w =
              remaining k L (move k ((s + 1) + s₂) ((w ⟨0, by omega⟩).val + 1))
                (fun i : Fin L => w ⟨i.val + 1, by omega⟩) := by
          rintro N' L rfl w
          rfl
        have h0_fin : (⟨0, by omega⟩ : Fin (m + 1 + M)) = 0 := Fin.ext (by simp)
        rw [hcast (m + 1 + M) (m + M) heq_add w_step, h0_fin, h0, hmove]
        congr 1
        funext i
        dsimp only [w_step, joinWord, Fin.tail]
        by_cases hi : i.val < m
        · have hi1 : i.val + 1 < m + 1 := Nat.succ_lt_succ hi
          rw [dif_pos hi1, dif_pos hi]
          rfl
        · have hi1 : ¬(i.val + 1 < m + 1) := by omega
          rw [dif_neg hi1, dif_neg hi]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hpay_step :
          pathPay k f (m + 1 + M) ((s + 1) + s₂) w_step =
            f x + pathPay k f (m + M) ((s + children k x) + s₂) (joinWord m M (Fin.tail u) v) := by
        have hcast : ∀ (N' L : ℕ) (h : N' = L + 1) (w : Word n N'),
            pathPay k f N' ((s + 1) + s₂) w =
              alive ((s + 1) + s₂) * f ((w ⟨0, by omega⟩).val + 1) +
                pathPay k f L (move k ((s + 1) + s₂) ((w ⟨0, by omega⟩).val + 1))
                  (fun i : Fin L => w ⟨i.val + 1, by omega⟩) := by
          rintro N' L rfl w
          rfl
        have h0_fin : (⟨0, by omega⟩ : Fin (m + 1 + M)) = 0 := Fin.ext (by simp)
        rw [hcast (m + 1 + M) (m + M) heq_add w_step, h0_fin, h0, hmove]
        have halive : alive ((s + 1) + s₂) = 1 := by
          rw [Nat.succ_add]; simp [alive]
        rw [halive, one_mul]
        congr 2
        funext i
        dsimp only [w_step, joinWord, Fin.tail]
        by_cases hi : i.val < m
        · have hi1 : i.val + 1 < m + 1 := Nat.succ_lt_succ hi
          rw [dif_pos hi1, dif_pos hi]
          rfl
        · have hi1 : ¬(i.val + 1 < m + 1) := by omega
          rw [dif_neg hi1, dif_neg hi]
          congr 1; exact Fin.ext (by dsimp; omega)
      obtain ⟨ih_r, ih_p⟩ := joinWord_hitAt_props k f m M (s + children k x) s₂ (Fin.tail u) v hhit
      rw [hrem_step, ih_r, hpay_step, ih_p]
      refine ⟨rfl, ?_⟩
      simp only [pathPay, alive, Nat.succ_ne_zero, if_false, one_mul, move]
      dsimp only [x]
      ring

private lemma fiber_sum_split {α : Type} [AddCommMonoid α] {n : ℕ}
    (k N s₁ s₂ : ℕ) (F : ℝ → α) :
    (∑ w : Word n N,
      if remaining k N (s₁ + s₂) w = 0 then
        F (pathPay k (gain k) N (s₁ + s₂) w)
      else 0) =
    ∑ m ∈ Finset.range (N + 1),
      ∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then
          F (pathPay k (gain k) m s₁ u + pathPay k (gain k) (N - m) s₂ v)
        else 0 := by
  classical
  let S : Finset (Word n N) := Finset.univ.filter fun w => remaining k N (s₁ + s₂) w = 0
  have hS_sum :
      (∑ w : Word n N,
        if remaining k N (s₁ + s₂) w = 0 then
          F (pathPay k (gain k) N (s₁ + s₂) w)
        else 0) =
      ∑ w ∈ S, F (pathPay k (gain k) N (s₁ + s₂) w) := by
    rw [Finset.sum_filter]
  rw [hS_sum]
  let idxOf : Word n N → Fin (N + 1) := fun w =>
    (hitTimeWord k N s₁ w).getD 0
  have hmaps : ∀ w ∈ S, idxOf w ∈ (Finset.univ : Finset (Fin (N + 1))) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  let m := i.val
  have hm_le : m ≤ N := Nat.le_of_lt_succ i.isLt
  have hadd : m + (N - m) = N := Nat.add_sub_of_le hm_le
  have hfiber :
      (∑ w ∈ S.filter (fun w => idxOf w = i), F (pathPay k (gain k) N (s₁ + s₂) w)) =
      ∑ w : Word n N,
        if hitTimeWord k N s₁ w = some i ∧ remaining k N (s₁ + s₂) w = 0 then
          F (pathPay k (gain k) N (s₁ + s₂) w)
        else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, idxOf]
    constructor
    · rintro ⟨hrem, hidx⟩
      have hrem1 : remaining k N s₁ w = 0 :=
        Nat.eq_zero_of_le_zero
          (hrem ▸ remaining_mono_s k N (Nat.le_add_right s₁ s₂) w)
      have hsome := (hitTimeWord_isSome_iff k N s₁ w).mpr hrem1
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
      rw [hj, Option.getD_some] at hidx
      subst hidx
      exact ⟨hj, hrem⟩
    · rintro ⟨hj, hrem⟩
      rw [hj, Option.getD_some]
      exact ⟨hrem, rfl⟩
  rw [hfiber]
  let castEquiv : Word n (m + (N - m)) ≃ Word n N :=
    Equiv.piCongrLeft' (fun _ => Fin n) (finCongr hadd)
  rw [← castEquiv.sum_comp]
  have hcast_term (w₀ : Word n (m + (N - m))) :
      (if hitTimeWord k N s₁ (castEquiv w₀) = some i ∧
          remaining k N (s₁ + s₂) (castEquiv w₀) = 0 then
        F (pathPay k (gain k) N (s₁ + s₂) (castEquiv w₀))
      else 0) =
      if hitAt k m s₁ (prefixWord (Nat.le_add_right m (N - m)) w₀) ∧
          remaining k (m + (N - m)) (s₁ + s₂) w₀ = 0 then
        F (pathPay k (gain k) (m + (N - m)) (s₁ + s₂) w₀)
      else 0 := by
    simp only [hitTimeWord_eq_some_iff]
    have hgen : ∀ (L : ℕ) (hL : m + (N - m) = L) (hmL : m ≤ L),
        let ce : Word n (m + (N - m)) ≃ Word n L :=
          Equiv.piCongrLeft' (fun _ => Fin n) (finCongr hL)
        prefixWord hmL (ce w₀) = prefixWord (Nat.le_add_right m (N - m)) w₀ ∧
        remaining k L (s₁ + s₂) (ce w₀) = remaining k (m + (N - m)) (s₁ + s₂) w₀ ∧
        pathPay k (gain k) L (s₁ + s₂) (ce w₀) =
          pathPay k (gain k) (m + (N - m)) (s₁ + s₂) w₀ := by
      rintro L rfl hmL
      intro ce
      have hce : ce w₀ = w₀ := by
        funext r; dsimp only [ce]; simp
      rw [hce]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hgen N hadd (Nat.le_of_lt_succ i.isLt)
    dsimp only [castEquiv, m] at hp1 hp2 hp3 ⊢
    simp only [hp1, hp2, hp3]
  simp_rw [hcast_term]
  rw [← (splitWordEquiv n m (N - m)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hpref : prefixWord (Nat.le_add_right m (N - m))
      ((splitWordEquiv n m (N - m)).symm (u, v)) = u :=
    congrArg Prod.fst ((splitWordEquiv n m (N - m)).apply_symm_apply (u, v))
  change (if hitAt k m s₁ (prefixWord (Nat.le_add_right m (N - m))
        ((splitWordEquiv n m (N - m)).symm (u, v))) ∧
      remaining k (m + (N - m)) (s₁ + s₂) (joinWord m (N - m) u v) = 0 then
      F (pathPay k (gain k) (m + (N - m)) (s₁ + s₂) (joinWord m (N - m) u v)) else 0) = _
  rw [hpref]
  by_cases hhit : hitAt k m s₁ u
  · obtain ⟨hr, hp⟩ := joinWord_hitAt_props k (gain k) m (N - m) s₁ s₂ u v hhit
    dsimp only [m] at hr hp hhit ⊢
    rw [hr, hp]
  · dsimp only [m] at hhit ⊢
    simp [hhit]

private noncomputable def pHit (n k m s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ m * ∑ u : Word n m, if hitAt k m s u then (1 : ℝ) else 0

private noncomputable def pCum (n k N s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ N * ∑ w : Word n N, if remaining k N s w = 0 then (1 : ℝ) else 0

private lemma pCum_zero_s (n k M : ℕ) (hn : 0 < n) : pCum n k M 0 = 1 := by
  unfold pCum
  simp_rw [OMA.R_mo_379086_R1.queue_zero, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero M hn_ne)]

private lemma pow_inv_split (n N m : ℕ) (hm : m ≤ N) :
    ((n : ℝ)⁻¹) ^ N = ((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m) := by
  rw [← pow_add, Nat.add_sub_of_le hm]

private lemma pCum_eq_sum_pHit (n k N s : ℕ) (hn : 0 < n) :
    pCum n k N s = ∑ m ∈ Finset.range (N + 1), pHit n k m s := by
  have h0 : s + 0 = s := Nat.add_zero s
  rw [← h0]
  unfold pCum
  have hsp := fiber_sum_split (n := n) k N s 0 (fun _ => (1 : ℝ))
  rw [hsp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [pow_inv_split n N m hm_le]
  have hp0 := pCum_zero_s n k (N - m) hn
  unfold pCum at hp0
  have hprod :
      (∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s u ∧ remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0) =
      (∑ u : Word n m, if hitAt k m s u then (1 : ℝ) else 0) *
        (∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : hitAt k m s u <;> by_cases h2 : remaining k (N - m) 0 v = 0 <;>
      simp [h1, h2]
  rw [hprod]
  calc (((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m)) *
        ((∑ u : Word n m, if hitAt k m s u then (1 : ℝ) else 0) *
          (∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0))
      = pHit n k m s *
          (((n : ℝ)⁻¹) ^ (N - m) *
            ∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0) := by
          unfold pHit; ring
    _ = pHit n k m s * 1 := by rw [hp0]
    _ = pHit n k m s := mul_one _

private lemma pCum_eq_empty_prob {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    pCum n k N s = (law n).real (emptyAt k N s) :=
  (OMA.R_mo_379086_R1.empty_probability hn k N s).symm

private lemma pCum_le_one {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    pCum n k N s ≤ 1 := by
  let := OMA.R_mo_379086_R1.atomProb n hn
  have : IsProbabilityMeasure (law n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  rw [pCum_eq_empty_prob hn]
  exact measureReal_le_one

private lemma pHit_nonneg (n k m s : ℕ) : 0 ≤ pHit n k m s := by
  unfold pHit
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma tendsto_pCum_3_2 (s : ℕ) :
    Tendsto (fun N => pCum 3 2 N s) atTop (𝓝 1) := by
  have hn : 0 < 3 := by norm_num
  have hk : 2 ≤ 3 := by norm_num
  have h1 : 1 ≤ 2 := by norm_num
  have hq : q 3 2 = 1 := (OMA.R_mo_379086_R1.q_criterion h1 hk).mpr (by omega)
  let := OMA.R_mo_379086_R1.atomProb 3 hn
  have : IsProbabilityMeasure (law 3) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hm := tendsto_measure_iUnion_atTop (μ := law 3)
    (OMA.R_mo_379086_R1.empty_increasing (n := 3) 2 s)
  let P := (law 3).real (terminates 2 s)
  have hlim : Tendsto (fun N => pCum 3 2 N s) atTop (𝓝 P) := by
    have h1' : Tendsto (fun N => (law 3).real (emptyAt 2 N s)) atTop (𝓝 P) :=
      (ENNReal.continuousAt_toReal (measure_ne_top (law 3) _)).tendsto.comp hm
    exact h1'.congr fun N => (pCum_eq_empty_prob hn 2 N s).symm
  suffices hP1 : P = 1 by rwa [hP1] at hlim
  apply le_antisymm measureReal_le_one
  have hpos_t : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have hby (j : ℕ) : (byDepth 3 2 j) ^ s ≤ P := by
    let A : ℝ → ℕ → ℝ := fun t i => (fun x : ℝ => t * pgf 3 2 x)^[i] 0
    have hc (i : ℕ) : Continuous (fun t => A t i ^ s) := by
      have hcA : Continuous (fun t => A t i) := by
        induction i with
        | zero => exact continuous_const
        | succ i ih =>
          have eqn (t : ℝ) : A t (i + 1) = t * pgf 3 2 (A t i) :=
            Function.iterate_succ_apply' ..
          simp_rw [eqn]
          exact continuous_id.mul
            ((show Continuous (pgf 3 2) by unfold pgf; fun_prop).comp ih)
      exact hcA.pow s
    have hA1 : A 1 j ^ s = byDepth 3 2 j ^ s := by simp [A, byDepth, generation]
    rw [← hA1]
    have hlimA : Tendsto (fun t => A t j ^ s) (𝓝[<] (1 : ℝ)) (𝓝 (A 1 j ^ s)) :=
      (hc j).continuousAt.continuousWithinAt
    refine le_of_tendsto hlimA ?_
    filter_upwards [hpos_t, self_mem_nhdsWithin] with t ht0 ht1
    obtain ⟨r, hr, hfix⟩ := OMA.R_mo_379086_R1.discounted_root hn hk ⟨ht0.le, ht1.le⟩
    have hb (i : ℕ) : 0 ≤ A t i ∧ A t i ≤ r := by
      induction i with
      | zero => exact ⟨le_rfl, hr.1⟩
      | succ i ih =>
        rw [show A t (i + 1) = t * pgf 3 2 (A t i) from Function.iterate_succ_apply' ..]
        refine ⟨mul_nonneg ht0.le ?_,
          (mul_le_mul_of_nonneg_left (OMA.R_mo_379086_R1.pgf_mono ih.1 ih.2) ht0.le).trans_eq hfix⟩
        unfold pgf
        exact div_nonneg
          (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg ih.1 _))
          (by positivity)
    have hpow_le : A t j ^ s ≤ r ^ s := pow_le_pow_left₀ (hb j).1 (hb j).2 s
    refine hpow_le.trans ?_
    have htl : Tendsto (fun N : ℕ => P + t ^ N) atTop (𝓝 (P + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1)
    rw [add_zero] at htl
    refine ge_of_tendsto' htl fun N => ?_
    have hsw := (OMA.R_mo_379086_R1.extinction_sandwich hn hk ht0.le ht1.le hr.1 hr.2 hfix N s).1
    exact hsw.trans (add_le_add_left
      (measureReal_mono (μ := law 3)
        (Set.subset_iUnion (fun m => emptyAt 2 m s) N) (measure_ne_top _ _)) _)
  have hb_bdd : BddAbove (Set.range (byDepth 3 2)) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact (OMA.R_mo_379086_R1.depth_bounds hn hk j).2⟩
  have hm_d : Monotone (byDepth 3 2) := by
    refine monotone_nat_of_le_succ fun j => ?_
    induction j with
    | zero => exact (OMA.R_mo_379086_R1.depth_bounds hn hk 1).1
    | succ j ih =>
      rw [OMA.R_mo_379086_R1.depth_step 3 2 (j + 1),
        OMA.R_mo_379086_R1.depth_step 3 2 j]
      exact OMA.R_mo_379086_R1.pgf_mono
        (OMA.R_mo_379086_R1.depth_bounds hn hk j).1
        (by simpa only [← OMA.R_mo_379086_R1.depth_step] using ih)
  have hlim_d : Tendsto (fun j => byDepth 3 2 j ^ s) atTop (𝓝 ((q 3 2) ^ s)) :=
    (tendsto_atTop_ciSup hm_d hb_bdd).pow s
  rw [hq, one_pow] at hlim_d
  exact le_of_tendsto' hlim_d hby

private lemma terminates_3_2_ae : ∀ᵐ ω ∂law 3, ω ∈ terminates 2 1 := by
  have hn : 0 < 3 := by norm_num
  have hk : 2 ≤ 3 := by norm_num
  have h1 : 1 ≤ 2 := by norm_num
  let := OMA.R_mo_379086_R1.atomProb 3 hn
  have : IsProbabilityMeasure (law 3) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hprob1 : (law 3).real (terminates 2 1) = 1 := by
    rw [OMA.R_mo_379086_R1.termination_probability hn hk]
    exact (OMA.R_mo_379086_R1.q_criterion h1 hk).mpr (by omega)
  rw [ae_iff]
  change (law 3) (terminates 2 1)ᶜ = 0
  have htot := measure_add_measure_compl (μ := law 3) (measurableSet_terminates (n := 3) 2 1)
  rw [measure_univ] at htot
  have h1_enn : (law 3) (terminates 2 1) = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp hprob1
  rw [h1_enn] at htot
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero]; exact htot)

/-! ## Section 2: Characteristic function and cubic functional equation -/

private noncomputable def cexpI (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩

private lemma cexpI_zero : cexpI 0 = 1 := by
  apply Complex.ext <;> simp [cexpI]

private lemma cexpI_add (x y : ℝ) : cexpI (x + y) = cexpI x * cexpI y := by
  apply Complex.ext
  · simp [cexpI, Real.cos_add]
  · simp [cexpI, Real.sin_add]; ring

private lemma norm_cexpI (x : ℝ) : ‖cexpI x‖ = 1 := by
  rw [Complex.norm_def]
  have hsq : Complex.normSq (cexpI x) = 1 := by
    simp only [Complex.normSq_mk, cexpI, ← sq]
    exact Real.cos_sq_add_sin_sq x
  rw [hsq, Real.sqrt_one]

private noncomputable def phiHit (θ : ℝ) (m s : ℕ) : ℂ :=
  ((((3 : ℝ)⁻¹) ^ m : ℝ) : ℂ) *
    ∑ u : Word 3 m, if hitAt 2 m s u then cexpI (θ * pathPay 2 (gain 2) m s u) else 0

private noncomputable def phiCum (θ : ℝ) (N s : ℕ) : ℂ :=
  ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) *
    ∑ w : Word 3 N, if remaining 2 N s w = 0 then cexpI (θ * pathPay 2 (gain 2) N s w) else 0

private noncomputable def phi (θ : ℝ) : ℂ :=
  ⟨∫ ω, Real.cos (θ * cash 2 ω) ∂law 3, ∫ ω, Real.sin (θ * cash 2 ω) ∂law 3⟩

private lemma norm_phiHit_le (θ : ℝ) (m s : ℕ) : ‖phiHit θ m s‖ ≤ pHit 3 2 m s := by
  unfold phiHit pHit
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  split_ifs
  · rw [norm_cexpI]
  · simp

private lemma norm_phiCum_le (θ : ℝ) (N s : ℕ) : ‖phiCum θ N s‖ ≤ pCum 3 2 N s := by
  unfold phiCum pCum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs
  · rw [norm_cexpI]
  · simp

private lemma phiCum_zero_s (θ : ℝ) (M : ℕ) : phiCum θ M 0 = 1 := by
  unfold phiCum
  simp_rw [OMA.R_mo_379086_R1.queue_zero, OMA.R_mo_379086_R1.empty_pay, mul_zero,
    cexpI_zero, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  push_cast
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero M h3)]

private lemma phiCum_add (θ : ℝ) (N s₁ s₂ : ℕ) :
    phiCum θ N (s₁ + s₂) =
      ∑ m ∈ Finset.range (N + 1), phiHit θ m s₁ * phiCum θ (N - m) s₂ := by
  unfold phiCum
  have hsp := fiber_sum_split (n := 3) 2 N s₁ s₂ (fun a => cexpI (θ * a))
  rw [hsp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hpow : ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) =
      ((((3 : ℝ)⁻¹) ^ m : ℝ) : ℂ) * ((((3 : ℝ)⁻¹) ^ (N - m) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_add, Nat.add_sub_of_le hm_le]
  rw [hpow]
  unfold phiHit
  have hprod :
      (∑ u : Word 3 m, ∑ v : Word 3 (N - m),
        if hitAt 2 m s₁ u ∧ remaining 2 (N - m) s₂ v = 0 then
          cexpI (θ * (pathPay 2 (gain 2) m s₁ u + pathPay 2 (gain 2) (N - m) s₂ v))
        else 0) =
      (∑ u : Word 3 m, if hitAt 2 m s₁ u then cexpI (θ * pathPay 2 (gain 2) m s₁ u) else 0) *
        (∑ v : Word 3 (N - m),
          if remaining 2 (N - m) s₂ v = 0 then
            cexpI (θ * pathPay 2 (gain 2) (N - m) s₂ v)
          else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : hitAt 2 m s₁ u <;> by_cases h2 : remaining 2 (N - m) s₂ v = 0
    · simp only [h1, h2, and_self, if_true]
      rw [mul_add, cexpI_add]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hprod]
  ring

private lemma phiCum_eq_sum_phiHit (θ : ℝ) (N s : ℕ) :
    phiCum θ N s = ∑ m ∈ Finset.range (N + 1), phiHit θ m s := by
  have h := phiCum_add θ N s 0
  rw [Nat.add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [phiCum_zero_s θ (N - m), mul_one]

private lemma tendsto_phiCum_one (θ : ℝ) :
    Tendsto (fun N => phiCum θ N 1) atTop (𝓝 (phi θ)) := by
  have hn : 0 < 3 := by norm_num
  let := OMA.R_mo_379086_R1.atomProb 3 hn
  have : IsProbabilityMeasure (law 3) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hre : Tendsto (fun N => (phiCum θ N 1).re) atTop (𝓝 (phi θ).re) := by
    let gRe : ∀ N, Word 3 N → ℝ := fun N w =>
      if remaining 2 N 1 w = 0 then Real.cos (θ * pathPay 2 (gain 2) N 1 w) else 0
    have hre_eq (N : ℕ) : (phiCum θ N 1).re = ∫ ω, gRe N (initialWord N ω) ∂law 3 := by
      rw [OMA.R_mo_379086_R1.wordIntegral 3 N hn (gRe N)]
      unfold phiCum gRe
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> rfl
    simp_rw [hre_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (OMA.R_mo_379086_R1.cylinder_integrable hn N (gRe N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N => ae_of_all _ fun ω => ?_)
      ?_
    · dsimp only [gRe]
      split_ifs
      · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      · norm_num
    · filter_upwards [terminates_3_2_ae] with ω hω
      obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hω
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have hrem : remaining 2 N 1 (initialWord N ω) = 0 :=
        OMA.R_mo_379086_R1.empty_increasing 2 1 hN hN₀
      dsimp only [gRe]
      rw [if_pos hrem]
      have hpay_eq : pathPay 2 (gain 2) N 1 (initialWord N ω) = cash 2 ω :=
        pay_eq_cash_of_emptyAt 2 N hrem
      rw [hpay_eq]
  have him : Tendsto (fun N => (phiCum θ N 1).im) atTop (𝓝 (phi θ).im) := by
    let gIm : ∀ N, Word 3 N → ℝ := fun N w =>
      if remaining 2 N 1 w = 0 then Real.sin (θ * pathPay 2 (gain 2) N 1 w) else 0
    have him_eq (N : ℕ) : (phiCum θ N 1).im = ∫ ω, gIm N (initialWord N ω) ∂law 3 := by
      rw [OMA.R_mo_379086_R1.wordIntegral 3 N hn (gIm N)]
      unfold phiCum gIm
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> rfl
    simp_rw [him_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (OMA.R_mo_379086_R1.cylinder_integrable hn N (gIm N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N => ae_of_all _ fun ω => ?_)
      ?_
    · dsimp only [gIm]
      split_ifs
      · rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
      · norm_num
    · filter_upwards [terminates_3_2_ae] with ω hω
      obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hω
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have hrem : remaining 2 N 1 (initialWord N ω) = 0 :=
        OMA.R_mo_379086_R1.empty_increasing 2 1 hN hN₀
      dsimp only [gIm]
      rw [if_pos hrem]
      have hpay_eq : pathPay 2 (gain 2) N 1 (initialWord N ω) = cash 2 ω :=
        pay_eq_cash_of_emptyAt 2 N hrem
      rw [hpay_eq]
  have hcomb :
      Tendsto (fun N => (((phiCum θ N 1).re : ℝ) : ℂ) + (((phiCum θ N 1).im : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 ((((phi θ).re : ℝ) : ℂ) + (((phi θ).im : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  rw [Complex.re_add_im (phi θ)] at hcomb
  exact hcomb.congr fun N => Complex.re_add_im (phiCum θ N 1)

private lemma norm_phi_le_one (θ : ℝ) : ‖phi θ‖ ≤ 1 := by
  have hlim : Tendsto (fun N => ‖phiCum θ N 1‖) atTop (𝓝 ‖phi θ‖) :=
    (tendsto_phiCum_one θ).norm
  refine le_of_tendsto' hlim fun N => ?_
  exact (norm_phiCum_le θ N 1).trans (pCum_le_one (by norm_num) 2 N 1)

private lemma tendsto_phiCum_add (θ : ℝ) {s₁ s₂ : ℕ} {L₁ L₂ : ℂ}
    (h₁ : Tendsto (fun N => phiCum θ N s₁) atTop (𝓝 L₁))
    (h₂ : Tendsto (fun N => phiCum θ N s₂) atTop (𝓝 L₂)) :
    Tendsto (fun N => phiCum θ N (s₁ + s₂)) atTop (𝓝 (L₁ * L₂)) := by
  have hn : 0 < 3 := by norm_num
  have hp₁ := tendsto_pCum_3_2 s₁
  have hL₂_le : ‖L₂‖ ≤ 1 := by
    refine le_of_tendsto' h₂.norm fun N => ?_
    exact (norm_phiCum_le θ N s₂).trans (pCum_le_one hn 2 N s₂)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hp₁ (ε / 6) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h₁ (ε / 6) (by positivity)
  let K := max K₁ K₂
  have hpK : 1 - pCum 3 2 K s₁ < ε / 6 := by
    have hle : pCum 3 2 K s₁ ≤ 1 := pCum_le_one hn 2 K s₁
    have hd := hK₁ K (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  have hphiK : ‖phiCum θ K s₁ - L₁‖ < ε / 6 := by
    simpa only [dist_eq_norm] using hK₂ K (le_max_right _ _)
  let pref : ℕ → ℂ := fun N =>
    ∑ m ∈ Finset.range (K + 1), phiHit θ m s₁ * phiCum θ (N - m) s₂
  let prefLim : ℂ := phiCum θ K s₁ * L₂
  have hpref_lim : Tendsto pref atTop (𝓝 prefLim) := by
    have hsum_lim :
        Tendsto pref atTop
          (𝓝 (∑ m ∈ Finset.range (K + 1), phiHit θ m s₁ * L₂)) := by
      refine tendsto_finsetSum _ fun m _ => ?_
      have hsub : Tendsto (fun N : ℕ => N - m) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h m)
          (fun b => ⟨b + m, by omega⟩)
      exact (h₂.comp hsub).const_mul _
    have heq_lim : (∑ m ∈ Finset.range (K + 1), phiHit θ m s₁ * L₂) = prefLim := by
      rw [← Finset.sum_mul, ← phiCum_eq_sum_phiHit θ K s₁]
    rwa [heq_lim] at hsum_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpref_lim (ε / 6) (by positivity)
  refine ⟨max K N₀, fun N hN => ?_⟩
  have hNK : K ≤ N := (le_max_left K N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right K N₀).trans hN
  have hpref_close : ‖pref N - prefLim‖ < ε / 6 := by
    simpa only [dist_eq_norm] using hN₀ N hNN₀
  have hsplit : phiCum θ N (s₁ + s₂) =
      pref N +
        ∑ j ∈ Finset.range (N - K),
          phiHit θ (K + 1 + j) s₁ * phiCum θ (N - (K + 1 + j)) s₂ := by
    rw [phiCum_add θ N s₁ s₂]
    have hlen : N + 1 = (K + 1) + (N - K) := by omega
    rw [hlen, Finset.sum_range_add]
  let tail : ℂ :=
    ∑ j ∈ Finset.range (N - K),
      phiHit θ (K + 1 + j) s₁ * phiCum θ (N - (K + 1 + j)) s₂
  have htail_bd : ‖tail‖ ≤ 1 - pCum 3 2 K s₁ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le :
        (∑ j ∈ Finset.range (N - K),
          ‖phiHit θ (K + 1 + j) s₁ * phiCum θ (N - (K + 1 + j)) s₂‖) ≤
        ∑ j ∈ Finset.range (N - K), pHit 3 2 (K + 1 + j) s₁ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      have h1' := norm_phiHit_le θ (K + 1 + j) s₁
      have h2' : ‖phiCum θ (N - (K + 1 + j)) s₂‖ ≤ 1 :=
        (norm_phiCum_le θ _ s₂).trans (pCum_le_one hn 2 _ s₂)
      exact (mul_le_mul h1' h2' (norm_nonneg _) (pHit_nonneg 3 2 _ _)).trans (by linarith)
    refine hterm_le.trans ?_
    have hp_split : pCum 3 2 N s₁ =
        pCum 3 2 K s₁ + ∑ j ∈ Finset.range (N - K), pHit 3 2 (K + 1 + j) s₁ := by
      rw [pCum_eq_sum_pHit 3 2 N s₁ hn, pCum_eq_sum_pHit 3 2 K s₁ hn]
      have hlen : N + 1 = (K + 1) + (N - K) := by omega
      rw [hlen, Finset.sum_range_add]
    have hpN_le : pCum 3 2 N s₁ ≤ 1 := pCum_le_one hn 2 N s₁
    linarith
  have hprefLim_close : ‖prefLim - L₁ * L₂‖ ≤ ‖phiCum θ K s₁ - L₁‖ := by
    have hrew : prefLim - L₁ * L₂ = (phiCum θ K s₁ - L₁) * L₂ := by
      dsimp only [prefLim]; ring
    rw [hrew, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hL₂_le
  rw [dist_eq_norm, hsplit]
  change ‖(pref N + tail) - L₁ * L₂‖ < ε
  have htri : ‖(pref N + tail) - L₁ * L₂‖ ≤
      ‖pref N - prefLim‖ + ‖tail‖ + ‖prefLim - L₁ * L₂‖ := by
    have hrew : (pref N + tail) - L₁ * L₂ =
        (pref N - prefLim) + tail + (prefLim - L₁ * L₂) := by ring
    rw [hrew]
    linarith [norm_add_le (pref N - prefLim + tail) (prefLim - L₁ * L₂),
      norm_add_le (pref N - prefLim) tail]
  linarith

private lemma tendsto_phiCum_pow (θ : ℝ) (s : ℕ) :
    Tendsto (fun N => phiCum θ N s) atTop (𝓝 (phi θ ^ s)) := by
  induction s with
  | zero =>
    simp only [pow_zero, phiCum_zero_s]
    exact tendsto_const_nhds
  | succ s ih =>
    rw [pow_succ]
    exact tendsto_phiCum_add θ ih (tendsto_phiCum_one θ)

private lemma phiCum_step_one (θ : ℝ) (N : ℕ) :
    (3 : ℂ) * phiCum θ (N + 1) 1 =
      cexpI θ + cexpI (2 * θ) + cexpI (-3 * θ) * phiCum θ N 3 := by
  classical
  unfold phiCum
  let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin 3)
  have htail (x : Fin 3) (w : Word 3 N) : Fin.tail (e (x, w)) = w := Fin.tail_cons _ _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hinner (x : Fin 3) :
      (∑ w : Word 3 N,
        if remaining 2 (N + 1) 1 (e (x, w)) = 0 then
          cexpI (θ * pathPay 2 (gain 2) (N + 1) 1 (e (x, w)))
        else 0) =
      cexpI (θ * gain 2 (x.val + 1)) *
        (∑ w : Word 3 N,
          if remaining 2 N (children 2 (x.val + 1)) w = 0 then
            cexpI (θ * pathPay 2 (gain 2) N (children 2 (x.val + 1)) w)
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [e, Fin.consEquiv_apply, remaining, pathPay, Fin.cons_zero, htail,
      move, Nat.zero_add, alive, one_ne_zero, if_false, one_mul]
    by_cases hr : remaining 2 N (children 2 (x.val + 1)) w = 0
    · simp only [hr, if_true]
      rw [mul_add, cexpI_add]
    · simp [hr]
  simp_rw [hinner]
  rw [Fin.sum_univ_three]
  have hpow : (3 : ℂ) * ((((3 : ℝ)⁻¹) ^ (N + 1) : ℝ) : ℂ) = ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) := by
    rw [pow_succ', Complex.ofReal_mul]
    have h3 : (3 : ℂ) * (((3 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by norm_num
    rw [← mul_assoc, h3, one_mul]
  rw [← mul_assoc, hpow]
  have hc0 : children 2 ((0 : Fin 3).val + 1) = 0 := by decide
  have hc1 : children 2 ((1 : Fin 3).val + 1) = 0 := by decide
  have hc2 : children 2 ((2 : Fin 3).val + 1) = 3 := by decide
  have hg0 : θ * gain 2 ((0 : Fin 3).val + 1) = θ := by
    change θ * gain 2 1 = θ; unfold gain; norm_num
  have hg1 : θ * gain 2 ((1 : Fin 3).val + 1) = 2 * θ := by
    change θ * gain 2 2 = 2 * θ; unfold gain; norm_num; ring
  have hg2 : θ * gain 2 ((2 : Fin 3).val + 1) = -3 * θ := by
    change θ * gain 2 3 = -3 * θ; unfold gain; norm_num; ring
  rw [hc0, hc1, hc2, hg0, hg1, hg2]
  let S₀ : ℂ :=
    ∑ w : Word 3 N,
      if remaining 2 N 0 w = 0 then cexpI (θ * pathPay 2 (gain 2) N 0 w) else 0
  have hz0 : ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * S₀ = 1 := phiCum_zero_s θ N
  change ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) *
      (cexpI θ * S₀ + cexpI (2 * θ) * S₀ +
        cexpI (-3 * θ) *
          ∑ w : Word 3 N,
            if remaining 2 N 3 w = 0 then cexpI (θ * pathPay 2 (gain 2) N 3 w) else 0) = _
  have hrw0 : ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * (cexpI θ * S₀) = cexpI θ := by
    calc ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * (cexpI θ * S₀)
        = cexpI θ * (((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * S₀) := by ring
      _ = cexpI θ * 1 := by rw [hz0]
      _ = cexpI θ := mul_one _
  have hrw1 : ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * (cexpI (2 * θ) * S₀) = cexpI (2 * θ) := by
    calc ((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * (cexpI (2 * θ) * S₀)
        = cexpI (2 * θ) * (((((3 : ℝ)⁻¹) ^ N : ℝ) : ℂ) * S₀) := by ring
      _ = cexpI (2 * θ) * 1 := by rw [hz0]
      _ = cexpI (2 * θ) := mul_one _
  rw [mul_add, mul_add, hrw0, hrw1]
  ring

private lemma phi_cubic_eq (θ : ℝ) :
    (3 : ℂ) * phi θ = cexpI θ + cexpI (2 * θ) + cexpI (-3 * θ) * phi θ ^ 3 := by
  have hlhs : Tendsto (fun N => (3 : ℂ) * phiCum θ (N + 1) 1) atTop (𝓝 ((3 : ℂ) * phi θ)) :=
    ((tendsto_phiCum_one θ).comp (tendsto_add_atTop_nat 1)).const_mul (3 : ℂ)
  have hrhs : Tendsto (fun N => (3 : ℂ) * phiCum θ (N + 1) 1) atTop
      (𝓝 (cexpI θ + cexpI (2 * θ) + cexpI (-3 * θ) * phi θ ^ 3)) := by
    have h1 := ((tendsto_phiCum_pow θ 3).const_mul (cexpI (-3 * θ))).const_add
      (cexpI θ + cexpI (2 * θ))
    exact h1.congr fun N => (phiCum_step_one θ N).symm
  exact tendsto_nhds_unique hlhs hrhs

private lemma phi_closed_form {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    phi θ = cexpI (3 * θ / 2) * ((2 * Real.cos ((2 * Real.pi + θ) / 6) : ℝ) : ℂ) := by
  have hn : 0 < 3 := by norm_num
  let := OMA.R_mo_379086_R1.atomProb 3 hn
  have : IsProbabilityMeasure (law 3) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · -- θ = 0
    have hphi0 : phi 0 = 1 := by
      apply Complex.ext
      · simp [phi]
      · simp [phi]
    have hcos : Real.cos ((2 * Real.pi + 0) / 6) = 1 / 2 := by
      have harg : (2 * Real.pi + 0) / 6 = Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_div_three]
    rw [hphi0, hcos]
    have hc0 : cexpI (3 * 0 / 2) = 1 := by ring_nf; exact cexpI_zero
    rw [hc0]
    norm_num
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · -- θ = 2 * Real.pi
      have hsin_int : ∀ m : ℤ, Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
        have hnat : ∀ k : ℕ, Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            push_cast
            have hrew : 2 * Real.pi * ((k : ℝ) + 1) = 2 * Real.pi * (k : ℝ) + 2 * Real.pi := by
              ring
            rw [hrew, Real.sin_add_two_pi, ih]
        intro m
        rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
        · exact_mod_cast hnat k
        · push_cast
          have hrew : 2 * Real.pi * -(k : ℝ) = -(2 * Real.pi * (k : ℝ)) := by ring
          rw [hrew, Real.sin_neg, hnat k, neg_zero]
      have hcos_int : ∀ m : ℤ, Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
        have hnat : ∀ k : ℕ, Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            push_cast
            have hrew : 2 * Real.pi * ((k : ℝ) + 1) = 2 * Real.pi * (k : ℝ) + 2 * Real.pi := by
              ring
            rw [hrew, Real.cos_add_two_pi, ih]
        intro m
        rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
        · exact_mod_cast hnat k
        · push_cast
          have hrew : 2 * Real.pi * -(k : ℝ) = -(2 * Real.pi * (k : ℝ)) := by ring
          rw [hrew, Real.cos_neg, hnat k]
      have hphi2pi : phi (2 * Real.pi) = 1 := by
        have hre : (fun ω : ℕ → Fin 3 => Real.cos (2 * Real.pi * cash 2 ω)) = fun _ => 1 := by
          funext ω
          obtain ⟨m, hm⟩ := cash_int 2 ω
          rw [hm, hcos_int m]
        have him : (fun ω : ℕ → Fin 3 => Real.sin (2 * Real.pi * cash 2 ω)) = fun _ => 0 := by
          funext ω
          obtain ⟨m, hm⟩ := cash_int 2 ω
          rw [hm, hsin_int m]
        apply Complex.ext
        · simp [phi, hre]
        · simp [phi, him]
      have hcexp_3pi : cexpI (3 * (2 * Real.pi) / 2) = -1 := by
        have harg : 3 * (2 * Real.pi) / 2 = Real.pi + 2 * Real.pi := by ring
        rw [harg]
        apply Complex.ext
        · simp [cexpI, Real.cos_add_two_pi, Real.cos_pi]
        · simp [cexpI, Real.sin_add_two_pi, Real.sin_pi]
      have hcos2 : Real.cos ((2 * Real.pi + 2 * Real.pi) / 6) = -(1 / 2) := by
        have harg : (2 * Real.pi + 2 * Real.pi) / 6 = Real.pi - Real.pi / 3 := by ring
        rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hphi2pi, hcexp_3pi, hcos2]
      norm_num
    · -- Interior 0 < θ < 2 * Real.pi: unique root of ψ³ - 3ψ + 2 cos(θ/2) = 0 with ‖ψ‖ ≤ 1
      let ψ : ℂ := cexpI (-3 * θ / 2) * phi θ
      have hphi_ψ : phi θ = cexpI (3 * θ / 2) * ψ := by
        dsimp only [ψ]
        rw [← mul_assoc, ← cexpI_add]
        have h0 : 3 * θ / 2 + -3 * θ / 2 = 0 := by ring
        rw [h0, cexpI_zero, one_mul]
      have hψ_norm : ‖ψ‖ ≤ 1 := by
        dsimp only [ψ]
        rw [norm_mul, norm_cexpI, one_mul]
        exact norm_phi_le_one θ
      have hψ_cubic : ψ ^ 3 - (3 : ℂ) * ψ + ((2 * Real.cos (θ / 2) : ℝ) : ℂ) = 0 := by
        have hcub := phi_cubic_eq θ
        rw [hphi_ψ] at hcub
        have hmul := congrArg (fun z : ℂ => cexpI (-3 * θ / 2) * z) hcub
        have hl : cexpI (-3 * θ / 2) * ((3 : ℂ) * (cexpI (3 * θ / 2) * ψ)) = (3 : ℂ) * ψ := by
          calc cexpI (-3 * θ / 2) * ((3 : ℂ) * (cexpI (3 * θ / 2) * ψ))
              = (3 : ℂ) * ((cexpI (-3 * θ / 2) * cexpI (3 * θ / 2)) * ψ) := by ring
            _ = (3 : ℂ) * (1 * ψ) := by
                rw [← cexpI_add]
                have h0 : -3 * θ / 2 + 3 * θ / 2 = 0 := by ring
                rw [h0, cexpI_zero]
            _ = (3 : ℂ) * ψ := by ring
        have hr1 : cexpI (-3 * θ / 2) * (cexpI θ + cexpI (2 * θ)) =
            ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
          rw [mul_add, ← cexpI_add, ← cexpI_add]
          have ha1 : -3 * θ / 2 + θ = -(θ / 2) := by ring
          have ha2 : -3 * θ / 2 + 2 * θ = θ / 2 := by ring
          rw [ha1, ha2]
          apply Complex.ext
          · simp only [Complex.add_re, cexpI, Real.cos_neg, Complex.ofReal_re]
            ring
          · simp only [Complex.add_im, cexpI, Real.sin_neg, Complex.ofReal_im]
            ring
        have hr2 : cexpI (-3 * θ / 2) * (cexpI (-3 * θ) * (cexpI (3 * θ / 2) * ψ) ^ 3) =
            ψ ^ 3 := by
          have hp3 : cexpI (3 * θ / 2) ^ 3 = cexpI (9 * θ / 2) := by
            rw [pow_succ, pow_two, ← cexpI_add, ← cexpI_add]
            congr 1; ring
          calc cexpI (-3 * θ / 2) * (cexpI (-3 * θ) * (cexpI (3 * θ / 2) * ψ) ^ 3)
              = (cexpI (-3 * θ / 2) * (cexpI (-3 * θ) * cexpI (3 * θ / 2) ^ 3)) * ψ ^ 3 := by
                ring
            _ = cexpI 0 * ψ ^ 3 := by
                rw [hp3, ← cexpI_add, ← cexpI_add]
                congr 2; ring
            _ = ψ ^ 3 := by rw [cexpI_zero, one_mul]
        rw [hl, mul_add, hr1, hr2] at hmul
        linear_combination -hmul
      let α : ℝ := (2 * Real.pi + θ) / 6
      let c : ℝ := Real.cos α
      let s : ℝ := Real.sin α
      let r₁ : ℝ := -c + Real.sqrt 3 * s
      let r₂ : ℝ := 2 * c
      let r₃ : ℝ := -c - Real.sqrt 3 * s
      have hfac : (ψ - (r₁ : ℂ)) * (ψ - (r₂ : ℂ)) * (ψ - (r₃ : ℂ)) = 0 := by
        have hcos_half : 2 * Real.cos (θ / 2) = -(8 * c ^ 3 - 6 * c) := by
          have h3α : 3 * α = θ / 2 + Real.pi := by dsimp only [α]; ring
          have hc3 := Real.cos_three_mul α
          rw [h3α, Real.cos_add_pi] at hc3
          dsimp only [c]
          linarith
        have hsc : s ^ 2 = 1 - c ^ 2 := by
          dsimp only [s, c]
          exact Real.sin_sq α
        have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hpoly_real :
            r₁ + r₂ + r₃ = 0 ∧
            r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -3 ∧
            -(r₁ * r₂ * r₃) = 2 * Real.cos (θ / 2) := by
          refine ⟨by dsimp only [r₁, r₂, r₃]; ring, ?_, ?_⟩
          · dsimp only [r₁, r₂, r₃]
            calc (-c + Real.sqrt 3 * s) * (2 * c) +
                  (2 * c) * (-c - Real.sqrt 3 * s) +
                  (-c - Real.sqrt 3 * s) * (-c + Real.sqrt 3 * s)
                = -3 * c ^ 2 - (Real.sqrt 3) ^ 2 * s ^ 2 := by ring
              _ = -3 := by rw [hsq3, hsc]; ring
          · dsimp only [r₁, r₂, r₃]
            calc -((-c + Real.sqrt 3 * s) * (2 * c) * (-c - Real.sqrt 3 * s))
                = -((2 * c) * (c ^ 2 - (Real.sqrt 3) ^ 2 * s ^ 2)) := by ring
              _ = -(8 * c ^ 3 - 6 * c) := by rw [hsq3, hsc]; ring
              _ = 2 * Real.cos (θ / 2) := hcos_half.symm
        obtain ⟨hp1, hp2, hp3⟩ := hpoly_real
        have hp1c : (r₁ : ℂ) + (r₂ : ℂ) + (r₃ : ℂ) = 0 := by exact_mod_cast hp1
        have hp2c : (r₁ : ℂ) * (r₂ : ℂ) + (r₂ : ℂ) * (r₃ : ℂ) + (r₃ : ℂ) * (r₁ : ℂ) = -3 := by
          exact_mod_cast hp2
        have hp3c : -((r₁ : ℂ) * (r₂ : ℂ) * (r₃ : ℂ)) = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
          exact_mod_cast hp3
        calc (ψ - (r₁ : ℂ)) * (ψ - (r₂ : ℂ)) * (ψ - (r₃ : ℂ))
            = ψ ^ 3 - ((r₁ : ℂ) + (r₂ : ℂ) + (r₃ : ℂ)) * ψ ^ 2 +
              ((r₁ : ℂ) * (r₂ : ℂ) + (r₂ : ℂ) * (r₃ : ℂ) + (r₃ : ℂ) * (r₁ : ℂ)) * ψ +
              -((r₁ : ℂ) * (r₂ : ℂ) * (r₃ : ℂ)) := by ring
          _ = ψ ^ 3 - (3 : ℂ) * ψ + ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
              rw [hp1c, hp2c, hp3c]; ring
          _ = 0 := hψ_cubic
      have hr₁_gt : 1 < r₁ := by
        have hr₁_eq : r₁ = 2 * Real.cos ((2 * Real.pi - θ) / 6) := by
          have harg : (2 * Real.pi - θ) / 6 = (Real.pi - Real.pi / 3) - α := by
            dsimp only [α]; ring
          rw [harg, Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub,
            Real.cos_pi_div_three, Real.sin_pi_div_three]
          dsimp only [r₁, c, s]
          ring
        rw [hr₁_eq]
        have hlt_pi3 : (2 * Real.pi - θ) / 6 < Real.pi / 3 := by linarith
        have hnn : 0 ≤ (2 * Real.pi - θ) / 6 := by linarith [Real.pi_pos]
        have hcos_gt : Real.cos (Real.pi / 3) < Real.cos ((2 * Real.pi - θ) / 6) :=
          Real.strictAntiOn_cos ⟨hnn, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt_pi3
        rw [Real.cos_pi_div_three] at hcos_gt
        linarith
      have hr₃_lt : r₃ < -1 := by
        have hr₃_eq : r₃ = -2 * Real.cos (θ / 6) := by
          have harg : θ / 6 = α - Real.pi / 3 := by dsimp only [α]; ring
          rw [harg, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          dsimp only [r₃, c, s]
          ring
        rw [hr₃_eq]
        have hlt_pi3 : θ / 6 < Real.pi / 3 := by linarith
        have hnn : 0 ≤ θ / 6 := by linarith
        have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (θ / 6) :=
          Real.strictAntiOn_cos ⟨hnn, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt_pi3
        rw [Real.cos_pi_div_three] at hcos_gt
        linarith
      have hne₁ : ψ - (r₁ : ℂ) ≠ 0 := by
        intro h0
        have heq : ψ = (r₁ : ℂ) := sub_eq_zero.mp h0
        have hn1 : ‖ψ‖ = |r₁| := by rw [heq, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)] at hn1
        linarith
      have hne₃ : ψ - (r₃ : ℂ) ≠ 0 := by
        intro h0
        have heq : ψ = (r₃ : ℂ) := sub_eq_zero.mp h0
        have hn3 : ‖ψ‖ = |r₃| := by rw [heq, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_neg (by linarith)] at hn3
        linarith
      have h12 : (ψ - (r₁ : ℂ)) * (ψ - (r₂ : ℂ)) = 0 :=
        (mul_eq_zero.mp hfac).resolve_right hne₃
      have h2_eq : ψ = (r₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hne₁)
      rw [hphi_ψ, h2_eq]

/-! ## Section 3: Fourier inversion on `[0, 2π]` and exact lattice probabilities -/

private lemma sin_add_int_two_pi (a : ℝ) (m : ℤ) :
    Real.sin (a + (m : ℝ) * (2 * Real.pi)) = Real.sin a := by
  have hnat : ∀ k : ℕ, Real.sin (a + (k : ℝ) * (2 * Real.pi)) = Real.sin a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have hrew : a + ((k : ℝ) + 1) * (2 * Real.pi) =
          (a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [hrew, Real.sin_add_two_pi, ih]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact_mod_cast hnat k
  · push_cast
    have hshift : ∀ b : ℝ, ∀ j : ℕ, Real.sin (b - (j : ℝ) * (2 * Real.pi)) = Real.sin b := by
      intro b j
      have hgen : ∀ x : ℝ, Real.sin (x + (j : ℝ) * (2 * Real.pi)) = Real.sin x := by
        intro x
        induction j with
        | zero => simp
        | succ j ih =>
          push_cast
          have hrew : x + ((j : ℝ) + 1) * (2 * Real.pi) =
              (x + (j : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
          rw [hrew, Real.sin_add_two_pi, ih]
      have happ := hgen (b - (j : ℝ) * (2 * Real.pi))
      have hcancel : b - (j : ℝ) * (2 * Real.pi) + (j : ℝ) * (2 * Real.pi) = b := by ring
      rw [hcancel] at happ
      exact happ.symm
    have hrew : a + -(k : ℝ) * (2 * Real.pi) = a - (k : ℝ) * (2 * Real.pi) := by ring
    rw [hrew, hshift a k]

private lemma integral_cos_affine {a ω : ℝ} (hω : ω ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (a + ω * θ)) =
      (Real.sin (a + ω * (2 * Real.pi)) - Real.sin a) / ω := by
  let F : ℝ → ℝ := fun θ => Real.sin (a + ω * θ) / ω
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos (a + ω * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => a + ω * t) ω θ := by
      simpa only [mul_one, zero_add] using ((hasDerivAt_id' θ).const_mul ω).const_add a
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (a + ω * t)) (Real.cos (a + ω * θ) * ω) θ :=
      h1.sin
    have h3 := h2.div_const ω
    have hcancel : Real.cos (a + ω * θ) * ω / ω = Real.cos (a + ω * θ) :=
      mul_div_cancel_right₀ _ hω
    rwa [hcancel] at h3
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos (a + ω * θ)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (a + ω * θ)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, add_zero, sub_div]

private lemma integral_cos_int_diff (m z : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) - (z : ℝ)) * θ)) =
      if m = z then 2 * Real.pi else 0 := by
  by_cases hmz : m = z
  · subst hmz
    simp [sub_self]
  · rw [if_neg hmz]
    have hd_ne : (m : ℝ) - (z : ℝ) ≠ 0 := by
      intro h0
      have heq : ((m - z : ℤ) : ℝ) = 0 := by push_cast; exact h0
      have hz0 : m - z = 0 := Int.cast_eq_zero.mp heq
      exact hmz (sub_eq_zero.mp hz0)
    have hrew : (fun θ : ℝ => Real.cos (((m : ℝ) - (z : ℝ)) * θ)) =
        fun θ : ℝ => Real.cos (0 + ((m : ℝ) - (z : ℝ)) * θ) := by
      funext θ; rw [zero_add]
    rw [hrew, integral_cos_affine hd_ne]
    have hsin : Real.sin (0 + ((m : ℝ) - (z : ℝ)) * (2 * Real.pi)) = Real.sin 0 := by
      have hc : ((m : ℝ) - (z : ℝ)) = ((m - z : ℤ) : ℝ) := (Int.cast_sub m z).symm
      rw [hc, sin_add_int_two_pi 0 (m - z)]
    rw [hsin, sub_self, zero_div]

private noncomputable def pCumZ (N : ℕ) (z : ℤ) : ℝ :=
  ((3 : ℝ)⁻¹) ^ N *
    ∑ w : Word 3 N,
      if remaining 2 N 1 w = 0 ∧ pathPay 2 (gain 2) N 1 w = (z : ℝ) then (1 : ℝ) else 0

private lemma pCumZ_eq_fourier (N : ℕ) (z : ℤ) :
    pCumZ N z =
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (phiCum θ N 1 * cexpI (-(z : ℝ) * θ)).re := by
  classical
  have hre (θ : ℝ) :
      (phiCum θ N 1 * cexpI (-(z : ℝ) * θ)).re =
        ((3 : ℝ)⁻¹) ^ N *
          ∑ w : Word 3 N,
            if remaining 2 N 1 w = 0 then
              Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)
            else 0 := by
    unfold phiCum
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.sum_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hr : remaining 2 N 1 w = 0
    · simp only [hr, if_true]
      rw [← cexpI_add]
      have harg : θ * pathPay 2 (gain 2) N 1 w + -(z : ℝ) * θ =
          (pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ := by ring
      rw [harg]
      rfl
    · simp [hr]
  simp_rw [hre, intervalIntegral.integral_const_mul]
  have hcont (w : Word 3 N) :
      IntervalIntegrable
        (fun θ : ℝ =>
          if remaining 2 N 1 w = 0 then
            Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)
          else 0)
        volume 0 (2 * Real.pi) := by
    by_cases hr : remaining 2 N 1 w = 0
    · simp only [hr, if_true]
      exact (by fun_prop : Continuous fun θ : ℝ =>
        Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)).intervalIntegrable 0 (2 * Real.pi)
    · simp only [hr, if_false]
      exact intervalIntegrable_const
  rw [intervalIntegral.integral_finsetSum fun w _ => hcont w]
  unfold pCumZ
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hterm (w : Word 3 N) :
      (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          if remaining 2 N 1 w = 0 then
            Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)
          else 0) =
      if remaining 2 N 1 w = 0 ∧ pathPay 2 (gain 2) N 1 w = (z : ℝ) then (1 : ℝ) else 0 := by
    by_cases hr : remaining 2 N 1 w = 0
    · simp only [hr, if_true, true_and]
      obtain ⟨m, hm⟩ := pathPay_int 2 N 1 w
      rw [hm, integral_cos_int_diff m z]
      have hiff : ((m : ℝ) = (z : ℝ)) ↔ (m = z) := Int.cast_inj
      simp only [hiff]
      by_cases hmz : m = z
      · simp only [hmz, if_true]; field_simp [hpi_ne]
      · simp [hmz]
    · simp [hr]
  calc ((3 : ℝ)⁻¹) ^ N * _
      = ((3 : ℝ)⁻¹) ^ N *
          ∑ w : Word 3 N,
            (1 / (2 * Real.pi)) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi),
                if remaining 2 N 1 w = 0 then
                  Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)
                else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun w _ => (hterm w).symm
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma tendsto_pCumZ (z : ℤ) :
    Tendsto (fun N => pCumZ N z) atTop
      (𝓝 ((law 3).real {ω | cash (n := 3) 2 ω = (z : ℝ)})) := by
  have hn : 0 < 3 := by norm_num
  let := OMA.R_mo_379086_R1.atomProb 3 hn
  have : IsProbabilityMeasure (law 3) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let gZ : ∀ N, Word 3 N → ℝ := fun N w =>
    if remaining 2 N 1 w = 0 ∧ pathPay 2 (gain 2) N 1 w = (z : ℝ) then 1 else 0
  have hint_eq (N : ℕ) : pCumZ N z = ∫ ω, gZ N (initialWord N ω) ∂law 3 :=
    (OMA.R_mo_379086_R1.wordIntegral 3 N hn (gZ N)).symm
  simp_rw [hint_eq]
  have hmeas_set : MeasurableSet {ω : ℕ → Fin 3 | cash (n := 3) 2 ω = (z : ℝ)} :=
    measurableSet_eq_fun (OMA.R_mo_379086_R1.measurable_cash 3 2) measurable_const
  rw [← integral_indicator_one hmeas_set]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => (OMA.R_mo_379086_R1.cylinder_integrable hn N (gZ N)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun N => ae_of_all _ fun ω => ?_)
    ?_
  · dsimp only [gZ]
    split_ifs <;> norm_num
  · filter_upwards [terminates_3_2_ae] with ω hω
    obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hω
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
    have hrem : remaining 2 N 1 (initialWord N ω) = 0 :=
      OMA.R_mo_379086_R1.empty_increasing 2 1 hN hN₀
    have hpay_eq : pathPay 2 (gain 2) N 1 (initialWord N ω) = cash 2 ω :=
      pay_eq_cash_of_emptyAt 2 N hrem
    dsimp only [gZ]
    by_cases hcz : cash 2 ω = (z : ℝ)
    · have hcond : remaining 2 N 1 (initialWord N ω) = 0 ∧
          pathPay 2 (gain 2) N 1 (initialWord N ω) = (z : ℝ) := ⟨hrem, hpay_eq.trans hcz⟩
      have hmem : ω ∈ {ω' : ℕ → Fin 3 | cash (n := 3) 2 ω' = (z : ℝ)} := hcz
      rw [if_pos hcond, Set.indicator_of_mem hmem]
      rfl
    · have hcond : ¬(remaining 2 N 1 (initialWord N ω) = 0 ∧
          pathPay 2 (gain 2) N 1 (initialWord N ω) = (z : ℝ)) :=
        fun h => hcz (hpay_eq.symm.trans h.2)
      have hnotmem : ω ∉ {ω' : ℕ → Fin 3 | cash (n := 3) 2 ω' = (z : ℝ)} := hcz
      rw [if_neg hcond, Set.indicator_of_notMem hnotmem]

private lemma fourier_limit_eval (z : ℤ) :
    (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * Real.cos ((3 / 2 - (z : ℝ)) * θ) * Real.cos ((2 * Real.pi + θ) / 6)) =
    6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (z : ℝ) - 3) ^ 2 - 1)) := by
  let ω₁ : ℝ := 5 / 3 - (z : ℝ)
  let ω₂ : ℝ := 4 / 3 - (z : ℝ)
  have hω₁_ne : ω₁ ≠ 0 := by
    intro h0
    have h1 : (5 : ℝ) - 3 * (z : ℝ) = 0 := by dsimp only [ω₁] at h0; linarith
    have h2 : ((5 - 3 * z : ℤ) : ℝ) = 0 := by push_cast; exact h1
    have h3 : 5 - 3 * z = 0 := Int.cast_eq_zero.mp h2
    omega
  have hω₂_ne : ω₂ ≠ 0 := by
    intro h0
    have h1 : (4 : ℝ) - 3 * (z : ℝ) = 0 := by dsimp only [ω₂] at h0; linarith
    have h2 : ((4 - 3 * z : ℤ) : ℝ) = 0 := by push_cast; exact h1
    have h3 : 4 - 3 * z = 0 := Int.cast_eq_zero.mp h2
    omega
  have hprod_to_sum :
      (fun θ : ℝ => 2 * Real.cos ((3 / 2 - (z : ℝ)) * θ) * Real.cos ((2 * Real.pi + θ) / 6)) =
      fun θ : ℝ => Real.cos (Real.pi / 3 + ω₁ * θ) + Real.cos (-(Real.pi / 3) + ω₂ * θ) := by
    funext θ
    let A : ℝ := (3 / 2 - (z : ℝ)) * θ
    let B : ℝ := (2 * Real.pi + θ) / 6
    have hsum_AB : A + B = Real.pi / 3 + ω₁ * θ := by dsimp only [A, B, ω₁]; ring
    have hsub_AB : A - B = -(Real.pi / 3) + ω₂ * θ := by dsimp only [A, B, ω₂]; ring
    rw [← hsum_AB, ← hsub_AB, Real.cos_add, Real.cos_sub]
    dsimp only [A, B]
    ring
  rw [hprod_to_sum]
  have hi₁ : IntervalIntegrable (fun θ : ℝ => Real.cos (Real.pi / 3 + ω₁ * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (Real.pi / 3 + ω₁ * θ)).intervalIntegrable
      0 (2 * Real.pi)
  have hi₂ : IntervalIntegrable (fun θ : ℝ => Real.cos (-(Real.pi / 3) + ω₂ * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (-(Real.pi / 3) + ω₂ * θ)).intervalIntegrable
      0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi₁ hi₂,
    integral_cos_affine hω₁_ne, integral_cos_affine hω₂_ne]
  have hsin₁ : Real.sin (Real.pi / 3 + ω₁ * (2 * Real.pi)) = -(Real.sqrt 3 / 2) := by
    have harg : Real.pi / 3 + ω₁ * (2 * Real.pi) =
        -(Real.pi / 3) + ((2 - z : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [ω₁]; push_cast; ring
    rw [harg, sin_add_int_two_pi, Real.sin_neg, Real.sin_pi_div_three]
  have hsin₂ : Real.sin (-(Real.pi / 3) + ω₂ * (2 * Real.pi)) = Real.sqrt 3 / 2 := by
    have harg : -(Real.pi / 3) + ω₂ * (2 * Real.pi) =
        Real.pi / 3 + ((1 - z : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [ω₂]; push_cast; ring
    rw [harg, sin_add_int_two_pi, Real.sin_pi_div_three]
  rw [hsin₁, hsin₂, Real.sin_neg, Real.sin_pi_div_three]
  have hden_eq : 9 * (2 * (z : ℝ) - 3) ^ 2 - 1 = 36 * ω₁ * ω₂ := by
    dsimp only [ω₁, ω₂]; ring
  have hden_ne : 9 * (2 * (z : ℝ) - 3) ^ 2 - 1 ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hω₁_ne) hω₂_ne
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff_ω :
      (-(Real.sqrt 3 / 2) - Real.sqrt 3 / 2) / ω₁ +
        (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) / ω₂ =
      12 * Real.sqrt 3 / (36 * ω₁ * ω₂) := by
    have hω₁_eq : ω₁ = ω₂ + 1 / 3 := by dsimp only [ω₁, ω₂]; ring
    field_simp [hω₁_ne, hω₂_ne]
    rw [hω₁_eq]
    ring
  rw [hdiff_ω, ← hden_eq]
  field_simp [hden_ne, hpi_ne]
  ring

theorem h3_proof :
    ∀ z : ℤ, (law 3).real {ω | cash (n := 3) 2 ω = (z : ℝ)} =
      6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (z : ℝ) - 3) ^ 2 - 1)) := by
  intro z
  have hlhs := tendsto_pCumZ z
  have hrhs : Tendsto (fun N => pCumZ N z) atTop
      (𝓝 (6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (z : ℝ) - 3) ^ 2 - 1)))) := by
    rw [← fourier_limit_eval z]
    have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let fN : ℕ → ℝ → ℝ := fun N θ => (phiCum θ N 1 * cexpI (-(z : ℝ) * θ)).re
    let fLim : ℝ → ℝ := fun θ =>
      2 * Real.cos ((3 / 2 - (z : ℝ)) * θ) * Real.cos ((2 * Real.pi + θ) / 6)
    have hpCumZ_int (N : ℕ) : pCumZ N z = (1 / (2 * Real.pi)) * ∫ θ, fN N θ ∂μ := by
      rw [pCumZ_eq_fourier N z, intervalIntegral.integral_of_le hpi_le]
    have hLim_int :
        (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), fLim θ) =
          (1 / (2 * Real.pi)) * ∫ θ, fLim θ ∂μ := by
      rw [intervalIntegral.integral_of_le hpi_le]
    change Tendsto (fun N => pCumZ N z) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), fLim θ))
    simp_rw [hpCumZ_int, hLim_int]
    refine (tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      (fun N => ?_) ?_ (fun N => ae_of_all _ fun θ => ?_) ?_).const_mul (1 / (2 * Real.pi))
    · have hcont : Continuous (fN N) := by
        have hrew : fN N = fun θ : ℝ =>
            ((3 : ℝ)⁻¹) ^ N *
              ∑ w : Word 3 N,
                if remaining 2 N 1 w = 0 then
                  Real.cos ((pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ)
                else 0 := by
          funext θ
          dsimp only [fN]
          unfold phiCum
          rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Finset.sum_mul, Complex.re_sum]
          congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hr : remaining 2 N 1 w = 0
          · simp only [hr, if_true]
            rw [← cexpI_add]
            have harg : θ * pathPay 2 (gain 2) N 1 w + -(z : ℝ) * θ =
                (pathPay 2 (gain 2) N 1 w - (z : ℝ)) * θ := by ring
            rw [harg]
            rfl
          · simp [hr]
        rw [hrew]
        refine continuous_const.mul (continuous_finsetSum _ fun w _ => ?_)
        by_cases hr : remaining 2 N 1 w = 0
        · simp only [hr, if_true]
          fun_prop
        · simp only [hr, if_false]
          exact continuous_const
      exact hcont.aestronglyMeasurable
    · exact (continuous_const.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi)).1
    · dsimp only [fN]
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_cexpI, mul_one]
      exact (norm_phiCum_le θ N 1).trans (pCum_le_one (by norm_num) 2 N 1)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      have hθ_cc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ioc_subset_Icc_self hθ
      have hre_lim :
          Tendsto (fun N => fN N θ) atTop (𝓝 ((phi θ * cexpI (-(z : ℝ) * θ)).re)) :=
        Complex.continuous_re.continuousAt.tendsto.comp
          ((tendsto_phiCum_one θ).mul_const (cexpI (-(z : ℝ) * θ)))
      have heval : (phi θ * cexpI (-(z : ℝ) * θ)).re = fLim θ := by
        rw [phi_closed_form hθ_cc]
        have hcomm :
            cexpI (3 * θ / 2) * ((2 * Real.cos ((2 * Real.pi + θ) / 6) : ℝ) : ℂ) *
                cexpI (-(z : ℝ) * θ) =
              ((2 * Real.cos ((2 * Real.pi + θ) / 6) : ℝ) : ℂ) *
                (cexpI (3 * θ / 2) * cexpI (-(z : ℝ) * θ)) := by ring
        rw [hcomm, ← cexpI_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have harg : 3 * θ / 2 + -(z : ℝ) * θ = (3 / 2 - (z : ℝ)) * θ := by ring
        rw [harg]
        dsimp only [cexpI, fLim]
        ring
      rwa [heval] at hre_lim
  exact tendsto_nhds_unique hlhs hrhs

end OMA.P_mo_379086_R1_H3

theorem OMA.solution : OMA.R_mo_379086_R1.H3 :=
  OMA.P_mo_379086_R1_H3.h3_proof
