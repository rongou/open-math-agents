import OMAReductions.R_mo_406469_R1
import Mathlib


namespace MO406469Aux

open OMA.S_mo_406469

theorem displacement_injective : Function.Injective displacement := by decide

theorem sum_options (p : Point) (vis : Finset Point) (h : Point → ℚ) :
    ∑ v ∈ options p vis, h v =
      ∑ j : Fin 4, if p + displacement j ∈ vis then 0 else h (p + displacement j) := by
  unfold options
  rw [Finset.sdiff_eq_filter, Finset.filter_image, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p + displacement j ∈ vis <;> simp [hj]
  · intro a _ b _ hab
    exact displacement_injective (add_left_cancel hab)

def sn {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) : Fin (m + 1) → Fin 4 :=
  fun i => if h : i.val < m then w ⟨i.val, h⟩ else j

theorem sn_castSucc {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) (i : Fin m) :
    sn w j i.castSucc = w i := by
  simp [sn]

theorem sn_last {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) : sn w j (Fin.last m) = j := by
  simp [sn]

def snEquiv (m : ℕ) : (Fin m → Fin 4) × Fin 4 ≃ (Fin (m + 1) → Fin 4) where
  toFun x := sn x.1 x.2
  invFun f := (fun i => f i.castSucc, f (Fin.last m))
  left_inv x := by
    rcases x with ⟨w, j⟩
    simp [sn_castSucc, sn_last]
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [sn_last]
    · simp [sn_castSucc]

theorem sum_sn {m : ℕ} (F : (Fin (m + 1) → Fin 4) → ℚ) :
    ∑ w' : Fin (m + 1) → Fin 4, F w' = ∑ w : Fin m → Fin 4, ∑ j : Fin 4, F (sn w j) := by
  rw [← Fintype.sum_prod_type' (fun w j => F (sn w j))]
  exact (Fintype.sum_equiv (snEquiv m) _ _ (fun x => rfl)).symm

theorem position_sn {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) (t : ℕ) :
    position (sn w j) t = position w t + if m < t then displacement j else 0 := by
  unfold position
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [sn_castSucc, sn_last]

theorem position_sn_le {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) {t : ℕ} (h : t ≤ m) :
    position (sn w j) t = position w t := by
  rw [position_sn, if_neg (Nat.not_lt.mpr h), add_zero]

theorem position_ge {m : ℕ} (w : Fin m → Fin 4) {t : ℕ} (h : m ≤ t) :
    position w t = position w m := by
  have hf : (Finset.univ.filter fun j : Fin m => j.val < t)
      = Finset.univ.filter fun j : Fin m => j.val < m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    omega
  unfold position
  rw [hf]

theorem position_sn_succ {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) :
    position (sn w j) (m + 1) = position w m + displacement j := by
  rw [position_sn, if_pos (Nat.lt_succ_self m), position_ge w (Nat.le_succ m)]

theorem mem_seen {n : ℕ} (w : Fin n → Fin 4) {s t : ℕ} (h : s ≤ t) :
    position w s ∈ seen w t := by
  unfold seen
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩

theorem seen_sn_le {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) {t : ℕ} (h : t ≤ m) :
    seen (sn w j) t = seen w t := by
  unfold seen
  apply Finset.image_congr
  intro s hs
  have hs' : s < t + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hs)
  exact position_sn_le w j (by omega)

theorem seen_sn_succ {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) :
    seen (sn w j) (m + 1) = insert (position w m + displacement j) (seen w m) := by
  have hr : Finset.range (m + 1 + 1) = insert (m + 1) (Finset.range (m + 1)) :=
    Finset.range_add_one
  have hc : (Finset.range (m + 1)).image (position (sn w j))
      = (Finset.range (m + 1)).image (position w) := by
    apply Finset.image_congr
    intro s hs
    have hs' : s < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hs)
    exact position_sn_le w j (by omega)
  unfold seen
  rw [hr, Finset.image_insert, position_sn_succ, hc]

theorem walkWeight_sn {m : ℕ} (kin : Bool) (w : Fin m → Fin 4) (j : Fin 4) :
    walkWeight kin (sn w j)
      = walkWeight kin w * stepWeight kin (options (position w m) (seen w m)) := by
  unfold walkWeight
  rw [Finset.prod_range_succ, position_sn_le w j (le_refl m), seen_sn_le w j (le_refl m)]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  have ht' : t < m := Finset.mem_range.mp ht
  rw [position_sn_le w j (le_of_lt ht'), seen_sn_le w j (le_of_lt ht')]

theorem mem_cw {n : ℕ} (w : Fin n → Fin 4) :
    w ∈ completedWalks n ↔
      ∀ s t, s ≤ n → t ≤ n → position w s = position w t → s = t := by
  unfold completedWalks
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩ s t hs ht e
    have := @h ⟨s, Nat.lt_succ_of_le hs⟩ ⟨t, Nat.lt_succ_of_le ht⟩ e
    exact congrArg Fin.val this
  · intro h
    exact ⟨Finset.mem_univ _, fun a b e =>
      Fin.ext (h a.val b.val (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) e)⟩

theorem mem_cw_sn {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) :
    sn w j ∈ completedWalks (m + 1) ↔
      w ∈ completedWalks m ∧ position w m + displacement j ∉ seen w m := by
  rw [mem_cw, mem_cw]
  constructor
  · intro h
    refine ⟨fun s t hs ht e => h s t (by omega) (by omega) ?_, ?_⟩
    · rw [position_sn_le w j hs, position_sn_le w j ht]
      exact e
    · intro hmem
      unfold seen at hmem
      obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hmem
      have hs' : s < m + 1 := Finset.mem_range.mp hs
      have hs'' : s ≤ m := Nat.le_of_lt_succ hs'
      have he : position (sn w j) s = position (sn w j) (m + 1) := by
        rw [position_sn_le w j hs'', position_sn_succ]
        exact e
      have := h s (m + 1) (by omega) (le_refl _) he
      omega
  · rintro ⟨h1, h2⟩ s t hs ht e
    by_cases hs' : s ≤ m <;> by_cases ht' : t ≤ m
    · rw [position_sn_le w j hs', position_sn_le w j ht'] at e
      exact h1 s t hs' ht' e
    · have ht2 : t = m + 1 := by omega
      subst ht2
      rw [position_sn_le w j hs', position_sn_succ] at e
      exact absurd (by rw [← e]; exact mem_seen w hs') h2
    · have hs2 : s = m + 1 := by omega
      subst hs2
      rw [position_sn_le w j ht', position_sn_succ] at e
      exact absurd (by rw [e]; exact mem_seen w ht') h2
    · omega

def mar (N : ℕ) {n : ℕ} (w : Fin n → Fin 4) (m : ℕ) : Finset Point :=
  ((Finset.range (m + 1)).filter fun s => 0 < s ∧ N ∣ s).image (position w)

theorem mar_sn (N : ℕ) {m : ℕ} (w : Fin m → Fin 4) (j : Fin 4) :
    mar N (sn w j) (m + 1) =
      if N ∣ m + 1 then insert (position w m + displacement j) (mar N w m) else mar N w m := by
  have hr : Finset.range (m + 1 + 1) = insert (m + 1) (Finset.range (m + 1)) :=
    Finset.range_add_one
  have hc : ((Finset.range (m + 1)).filter fun s => 0 < s ∧ N ∣ s).image (position (sn w j))
      = ((Finset.range (m + 1)).filter fun s => 0 < s ∧ N ∣ s).image (position w) := by
    apply Finset.image_congr
    intro s hs
    have hs1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
    have hs2 : s < m + 1 := Finset.mem_range.mp hs1
    exact position_sn_le w j (Nat.le_of_lt_succ hs2)
  unfold mar
  rw [hr, Finset.filter_insert]
  by_cases hN : N ∣ m + 1
  · have h1 : 0 < m + 1 ∧ N ∣ m + 1 := ⟨Nat.succ_pos m, hN⟩
    rw [if_pos h1, if_pos hN, Finset.image_insert, position_sn_succ, hc]
  · have h1 : ¬ (0 < m + 1 ∧ N ∣ m + 1) := fun h => hN h.2
    rw [if_neg h1, if_neg hN, hc]

theorem mar_final {n : ℕ} (w : Fin n → Fin 4) (N K : ℕ) (hN : 0 < N) :
    mar N w (N * K) = marbleSet w N K := by
  have hset : ((Finset.range (N * K + 1)).filter fun s => 0 < s ∧ N ∣ s)
      = (Finset.range K).image (fun j => (j + 1) * N) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hs, hpos, c, rfl⟩
      have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      have hcK : c ≤ K := Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ hs) hN
      exact ⟨c - 1, by omega, by rw [Nat.sub_add_cancel hc, Nat.mul_comm]⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, Nat.mul_pos (Nat.succ_pos j) hN, dvd_mul_left N (j + 1)⟩
      have h2 : (j + 1) * N ≤ K * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
      rw [Nat.mul_comm N K]
      exact Nat.lt_succ_of_le h2
  unfold mar marbleSet
  rw [hset, Finset.image_image]
  rfl

theorem sum_cw {n : ℕ} (f : (Fin n → Fin 4) → ℚ) :
    ∑ w ∈ completedWalks n, f w
      = ∑ w : Fin n → Fin 4, if w ∈ completedWalks n then f w else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem step (N : ℕ) (kin : Bool)
    (g : ℕ → ℕ → Point → Finset Point → Finset Point → ℚ)
    (hg : ∀ r t p vis mb, g (r + 1) t p vis mb =
      ∑ v ∈ options p vis, stepWeight kin (options p vis) *
        g r (t + 1) v (insert v vis) (if N ∣ t + 1 then insert v mb else mb))
    (r m : ℕ) :
    ∑ w ∈ completedWalks m,
        walkWeight kin w * g (r + 1) m (position w m) (seen w m) (mar N w m)
    = ∑ w ∈ completedWalks (m + 1),
        walkWeight kin w *
          g r (m + 1) (position w (m + 1)) (seen w (m + 1)) (mar N w (m + 1)) := by
  rw [sum_cw, sum_cw, sum_sn]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hP : w ∈ completedWalks m
  · rw [if_pos hP, hg, sum_options, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : position w m + displacement j ∈ seen w m
    · have hn : ¬ (sn w j ∈ completedWalks (m + 1)) := fun h => ((mem_cw_sn w j).mp h).2 hj
      rw [if_pos hj, if_neg hn, mul_zero]
    · have hy : sn w j ∈ completedWalks (m + 1) := (mem_cw_sn w j).mpr ⟨hP, hj⟩
      rw [if_neg hj, if_pos hy, walkWeight_sn, position_sn_succ, seen_sn_succ, mar_sn]
      ring
  · rw [if_neg hP]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ (sn w j ∈ completedWalks (m + 1)) := fun h => hP ((mem_cw_sn w j).mp h).1
    rw [if_neg hn]

theorem key (N : ℕ) (kin : Bool)
    (g : ℕ → ℕ → Point → Finset Point → Finset Point → ℚ)
    (hg : ∀ r t p vis mb, g (r + 1) t p vis mb =
      ∑ v ∈ options p vis, stepWeight kin (options p vis) *
        g r (t + 1) v (insert v vis) (if N ∣ t + 1 then insert v mb else mb)) :
    ∀ r m n : ℕ, m + r = n →
      ∑ w ∈ completedWalks m,
          walkWeight kin w * g r m (position w m) (seen w m) (mar N w m)
      = ∑ w ∈ completedWalks n,
          walkWeight kin w * g 0 n (position w n) (seen w n) (mar N w n) := by
  intro r
  induction r with
  | zero =>
    intro m n h
    have hmn : m = n := by omega
    subst hmn
    rfl
  | succ r ih =>
    intro m n h
    rw [step N kin g hg r m]
    exact ih (m + 1) n (by omega)

theorem key0 (N : ℕ) (kin : Bool)
    (g : ℕ → ℕ → Point → Finset Point → Finset Point → ℚ)
    (hg : ∀ r t p vis mb, g (r + 1) t p vis mb =
      ∑ v ∈ options p vis, stepWeight kin (options p vis) *
        g r (t + 1) v (insert v vis) (if N ∣ t + 1 then insert v mb else mb))
    (n : ℕ) :
    g n 0 (0, 0) {(0, 0)} ∅
      = ∑ w ∈ completedWalks n,
          walkWeight kin w * g 0 n (position w n) (seen w n) (mar N w n) := by
  refine Eq.trans ?_ (key N kin g hg n 0 n (Nat.zero_add n))
  have hpos : ∀ w : Fin 0 → Fin 4, position w 0 = (0, 0) := by
    intro w
    unfold position
    exact Finset.sum_eq_zero (fun j _ => j.elim0)
  have hseen : ∀ w : Fin 0 → Fin 4, seen w 0 = {(0, 0)} := by
    intro w
    simp [seen, hpos]
  have hmar : ∀ w : Fin 0 → Fin 4, mar N w 0 = ∅ := by
    intro w
    simp [mar]
  have hww : ∀ w : Fin 0 → Fin 4, walkWeight kin w = 1 := by
    intro w
    simp [walkWeight]
  have hcw : completedWalks 0 = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    rw [mem_cw]
    intro s t hs ht _
    omega
  rw [hcw, Finset.univ_unique, Finset.sum_singleton, hpos, hseen, hmar, hww, one_mul]

theorem totals_zero_fst (N : ℕ) (kin : Bool) (t : ℕ) (p : Point) (vis mb : Finset Point) :
    (totals N kin 0 t p vis mb).1 = 1 := by
  simp [totals]

theorem totals_zero_snd (N : ℕ) (kin : Bool) (t : ℕ) (p : Point) (vis mb : Finset Point) :
    (totals N kin 0 t p vis mb).2 = (longestLine mb : ℚ) := by
  simp [totals]

theorem totals_succ_fst (N : ℕ) (kin : Bool) (r t : ℕ) (p : Point) (vis mb : Finset Point) :
    (totals N kin (r + 1) t p vis mb).1 =
      ∑ v ∈ options p vis, stepWeight kin (options p vis) *
        (totals N kin r (t + 1) v (insert v vis) (if N ∣ t + 1 then insert v mb else mb)).1 := by
  simp only [totals, Prod.fst_sum]

theorem totals_succ_snd (N : ℕ) (kin : Bool) (r t : ℕ) (p : Point) (vis mb : Finset Point) :
    (totals N kin (r + 1) t p vis mb).2 =
      ∑ v ∈ options p vis, stepWeight kin (options p vis) *
        (totals N kin r (t + 1) v (insert v vis) (if N ∣ t + 1 then insert v mb else mb)).2 := by
  simp only [totals, Prod.snd_sum]

theorem stepWeight_nonneg (kin : Bool) (s : Finset Point) : 0 ≤ stepWeight kin s := by
  unfold stepWeight
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact zero_le_one

theorem stepWeight_pos (kin : Bool) {s : Finset Point} (h : s.Nonempty) :
    0 < stepWeight kin s := by
  unfold stepWeight
  split_ifs
  · exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr h))
  · exact zero_lt_one

theorem totals_fst_nonneg (N : ℕ) (kin : Bool) :
    ∀ (r t : ℕ) (p : Point) (vis mb : Finset Point), 0 ≤ (totals N kin r t p vis mb).1 := by
  intro r
  induction r with
  | zero =>
    intro t p vis mb
    rw [totals_zero_fst]
    exact zero_le_one
  | succ r ih =>
    intro t p vis mb
    rw [totals_succ_fst]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (stepWeight_nonneg _ _) (ih _ _ _ _)

theorem totals_fst_pos (N : ℕ) (kin : Bool) :
    ∀ (r t : ℕ) (p : Point) (vis mb : Finset Point),
      (∀ q ∈ vis, q.1 ≤ p.1) → 0 < (totals N kin r t p vis mb).1 := by
  intro r
  induction r with
  | zero =>
    intro t p vis mb _
    rw [totals_zero_fst]
    exact zero_lt_one
  | succ r ih =>
    intro t p vis mb h
    rw [totals_succ_fst]
    have h1 : (p + displacement 0).1 = p.1 + 1 := by simp [displacement]
    have hv : p + displacement 0 ∈ options p vis := by
      unfold options
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, fun hmem => ?_⟩
      have h2 := h _ hmem
      rw [h1] at h2
      omega
    have hinv : ∀ q ∈ insert (p + displacement 0) vis, q.1 ≤ (p + displacement 0).1 := by
      intro q hq
      rcases Finset.mem_insert.mp hq with hq | hq
      · rw [hq]
      · have h2 := h q hq
        rw [h1]
        omega
    exact Finset.sum_pos'
      (fun v _ => mul_nonneg (stepWeight_nonneg _ _) (totals_fst_nonneg N kin _ _ _ _ _))
      ⟨p + displacement 0, hv, mul_pos (stepWeight_pos kin ⟨_, hv⟩) (ih _ _ _ _ hinv)⟩

theorem main_aux (N K : ℕ) (hN : 0 < N) (kin : Bool) :
    0 < (totals N kin (N * K) 0 (0, 0) {(0, 0)} ∅).1 ∧
    (totals N kin (N * K) 0 (0, 0) {(0, 0)} ∅).1
      = ∑ w ∈ completedWalks (N * K), walkWeight kin w ∧
    (totals N kin (N * K) 0 (0, 0) {(0, 0)} ∅).2
      = ∑ w ∈ completedWalks (N * K),
          walkWeight kin w * (longestLine (marbleSet w N K) : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply totals_fst_pos
    intro q hq
    rw [Finset.mem_singleton.mp hq]
  · have h := key0 N kin (fun r t p vis mb => (totals N kin r t p vis mb).1)
      (fun r t p vis mb => totals_succ_fst N kin r t p vis mb) (N * K)
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    show walkWeight kin w * (totals N kin 0 (N * K) (position w (N * K)) (seen w (N * K))
      (mar N w (N * K))).1 = walkWeight kin w
    rw [totals_zero_fst, mul_one]
  · have h := key0 N kin (fun r t p vis mb => (totals N kin r t p vis mb).2)
      (fun r t p vis mb => totals_succ_snd N kin r t p vis mb) (N * K)
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    show walkWeight kin w * (totals N kin 0 (N * K) (position w (N * K)) (seen w (N * K))
      (mar N w (N * K))).2 = walkWeight kin w * (longestLine (marbleSet w N K) : ℚ)
    rw [totals_zero_snd, mar_final w N K hN]

end MO406469Aux


theorem OMA.solution : OMA.R_mo_406469_R1.H2 :=
  fun N K hN _ kin => (MO406469Aux.main_aux N K hN kin).2.1
