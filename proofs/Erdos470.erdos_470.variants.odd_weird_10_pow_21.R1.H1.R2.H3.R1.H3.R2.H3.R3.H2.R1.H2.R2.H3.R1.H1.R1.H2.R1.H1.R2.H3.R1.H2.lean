import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1193,1,false)] 1195 2 (10^21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1201,1,false)] 1203 2 (10^21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1


namespace OMACombCase1


namespace ProofErdos470

private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x

private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

private lemma D1155_nodup : D1155.Nodup := by decide

private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x

private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)

private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide

private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall

private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1181 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))

private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1181 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1181 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1181 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1181, by ring⟩

private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1181 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1181 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1181 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hle : 1181 * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    omega
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1181 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1181 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1181 | hqz
      · have := Nat.le_of_dvd (by decide) hq1181; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)

private lemma prime_1193 : Nat.Prime 1193 := by norm_num
private lemma prime_1201 : Nat.Prime 1201 := by norm_num

private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1181 + Δ)
    (hΔ : Δ = 12 ∨ Δ = 20) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 1000)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 2500000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1181 + 1181 * ((y - 1158) / 1181) := by omega
  set k : ℕ := (y - 1158) / 1181
  set r : ℕ := (y - 1158) % 1181
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 2116 := by omega
  have hr2 : r ≤ 1180 := by omega
  by_cases hspec : k = 3 ∧ r = 1180 ∧ Δ = 12
  · rcases hspec with ⟨hk3, hr1180, hΔ12⟩
    have hq1193 : q = 1193 := by omega
    have hy5881 : y = 5881 := by omega
    have hsum : 1109 + 1181 * 0 + q * (c0 + 4) = y + q * c0 := by rw [hq1193, hy5881]; ring
    rw [← hsum]
    exact S_abc_mem q hqprime (by omega)
      (inI_subsetSum 1109 (by omega))
      (inI_subsetSum 0 (Or.inl rfl))
      (inI_subsetSum (c0 + 4) (by omega))
  · have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
        (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
          (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
          (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
        (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
        (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
      by_cases hk3 : k = 3
      · by_cases hr1143 : r ≤ 1143
        · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
        · refine ⟨3, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
      · by_cases hk1146 : k ≤ 1146
        · by_cases hr1143 : r ≤ 1143
          · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
          · by_cases hk6 : k = 6
            · refine ⟨5, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
        · by_cases hk1157 : k ≤ 1157
          · by_cases hk1150 : k ≤ 1150
            · by_cases ha : 1158 + r - Δ * 4 ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * 4
              · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
              · refine ⟨5, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · by_cases ha : 1158 + r - Δ * (k - 1146) ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * (k - 1146)
              · refine ⟨k - 1146, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
              · refine ⟨k - 1145, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
          · by_cases hk1161 : k ≤ 1161
            · by_cases hr1143 : r ≤ 1143
              · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
              · by_cases ha : 1158 + r - Δ * (k - 1146) ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * (k - 1146)
                · refine ⟨k - 1146, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
                · refine ⟨k - 1145, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · by_cases hr1143 : r ≤ 1143
              · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
              · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
    rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
    have hsum : (1158 + r - Δ * dc) + 1181 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
      zify [hdc_k, hdc_r]
      have hqZ : (q : ℤ) = 1181 + (Δ : ℤ) := by exact_mod_cast hqeq
      have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1181 * (k : ℤ) := by exact_mod_cast hk_eq
      nlinarith
    rw [← hsum]
    exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)

private lemma S_abc_covers_range (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3000000) :
    isSubsetSum (S_abc_set q) x := by
  have hqp : q.Prime := by
    rcases hq with rfl | rfl
    · exact prime_1193
    · exact prime_1201
  by_cases hbig : 2500000 < x
  · have hxeq : x = (x - q * 1000) + q * 1000 := by rcases hq with rfl | rfl <;> omega
    rw [hxeq]
    exact S_abc_step q (q - 1181) hqp (by omega) (by omega) 1000 (x - q * 1000) (Or.inr rfl)
      (by rcases hq with rfl | rfl <;> omega) (by rcases hq with rfl | rfl <;> omega)
  · have hxeq : x = x + q * 0 := by ring
    rw [hxeq]
    exact S_abc_step q (q - 1181) hqp (by omega) (by omega) 0 x (Or.inl rfl) hx1 (by omega)

private def isSmallSum (q x : ℕ) : Bool :=
  isSum1155 x ||
  (1181 ≤ x && isSum1155 (x - 1181)) ||
  (q ≤ x && isSum1155 (x - q)) ||
  (1181 + q ≤ x && isSum1155 (x - 1181 - q)) ||
  (3 * 1181 ≤ x && isSum1155 (x - 3 * 1181)) ||
  (3 * q ≤ x && isSum1155 (x - 3 * q))

private lemma isSmallSum_sound (q : ℕ) (hqprime : q.Prime) (hqgt : 1181 < q)
    (x : ℕ) (h : isSmallSum q x = true) : isSubsetSum (S_abc_set q) x := by
  unfold isSmallSum at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
  have h3s := inI_subsetSum 3 (Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩)))
  rcases h with ((((h | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound x h) h0 h0
    simpa using this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1181) h) h1 h0
    rwa [show x - 1181 + 1181 * 1 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - q) h) h0 h1
    rwa [show x - q + 1181 * 0 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1181 - q) h) h1 h1
    rwa [show x - 1181 - q + 1181 * 1 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * 1181) h) h3s h0
    rwa [show x - 3 * 1181 + 1181 * 3 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * q) h) h0 h3s
    rwa [show x - 3 * q + 1181 * 0 + q * 3 = x by omega] at this

private def gap5Pred (q x : ℕ) : Bool :=
  (x ≥ 4800) ||
  isSmallSum q x ||
  (1 ≤ x && isSmallSum q (x - 1)) ||
  (2 ≤ x && isSmallSum q (x - 2)) ||
  (3 ≤ x && isSmallSum q (x - 3)) ||
  (4 ≤ x && isSmallSum q (x - 4)) ||
  (5 ≤ x && isSmallSum q (x - 5))

private def mod3SmallPred (q x : ℕ) : Bool :=
  (x ≥ 4800) || !(x % 3 == 0 && x % 9 != 0 && x % 2 == 0) || (x == 3534) || isSmallSum q x

private lemma gap5_1193 : allPow2 (gap5Pred 1193) 13 0 = true := by decide
private lemma gap5_1201 : allPow2 (gap5Pred 1201) 13 0 = true := by decide
private lemma mod3Small_1193 : allPow2 (mod3SmallPred 1193) 13 0 = true := by decide
private lemma mod3Small_1201 : allPow2 (mod3SmallPred 1201) 13 0 = true := by decide

private lemma S_abc_small_mod3 (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) (hne : x ≠ 3534) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1193 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1201 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (((h | ((h | h) | h)) | h) | h)
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact absurd h hne
    · exact h
  rcases hq with rfl | rfl
  · exact isSmallSum_sound 1193 prime_1193 (by decide) x hsm
  · exact isSmallSum_sound 1201 prime_1201 (by decide) x hsm

private lemma S_abc_gap5 (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1193 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1201 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl
    · exact isSmallSum_sound 1193 prime_1193 (by decide) y hy
    · exact isSmallSum_sound 1201 prime_1201 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩

private lemma S_base_covers (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1610000000) :
    isSubsetSum (1155 * 1181 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1181 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1181 * q ≤ 1181 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1181 * q * y ≤ 1181 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1181 hwle
      have h2 : 1181 * 1155 < 1181 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1181 * q * y ≤ q * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left q hwle
      have h2 : q * 1155 < 1181 * q := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
      omega
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1181 * q) * ·) ⊆ (1155 * 1181 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3000000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_range q hq x hx1 hsmall)
  · rcases hq with rfl | rfl
    · by_cases hd2 : (x - 4800) / (1181 * 1193) = 2
      · have hxeq : (x - 1181 * 1193) + (1181 * 1193) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1193 (Or.inl rfl) (x - 1181 * 1193) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1181 * 1193)
        have hxeq : (x - (1181 * 1193) * d) + (1181 * 1193) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1193 (Or.inl rfl) (x - (1181 * 1193) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1181 * 1201) = 2
      · have hxeq : (x - 1181 * 1201) + (1181 * 1201) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1201 (Or.inr rfl) (x - 1181 * 1201) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1181 * 1201)
        have hxeq : (x - (1181 * 1201) * d) + (1181 * 1201) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1201 (Or.inr rfl) (x - (1181 * 1201) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))

private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 4800) (hU : 4800 ≤ U) :
    ∀ x, 4800 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 4800 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

private lemma S_base_ext_e1 (q : ℕ) (hq : q = 1193 ∨ q = 1201) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1181 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1181 ^ 2 * 385 ∉ (1155 * 1181 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1181 ∣ 3 * q := by
      have h1 : 1181 * (1181 * 385) ∣ (3 * q) * (1181 * 385) := by
        have heq1 : 1181 ^ 2 * 385 = 1181 * (1181 * 385) := by ring
        have heq2 : 1155 * 1181 * q = (3 * q) * (1181 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1181 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1181 ^ 2 * 1155 ∉ insert (1181 ^ 2 * 385) (1155 * 1181 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1181 ∣ q := by
      have h1 : 1181 * (1181 * 1155) ∣ q * (1181 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1181 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1181 ^ 2 * 1155) (insert (1181 ^ 2 * 385) (1155 * 1181 * q).divisors) ⊆
      (1155 * 1181 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))

private lemma S_base_ext_e2 (q : ℕ) (hq : q = 1193 ∨ q = 1201) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1181 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1181 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1181 := by
      have h1 : q * (q * 385) ∣ (3 * 1181) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1181 * q = (3 * 1181) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1181 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1181 := by
      have h1 : q * (q * 1155) ∣ 1181 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1181 * q = 1181 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq)
    (by rcases hq with rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl <;> decide) (by rcases hq with rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1181 * q).divisors) ⊆
      (1155 * 1181 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl <;> omega))

private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))

private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega

private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl

private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]

private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega

private lemma main_core (q next : ℕ) (hq : q = 1193 ∨ q = 1201) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1181 : Nat.Prime 1181 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl
    · exact prime_1193
    · exact prime_1201
  have hq_ge : 1193 ≤ q := by omega
  have hp3_ge : 1195 ≤ p3 := by omega
  have hp4_ge : 1197 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1181 ^ e1) :=
    (h1181.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1181 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl <;> decide)).symm
    · exact ((h1181.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1181 e1 h1181
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1181 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1181 * q * p3 * p4 * n =
        1155 * 2304 * ((1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 13000 := by
    have h1 : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1181 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1181 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1181 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1180 * (q - 1) * (1194 * p3) * (p4 - 1) ≤
        1195 * (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1194 * p3 ≤ 1195 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1180 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1180 * (q - 1) * 1194 * (p4 - 1) * p3 <
        1195 * 2304 * 1181 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1195)
      linarith
    have h6 : 2 * 1155 * 1180 * (q - 1) * 1194 * (p4 - 1) < 1195 * 2304 * 1181 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1181 ^ 4 ≤ 1181 ^ e1 * q ^ e2 := by
      calc 1181 ^ 4 ≤ 1181 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1181 ^ e1 * 1181 ^ e2 := pow_add 1181 e1 e2
        _ ≤ 1181 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1195 * 1197 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1195 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1197 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1181 ^ 4 * (1195 * 1197) ≤ n := by
      dsimp [n]
      calc 1155 * 1181 ^ 4 * (1195 * 1197)
          ≤ 1155 * (1181 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1181 ^ 4 * (1195 * 1197) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 16 * n := by
    have hp3' : 1194 * p3 ≤ 1195 * (p3 - 1) := by omega
    have hp4' : 1196 * p4 ≤ 1197 * (p4 - 1) := by omega
    have hprod : 1194 * 1196 * (p3 * p4) ≤ 1195 * 1197 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1181 * q) * (1195 * 1197) ≤
        20016 * (1155 * 1180 * (q - 1)) * (1194 * 1196) := by
      rcases hq with rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1181 * q * p3 * p4) ≤
        20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1181 * q * p3 * p4)) * (1194 * 1196) ≤
          (20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1194 * 1196) := by
        calc _ = (10000 * (2304 * 1181 * q)) * (1194 * 1196 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1181 * q)) * (1195 * 1197 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1181 * q) * (1195 * 1197)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20016 * (1155 * 1180 * (q - 1)) * (1194 * 1196)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20016 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1181 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1181 * q * p3 * p4)) * n := by ring
        _ ≤ (20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20016 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1181 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1181 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1181 ∣ 1181 ^ e1 := dvd_pow_self 1181 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · by_cases hR3534 : R = 3534
    · have hp3_lt : p3 < 2200 := by
        have h1 : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
            2304 * 1181 * q * p3 * p4 * n :=
          lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
        have h2 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1181 * q * p3 * p4 := by
          have h1' : (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
              (2304 * 1181 * q * p3 * p4) * n := by linarith only [h1]
          exact Nat.lt_of_mul_lt_mul_right h1'
        have hp43 : (p3 - 1) * p4 ≤ p3 * (p4 - 1) := by
          have hle : p3 ≤ p4 := by omega
          have h1p : 1 ≤ p3 := by omega
          have h2p : 1 ≤ p4 := by omega
          zify [h1p, h2p]
          linarith only [hle]
        have h3 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1) * p4 <
            2304 * 1181 * q * p3 * p3 * p4 := by
          have hmul1 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * ((p3 - 1) * p4) ≤
              2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 * (p4 - 1)) :=
            Nat.mul_le_mul_left _ hp43
          have hmul2 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < p3)
          linarith only [hmul1, hmul2]
        have h4 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1) < 2304 * 1181 * q * p3 * p3 :=
          Nat.lt_of_mul_lt_mul_right h3
        by_contra hge
        have hp3_big : 2200 ≤ p3 := by omega
        have hstep : 2199 * p3 ≤ 2200 * (p3 - 1) := by omega
        have hsq : 2199 * 2199 * (p3 * p3) ≤ 2200 * 2200 * ((p3 - 1) * (p3 - 1)) := by
          have := Nat.mul_le_mul hstep hstep
          calc 2199 * 2199 * (p3 * p3) = (2199 * p3) * (2199 * p3) := by ring
            _ ≤ (2200 * (p3 - 1)) * (2200 * (p3 - 1)) := this
            _ = 2200 * 2200 * ((p3 - 1) * (p3 - 1)) := by ring
        have hc : 2304 * 1181 * q * (2200 * 2200) ≤ 2 * 1155 * 1180 * (q - 1) * (2199 * 2199) := by
          rcases hq with rfl | rfl <;> decide
        have hmul1 : (2304 * 1181 * q * p3 * p3) * (2199 * 2199) ≤
            (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1)) * (2199 * 2199) := by
          have h1' : (2304 * 1181 * q) * (2199 * 2199 * (p3 * p3)) ≤
              (2304 * 1181 * q) * (2200 * 2200 * ((p3 - 1) * (p3 - 1))) := Nat.mul_le_mul_left _ hsq
          have h2' : (2304 * 1181 * q * (2200 * 2200)) * ((p3 - 1) * (p3 - 1)) ≤
              (2 * 1155 * 1180 * (q - 1) * (2199 * 2199)) * ((p3 - 1) * (p3 - 1)) := Nat.mul_le_mul_right _ hc
          have h3' := le_trans h1' (by simpa [mul_assoc, mul_comm, mul_left_comm] using h2')
          simpa [mul_assoc, mul_comm, mul_left_comm] using h3'
        have hle := Nat.le_of_mul_le_mul_right hmul1 (by decide)
        omega
      have hp3_mem : p3 ∈ n.divisors := by
        rw [Nat.mem_divisors]
        refine ⟨dvd_trans (dvd_pow_self p3 (show e3 ≠ 0 by omega)) ?_, by omega⟩
        dsimp [n]; exact ⟨1155 * 1181 ^ e1 * q ^ e2 * p4 ^ e4, by ring⟩
      have hp3_not_A : p3 ∉ A.divisors := by
        rw [Nat.mem_divisors]
        rintro ⟨hdvd, _⟩
        have hcop_p3 : Nat.Coprime p3 A :=
          (hcop3.coprime_dvd_right (dvd_pow_self p3 (show e3 ≠ 0 by omega))).symm
        exact hp3.coprime_iff_not_dvd.mp hcop_p3 hdvd
      change isSubsetSum n.divisors R
      rw [hR3534]
      by_cases hp3_big : 1233 ≤ p3
      · have ha : isSubsetSum A.divisors (3534 - p3) :=
          isSubsetSum_mono ((Finset.subset_union_left.trans Finset.subset_union_left).trans
            ((S_abc_subset_divisors q (by omega)).trans hA_sub))
            (inI_subsetSum (3534 - p3) (by omega))
        rcases ha with ⟨s, hs, hsum⟩
        refine ⟨insert p3 s, Finset.insert_subset hp3_mem (hs.trans hAn_sub), ?_⟩
        rw [Finset.sum_insert (fun hm => hp3_not_A (hs hm)), hsum]; omega
      · have ha : isSubsetSum (S_abc_set q) (3534 - p3) := by
          have h1 := inI_subsetSum (3534 - p3 - q) (by omega)
          have h0 := isSubsetSum_zero (1155 : ℕ).divisors
          have hq1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
          have hqprime : q.Prime := by rcases hq with rfl | rfl; exact prime_1193; exact prime_1201
          have := S_abc_mem q hqprime (by omega) h1 h0 hq1
          rwa [show 3534 - p3 - q + 1181 * 0 + q * 1 = 3534 - p3 by omega] at this
        rcases isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) ha with ⟨s, hs, hsum⟩
        refine ⟨insert p3 s, Finset.insert_subset hp3_mem (hs.trans hAn_sub), ?_⟩
        rw [Finset.sum_insert (fun hm => hp3_not_A (hs hm)), hsum]; omega
    · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
        (S_abc_small_mod3 q hq R hR_small hR_mod3 hR_mod9 hR_even hR3534)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1610000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_covers q hq
      have h1 := prop_prime_pow A p3 e3 1610000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1610000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1610000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1610000000 ≤ 1610000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1610000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1610000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 1610000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1610000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1610000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1610000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le

lemma solve_closes_1181 (q next : ℕ) (hq : q = 1193 ∨ q = 1201) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1181 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird

end ProofErdos470

theorem Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_case1Proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 :=
  ProofErdos470.solve_closes_1181 1193 1195 (Or.inl rfl) rfl

end OMACombCase1


namespace OMACombCase2


namespace ProofErdos470

private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x

private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

private lemma D1155_nodup : D1155.Nodup := by decide

private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x

private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)

private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide

private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall

private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1181 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))

private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1181 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1181 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1181 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1181, by ring⟩

private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1181 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1181 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1181 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hle : 1181 * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    omega
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1181 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1181 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1181 | hqz
      · have := Nat.le_of_dvd (by decide) hq1181; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)

private lemma prime_1193 : Nat.Prime 1193 := by norm_num
private lemma prime_1201 : Nat.Prime 1201 := by norm_num

private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1181 + Δ)
    (hΔ : Δ = 12 ∨ Δ = 20) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 1000)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 2500000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1181 + 1181 * ((y - 1158) / 1181) := by omega
  set k : ℕ := (y - 1158) / 1181
  set r : ℕ := (y - 1158) % 1181
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 2116 := by omega
  have hr2 : r ≤ 1180 := by omega
  by_cases hspec : k = 3 ∧ r = 1180 ∧ Δ = 12
  · rcases hspec with ⟨hk3, hr1180, hΔ12⟩
    have hq1193 : q = 1193 := by omega
    have hy5881 : y = 5881 := by omega
    have hsum : 1109 + 1181 * 0 + q * (c0 + 4) = y + q * c0 := by rw [hq1193, hy5881]; ring
    rw [← hsum]
    exact S_abc_mem q hqprime (by omega)
      (inI_subsetSum 1109 (by omega))
      (inI_subsetSum 0 (Or.inl rfl))
      (inI_subsetSum (c0 + 4) (by omega))
  · have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
        (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
          (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
          (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
        (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
        (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
      by_cases hk3 : k = 3
      · by_cases hr1143 : r ≤ 1143
        · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
        · refine ⟨3, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
      · by_cases hk1146 : k ≤ 1146
        · by_cases hr1143 : r ≤ 1143
          · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
          · by_cases hk6 : k = 6
            · refine ⟨5, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
        · by_cases hk1157 : k ≤ 1157
          · by_cases hk1150 : k ≤ 1150
            · by_cases ha : 1158 + r - Δ * 4 ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * 4
              · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
              · refine ⟨5, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · by_cases ha : 1158 + r - Δ * (k - 1146) ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * (k - 1146)
              · refine ⟨k - 1146, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
              · refine ⟨k - 1145, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
          · by_cases hk1161 : k ≤ 1161
            · by_cases hr1143 : r ≤ 1143
              · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
              · by_cases ha : 1158 + r - Δ * (k - 1146) ≤ 1146 ∨ 1158 ≤ 1158 + r - Δ * (k - 1146)
                · refine ⟨k - 1146, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
                · refine ⟨k - 1145, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
            · by_cases hr1143 : r ≤ 1143
              · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
              · refine ⟨4, by omega, ?_, ?_, by omega, by omega⟩ <;> (rcases hΔ with rfl | rfl <;> omega)
    rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
    have hsum : (1158 + r - Δ * dc) + 1181 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
      zify [hdc_k, hdc_r]
      have hqZ : (q : ℤ) = 1181 + (Δ : ℤ) := by exact_mod_cast hqeq
      have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1181 * (k : ℤ) := by exact_mod_cast hk_eq
      nlinarith
    rw [← hsum]
    exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)

private lemma S_abc_covers_range (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3000000) :
    isSubsetSum (S_abc_set q) x := by
  have hqp : q.Prime := by
    rcases hq with rfl | rfl
    · exact prime_1193
    · exact prime_1201
  by_cases hbig : 2500000 < x
  · have hxeq : x = (x - q * 1000) + q * 1000 := by rcases hq with rfl | rfl <;> omega
    rw [hxeq]
    exact S_abc_step q (q - 1181) hqp (by omega) (by omega) 1000 (x - q * 1000) (Or.inr rfl)
      (by rcases hq with rfl | rfl <;> omega) (by rcases hq with rfl | rfl <;> omega)
  · have hxeq : x = x + q * 0 := by ring
    rw [hxeq]
    exact S_abc_step q (q - 1181) hqp (by omega) (by omega) 0 x (Or.inl rfl) hx1 (by omega)

private def isSmallSum (q x : ℕ) : Bool :=
  isSum1155 x ||
  (1181 ≤ x && isSum1155 (x - 1181)) ||
  (q ≤ x && isSum1155 (x - q)) ||
  (1181 + q ≤ x && isSum1155 (x - 1181 - q)) ||
  (3 * 1181 ≤ x && isSum1155 (x - 3 * 1181)) ||
  (3 * q ≤ x && isSum1155 (x - 3 * q))

private lemma isSmallSum_sound (q : ℕ) (hqprime : q.Prime) (hqgt : 1181 < q)
    (x : ℕ) (h : isSmallSum q x = true) : isSubsetSum (S_abc_set q) x := by
  unfold isSmallSum at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
  have h3s := inI_subsetSum 3 (Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩)))
  rcases h with ((((h | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound x h) h0 h0
    simpa using this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1181) h) h1 h0
    rwa [show x - 1181 + 1181 * 1 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - q) h) h0 h1
    rwa [show x - q + 1181 * 0 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1181 - q) h) h1 h1
    rwa [show x - 1181 - q + 1181 * 1 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * 1181) h) h3s h0
    rwa [show x - 3 * 1181 + 1181 * 3 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * q) h) h0 h3s
    rwa [show x - 3 * q + 1181 * 0 + q * 3 = x by omega] at this

private def gap5Pred (q x : ℕ) : Bool :=
  (x ≥ 4800) ||
  isSmallSum q x ||
  (1 ≤ x && isSmallSum q (x - 1)) ||
  (2 ≤ x && isSmallSum q (x - 2)) ||
  (3 ≤ x && isSmallSum q (x - 3)) ||
  (4 ≤ x && isSmallSum q (x - 4)) ||
  (5 ≤ x && isSmallSum q (x - 5))

private def mod3SmallPred (q x : ℕ) : Bool :=
  (x ≥ 4800) || !(x % 3 == 0 && x % 9 != 0 && x % 2 == 0) || (x == 3534) || isSmallSum q x

private lemma gap5_1193 : allPow2 (gap5Pred 1193) 13 0 = true := by decide
private lemma gap5_1201 : allPow2 (gap5Pred 1201) 13 0 = true := by decide
private lemma mod3Small_1193 : allPow2 (mod3SmallPred 1193) 13 0 = true := by decide
private lemma mod3Small_1201 : allPow2 (mod3SmallPred 1201) 13 0 = true := by decide

private lemma S_abc_small_mod3 (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) (hne : x ≠ 3534) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1193 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1201 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (((h | ((h | h) | h)) | h) | h)
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact absurd h hne
    · exact h
  rcases hq with rfl | rfl
  · exact isSmallSum_sound 1193 prime_1193 (by decide) x hsm
  · exact isSmallSum_sound 1201 prime_1201 (by decide) x hsm

private lemma S_abc_gap5 (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1193 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1201 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl
    · exact isSmallSum_sound 1193 prime_1193 (by decide) y hy
    · exact isSmallSum_sound 1201 prime_1201 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩

private lemma S_base_covers (q : ℕ) (hq : q = 1193 ∨ q = 1201)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1610000000) :
    isSubsetSum (1155 * 1181 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1181 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1181 * q ≤ 1181 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1181 * q * y ≤ 1181 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1181 hwle
      have h2 : 1181 * 1155 < 1181 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1181 * q * y ≤ q * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left q hwle
      have h2 : q * 1155 < 1181 * q := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
      omega
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1181 * q) * ·) ⊆ (1155 * 1181 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3000000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_range q hq x hx1 hsmall)
  · rcases hq with rfl | rfl
    · by_cases hd2 : (x - 4800) / (1181 * 1193) = 2
      · have hxeq : (x - 1181 * 1193) + (1181 * 1193) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1193 (Or.inl rfl) (x - 1181 * 1193) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1181 * 1193)
        have hxeq : (x - (1181 * 1193) * d) + (1181 * 1193) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1193 (Or.inl rfl) (x - (1181 * 1193) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1181 * 1201) = 2
      · have hxeq : (x - 1181 * 1201) + (1181 * 1201) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1201 (Or.inr rfl) (x - 1181 * 1201) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1181 * 1201)
        have hxeq : (x - (1181 * 1201) * d) + (1181 * 1201) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1201 (Or.inr rfl) (x - (1181 * 1201) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))

private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 4800) (hU : 4800 ≤ U) :
    ∀ x, 4800 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 4800 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

private lemma S_base_ext_e1 (q : ℕ) (hq : q = 1193 ∨ q = 1201) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1181 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1181 ^ 2 * 385 ∉ (1155 * 1181 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1181 ∣ 3 * q := by
      have h1 : 1181 * (1181 * 385) ∣ (3 * q) * (1181 * 385) := by
        have heq1 : 1181 ^ 2 * 385 = 1181 * (1181 * 385) := by ring
        have heq2 : 1155 * 1181 * q = (3 * q) * (1181 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1181 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1181 ^ 2 * 1155 ∉ insert (1181 ^ 2 * 385) (1155 * 1181 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1181 ∣ q := by
      have h1 : 1181 * (1181 * 1155) ∣ q * (1181 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1181 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1181 ^ 2 * 1155) (insert (1181 ^ 2 * 385) (1155 * 1181 * q).divisors) ⊆
      (1155 * 1181 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))

private lemma S_base_ext_e2 (q : ℕ) (hq : q = 1193 ∨ q = 1201) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1181 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1181 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1181 := by
      have h1 : q * (q * 385) ∣ (3 * 1181) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1181 * q = (3 * 1181) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1181 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1181 := by
      have h1 : q * (q * 1155) ∣ 1181 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1181 * q = 1181 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq)
    (by rcases hq with rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl <;> decide) (by rcases hq with rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1181 * q).divisors) ⊆
      (1155 * 1181 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1181, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl <;> omega))

private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))

private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega

private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl

private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]

private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega

private lemma main_core (q next : ℕ) (hq : q = 1193 ∨ q = 1201) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1181 : Nat.Prime 1181 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl
    · exact prime_1193
    · exact prime_1201
  have hq_ge : 1193 ≤ q := by omega
  have hp3_ge : 1195 ≤ p3 := by omega
  have hp4_ge : 1197 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1181 ^ e1) :=
    (h1181.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1181 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl <;> decide)).symm
    · exact ((h1181.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1181 e1 h1181
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1181 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1181 * q * p3 * p4 * n =
        1155 * 2304 * ((1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 13000 := by
    have h1 : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1181 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1181 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1181 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1180 * (q - 1) * (1194 * p3) * (p4 - 1) ≤
        1195 * (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1194 * p3 ≤ 1195 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1180 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1180 * (q - 1) * 1194 * (p4 - 1) * p3 <
        1195 * 2304 * 1181 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1195)
      linarith
    have h6 : 2 * 1155 * 1180 * (q - 1) * 1194 * (p4 - 1) < 1195 * 2304 * 1181 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1181 ^ 4 ≤ 1181 ^ e1 * q ^ e2 := by
      calc 1181 ^ 4 ≤ 1181 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1181 ^ e1 * 1181 ^ e2 := pow_add 1181 e1 e2
        _ ≤ 1181 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1195 * 1197 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1195 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1197 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1181 ^ 4 * (1195 * 1197) ≤ n := by
      dsimp [n]
      calc 1155 * 1181 ^ 4 * (1195 * 1197)
          ≤ 1155 * (1181 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1181 ^ 4 * (1195 * 1197) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 16 * n := by
    have hp3' : 1194 * p3 ≤ 1195 * (p3 - 1) := by omega
    have hp4' : 1196 * p4 ≤ 1197 * (p4 - 1) := by omega
    have hprod : 1194 * 1196 * (p3 * p4) ≤ 1195 * 1197 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1181 * q) * (1195 * 1197) ≤
        20016 * (1155 * 1180 * (q - 1)) * (1194 * 1196) := by
      rcases hq with rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1181 * q * p3 * p4) ≤
        20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1181 * q * p3 * p4)) * (1194 * 1196) ≤
          (20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1194 * 1196) := by
        calc _ = (10000 * (2304 * 1181 * q)) * (1194 * 1196 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1181 * q)) * (1195 * 1197 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1181 * q) * (1195 * 1197)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20016 * (1155 * 1180 * (q - 1)) * (1194 * 1196)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20016 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1181 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1181 * q * p3 * p4)) * n := by ring
        _ ≤ (20016 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20016 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1181 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1181 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1181 ∣ 1181 ^ e1 := dvd_pow_self 1181 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · by_cases hR3534 : R = 3534
    · have hp3_lt : p3 < 2200 := by
        have h1 : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
            2304 * 1181 * q * p3 * p4 * n :=
          lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
        have h2 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1181 * q * p3 * p4 := by
          have h1' : (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
              (2304 * 1181 * q * p3 * p4) * n := by linarith only [h1]
          exact Nat.lt_of_mul_lt_mul_right h1'
        have hp43 : (p3 - 1) * p4 ≤ p3 * (p4 - 1) := by
          have hle : p3 ≤ p4 := by omega
          have h1p : 1 ≤ p3 := by omega
          have h2p : 1 ≤ p4 := by omega
          zify [h1p, h2p]
          linarith only [hle]
        have h3 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1) * p4 <
            2304 * 1181 * q * p3 * p3 * p4 := by
          have hmul1 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * ((p3 - 1) * p4) ≤
              2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 * (p4 - 1)) :=
            Nat.mul_le_mul_left _ hp43
          have hmul2 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < p3)
          linarith only [hmul1, hmul2]
        have h4 : 2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1) < 2304 * 1181 * q * p3 * p3 :=
          Nat.lt_of_mul_lt_mul_right h3
        by_contra hge
        have hp3_big : 2200 ≤ p3 := by omega
        have hstep : 2199 * p3 ≤ 2200 * (p3 - 1) := by omega
        have hsq : 2199 * 2199 * (p3 * p3) ≤ 2200 * 2200 * ((p3 - 1) * (p3 - 1)) := by
          have := Nat.mul_le_mul hstep hstep
          calc 2199 * 2199 * (p3 * p3) = (2199 * p3) * (2199 * p3) := by ring
            _ ≤ (2200 * (p3 - 1)) * (2200 * (p3 - 1)) := this
            _ = 2200 * 2200 * ((p3 - 1) * (p3 - 1)) := by ring
        have hc : 2304 * 1181 * q * (2200 * 2200) ≤ 2 * 1155 * 1180 * (q - 1) * (2199 * 2199) := by
          rcases hq with rfl | rfl <;> decide
        have hmul1 : (2304 * 1181 * q * p3 * p3) * (2199 * 2199) ≤
            (2 * 1155 * 1180 * (q - 1) * (p3 - 1) * (p3 - 1)) * (2199 * 2199) := by
          have h1' : (2304 * 1181 * q) * (2199 * 2199 * (p3 * p3)) ≤
              (2304 * 1181 * q) * (2200 * 2200 * ((p3 - 1) * (p3 - 1))) := Nat.mul_le_mul_left _ hsq
          have h2' : (2304 * 1181 * q * (2200 * 2200)) * ((p3 - 1) * (p3 - 1)) ≤
              (2 * 1155 * 1180 * (q - 1) * (2199 * 2199)) * ((p3 - 1) * (p3 - 1)) := Nat.mul_le_mul_right _ hc
          have h3' := le_trans h1' (by simpa [mul_assoc, mul_comm, mul_left_comm] using h2')
          simpa [mul_assoc, mul_comm, mul_left_comm] using h3'
        have hle := Nat.le_of_mul_le_mul_right hmul1 (by decide)
        omega
      have hp3_mem : p3 ∈ n.divisors := by
        rw [Nat.mem_divisors]
        refine ⟨dvd_trans (dvd_pow_self p3 (show e3 ≠ 0 by omega)) ?_, by omega⟩
        dsimp [n]; exact ⟨1155 * 1181 ^ e1 * q ^ e2 * p4 ^ e4, by ring⟩
      have hp3_not_A : p3 ∉ A.divisors := by
        rw [Nat.mem_divisors]
        rintro ⟨hdvd, _⟩
        have hcop_p3 : Nat.Coprime p3 A :=
          (hcop3.coprime_dvd_right (dvd_pow_self p3 (show e3 ≠ 0 by omega))).symm
        exact hp3.coprime_iff_not_dvd.mp hcop_p3 hdvd
      change isSubsetSum n.divisors R
      rw [hR3534]
      by_cases hp3_big : 1233 ≤ p3
      · have ha : isSubsetSum A.divisors (3534 - p3) :=
          isSubsetSum_mono ((Finset.subset_union_left.trans Finset.subset_union_left).trans
            ((S_abc_subset_divisors q (by omega)).trans hA_sub))
            (inI_subsetSum (3534 - p3) (by omega))
        rcases ha with ⟨s, hs, hsum⟩
        refine ⟨insert p3 s, Finset.insert_subset hp3_mem (hs.trans hAn_sub), ?_⟩
        rw [Finset.sum_insert (fun hm => hp3_not_A (hs hm)), hsum]; omega
      · have ha : isSubsetSum (S_abc_set q) (3534 - p3) := by
          have h1 := inI_subsetSum (3534 - p3 - q) (by omega)
          have h0 := isSubsetSum_zero (1155 : ℕ).divisors
          have hq1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
          have hqprime : q.Prime := by rcases hq with rfl | rfl; exact prime_1193; exact prime_1201
          have := S_abc_mem q hqprime (by omega) h1 h0 hq1
          rwa [show 3534 - p3 - q + 1181 * 0 + q * 1 = 3534 - p3 by omega] at this
        rcases isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) ha with ⟨s, hs, hsum⟩
        refine ⟨insert p3 s, Finset.insert_subset hp3_mem (hs.trans hAn_sub), ?_⟩
        rw [Finset.sum_insert (fun hm => hp3_not_A (hs hm)), hsum]; omega
    · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
        (S_abc_small_mod3 q hq R hR_small hR_mod3 hR_mod9 hR_even hR3534)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1610000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_covers q hq
      have h1 := prop_prime_pow A p3 e3 1610000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1610000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1610000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1610000000 ≤ 1610000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1610000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1610000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 1610000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1610000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1610000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1610000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 16 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 16 * n := hR_tight
            _ = (16 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le

lemma solve_closes_1181 (q next : ℕ) (hq : q = 1193 ∨ q = 1201) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1181 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird

end ProofErdos470

theorem Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_case2Proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H2 :=
  ProofErdos470.solve_closes_1181 1201 1203 (Or.inr rfl) rfl

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.main OMACombCase1.Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_case1Proof OMACombCase2.Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_case2Proof
