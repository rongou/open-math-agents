import OMAReductions.R_oeis_a239066_R1

/-!
Degree-seven ideal multigrade exclusion.

The residue code searches are restricted by cyclic averaging.
Large integer linear elimination is replaced by a translated
polynomial-periodic triangular certificate.

Zero inner products are eliminated before expanding finite sums.

Credit: @AlexZander-666
-/

namespace FastMultigrade239066

open scoped BigOperators
open OMA.S_oeis_a239066

private def dot {n : ℕ} (a c : Fin n → ℤ) : ℤ :=
  (List.ofFn fun i => a i * c i).sum

private theorem dot_eq {n : ℕ} (a c : Fin n → ℤ) :
    dot a c = ∑ i, a i * c i :=
  Fin.sum_ofFn _

private theorem dot_right_zero {n : ℕ}
    (a c : Fin n → ℤ)
    (h : ∀ i, c i = 0) :
    dot a c = 0 := by
  rw [dot_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, mul_zero]

private theorem dot_left_zero {n : ℕ}
    (a c : Fin n → ℤ)
    (h : ∀ i, a i = 0) :
    dot a c = 0 := by
  rw [dot_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, zero_mul]

private def l1 {n : ℕ} (c : Fin n → ℤ) : ℤ :=
  ∑ i, |c i|

private def base (j : Fin 50) : ℤ :=
  ((j.val + 1 : ℕ) : ℤ)

private def moment (k : Fin 8) (j : Fin 50) : ℤ :=
  base j ^ k.val

private def indicator (p r : ℕ) (j : Fin 50) : ℤ :=
  if (j.val + 1) % p = r then 1 else 0

private def hist (p : ℕ) (c : Fin 50 → ℤ)
    (r : Fin p) : ℤ :=
  dot (indicator p r.val) c

private theorem dot_combine {n d : ℕ}
    (u : Fin d → ℤ) (R : Fin d → Fin n → ℤ)
    (c : Fin n → ℤ) :
    dot (fun j => dot u (fun k => R k j)) c =
      dot u (fun k => dot (R k) c) := by
  simp only [dot_eq, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem dot_sub {n : ℕ}
    (a x y : Fin n → ℤ) :
    dot a (fun j => x j - y j) =
      dot a x - dot a y := by
  simp [dot_eq, mul_sub, Finset.sum_sub_distrib]

private theorem row_sub {n : ℕ}
    (a b c : Fin n → ℤ) :
    dot (fun j => a j - b j) c =
      dot a c - dot b c := by
  simp [dot_eq, sub_mul, Finset.sum_sub_distrib]

private theorem row_add {n : ℕ}
    (a b c : Fin n → ℤ) :
    dot (fun j => a j + b j) c =
      dot a c + dot b c := by
  simp [dot_eq, add_mul, Finset.sum_add_distrib]

private theorem dot_bound {n : ℕ}
    (a c : Fin n → ℤ) (b : ℤ)
    (hb : ∀ j, |a j| ≤ b) :
    |dot a c| ≤ b * l1 c := by
  rw [dot_eq]
  calc
    |∑ j, a j * c j| ≤
        ∑ j, |a j * c j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |a j| * |c j| := by
      simp only [abs_mul]
    _ ≤ ∑ j, b * |c j| := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (hb j) (abs_nonneg _)
    _ = b * l1 c := by
      simp [l1, Finset.mul_sum]

private theorem sum_mod {α : Type*}
    (q : ℤ) (s : Finset α) (a b : α → ℤ)
    (h : ∀ i ∈ s, Int.ModEq q (a i) (b i)) :
    Int.ModEq q (∑ i ∈ s, a i)
      (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      apply Int.ModEq.add
      · exact h i (by simp)
      · apply ih
        intro j hj
        exact h j (by simp [hj])

private theorem dot_mod {n : ℕ} (q : ℤ)
    (a b x y : Fin n → ℤ)
    (ha : ∀ i, Int.ModEq q (a i) (b i))
    (hx : ∀ i, Int.ModEq q (x i) (y i)) :
    Int.ModEq q (dot a x) (dot b y) := by
  rw [dot_eq, dot_eq]
  apply sum_mod
  intro i _
  exact (ha i).mul (hx i)

private theorem moment_mod (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (q : ℤ) (a : Fin 50 → ℤ) (u : Fin 8 → ℤ)
    (cert : ∀ j, Int.ModEq q (a j)
      (dot u (fun k => moment k j))) :
    Int.ModEq q (dot a c) 0 := by
  have h := dot_mod q a
    (fun j => dot u (fun k => moment k j))
    c c cert (fun _ => Int.ModEq.refl _)
  rw [dot_combine] at h
  have hz : dot u (fun k => dot (moment k) c) = 0 :=
    dot_right_zero u (fun k => dot (moment k) c) hm
  rw [hz] at h
  exact h

private def resIndex (p : ℕ) (hp : 0 < p)
    (j : Fin 50) : Fin p :=
  ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩

private theorem hist_dot (p : ℕ) (hp : 0 < p)
    (a : Fin p → ℤ) (c : Fin 50 → ℤ) :
    dot a (hist p c) =
      dot (fun j => a (resIndex p hp j)) c := by
  classical
  simp only [hist, dot_eq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (resIndex p hp j)]
  · simp [indicator, resIndex]
  · intro r _ hne
    have hn : (j.val + 1) % p ≠ r.val := by
      intro h
      apply hne
      apply Fin.ext
      exact h.symm
    simp [indicator, hn]
  · simp

private theorem component_bound {n : ℕ}
    (v : Fin n → ℤ)
    (hs : ∑ j, v j = 0)
    (hl : l1 v ≤ 16) (i : Fin n) :
    |v i| ≤ 8 := by
  classical
  have h1 :
      (∑ j ∈ Finset.univ.erase i, v j) + v i =
        ∑ j, v j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have h2 :
      (∑ j ∈ Finset.univ.erase i, |v j|) + |v i| =
        l1 v :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have ha := Finset.abs_sum_le_sum_abs v (Finset.univ.erase i)
  have he : (∑ j ∈ Finset.univ.erase i, v j) = -v i := by
    omega
  rw [he, abs_neg] at ha
  omega

private theorem hist_info (p : ℕ) (hp : 0 < p)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    (∑ r : Fin p, hist p c r) = 0 ∧
    l1 (hist p c) ≤ 16 ∧
    ∀ r : Fin p, |hist p c r| ≤ 8 := by
  have h0 : ∑ j, c j = 0 := by
    simpa [dot_eq, moment] using hm 0
  have hs : ∑ r : Fin p, hist p c r = 0 := by
    have h := hist_dot p hp (fun _ => 1) c
    simpa [dot_eq, h0] using h
  have ha (r : Fin p) :
      |hist p c r| ≤ hist p (fun j => |c j|) r := by
    simp only [hist, dot_eq]
    calc
      |∑ j, indicator p r.val j * c j| ≤
          ∑ j, |indicator p r.val j * c j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        unfold indicator
        split <;> simp
  have hb : l1 (hist p c) ≤ l1 c := by
    calc
      l1 (hist p c) ≤
          ∑ r : Fin p, hist p (fun j => |c j|) r :=
        Finset.sum_le_sum (fun r _ => ha r)
      _ = l1 c := by
        simpa [dot_eq, l1] using
          hist_dot p hp (fun _ => 1) (fun j => |c j|)
  have hh : l1 (hist p c) ≤ 16 := hb.trans hl
  exact ⟨hs, hh, component_bound _ hs hh⟩

private def indCoeff (r e : ℕ) (k : Fin 8) : ℤ :=
  (if k.val = 0 then 1 else 0) -
    (Nat.choose e k.val : ℤ) *
      (-(r : ℤ)) ^ (e - k.val)

set_option maxHeartbeats 3000000 in
private theorem cert2 (r : Fin 2) :
    ∀ j : Fin 50, Int.ModEq 16
      (indicator 2 r.val j)
      (dot (indCoeff r.val 4) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert3 (r : Fin 3) :
    ∀ j : Fin 50, Int.ModEq 9
      (indicator 3 r.val j)
      (dot (indCoeff r.val 6) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert5 (r : Fin 5) :
    ∀ j : Fin 50, Int.ModEq 5
      (indicator 5 r.val j)
      (dot (indCoeff r.val 4) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert7 (r : Fin 7) :
    ∀ j : Fin 50, Int.ModEq 7
      (indicator 7 r.val j)
      (dot (indCoeff r.val 6) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

private theorem hist2_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) (r : Fin 2) :
    hist 2 c r = 0 := by
  have hb := abs_le.mp
    ((hist_info 2 (by decide) c hm hl).2.2 r)
  have hd : Int.ModEq 16 (hist 2 c r) 0 :=
    moment_mod c hm 16 (indicator 2 r.val)
      (indCoeff r.val 4) (cert2 r)
  have he := Int.modEq_zero_iff_dvd.mp hd
  obtain ⟨q, hq⟩ := he
  omega

private theorem hist3_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) (r : Fin 3) :
    hist 3 c r = 0 := by
  have hb := abs_le.mp
    ((hist_info 3 (by decide) c hm hl).2.2 r)
  have hd : Int.ModEq 9 (hist 3 c r) 0 :=
    moment_mod c hm 9 (indicator 3 r.val)
      (indCoeff r.val 6) (cert3 r)
  have he := Int.modEq_zero_iff_dvd.mp hd
  obtain ⟨q, hq⟩ := he
  omega

private theorem sparse_pair {n : ℕ}
    (v : Fin n → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1)
    (hs : ∑ i, v i = 0)
    (hl : l1 v ≤ 2)
    (hn : ¬ ∀ i, v i = 0) :
    ∃ a b : Fin n,
      v a = 1 ∧ v b = -1 ∧ a ≠ b ∧
      ∀ i, i ≠ a → i ≠ b → v i = 0 := by
  classical
  obtain ⟨r, hr⟩ := not_forall.mp hn
  have hpos : ∃ a, v a = 1 := by
    by_contra h
    push_neg at h
    have hle (i : Fin n) : v i ≤ 0 := by
      rcases hv i with hi | hi | hi <;>
        have hh := h i <;> omega
    have hneg : v r < 0 := by
      have hh := hle r
      omega
    have he := Finset.sum_erase_add
      Finset.univ v (Finset.mem_univ r)
    have hh :
        (∑ i ∈ Finset.univ.erase r, v i) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hle i)
    omega
  obtain ⟨a, ha⟩ := hpos
  have hneg : ∃ b, v b = -1 := by
    by_contra h
    push_neg at h
    have hge (i : Fin n) : 0 ≤ v i := by
      rcases hv i with hi | hi | hi <;>
        have hh := h i <;> omega
    have he := Finset.sum_erase_add
      Finset.univ v (Finset.mem_univ a)
    have hh :
        0 ≤ ∑ i ∈ Finset.univ.erase a, v i :=
      Finset.sum_nonneg (fun i _ => hge i)
    omega
  obtain ⟨b, hb⟩ := hneg
  have hab : a ≠ b := by
    intro he
    rw [he, hb] at ha
    omega
  refine ⟨a, b, ha, hb, hab, ?_⟩
  intro i hia hib
  let s := (Finset.univ.erase a).erase b
  have hbm : b ∈ (Finset.univ : Finset (Fin n)).erase a := by
    simp [Ne.symm hab]
  have hdecomp :
      (∑ j ∈ s, |v j|) + |v b| + |v a| = l1 v := by
    calc
      _ = (∑ j ∈ Finset.univ.erase a, |v j|) + |v a| := by
        dsimp [s]
        rw [Finset.sum_erase_add _ _ hbm]
      _ = _ :=
        Finset.sum_erase_add _ _ (Finset.mem_univ a)
  rw [ha, hb] at hdecomp
  norm_num at hdecomp
  have hle : (∑ j ∈ s, |v j|) ≤ 0 := by omega
  have him : i ∈ s := by simp [s, hia, hib]
  have hi : |v i| ≤ ∑ j ∈ s, |v j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) him
  have hz : |v i| = 0 := by
    have hh := abs_nonneg (v i)
    omega
  exact abs_eq_zero.mp hz

private theorem sparse_dot {n : ℕ}
    (v a : Fin n → ℤ)
    (i j : Fin n)
    (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    dot a v = a i * v i + a j * v j := by
  classical
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
    simp [Ne.symm hij]
  have hz :
      (∑ k ∈ (Finset.univ.erase i).erase j, a k * v k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hrest k hki hkj, mul_zero]
  rw [dot_eq]
  calc
    (∑ k : Fin n, a k * v k) =
        (∑ k ∈ Finset.univ.erase i, a k * v k) +
          a i * v i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ =
        ((∑ k ∈ (Finset.univ.erase i).erase j,
          a k * v k) + a j * v j) + a i * v i := by
      rw [Finset.sum_erase_add _ _ hj]
    _ = _ := by
      rw [hz, zero_add, add_comm]

private theorem small_hist_zero (p : ℕ)
    (hp : p = 5 ∨ p = 7)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16)
    (hd : ∀ r : Fin p, (p : ℤ) ∣ hist p c r)
    (hw : Int.ModEq ((p : ℤ)^2)
      (dot (fun r : Fin p => (r.val : ℤ)^p)
        (hist p c)) 0) :
    ∀ r : Fin p, hist p c r = 0 := by
  have hp0 : 0 < p := by omega
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  obtain ⟨hs, hh, hb⟩ := hist_info p hp0 c hm hl
  let v : Fin p → ℤ :=
    fun r => hist p c r / (p : ℤ)
  have hscale (r : Fin p) :
      hist p c r = (p : ℤ) * v r := by
    exact
      (Int.mul_ediv_cancel_of_emod_eq_zero
        (Int.dvd_iff_emod_eq_zero.mp (hd r))).symm
  have hv (r : Fin p) :
      v r = -1 ∨ v r = 0 ∨ v r = 1 := by
    have h := abs_le.mp (hb r)
    rw [hscale r] at h
    rcases hp with rfl | rfl <;>
      norm_num at h <;> omega
  have hsv : ∑ r, v r = 0 := by
    have he :
        (∑ r : Fin p, hist p c r) =
          (p : ℤ) * ∑ r, v r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => hscale r)
    have hz := he.symm.trans hs
    exact (mul_eq_zero.mp hz).resolve_left hpz.ne'
  have hlv : l1 v ≤ 2 := by
    have he : l1 (hist p c) = (p : ℤ) * l1 v := by
      calc
        l1 (hist p c) = ∑ r : Fin p, (p : ℤ) * |v r| := by
          unfold l1
          apply Finset.sum_congr rfl
          intro r _
          rw [hscale r, abs_mul, abs_of_pos hpz]
        _ = _ := by rw [l1, Finset.mul_sum]
    rw [he] at hh
    have hpar : Int.ModEq 2 (l1 v) (∑ r, v r) := by
      apply sum_mod
      intro r _
      rcases hv r with h | h | h <;> rw [h] <;> decide
    rw [hsv] at hpar
    change l1 v % 2 = 0 at hpar
    have hthree : l1 v ≤ 3 := by
      rcases hp with rfl | rfl <;> norm_num at hh <;> omega
    omega
  have hdots :
      dot (fun r : Fin p => (r.val : ℤ)^p)
        (hist p c) =
      (p : ℤ) * dot (fun r : Fin p => (r.val : ℤ)^p) v := by
    rw [dot_eq, dot_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hscale r]
    ring
  have hpow :
      Int.ModEq (p : ℤ)
        (dot (fun r : Fin p => (r.val : ℤ)^p) v) 0 := by
    apply Int.ModEq.mul_left_cancel' hpz.ne'
    simpa only [pow_two, hdots, mul_zero] using hw
  have hfermat (r : Fin p) :
      Int.ModEq (p : ℤ) ((r.val : ℤ)^p) r.val := by
    rcases hp with rfl | rfl <;>
      fin_cases r <;> decide +kernel
  have hlin :
      Int.ModEq (p : ℤ)
        (dot (fun r : Fin p => (r.val : ℤ)) v) 0 := by
    have he := dot_mod (p : ℤ)
      (fun r : Fin p => (r.val : ℤ)^p)
      (fun r : Fin p => (r.val : ℤ))
      v v hfermat (fun _ => Int.ModEq.refl _)
    exact he.symm.trans hpow
  by_cases hz : ∀ r, v r = 0
  · intro r
    rw [hscale r, hz r, mul_zero]
  · obtain ⟨a, b, ha, hbb, hab, hrest⟩ :=
      sparse_pair v hv hsv hlv hz
    have he :
        dot (fun r : Fin p => (r.val : ℤ)) v =
          (a.val : ℤ) - (b.val : ℤ) := by
      rw [sparse_dot v (fun r => (r.val : ℤ))
        a b hab hrest, ha, hbb]
      ring
    rw [he] at hlin
    have hd' := Int.modEq_zero_iff_dvd.mp hlin
    obtain ⟨z, hz'⟩ := hd'
    have hne : a.val ≠ b.val :=
      fun h => hab (Fin.ext h)
    have hla := a.isLt
    have hlb := b.isLt
    exfalso
    rcases hp with rfl | rfl <;>
      norm_num at hz' <;> omega

private theorem powerCert5 :
    ∀ j : Fin 50, Int.ModEq 25
      (((resIndex 5 (by decide) j).val : ℤ)^5)
      (moment 5 j) := by
  decide +kernel

private theorem powerCert7 :
    ∀ j : Fin 50, Int.ModEq 49
      (((resIndex 7 (by decide) j).val : ℤ)^7)
      (moment 7 j) := by
  decide +kernel

private theorem hist5_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ r : Fin 5, hist 5 c r = 0 := by
  apply small_hist_zero 5 (Or.inl rfl) c hm hl
  · intro r
    exact Int.modEq_zero_iff_dvd.mp
      (moment_mod c hm 5 (indicator 5 r.val)
        (indCoeff r.val 4) (cert5 r))
  · rw [hist_dot 5 (by decide)]
    have h := dot_mod 25
      (fun j : Fin 50 =>
        ((resIndex 5 (by decide) j).val : ℤ)^5)
      (moment 5) c c powerCert5
      (fun _ => Int.ModEq.refl _)
    change Int.ModEq 25 _ 0
    simpa only [hm 5] using h

private theorem hist7_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ r : Fin 7, hist 7 c r = 0 := by
  apply small_hist_zero 7 (Or.inr rfl) c hm hl
  · intro r
    exact Int.modEq_zero_iff_dvd.mp
      (moment_mod c hm 7 (indicator 7 r.val)
        (indCoeff r.val 6) (cert7 r))
  · rw [hist_dot 7 (by decide)]
    have h := dot_mod 49
      (fun j : Fin 50 =>
        ((resIndex 7 (by decide) j).val : ℤ)^7)
      (moment 7) c c powerCert7
      (fun _ => Int.ModEq.refl _)
    change Int.ModEq 49 _ 0
    simpa only [hm 7] using h

private def table {n d : ℕ}
    (A : List (List ℤ))
    (i : Fin n) (j : Fin d) : ℤ :=
  (A.getD i.val []).getD j.val 0

private def B11 : Fin 11 → Fin 3 → ℤ :=
  table [
    [1,0,0],
    [0,1,0],
    [0,0,1],
    [1,-3,3],
    [3,-8,6],
    [6,-15,10],
    [10,-24,15],
    [15,-35,21],
    [21,-48,28],
    [28,-63,36],
    [36,-80,45]]

private def B13 : Fin 13 → Fin 5 → ℤ :=
  table [
    [1,0,0,0,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0],
    [0,0,0,0,1],
    [1,-5,10,-10,5],
    [5,-24,45,-40,15],
    [15,-70,126,-105,35],
    [35,-160,280,-224,70],
    [70,-315,540,-420,126],
    [126,-560,945,-720,210],
    [210,-924,1540,-1155,330],
    [330,-1440,2376,-1760,495]]

private def R11 : Fin 11 → Fin 8 → ℤ :=
  table [
    [],
    [],
    [],
    [10,0,1,9,10,4,8,5],
    [8,3,1,7,9,7,8,9],
    [5,3,0,8,4,7,4,6],
    [1,9,6,7,7,6,9,1],
    [7,6,8,7,7,0,1,10],
    [1,3,9,3,3,2,0,5],
    [5,5,9,9,10,10,2,2],
    [8,4,10,5,5,8,1,6]]

private def R13 : Fin 13 → Fin 8 → ℤ :=
  table [
    [],
    [],
    [],
    [],
    [],
    [12,4,7,12,9,9,7,10],
    [8,5,8,11,11,1,11,8],
    [11,7,3,9,0,4,8,2],
    [4,11,12,2,7,1,5,1],
    [8,6,10,5,9,11,7,12],
    [4,7,11,12,6,3,12,11],
    [11,12,9,5,12,11,1,5],
    [8,0,5,9,11,12,1,3]]

private def embed {d p : ℕ}
    (hd : d ≤ p) (i : Fin d) : Fin p :=
  ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

private def codeRow (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (r : Fin p) (j : Fin 50) : ℤ :=
  indicator p r.val j -
    dot (B r) (fun t => indicator p t.val j)

set_option maxHeartbeats 4000000 in
private theorem cert11 (r : Fin 11) :
    ∀ j : Fin 50,
      Int.ModEq 11 (codeRow 11 3 B11 r j)
        (dot (R11 r) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert13 (r : Fin 13) :
    ∀ j : Fin 50,
      Int.ModEq 13 (codeRow 13 5 B13 r j)
        (dot (R13 r) (fun k => moment k j)) := by
  fin_cases r <;> decide +kernel

private theorem code_relation
    (p d : ℕ) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (R : Fin p → Fin 8 → ℤ)
    (cert : ∀ r j,
      Int.ModEq (p : ℤ) (codeRow p d B r j)
        (dot (R r) (fun k => moment k j)))
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (r : Fin p) :
    Int.ModEq (p : ℤ) (hist p c r)
      (dot (B r) (fun t => hist p c (embed hd t))) := by
  have h := moment_mod c hm (p : ℤ)
    (codeRow p d B r) (R r) (cert r)
  unfold codeRow at h
  rw [row_sub, dot_combine] at h
  change Int.ModEq (p : ℤ)
    (hist p c r -
      dot (B r) (fun t => hist p c (embed hd t))) 0 at h
  have he := h.add
    (Int.ModEq.refl
      (dot (B r) (fun t => hist p c (embed hd t))))
  simpa only [sub_add_cancel, zero_add] using he

private def rotate {p : ℕ} (hp : 0 < p)
    (s r : Fin p) : Fin p :=
  ⟨(s.val + r.val) % p, Nat.mod_lt _ hp⟩

private theorem rotate_comm {p : ℕ} (hp : 0 < p)
    (s r : Fin p) :
    rotate hp s r = rotate hp r s := by
  apply Fin.ext
  simp [rotate, Nat.add_comm]

private def rotateEquiv {p : ℕ}
    (hp : p = 11 ∨ p = 13) (s : Fin p) : Fin p ≃ Fin p where
  toFun := rotate (by omega) s
  invFun := fun r =>
    ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (by omega)⟩
  left_inv := by
    intro r
    apply Fin.ext
    have hs := s.isLt
    have hr := r.isLt
    change ((s.val + r.val) % p + p - s.val) % p = r.val
    rcases hp with rfl | rfl <;> omega
  right_inv := by
    intro r
    apply Fin.ext
    have hs := s.isLt
    have hr := r.isLt
    change (s.val + (r.val + p - s.val) % p) % p = r.val
    rcases hp with rfl | rfl <;> omega

private theorem rotate_sum {p : ℕ}
    (hp : p = 11 ∨ p = 13) (s : Fin p)
    (f : Fin p → ℤ) :
    (∑ r, f (rotate (by omega) s r)) = ∑ r, f r := by
  exact Fintype.sum_equiv (rotateEquiv hp s)
    _ _ (fun _ => rfl)

private abbrev rotationOK (p d : ℕ)
    (hp : 0 < p) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (s r : Fin p) (k : Fin d) : Prop :=
  Int.ModEq (p : ℤ)
    (B (rotate hp s r) k)
    (dot (B r) (fun t =>
      B (rotate hp s (embed hd t)) k))

set_option maxHeartbeats 4000000 in
private theorem rotation11 (s : Fin 11) :
    ∀ (r : Fin 11) (k : Fin 3),
      rotationOK 11 3 (by decide) (by decide) B11 s r k := by
  fin_cases s <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem rotation13 (s : Fin 13) :
    ∀ (r : Fin 13) (k : Fin 5),
      rotationOK 13 5 (by decide) (by decide) B13 s r k := by
  fin_cases s <;> decide +kernel

private theorem rotated_relation
    (p d : ℕ) (hp : 0 < p) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (h : Fin p → ℤ)
    (hr : ∀ r, Int.ModEq (p : ℤ) (h r)
      (dot (B r) (fun t => h (embed hd t))))
    (hc : ∀ s r k, rotationOK p d hp hd B s r k)
    (s r : Fin p) :
    Int.ModEq (p : ℤ) (h (rotate hp s r))
      (dot (B r) (fun t => h (rotate hp s (embed hd t)))) := by
  let a : Fin d → ℤ := fun t => h (embed hd t)
  let T : Fin d → Fin d → ℤ :=
    fun t k => B (rotate hp s (embed hd t)) k
  have h1 := hr (rotate hp s r)
  have h2 :
      Int.ModEq (p : ℤ)
        (dot (B (rotate hp s r)) a)
        (dot (fun k => dot (B r) (fun t => T t k)) a) := by
    apply dot_mod
    · intro k
      exact hc s r k
    · intro k
      exact Int.ModEq.refl _
  rw [dot_combine] at h2
  have h3 :
      Int.ModEq (p : ℤ)
        (dot (B r) (fun t => dot (T t) a))
        (dot (B r)
          (fun t => h (rotate hp s (embed hd t)))) := by
    apply dot_mod
    · intro t
      exact Int.ModEq.refl _
    · intro t
      exact (hr (rotate hp s (embed hd t))).symm
  exact h1.trans (h2.trans h3)

private theorem low_window
    (p d b : ℕ) (hp : p = 11 ∨ p = 13)
    (hd : d ≤ p)
    (hbig : (d : ℤ) * 16 < (p : ℤ) * ((b : ℤ) + 1))
    (u : Fin p → ℤ)
    (hu : ∑ r, u r ≤ 16) :
    ∃ s : Fin p,
      (∑ t : Fin d, u (rotate (by omega) s (embed hd t))) ≤
        (b : ℤ) := by
  classical
  by_contra hn
  push_neg at hn
  have h1 :
      (p : ℤ) * ((b : ℤ) + 1) ≤
        ∑ s : Fin p, ∑ t : Fin d,
          u (rotate (by omega) s (embed hd t)) := by
    calc
      _ = ∑ s : Fin p, ((b : ℤ) + 1) := by
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro s _
        have hh := hn s
        omega
  have h2 :
      (∑ s : Fin p, ∑ t : Fin d,
        u (rotate (by omega) s (embed hd t))) =
        (d : ℤ) * ∑ r, u r := by
    rw [Finset.sum_comm]
    have hh (t : Fin d) :
        (∑ s : Fin p, u (rotate (by omega) s (embed hd t))) =
          ∑ r, u r := by
      calc
        _ = ∑ s : Fin p,
            u (rotate (by omega) (embed hd t) s) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [rotate_comm]
        _ = _ := rotate_sum hp (embed hd t) u
    simp_rw [hh]
    simp
  have h3 :
      (d : ℤ) * (∑ r, u r) ≤ (d : ℤ) * 16 :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  rw [h2] at h1
  exact (not_le_of_gt hbig) (h1.trans h3)

private def weight (p a : ℕ) : ℕ :=
  min a (p - a)

private def residue (p : ℕ) (z : ℤ) : ℕ :=
  (z % (p : ℤ)).toNat

private theorem residue_cast (p : ℕ) (hp : 0 < p)
    (z : ℤ) :
    (residue p z : ℤ) = z % (p : ℤ) := by
  have h : (0 : ℤ) < p := by exact_mod_cast hp
  exact Int.toNat_of_nonneg
    (Int.emod_nonneg _ h.ne')

private theorem residue_lt (p : ℕ) (hp : 0 < p)
    (z : ℤ) :
    residue p z < p := by
  have hz : (0 : ℤ) < p := by exact_mod_cast hp
  have hh := Int.emod_lt_of_pos z hz
  have he := residue_cast p hp z
  omega

private theorem weight_le_abs (p : ℕ)
    (hp : p = 11 ∨ p = 13)
    (z : ℤ) (hz : |z| ≤ 8) :
    (weight p (residue p z) : ℤ) ≤ |z| := by
  have hp0 : 0 < p := by omega
  have h1 := residue_cast p hp0 z
  have h2 := residue_lt p hp0 z
  have hb := abs_le.mp hz
  by_cases h : 0 ≤ z
  · have he : z % (p : ℤ) = z := by
      rcases hp with rfl | rfl <;> omega
    have hh := min_le_left (residue p z) (p - residue p z)
    unfold weight
    rw [abs_of_nonneg h]
    omega
  · have he : z % (p : ℤ) = z + p := by
      rcases hp with rfl | rfl <;> omega
    have hh := min_le_right (residue p z) (p - residue p z)
    unfold weight
    rw [abs_of_neg (by omega : z < 0)]
    omega

private def words (p : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, b =>
      (List.range p).flatMap fun a =>
        if weight p a ≤ b then
          (words p d (b - weight p a)).map (a :: ·)
        else []

private theorem words_mem (p : ℕ)
    (l : List ℕ) (b : ℕ)
    (hr : ∀ a ∈ l, a < p)
    (hw : (l.map (weight p)).sum ≤ b) :
    l ∈ words p l.length b := by
  induction l generalizing b with
  | nil => simp [words]
  | cons a l ih =>
      have ha := hr a (by simp)
      have ht : ∀ x ∈ l, x < p :=
        fun x hx => hr x (by simp [hx])
      simp only [List.map_cons, List.sum_cons] at hw
      have h1 : weight p a ≤ b := by omega
      have h2 : (l.map (weight p)).sum ≤ b - weight p a := by
        omega
      simp only [List.length_cons, words, List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr ha, ?_⟩
      rw [if_pos h1]
      exact List.mem_map.mpr
        ⟨l, ih _ ht h2, rfl⟩

private theorem getD_ofFn {α : Type*} {n : ℕ}
    (f : Fin n → α) (i : Fin n) (z : α) :
    (List.ofFn f).getD i.val z = f i := by
  have hi : i.val < (List.ofFn f).length := by
    simpa using i.isLt
  rw [← List.getElem_eq_getD z (h := hi)]
  simp

private def codeValue (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (l : List ℕ) (r : Fin p) : ℤ :=
  dot (B r) (fun t => (l.getD t.val 0 : ℤ))

private def codeResidue (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (l : List ℕ) (r : Fin p) : ℕ :=
  residue p (codeValue p d B l r)

private def wordCheck (p d : ℕ)
    (B : Fin p → Fin d → ℤ) (l : List ℕ) : Bool :=
  decide
    (16 < (List.ofFn fun r : Fin p =>
      weight p (codeResidue p d B l r)).sum ∨
      (∀ r : Fin p, codeResidue p d B l r = 0) ∨
      (∀ r : Fin p, codeResidue p d B l r = 1) ∨
      (∀ r : Fin p, codeResidue p d B l r = p - 1))

private theorem wordCheck_spec (p d : ℕ)
    (B : Fin p → Fin d → ℤ) (l : List ℕ)
    (hc : wordCheck p d B l = true) :
    16 < (∑ r : Fin p, weight p (codeResidue p d B l r)) ∨
      (∀ r, codeResidue p d B l r = 0) ∨
      (∀ r, codeResidue p d B l r = 1) ∨
      (∀ r, codeResidue p d B l r = p - 1) := by
  unfold wordCheck at hc
  have hh := of_decide_eq_true hc
  simpa only [Fin.sum_ofFn] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check11 :
    (words 11 3 4).all (wordCheck 11 3 B11) = true := by
  decide +kernel

private def check13Block (a b : Fin 13) : Bool :=
  if weight 13 a.val + weight 13 b.val ≤ 6 then
    (words 13 3 (6 - (weight 13 a.val + weight 13 b.val))).all
      (fun l => wordCheck 13 5 B13 (a.val :: b.val :: l))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem check13_blocks (a b : Fin 13) :
    check13Block a b = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem wordCert11 (l : List ℕ)
    (hlen : l.length = 3)
    (hr : ∀ a ∈ l, a < 11)
    (hw : (l.map (weight 11)).sum ≤ 4) :
    wordCheck 11 3 B11 l = true := by
  have hm := words_mem 11 l 4 hr hw
  rw [hlen] at hm
  exact List.all_eq_true.mp check11 l hm

private theorem wordCert13 (l : List ℕ)
    (hlen : l.length = 5)
    (hr : ∀ a ∈ l, a < 13)
    (hw : (l.map (weight 13)).sum ≤ 6) :
    wordCheck 13 5 B13 l = true := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b t =>
          have ha : a < 13 := hr a (by simp)
          have hb : b < 13 := hr b (by simp)
          have ht : ∀ x ∈ t, x < 13 :=
            fun x hx => hr x (by simp [hx])
          have hlen' : t.length = 3 := by
            simp only [List.length_cons] at hlen
            omega
          simp only [List.map_cons, List.sum_cons] at hw
          have hbudget : weight 13 a + weight 13 b ≤ 6 := by
            omega
          have htbudget :
              (t.map (weight 13)).sum ≤
                6 - (weight 13 a + weight 13 b) := by
            omega
          have hmem := words_mem 13 t
            (6 - (weight 13 a + weight 13 b)) ht htbudget
          rw [hlen'] at hmem
          have hcert := check13_blocks ⟨a, ha⟩ ⟨b, hb⟩
          change
            (if weight 13 a + weight 13 b ≤ 6 then
              (words 13 3
                (6 - (weight 13 a + weight 13 b))).all
                (fun l => wordCheck 13 5 B13 (a :: b :: l))
            else true) = true at hcert
          rw [if_pos hbudget] at hcert
          exact List.all_eq_true.mp hcert t hmem

set_option maxHeartbeats 3000000 in
private theorem big_hist_zero
    (p d b : ℕ) (hp : p = 11 ∨ p = 13)
    (hd : d ≤ p)
    (hbig : (d : ℤ) * 16 < (p : ℤ) * ((b : ℤ) + 1))
    (B : Fin p → Fin d → ℤ)
    (R : Fin p → Fin 8 → ℤ)
    (cert : ∀ r j,
      Int.ModEq (p : ℤ) (codeRow p d B r j)
        (dot (R r) (fun k => moment k j)))
    (rcert : ∀ s r k,
      rotationOK p d (by omega) hd B s r k)
    (wcert : ∀ l : List ℕ, l.length = d →
      (∀ a ∈ l, a < p) →
      (l.map (weight p)).sum ≤ b →
      wordCheck p d B l = true)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ r, hist p c r = 0 := by
  classical
  have hp0 : 0 < p := by omega
  obtain ⟨hs, hh, hb⟩ := hist_info p hp0 c hm hl
  let h : Fin p → ℤ := hist p c
  obtain ⟨s, hsmall⟩ :=
    low_window p d b hp hd hbig
      (fun r => |h r|) hh
  let w : Fin p → ℤ :=
    fun r => h (rotate hp0 s r)
  have hws : ∑ r, w r = 0 := by
    exact (rotate_sum hp s h).trans hs
  have hwb (r : Fin p) : |w r| ≤ 8 :=
    hb (rotate hp0 s r)
  have hwl : (∑ r, |w r|) ≤ 16 := by
    calc
      (∑ r, |w r|) = l1 h :=
        rotate_sum hp s (fun r => |h r|)
      _ ≤ 16 := hh
  have hrel : ∀ r, Int.ModEq (p : ℤ) (h r)
      (dot (B r) (fun t => h (embed hd t))) :=
    code_relation p d hd B R cert c hm
  have hwrel (r : Fin p) :
      Int.ModEq (p : ℤ) (w r)
        (dot (B r) (fun t => w (embed hd t))) :=
    rotated_relation p d hp0 hd B h hrel rcert s r
  let a : Fin d → ℕ :=
    fun t => residue p (w (embed hd t))
  let l : List ℕ := List.ofFn a
  have hlLen : l.length = d := by simp [l]
  have hlRange : ∀ x ∈ l, x < p := by
    intro x hx
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hx
    rw [← ht]
    exact residue_lt p hp0 _
  have hlWeight : (l.map (weight p)).sum ≤ b := by
    have hweight :
        (∑ t : Fin d, (weight p (a t) : ℤ)) ≤ (b : ℤ) := by
      calc
        _ ≤ ∑ t : Fin d, |w (embed hd t)| := by
          apply Finset.sum_le_sum
          intro t _
          exact weight_le_abs p hp _ (hwb _)
        _ ≤ _ := hsmall
    have hcast :
        ((∑ t : Fin d, weight p (a t) : ℕ) : ℤ) ≤
          (b : ℤ) := by
      rw [Nat.cast_sum]
      exact hweight
    simp only [l, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
    exact_mod_cast hcast
  have hcode (r : Fin p) :
      Int.ModEq (p : ℤ) (w r) (codeValue p d B l r) := by
    apply (hwrel r).trans
    unfold codeValue
    apply dot_mod
    · intro t
      exact Int.ModEq.refl _
    · intro t
      change Int.ModEq (p : ℤ)
        (w (embed hd t)) ((List.ofFn a).getD t.val 0 : ℤ)
      rw [getD_ofFn]
      change Int.ModEq (p : ℤ)
        (w (embed hd t))
        (residue p (w (embed hd t)) : ℤ)
      rw [residue_cast p hp0]
      exact (Int.mod_modEq _ _).symm
  have hres (r : Fin p) :
      residue p (w r) = codeResidue p d B l r :=
    congrArg Int.toNat (hcode r).eq
  have hcodeWeight :
      (∑ r : Fin p, weight p (codeResidue p d B l r)) ≤ 16 := by
    have hweight :
        (∑ r : Fin p, (weight p (codeResidue p d B l r) : ℤ)) ≤
          16 := by
      calc
        _ ≤ ∑ r : Fin p, |w r| := by
          apply Finset.sum_le_sum
          intro r _
          rw [← hres r]
          exact weight_le_abs p hp _ (hwb r)
        _ ≤ _ := hwl
    have hcast :
        ((∑ r : Fin p, weight p (codeResidue p d B l r) : ℕ) : ℤ) ≤
          16 := by
      rw [Nat.cast_sum]
      exact hweight
    exact_mod_cast hcast
  have hcheck :=
    wordCheck_spec p d B l (wcert l hlLen hlRange hlWeight)
  have hall : ∀ r, w r = 0 := by
    rcases hcheck with hbad | hzero | hone | hneg
    · omega
    · intro r
      have he := (hres r).trans (hzero r)
      have hc := residue_cast p hp0 (w r)
      rw [he] at hc
      have hb := abs_le.mp (hwb r)
      rcases hp with rfl | rfl <;>
        norm_num at hc <;> omega
    · have he (r : Fin p) : w r = 1 := by
        have hh := (hres r).trans (hone r)
        have hc := residue_cast p hp0 (w r)
        rw [hh] at hc
        have hb := abs_le.mp (hwb r)
        rcases hp with rfl | rfl <;>
          norm_num at hc <;> omega
      simp only [he] at hws
      rcases hp with rfl | rfl <;>
        norm_num at hws
    · have he (r : Fin p) : w r = -1 := by
        have hh := (hres r).trans (hneg r)
        have hc := residue_cast p hp0 (w r)
        rw [hh] at hc
        have hb := abs_le.mp (hwb r)
        rcases hp with rfl | rfl <;>
          norm_num at hc <;> omega
      simp only [he] at hws
      rcases hp with rfl | rfl <;>
        norm_num at hws
  intro r
  obtain ⟨t, ht⟩ := (rotateEquiv hp s).surjective r
  change rotate hp0 s t = r at ht
  have hz := hall t
  change hist p c (rotate hp0 s t) = 0 at hz
  rwa [ht] at hz

private theorem hist11_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ r : Fin 11, hist 11 c r = 0 :=
  big_hist_zero 11 3 4 (Or.inl rfl)
    (by decide) (by norm_num)
    B11 R11 cert11 rotation11 wordCert11 c hm hl

private theorem hist13_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ r : Fin 13, hist 13 c r = 0 :=
  big_hist_zero 13 5 6 (Or.inr rfl)
    (by decide) (by norm_num)
    B13 R13 cert13 rotation13 wordCert13 c hm hl

private def primes : List ℕ :=
  [2,3,5,7,11,13]

private def HistZero (c : Fin 50 → ℤ) : Prop :=
  ∀ p ∈ primes, ∀ r : Fin p, hist p c r = 0

private theorem all_hist (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    HistZero c := by
  intro p hp
  simp [primes] at hp
  rcases hp with h | h | h | h | h | h
  · subst p
    exact hist2_zero c hm hl
  · subst p
    exact hist3_zero c hm hl
  · subst p
    exact hist5_zero c hm hl
  · subst p
    exact hist7_zero c hm hl
  · subst p
    exact hist11_zero c hm hl
  · subst p
    exact hist13_zero c hm hl

/-!
Exact triangular rank certificate.
The translated kernel is a sum of one polynomial of degree seven
and six periodic functions.
-/

private def affineCoeff (a b : ℤ)
    (k l : Fin 8) : ℤ :=
  (Nat.choose k.val l.val : ℤ) *
    a^l.val * b^(k.val - l.val)

private theorem affine_identity (a b x : ℤ) (k : Fin 8) :
    (a*x+b)^k.val =
      dot (affineCoeff a b k) (fun l => x^l.val) := by
  fin_cases k <;>
    norm_num [dot_eq, affineCoeff, Fin.sum_univ_succ,
      Nat.choose] <;> ring

private theorem affine_moment
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (a b : ℤ) (k : Fin 8) :
    dot (fun j => (a * base j + b)^k.val) c = 0 := by
  have he :
      (fun j : Fin 50 => (a * base j + b)^k.val) =
        fun j => dot (affineCoeff a b k) (fun l => moment l j) := by
    funext j
    exact affine_identity a b (base j) k
  rw [he, dot_combine]
  exact dot_right_zero
    (affineCoeff a b k)
    (fun l => dot (moment l) c)
    hm

private theorem translated_moment
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (t : ℤ) (k : Fin 8) :
    dot (fun j => (t - base j)^k.val) c = 0 := by
  have he :
      (fun j : Fin 50 => (t - base j)^k.val) =
        fun j => ((-1 : ℤ) * base j + t)^k.val := by
    funext j
    congr 1
    ring
  rw [he]
  exact affine_moment c hm (-1) t k

private def polyCoeff (k : Fin 8) : ℤ :=
  ([-519186551,938019600,-313958484,42147532,
    -2802555,97944,-1722,12] : List ℤ).getD k.val 0

private def rankPoly (z : ℤ) : ℤ :=
  dot polyCoeff (fun k => z^k.val)

private def periodic (p : ℕ)
    (a : List ℤ) (z : ℤ) : ℤ :=
  a.getD ((z % (p : ℤ)).toNat) 0

private def per2 : List ℤ :=
  [14189175,0]

private def per3 : List ℤ :=
  [44844800,22422400,0]

private def per5 : List ℤ :=
  [72648576,-72648576,0,0,0]

private def per7 : List ℤ :=
  [222393600,185328000,148262400,
   111196800,74131200,37065600,0]

private def per11 : List ℤ :=
  [165110400,0,0,0,165110400,330220800,
   330220800,330220800,165110400,330220800,0]

private def per13 : List ℤ :=
  [0,-279417600,-558835200,-558835200,
   -558835200,-558835200,-279417600,-419126400,
   -139708800,-279417600,0,0,0]

private def rankKernel (z : ℤ) : ℤ :=
  rankPoly z +
    periodic 2 per2 z +
    periodic 3 per3 z +
    periodic 5 per5 z +
    periodic 7 per7 z +
    periodic 11 per11 z +
    periodic 13 per13 z

private theorem period_dot (p : ℕ) (hp : 0 < p)
    (a : List ℤ) (c : Fin 50 → ℤ)
    (hh : ∀ r : Fin p, hist p c r = 0)
    (t : ℤ) :
    dot (fun j => periodic p a (t - base j)) c = 0 := by
  have he :
      (fun j : Fin 50 => periodic p a (t - base j)) =
        fun j => periodic p a
          (t - ((resIndex p hp j).val : ℤ)) := by
    funext j
    have hcast :
        ((resIndex p hp j).val : ℤ) =
          base j % (p : ℤ) := by
      simp [resIndex, base, Int.natCast_emod]
    unfold periodic
    rw [hcast]
    have hmod :
        (t - base j) % (p : ℤ) =
          (t - base j % (p : ℤ)) % (p : ℤ) := by
      rw [Int.sub_emod t (base j),
        Int.sub_emod t (base j % (p : ℤ)),
        Int.emod_emod]
    rw [hmod]
  rw [he, ← hist_dot p hp
    (fun r => periodic p a (t - (r.val : ℤ))) c]
  exact dot_right_zero
    (fun r : Fin p => periodic p a (t - (r.val : ℤ)))
    (hist p c)
    hh

private theorem polynomial_dot
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (t : ℤ) :
    dot (fun j => rankPoly (t - base j)) c = 0 := by
  unfold rankPoly
  rw [dot_combine]
  exact dot_right_zero
    polyCoeff
    (fun k : Fin 8 =>
      dot (fun j : Fin 50 => (t - base j)^k.val) c)
    (translated_moment c hm t)

private theorem kernel_dot
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hh : HistZero c) (t : ℤ) :
    dot (fun j => rankKernel (t - base j)) c = 0 := by
  have h2 := period_dot 2 (by decide) per2 c
    (hh 2 (by decide)) t
  have h3 := period_dot 3 (by decide) per3 c
    (hh 3 (by decide)) t
  have h5 := period_dot 5 (by decide) per5 c
    (hh 5 (by decide)) t
  have h7 := period_dot 7 (by decide) per7 c
    (hh 7 (by decide)) t
  have h11 := period_dot 11 (by decide) per11 c
    (hh 11 (by decide)) t
  have h13 := period_dot 13 (by decide) per13 c
    (hh 13 (by decide)) t
  simp only [rankKernel, row_add, polynomial_dot c hm t,
    h2, h3, h5, h7, h11, h13, add_zero]

set_option maxHeartbeats 3000000 in
private theorem kernel_cert (i : Fin 43) :
    rankKernel (i.val : ℤ) =
      if i.val = 42 then 1816214400 else 0 := by
  fin_cases i <;> decide +kernel

private theorem kernel_zero (z : ℤ)
    (hz : 0 ≤ z) (h42 : z < 42) :
    rankKernel z = 0 := by
  let i : Fin 43 := ⟨z.toNat, by omega⟩
  have hi : (i.val : ℤ) = z := by
    dsimp [i]
    omega
  have hn : i.val ≠ 42 := by
    dsimp [i]
    omega
  have h := kernel_cert i
  rw [hi, if_neg hn] at h
  exact h

private theorem kernel_diag :
    rankKernel 42 = 1816214400 := by
  decide +kernel

private def emb7 (i : Fin 7) : Fin 50 :=
  ⟨i.val, by have h := i.isLt; omega⟩

private theorem rank_zero (v : Fin 50 → ℤ)
    (hp : ∀ i : Fin 7, v (emb7 i) = 0)
    (hm : ∀ k : Fin 8, dot (moment k) v = 0)
    (hh : HistZero v) :
    ∀ j : Fin 50, v j = 0 := by
  classical
  have hprefix : ∀ n : ℕ, ∀ j : Fin 50,
      j.val < n → v j = 0 := by
    intro n
    induction n with
    | zero =>
        intro j hj
        omega
    | succ n ih =>
        intro j hj
        by_cases hlt : j.val < n
        · exact ih j hlt
        have heq : j.val = n := by omega
        by_cases hsmall : j.val < 7
        · exact hp ⟨j.val, hsmall⟩
        have hsum := kernel_dot v hm hh ((j.val : ℤ) + 43)
        rw [dot_eq] at hsum
        have hother (i : Fin 50)
            (hi : i ≠ j) :
            rankKernel ((j.val : ℤ) + 43 - base i) * v i = 0 := by
          by_cases hbefore : i.val < j.val
          · have hv := ih i (by omega)
            rw [hv, mul_zero]
          · have hne : i.val ≠ j.val :=
              fun h => hi (Fin.ext h)
            have hafter : j.val < i.val := by omega
            have hit := i.isLt
            have hjt := j.isLt
            have hlo : 0 ≤ (j.val : ℤ) + 43 - base i := by
              unfold base
              omega
            have hhi : (j.val : ℤ) + 43 - base i < 42 := by
              unfold base
              omega
            rw [kernel_zero _ hlo hhi, zero_mul]
        have hs :
            (∑ i : Fin 50,
              rankKernel ((j.val : ℤ) + 43 - base i) * v i) =
              rankKernel ((j.val : ℤ) + 43 - base j) * v j := by
          apply Finset.sum_eq_single j
          · intro i _ hi
            exact hother i hi
          · simp
        rw [hs] at hsum
        have hd : (j.val : ℤ) + 43 - base j = 42 := by
          unfold base
          omega
        rw [hd, kernel_diag] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  intro j
  exact hprefix 50 j j.isLt

/-!
Seven-dimensional lattice representation.
-/

private def fcoeff : List ℤ :=
  [1,-2,0,1,1,-1,0,0,1,-1,-1,0,2,-1,0,0,1,-1,-1,0,1,
   0,0,1,0,-1,-1,1,0,0,-1,2,0,-1,-1,1,0,0,-1,1,1,0,-2,1]

private def lattice (j : Fin 50) (k : Fin 7) : ℤ :=
  if k.val ≤ j.val then
    fcoeff.getD (j.val - k.val) 0
  else 0

private def invPrefix (i : Fin 7) (j : Fin 50) : ℤ :=
  if j.val ≤ i.val then
    ([1,2,4,7,11,17,25] : List ℤ).getD (i.val - j.val) 0
  else 0

private def coeff (c : Fin 50 → ℤ) (i : Fin 7) : ℤ :=
  dot (invPrefix i) c

private def predicted (c : Fin 50 → ℤ) (j : Fin 50) : ℤ :=
  dot (lattice j) (coeff c)

private theorem dot_expand (a : Fin 50 → ℤ)
    (q : Fin 7 → ℤ) :
    dot a (fun j => dot (lattice j) q) =
      dot (fun k => dot a (fun j => lattice j k)) q := by
  simp only [dot_eq, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem dot_delta (c : Fin 50 → ℤ) (i : Fin 50) :
    dot (fun j => if j = i then 1 else 0) c = c i := by
  classical
  rw [dot_eq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

set_option maxHeartbeats 3000000 in
private theorem prefix_cert (i : Fin 7) :
    ∀ j : Fin 50,
      dot (lattice (emb7 i)) (fun k => invPrefix k j) =
        if j = emb7 i then 1 else 0 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem moment_cert (k : Fin 8) :
    ∀ i : Fin 7, dot (moment k) (fun j => lattice j i) = 0 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem residue_cert (p : ℕ) (hp : p ∈ primes)
    (k : Fin 7) :
    ∀ r : Fin p, hist p (fun j => lattice j k) r = 0 := by
  simp [primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases k <;> decide +kernel

private theorem predicted_prefix (c : Fin 50 → ℤ)
    (i : Fin 7) :
    predicted c (emb7 i) = c (emb7 i) := by
  unfold predicted coeff
  rw [← dot_combine]
  simp_rw [prefix_cert]
  exact dot_delta c (emb7 i)

private theorem predicted_moment (c : Fin 50 → ℤ)
    (k : Fin 8) :
    dot (moment k) (predicted c) = 0 := by
  unfold predicted
  rw [dot_expand]
  exact dot_left_zero
    (fun i : Fin 7 => dot (moment k) (fun j => lattice j i))
    (coeff c)
    (moment_cert k)

private theorem predicted_hist (c : Fin 50 → ℤ) :
    HistZero (predicted c) := by
  intro p hp r
  unfold hist predicted
  rw [dot_expand]
  have he (k : Fin 7) :
      dot (indicator p r.val) (fun j => lattice j k) = 0 :=
    residue_cert p hp k r
  exact dot_left_zero
    (fun k : Fin 7 =>
      dot (indicator p r.val) (fun j => lattice j k))
    (coeff c)
    he

private theorem lattice_repr (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hh : HistZero c) :
    ∀ j, c j = predicted c j := by
  let v : Fin 50 → ℤ := fun j => c j - predicted c j
  have hp (i : Fin 7) : v (emb7 i) = 0 := by
    change c (emb7 i) - predicted c (emb7 i) = 0
    rw [predicted_prefix, sub_self]
  have hm' (k : Fin 8) : dot (moment k) v = 0 := by
    change dot (moment k) (fun j => c j - predicted c j) = 0
    rw [dot_sub, hm k, predicted_moment, sub_zero]
  have hh' : HistZero v := by
    intro p hp r
    change dot (indicator p r.val)
      (fun j => c j - predicted c j) = 0
    rw [dot_sub]
    exact sub_eq_zero.mpr
      ((hh p hp r).trans (predicted_hist c p hp r).symm)
  intro j
  exact sub_eq_zero.mp (rank_zero v hp hm' hh' j)

/-!
Short integer dual certificate for the lattice coordinates.
-/

private def dual : Fin 7 → Fin 50 → ℤ :=
  table [
    [7,-7,-1,7,5,7,-1,-7,7,-7,-7,-7,7,-7,7,7,7,7,-7,-7,
     3,7,7,7,-1,5,-7,7,-7,-7,-7,7,7,-7,7,-7,-7,7,-7,7,
     7,7,-7,7,-7,-7,7,-7,-7,7],
    [4,4,-4,4,4,1,4,0,4,4,-4,-4,0,4,-1,4,4,-4,-4,-4,
     -4,-4,4,4,4,4,-4,-4,-4,-4,-4,-4,4,3,-2,-4,-4,-1,-2,-4,
     4,4,0,-4,4,-4,4,4,-4,4],
    [5,-5,-1,-5,-5,5,5,5,5,5,-5,-5,-5,-5,5,-2,5,5,1,-5,
     -5,-5,5,5,5,5,-5,-5,-5,-5,-5,5,5,5,-5,-5,-5,1,-5,1,
     -5,5,5,5,-5,0,-5,-5,5,5],
    [1,-1,-1,1,-1,0,1,1,1,1,-1,-1,-1,-1,1,1,1,1,0,-1,
     -1,-1,-1,1,1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,-1,-1,-1,
     1,1,1,1,-1,-1,1,-1,-1,1],
    [5,5,4,-5,0,-5,5,5,5,4,-5,-5,-5,-5,-5,-2,5,5,5,-5,
     -5,-5,-5,-5,5,5,5,5,-5,-5,-5,1,5,5,-5,5,-5,-5,-5,-5,
     5,5,-1,5,5,-5,-5,5,-5,5],
    [1,-1,1,1,-1,1,-1,0,1,1,-1,-1,0,-1,-1,-1,1,1,0,0,
     -1,-1,-1,0,1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,1,0,-1,-1,
     1,1,0,1,1,1,1,-1,1,1],
    [7,-3,-7,7,-7,-7,7,-7,7,7,-5,-7,7,-3,-7,7,-7,7,7,-7,
     -7,-7,7,-7,-3,7,7,7,7,7,-7,-7,7,7,7,7,-7,7,-7,-7,
     -7,7,-7,7,7,5,7,7,-7,7]]

private def scale (i : Fin 7) : ℤ :=
  ([150,80,98,18,98,20,150] : List ℤ).getD i.val 0

private def bound (i : Fin 7) : ℤ :=
  ([7,4,5,1,5,1,7] : List ℤ).getD i.val 0

set_option maxHeartbeats 3000000 in
private theorem dual_cert (i : Fin 7) :
    ∀ k : Fin 7,
      dot (dual i) (fun j => lattice j k) =
        if k = i then scale i else 0 := by
  fin_cases i <;> decide +kernel

private theorem dual_bound (i : Fin 7) :
    ∀ j : Fin 50, |dual i j| ≤ bound i := by
  fin_cases i <;> decide +kernel

private theorem bound_nonneg (i : Fin 7) :
    0 ≤ bound i := by
  fin_cases i <;> decide

private theorem scale_pos (i : Fin 7) :
    0 < scale i := by
  fin_cases i <;> decide

private theorem bound_lt (i : Fin 7) :
    bound i * 16 < scale i := by
  fin_cases i <;> decide

private theorem integer_zero (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, dot (moment k) c = 0)
    (hl : l1 c ≤ 16) :
    ∀ j, c j = 0 := by
  have hh := all_hist c hm hl
  have he := lattice_repr c hm hh
  have hq (i : Fin 7) : coeff c i = 0 := by
    have hw : dot (dual i) c = scale i * coeff c i := by
      calc
        dot (dual i) c = dot (dual i) (predicted c) :=
          congrArg (dot (dual i)) (funext he)
        _ = _ := by
          unfold predicted
          rw [dot_expand]
          simp_rw [dual_cert]
          rw [dot_eq, Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · simp
    have hb := dot_bound (dual i) c (bound i) (dual_bound i)
    have hle := mul_le_mul_of_nonneg_left hl (bound_nonneg i)
    have ht : |dot (dual i) c| < scale i :=
      lt_of_le_of_lt (hb.trans hle) (bound_lt i)
    rw [hw, abs_mul, abs_of_pos (scale_pos i)] at ht
    by_contra hn
    have hpos : 0 < |coeff c i| := abs_pos.mpr hn
    have hone : 1 ≤ |coeff c i| := by omega
    have hge := mul_le_mul_of_nonneg_left
      hone (scale_pos i).le
    simp only [mul_one] at hge
    omega
  intro j
  rw [he j]
  unfold predicted
  exact dot_right_zero (lattice j) (coeff c) hq

/-!
Conversion between bounded multisets and integer count vectors.
-/

private theorem count_sum (X : Multiset ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 50)
    (f : ℕ → ℕ) :
    (∑ j : Fin 50, X.count (j.val + 1) * f (j.val + 1)) =
      (X.map f).sum := by
  classical
  induction X using Multiset.induction_on with
  | empty =>
      simp
  | cons x X ih =>
      have hx := hX x (by simp)
      have hr := ih (fun y hy => hX y (by simp [hy]))
      let i : Fin 50 := ⟨x - 1, by omega⟩
      have hi : i.val + 1 = x := by
        dsimp [i]
        omega
      calc
        (∑ j : Fin 50,
          (x ::ₘ X).count (j.val + 1) * f (j.val + 1)) =
            ∑ j : Fin 50,
              ((if j = i then f x else 0) +
                X.count (j.val + 1) * f (j.val + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = i
          · subst j
            simp [hi, Nat.add_mul, add_comm]
          · have hn : j.val + 1 ≠ x := by
              intro he
              apply hj
              apply Fin.ext
              omega
            simp [hn, hj]
        _ = f x + ∑ j : Fin 50,
            X.count (j.val + 1) * f (j.val + 1) := by
          simp [Finset.sum_add_distrib]
        _ = _ := by rw [hr]; simp

private theorem equal_of_moments (X Y : Multiset ℕ)
    (hx : ∀ x ∈ X, 0 < x ∧ x ≤ 50)
    (hy : ∀ y ∈ Y, 0 < y ∧ y ≤ 50)
    (hcx : X.card = 8) (hcy : Y.card = 8)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      (X.map (fun x => x^k)).sum =
        (Y.map (fun y => y^k)).sum) :
    X = Y := by
  classical
  let c : Fin 50 → ℤ := fun j =>
    (X.count (j.val + 1) : ℤ) -
      (Y.count (j.val + 1) : ℤ)
  have hsumX : (∑ j : Fin 50, X.count (j.val + 1)) = 8 := by
    simpa [hcx] using count_sum X hx (fun _ => 1)
  have hsumY : (∑ j : Fin 50, Y.count (j.val + 1)) = 8 := by
    simpa [hcy] using count_sum Y hy (fun _ => 1)
  have hl : l1 c ≤ 16 := by
    unfold l1
    calc
      (∑ j, |c j|) ≤ ∑ j : Fin 50,
          ((X.count (j.val + 1) : ℤ) +
            (Y.count (j.val + 1) : ℤ)) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [c]
        apply abs_le.mpr
        constructor <;> omega
      _ = 16 := by
        rw [Finset.sum_add_distrib, ← Nat.cast_sum,
          ← Nat.cast_sum, hsumX, hsumY]
        norm_num
  have hz (k : Fin 8) : dot (moment k) c = 0 := by
    have hX := count_sum X hx (fun x => x^k.val)
    have hY := count_sum Y hy (fun y => y^k.val)
    have he : (X.map (fun x => x^k.val)).sum =
        (Y.map (fun y => y^k.val)).sum := by
      by_cases hk : k.val = 0
      · simp [hk, hcx, hcy]
      · exact hm k.val (by omega)
          (by have h := k.isLt; omega)
    have hn :
        (∑ j : Fin 50,
          X.count (j.val + 1) * (j.val + 1)^k.val) =
        ∑ j : Fin 50,
          Y.count (j.val + 1) * (j.val + 1)^k.val :=
      hX.trans (he.trans hY.symm)
    have hi :
        (∑ j : Fin 50,
          (X.count (j.val + 1) : ℤ) *
            ((j.val + 1 : ℕ) : ℤ)^k.val) =
        ∑ j : Fin 50,
          (Y.count (j.val + 1) : ℤ) *
            ((j.val + 1 : ℕ) : ℤ)^k.val := by
      exact_mod_cast hn
    simp only [dot_eq, moment, base, c,
      mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [mul_comm] using hi
  have hall := integer_zero c hz hl
  apply Multiset.ext.mpr
  intro x
  by_cases h : 0 < x ∧ x ≤ 50
  · let j : Fin 50 := ⟨x - 1, by omega⟩
    have hj : j.val + 1 = x := by
      dsimp [j]
      omega
    have h0 := hall j
    change (X.count (j.val + 1) : ℤ) -
      (Y.count (j.val + 1) : ℤ) = 0 at h0
    rw [hj] at h0
    omega
  · have hnx : x ∉ X := fun hm => h (hx x hm)
    have hny : x ∉ Y := fun hm => h (hy x hm)
    have hx0 : X.count x = 0 :=
      Multiset.count_eq_zero.mpr hnx
    have hy0 : Y.count x = 0 :=
      Multiset.count_eq_zero.mpr hny
    rw [hx0, hy0]

end FastMultigrade239066

open OMA.S_oeis_a239066
open FastMultigrade239066

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a239066_R1.H2 := by
  classical
  intro X Y h hx hy
  unfold IsPositiveIdealMultigrade at h
  have hne : X ≠ Y := by aesop
  have hcx : X.card = 8 := by aesop
  have hcy : Y.card = 8 := by aesop
  have hx' : ∀ x ∈ X, 0 < x ∧ x ≤ 50 := by
    intro x hm
    constructor
    · aesop
    · have hh := hx x hm
      omega
  have hy' : ∀ y ∈ Y, 0 < y ∧ y ≤ 50 := by
    intro y hm
    constructor
    · aesop
    · have hh := hy y hm
      omega
  have hm : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      (X.map (fun x => x^k)).sum =
        (Y.map (fun y => y^k)).sum := by
    intro k hk hk'
    aesop
  exact hne (equal_of_moments X Y hx' hy' hcx hcy hm)
