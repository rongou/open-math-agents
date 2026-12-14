import OMAStatements.S_opg_a_sequence_defined_on_multisets

namespace MultisetSeqProof

open BigOperators
open OMA.S_opg_a_sequence_defined_on_multisets

lemma q5 :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → 0 ∉ S → n * (n + 1) ≤ 2 * ∑ x ∈ S, x := by
  intro n
  induction n with
  | zero => intro S _ _; simp
  | succ n ih =>
    intro S hcard h0
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 1 m := by
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨?_, Finset.le_max' S x hx⟩
      grind
    have hle_m : n + 1 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at h1
      omega
    let S' := S.erase m
    have hcard' : S'.card = n := by grind
    have h0' : 0 ∉ S' := fun h => h0 (Finset.mem_of_mem_erase h)
    have hih := ih S' hcard' h0'
    have hsum : ∑ x ∈ S, x = m + ∑ x ∈ S', x :=
      (Finset.add_sum_erase S (fun x => x) hm_mem).symm
    rw [hsum]
    nlinarith

lemma q25 (f : ℕ →₀ ℕ) (x : ℕ) :
    step f x = (if x ∈ f.support then 1 else 0) + (f.support.filter (fun y => f y = x)).card := by
  simp only [step, Multiset.toFinsupp_apply, Multiset.count_add]
  congr 1
  · by_cases hx : x ∈ f.support
    · rw [if_pos hx]
      exact Multiset.count_eq_one_of_mem f.support.nodup hx
    · aesop
  · rw [Multiset.count_map]
    change (Multiset.filter (fun a => x = f a) f.support.val).card =
      (Multiset.filter (fun y => f y = x) f.support.val).card
    congr 1
    exact Multiset.filter_congr (fun _ _ => eq_comm)

lemma q8 {f : ℕ →₀ ℕ} (h0 : 0 ∉ f.support) :
    0 ∉ (step f).support := by
  rw [Finsupp.mem_support_iff, not_not, q25, if_neg h0, zero_add, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
  intro y hy
  exact Finsupp.mem_support_iff.mp hy

lemma q3 (f : ℕ →₀ ℕ) : f.support ⊆ (step f).support := by grind [Finsupp.mem_support_iff, q25]

lemma q19 {f : ℕ →₀ ℕ} (hf : f ≠ 0) : step f ≠ 0 := by
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  exact Finsupp.support_nonempty_iff.mp (hne.mono (q3 f))

lemma q6 {f : ℕ →₀ ℕ} (h0 : 0 ∉ f.support) :
    ∀ i : ℕ, 0 ∉ (step^[i] f).support
  | 0 => h0
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact q8 (q6 h0 i)

lemma q22 {f : ℕ →₀ ℕ} (hf : f ≠ 0) :
    ∀ i : ℕ, step^[i] f ≠ 0
  | 0 => hf
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact q19 (q22 hf i)

lemma q30 (f : ℕ →₀ ℕ) :
    ∑ x ∈ (step f).support, step f x = 2 * f.support.card := by
  let M := f.support.val + f.support.val.map f
  have hsupp : (step f).support = M.toFinset := by tauto
  rw [hsupp]
  have hsum : ∑ x ∈ M.toFinset, step f x = ∑ x ∈ M.toFinset, M.count x := by tauto
  rw [hsum, Multiset.toFinset_sum_count_eq]
  dsimp [M]
  rw [Multiset.card_add, Multiset.card_map, Finset.card_val]
  omega

def q2 (f : ℕ →₀ ℕ) : ℕ := f.support.sup id

lemma q51 {f : ℕ →₀ ℕ} {x : ℕ} (hx : x ∈ f.support) : x ≤ q2 f :=
  Finset.le_sup (f := id) hx

lemma q54 {f : ℕ →₀ ℕ} (hf : f ≠ 0) : q2 f ∈ f.support := by
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  rcases Finset.exists_mem_eq_sup f.support hne id with ⟨x, hx, heq⟩
  rw [q2, heq]
  grind

lemma q26 {f : ℕ →₀ ℕ} (h0 : 0 ∉ f.support) :
    f.support ⊆ Finset.Icc 1 (q2 f) := by
  intro x hx
  rw [Finset.mem_Icc]
  refine ⟨?_, q51 hx⟩
  by_contra h
  have hx0 : x = 0 := by omega
  exact h0 (hx0 ▸ hx)

lemma q33 {f : ℕ →₀ ℕ} (h0 : 0 ∉ f.support) :
    f.support.card ≤ q2 f := by
  have h := Finset.card_le_card (q26 h0)
  rw [Nat.card_Icc] at h
  omega

lemma q35 {f₀ : ℕ →₀ ℕ} (hf₀ : f₀ ≠ 0) (h0 : 0 ∉ f₀.support)
    (hgt : q2 (step f₀) < q2 (step (step f₀))) :
    let n := f₀.support.card
    q2 (step (step f₀)) = n + 1 ∧
    f₀.support = Finset.Icc 1 n ∧
    ∃ m ∈ Finset.Icc 1 n, ∀ z ∈ f₀.support, f₀ z = m := by
  dsimp only
  set f₁ := step f₀
  set f₂ := step f₁
  set n := f₀.support.card
  set x := q2 f₂
  have hx_mem₂ : x ∈ f₂.support := q54 (q19 (q19 hf₀))
  have hx_not_mem₁ : x ∉ f₁.support := by
    intro hx₁
    have := q51 hx₁
    omega
  have hf₂x_pos : f₂ x ≠ 0 := Finsupp.mem_support_iff.mp hx_mem₂
  rw [q25 f₁ x, if_neg hx_not_mem₁, zero_add] at hf₂x_pos
  have hfilt_ne : (f₁.support.filter (fun y => f₁ y = x)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hf₂x_pos)
  rcases hfilt_ne with ⟨m, hm_filt⟩
  rcases Finset.mem_filter.mp hm_filt with ⟨_, hfm⟩
  have hfm_eq : f₁ m = (if m ∈ f₀.support then 1 else 0) +
      (f₀.support.filter (fun z => f₀ z = m)).card := q25 f₀ m
  have hfilt_le : (f₀.support.filter (fun z => f₀ z = m)).card ≤ n :=
    Finset.card_filter_le _ _
  have hmax₀_ge_n : n ≤ q2 f₀ := q33 h0
  have hmax₀_le_max₁ : q2 f₀ ≤ q2 f₁ :=
    Finset.sup_mono (q3 f₀)
  have h_if_le : (if m ∈ f₀.support then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hx_eq : x = n + 1 := by omega
  have hm_in₀ : m ∈ f₀.support := by grind
  have hfilt_eq_n : (f₀.support.filter (fun z => f₀ z = m)).card = n := by omega
  have hmax₀_eq_n : q2 f₀ = n := by omega
  have hsupp₀ : f₀.support = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le
    · rw [← hmax₀_eq_n]
      exact q26 h0
    · aesop
  have hall_eq : ∀ z ∈ f₀.support, f₀ z = m := by
    have heq : f₀.support.filter (fun z => f₀ z = m) = f₀.support :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfilt_eq_n])
    grind
  refine ⟨hx_eq, hsupp₀, m, ?_, hall_eq⟩
  rw [← hsupp₀]
  exact hm_in₀

lemma q36 {g : ℕ →₀ ℕ} (hg : g ≠ 0) (h0g : 0 ∉ g.support)
    (hgt : q2 (step (step (step g))) < q2 (step (step (step (step g))))) :
    q2 (step (step (step (step g)))) ≤ 7 := by
  set h := step g
  set f₀ := step h
  have hh_ne : h ≠ 0 := q19 hg
  have hh0 : 0 ∉ h.support := q8 h0g
  have hf₀_ne : f₀ ≠ 0 := q19 hh_ne
  have hf₀0 : 0 ∉ f₀.support := q8 hh0
  obtain ⟨hx_eq, hsupp₀, m, hm_icc, hall_eq⟩ := q35 hf₀_ne hf₀0 hgt
  set n := f₀.support.card
  set r := h.support.card
  have hr_le_n : r ≤ n := Finset.card_le_card (q3 h)
  have hsum_f₀ : ∑ z ∈ f₀.support, f₀ z = n * m := by
    rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, smul_eq_mul]
  have hsum_f₀_2 : ∑ z ∈ f₀.support, f₀ z = 2 * r := q30 h
  rw [Finset.mem_Icc] at hm_icc
  have hm_le_2 : m ≤ 2 := by nlinarith
  have hm12 : m = 1 ∨ m = 2 := by omega
  have hinj : Set.InjOn h h.support := by
    intro y₁ hy₁ y₂ hy₂ hy_eq
    rw [Finset.mem_coe] at hy₁ hy₂
    set z := h y₁
    have hy₁_filt : y₁ ∈ h.support.filter (fun y => h y = z) :=
      Finset.mem_filter.mpr ⟨hy₁, rfl⟩
    have hy₂_filt : y₂ ∈ h.support.filter (fun y => h y = z) :=
      Finset.mem_filter.mpr ⟨hy₂, hy_eq.symm⟩
    have hf₀z_eq : f₀ z = (if z ∈ h.support then 1 else 0) +
        (h.support.filter (fun y => h y = z)).card := q25 h z
    have hz_supp₀ : z ∈ f₀.support := by grind
    have hf₀z_m : f₀ z = m := hall_eq z hz_supp₀
    have hcard_le_1 : (h.support.filter (fun y => h y = z)).card ≤ 1 := by
      rcases hm12 with rfl | rfl
      · omega
      · have hr_eq_n : r = n := by omega
        have hsupp_eq : h.support = f₀.support :=
          Finset.eq_of_subset_of_card_le (q3 h) (by omega)
        have hz_h : z ∈ h.support := hsupp_eq.symm ▸ hz_supp₀
        rw [if_pos hz_h] at hf₀z_eq
        omega
    exact Finset.card_le_one.mp hcard_le_1 y₁ hy₁_filt y₂ hy₂_filt
  let S := h.support.image h
  have hScard : S.card = r := Finset.card_image_of_injOn hinj
  have h0S : 0 ∉ S := by grind
  have hSsum : ∑ x ∈ S, x = ∑ y ∈ h.support, h y := Finset.sum_image hinj
  have htri := q5 r S hScard h0S
  have hsum_h : ∑ y ∈ h.support, h y = 2 * g.support.card := q30 g
  have hg_le_r : g.support.card ≤ r := Finset.card_le_card (q3 g)
  have hr_le_3 : r ≤ 3 := by nlinarith
  have hn_le_6 : n ≤ 6 := by nlinarith
  omega

lemma q41 {f : ℕ →₀ ℕ} (hf : f ≠ 0) (h0 : 0 ∉ f.support) :
    ∀ i ≥ 3, q2 (step^[i] f) ≤ max (q2 (step^[3] f)) 7 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ k hk ih =>
    by_cases hle : q2 (step^[k + 1] f) ≤ q2 (step^[k] f)
    · exact le_trans hle ih
    · have hgt : q2 (step^[k] f) < q2 (step^[k + 1] f) := by omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have hj_ne : step^[j] f ≠ 0 := q22 hf j
      have hj_0 : 0 ∉ (step^[j] f).support := q6 h0 j
      have heq3 : step^[j + 3] f = step (step (step (step^[j] f))) := by
        simp [Function.iterate_succ_apply']
      have heq4 : step^[j + 3 + 1] f = step (step (step (step (step^[j] f)))) := by
        rw [Function.iterate_succ_apply', heq3]
      rw [heq3, heq4] at hgt
      rw [heq4]
      exact le_trans (q36 hj_ne hj_0 hgt) (le_max_right _ _)

lemma q23 {s : ℕ → Finset ℕ} {B : ℕ}
    (hmono : ∀ i, s i ⊆ s (i + 1)) (hbound : ∀ i ≥ 3, (s i).card ≤ B) :
    ∃ N₀ ≥ 3, ∀ i ≥ N₀, s i = s N₀ := by
  have hmono_le : ∀ {i j}, i ≤ j → s i ⊆ s j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.rfl
    | succ k _ ih => exact Finset.Subset.trans ih (hmono k)
  suffices h : ∀ (rem m : ℕ), m ≥ 3 → B - (s m).card ≤ rem → ∃ N₀ ≥ m, ∀ i ≥ N₀, s i = s N₀ by tauto
  intro rem
  induction rem with
  | zero =>
    intro m hm hrem
    refine ⟨m, le_refl m, fun i hi => ?_⟩
    have hsub : s m ⊆ s i := hmono_le hi
    have hbi : (s i).card ≤ B := hbound i (by omega)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  | succ rem ih =>
    intro m hm hrem
    by_cases hall : ∀ i ≥ m, s i = s m
    · exact ⟨m, le_refl m, hall⟩
    · simp only [not_forall] at hall
      rcases hall with ⟨i, hi, hne⟩
      have hne' : s m ≠ s i := fun h => hne h.symm
      have hsub : s m ⊆ s i := hmono_le hi
      have hlt : (s m).card < (s i).card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
      rcases ih i (by omega) (by omega) with ⟨N₀, hN₀, hconst⟩
      exact ⟨N₀, by omega, hconst⟩

lemma q27 {f : ℕ →₀ ℕ} (hf : f ≠ 0) (h0 : 0 ∉ f.support) :
    ∃ N₀ ≥ 3, ∀ i ≥ N₀, (step^[i] f).support = (step^[N₀] f).support := by
  apply q23 (B := max (q2 (step^[3] f)) 7)
  · intro i
    rw [Function.iterate_succ_apply']
    exact q3 _
  · intro i hi
    exact le_trans (q33 (q6 h0 i))
      (q41 hf h0 i hi)

def gn (n : ℕ) (A : Multiset ℕ) : Multiset ℕ :=
  A.toFinset.val.map (fun x => 1 + A.count x) + Multiset.replicate (n - A.toFinset.card) 1

def q16 (n : ℕ) (A : Multiset ℕ) : Prop :=
  A.card = n ∧ A.sum = 2 * n ∧ (0 : ℕ) ∉ A

lemma q4 {s t : Multiset ℕ} (hs : s.Nodup) (ht : t.Nodup)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  by_cases hx : x ∈ s
  · aesop
  · aesop

lemma q37 {g : ℕ →₀ ℕ} {K : Finset ℕ}
    (hgK : g.support = K) (hstepK : (step g).support = K) :
    step g = Multiset.toFinsupp (K.val + K.val.map g) ∧
    K.val.map (step g) = gn K.card (K.val.map g) := by
  have hstep_eq : step g = Multiset.toFinsupp (K.val + K.val.map g) := by simp [step, hgK]
  refine ⟨hstep_eq, ?_⟩
  set A := K.val.map g
  have hmap1 : K.val.map (step g) = K.val.map (fun x => 1 + A.count x) := by
    apply Multiset.map_congr rfl
    intro x hx
    rw [hstep_eq, Multiset.toFinsupp_apply, Multiset.count_add,
        Multiset.count_eq_one_of_mem K.nodup hx]
  rw [hmap1]
  let S := A.toFinset
  let R := K \ S
  have hS_sub : S ⊆ K := by
    intro v hv
    rw [Multiset.mem_toFinset] at hv
    have hc : 0 < A.count v := Multiset.count_pos.mpr hv
    have hpos : step g v ≠ 0 := by aesop
    grind
  have hK_split : K.val = S.val + R.val := by simp_all [R]
  have hcard_split : K.card = S.card + R.card := by
    change K.val.card = S.val.card + R.val.card
    rw [hK_split, Multiset.card_add]
  rw [hK_split, Multiset.map_add]
  unfold gn
  congr 1
  have hconst : Multiset.map (fun x => 1 + A.count x) R.val =
      Multiset.map (Function.const ℕ 1) R.val := by
    apply Multiset.map_congr rfl
    intro x hx
    have hxR : x ∈ K \ S := hx
    rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hxR
    rw [Multiset.count_eq_zero.mpr hxR.2]
    rfl
  rw [hconst, Multiset.map_const, Finset.card_val]
  have hlen : R.card = K.card - S.card := by omega
  rw [hlen]

lemma q7 {n : ℕ} {A : Multiset ℕ} (_hn : 1 ≤ n) (hcard : A.card = n) :
    q16 n (gn n A) := by
  have hle : A.toFinset.card ≤ n := by
    simpa [hcard] using Multiset.toFinset_card_le A
  refine ⟨?_, ?_, ?_⟩
  · grind [gn, Multiset.card_add, Multiset.card_map, Finset.card_val, Multiset.card_replicate]
  · simp only [gn, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsum1 : (A.toFinset.val.map (fun x => 1 + A.count x)).sum =
        ∑ x ∈ A.toFinset, (1 + A.count x) := rfl
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Multiset.toFinset_sum_count_eq, hcard]
    omega
  · simp [gn, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate]

lemma q21 {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) {A : Multiset ℕ}, q16 n A → q16 n ((gn n)^[k] A)
  | 0, _, hA => hA
  | k + 1, _, hA => by
    rw [Function.iterate_succ_apply]
    exact q21 hn k (q7 hn hA.1)

lemma q44 {n : ℕ} {A : Multiset ℕ} :
    (gn n A).count 1 = n - A.toFinset.card := by
  simp only [gn, Multiset.count_add, Multiset.count_replicate_self]
  suffices h : (A.toFinset.val.map (fun x => 1 + A.count x)).count 1 = 0 by omega
  rw [Multiset.count_eq_zero]
  intro hmem
  rw [Multiset.mem_map] at hmem
  rcases hmem with ⟨x, hx, h1⟩
  rw [Finset.mem_val, Multiset.mem_toFinset] at hx
  have hpos : 0 < A.count x := Multiset.count_pos.mpr hx
  omega

lemma q38 {n : ℕ} {X : Multiset ℕ} (hn : 1 ≤ n) (hX : q16 n X) :
    (X.toFinset.card ≤ 4 → (gn n (gn n X)).toFinset.card ≤ 4) ∧
    (4 < X.toFinset.card → (gn n (gn n X)).toFinset.card < X.toFinset.card) := by
  rcases hX with ⟨hXcard, hXsum, hX0⟩
  set Y := gn n X
  set Z := gn n Y
  have hY : q16 n Y := q7 hn hXcard
  have hZ : q16 n Z := q7 hn hY.1
  have hle_n : X.toFinset.card ≤ n := by simpa [hXcard] using Multiset.toFinset_card_le X
  by_cases hlt_n : X.toFinset.card = n
  · have hsum_ge : ∑ x ∈ X.toFinset, x ≤ X.sum := by
      have h1 : X.sum = (∑ x ∈ X.toFinset, X.count x • ({x} : Multiset ℕ)).sum := by simp
      rw [h1, Multiset.sum_sum]
      apply Finset.sum_le_sum
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      have hc : 1 ≤ X.count x := Multiset.count_pos.mpr hx
      simp only [Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]
      exact Nat.le_mul_of_pos_left x hc
    have h0tf : 0 ∉ X.toFinset := by simp [hX0]
    have htri := q5 n X.toFinset hlt_n h0tf
    have hn3 : n ≤ 3 := by nlinarith
    have hZle : Z.toFinset.card ≤ n := by simpa [hZ.1] using Multiset.toFinset_card_le Z
    refine ⟨fun _ => by omega, fun h4 => by omega⟩
  · have hc1 : Y.count 1 = n - X.toFinset.card := q44
    have hc1_pos : 0 < Y.count 1 := by omega
    have h1_mem : 1 ∈ Y.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hc1_pos)
    let S' := Y.toFinset.erase 1
    have hsum_S' : ∑ y ∈ S', Y.count y = X.toFinset.card := by
      have htot : ∑ y ∈ Y.toFinset, Y.count y = n := by
        rw [Multiset.toFinset_sum_count_eq, hY.1]
      have hsplit : Y.count 1 + ∑ y ∈ S', Y.count y = ∑ y ∈ Y.toFinset, Y.count y :=
        Finset.add_sum_erase Y.toFinset (fun y => Y.count y) h1_mem
      omega
    let D := S'.image (fun y => Y.count y)
    have h0D : 0 ∉ D := by
      intro h0
      rw [Finset.mem_image] at h0
      rcases h0 with ⟨y, hy, hy0⟩
      have hy_mem : y ∈ Y := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
      have hcpos : 0 < Y.count y := Multiset.count_pos.mpr hy_mem
      omega
    have hsum_D : ∑ u ∈ D, u ≤ ∑ y ∈ S', Y.count y := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => Y.count y) (t := D)
        (fun y hy => Finset.mem_image_of_mem _ hy)]
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨y, hy, rfl⟩
      have hyf : y ∈ S'.filter (fun z => Y.count z = Y.count y) :=
        Finset.mem_filter.mpr ⟨hy, rfl⟩
      exact Finset.single_le_sum (f := fun i => Y.count i) (fun _ _ => Nat.zero_le _) hyf
    have htri := q5 D.card D rfl h0D
    have hZsub : Z.toFinset ⊆ insert 1 (insert (1 + Y.count 1) (D.image (fun u => 1 + u))) := by
      intro v hv
      rw [Multiset.mem_toFinset] at hv
      simp only [Z, gn, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
        Multiset.mem_replicate] at hv
      rcases hv with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
      · by_cases hy1 : y = 1
        · subst hy1
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hy1, hy⟩
          have hcD : Y.count y ∈ D := Finset.mem_image_of_mem _ hyS'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcD))
      · exact Finset.mem_insert_self _ _
    have hZcard : Z.toFinset.card ≤ D.card + 2 := by
      have h1 := Finset.card_le_card hZsub
      grind
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · have hd2 : D.card ≤ 2 := by nlinarith
      omega
    · by_contra hge
      have hd2 : D.card ≤ 2 := by nlinarith
      omega

lemma q15 {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) {A : Multiset ℕ}, q16 n A →
      (((gn n)^[2 * k] A).toFinset.card - 4) ≤ (A.toFinset.card - 4) - k
  | 0, _, _ => by simp
  | k + 1, A, hA => by
    have hstep := q38 hn hA
    have hA2 : q16 n (gn n (gn n A)) :=
      q7 hn (q7 hn hA.1).1
    have hih := q15 hn k hA2
    have heq : (gn n)^[2 * (k + 1)] A = (gn n)^[2 * k] (gn n (gn n A)) := by tauto
    grind

lemma q12 {n : ℕ} (hn : 1 ≤ n) {A : Multiset ℕ} (hA : q16 n A) :
    (((gn n)^[2 * n] A).toFinset.card) ≤ 4 := by
  have hsub := q15 hn n hA
  have hle : A.toFinset.card ≤ n := by simpa [hA.1] using Multiset.toFinset_card_le A
  omega

def q13 (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if Nat.beq x y then 1 else 0) + q13 x ys

def q42 (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || q42 x ys

def q0 : List ℕ → List ℕ
  | [] => []
  | x :: xs => if q42 x xs then q0 xs else x :: q0 xs

def q53 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: q53 x ys

def q31 : List ℕ → List ℕ
  | [] => []
  | x :: xs => q53 x (q31 xs)

def q9 : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && q9 xs ys
  | _, _ => false

lemma q28 : ∀ l₁ l₂ : List ℕ, q9 l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [q9]
  | [], _ :: _ => by simp [q9]
  | _ :: _, [] => by simp [q9]
  | x :: xs, y :: ys => by
    simp [q9, Bool.and_eq_true, Nat.beq_eq, q28 xs ys]

lemma q39 (x : ℕ) : ∀ l : List ℕ, q13 x l = (l : Multiset ℕ).count x
  | [] => rfl
  | y :: ys => by
    rw [q13, ← Multiset.cons_coe, Multiset.count_cons, q39 x ys]
    by_cases hxy : Nat.beq x y = true
    · have heq : x = y := Nat.beq_eq.mp hxy
      subst heq
      rw [if_pos hxy, if_pos rfl]
      omega
    · aesop

lemma q43 (x : ℕ) : ∀ l : List ℕ, q42 x l = true ↔ x ∈ l
  | [] => by simp [q42]
  | y :: ys => by
    simp [q42, Bool.or_eq_true, Nat.beq_eq, q43 x ys]

lemma q20 : ∀ l : List ℕ, (q0 l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold q0
    by_cases h : q42 x xs = true
    · rw [if_pos h]; exact q20 xs
    · rw [if_neg h]
      refine List.nodup_cons.mpr ⟨?_, q20 xs⟩
      intro hx
      have hmem : x ∈ xs := by
        clear h
        induction xs with
        | nil => simp [q0] at hx
        | cons z zs ih =>
          unfold q0 at hx
          split_ifs at hx with hz
          · exact List.mem_cons_of_mem z (ih hx)
          · rcases List.mem_cons.mp hx with rfl | hrest
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem z (ih hrest)
      exact h ((q43 x xs).mpr hmem)

lemma q10 (x : ℕ) : ∀ l : List ℕ, x ∈ q0 l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: ys => by
    unfold q0
    by_cases h : q42 y ys = true
    · rw [if_pos h, q10 x ys]
      have hy : y ∈ ys := (q43 y ys).mp h
      exact ⟨List.mem_cons_of_mem y, fun hx => by
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hy
        · exact hrest⟩
    · rw [if_neg h, List.mem_cons, q10 x ys, List.mem_cons]

lemma q45 (l : List ℕ) : (q0 l : Multiset ℕ) = (l : Multiset ℕ).dedup := by
  apply q4 (Multiset.coe_nodup.mpr (q20 l)) (Multiset.nodup_dedup _)
  intro x
  simp [q10]

lemma q48 (x : ℕ) : ∀ l : List ℕ, (q53 x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold q53
    split_ifs
    · exact List.Perm.refl _
    · exact ((q48 x ys).cons y).trans (List.Perm.swap x y ys)

lemma q32 : ∀ l : List ℕ, (q31 l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (q48 x (q31 xs)).trans ((q32 xs).cons x)

def q18 : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, 0 => [[]]
  | _, 0, _ + 1 => []
  | m, k + 1, s =>
    ((List.range (s + 1 - m)).map (fun d => m + d)).flatMap (fun x =>
      (q18 x k (s - x)).map (fun rest => x :: rest))

lemma q29 :
    ∀ (l : List ℕ) (m k s : ℕ),
      l.Pairwise (· ≤ ·) → (∀ x ∈ l, m ≤ x) → l.length = k → l.sum = s →
      l ∈ q18 m k s
  | [], _, k, s, _, _, hlen, hsum => by grind [List.length_nil, List.sum_nil, q18]
  | _ :: _, _, 0, _, _, _, hlen, _ => by grind
  | x :: rest, m, k + 1, s, hpw, hmin, hlen, hsum => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.sum_cons] at hsum
    rcases List.pairwise_cons.mp hpw with ⟨hrest_min, hrest_pw⟩
    have hxm : m ≤ x := hmin x List.mem_cons_self
    simp only [q18, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨x, ⟨x - m, by omega, by omega⟩, rest, ?_, rfl⟩
    exact q29 rest x k (s - x) hrest_pw hrest_min hlen (by omega)

def q24 (n : ℕ) (l : List ℕ) : List ℕ :=
  let u := q0 l
  q31 ((u.map (fun x => 1 + q13 x l)) ++ List.replicate (n - u.length) 1)

def q14 {α : Type} (f : α → α) : ℕ → α → α
  | 0, a => a
  | k + 1, a => q14 f k (f a)

lemma q17 (n : ℕ) (l : List ℕ) :
    (q24 n l : Multiset ℕ) = gn n (l : Multiset ℕ) := by
  unfold q24 gn
  dsimp only
  rw [Multiset.coe_eq_coe.mpr (q32 _), ← Multiset.coe_add]
  congr 1
  · rw [← Multiset.map_coe, q45]
    change Multiset.map (fun x => 1 + q13 x l) (l : Multiset ℕ).dedup =
      Multiset.map (fun x => 1 + (l : Multiset ℕ).count x) (l : Multiset ℕ).dedup
    apply Multiset.map_congr rfl
    intro x _
    rw [q39]
  · have hcard : (l : Multiset ℕ).toFinset.card = (q0 l).length := by
      change (l : Multiset ℕ).dedup.card = (q0 l).length
      rw [← q45, Multiset.coe_card]
    rw [hcard, Multiset.coe_replicate]

lemma q34 (n : ℕ) :
    ∀ (k : ℕ) (l : List ℕ),
      ((q14 (q24 n) k l : List ℕ) : Multiset ℕ) = (gn n)^[k] (l : Multiset ℕ)
  | 0, _ => rfl
  | k + 1, l => by
    rw [q14, Function.iterate_succ_apply, q34 n k (q24 n l), q17]

def q49 : Bool :=
  ((List.range 8).map (1 + ·)).all (fun n =>
    (q18 1 n (2 * n)).all (fun l =>
      let w := q14 (q24 n) 6 l
      q9 (q24 n w) w ||
      q9 (q24 n (q24 n w)) w ||
      q9 (q24 n (q24 n (q24 n w))) w))

lemma q46 : q49 = true := by decide

lemma q55 {n : ℕ} {X : Multiset ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hX : q16 n X) :
    ∃ m : ℕ, ∃ q ∈ ({1, 2, 3} : Finset ℕ), (gn n)^[m + q] X = (gn n)^[m] X := by
  rcases hX with ⟨hcard, hsum, h0⟩
  let l := X.sort (· ≤ ·)
  have hl_coe : (l : Multiset ℕ) = X := by simp [l]
  have hl_pw : l.Pairwise (· ≤ ·) := X.pairwise_sort (· ≤ ·)
  have hl_min : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    have hxX : x ∈ X := by aesop
    grind
  have hl_len : l.length = n := by aesop
  have hl_sum : l.sum = 2 * n := by
    rw [← Multiset.sum_coe, hl_coe, hsum]
  have hl_mem : l ∈ q18 1 n (2 * n) :=
    q29 l 1 n (2 * n) hl_pw hl_min hl_len hl_sum
  have hn_mem : n ∈ (List.range 8).map (1 + ·) := by
    rw [List.mem_map]
    exact ⟨n - 1, List.mem_range.mpr (by omega), by omega⟩
  have hchk := q46
  simp only [q49, List.all_eq_true] at hchk
  have hdisj := hchk n hn_mem l hl_mem
  set w := q14 (q24 n) 6 l
  have hw_coe : (w : Multiset ℕ) = (gn n)^[6] X := by
    rw [← hl_coe, ← q34]
  simp only [Bool.or_eq_true, q28] at hdisj
  rcases hdisj with (h1 | h2) | h3
  · refine ⟨6, 1, by simp, ?_⟩
    rw [Nat.add_comm 6 1, Function.iterate_add_apply, Function.iterate_one,
        ← hw_coe, ← q17, h1]
  · refine ⟨6, 2, by simp, ?_⟩
    have heq2 : (gn n)^[6 + 2] X = gn n (gn n ((gn n)^[6] X)) := by simp
    rw [heq2, ← hw_coe, ← q17, ← q17, h2]
  · refine ⟨6, 3, by simp, ?_⟩
    have heq3 : (gn n)^[6 + 3] X = gn n (gn n (gn n ((gn n)^[6] X))) := by simp
    rw [heq3, ← hw_coe, ← q17, ← q17, ← q17, h3]

def M (n c : ℕ) (small : List ℕ) : Multiset ℕ :=
  (n - c) ::ₘ (small : Multiset ℕ) + Multiset.replicate (n - 1 - small.length) 1

def q1 (p : ℕ × List ℕ) : ℕ × List ℕ :=
  (p.2.length, q31 (2 :: ((q0 p.2).map (fun x => 1 + q13 x p.2))))

def q11 (p : ℕ × List ℕ) : Bool :=
  Nat.ble p.1 3 &&
  Nat.ble p.2.length 3 &&
  Nat.ble (q0 p.2).length 2 &&
  p.2.all (fun x => Nat.ble 2 x && Nat.ble x 5)

lemma gn_M {n : ℕ} (hn : 9 ≤ n) {p : ℕ × List ℕ} (hp : q11 p = true) :
    gn n (M n p.1 p.2) = M n (q1 p).1 (q1 p).2 := by
  rcases p with ⟨c, small⟩
  simp only [q11, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hp
  rcases hp with ⟨⟨⟨hc, hlen⟩, hdedup⟩, hbounds⟩
  set A := M n c small
  have hnc_not_small : n - c ∉ small := by grind
  have h1_not_small : (1 : ℕ) ∉ small := by grind
  have hnc_ne_1 : n - c ≠ 1 := by omega
  have hcount_nc : A.count (n - c) = 1 := by
    simp only [A, M, Multiset.count_add, Multiset.count_cons_self, Multiset.coe_count]
    have h1 : small.count (n - c) = 0 := List.count_eq_zero.mpr hnc_not_small
    have h2 : (Multiset.replicate (n - 1 - small.length) 1).count (n - c) = 0 := by grind [Multiset.count_replicate]
    omega
  have hcount_1 : A.count 1 = n - 1 - small.length := by
    simp only [A, M, Multiset.count_add, Multiset.count_cons_of_ne hnc_ne_1.symm,
      Multiset.coe_count, Multiset.count_replicate_self]
    grind
  have hcount_small : ∀ x ∈ small, A.count x = q13 x small := by
    intro x hx
    have hx_bounds := hbounds x hx
    have hx_ne_nc : x ≠ n - c := by omega
    rw [q39, Multiset.coe_count]
    simp only [A, M, Multiset.count_add, Multiset.count_cons_of_ne hx_ne_nc, Multiset.coe_count]
    have h2 : (Multiset.replicate (n - 1 - small.length) 1).count x = 0 := by grind [Multiset.count_replicate]
    omega
  have hdedup_A : A.dedup = (n - c) ::ₘ 1 ::ₘ (q0 small : Multiset ℕ) := by
    apply q4 (Multiset.nodup_dedup A)
    · rw [Multiset.nodup_cons, Multiset.nodup_cons]
      refine ⟨?_, ?_, Multiset.coe_nodup.mpr (q20 small)⟩
      · simp [hnc_ne_1, q10, hnc_not_small]
      · simp [q10, h1_not_small]
    · intro x
      simp only [Multiset.mem_dedup, A, M, Multiset.mem_add, Multiset.mem_cons,
        Multiset.mem_coe, Multiset.mem_replicate, q10]
      constructor
      · grind
      · grind
  have htf_card : A.toFinset.card = 2 + (q0 small).length := by
    change A.dedup.card = 2 + (q0 small).length
    rw [hdedup_A]
    simp
    ring
  change Multiset.map (fun x => 1 + A.count x) A.dedup + Multiset.replicate (n - A.toFinset.card) 1 =
    M n small.length (q31 (2 :: List.map (fun x => 1 + q13 x small) (q0 small)))
  unfold M
  have hperm := q32 (2 :: List.map (fun x => 1 + q13 x small) (q0 small))
  have hlen_s' : (q31 (2 :: List.map (fun x => 1 + q13 x small) (q0 small))).length =
      1 + (q0 small).length := by
    rw [hperm.length_eq]; simp; omega
  rw [hdedup_A, htf_card, hlen_s', Multiset.coe_eq_coe.mpr hperm]
  simp only [Multiset.map_cons, hcount_nc, hcount_1, ← Multiset.cons_coe]
  have hmap_eq : Multiset.map (fun x => 1 + A.count x) (q0 small : Multiset ℕ) =
      ((List.map (fun x => 1 + q13 x small) (q0 small) : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.map_coe]
    apply Multiset.map_congr rfl
    intro x hx
    rw [Multiset.mem_coe, q10] at hx
    rw [hcount_small x hx]
  rw [hmap_eq]
  have hn1 : 1 + (n - 1 - small.length) = n - small.length := by omega
  have hn2 : n - (2 + (q0 small).length) = n - 1 - (1 + (q0 small).length) := by omega
  rw [hn1, hn2]
  congr 1
  exact Multiset.cons_swap 2 (n - small.length) _

def initPairs : List (ℕ × List ℕ) :=
  ((List.range 3).map (1 + ·)).flatMap (fun len =>
    ((List.range 4).map (1 + ·)).flatMap (fun k =>
      (q18 1 len k).map (fun l => (k - 1, l.map (fun u => 1 + u)))))

def q50 : Bool :=
  initPairs.all (fun p =>
    (List.range 7).all (fun j => q11 (q14 q1 j p)) &&
    (let q := q14 q1 4 p
     q9 (q1 q).2 q.2 && Nat.beq (q1 q).1 q.1 ||
     q9 (q1 (q1 q)).2 q.2 && Nat.beq (q1 (q1 q)).1 q.1))

lemma q47 : q50 = true := by decide

lemma q52 {n : ℕ} (hn : 9 ≤ n) {p : ℕ × List ℕ} :
    ∀ j : ℕ, (∀ i < j, q11 (q14 q1 i p) = true) →
      (gn n)^[j] (M n p.1 p.2) = M n (q14 q1 j p).1 (q14 q1 j p).2
  | 0, _ => rfl
  | j + 1, hval => by
    have h0 : q11 p = true := hval 0 (by omega)
    have hrest : ∀ i < j, q11 (q14 q1 i (q1 p)) = true := by
      intro i hi
      exact hval (i + 1) (by omega)
    rw [Function.iterate_succ_apply, gn_M hn h0, q52 hn j hrest]
    rfl

lemma q40 {n : ℕ} (hn : 9 ≤ n) {C : Multiset ℕ}
    (hC : q16 n C) (hC4 : C.toFinset.card ≤ 4) (hB4 : (gn n C).toFinset.card ≤ 4) :
    ∃ p ∈ initPairs, gn n (gn n C) = M n p.1 p.2 := by
  set B := gn n C
  set k := C.toFinset.card
  have hn1 : 1 ≤ n := by omega
  have hB : q16 n B := q7 hn1 hC.1
  have hk_pos : 1 ≤ k := by
    have hne : C ≠ 0 := by
      intro h0
      have hCc := hC.1
      rw [h0, Multiset.card_zero] at hCc
      omega
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact Finset.card_pos.mpr ⟨x, Multiset.mem_toFinset.mpr hx⟩
  have hc1 : B.count 1 = n - k := q44
  have hc1_pos : 0 < B.count 1 := by omega
  have h1_mem : 1 ∈ B.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hc1_pos)
  let S' := B.toFinset.erase 1
  let Λ : Multiset ℕ := S'.val.map (fun y => B.count y)
  have h0Λ : (0 : ℕ) ∉ Λ := by
    intro h0
    rw [Multiset.mem_map] at h0
    rcases h0 with ⟨y, hy, hy0⟩
    rw [Finset.mem_val] at hy
    have hyB : y ∈ B := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
    have := Multiset.count_pos.mpr hyB
    omega
  have hsumΛ : Λ.sum = k := by
    have htot : ∑ y ∈ B.toFinset, B.count y = n := by
      rw [Multiset.toFinset_sum_count_eq, hB.1]
    have hsplit : B.count 1 + ∑ y ∈ S', B.count y = ∑ y ∈ B.toFinset, B.count y :=
      Finset.add_sum_erase B.toFinset (fun y => B.count y) h1_mem
    have hsum_eq : Λ.sum = ∑ y ∈ S', B.count y := rfl
    omega
  have hcardΛ_le : Λ.card ≤ 3 := by aesop
  have hcardΛ_pos : 1 ≤ Λ.card := by
    by_contra h0
    have heq0 : Λ = 0 := Multiset.card_eq_zero.mp (by omega)
    grind
  let l := Λ.sort (· ≤ ·)
  have hl_coe : (l : Multiset ℕ) = Λ := by simp [l]
  have hl_pw : l.Pairwise (· ≤ ·) := Λ.pairwise_sort (· ≤ ·)
  have hl_min : ∀ u ∈ l, 1 ≤ u := by
    intro u hu
    have huΛ : u ∈ Λ := by aesop
    grind
  have hl_len : l.length = Λ.card := by aesop
  have hl_sum : l.sum = k := by rw [← Multiset.sum_coe, hl_coe, hsumΛ]
  have hl_gen : l ∈ q18 1 l.length k :=
    q29 l 1 l.length k hl_pw hl_min rfl hl_sum
  refine ⟨(k - 1, l.map (fun u => 1 + u)), ?_, ?_⟩
  · simp only [initPairs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨l.length, ⟨l.length - 1, by omega, by omega⟩, k, ⟨k - 1, by omega, by omega⟩, l, hl_gen, rfl⟩
  · have hB_val : B.toFinset.val = 1 ::ₘ S'.val := by
      apply q4 B.toFinset.nodup
      · rw [Multiset.nodup_cons]
        exact ⟨Finset.notMem_erase 1 B.toFinset, S'.nodup⟩
      · intro x
        simp only [Finset.mem_val, Multiset.mem_cons]
        by_cases hx1 : x = 1
        · subst hx1; simp [h1_mem]
        · simp [S', hx1]
    have hB_card : B.toFinset.card = 1 + l.length := by
      have := congrArg Multiset.card hB_val
      simp only [Finset.card_val, Multiset.card_cons] at this
      have hSl : S'.card = l.length := by
        rw [hl_len, Multiset.card_map, Finset.card_val]
      omega
    unfold gn M
    dsimp only
    rw [hB_val, hB_card, Multiset.map_cons, hc1]
    have hmap_S : Multiset.map (fun x => 1 + B.count x) S'.val =
        ((l.map (fun u => 1 + u) : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hl_coe]
      dsimp [Λ]
      rw [Multiset.map_map]
      rfl
    rw [hmap_S, List.length_map]
    have hn1_eq : 1 + (n - k) = n - (k - 1) := by omega
    have hn2_eq : n - (1 + l.length) = n - 1 - l.length := by omega
    rw [hn1_eq, hn2_eq]

lemma q56 {n : ℕ} {X : Multiset ℕ} (hn : 9 ≤ n) (hX : q16 n X) :
    ∃ m : ℕ, ∃ q ∈ ({1, 2, 3} : Finset ℕ), (gn n)^[m + q] X = (gn n)^[m] X := by
  have hn1 : 1 ≤ n := by omega
  set C := (gn n)^[2 * n] X
  have hC : q16 n C := q21 hn1 (2 * n) hX
  have hC4 : C.toFinset.card ≤ 4 := q12 hn1 hX
  have hB_eq : gn n C = (gn n)^[2 * n] (gn n X) := by
    rw [← Function.iterate_succ_apply' (gn n) (2 * n) X, Function.iterate_succ_apply]
  have hB4 : (gn n C).toFinset.card ≤ 4 := by
    rw [hB_eq]
    exact q12 hn1 (q7 hn1 hX.1)
  obtain ⟨p, hp_mem, hY_eq⟩ := q40 hn hC hC4 hB4
  have hchk := q47
  simp only [q50, List.all_eq_true, Bool.and_eq_true] at hchk
  rcases hchk p hp_mem with ⟨hvals, hper⟩
  have hval_lt : ∀ i < 6, q11 (q14 q1 i p) = true := by grind
  set q_pair := q14 q1 4 p
  have hiter4 : (gn n)^[4] (M n p.1 p.2) = M n q_pair.1 q_pair.2 :=
    q52 hn 4 (fun i hi => hval_lt i (by omega))
  have hbase : (gn n)^[2 * n + 6] X = M n q_pair.1 q_pair.2 := by
    calc (gn n)^[2 * n + 6] X
      _ = (gn n)^[4] ((gn n)^[2] ((gn n)^[2 * n] X)) := by
          rw [show 2 * n + 6 = 4 + (2 + 2 * n) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply]
      _ = (gn n)^[4] (M n p.1 p.2) := by
          change (gn n)^[4] (gn n (gn n C)) = _
          grind
      _ = M n q_pair.1 q_pair.2 := hiter4
  simp only [Bool.or_eq_true, Bool.and_eq_true, q28, Nat.beq_eq] at hper
  rcases hper with ⟨hq2, hq1⟩ | ⟨hq2, hq1⟩
  · have hqp : q1 q_pair = q_pair := Prod.ext hq1 hq2
    refine ⟨2 * n + 6, 1, by simp, ?_⟩
    rw [Nat.add_comm _ 1, Function.iterate_add_apply, Function.iterate_one, hbase,
        gn_M hn (hval_lt 4 (by omega)), hqp]
  · have hqp : q1 (q1 q_pair) = q_pair := Prod.ext hq1 hq2
    refine ⟨2 * n + 6, 2, by simp, ?_⟩
    have heq2 : (gn n)^[(2 * n + 6) + 2] X = gn n (gn n ((gn n)^[2 * n + 6] X)) := by
      rw [Nat.add_comm _ 2, Function.iterate_add_apply]; rfl
    have hv4 : q11 q_pair = true := hval_lt 4 (by omega)
    have hv5 : q11 (q1 q_pair) = true := hval_lt 5 (by omega)
    rw [heq2, hbase, gn_M hn hv4, gn_M hn hv5, hqp]

lemma main_proof :
    ∀ f : ℕ →₀ ℕ, f ≠ 0 → 0 ∉ f.support →
      ∃ N : ℕ, ∃ q ∈ ({1, 2, 3} : Finset ℕ), step^[N + q] f = step^[N] f := by
  intro f hf h0
  obtain ⟨N₀, _, hconst⟩ := q27 hf h0
  set K := (step^[N₀] f).support
  set n := K.card
  have hn1 : 1 ≤ n :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr (q22 hf N₀))
  let A : ℕ → Multiset ℕ := fun i => K.val.map (step^[N₀ + i] f)
  have hstep_A : ∀ i : ℕ,
      step^[N₀ + i + 1] f = Multiset.toFinsupp (K.val + A i) ∧
      A (i + 1) = gn n (A i) := by
    intro i
    have hsupp_i : (step^[N₀ + i] f).support = K := hconst (N₀ + i) (by omega)
    have hsucc_eq : step^[N₀ + (i + 1)] f = step (step^[N₀ + i] f) := by
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have hsupp_i1 : (step (step^[N₀ + i] f)).support = K := by grind
    have hcs := q37 hsupp_i hsupp_i1
    refine ⟨?_, ?_⟩
    · grind
    · grind
  have hA_iter : ∀ j : ℕ, A (1 + j) = (gn n)^[j] (A 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, (hstep_A (1 + j)).2, Function.iterate_succ_apply', ih]
  have hA0_card : (A 0).card = n := by aesop
  have hA1_mem : q16 n (A 1) := by
    rw [(hstep_A 0).2]
    exact q7 hn1 hA0_card
  have hper_gn : ∃ m : ℕ, ∃ q ∈ ({1, 2, 3} : Finset ℕ),
      (gn n)^[m + q] (A 1) = (gn n)^[m] (A 1) := by
    by_cases hn8 : n ≤ 8
    · exact q55 hn1 hn8 hA1_mem
    · exact q56 (by omega) hA1_mem
  rcases hper_gn with ⟨m, q, hq, hper⟩
  refine ⟨N₀ + (1 + m) + 1, q, hq, ?_⟩
  have hidx : N₀ + (1 + m) + 1 + q = N₀ + (1 + (m + q)) + 1 := by omega
  rw [hidx, (hstep_A (1 + (m + q))).1, (hstep_A (1 + m)).1,
      hA_iter (m + q), hA_iter m, hper]

end MultisetSeqProof

theorem OMA.solution : type_of% @OMA.S_opg_a_sequence_defined_on_multisets.main :=
  MultisetSeqProof.main_proof
