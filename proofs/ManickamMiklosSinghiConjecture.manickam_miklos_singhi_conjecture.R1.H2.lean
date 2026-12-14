import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.lean (author @ChimdinduDenalexOrakwue)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture), followed by this step's proof.


/-!
# Proof of the Manickam-Miklos-Singhi Conjecture (1988)

Original Lean 4 formalization of the Manickam-Miklos-Singhi conjecture for all `n >= 4k, k >= 1`.

Prior work:
* N. Manickam and D. Miklos (1988), On the number of nonnegative partial sums
  of a nonnegative sum, Colloq. Math. Soc. Janos Bolyai 52, 385-392.
* N. Manickam and N. M. Singhi (1988), First distribution invariants and EKR theorems,
  J. Combin. Theory Ser. A 48, 91-103.
* L. Fan and Y. Chen (2026), A proof of the Manickam-Miklos-Singhi conjecture,
  arXiv:2611.41040v1.

This formalization follows the spectral-averaging and moment-exchange framework of
Fan and Chen (2026), extended self-containedly to `k in {2, 3, 4, 5, 6}` via a
strengthened Lemma 2.2 bound, polynomial Holder / concave quadratic certificates,
and a two-box exact Bernstein certificate for Lemma A.1.
-/

namespace MMSProof

open Finset BigOperators

/- ### Section 1: Basic definitions, symmetry, divisible case, reduction, k = 1, 2 -/

/-- Sum of weights `x` on a subset `S`. -/
noncomputable def ssum {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, x i

/-- Family of `k`-element subsets of `Fin n`. -/
def kSets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard k

/-- Family of `k`-element subsets with nonnegative sum. -/
noncomputable def nonnegSets {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : Finset (Finset (Fin n)) :=
  (kSets n k).filter (fun S => 0 ≤ ssum x S)

lemma card_kSets (n k : ℕ) : (kSets n k).card = n.choose k := by
  simp [kSets, Finset.card_powersetCard, Fintype.card_fin]

lemma ssum_map_equiv {n : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    ssum (x ∘ e) S = ssum x (S.map e.toEmbedding) := by
  simp [ssum, Finset.sum_map]

lemma nonnegSets_card_comp_equiv {n k : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    (nonnegSets (x ∘ e) k).card = (nonnegSets x k).card := by
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_⟩
    simpa [ssum_map_equiv] using hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro T hT
    simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩, ?_⟩
      have hss : ssum (x ∘ e) (T.map e.symm.toEmbedding) = ssum x T := by
        simp [ssum, Finset.sum_map]
      rw [hss]
      exact hT.2
    · ext i
      simp

lemma exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) :
    ∃ e : Fin n ≃ Fin n, Antitone (x ∘ e) := by
  refine ⟨Tuple.sort (fun i => -x i), ?_⟩
  intro i j hij
  have h := Tuple.monotone_sort (fun i => -x i) hij
  simp only [Function.comp_apply] at h ⊢
  linarith

/-- Any two `k`-element subsets of `Fin n` are mapped to each other by a permutation. -/
lemma exists_perm_map_eq {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  have h1 : Fintype.card S = Fintype.card T := by simp [hS, hT]
  have h2 : Fintype.card (Sᶜ : Finset (Fin n)) = Fintype.card (Tᶜ : Finset (Fin n)) := by
    simp [hS, hT]
  obtain ⟨e1⟩ := Fintype.truncEquivOfCardEq h1
  obtain ⟨e2⟩ := Fintype.truncEquivOfCardEq h2
  classical
  let σfun : Fin n → Fin n := fun i =>
    if hi : i ∈ S then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
  let σinv : Fin n → Fin n := fun j =>
    if hj : j ∈ T then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
  have hleft : Function.LeftInverse σinv σfun := by
    intro i
    by_cases hi : i ∈ S
    · have hmem : (e1 ⟨i, hi⟩).1 ∈ T := (e1 ⟨i, hi⟩).2
      simp [σfun, σinv, hi, hmem]
    · have hmem : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T :=
        Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      simp [σfun, σinv, hi, hmem]
  have hright : Function.RightInverse σinv σfun := by
    intro j
    by_cases hj : j ∈ T
    · have hmem : (e1.symm ⟨j, hj⟩).1 ∈ S := (e1.symm ⟨j, hj⟩).2
      simp [σfun, σinv, hj, hmem]
    · have hmem : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
        Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
      simp [σfun, σinv, hj, hmem]
  refine ⟨⟨σfun, σinv, hleft, hright⟩, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp [σfun, hi]
  · intro hj
    refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
    simp [σfun, (e1.symm ⟨j, hj⟩).2]

/-- Divisible case (Lemma 4.1): if `k ∣ n` and `∑ x ≥ 0`, then `C(n-1, k-1) ≤ |G|`. -/
lemma mms_of_dvd {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hdvd : k ∣ n)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  classical
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    omega
  let blk (π : Equiv.Perm (Fin (k * m))) (j : Fin m) : Finset (Fin (k * m)) :=
    (univ : Finset (Fin k)).image (fun r => π ⟨j.val * k + r.val, by
      have hj := j.isLt
      have hr := r.isLt
      nlinarith⟩)
  have hblk_card : ∀ π j, (blk π j).card = k := by
    intro π j
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have h' := π.injective h
      have hv : j.val * k + r₁.val = j.val * k + r₂.val := congrArg Fin.val h'
      exact Fin.ext (by omega)
  have hblk_mem : ∀ π j, blk π j ∈ kSets (k * m) k := by
    intro π j
    simp [kSets, Finset.mem_powersetCard, hblk_card]
  have hblk_disj : ∀ π, Pairwise (fun j₁ j₂ : Fin m => Disjoint (blk π j₁) (blk π j₂)) := by
    intro π j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [blk, Finset.mem_image, Finset.mem_univ, true_and] at ha₁ ha₂
    obtain ⟨r₁, rfl⟩ := ha₁
    obtain ⟨r₂, hr₂⟩ := ha₂
    have hv : j₂.val * k + r₂.val = j₁.val * k + r₁.val := congrArg Fin.val (π.injective hr₂)
    have hr₁ := r₁.isLt
    have hr₂' := r₂.isLt
    have hj : j₂.val = j₁.val := by nlinarith
    exact hne (Fin.ext hj.symm)
  have hblk_union : ∀ π, (univ : Finset (Fin m)).biUnion (blk π) = univ := by
    intro π
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_image, iff_true]
    let p := π.symm a
    have hp := p.isLt
    refine ⟨⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith)⟩, ⟨p.val % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have heq : (⟨p.val / k * k + p.val % k, by
        have := Nat.div_add_mod' p.val k; omega⟩ : Fin (k * m)) = p := by
      ext
      have := Nat.div_add_mod' p.val k
      omega
    rw [heq]
    simp [p]
  have hex_good : ∀ π : Equiv.Perm (Fin (k * m)), ∃ j : Fin m, blk π j ∈ nonnegSets x k := by
    intro π
    by_contra hall
    push Not at hall
    have hneg : ∀ j : Fin m, ssum x (blk π j) < 0 := by
      intro j
      have hnj := hall j
      simp only [nonnegSets, Finset.mem_filter, hblk_mem π j, true_and, not_le] at hnj
      exact hnj
    have hsum_neg : ∑ j : Fin m, ssum x (blk π j) < 0 := by
      apply Finset.sum_neg (fun j _ => hneg j)
      have : NeZero m := ⟨by omega⟩
      exact Finset.univ_nonempty
    have hsum_eq : ∑ j : Fin m, ssum x (blk π j) = ∑ i, x i := by
      simp only [ssum]
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hblk_disj π hne), hblk_union π]
    linarith
  let fiber (j : Fin m) (S : Finset (Fin (k * m))) : Finset (Equiv.Perm (Fin (k * m))) :=
    univ.filter (fun π => blk π j = S)
  have hfiber_eq : ∀ j (S T : Finset (Fin (k * m))),
      S ∈ kSets (k * m) k → T ∈ kSets (k * m) k → (fiber j S).card = (fiber j T).card := by
    intro j S T hS hT
    simp only [kSets, Finset.mem_powersetCard] at hS hT
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq hS.2 hT.2
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← hσ, ← hπ]
      ext a
      simp only [blk, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨π _, ⟨r, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨r, rfl⟩, rfl⟩
        exact ⟨r, rfl⟩
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨σ⁻¹ * π, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (blk (σ⁻¹ * π) j).map σ.toEmbedding = T := by
        rw [← hπ]
        ext a
        simp only [blk, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨b, ⟨r, rfl⟩, rfl⟩
          exact ⟨r, by simp⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(σ⁻¹) (π _), ⟨r, rfl⟩, by simp⟩
      exact Finset.map_injective σ.toEmbedding (hmap.trans hσ.symm)
  let j0 : Fin m := ⟨0, by omega⟩
  let S0 : Finset (Fin (k * m)) := blk 1 j0
  have hS0 : S0 ∈ kSets (k * m) k := hblk_mem 1 j0
  have hfiber_sum : ∀ j : Fin m,
      Fintype.card (Equiv.Perm (Fin (k * m))) = (k * m).choose k * (fiber j S0).card := by
    intro j
    calc Fintype.card (Equiv.Perm (Fin (k * m)))
        = (univ : Finset (Equiv.Perm (Fin (k * m)))).card := rfl
      _ = ∑ S ∈ kSets (k * m) k, (fiber j S).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext π
            simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and,
              true_iff]
            exact ⟨blk π j, hblk_mem π j, rfl⟩
          · intro S₁ _ S₂ _ hne
            change Disjoint (fiber j S₁) (fiber j S₂)
            rw [Finset.disjoint_left]
            intro π h₁ h₂
            simp only [fiber, Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
      _ = ∑ _S ∈ kSets (k * m) k, (fiber j S0).card := by
          refine Finset.sum_congr rfl (fun S hS => hfiber_eq j S S0 hS hS0)
      _ = (kSets (k * m) k).card * (fiber j S0).card := by simp
      _ = (k * m).choose k * (fiber j S0).card := by rw [card_kSets]
  have hcount_lb : Fintype.card (Equiv.Perm (Fin (k * m))) ≤
      ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card := by
    calc Fintype.card (Equiv.Perm (Fin (k * m)))
        = ∑ _π : Equiv.Perm (Fin (k * m)), 1 := by simp
      _ ≤ ∑ π : Equiv.Perm (Fin (k * m)),
            ∑ j : Fin m, if blk π j ∈ nonnegSets x k then 1 else 0 := by
          refine Finset.sum_le_sum (fun π _ => ?_)
          obtain ⟨j, hj⟩ := hex_good π
          calc 1 = (if blk π j ∈ nonnegSets x k then 1 else 0) := by simp [hj]
            _ ≤ ∑ j' : Fin m, if blk π j' ∈ nonnegSets x k then 1 else 0 :=
                Finset.single_le_sum (f := fun j' => if blk π j' ∈ nonnegSets x k then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = ∑ j : Fin m, ∑ π : Equiv.Perm (Fin (k * m)),
            if blk π j ∈ nonnegSets x k then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [fiber, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          by_cases hmem : blk π j ∈ nonnegSets x k
          · rw [if_pos hmem, Finset.sum_eq_single (blk π j)]
            · simp
            · intro S _ hne; simp [hne.symm]
            · intro habs; exact absurd hmem habs
          · rw [if_neg hmem]
            symm
            refine Finset.sum_eq_zero (fun S hS => ?_)
            have hne : blk π j ≠ S := fun h => hmem (h ▸ hS)
            simp [hne]
  have hcount_eq : ∑ j : Fin m, ∑ S ∈ nonnegSets x k, (fiber j S).card =
      ∑ j : Fin m, (nonnegSets x k).card * (fiber j S0).card := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    calc ∑ S ∈ nonnegSets x k, (fiber j S).card
        = ∑ _S ∈ nonnegSets x k, (fiber j S0).card := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            exact hfiber_eq j S S0 (Finset.mem_filter.mp hS).1 hS0
      _ = (nonnegSets x k).card * (fiber j S0).card := by simp
  rw [hcount_eq] at hcount_lb
  have hmul : (k * m).choose k * Fintype.card (Equiv.Perm (Fin (k * m))) ≤
      m * (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
    calc (k * m).choose k * Fintype.card (Equiv.Perm (Fin (k * m)))
        ≤ (k * m).choose k * ∑ j : Fin m, (nonnegSets x k).card * (fiber j S0).card :=
          Nat.mul_le_mul_left _ hcount_lb
      _ = ∑ j : Fin m, (nonnegSets x k).card * ((k * m).choose k * (fiber j S0).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ _j : Fin m, (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [← hfiber_sum j])
      _ = m * (nonnegSets x k).card * Fintype.card (Equiv.Perm (Fin (k * m))) := by
          simp [mul_assoc]
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin (k * m))) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_pos _
  have hchoose_le : (k * m).choose k ≤ m * (nonnegSets x k).card :=
    Nat.le_of_mul_le_mul_right hmul hperm_pos
  have hid : (k * m) * (k * m - 1).choose (k - 1) = k * (k * m).choose k := by
    have := Nat.add_one_mul_choose_eq (k * m - 1) (k - 1)
    have h1 : k * m - 1 + 1 = k * m := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hfin : (k * m) * (k * m - 1).choose (k - 1) ≤ (k * m) * (nonnegSets x k).card := by
    calc (k * m) * (k * m - 1).choose (k - 1)
        = k * (k * m).choose k := hid
      _ ≤ k * (m * (nonnegSets x k).card) := Nat.mul_le_mul_left k hchoose_le
      _ = (k * m) * (nonnegSets x k).card := by ring
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- Disjoint-pair reduction (`n - k → n`): if every `(n-k)`-weight list with nonnegative sum has
at least `C(n - k - 1, k - 1)` nonnegative `k`-sums, then the same holds for `n` weights. -/
lemma mms_step_sub {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hprev : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i →
      (n - k - 1).choose (k - 1) ≤ (nonnegSets y k).card)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  classical
  let negSets := (kSets n k).filter (fun S => ssum x S < 0)
  have hpart : (nonnegSets x k).card + negSets.card = n.choose k := by
    have h1 : nonnegSets x k ∪ negSets = kSets n k := by
      ext S
      simp only [Finset.mem_union, nonnegSets, negSets, Finset.mem_filter]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hS
        rcases le_or_gt 0 (ssum x S) with h | h
        · exact Or.inl ⟨hS, h⟩
        · exact Or.inr ⟨hS, h⟩
    have h2 : Disjoint (nonnegSets x k) negSets := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [nonnegSets, negSets, Finset.mem_filter] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint h2, h1, card_kSets]
  have hlb : negSets.card * (n - k - 1).choose (k - 1) ≤
      ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun U hU => ?_)
    simp only [negSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have hUc_card : (Uᶜ : Finset (Fin n)).card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hU.1.2]
    have hcard_eq : Fintype.card (Fin (n - k)) = Fintype.card (Uᶜ : Finset (Fin n)) := by
      simp [hU.1.2]
    obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_eq
    let y : Fin (n - k) → ℝ := fun i => x (e i).1
    have hy_sum : 0 ≤ ∑ i, y i := by
      have h1 : ∑ i : Fin (n - k), x (e i).1 = ∑ j ∈ (Uᶜ : Finset (Fin n)), x j := by
        rw [← Finset.sum_attach (Uᶜ : Finset (Fin n))]
        exact Fintype.sum_equiv e (fun i => x (e i).1) (fun j => x j.1) (fun _ => rfl)
      have h2 : ∑ j ∈ U, x j + ∑ j ∈ (Uᶜ : Finset (Fin n)), x j = ∑ j, x j :=
        Finset.sum_add_sum_compl U x
      have hneg : ∑ j ∈ U, x j < 0 := hU.2
      linarith
    have hstep := hprev y hy_sum
    refine hstep.trans ?_
    refine Finset.card_le_card_of_injOn (fun A => A.image (fun i => (e i).1)) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe] at hA ⊢
      simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
      have hinj : Function.Injective (fun i : Fin (n - k) => (e i).1) :=
        Subtype.val_injective.comp e.injective
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hA.1.2]
      · simp only [ssum] at hA ⊢
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        exact hA.2
      · rw [Finset.disjoint_right]
        intro a ha
        simp only [Finset.mem_image] at ha
        obtain ⟨i, _, rfl⟩ := ha
        exact Finset.mem_compl.mp (e i).2
    · intro A₁ _ A₂ _ h
      have hinj : Function.Injective (fun i : Fin (n - k) => (e i).1) :=
        Subtype.val_injective.comp e.injective
      exact Finset.image_injective hinj h
  have hub : ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card ≤
      (nonnegSets x k).card * (n - k).choose k := by
    calc ∑ U ∈ negSets, ((nonnegSets x k).filter (fun V => Disjoint U V)).card
        = ∑ U ∈ negSets, ∑ V ∈ nonnegSets x k, if Disjoint U V then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ V ∈ nonnegSets x k, ∑ U ∈ negSets, if Disjoint U V then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ V ∈ nonnegSets x k, (n - k).choose k := by
          refine Finset.sum_le_sum (fun V hV => ?_)
          simp only [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hV
          rw [← Finset.card_filter]
          have hsub : negSets.filter (fun U => Disjoint U V) ⊆ (Vᶜ : Finset (Fin n)).powersetCard k := by
            intro U hU
            simp only [negSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
            refine ⟨?_, hU.1.1.2⟩
            intro a ha
            exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hU.2 ha)
          calc (negSets.filter (fun U => Disjoint U V)).card
              ≤ ((Vᶜ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card hsub
            _ = (Vᶜ : Finset (Fin n)).card.choose k := Finset.card_powersetCard _ _
            _ = (n - k).choose k := by rw [Finset.card_compl, Fintype.card_fin, hV.1.2]
      _ = (nonnegSets x k).card * (n - k).choose k := by simp
  have hcomb : negSets.card * (n - k - 1).choose (k - 1) ≤ (nonnegSets x k).card * (n - k).choose k :=
    hlb.trans hub
  have hid1 : (n - k) * (n - k - 1).choose (k - 1) = k * (n - k).choose k := by
    have := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
    have h1 : n - k - 1 + 1 = n - k := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hid2 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have h1 : n - 1 + 1 = n := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at this
    linarith
  have hpos : 0 < (n - k - 1).choose (k - 1) :=
    Nat.choose_pos (by omega)
  have hmul : k * negSets.card * (n - k - 1).choose (k - 1) ≤
      (n - k) * (nonnegSets x k).card * (n - k - 1).choose (k - 1) := by
    calc k * negSets.card * (n - k - 1).choose (k - 1)
        = k * (negSets.card * (n - k - 1).choose (k - 1)) := by ring
      _ ≤ k * ((nonnegSets x k).card * (n - k).choose k) := Nat.mul_le_mul_left k hcomb
      _ = (nonnegSets x k).card * (k * (n - k).choose k) := by ring
      _ = (nonnegSets x k).card * ((n - k) * (n - k - 1).choose (k - 1)) := by rw [hid1]
      _ = (n - k) * (nonnegSets x k).card * (n - k - 1).choose (k - 1) := by ring
  have hlin : k * negSets.card ≤ (n - k) * (nonnegSets x k).card :=
    Nat.le_of_mul_le_mul_right hmul hpos
  have hfinal : n * (n - 1).choose (k - 1) ≤ n * (nonnegSets x k).card := by
    calc n * (n - 1).choose (k - 1)
        = k * n.choose k := hid2
      _ = k * ((nonnegSets x k).card + negSets.card) := by rw [hpart]
      _ = k * (nonnegSets x k).card + k * negSets.card := by ring
      _ ≤ k * (nonnegSets x k).card + (n - k) * (nonnegSets x k).card := Nat.add_le_add_left hlin _
      _ = (k + (n - k)) * (nonnegSets x k).card := by ring
      _ = n * (nonnegSets x k).card := by rw [Nat.add_sub_of_le (by omega)]
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- Case `k = 1`. -/
lemma mms_k1 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose 0 ≤ (nonnegSets x 1).card := by
  rw [Nat.choose_zero_right]
  have hne : (univ : Finset (Fin n)).Nonempty := by
    have : NeZero n := ⟨by omega⟩
    exact Finset.univ_nonempty
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ x i := by
    by_contra h
    push Not at h
    have := Finset.sum_neg (fun i _ => h i) hne
    linarith
  refine Finset.card_pos.mpr ⟨{i}, ?_⟩
  rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ _, Finset.card_singleton i⟩, by simpa [ssum] using hi⟩

/-- Elementary direct proof for `k = 2` and `n ≥ 6`. -/
lemma mms_k2 {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (n - 1).choose 1 ≤ (nonnegSets x 2).card := by
  rw [Nat.choose_one_right]
  obtain ⟨e, he⟩ := exists_antitone_perm x
  rw [← nonnegSets_card_comp_equiv x e]
  set y := x ∘ e
  have : NeZero n := ⟨by omega⟩
  have hy_sum : 0 ≤ ∑ i, y i := by
    have : ∑ i, y i = ∑ i, x i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    linarith
  have hy_anti : Antitone y := he
  let P := (univ : Finset (Fin n)).filter (fun i => 0 ≤ y i)
  let Q := (univ : Finset (Fin n)).filter (fun i => y i < 0)
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [P, Q, Finset.mem_filter] at h1 h2
    linarith
  have hPQ_union : P ∪ Q = univ := by
    ext i
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt 0 (y i)
  have hPQ_card : P.card + Q.card = n := by
    rw [← Finset.card_union_of_disjoint hPQ_disj, hPQ_union, Finset.card_univ, Fintype.card_fin]
  have hsum_PQ : ∑ i ∈ P, y i + ∑ i ∈ Q, y i = ∑ i, y i := by
    rw [← Finset.sum_union hPQ_disj, hPQ_union]
  let i0 : Fin n := ⟨0, by omega⟩
  have h0_mem : i0 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    push Not at hlt
    have hall : ∀ i : Fin n, y i < 0 := fun i => lt_of_le_of_lt (hy_anti (Fin.zero_le i)) hlt
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    have := Finset.sum_neg (fun i _ => hall i) hne
    linarith
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨i0, h0_mem⟩
  let S1_good := ((univ : Finset (Fin n)).erase i0).filter (fun j => 0 ≤ y i0 + y j)
  let S1_bad := ((univ : Finset (Fin n)).erase i0).filter (fun j => y i0 + y j < 0)
  have hS1_part : S1_good.card + S1_bad.card = n - 1 := by
    have hd : Disjoint S1_good S1_bad := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S1_good, S1_bad, Finset.mem_filter] at h1 h2; linarith
    have hu : S1_good ∪ S1_bad = (univ : Finset (Fin n)).erase i0 := by
      ext j; simp only [S1_good, S1_bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt 0 (y i0 + y j) with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  let fam1 := S1_good.image (fun j => ({i0, j} : Finset (Fin n)))
  let fam2 := (P.erase i0).powersetCard 2
  have hfam1_sub : fam1 ⊆ nonnegSets y 2 := by
    intro S hS
    simp only [fam1, Finset.mem_image] at hS
    obtain ⟨j, hj, rfl⟩ := hS
    simp only [S1_good, Finset.mem_filter, Finset.mem_erase] at hj
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hj.1.1.symm⟩, ?_⟩
    simp only [ssum]
    rw [Finset.sum_pair hj.1.1.symm]
    exact hj.2
  have hfam2_sub : fam2 ⊆ nonnegSets y 2 := by
    intro S hS
    simp only [fam2, Finset.mem_powersetCard] at hS
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hS.2⟩, ?_⟩
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hjP := Finset.mem_of_mem_erase (hS.1 hj)
    exact (Finset.mem_filter.mp hjP).2
  have hfam12_disj : Disjoint fam1 fam2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [fam1, Finset.mem_image] at h1
    obtain ⟨j, _, rfl⟩ := h1
    simp only [fam2, Finset.mem_powersetCard] at h2
    have := h2.1 (Finset.mem_insert_self i0 {j})
    exact (Finset.mem_erase.mp this).1 rfl
  have hfam1_card : fam1.card = S1_good.card := by
    refine Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq => ?_)
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [S1_good, Finset.mem_filter, Finset.mem_erase] at hj₁ hj₂
    have hmem : j₁ ∈ ({i0, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hj₁.1.1
  have hfam2_card : fam2.card = (P.card - 1).choose 2 := by
    simp [fam2, Finset.card_powersetCard, Finset.card_erase_of_mem h0_mem]
  by_cases hbad0 : S1_bad.card = 0
  · have h1 : n - 1 ≤ fam1.card := by omega
    exact h1.trans (Finset.card_le_card hfam1_sub)
  have hbad_sub_Q : S1_bad ⊆ Q := by
    intro j hj
    simp only [S1_bad, Finset.mem_filter] at hj
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : 0 ≤ y i0 := (Finset.mem_filter.mp h0_mem).2
    linarith
  have hy0_pos : 0 < y i0 := by
    by_contra hle
    push Not at hle
    have hy0_eq : y i0 = 0 := le_antisymm hle (Finset.mem_filter.mp h0_mem).2
    have hP0 : ∀ i ∈ P, y i = 0 := fun i hi =>
      le_antisymm (hy0_eq ▸ hy_anti (Fin.zero_le i)) (Finset.mem_filter.mp hi).2
    have hsumP : ∑ i ∈ P, y i = 0 := Finset.sum_eq_zero hP0
    have hQne : Q.Nonempty := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      exact ⟨j, hbad_sub_Q hj⟩
    have hsumQ : ∑ i ∈ Q, y i < 0 := Finset.sum_neg (fun i hi => (Finset.mem_filter.mp hi).2) hQne
    linarith
  have hbad_lt_P : S1_bad.card < P.card := by
    have h1 : (S1_bad.card : ℝ) * y i0 < ∑ j ∈ S1_bad, (-y j) := by
      have hne : S1_bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      calc (S1_bad.card : ℝ) * y i0 = ∑ _j ∈ S1_bad, y i0 := by simp
        _ < ∑ j ∈ S1_bad, (-y j) := by
            refine Finset.sum_lt_sum_of_nonempty hne (fun j hj => ?_)
            have := (Finset.mem_filter.mp hj).2
            linarith
    have h2 : ∑ j ∈ S1_bad, (-y j) ≤ ∑ j ∈ Q, (-y j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hbad_sub_Q (fun j hj _ => ?_)
      have := (Finset.mem_filter.mp hj).2
      linarith
    have h3 : ∑ j ∈ Q, (-y j) ≤ ∑ i ∈ P, y i := by
      rw [Finset.sum_neg_distrib]
      linarith
    have h4 : ∑ i ∈ P, y i ≤ (P.card : ℝ) * y i0 := by
      calc ∑ i ∈ P, y i ≤ ∑ _i ∈ P, y i0 := Finset.sum_le_sum (fun i _ => hy_anti (Fin.zero_le i))
        _ = (P.card : ℝ) * y i0 := by simp
    have hlt : (S1_bad.card : ℝ) * y i0 < (P.card : ℝ) * y i0 := by linarith
    have hlt' : (S1_bad.card : ℝ) < (P.card : ℝ) := by nlinarith
    exact_mod_cast hlt'
  by_cases hcover : S1_bad.card ≤ (P.card - 1).choose 2
  · have htot : n - 1 ≤ (fam1 ∪ fam2).card := by
      rw [Finset.card_union_of_disjoint hfam12_disj, hfam1_card, hfam2_card]
      omega
    exact htot.trans (Finset.card_le_card (Finset.union_subset hfam1_sub hfam2_sub))
  have hP_le3 : P.card ≤ 3 := by
    by_contra h4
    push Not at h4
    set r := P.card - 1
    have hr : 3 ≤ r := by omega
    have hr1 : 2 ≤ r - 1 := by omega
    have h2 : r.choose 2 * 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
    have : r ≤ r.choose 2 := by nlinarith
    omega
  have hS1_eq : S1_bad.card = P.card - 1 := by
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · omega
    · rw [hP3] at hcover
      norm_num at hcover
      omega
  have hP_ge2 : 2 ≤ P.card := by omega
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hi1_mem : i1 ∈ P := by
    by_contra hnot
    have hsub : P ⊆ {i0} := by
      intro j hj
      simp only [Finset.mem_singleton]
      by_contra hne
      have hge : i1 ≤ j := by
        change 1 ≤ j.val
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hlt : y i1 < 0 := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      have hj0 : 0 ≤ y j := (Finset.mem_filter.mp hj).2
      have := hy_anti hge
      linarith
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hQS_pos : 0 < (Q \ S1_bad).card := by
    have := Finset.card_sdiff_add_card_eq_card hbad_sub_Q
    omega
  obtain ⟨jstar, hjstar_mem⟩ := Finset.card_pos.mp hQS_pos
  have hjstar_Q : jstar ∈ Q := (Finset.mem_sdiff.mp hjstar_mem).1
  have hjstar_not_P : jstar ∉ P := Finset.disjoint_right.mp hPQ_disj hjstar_Q
  have hne_i1_jstar : i1 ≠ jstar := fun h => hjstar_not_P (h ▸ hi1_mem)
  have hne_i0_jstar : i0 ≠ jstar := fun h => hjstar_not_P (h ▸ h0_mem)
  have hjstar_good : 0 ≤ y i1 + y jstar := by
    have hS1_gt : (S1_bad.card : ℝ) * y i0 < ∑ j ∈ S1_bad, (-y j) := by
      have hne : S1_bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      calc (S1_bad.card : ℝ) * y i0 = ∑ _j ∈ S1_bad, y i0 := by simp
        _ < ∑ j ∈ S1_bad, (-y j) := Finset.sum_lt_sum_of_nonempty hne (fun j hj => by
            have := (Finset.mem_filter.mp hj).2; linarith)
    have hQ_split : ∑ j ∈ Q, (-y j) = ∑ j ∈ S1_bad, (-y j) + ∑ j ∈ Q \ S1_bad, (-y j) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbad_sub_Q]
    have hrem_ge : -y jstar ≤ ∑ j ∈ Q \ S1_bad, (-y j) := by
      refine Finset.single_le_sum (f := fun j => -y j) (fun j hj => ?_) hjstar_mem
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      linarith
    have hsum_le : ∑ j ∈ Q, (-y j) ≤ ∑ i ∈ P, y i := by
      rw [Finset.sum_neg_distrib]; linarith
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · have hP_eq : P = {i0, i1} := by
        have hsub : ({i0, i1} : Finset (Fin n)) ⊆ P := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne01, hP2])).symm
      have hsumP : ∑ i ∈ P, y i = y i0 + y i1 := by rw [hP_eq, Finset.sum_pair hne01]
      have hbad1 : S1_bad.card = 1 := by omega
      rw [hbad1] at hS1_gt
      simp only [Nat.cast_one, one_mul] at hS1_gt
      linarith
    · let i2 : Fin n := ⟨2, by omega⟩
      have hne02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hi2_mem : i2 ∈ P := by
        by_contra hnot
        have hsub : P ⊆ {i0, i1} := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          push Not at hne
          have hge : i2 ≤ j := by
            change 2 ≤ j.val
            have h0' : j.val ≠ 0 := fun h => hne.1 (Fin.ext h)
            have h1' : j.val ≠ 1 := fun h => hne.2 (Fin.ext h)
            omega
          have hlt : y i2 < 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hj0 : 0 ≤ y j := (Finset.mem_filter.mp hj).2
          have := hy_anti hge
          linarith
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne01] at this
        omega
      have hP_eq : P = {i0, i1, i2} := by
        have hsub : ({i0, i1, i2} : Finset (Fin n)) ⊆ P := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hcard3 : ({i0, i1, i2} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
          simp [hne01, hne02]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hP3])).symm
      have hsumP : ∑ i ∈ P, y i = y i0 + y i1 + y i2 := by
        rw [hP_eq, Finset.sum_insert, Finset.sum_pair hne12]
        · ring
        · simp [hne01, hne02]
      have hbad2 : S1_bad.card = 2 := by omega
      rw [hbad2] at hS1_gt
      have hy2_le_y0 : y i2 ≤ y i0 := hy_anti (Fin.zero_le i2)
      simp only [Nat.cast_ofNat] at hS1_gt
      linarith
  let extra : Finset (Fin n) := {i1, jstar}
  have hextra_mem : extra ∈ nonnegSets y 2 := by
    rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne_i1_jstar⟩, ?_⟩
    simp only [ssum, extra]
    rw [Finset.sum_pair hne_i1_jstar]
    exact hjstar_good
  have hextra_not1 : extra ∉ fam1 := by
    intro h
    simp only [fam1, Finset.mem_image] at h
    obtain ⟨j, _, heq⟩ := h
    have hi0_in : i0 ∈ extra := heq ▸ Finset.mem_insert_self i0 {j}
    simp only [extra, Finset.mem_insert, Finset.mem_singleton] at hi0_in
    rcases hi0_in with h1 | h2
    · exact hne01 h1
    · exact hne_i0_jstar h2
  have hextra_not2 : extra ∉ fam2 := by
    intro h
    simp only [fam2, Finset.mem_powersetCard] at h
    have hj_in : jstar ∈ P.erase i0 := h.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self jstar))
    exact hjstar_not_P (Finset.mem_of_mem_erase hj_in)
  have hextra_not : extra ∉ fam1 ∪ fam2 := by
    simp [Finset.mem_union, hextra_not1, hextra_not2]
  have hsub : insert extra (fam1 ∪ fam2) ⊆ nonnegSets y 2 :=
    Finset.insert_subset_iff.mpr ⟨hextra_mem, Finset.union_subset hfam1_sub hfam2_sub⟩
  have hcard_ins : (insert extra (fam1 ∪ fam2)).card = fam1.card + fam2.card + 1 := by
    rw [Finset.card_insert_of_notMem hextra_not, Finset.card_union_of_disjoint hfam12_disj]
  have hfin : n - 1 ≤ (insert extra (fam1 ∪ fam2)).card := by
    rw [hcard_ins, hfam1_card, hfam2_card]
    rcases (show P.card = 2 ∨ P.card = 3 by omega) with hP2 | hP3
    · rw [hP2] at hS1_eq ⊢; omega
    · rw [hP3] at hS1_eq ⊢; norm_num at hS1_eq ⊢; omega
  exact hfin.trans (Finset.card_le_card hsub)

/- ### Section 2: Normalization of weights and basic moment identities -/

/-- The parameter `λ(N, k) = k(N - k) / (N(N - 1))`. -/
noncomputable def lam (N k : ℕ) : ℝ :=
  ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Average of a real-valued function over `kSets N k`. -/
noncomputable def avgK (N k : ℕ) (f : Finset (Fin N) → ℝ) : ℝ :=
  (∑ S ∈ kSets N k, f S) / (N.choose k : ℝ)

/-- Normalized weight vector of length `N` for `k`-subset sums (Section 3 of Fan-Chen). -/
structure NormWeights (N k : ℕ) where
  x : Fin N → ℝ
  hk : 1 ≤ k
  hkN : k < N
  hsum : ∑ i, x i = 0
  hmax : ∀ i, x i ≤ x ⟨0, by omega⟩
  hnonzero : ∀ S ∈ kSets N k, ssum x S ≠ 0
  hnorm : avgK N k (fun S => max (ssum x S) 0) = lam N k

lemma lam_pos {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 0 < lam N k := by
  unfold lam
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkN
    linarith
  have h3 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  positivity

/-- Number of `k`-sets containing a fixed element `j`. -/
lemma card_kSets_mem {N k : ℕ} (hk : 1 ≤ k) (_hkN : k ≤ N) (j : Fin N) :
    ((kSets N k).filter (fun S => j ∈ S)).card = (N - 1).choose (k - 1) := by
  have hbij : ((kSets N k).filter (fun S => j ∈ S)).card =
      (((univ : Finset (Fin N)).erase j).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun S _ => S.erase j) ?_ ?_ ?_
    · intro S hS
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ a⟩, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
    · intro R hR
      simp only [Finset.mem_powersetCard] at hR
      have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
      refine ⟨insert j R, ?_, Finset.erase_insert hjR⟩
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j R⟩
      rw [Finset.card_insert_of_notMem hjR, hR.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- Number of `k`-sets containing two distinct fixed elements `i ≠ j`. -/
lemma card_kSets_mem_pair {N k : ℕ} (hk : 2 ≤ k) (_hkN : k ≤ N) {i j : Fin N} (hne : i ≠ j) :
    ((kSets N k).filter (fun S => i ∈ S ∧ j ∈ S)).card = (N - 2).choose (k - 2) := by
  have hbij : ((kSets N k).filter (fun S => i ∈ S ∧ j ∈ S)).card =
      ((((univ : Finset (Fin N)).erase i).erase j).powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_
    · intro S hS
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩
      · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hS.2.2⟩
        rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hS.2.1, hS.1.2]
        omega
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have hj1 : j ∈ S₁.erase i := Finset.mem_erase.mpr ⟨hne.symm, h1.2⟩
      have hj2 : j ∈ S₂.erase i := Finset.mem_erase.mpr ⟨hne.symm, h2.2⟩
      have heq1 : S₁.erase i = S₂.erase i := by
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, h]
      rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, heq1]
    · intro R hR
      simp only [Finset.mem_powersetCard] at hR
      have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
      have hiR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hR.1 h)).2).1 rfl
      refine ⟨insert i (insert j R), ?_, ?_⟩
      · simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard]
        have hi_ins : i ∉ insert j R := by simp [hne, hiR]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjR, hR.2]
        omega
      · have hi_ins : i ∉ insert j R := by simp [hne, hiR]
        rw [Finset.erase_insert hi_ins, Finset.erase_insert hjR]
  rw [hbij, Finset.card_powersetCard]
  have hj_in : j ∈ (univ : Finset (Fin N)).erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Expectation of `F = ssum x S` is `(k / N) * ∑ i, x i`. -/
lemma avgK_ssum {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (x : Fin N → ℝ) :
    avgK N k (ssum x) = ((k : ℝ) / (N : ℝ)) * ∑ i, x i := by
  have hsum : ∑ S ∈ kSets N k, ssum x S = ((N - 1).choose (k - 1) : ℝ) * ∑ i, x i := by
    simp only [ssum]
    calc ∑ S ∈ kSets N k, ∑ i ∈ S, x i
        = ∑ S ∈ kSets N k, ∑ i : Fin N, if i ∈ S then x i else 0 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin N, ∑ S ∈ kSets N k, if i ∈ S then x i else 0 := Finset.sum_comm
      _ = ∑ i : Fin N, (((kSets N k).filter (fun S => i ∈ S)).card : ℝ) * x i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin N, ((N - 1).choose (k - 1) : ℝ) * x i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [card_kSets_mem hk hkN i])
      _ = ((N - 1).choose (k - 1) : ℝ) * ∑ i, x i := by rw [← Finset.mul_sum]
  unfold avgK
  rw [hsum]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hC_ne : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkN).ne'
  have hid : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  field_simp [hN_ne, hC_ne]
  linear_combination (∑ i, x i) * hid

/-- For centered weights (`∑ x = 0`), `E[F * 1_{j ∈ S}] = lam N k * x j`. -/
lemma avgK_ssum_indicator {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (j : Fin N) :
    avgK N k (fun S => if j ∈ S then ssum x S else 0) = lam N k * x j := by
  have hC_ne : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N)).ne'
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNm1_ne : ((N : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : ∑ S ∈ kSets N 1, (if j ∈ S then ssum x S else 0) = x j := by
      rw [Finset.sum_eq_single ({j} : Finset (Fin N))]
      · simp [ssum]
      · intro S hS hne
        simp only [kSets, Finset.mem_powersetCard] at hS
        have hjS : j ∉ S := by
          intro hj
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
          have : j = a := Finset.mem_singleton.mp hj
          exact hne (by subst this; rfl)
        simp [hjS]
      · intro habs
        exact absurd (by simp [kSets, Finset.mem_powersetCard]) habs
    unfold avgK lam
    rw [h1, Nat.choose_one_right]
    field_simp [hN_ne, hNm1_ne]
    simp
  · have hk2 : 2 ≤ k := by omega
    have hsum_j : ∑ i ∈ (univ : Finset (Fin N)).erase j, x i = -x j := by
      have := Finset.add_sum_erase (univ : Finset (Fin N)) x (Finset.mem_univ j)
      linarith
    have hsum : ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0) =
        (((N - 1).choose (k - 1) : ℝ) - ((N - 2).choose (k - 2) : ℝ)) * x j := by
      calc ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0)
          = ∑ S ∈ (kSets N k).filter (fun S => j ∈ S), ∑ i ∈ S, x i := by
              rw [← Finset.sum_filter]; rfl
        _ = ∑ S ∈ (kSets N k).filter (fun S => j ∈ S),
              (x j + ∑ i ∈ (univ : Finset (Fin N)).erase j, if i ∈ S then x i else 0) := by
              refine Finset.sum_congr rfl (fun S hS => ?_)
              have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
              rw [← Finset.add_sum_erase S x hjS]
              congr 1
              rw [Finset.sum_ite_mem]
              congr 1
              ext a
              simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        _ = (((kSets N k).filter (fun S => j ∈ S)).card : ℝ) * x j +
            ∑ i ∈ (univ : Finset (Fin N)).erase j,
              ∑ S ∈ (kSets N k).filter (fun S => j ∈ S), if i ∈ S then x i else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        _ = ((N - 1).choose (k - 1) : ℝ) * x j +
            ∑ i ∈ (univ : Finset (Fin N)).erase j, ((N - 2).choose (k - 2) : ℝ) * x i := by
              rw [card_kSets_mem hk (by omega) j]
              congr 1
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hfilt : ((kSets N k).filter (fun S => j ∈ S)).filter (fun S => i ∈ S) =
                  (kSets N k).filter (fun S => i ∈ S ∧ j ∈ S) := by
                ext S; simp only [Finset.mem_filter]; tauto
              rw [hfilt, card_kSets_mem_pair hk2 (by omega) hne]
        _ = ((N - 1).choose (k - 1) : ℝ) * x j + ((N - 2).choose (k - 2) : ℝ) * (-x j) := by
              rw [← Finset.mul_sum, hsum_j]
        _ = (((N - 1).choose (k - 1) : ℝ) - ((N - 2).choose (k - 2) : ℝ)) * x j := by ring
    unfold avgK lam
    rw [hsum]
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have h1 : N - 1 + 1 = N := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      exact_mod_cast hnat
    have hid2 : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) =
        ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
      have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
        have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
        have h1 : N - 2 + 1 = N - 1 := by omega
        have h2 : k - 2 + 1 = k - 1 := by omega
        rw [h1, h2] at this; linarith
      have hcast : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
          ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      simpa using hcast
    field_simp [hC_ne, hN_ne, hNm1_ne]
    linear_combination x j * ((N : ℝ) - (k : ℝ)) * hid1 - x j * (N : ℝ) * hid2

/-- Second moment identity (3.1): `E[F^2] = lam N k * ∑ i, x_i^2` when `∑ x = 0`. -/
lemma avgK_ssum_sq {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    avgK N k (fun S => (ssum x S) ^ 2) = lam N k * ∑ i, (x i) ^ 2 := by
  have h1 : avgK N k (fun S => (ssum x S) ^ 2) =
      ∑ j : Fin N, x j * avgK N k (fun S => if j ∈ S then ssum x S else 0) := by
    unfold avgK
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    calc ∑ S ∈ kSets N k, (ssum x S) ^ 2
        = ∑ S ∈ kSets N k, ∑ j : Fin N, x j * (if j ∈ S then ssum x S else 0) := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            have hmul : (ssum x S) ^ 2 = (∑ j ∈ S, x j) * ssum x S := by rw [sq]; rfl
            rw [hmul, Finset.sum_mul]
            calc ∑ j ∈ S, x j * ssum x S
                = ∑ j ∈ (univ : Finset (Fin N)) ∩ S, x j * ssum x S := by rw [Finset.univ_inter]
              _ = ∑ j : Fin N, if j ∈ S then x j * ssum x S else 0 := (Finset.sum_ite_mem _ _ _).symm
              _ = ∑ j : Fin N, x j * (if j ∈ S then ssum x S else 0) :=
                    Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      _ = ∑ j : Fin N, ∑ S ∈ kSets N k, x j * (if j ∈ S then ssum x S else 0) := Finset.sum_comm
      _ = ∑ j : Fin N, x j * ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0) := by
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum ..).symm)
  rw [h1]
  calc ∑ j : Fin N, x j * avgK N k (fun S => if j ∈ S then ssum x S else 0)
      = ∑ j : Fin N, x j * (lam N k * x j) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [avgK_ssum_indicator hk hkN hx j])
    _ = lam N k * ∑ j : Fin N, (x j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Basic properties of normalized weights. -/
lemma NormWeights.avgK_neg_eq {N k : ℕ} (W : NormWeights N k) :
    avgK N k (fun S => max (-ssum W.x S) 0) = lam N k := by
  have h0 : avgK N k (ssum W.x) = 0 := by
    rw [avgK_ssum W.hk (le_of_lt W.hkN) W.x, W.hsum, mul_zero]
  have hdiff : avgK N k (fun S => max (ssum W.x S) 0) -
      avgK N k (fun S => max (-ssum W.x S) 0) = avgK N k (ssum W.x) := by
    unfold avgK
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · simp [max_eq_left h, max_eq_right (by linarith : -ssum W.x S ≤ 0)]
    · simp [max_eq_right (le_of_lt h), max_eq_left (by linarith : 0 ≤ -ssum W.x S)]
  linarith [W.hnorm]

lemma NormWeights.abs_le_one {N k : ℕ} (W : NormWeights N k) (j : Fin N) :
    |W.x j| ≤ 1 := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  have hind := avgK_ssum_indicator W.hk W.hkN W.hsum j
  have hub : lam N k * W.x j ≤ lam N k := by
    rw [← hind, ← W.hnorm]
    unfold avgK
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
    refine Finset.sum_le_sum (fun S _ => ?_)
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlb : -lam N k ≤ lam N k * W.x j := by
    rw [← hind, ← W.avgK_neg_eq]
    unfold avgK
    rw [← neg_div, ← Finset.sum_neg_distrib]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
    refine Finset.sum_le_sum (fun S _ => ?_)
    split_ifs
    · have := le_max_left (-ssum W.x S) 0; linarith
    · have := le_max_right (-ssum W.x S) 0; linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma NormWeights.x0_pos {N k : ℕ} (W : NormWeights N k) :
    0 < W.x ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ := by
  by_contra hle
  push Not at hle
  have hall : ∀ i : Fin N, W.x i ≤ 0 := fun i => (W.hmax i).trans hle
  have hzero : ∀ i : Fin N, W.x i = 0 := by
    intro i
    by_contra hne
    have hlt : W.x i < 0 := lt_of_le_of_ne (hall i) hne
    have hsum_neg : ∑ j : Fin N, W.x j < 0 := by
      have := Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
      simpa using this
    linarith [W.hsum]
  have hS0 : ∃ S ∈ kSets N k, True := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by
      simp [le_of_lt W.hkN])
    exact ⟨S, Finset.mem_powersetCard.mpr hS, trivial⟩
  obtain ⟨S, hS, _⟩ := hS0
  have hss0 : ssum W.x S = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
  exact W.hnonzero S hS hss0

/-- Normalization lemma (Section 3 of Fan-Chen): given any `x : Fin N → ℝ` with `∑ x ≥ 0`
and `x 0` maximal, there exist normalized weights `W : NormWeights N k` whose negative star
sets include all original negative star sets and whose positive non-star sets are contained
in the original nonnegative non-star sets. -/
lemma exists_normWeights {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    (x : Fin N → ℝ) (hx : 0 ≤ ∑ i, x i) (hmax : ∀ i, x i ≤ x ⟨0, by omega⟩) :
    ∃ W : NormWeights N k,
      (∀ S ∈ kSets N k, ⟨0, by omega⟩ ∈ S → ssum x S < 0 → ssum W.x S < 0) ∧
      (∀ S ∈ kSets N k, ⟨0, by omega⟩ ∉ S → 0 < ssum W.x S → 0 ≤ ssum x S) ∧
      (∀ S ∈ kSets N k, 0 < ssum W.x S → 0 ≤ ssum x S) := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let xbar : ℝ := (∑ i, x i) / (N : ℝ)
  have hxbar_nonneg : 0 ≤ xbar := div_nonneg hx (le_of_lt hN_pos)
  let x' : Fin N → ℝ := fun i => x i - xbar
  have hx'_sum : ∑ i, x' i = 0 := by
    simp only [x', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, xbar]
    field_simp [hN_pos.ne']
    ring
  have hx'_le : ∀ S ∈ kSets N k, ssum x' S ≤ ssum x S := by
    intro S hS
    simp only [ssum, x', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [hcard]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hx'_max : ∀ i, x' i ≤ x' i0 := fun i => sub_le_sub_right (hmax i) xbar
  let nz := (kSets N k).filter (fun S => ssum x' S ≠ 0)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ nz, (N : ℝ) * δ < |ssum x' S| := by
    by_cases hne : nz.Nonempty
    · obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image nz (fun S => |ssum x' S|) hne
      have hpos0 : 0 < |ssum x' S0| := abs_pos.mpr (Finset.mem_filter.mp hS0).2
      refine ⟨|ssum x' S0| / (2 * (N : ℝ)), by positivity, fun S hS => ?_⟩
      have hle : |ssum x' S0| ≤ |ssum x' S| := hmin S hS
      have : (N : ℝ) * (|ssum x' S0| / (2 * (N : ℝ))) = |ssum x' S0| / 2 := by
        field_simp [hN_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun S hS => absurd ⟨S, hS⟩ hne⟩
  let y : Fin N → ℝ := fun i => if i = i0 then x' i0 + ((N : ℝ) - 1) * δ else x' i - δ
  have hy_sum : ∑ i, y i = 0 := by
    have h1 : ∑ i : Fin N, y i = y i0 + ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i :=
      (Finset.add_sum_erase univ y (Finset.mem_univ i0)).symm
    have h2 : ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i =
        (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) - ((N : ℝ) - 1) * δ := by
      calc ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i
          = ∑ i ∈ (univ : Finset (Fin N)).erase i0, (x' i - δ) := by
              refine Finset.sum_congr rfl (fun i hi => by simp [y, (Finset.mem_erase.mp hi).1])
        _ = (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) -
            (((univ : Finset (Fin N)).erase i0).card : ℝ) * δ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) - ((N : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h3 : x' i0 + ∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i = 0 := by
      rw [Finset.add_sum_erase univ x' (Finset.mem_univ i0)]; exact hx'_sum
    rw [h1, h2]
    simp only [y, ↓reduceIte]
    linarith
  have hy_max : ∀ i, y i ≤ y i0 := by
    intro i
    by_cases hi : i = i0
    · subst hi; exact le_rfl
    · simp only [y, hi, ↓reduceIte]
      have := hx'_max i
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      nlinarith
  have hy_ssum_in : ∀ S ∈ kSets N k, i0 ∈ S → ssum y S = ssum x' S + ((N : ℝ) - (k : ℝ)) * δ := by
    intro S hS hi0
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [ssum]
    rw [← Finset.add_sum_erase S y hi0, ← Finset.add_sum_erase S x' hi0]
    have hrest : ∑ i ∈ S.erase i0, y i = (∑ i ∈ S.erase i0, x' i) - ((k : ℝ) - 1) * δ := by
      calc ∑ i ∈ S.erase i0, y i
          = ∑ i ∈ S.erase i0, (x' i - δ) := by
              refine Finset.sum_congr rfl (fun i hi => by simp [y, (Finset.mem_erase.mp hi).1])
        _ = (∑ i ∈ S.erase i0, x' i) - ((S.erase i0).card : ℝ) * δ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i ∈ S.erase i0, x' i) - ((k : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem hi0, hcard, Nat.cast_sub hk, Nat.cast_one]
    rw [hrest]
    simp only [y, ↓reduceIte]
    ring
  have hy_ssum_out : ∀ S ∈ kSets N k, i0 ∉ S → ssum y S = ssum x' S - (k : ℝ) * δ := by
    intro S hS hi0
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [ssum]
    calc ∑ i ∈ S, y i = ∑ i ∈ S, (x' i - δ) := by
            refine Finset.sum_congr rfl (fun i hi => by
              have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
              simp [y, hne])
      _ = (∑ i ∈ S, x' i) - (S.card : ℝ) * δ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i ∈ S, x' i) - (k : ℝ) * δ := by rw [hcard]
  have hy_nonzero : ∀ S ∈ kSets N k, ssum y S ≠ 0 := by
    intro S hS
    have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hkN)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    by_cases hi0 : i0 ∈ S
    · rw [hy_ssum_in S hS hi0]
      by_cases hz : ssum x' S = 0
      · rw [hz, zero_add]; positivity
      · have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hz⟩)
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · rw [abs_of_neg hneg] at hlt
          have : ((N : ℝ) - (k : ℝ)) * δ < (N : ℝ) * δ := by nlinarith
          linarith
        · linarith [mul_pos hNk_pos hδ_pos]
    · rw [hy_ssum_out S hS hi0]
      by_cases hz : ssum x' S = 0
      · rw [hz, zero_sub]; linarith [mul_pos hk_pos hδ_pos]
      · have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hz⟩)
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · linarith [mul_pos hk_pos hδ_pos]
        · rw [abs_of_pos hpos] at hlt
          have : (k : ℝ) * δ < (N : ℝ) * δ := by nlinarith
          linarith
  let M : ℝ := avgK N k (fun S => max (ssum y S) 0)
  have hM_pos : 0 < M := by
    have h0 : avgK N k (ssum y) = 0 := by
      rw [avgK_ssum hk (by omega) y, hy_sum, mul_zero]
    have hne : (kSets N k).Nonempty := by
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by
        simp; omega)
      exact ⟨S, Finset.mem_powersetCard.mpr hS⟩
    obtain ⟨Spos, hSpos, hgt⟩ : ∃ S ∈ kSets N k, 0 < ssum y S := by
      by_contra hall
      push Not at hall
      have hneg : ∀ S ∈ kSets N k, ssum y S < 0 := fun S hS =>
        lt_of_le_of_ne (hall S hS) (hy_nonzero S hS)
      have hsum_neg : ∑ S ∈ kSets N k, ssum y S < 0 := Finset.sum_neg hneg hne
      have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
      have : avgK N k (ssum y) < 0 := div_neg_of_neg_of_pos hsum_neg hC_pos
      linarith
    have hsum_pos : 0 < ∑ S ∈ kSets N k, max (ssum y S) 0 := by
      calc (0 : ℝ) < max (ssum y Spos) 0 := lt_of_lt_of_le hgt (le_max_left _ _)
        _ ≤ ∑ S ∈ kSets N k, max (ssum y S) 0 :=
            Finset.single_le_sum (fun _ _ => le_max_right _ _) hSpos
    have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
    exact div_pos hsum_pos hC_pos
  let α : ℝ := lam N k / M
  have hα_pos : 0 < α := div_pos (lam_pos hk hkN) hM_pos
  let z : Fin N → ℝ := fun i => α * y i
  have hz_ssum : ∀ S, ssum z S = α * ssum y S := fun S => by
    simp only [ssum, z, ← Finset.mul_sum]
  refine ⟨⟨z, hk, hkN, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [z, ← Finset.mul_sum, hy_sum, mul_zero]
  · intro i; exact mul_le_mul_of_nonneg_left (hy_max i) (le_of_lt hα_pos)
  · intro S hS; rw [hz_ssum]; exact mul_ne_zero hα_pos.ne' (hy_nonzero S hS)
  · unfold avgK
    have hsc : ∑ S ∈ kSets N k, max (ssum z S) 0 = α * ∑ S ∈ kSets N k, max (ssum y S) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [hz_ssum, mul_max_of_nonneg _ _ (le_of_lt hα_pos), mul_zero]
    rw [hsc, mul_div_assoc]
    change α * M = lam N k
    dsimp only [α]
    exact div_mul_cancel₀ _ hM_pos.ne'
  · intro S hS hi0 hneg
    rw [hz_ssum]
    refine mul_neg_of_pos_of_neg hα_pos ?_
    rw [hy_ssum_in S hS hi0]
    have hx'neg : ssum x' S < 0 := lt_of_le_of_lt (hx'_le S hS) hneg
    have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hx'neg.ne⟩)
    rw [abs_of_neg hx'neg] at hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith
  · intro S hS hi0 hpos
    rw [hz_ssum] at hpos
    have hypos : 0 < ssum y S := (mul_pos_iff_of_pos_left hα_pos).mp hpos
    rw [hy_ssum_out S hS hi0] at hypos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hx'pos : 0 < ssum x' S := by nlinarith
    linarith [hx'_le S hS]
  · intro S hS hpos
    rw [hz_ssum] at hpos
    have hypos : 0 < ssum y S := (mul_pos_iff_of_pos_left hα_pos).mp hpos
    by_cases hi0 : i0 ∈ S
    · rw [hy_ssum_in S hS hi0] at hypos
      have hx'nn : 0 ≤ ssum x' S := by
        by_contra hneg
        push Not at hneg
        have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hneg.ne⟩)
        rw [abs_of_neg hneg] at hlt
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        nlinarith
      linarith [hx'_le S hS]
    · rw [hy_ssum_out S hS hi0] at hypos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      nlinarith [hx'_le S hS]

/- ### Section 3: Spectral filtration bounds, operators P / U / K, Prop 2.1, Lemma 2.2 -/

/-- General spectral bound for a symmetric linear operator preserving a filtration
`V 0 ≤ V 1 ≤ ... ≤ V k = ⊤` on a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`. -/
lemma spectral_bound_of_filtration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hSym : ∀ u v, inner ℝ u (A v) = inner ℝ (A u) v)
    (k : ℕ) (V : ℕ → Submodule ℝ (EuclideanSpace ℝ ι)) (μ : ℕ → ℝ)
    (hMono : ∀ j, j < k → V j ≤ V (j + 1))
    (hTop : V k = ⊤)
    (hV0 : ∀ v ∈ V 0, A v = μ 0 • v)
    (hStep : ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ V j, A v - μ j • v ∈ V (j - 1)) :
    (∀ M : ℝ, (∀ j, 1 ≤ j → j ≤ k → μ j ≤ M) →
      ∀ v ∈ (V 0)ᗮ, inner ℝ v (A v) ≤ M * inner ℝ v v) ∧
    (∀ M : ℝ, (∀ j, 1 ≤ j → j ≤ k → (μ j) ^ 2 ≤ M) →
      ∀ v ∈ (V 0)ᗮ, inner ℝ (A v) (A v) ≤ M * inner ℝ v v) := by
  have hMonoLe : ∀ {a b}, a ≤ b → b ≤ k → V a ≤ V b := by
    intro a b hab hbk
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hMono m (by omega))
  have hPres : ∀ j, j ≤ k → ∀ v ∈ V j, A v ∈ V j := by
    intro j hj
    induction j with
    | zero =>
      intro v hv
      rw [hV0 v hv]
      exact (V 0).smul_mem (μ 0) hv
    | succ m _ =>
      intro v hv
      have hsub : A v - μ (m + 1) • v ∈ V m := hStep (m + 1) (by omega) hj v hv
      have hsub' : A v - μ (m + 1) • v ∈ V (m + 1) := hMono m (by omega) hsub
      have heq : A v = (A v - μ (m + 1) • v) + μ (m + 1) • v := by abel
      rw [heq]
      exact (V (m + 1)).add_mem hsub' ((V (m + 1)).smul_mem _ hv)
  have hEig : ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ V j, v ∈ (V (j - 1))ᗮ → A v = μ j • v := by
    intro j hj1 hjk v hvj hvperp
    have hmem1 : A v - μ j • v ∈ V (j - 1) := hStep j hj1 hjk v hvj
    have hmem2 : A v - μ j • v ∈ (V (j - 1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [inner_sub_right, inner_smul_right, hSym w v]
      have hAw : A w ∈ V (j - 1) := hPres (j - 1) (by omega) w hw
      have h1 : inner ℝ (A w) v = 0 := hvperp (A w) hAw
      have h2 : inner ℝ w v = 0 := hvperp w hw
      rw [h1, h2, mul_zero, sub_zero]
    have hzero : inner ℝ (A v - μ j • v) (A v - μ j • v) = 0 :=
      hmem2 _ hmem1
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hInd : ∀ j, j ≤ k →
      (∀ M : ℝ, (∀ i, 1 ≤ i → i ≤ j → μ i ≤ M) →
        ∀ v ∈ V j, v ∈ (V 0)ᗮ → inner ℝ v (A v) ≤ M * inner ℝ v v) ∧
      (∀ M : ℝ, (∀ i, 1 ≤ i → i ≤ j → (μ i) ^ 2 ≤ M) →
        ∀ v ∈ V j, v ∈ (V 0)ᗮ → inner ℝ (A v) (A v) ≤ M * inner ℝ v v) := by
    intro j hj
    induction j with
    | zero =>
      constructor <;> intro M _ v hv0 hvperp
      · have hvz : v = 0 := inner_self_eq_zero.mp (hvperp v hv0)
        simp [hvz]
      · have hvz : v = 0 := inner_self_eq_zero.mp (hvperp v hv0)
        simp [hvz]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have decomp : ∀ v ∈ V (m + 1), v ∈ (V 0)ᗮ →
          ∃ v₁ v₂, v = v₁ + v₂ ∧ v₁ ∈ V m ∧ v₁ ∈ (V 0)ᗮ ∧ v₂ ∈ (V m)ᗮ ∧ A v₂ = μ (m + 1) • v₂ := by
        intro v hv hv0
        have hsup : V m ⊔ (V m)ᗮ = ⊤ := (V m).isCompl_orthogonal.codisjoint.eq_top
        have hv_mem : v ∈ V m ⊔ (V m)ᗮ := hsup.symm ▸ Submodule.mem_top
        obtain ⟨v₁, hv₁_mem, v₂, hv₂_perp, hv_eq⟩ := Submodule.mem_sup.mp hv_mem
        have hv₂_eq : v₂ = v - v₁ := by rw [← hv_eq]; abel
        have hv₂_mem : v₂ ∈ V (m + 1) := by
          rw [hv₂_eq]; exact (V (m + 1)).sub_mem hv (hMono m (by omega) hv₁_mem)
        have hv₂_0 : v₂ ∈ (V 0)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          exact hv₂_perp w (hMonoLe (Nat.zero_le m) (by omega) hw)
        have hv₁_0 : v₁ ∈ (V 0)ᗮ := by
          have : v₁ = v - v₂ := by rw [← hv_eq]; abel
          rw [this]
          exact (V 0)ᗮ.sub_mem hv0 hv₂_0
        have hAv₂ : A v₂ = μ (m + 1) • v₂ := hEig (m + 1) (by omega) hj v₂ hv₂_mem hv₂_perp
        exact ⟨v₁, v₂, hv_eq.symm, hv₁_mem, hv₁_0, hv₂_perp, hAv₂⟩
      constructor
      · intro M hM v hv hv0
        obtain ⟨v₁, v₂, rfl, hv₁m, hv₁0, hv₂p, hAv₂⟩ := decomp v hv hv0
        have hAv₁m : A v₁ ∈ V m := hPres m (by omega) v₁ hv₁m
        have h12 : inner ℝ v₁ v₂ = 0 := hv₂p v₁ hv₁m
        have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm]; exact h12
        have hA12 : inner ℝ (A v₁) v₂ = 0 := hv₂p (A v₁) hAv₁m
        have h1A2 : inner ℝ v₁ (A v₂) = 0 := by rw [hAv₂, inner_smul_right, h12, mul_zero]
        have h2A1 : inner ℝ v₂ (A v₁) = 0 := by rw [real_inner_comm]; exact hA12
        have hvv : inner ℝ (v₁ + v₂) (v₁ + v₂) = inner ℝ v₁ v₁ + inner ℝ v₂ v₂ := by
          rw [inner_add_left, inner_add_right, inner_add_right, h12, h21]; ring
        have hvAv : inner ℝ (v₁ + v₂) (A (v₁ + v₂)) =
            inner ℝ v₁ (A v₁) + μ (m + 1) * inner ℝ v₂ v₂ := by
          rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1A2, h2A1, hAv₂,
            inner_smul_right]
          ring
        have hle1 : inner ℝ v₁ (A v₁) ≤ M * inner ℝ v₁ v₁ :=
          ih1 M (fun i hi1 him => hM i hi1 (by omega)) v₁ hv₁m hv₁0
        have hle2 : μ (m + 1) * inner ℝ v₂ v₂ ≤ M * inner ℝ v₂ v₂ :=
          mul_le_mul_of_nonneg_right (hM (m + 1) (by omega) le_rfl) real_inner_self_nonneg
        rw [hvAv, hvv]; linarith
      · intro M hM v hv hv0
        obtain ⟨v₁, v₂, rfl, hv₁m, hv₁0, hv₂p, hAv₂⟩ := decomp v hv hv0
        have hAv₁m : A v₁ ∈ V m := hPres m (by omega) v₁ hv₁m
        have h12 : inner ℝ v₁ v₂ = 0 := hv₂p v₁ hv₁m
        have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm]; exact h12
        have hA12 : inner ℝ (A v₁) (A v₂) = 0 := by
          rw [hAv₂, inner_smul_right, hv₂p (A v₁) hAv₁m, mul_zero]
        have hA21 : inner ℝ (A v₂) (A v₁) = 0 := by rw [real_inner_comm]; exact hA12
        have hvv : inner ℝ (v₁ + v₂) (v₁ + v₂) = inner ℝ v₁ v₁ + inner ℝ v₂ v₂ := by
          rw [inner_add_left, inner_add_right, inner_add_right, h12, h21]; ring
        have hAvAv : inner ℝ (A (v₁ + v₂)) (A (v₁ + v₂)) =
            inner ℝ (A v₁) (A v₁) + (μ (m + 1)) ^ 2 * inner ℝ v₂ v₂ := by
          rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA12, hA21, hAv₂,
            inner_smul_left, inner_smul_right]
          simp only [conj_trivial]; ring
        have hle1 : inner ℝ (A v₁) (A v₁) ≤ M * inner ℝ v₁ v₁ :=
          ih2 M (fun i hi1 him => hM i hi1 (by omega)) v₁ hv₁m hv₁0
        have hle2 : (μ (m + 1)) ^ 2 * inner ℝ v₂ v₂ ≤ M * inner ℝ v₂ v₂ :=
          mul_le_mul_of_nonneg_right (hM (m + 1) (by omega) le_rfl) real_inner_self_nonneg
        rw [hAvAv, hvv]; linarith
  obtain ⟨h1, h2⟩ := hInd k le_rfl
  exact ⟨fun M hM v hv0 => h1 M hM v (by rw [hTop]; trivial) hv0,
         fun M hM v hv0 => h2 M hM v (by rw [hTop]; trivial) hv0⟩

/-- Subtype of `k`-element subsets of `Fin N`. -/
abbrev KSet (N k : ℕ) := { S : Finset (Fin N) // S ∈ kSets N k }

/-- Indicator vector `e_H(T) = 1_{H ⊆ T}` in `EuclideanSpace ℝ (KSet N k)`. -/
noncomputable def eInd {N k : ℕ} (H : Finset (Fin N)) : EuclideanSpace ℝ (KSet N k) :=
  WithLp.toLp 2 (fun T : KSet N k => if H ⊆ T.1 then (1 : ℝ) else 0)

/-- Filtration `V_j = span { e_H : |H| ≤ j }` on `k`-sets of `Fin N`. -/
noncomputable def Vfilt (N k j : ℕ) : Submodule ℝ (EuclideanSpace ℝ (KSet N k)) :=
  Submodule.span ℝ { v | ∃ H : Finset (Fin N), H.card ≤ j ∧ v = eInd H }

lemma Vfilt_mono (N k : ℕ) {a b : ℕ} (hab : a ≤ b) : Vfilt N k a ≤ Vfilt N k b := by
  refine Submodule.span_mono ?_
  rintro v ⟨H, hH, rfl⟩
  exact ⟨H, hH.trans hab, rfl⟩

lemma Vfilt_top (N k : ℕ) : Vfilt N k k = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ S : KSet N k, v.ofLp S • eInd S.1 := by
    ext T
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      eInd]
    rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hne
      have hnsub : ¬ S.1 ⊆ T.1 := by
        intro hsub
        have hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        have hTc : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
        have heq : S.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hne (Subtype.ext heq)
      simp [hnsub]
    · intro h; exact absurd (Finset.mem_univ T) h
  rw [hv]
  refine Submodule.sum_mem _ (fun S _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.le, rfl⟩

lemma mem_Vfilt0_iff {N k : ℕ} (v : EuclideanSpace ℝ (KSet N k)) :
    v ∈ Vfilt N k 0 ↔ ∃ c : ℝ, v = c • eInd (∅ : Finset (Fin N)) := by
  have hset : { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ 0 ∧ w = eInd H } =
      {eInd (∅ : Finset (Fin N))} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero, Finset.card_eq_zero]
    constructor
    · rintro ⟨H, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨∅, rfl, rfl⟩
  rw [Vfilt, hset, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

lemma mem_Vfilt0_orth_iff {N k : ℕ} (v : EuclideanSpace ℝ (KSet N k)) :
    v ∈ (Vfilt N k 0)ᗮ ↔ ∑ T : KSet N k, v.ofLp T = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h0 := h (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
      Finset.empty_subset, ↓reduceIte, mul_one] at h0
    exact h0
  · intro hsum w hw
    obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff w).mp hw
    rw [inner_smul_left]
    simp only [conj_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      eInd, Finset.empty_subset, ↓reduceIte, mul_one]
    rw [hsum, mul_zero]

/-- Disjointness averaging operator `P` on `k`-sets of `Fin N` (`N ≥ 2k`). -/
noncomputable def opP (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) where
  toFun v := WithLp.toLp 2 (fun T : KSet N k =>
    (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ))
  map_add' u v := by
    ext T
    simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext T
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)

lemma opP_symm (N k : ℕ) (u v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u (opP N k v) = inner ℝ (opP N k u) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opP,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => ?_))
  by_cases h : Disjoint T.1 T'.1
  · simp [h, h.symm, mul_comm]
  · have h' : ¬ Disjoint T'.1 T.1 := fun hs => h hs.symm
    simp [h, h']

/-- The eigenvalue ratio `q_j = (k)_j / (N - k)_j = C(N - k - j, k - j) / C(N - k, k)`. -/
noncomputable def qEig (N k j : ℕ) : ℝ :=
  ((N - k - j).choose (k - j) : ℝ) / ((N - k).choose k : ℝ)

lemma qEig_zero {N k : ℕ} (h2k : 2 * k ≤ N) : qEig N k 0 = 1 := by
  unfold qEig
  have hpos : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  simp [div_self hpos]

lemma qEig_one {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    qEig N k 1 = (k : ℝ) / ((N : ℝ) - (k : ℝ)) := by
  unfold qEig
  have h1 : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
    have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
    have ha : N - k - 1 + 1 = N - k := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this; linarith
  have h1r : ((N : ℝ) - (k : ℝ)) * ((N - k - 1).choose (k - 1) : ℝ) =
      (k : ℝ) * ((N - k).choose k : ℝ) := by
    have hcast : ((N - k : ℕ) : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) =
        (k : ℝ) * ((N - k).choose k : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega : k ≤ N)] at hcast
  have hC : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have hNk : ((N : ℝ) - (k : ℝ)) ≠ 0 := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  field_simp [hC, hNk]
  linarith

lemma qEig_two {N k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k ≤ N) :
    qEig N k 2 = ((k : ℝ) * ((k : ℝ) - 1)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
  unfold qEig
  have h1 : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
    have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
    have ha : N - k - 1 + 1 = N - k := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this; linarith
  have h2 : (N - k - 1) * (N - k - 2).choose (k - 2) = (k - 1) * (N - k - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (N - k - 2) (k - 2)
    have ha : N - k - 2 + 1 = N - k - 1 := by omega
    have hb : k - 2 + 1 = k - 1 := by omega
    rw [ha, hb] at this; linarith
  have hprod : (N - k) * (N - k - 1) * (N - k - 2).choose (k - 2) =
      k * (k - 1) * (N - k).choose k := by
    calc (N - k) * (N - k - 1) * (N - k - 2).choose (k - 2)
        = (N - k) * ((N - k - 1) * (N - k - 2).choose (k - 2)) := by ring
      _ = (N - k) * ((k - 1) * (N - k - 1).choose (k - 1)) := by rw [h2]
      _ = (k - 1) * ((N - k) * (N - k - 1).choose (k - 1)) := by ring
      _ = (k - 1) * (k * (N - k).choose k) := by rw [h1]
      _ = k * (k - 1) * (N - k).choose k := by ring
  have hcast : ((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ) * ((N - k - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((N - k).choose k : ℝ) := by exact_mod_cast hprod
  rw [Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : 1 ≤ N - k),
      Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hC : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have hNk : ((N : ℝ) - (k : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ k))
  have hNk1 : ((N : ℝ) - (k : ℝ) - 1) ≠ 0 := by
    have hlt : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  field_simp [hC, hNk, hNk1]
  linarith

lemma qEig_nonneg (N k j : ℕ) : 0 ≤ qEig N k j := by
  unfold qEig; positivity

lemma qEig_antitone {N k : ℕ} (h2k : 2 * k ≤ N) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    qEig N k b ≤ qEig N k a := by
  unfold qEig
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnat : (N - k - b).choose (k - b) ≤ (N - k - a).choose (k - a) := by
    have hstep : ∀ j, j < k → (N - k - (j + 1)).choose (k - (j + 1)) ≤ (N - k - j).choose (k - j) := by
      intro j hj
      have h1 : (N - k - j) * (N - k - (j + 1)).choose (k - (j + 1)) =
          (k - j) * (N - k - j).choose (k - j) := by
        have := Nat.add_one_mul_choose_eq (N - k - (j + 1)) (k - (j + 1))
        have ha : N - k - (j + 1) + 1 = N - k - j := by omega
        have hb : k - (j + 1) + 1 = k - j := by omega
        rw [ha, hb] at this; linarith
      have h2 : k - j ≤ N - k - j := by omega
      have hpos : 0 < N - k - j := by omega
      have h3 : (N - k - j) * (N - k - (j + 1)).choose (k - (j + 1)) ≤
          (N - k - j) * (N - k - j).choose (k - j) := by
        rw [h1]; exact Nat.mul_le_mul_right _ h2
      exact Nat.le_of_mul_le_mul_left h3 hpos
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hstep m (by omega)).trans (ih (by omega) (by omega))
  exact_mod_cast hnat

/-- Action of `opP` on `eInd H` by inclusion-exclusion (Section 2 of Fan-Chen). -/
lemma opP_eInd {N k : ℕ} (_h2k : 2 * k ≤ N) (H : Finset (Fin N)) (hHk : H.card ≤ k) :
    opP N k (eInd H) = ∑ J ∈ H.powerset, (qEig N k H.card * (-1 : ℝ) ^ J.card) • eInd J := by
  ext T
  simp only [opP, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eInd]
  have hlhs : ∑ T' : KSet N k, (if Disjoint T.1 T'.1 then if H ⊆ T'.1 then (1 : ℝ) else 0 else 0) =
      if Disjoint H T.1 then ((N - k - H.card).choose (k - H.card) : ℝ) else 0 := by
    by_cases hdisj : Disjoint H T.1
    · rw [if_pos hdisj]
      have hfilt : (univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card =
          (N - k - H.card).choose (k - H.card) := by
        have hbij : (univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card =
            (((T.1 ∪ H)ᶜ : Finset (Fin N)).powersetCard (k - H.card)).card := by
          refine Finset.card_bij (fun T' _ => T'.1 \ H) ?_ ?_ ?_
          · intro T' hT'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT'
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro a ha
              rw [Finset.mem_sdiff] at ha
              rw [Finset.mem_compl, Finset.mem_union]
              push Not
              exact ⟨Finset.disjoint_right.mp hT'.1 ha.1, ha.2⟩
            · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'.2,
                (Finset.mem_powersetCard.mp T'.2).2]
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
            apply Subtype.ext
            rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, heq]
          · intro R hR
            rw [Finset.mem_powersetCard] at hR
            have hR_disj_H : Disjoint R H := by
              rw [Finset.disjoint_left]
              intro a ha
              have := Finset.mem_compl.mp (hR.1 ha)
              rw [Finset.mem_union] at this
              push Not at this
              exact this.2
            have hR_disj_T : Disjoint T.1 R := by
              rw [Finset.disjoint_right]
              intro a ha
              have := Finset.mem_compl.mp (hR.1 ha)
              rw [Finset.mem_union] at this
              push Not at this
              exact this.1
            have hRH_card : (R ∪ H).card = k := by
              rw [Finset.card_union_of_disjoint hR_disj_H, hR.2]
              omega
            refine ⟨⟨R ∪ H, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRH_card⟩⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Finset.disjoint_union_right.mpr ⟨hR_disj_T, hdisj.symm⟩, Finset.subset_union_right⟩
            · exact Finset.union_sdiff_cancel_right hR_disj_H
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj.symm, (Finset.mem_powersetCard.mp T.2).2]
        congr 1; omega
      calc ∑ T' : KSet N k, (if Disjoint T.1 T'.1 then if H ⊆ T'.1 then (1 : ℝ) else 0 else 0)
          = ∑ T' : KSet N k, if Disjoint T.1 T'.1 ∧ H ⊆ T'.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> tauto)
        _ = ((univ.filter (fun T' : KSet N k => Disjoint T.1 T'.1 ∧ H ⊆ T'.1)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((N - k - H.card).choose (k - H.card) : ℝ) := by rw [hfilt]
    · rw [if_neg hdisj]
      refine Finset.sum_eq_zero (fun T' _ => ?_)
      split_ifs with h1 h2
      · exfalso
        exact hdisj (Finset.disjoint_of_subset_left h2 h1.symm)
      · rfl
      · rfl
  have hrhs : ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
        (if J ⊆ T.1 then (1 : ℝ) else 0) =
      if Disjoint H T.1 then qEig N k H.card else 0 := by
    have h1 : ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
          (if J ⊆ T.1 then (1 : ℝ) else 0) =
        qEig N k H.card * ∑ J ∈ (H ∩ T.1).powerset, (-1 : ℝ) ^ J.card := by
      rw [Finset.mul_sum]
      calc ∑ J ∈ H.powerset, qEig N k H.card * (-1 : ℝ) ^ J.card *
              (if J ⊆ T.1 then (1 : ℝ) else 0)
          = ∑ J ∈ H.powerset, if J ⊆ T.1 then qEig N k H.card * (-1 : ℝ) ^ J.card else 0 := by
              refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)
        _ = ∑ J ∈ H.powerset.filter (fun J => J ⊆ T.1),
              qEig N k H.card * (-1 : ℝ) ^ J.card := (Finset.sum_filter _ _).symm
        _ = ∑ J ∈ (H ∩ T.1).powerset, qEig N k H.card * (-1 : ℝ) ^ J.card := by
              congr 1
              ext J
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    rw [h1]
    have hie : ∑ J ∈ (H ∩ T.1).powerset, (-1 : ℝ) ^ J.card =
        if H ∩ T.1 = ∅ then (1 : ℝ) else 0 := by
      by_cases hemp : H ∩ T.1 = ∅
      · simp [hemp]
      · rw [if_neg hemp]
        have hne : (H ∩ T.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbin : ∑ J ∈ (H ∩ T.1).powerset, ((-1 : ℝ) ^ J.card * (1 : ℝ) ^ ((H ∩ T.1).card - J.card)) =
            (-1 + 1 : ℝ) ^ (H ∩ T.1).card := by
          have h2 := Finset.sum_powerset_apply_card (x := H ∩ T.1)
            (f := fun j => (-1 : ℝ) ^ j * (1 : ℝ) ^ ((H ∩ T.1).card - j))
          rw [h2]
          simp only [nsmul_eq_mul, mul_comm ((#(H ∩ T.1)).choose _ : ℝ)]
          exact (add_pow (-1 : ℝ) 1 (H ∩ T.1).card).symm
        simp only [one_pow, mul_one, neg_add_cancel] at hbin
        rw [hbin, zero_pow hne.card_pos.ne']
    rw [hie]
    by_cases hdisj : Disjoint H T.1
    · have hemp : H ∩ T.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hdisj, hemp]
    · have hemp : H ∩ T.1 ≠ ∅ := fun h => hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
      simp [hdisj, hemp]
  rw [hlhs, hrhs]
  unfold qEig
  split_ifs <;> simp

lemma opP_filtration {N k : ℕ} (h2k : 2 * k ≤ N) :
    (∀ v ∈ Vfilt N k 0, opP N k v = (1 : ℝ) • v) ∧
    (∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ Vfilt N k j,
      opP N k v - ((-1 : ℝ) ^ j * qEig N k j) • v ∈ Vfilt N k (j - 1)) := by
  constructor
  · intro v hv
    obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff v).mp hv
    rw [map_smul, opP_eInd h2k ∅ (Nat.zero_le k)]
    simp [qEig_zero h2k]
  · intro j hj1 hjk v hv
    let L : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
      opP N k - ((-1 : ℝ) ^ j * qEig N k j) • LinearMap.id
    change L v ∈ Vfilt N k (j - 1)
    have hgen : ∀ w ∈ { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ j ∧ w = eInd H },
        L w ∈ Vfilt N k (j - 1) := by
      rintro w ⟨H, hHj, rfl⟩
      dsimp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [opP_eInd h2k H (hHj.trans hjk)]
      rcases lt_or_eq_of_le hHj with hlt | heq
      · refine (Vfilt N k (j - 1)).sub_mem ?_ ?_
        · refine Submodule.sum_mem _ (fun J hJ => Submodule.smul_mem _ _ ?_)
          have hJle : J.card ≤ j - 1 := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hJ)
            omega
          exact Submodule.subset_span ⟨J, hJle, rfl⟩
        · exact (Vfilt N k (j - 1)).smul_mem _ (Submodule.subset_span ⟨H, by omega, rfl⟩)
      · rw [heq]
        have hsplit : ∑ J ∈ H.powerset, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J =
            (qEig N k j * (-1 : ℝ) ^ j) • eInd H +
            ∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self H), heq]
        rw [hsplit]
        have hcancel : (qEig N k j * (-1 : ℝ) ^ j) • eInd (k := k) H +
            (∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J) -
            ((-1 : ℝ) ^ j * qEig N k j) • eInd (k := k) H =
            ∑ J ∈ H.powerset.erase H, (qEig N k j * (-1 : ℝ) ^ J.card) • eInd (k := k) J := by
          rw [mul_comm (qEig N k j) ((-1 : ℝ) ^ j)]
          abel
        rw [hcancel]
        refine Submodule.sum_mem _ (fun J hJ => Submodule.smul_mem _ _ ?_)
        have hJss : J ⊂ H := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ), (Finset.mem_erase.mp hJ).1⟩
        have hJlt : J.card < j := heq ▸ Finset.card_lt_card hJss
        exact Submodule.subset_span ⟨J, by omega, rfl⟩
    have hle : Vfilt N k j ≤ (Vfilt N k (j - 1)).comap L :=
      Submodule.span_le.mpr (fun w hw => hgen w hw)
    exact hle hv

/-- Spectral upper bound for `P` on mean-zero vectors (used in Proposition 3.3). -/
lemma opP_rayleigh_le {N k : ℕ} (_hk : 2 ≤ k) (h2k : 2 * k ≤ N)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ v (opP N k v) ≤ qEig N k 2 * inner ℝ v v := by
  have hspec := (spectral_bound_of_filtration (opP N k) (opP_symm N k) k (Vfilt N k)
    (fun j => (-1 : ℝ) ^ j * qEig N k j)
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by intro u hu; simpa [qEig_zero h2k] using (opP_filtration h2k).1 u hu)
    (opP_filtration h2k).2).1
  refine hspec (qEig N k 2) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
  by_cases hj : j = 1
  · subst hj
    simp only [pow_one, neg_mul, one_mul]
    have h1 : 0 ≤ qEig N k 1 := qEig_nonneg N k 1
    have h2 : 0 ≤ qEig N k 2 := qEig_nonneg N k 2
    linarith
  · have hj2 : 2 ≤ j := by omega
    have hq : qEig N k j ≤ qEig N k 2 := qEig_antitone h2k hj2 hjk
    have hq0 : 0 ≤ qEig N k j := qEig_nonneg N k j
    rcases neg_one_pow_eq_or ℝ j with hpow | hpow <;> rw [hpow] <;> linarith

/-- Spectral norm bound for `P + ω I` on mean-zero vectors (used in Proposition 2.1). -/
lemma opP_add_smul_norm_sq_le {N k : ℕ} (_hk : 2 ≤ k) (h2k : 2 * k ≤ N)
    (ω M : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ qEig N k 1)
    (hM1 : qEig N k 1 - ω ≤ M) (hM2 : qEig N k 2 + ω ≤ M)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ ((opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)) v)
            ((opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)) v) ≤
      M ^ 2 * inner ℝ v v := by
  let A : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • LinearMap.id
  have hSym : ∀ u w, inner ℝ u (A w) = inner ℝ (A u) w := by
    intro u w
    dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [inner_add_right, inner_add_left, opP_symm, inner_smul_right, inner_smul_left]
    simp only [conj_trivial]
  have hspec := (spectral_bound_of_filtration A hSym k (Vfilt N k)
    (fun j => (-1 : ℝ) ^ j * qEig N k j + ω)
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by
      intro u hu
      dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [(opP_filtration h2k).1 u hu, pow_zero, one_mul, qEig_zero h2k, add_smul])
    (by
      intro j hj1 hjk u hu
      dsimp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have heq : opP N k u + ω • u - ((-1 : ℝ) ^ j * qEig N k j + ω) • u =
          opP N k u - ((-1 : ℝ) ^ j * qEig N k j) • u := by
        rw [add_smul]; abel
      rw [heq]
      exact (opP_filtration h2k).2 j hj1 hjk u hu)).2
  refine hspec (M ^ 2) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
  have hM0 : 0 ≤ M := by linarith
  by_cases hj : j = 1
  · subst hj
    simp only [pow_one, neg_mul, one_mul]
    have habs : |-qEig N k 1 + ω| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (-qEig N k 1 + ω)]
  · have hj2 : 2 ≤ j := by omega
    have hq : qEig N k j ≤ qEig N k 2 := qEig_antitone h2k hj2 hjk
    have hq0 : 0 ≤ qEig N k j := qEig_nonneg N k j
    have habs : |(-1 : ℝ) ^ j * qEig N k j + ω| ≤ M := by
      rcases neg_one_pow_eq_or ℝ j with hpow | hpow
      · rw [hpow, one_mul, abs_le]; constructor <;> linarith
      · rw [hpow, neg_one_mul, abs_le]; constructor <;> linarith
    nlinarith only [sq_abs ((-1 : ℝ) ^ j * qEig N k j + ω), habs,
      abs_nonneg ((-1 : ℝ) ^ j * qEig N k j + ω), hM0]

/-- Extension operator `U` from `k`-sets to `(k-1)`-sets, and its adjoint `U*`. -/
noncomputable def opU (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N (k - 1)) where
  toFun v := WithLp.toLp 2 (fun R : KSet N (k - 1) =>
    (∑ T : KSet N k, if R.1 ⊆ T.1 then v.ofLp T else 0) / (((N - k + 1 : ℕ) : ℝ)))
  map_add' u v := by
    ext R; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext R; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring)

noncomputable def opUAdj (N k : ℕ) :
    EuclideanSpace ℝ (KSet N (k - 1)) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) where
  toFun u := WithLp.toLp 2 (fun T : KSet N k =>
    (∑ R : KSet N (k - 1), if R.1 ⊆ T.1 then u.ofLp R else 0) / (k : ℝ))
  map_add' u v := by
    ext T; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring)
  map_smul' c u := by
    ext T; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring)

lemma opU_adjoint {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (u : EuclideanSpace ℝ (KSet N (k - 1))) (v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u (opU N k v) / (N.choose (k - 1) : ℝ) =
      inner ℝ (opUAdj N k u) v / (N.choose k : ℝ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opU, opUAdj,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div, div_div]
  have hid : (N.choose (k - 1) : ℝ) * ((N - k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
    have hnat : N.choose (k - 1) * (N - k + 1) = N.choose k * k := by
      have := Nat.choose_succ_right_eq N (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hsub : N - (k - 1) = N - k + 1 := by omega
      rw [hk1, hsub] at this
      linarith
    exact_mod_cast hnat
  have hden : ((N - k + 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    linarith
  rw [hden]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun R _ => by split_ifs <;> ring))

lemma opUAdj_comp_opU_symm {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (u v : EuclideanSpace ℝ (KSet N k)) :
    inner ℝ u ((opUAdj N k ∘ₗ opU N k) v) = inner ℝ ((opUAdj N k ∘ₗ opU N k) u) v := by
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have h1 := opU_adjoint hk hkN (opU N k u) v
  have h2 := opU_adjoint hk hkN (opU N k v) u
  have hsym : inner ℝ (opU N k u) (opU N k v) = inner ℝ (opU N k v) (opU N k u) := real_inner_comm _ _
  have h3 : inner ℝ ((opUAdj N k ∘ₗ opU N k) u) v / (N.choose k : ℝ) =
      inner ℝ ((opUAdj N k ∘ₗ opU N k) v) u / (N.choose k : ℝ) := by
    change inner ℝ (opUAdj N k (opU N k u)) v / (N.choose k : ℝ) =
      inner ℝ (opUAdj N k (opU N k v)) u / (N.choose k : ℝ)
    rw [← h1, ← h2, hsym]
  have h4 := (div_left_inj' hC_pos.ne').mp h3
  rw [real_inner_comm u ((opUAdj N k ∘ₗ opU N k) v)] at h4
  exact h4.symm

/-- Action of `U` on `eInd H`: `(1 - j/m) e_H + (1/m) ∑_{h ∈ H} e_{H \ {h}}`. -/
lemma opU_eInd {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (H : Finset (Fin N)) (_hHk : H.card ≤ k) :
    opU N k (eInd (k := k) H) =
      (1 - (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) H +
      ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h) := by
  have hm_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k + 1)
  ext R
  simp only [opU, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, eInd]
  have hRcard : R.1.card = k - 1 := (Finset.mem_powersetCard.mp R.2).2
  have hlhs_eq : ∑ T : KSet N k, (if R.1 ⊆ T.1 then if H ⊆ T.1 then (1 : ℝ) else 0 else 0) =
      ((univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card : ℝ) := by
    calc ∑ T : KSet N k, (if R.1 ⊆ T.1 then if H ⊆ T.1 then (1 : ℝ) else 0 else 0)
        = ∑ T : KSet N k, if R.1 ⊆ T.1 ∧ H ⊆ T.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> tauto)
      _ = ((univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_eq]
  by_cases hHR : H ⊆ R.1
  · -- Case 1: `H ⊆ R.1`. Every `a ∈ R.1ᶜ` gives a valid `T = insert a R.1`.
    have hcnt : (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card = N - k + 1 := by
      have hbij : (R.1ᶜ : Finset (Fin N)).card =
          (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1)).card := by
        refine Finset.card_bij (fun a ha =>
          (⟨insert a R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ha), hRcard]; omega⟩⟩ : KSet N k))
          ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.subset_insert a R.1, hHR.trans (Finset.subset_insert a R.1)⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : insert a₁ R.1 = insert a₂ R.1 := congrArg Subtype.val heq
          have ha₁_in : a₁ ∈ insert a₂ R.1 := h1 ▸ Finset.mem_insert_self a₁ R.1
          exact (Finset.mem_insert.mp ha₁_in).resolve_right (Finset.mem_compl.mp ha₁)
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have hcard_sdiff : (T.1 \ R.1).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1,
              (Finset.mem_powersetCard.mp T.2).2, hRcard]
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
          have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
          refine ⟨a, Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha_mem).2, Subtype.ext ?_⟩
          have hunion : T.1 \ R.1 ∪ R.1 = T.1 := Finset.sdiff_union_of_subset hT.1
          rw [ha, Finset.singleton_union] at hunion
          exact hunion
      rw [← hbij, Finset.card_compl, Fintype.card_fin, hRcard]
      omega
    rw [hcnt, div_self hm_pos.ne', if_pos hHR]
    have hsumH : ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) * (if H.erase h ⊆ R.1 then (1 : ℝ) else 0) =
        (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ) := by
      calc ∑ h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) * (if H.erase h ⊆ R.1 then (1 : ℝ) else 0)
          = ∑ _h ∈ H, (1 / ((N - k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl (fun h _ => ?_)
              rw [if_pos ((Finset.erase_subset h H).trans hHR), mul_one]
        _ = (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsumH]; ring
  · rw [if_neg hHR, mul_zero, zero_add]
    by_cases h1 : (H \ R.1).card = 1
    · -- Case 2: `H \ R.1 = {h0}`. Unique extension is `insert h0 R.1`.
      obtain ⟨h0, hh0_eq⟩ := Finset.card_eq_one.mp h1
      have hh0_sdiff : h0 ∈ H \ R.1 := hh0_eq ▸ Finset.mem_singleton_self h0
      have hh0_H : h0 ∈ H := (Finset.mem_sdiff.mp hh0_sdiff).1
      have hh0_notR : h0 ∉ R.1 := (Finset.mem_sdiff.mp hh0_sdiff).2
      have hT0_card : (insert h0 R.1).card = k := by
        rw [Finset.card_insert_of_notMem hh0_notR, hRcard]; omega
      let T0 : KSet N k := ⟨insert h0 R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0_card⟩⟩
      have hH_sub_T0 : H ⊆ T0.1 := by
        intro a ha
        by_cases haR : a ∈ R.1
        · exact Finset.mem_insert_of_mem haR
        · have : a ∈ ({h0} : Finset (Fin N)) := hh0_eq ▸ Finset.mem_sdiff.mpr ⟨ha, haR⟩
          rw [Finset.mem_singleton.mp this]
          exact Finset.mem_insert_self h0 R.1
      have hfilt_eq : univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1) = {T0} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hRT, hHT⟩
          apply Subtype.ext
          have hsub : T0.1 ⊆ T.1 := Finset.insert_subset (hHT hh0_H) hRT
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [(Finset.mem_powersetCard.mp T.2).2, hT0_card])).symm
        · rintro rfl
          exact ⟨Finset.subset_insert h0 R.1, hH_sub_T0⟩
      rw [hfilt_eq, Finset.card_singleton, Nat.cast_one]
      rw [Finset.sum_eq_single h0]
      · have herase : H.erase h0 ⊆ R.1 := by
          intro a ha
          have hne : a ≠ h0 := (Finset.mem_erase.mp ha).1
          have haH : a ∈ H := (Finset.mem_erase.mp ha).2
          by_contra haR
          have : a ∈ ({h0} : Finset (Fin N)) := hh0_eq ▸ Finset.mem_sdiff.mpr ⟨haH, haR⟩
          exact hne (Finset.mem_singleton.mp this)
        simp [herase]
      · intro h _ hne
        have hnsub : ¬ H.erase h ⊆ R.1 := fun hsub =>
          hh0_notR (hsub (Finset.mem_erase.mpr ⟨hne.symm, hh0_H⟩))
        simp [hnsub]
      · intro habs; exact absurd hh0_H habs
    · -- Case 3: `|H \ R.1| ≥ 2`. No extension contains `H`, and no `H.erase h` is in `R.1`.
      have hge2 : 2 ≤ (H \ R.1).card := by
        have hpos : 0 < (H \ R.1).card := by
          rw [Finset.card_pos]
          exact Finset.sdiff_nonempty.mpr hHR
        omega
      have hfilt_emp : univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ H ⊆ T.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro T _ ⟨hRT, hHT⟩
        have hsub : H \ R.1 ⊆ T.1 \ R.1 := Finset.sdiff_subset_sdiff hHT le_rfl
        have hcardT : (T.1 \ R.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRT,
            (Finset.mem_powersetCard.mp T.2).2, hRcard]
          omega
        have := Finset.card_le_card hsub
        omega
      rw [hfilt_emp, Finset.card_empty, Nat.cast_zero, zero_div]
      symm
      refine Finset.sum_eq_zero (fun h _ => ?_)
      have hnsub : ¬ H.erase h ⊆ R.1 := by
        intro hsub
        have hsdiff_sub : H \ R.1 ⊆ {h} := by
          intro a ha
          simp only [Finset.mem_singleton]
          by_contra hne
          exact (Finset.mem_sdiff.mp ha).2 (hsub (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha).1⟩))
        have := Finset.card_le_card hsdiff_sub
        simp at this
        omega
      simp [hnsub]

/-- Action of `U*` on `eInd_{k-1} H`: `(1 - j / k) e_H`. -/
lemma opUAdj_eInd {N k : ℕ} (hk : 1 ≤ k) (H : Finset (Fin N)) (hHk : H.card ≤ k) :
    opUAdj N k (eInd (k := k - 1) H) = (1 - (H.card : ℝ) / (k : ℝ)) • eInd (k := k) H := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  ext T
  simp only [opUAdj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eInd]
  have hTcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  have hlhs_eq : ∑ R : KSet N (k - 1), (if R.1 ⊆ T.1 then if H ⊆ R.1 then (1 : ℝ) else 0 else 0) =
      ((univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card : ℝ) := by
    calc ∑ R : KSet N (k - 1), (if R.1 ⊆ T.1 then if H ⊆ R.1 then (1 : ℝ) else 0 else 0)
        = ∑ R : KSet N (k - 1), if R.1 ⊆ T.1 ∧ H ⊆ R.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun R _ => by split_ifs <;> tauto)
      _ = ((univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_eq]
  by_cases hHT : H ⊆ T.1
  · rw [if_pos hHT, mul_one]
    have hcnt : (univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card = k - H.card := by
      have hbij : (T.1 \ H).card = (univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1)).card := by
        refine Finset.card_bij (fun a ha =>
          (⟨T.1.erase a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp ha).1, hTcard]⟩⟩ : KSet N (k - 1)))
          ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.erase_subset a T.1, fun b hb => Finset.mem_erase.mpr ⟨?_, hHT hb⟩⟩
          intro hba
          exact (Finset.mem_sdiff.mp ha).2 (hba ▸ hb)
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : T.1.erase a₁ = T.1.erase a₂ := congrArg Subtype.val heq
          by_contra hne
          have : a₁ ∈ T.1.erase a₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha₁).1⟩
          rw [← h1] at this
          exact (Finset.mem_erase.mp this).1 rfl
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
          have hcard_sdiff : (T.1 \ R.1).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR.1, hTcard,
              (Finset.mem_powersetCard.mp R.2).2]
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
          have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
          have ha_notH : a ∉ H := fun h => (Finset.mem_sdiff.mp ha_mem).2 (hR.2 h)
          refine ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha_mem).1, ha_notH⟩, Subtype.ext ?_⟩
          ext b
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hne, hbT⟩
            by_contra hbR
            have : b ∈ ({a} : Finset (Fin N)) := ha ▸ Finset.mem_sdiff.mpr ⟨hbT, hbR⟩
            exact hne (Finset.mem_singleton.mp this)
          · intro hbR
            exact ⟨fun h => (Finset.mem_sdiff.mp ha_mem).2 (h ▸ hbR), hR.1 hbR⟩
      rw [← hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hHT, hTcard]
    rw [hcnt, Nat.cast_sub hHk]
    field_simp [hk_pos.ne']
  · rw [if_neg hHT, mul_zero]
    have hemp : univ.filter (fun R : KSet N (k - 1) => R.1 ⊆ T.1 ∧ H ⊆ R.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro R _ ⟨hRT, hHR⟩
      exact hHT (hHR.trans hRT)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Operator norm bound for `U` on mean-zero vectors (Section 2 of Fan-Chen):
`avg_{k-1} (U v)^2 ≤ (1 - 1/k)(1 - 1/m) * avg_k v^2` where `m = N - k + 1`. -/
lemma opU_norm_sq_le {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (v : EuclideanSpace ℝ (KSet N k)) (hmean : ∑ T : KSet N k, v.ofLp T = 0) :
    inner ℝ (opU N k v) (opU N k v) / (N.choose (k - 1) : ℝ) ≤
      (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) *
        (inner ℝ v v / (N.choose k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k + 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  rw [opU_adjoint hk hkN (opU N k v) v]
  have hdiv : inner ℝ (opUAdj N k (opU N k v)) v = inner ℝ v ((opUAdj N k ∘ₗ opU N k) v) := by
    rw [real_inner_comm]; rfl
  rw [hdiv, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
  let A := opUAdj N k ∘ₗ opU N k
  let μ : ℕ → ℝ := fun j => (1 - (j : ℝ) / (k : ℝ)) * (1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ))
  have hspec := (spectral_bound_of_filtration A (opUAdj_comp_opU_symm hk hkN) k (Vfilt N k) μ
    (fun j _ => Vfilt_mono N k (Nat.le_succ j))
    (Vfilt_top N k)
    (by
      intro u hu
      obtain ⟨c, rfl⟩ := (mem_Vfilt0_iff u).mp hu
      dsimp only [A, LinearMap.comp_apply, μ]
      rw [map_smul, map_smul, opU_eInd hk hkN ∅ (Nat.zero_le k)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_smul, Finset.sum_empty,
        add_zero, opUAdj_eInd hk ∅ (Nat.zero_le k), mul_one])
    (by
      intro j hj1 hjk u hu
      let L := A - μ j • LinearMap.id
      change L u ∈ Vfilt N k (j - 1)
      have hgen : ∀ w ∈ { w : EuclideanSpace ℝ (KSet N k) | ∃ H : Finset (Fin N), H.card ≤ j ∧ w = eInd H },
          L w ∈ Vfilt N k (j - 1) := by
        rintro w ⟨H, hHj, rfl⟩
        dsimp only [L, A, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.id_apply]
        rw [opU_eInd hk hkN H (hHj.trans hjk), map_add, map_smul, map_sum,
          opUAdj_eInd hk H (hHj.trans hjk), smul_smul]
        have hsum_mem : ∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h)) ∈
            Vfilt N k (j - 1) := by
          refine Submodule.sum_mem _ (fun h hh => ?_)
          rw [map_smul, opUAdj_eInd hk (H.erase h) ((Finset.card_erase_le).trans (hHj.trans hjk)), smul_smul]
          refine (Vfilt N k (j - 1)).smul_mem _ (Submodule.subset_span ⟨H.erase h, ?_, rfl⟩)
          rw [Finset.card_erase_of_mem hh]; omega
        rcases lt_or_eq_of_le hHj with hlt | heq
        · have hHmem : eInd (k := k) H ∈ Vfilt N k (j - 1) :=
            Submodule.subset_span ⟨H, by omega, rfl⟩
          refine (Vfilt N k (j - 1)).sub_mem ((Vfilt N k (j - 1)).add_mem ?_ hsum_mem) ?_
          · exact (Vfilt N k (j - 1)).smul_mem _ hHmem
          · exact (Vfilt N k (j - 1)).smul_mem _ hHmem
        · have hcoef : (1 - (H.card : ℝ) / ((N - k + 1 : ℕ) : ℝ)) * (1 - (H.card : ℝ) / (k : ℝ)) = μ j := by
            rw [heq]; dsimp only [μ]; ring
          rw [hcoef]
          have hcancel : μ j • eInd (k := k) H +
              (∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h))) -
              μ j • eInd (k := k) H =
              ∑ h ∈ H, opUAdj N k ((1 / ((N - k + 1 : ℕ) : ℝ)) • eInd (k := k - 1) (H.erase h)) := by
            abel
          rw [hcancel]
          exact hsum_mem
      have hle : Vfilt N k j ≤ (Vfilt N k (j - 1)).comap L := Submodule.span_le.mpr hgen
      exact hle hu)).1
  have hbound : inner ℝ v (A v) ≤ μ 1 * inner ℝ v v := by
    refine hspec (μ 1) (fun j hj1 hjk => ?_) v ((mem_Vfilt0_orth_iff v).mpr hmean)
    dsimp only [μ]
    have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have ha1 : 0 ≤ 1 - (j : ℝ) / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk_pos]; exact hjk'
    have ha2 : 1 - (j : ℝ) / (k : ℝ) ≤ 1 - 1 / (k : ℝ) := by gcongr
    have hb1 : 0 ≤ 1 - 1 / ((N - k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ N - k + 1)
    have hb2 : 1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ) ≤ 1 - 1 / ((N - k + 1 : ℕ) : ℝ) := by gcongr
    by_cases hbm : 0 ≤ 1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ)
    · simp only [Nat.cast_one]
      exact mul_le_mul ha2 hb2 hbm (by linarith)
    · simp only [Nat.cast_one]
      have hlhs : (1 - (j : ℝ) / (k : ℝ)) * (1 - (j : ℝ) / ((N - k + 1 : ℕ) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha1 (le_of_not_ge hbm)
      have hrhs : 0 ≤ (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) :=
        mul_nonneg (by linarith) hb1
      linarith
  simpa [A, μ] using hbound

/-- Disjointness operator `K` from `k`-sets to `(k-1)`-sets, and identity `K = U ∘ P`. -/
noncomputable def opK (N k : ℕ) :
    EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N (k - 1)) where
  toFun v := WithLp.toLp 2 (fun R : KSet N (k - 1) =>
    (∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0) / ((N - k + 1).choose k : ℝ))
  map_add' u v := by
    ext R; simp only [WithLp.ofLp_add, Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  map_smul' c v := by
    ext R; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)

lemma opK_eq_opU_comp_opP {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    opK N k = opU N k ∘ₗ opP N k := by
  ext v R
  simp only [opK, opU, opP, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hRcard : R.1.card = k - 1 := (Finset.mem_powersetCard.mp R.2).2
  have hsum_swap : ∑ T : KSet N k, (if R.1 ⊆ T.1 then
        (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ)
        else 0) =
      (∑ T' : KSet N k, if Disjoint R.1 T'.1 then
        (((N - 2 * k + 1 : ℕ) : ℝ) * v.ofLp T') else 0) / ((N - k).choose k : ℝ) := by
    have h1 : ∀ T : KSet N k,
        (if R.1 ⊆ T.1 then
          (∑ T' : KSet N k, if Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ)
        else 0) =
        (∑ T' : KSet N k, if R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1 then v.ofLp T' else 0) / ((N - k).choose k : ℝ) := by
      intro T
      by_cases hRT : R.1 ⊆ T.1
      · simp [hRT]
      · simp [hRT]
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun T' _ => ?_)
    by_cases hdisj : Disjoint R.1 T'.1
    · rw [if_pos hdisj]
      have hcnt : (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1)).card =
          N - 2 * k + 1 := by
        have hbij : ((R.1 ∪ T'.1)ᶜ : Finset (Fin N)).card =
            (univ.filter (fun T : KSet N k => R.1 ⊆ T.1 ∧ Disjoint T.1 T'.1)).card := by
          refine Finset.card_bij (fun a ha =>
            (⟨insert a R.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              have ha' := Finset.mem_compl.mp ha
              rw [Finset.mem_union] at ha'; push Not at ha'
              rw [Finset.card_insert_of_notMem ha'.1, hRcard]; omega⟩⟩ : KSet N k))
            ?_ ?_ ?_
          · intro a ha
            have ha' := Finset.mem_compl.mp ha
            rw [Finset.mem_union] at ha'; push Not at ha'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.subset_insert a R.1, Finset.disjoint_insert_left.mpr ⟨ha'.2, hdisj⟩⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            have ha₁' := Finset.mem_compl.mp ha₁
            rw [Finset.mem_union] at ha₁'; push Not at ha₁'
            have h1 : insert a₁ R.1 = insert a₂ R.1 := congrArg Subtype.val heq
            exact (Finset.mem_insert.mp (h1 ▸ Finset.mem_insert_self a₁ R.1)).resolve_right ha₁'.1
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hcard_sdiff : (T.1 \ R.1).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1,
                (Finset.mem_powersetCard.mp T.2).2, hRcard]; omega
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
            have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
            have ha_notT' : a ∉ T'.1 := Finset.disjoint_left.mp hT.2 (Finset.mem_sdiff.mp ha_mem).1
            refine ⟨a, Finset.mem_compl.mpr (by
              rw [Finset.mem_union]; push Not; exact ⟨(Finset.mem_sdiff.mp ha_mem).2, ha_notT'⟩),
              Subtype.ext ?_⟩
            have hunion := Finset.sdiff_union_of_subset hT.1
            rw [ha, Finset.singleton_union] at hunion
            exact hunion
        rw [← hbij, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
          hRcard, (Finset.mem_powersetCard.mp T'.2).2]
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
    · rw [if_neg hdisj]
      refine Finset.sum_eq_zero (fun T _ => ?_)
      split_ifs with h
      · exact absurd (Finset.disjoint_of_subset_left h.1 h.2) hdisj
      · rfl
  rw [hsum_swap, div_div]
  have hfac : ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then ((N - 2 * k + 1 : ℕ) : ℝ) * v.ofLp T' else 0) =
      ((N - 2 * k + 1 : ℕ) : ℝ) * ∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T' _ => by split_ifs <;> ring)
  rw [hfac]
  have hid : ((N - k + 1).choose k : ℝ) * ((N - 2 * k + 1 : ℕ) : ℝ) =
      ((N - k).choose k : ℝ) * ((N - k + 1 : ℕ) : ℝ) := by
    have hnat : (N - k + 1).choose k * (N - 2 * k + 1) = (N - k).choose k * (N - k + 1) := by
      have hsym1 : (N - k + 1).choose k = (N - k + 1).choose (N - 2 * k + 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ N - k + 1)]
        congr 1; omega
      have hsym2 : (N - k).choose k = (N - k).choose (N - 2 * k) := by
        rw [← Nat.choose_symm (by omega : k ≤ N - k)]
        congr 1; omega
      have hrec := Nat.add_one_mul_choose_eq (N - k) (N - 2 * k)
      rw [hsym1, hsym2]
      linarith
    exact_mod_cast hnat
  have h1 : ((N - k + 1).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k + 1)).ne'
  have h2 : ((N - k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N - k)).ne'
  have h3 : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - k + 1 ≠ 0)
  field_simp [h1, h2, h3]
  linear_combination -(∑ T' : KSet N k, if Disjoint R.1 T'.1 then v.ofLp T' else 0) * hid

/-- Operator norm bound for `K + ω U = U (P + ω I)` on mean-zero vectors when `N = n - 1`, `m = n - k ≥ 3k`. -/
lemma opM_norm_sq_le {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (v : EuclideanSpace ℝ (KSet (n - 1) k)) (hmean : ∑ T : KSet (n - 1) k, v.ofLp T = 0) :
    let N := n - 1
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let ω : ℝ := r * (1 - r) / 2
    let opM := opK N k + ω • opU N k
    inner ℝ (opM v) (opM v) / (N.choose (k - 1) : ℝ) ≤
      (r * (1 + r) / 2) ^ 2 * (inner ℝ v v / (N.choose k : ℝ)) := by
  intro N r ω opM
  set m := n - k with hm_def
  have h2kN : 2 * k ≤ N := by dsimp [N]; omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hm_eq : N - k + 1 = m := by dsimp [N, m]; omega
  have h3km : 3 * k ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have h3km' : 3 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3km
  have hr_eq_m : r = (k : ℝ) / (m : ℝ) := by
    dsimp only [r]
    have hnat : m + k = n := by omega
    have hcast : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    have : (n : ℝ) - (k : ℝ) = (m : ℝ) := by linarith
    rw [this]
  have hr_pos : 0 < r := by rw [hr_eq_m]; positivity
  have hr_le : r ≤ 1 / 3 := by
    rw [hr_eq_m, div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  let opPω : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)
  let w := opPω v
  have hMw : opM v = opU N k w := by
    ext R
    simp only [opM, opPω, w, opK_eq_opU_comp_opP (by omega) h2kN, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul]
  have hmean_w : ∑ T : KSet N k, w.ofLp T = 0 := by
    rw [← mem_Vfilt0_orth_iff, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c0, rfl⟩ := (mem_Vfilt0_iff z).mp hz
    have hP1 : opP N k (eInd ∅) = eInd ∅ := by
      simpa using (opP_filtration h2kN).1 (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    dsimp only [w, opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left, opP_symm, hP1]
    have hv0 : inner ℝ (eInd (k := k) ∅) v = 0 :=
      ((mem_Vfilt0_orth_iff v).mpr hmean) _ ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
    simp only [conj_trivial, hv0, mul_zero, add_zero]
  have hstepU := opU_norm_sq_le (by omega : 1 ≤ k) hkN w hmean_w
  have hU_fac : (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) ≤ (1 - 2 / (m : ℝ)) ^ 2 := by
    rw [hm_eq]
    have hamgm : (1 - 1 / (k : ℝ)) * (1 - 1 / (m : ℝ)) ≤
        (1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := by
      have hsq : 0 ≤ (1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := sq_nonneg _
      have hdiff : (1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 - (1 - 1 / (k : ℝ)) * (1 - 1 / (m : ℝ)) =
          (1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ))) ^ 2 := by ring
      linarith only [hsq, hdiff]
    have hcmp : 1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ)) ≤ 1 - 2 / (m : ℝ) := by
      have h3 : 3 / (2 * (m : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h3km']
      have h4 : 2 / (m : ℝ) = 1 / (2 * (m : ℝ)) + 3 / (2 * (m : ℝ)) := by ring
      linarith only [h3, h4]
    have hnn : 0 ≤ 1 - 1 / (2 * (k : ℝ)) - 1 / (2 * (m : ℝ)) := by
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2k_ge : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith only [hk2']
      have h2m_ge : (12 : ℝ) ≤ 2 * (m : ℝ) := by linarith only [h3km', hk2']
      have h1' : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [h2k_ge]
      have h2' : 1 / (2 * (m : ℝ)) ≤ 1 / 12 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [h2m_ge]
      linarith only [h1', h2']
    nlinarith only [hamgm, hcmp, hnn]
  have hNk_eq : (N : ℝ) - (k : ℝ) = (m : ℝ) - 1 := by
    have hnat : N + 1 = m + k := by dsimp [N, m]; omega
    have hcast : (N : ℝ) + 1 = (m : ℝ) + (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 6 ≤ m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith only [hm6]
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith only [hm6]
  have hq1_eq : qEig N k 1 = (k : ℝ) / ((m : ℝ) - 1) := by
    rw [qEig_one (by omega) h2kN, hNk_eq]
  have hq2_eq : qEig N k 2 = ((k : ℝ) * ((k : ℝ) - 1)) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    rw [qEig_two hk h2kN, hNk_eq]; congr 1; ring
  have hq1_ge_r : r ≤ qEig N k 1 := by
    rw [hr_eq_m, hq1_eq, div_le_div_iff₀ hm_pos hm1_pos]; nlinarith only [hk_pos, hm_pos]
  have hq2_le_r2 : qEig N k 2 ≤ r ^ 2 := by
    rw [hr_eq_m, hq2_eq, div_pow, div_le_div_iff₀ (mul_pos hm1_pos hm2_pos) (sq_pos_of_pos hm_pos)]
    have hm_sub : 0 ≤ (m : ℝ) - 3 * (k : ℝ) := by linarith only [h3km']
    have hfac : 0 ≤ (k : ℝ) * ((m : ℝ) * ((m : ℝ) - 3 * (k : ℝ)) + 2 * (k : ℝ)) := by positivity
    have hdiff : (k : ℝ) ^ 2 * (((m : ℝ) - 1) * ((m : ℝ) - 2)) - (k : ℝ) * ((k : ℝ) - 1) * (m : ℝ) ^ 2 =
        (k : ℝ) * ((m : ℝ) * ((m : ℝ) - 3 * (k : ℝ)) + 2 * (k : ℝ)) := by ring
    linarith only [hfac, hdiff]
  have hω0 : 0 ≤ ω := by dsimp only [ω]; nlinarith only [hr_pos, hr_le]
  have hω1 : ω ≤ qEig N k 1 := by dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r]
  have hq2_add : qEig N k 2 + ω ≤ qEig N k 1 - ω := by
    dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r, hq2_le_r2]
  have hP_norm := opP_add_smul_norm_sq_le hk h2kN ω (qEig N k 1 - ω) hω0 hω1 le_rfl hq2_add v hmean
  have hprod_le : (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) ≤ r * (1 + r) / 2 := by
    have h1m_q1 : (1 - 1 / (m : ℝ)) * qEig N k 1 = r := by
      rw [hq1_eq, hr_eq_m]; field_simp [hm_pos.ne', hm1_pos.ne']
    have h2ω_le : 2 * ω ≤ qEig N k 1 := by dsimp only [ω]; nlinarith only [hr_pos, hr_le, hq1_ge_r]
    have h1 : (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) =
        (1 - 1 / (m : ℝ)) * qEig N k 1 - ω - (qEig N k 1 - 2 * ω) / (m : ℝ) := by ring
    rw [h1, h1m_q1]
    have hterm : 0 ≤ (qEig N k 1 - 2 * ω) / (m : ℝ) := div_nonneg (by linarith only [h2ω_le]) (le_of_lt hm_pos)
    dsimp only [ω]; linarith only [hterm]
  have hfac_nonneg : 0 ≤ (1 - 2 / (m : ℝ)) * (qEig N k 1 - ω) := by
    have h1 : 0 ≤ 1 - 2 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 2 ≤ m)
    exact mul_nonneg h1 (by linarith)
  have hsq_le : (1 - 2 / (m : ℝ)) ^ 2 * (qEig N k 1 - ω) ^ 2 ≤ (r * (1 + r) / 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hfac_nonneg hprod_le 2
  have hw_nn : 0 ≤ inner ℝ w w / (N.choose k : ℝ) :=
    div_nonneg real_inner_self_nonneg (le_of_lt hCNk_pos)
  have hv_nn : 0 ≤ inner ℝ v v / (N.choose k : ℝ) :=
    div_nonneg real_inner_self_nonneg (le_of_lt hCNk_pos)
  rw [hMw]
  calc inner ℝ (opU N k w) (opU N k w) / (N.choose (k - 1) : ℝ)
      ≤ (1 - 1 / (k : ℝ)) * (1 - 1 / ((N - k + 1 : ℕ) : ℝ)) * (inner ℝ w w / (N.choose k : ℝ)) := hstepU
    _ ≤ (1 - 2 / (m : ℝ)) ^ 2 * (inner ℝ w w / (N.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_right hU_fac hw_nn
    _ ≤ (1 - 2 / (m : ℝ)) ^ 2 * ((qEig N k 1 - ω) ^ 2 * (inner ℝ v v / (N.choose k : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hP_norm (le_of_lt hCNk_pos)
    _ = ((1 - 2 / (m : ℝ)) ^ 2 * (qEig N k 1 - ω) ^ 2) * (inner ℝ v v / (N.choose k : ℝ)) := by ring
    _ ≤ (r * (1 + r) / 2) ^ 2 * (inner ℝ v v / (N.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_le hv_nn

/-- Helper for Proposition 2.1: mean-preservation and constant-vector action of `K + ω U`. -/
lemma opM_const_and_mean {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n) (ω : ℝ) :
    let N := n - 1
    let opM := opK N k + ω • opU N k
    opM (eInd (k := k) ∅) = (1 + ω) • eInd (k := k - 1) ∅ ∧
    ∀ v : EuclideanSpace ℝ (KSet N k),
      (∑ T : KSet N k, v.ofLp T = 0) → ∑ R : KSet N (k - 1), (opM v).ofLp R = 0 := by
  intro N opM
  have h2kN : 2 * k ≤ N := by dsimp [N]; omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hCNk1_pos : (0 : ℝ) < (N.choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N)
  let opPω : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] EuclideanSpace ℝ (KSet N k) :=
    opP N k + ω • (LinearMap.id : EuclideanSpace ℝ (KSet N k) →ₗ[ℝ] _)
  have hM_eq : ∀ v, opM v = opU N k (opPω v) := by
    intro v; ext R
    simp only [opM, opPω, opK_eq_opU_comp_opP (by omega) h2kN, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul]
  have hP1 : opP N k (eInd (k := k) ∅) = eInd (k := k) ∅ := by
    simpa using (opP_filtration h2kN).1 (eInd ∅) ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
  have hU1 : opU N k (eInd (k := k) ∅) = eInd (k := k - 1) ∅ := by
    have := opU_eInd (by omega : 1 ≤ k) hkN ∅ (Nat.zero_le k)
    simpa using this
  constructor
  · rw [hM_eq]
    dsimp only [opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hP1, map_add, map_smul, hU1, add_smul, one_smul]
  · intro v hv
    rw [hM_eq]
    have hsum_P : ∑ T : KSet N k, (opPω v).ofLp T = 0 := by
      rw [← mem_Vfilt0_orth_iff, Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨c0, rfl⟩ := (mem_Vfilt0_iff w).mp hw
      dsimp only [opPω, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left, opP_symm, hP1]
      have hv0 : inner ℝ (eInd (k := k) ∅) v = 0 :=
        ((mem_Vfilt0_orth_iff v).mpr hv) _ ((mem_Vfilt0_iff _).mpr ⟨1, by simp⟩)
      simp only [conj_trivial, hv0, mul_zero, add_zero]
    have hadj := opU_adjoint (by omega : 1 ≤ k) hkN (eInd (k := k - 1) ∅) (opPω v)
    have hUadj1 : opUAdj N k (eInd (k := k - 1) ∅) = eInd (k := k) ∅ := by
      have := opUAdj_eInd (by omega : 1 ≤ k) (∅ : Finset (Fin N)) (Nat.zero_le k)
      simpa using this
    rw [hUadj1] at hadj
    have hrhs0 : inner ℝ (eInd (k := k) ∅) (opPω v) = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      exact hsum_P
    rw [hrhs0, zero_div, div_eq_zero_iff] at hadj
    have h0 := hadj.resolve_right hCNk1_pos.ne'
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, eInd,
      Finset.empty_subset, mul_one] using h0

/-- Algebraic conclusion of Proposition 2.1 from the spectral Cauchy-Schwarz bound. -/
lemma prop_2_1_algebra (r β γ gr ip : ℝ) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 3)
    (hβ_pos : 0 < β) (hβ_le1 : β ≤ 1) (_hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ r * β)
    (hlb : β * (r * gr) ≤ (1 + r * (1 - r) / 2) * β * γ + ip)
    (hCS : ip ^ 2 ≤ β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (γ * (1 - γ)))) :
    let ω := r * (1 - r) / 2
    (0 ≤ gr - (1 + ω) * β →
      (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) ∧
    gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β) := by
  intro ω
  have hγ_quad : γ * (1 - γ) ≤ r * β * (1 - r * β) := by
    have hrβ_le : r * β ≤ 1 / 3 := by nlinarith only [hr_pos, hr_le, hβ_pos, hβ_le1]
    nlinarith only [hγ_le, hrβ_le]
  have hdiff_le : r * β * (gr - (1 + ω) * β) ≤ ip := by
    have h1ω : 0 ≤ (1 + ω) * β := by
      dsimp only [ω]
      have : 0 ≤ 1 - r := by linarith only [hr_le]
      positivity
    have h2 : (1 + ω) * β * γ ≤ (1 + ω) * β * (r * β) := mul_le_mul_of_nonneg_left hγ_le h1ω
    have h3 : r * β * (gr - (1 + ω) * β) = β * (r * gr) - (1 + ω) * β * (r * β) := by ring
    dsimp only [ω] at h2 h3 ⊢; linarith only [hlb, h2, h3]
  have hsq_bound : 0 ≤ gr - (1 + ω) * β →
      (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β) := by
    intro hnn
    have hrβ_pos : 0 < r * β := mul_pos hr_pos hβ_pos
    have hsq1 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hrβ_pos) hnn) hdiff_le 2
    have hsq2 : (r * β * (gr - (1 + ω) * β)) ^ 2 ≤
        β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (r * β * (1 - r * β))) :=
      hsq1.trans (hCS.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hγ_quad (sq_nonneg _))
        (mul_nonneg (le_of_lt hβ_pos) (by linarith only [hβ_le1]))))
    have hfac : (r * β) ^ 2 * (gr - (1 + ω) * β) ^ 2 ≤
        (r * β) ^ 2 * (((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) := by
      have hL : (r * β * (gr - (1 + ω) * β)) ^ 2 = (r * β) ^ 2 * (gr - (1 + ω) * β) ^ 2 := by ring
      have hR : β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (r * β * (1 - r * β))) =
          (r * β) ^ 2 * (((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) := by ring
      rwa [← hL, ← hR]
    exact le_of_mul_le_mul_left hfac (sq_pos_of_pos hrβ_pos)
  refine ⟨hsq_bound, ?_⟩
  by_cases hnn : 0 ≤ gr - (1 + ω) * β
  · have hsq := hsq_bound hnn
    set A := r * (1 - β)
    set B := 1 - r * β
    have hA : 0 ≤ A := mul_nonneg (le_of_lt hr_pos) (by linarith only [hβ_le1])
    have hB : 0 ≤ B := by dsimp only [B]; nlinarith only [hr_pos, hr_le, hβ_pos, hβ_le1]
    have hamgm : ((1 + r) / 2) ^ 2 * A * B ≤ (((1 + r) / 4) * (2 * A + B / 2)) ^ 2 := by
      have h0 : 0 ≤ (2 * A - B / 2) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ ((1 + r) / 4) ^ 2 := sq_nonneg _
      nlinarith only [h0, h1]
    have hle_sq : (gr - (1 + ω) * β) ^ 2 ≤ (((1 + r) / 4) * (2 * A + B / 2)) ^ 2 := by
      linarith only [hsq, hamgm]
    have hrhs_nn : 0 ≤ ((1 + r) / 4) * (2 * A + B / 2) := by positivity
    have hlin : gr - (1 + ω) * β ≤ ((1 + r) / 4) * (2 * A + B / 2) := by
      nlinarith only [hle_sq, hnn, hrhs_nn]
    dsimp only [A, B, ω] at hlin; linarith only [hlin]
  · push Not at hnn
    dsimp only [ω] at hnn ⊢
    have hident : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β) - (1 + r * (1 - r) / 2) * β =
        (1 + r) * (1 + 4 * r) * (1 - β) / 8 + (1 - r ^ 2) * β / 8 := by ring
    have hpos1 : 0 ≤ (1 + r) * (1 + 4 * r) * (1 - β) / 8 := by
      have : 0 ≤ 1 - β := by linarith only [hβ_le1]
      positivity
    have hpos2 : 0 ≤ (1 - r ^ 2) * β / 8 := by
      have : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hr_le]
      nlinarith only [this, hβ_pos]
    linarith only [hnn, hident, hpos1, hpos2]

/-- Proposition 2.1 (squared Cauchy-Schwarz form AND linearized form (2.3)):
For `n ≥ 4k`, `k ≥ 2`, `x : Fin n → ℝ` with `∑ x ≥ 0` and `x 0` maximal, let
`b = #{S ∈ S₁ | ssum x S < 0}`, `c = #{S ∉ S₁ | ssum x S ≥ 0}`, `β = b / C(n-1, k-1)`,
`r = k / (n - k)`, `ω = r(1 - r)/2`. If `b > 0`, `c ≤ b`, and every `(n - k)`-weight list
with nonnegative sum has at least `g_lb` nonnegative `k`-sums (`g_lb : ℝ`), then:
1. Squared form: if `g_lb / C(n - k - 1, k - 1) ≥ (1 + ω) * β`, then
   `(g_lb / C(n - k - 1, k - 1) - (1 + ω) * β)^2 ≤ ((1 + r)/2)^2 * r * (1 - β) * (1 - r * β)`.
2. Linear form (2.3):
   `g_lb / C(n - k - 1, k - 1) ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β)`. -/
lemma prop_2_1 {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) (hmax : ∀ i, x i ≤ x ⟨0, by omega⟩)
    (g_lb : ℝ)
    (hg : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i → g_lb ≤ ((nonnegSets y k).card : ℝ)) :
    let i0 : Fin n := ⟨0, by omega⟩
    let b := ((kSets n k).filter (fun S => i0 ∈ S ∧ ssum x S < 0)).card
    let c := ((kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum x S)).card
    let β : ℝ := (b : ℝ) / ((n - 1).choose (k - 1) : ℝ)
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let ω : ℝ := r * (1 - r) / 2
    let gr : ℝ := g_lb / ((n - k - 1).choose (k - 1) : ℝ)
    0 < b → c ≤ b →
      ((0 ≤ gr - (1 + ω) * β →
        (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) ∧
       gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β)) := by
  classical
  intro i0 b c β r ω gr hb_pos hcb
  set N := n - 1 with hN_def
  set m := n - k with hm_def
  have hkN : k ≤ N := by omega
  have hm_eq : N - k + 1 = m := by omega
  let emb : Fin N ↪ Fin n :=
    ⟨fun j => ⟨j.val + 1, by have := j.isLt; omega⟩,
     fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hemb_ne0 : ∀ j : Fin N, emb j ≠ i0 := by
    intro j h; have hv : j.val + 1 = 0 := congrArg Fin.val h; omega
  let isB (R : KSet N (k - 1)) : Prop := ssum x (insert i0 (R.1.map emb)) < 0
  let isH (T : KSet N k) : Prop := 0 ≤ ssum x (T.1.map emb)
  let uB : EuclideanSpace ℝ (KSet N (k - 1)) := WithLp.toLp 2 (fun R => if isB R then (1 : ℝ) else 0)
  let vh : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T => if isH T then (1 : ℝ) else 0)
  let toN (a : Fin n) (ha : a ≠ i0) : Fin N :=
    ⟨a.val - 1, by
      have hpos : 0 < a.val := by by_contra h0; exact ha (Fin.ext (by dsimp [i0]; omega))
      have := a.isLt; omega⟩
  have htoN_emb : ∀ (a : Fin n) (ha : a ≠ i0), emb (toN a ha) = a := by
    intro a ha
    have hpos : 0 < a.val := by by_contra h0; exact ha (Fin.ext (by dsimp [i0]; omega))
    apply Fin.ext
    change a.val - 1 + 1 = a.val
    omega
  have hcardB : (univ.filter isB).card = b := by
    refine Finset.card_bij (fun R _ => insert i0 (R.1.map emb)) ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      rw [Finset.mem_filter]
      have hi0_not : i0 ∉ R.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _, hR⟩
      rw [Finset.card_insert_of_notMem hi0_not, Finset.card_map, (Finset.mem_powersetCard.mp R.2).2]
      omega
    · intro R₁ _ R₂ _ heq
      have h1 : i0 ∉ R₁.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have h2 : i0 ∉ R₂.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have hmap : R₁.1.map emb = R₂.1.map emb := by
        have := congrArg (fun S => S.erase i0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      exact Subtype.ext (Finset.map_injective emb hmap)
    · intro S hS
      rw [Finset.mem_filter] at hS
      let R0 : Finset (Fin N) := (S.erase i0).attach.image (fun a => toN a.1 (Finset.mem_erase.mp a.2).1)
      have hR0_map : R0.map emb = S.erase i0 := by
        ext a
        simp only [Finset.mem_map, R0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a', ha', rfl⟩, rfl⟩
          rwa [htoN_emb a' (Finset.mem_erase.mp ha').1]
        · intro ha
          exact ⟨toN a (Finset.mem_erase.mp ha).1, ⟨a, ha, rfl⟩, htoN_emb a (Finset.mem_erase.mp ha).1⟩
      have hR0_card : R0.card = k - 1 := by
        rw [← Finset.card_map emb, hR0_map, Finset.card_erase_of_mem hS.2.1,
          (Finset.mem_powersetCard.mp hS.1).2]
      refine ⟨⟨R0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR0_card⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isB, hR0_map,
          Finset.insert_erase hS.2.1]
        exact hS.2.2
      · rw [hR0_map, Finset.insert_erase hS.2.1]
  have hcardH : (univ.filter isH).card = c := by
    refine Finset.card_bij (fun T _ => T.1.map emb) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.mem_filter]
      have hi0_not : i0 ∉ T.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp T.2).2]⟩, hi0_not, hT⟩
    · intro T₁ _ T₂ _ heq
      exact Subtype.ext (Finset.map_injective emb heq)
    · intro S hS
      rw [Finset.mem_filter] at hS
      let T0 : Finset (Fin N) := S.attach.image (fun a => toN a.1 (fun h => hS.2.1 (h ▸ a.2)))
      have hT0_map : T0.map emb = S := by
        ext a
        simp only [Finset.mem_map, T0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a', ha', rfl⟩, rfl⟩
          rwa [htoN_emb a' (fun h => hS.2.1 (h ▸ ha'))]
        · intro ha
          exact ⟨toN a (fun h => hS.2.1 (h ▸ ha)), ⟨a, ha, rfl⟩, htoN_emb a (fun h => hS.2.1 (h ▸ ha))⟩
      have hT0_card : T0.card = k := by
        rw [← Finset.card_map emb, hT0_map, (Finset.mem_powersetCard.mp hS.1).2]
      refine ⟨⟨T0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0_card⟩⟩, ?_, hT0_map⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isH, hT0_map]
      exact hS.2.2
  have hUh_zero : ∀ R : KSet N (k - 1), isB R → (opU N k vh).ofLp R = 0 := by
    intro R hR
    simp only [opU, LinearMap.coe_mk, AddHom.coe_mk, vh]
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero (fun T _ => ?_)
    split_ifs with hRT hHT
    · exfalso
      have hcard_sdiff : (T.1 \ R.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRT,
          (Finset.mem_powersetCard.mp T.2).2, (Finset.mem_powersetCard.mp R.2).2]; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
      have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
      have hTeq : T.1 = insert a R.1 := by
        have := Finset.sdiff_union_of_subset hRT; rw [ha, Finset.singleton_union] at this; exact this.symm
      have hi0_not : i0 ∉ R.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have ha_not : emb a ∉ R.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, hj, hjeq⟩
        exact (Finset.mem_sdiff.mp ha_mem).2 (emb.injective hjeq ▸ hj)
      have hsumT : ssum x (T.1.map emb) = x (emb a) + ssum x (R.1.map emb) := by
        simp only [ssum, hTeq, Finset.map_insert, Finset.sum_insert ha_not]
      have hsumB : ssum x (insert i0 (R.1.map emb)) = x i0 + ssum x (R.1.map emb) := by
        simp only [ssum, Finset.sum_insert hi0_not]
      linarith [hmax (emb a), hR, hHT]
    · rfl
    · rfl
  have hKh_ge : ∀ R : KSet N (k - 1), isB R → g_lb / (m.choose k : ℝ) ≤ (opK N k vh).ofLp R := by
    intro R hR
    simp only [opK, LinearMap.coe_mk, AddHom.coe_mk, vh, hm_eq]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let SR : Finset (Fin n) := insert i0 (R.1.map emb)
    have hi0_not : i0 ∉ R.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
    have hSR_card : SR.card = k := by
      rw [Finset.card_insert_of_notMem hi0_not, Finset.card_map, (Finset.mem_powersetCard.mp R.2).2]; omega
    have hcard_eq : Fintype.card (Fin m) = Fintype.card (SRᶜ : Finset (Fin n)) := by
      simp [hSR_card, hm_def]
    obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_eq
    let y : Fin m → ℝ := fun j => x (e j).1
    have hy_sum : 0 ≤ ∑ j, y j := by
      have h1 : ∑ j : Fin m, x (e j).1 = ∑ a ∈ (SRᶜ : Finset (Fin n)), x a := by
        rw [← Finset.sum_attach (SRᶜ : Finset (Fin n))]
        exact Fintype.sum_equiv e (fun j => x (e j).1) (fun a => x a.1) (fun _ => rfl)
      have h2 := Finset.sum_add_sum_compl SR x
      have hneg : ∑ a ∈ SR, x a < 0 := hR
      linarith
    have hsum_card : ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then if isH T' then (1 : ℝ) else 0 else 0) =
        ((univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card : ℝ) := by
      calc ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then if isH T' then (1 : ℝ) else 0 else 0)
          = ∑ T' : KSet N k, if Disjoint R.1 T'.1 ∧ isH T' then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl (fun T' _ => by split_ifs <;> tauto)
        _ = ((univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    refine (hg y hy_sum).trans ?_
    exact_mod_cast (show (nonnegSets y k).card ≤ (univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card by
      let mapIdx (j : Fin m) : Fin N :=
        toN (e j).1 (fun h => Finset.mem_compl.mp (e j).2 (h ▸ Finset.mem_insert_self _ _))
      have hmap_emb : ∀ j : Fin m, emb (mapIdx j) = (e j).1 := fun j =>
        htoN_emb (e j).1 (fun h => Finset.mem_compl.mp (e j).2 (h ▸ Finset.mem_insert_self _ _))
      have hmap_inj : Function.Injective mapIdx := by
        intro j₁ j₂ h; have := congrArg emb h; rw [hmap_emb, hmap_emb] at this
        exact e.injective (Subtype.ext this)
      have hdef_set : ∃ T0 : KSet N k, True := by
        obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by simp [hkN])
        exact ⟨⟨S, Finset.mem_powersetCard.mpr hS⟩, trivial⟩
      obtain ⟨T_def, _⟩ := hdef_set
      refine Finset.card_le_card_of_injOn
        (fun A => if hA : A.card = k then
          ⟨A.image mapIdx, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_image_of_injective _ hmap_inj, hA]⟩⟩
          else T_def) ?_ ?_
      · intro A hA
        rw [Finset.mem_coe] at hA ⊢
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA
        dsimp only
        rw [dif_pos hA.1.2]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isH]
        constructor
        · rw [Finset.disjoint_right]
          intro j hj hjR
          simp only [Finset.mem_image] at hj
          obtain ⟨l, _, rfl⟩ := hj
          have hmem : (e l).1 ∈ SR := by
            rw [← hmap_emb l]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨mapIdx l, hjR, rfl⟩)
          exact Finset.mem_compl.mp (e l).2 hmem
        · have hmap : (A.image mapIdx).map emb = A.image (fun j => (e j).1) := by
            ext a; simp only [Finset.mem_map, Finset.mem_image]
            constructor
            · rintro ⟨j, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, (hmap_emb l).symm⟩
            · rintro ⟨l, hl, rfl⟩; exact ⟨mapIdx l, ⟨l, hl, rfl⟩, hmap_emb l⟩
          rw [hmap]
          simp only [ssum]
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))]
          exact hA.2
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_coe] at hA₁ hA₂
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
        dsimp only at heq
        rw [dif_pos hA₁.1.2, dif_pos hA₂.1.2] at heq
        exact Finset.image_injective hmap_inj (congrArg Subtype.val heq))
  set γ : ℝ := (c : ℝ) / (N.choose k : ℝ)
  have hCNk1_pos : (0 : ℝ) < (N.choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N)
  have hCNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have hCm_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hCm1_pos : (0 : ℝ) < ((m - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m - 1)
  have hm_eq_nk : (n : ℝ) - (k : ℝ) = (m : ℝ) := by
    have hnat : m + k = n := by omega
    have hcast : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : 0 < r := by dsimp only [r]; rw [hm_eq_nk]; positivity
  have hr_le : r ≤ 1 / 3 := by
    dsimp only [r]; rw [hm_eq_nk, div_le_div_iff₀ hm_pos' (by norm_num : (0 : ℝ) < 3)]
    have : 3 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 * k ≤ m)
    linarith
  have hβ_pos : 0 < β := div_pos (by exact_mod_cast hb_pos) hCNk1_pos
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]; rw [div_le_one hCNk1_pos]
    have hle : b ≤ N.choose (k - 1) := by
      rw [← hcardB]
      calc (univ.filter isB).card ≤ (univ : Finset (KSet N (k - 1))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N.choose (k - 1) := by rw [Finset.card_univ, Fintype.card_coe, card_kSets]
    exact_mod_cast hle
  have hγ_nonneg : 0 ≤ γ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hCNk_pos)
  have hratio_Nk : (N.choose (k - 1) : ℝ) * (m : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
    have hnat : N.choose (k - 1) * m = N.choose k * k := by
      have := Nat.choose_succ_right_eq N (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - (k - 1) = m := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hγ_le_rβ : γ ≤ r * β := by
    dsimp only [γ, r, β]; rw [hm_eq_nk]
    have hcb' : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcb
    have hmul : (c : ℝ) * (m : ℝ) * (N.choose (k - 1) : ℝ) ≤ (b : ℝ) * (k : ℝ) * (N.choose k : ℝ) := by
      calc (c : ℝ) * (m : ℝ) * (N.choose (k - 1) : ℝ)
          = (c : ℝ) * ((N.choose (k - 1) : ℝ) * (m : ℝ)) := by ring
        _ = (c : ℝ) * ((N.choose k : ℝ) * (k : ℝ)) := by rw [hratio_Nk]
        _ ≤ (b : ℝ) * ((N.choose k : ℝ) * (k : ℝ)) := mul_le_mul_of_nonneg_right hcb' (by positivity)
        _ = (b : ℝ) * (k : ℝ) * (N.choose k : ℝ) := by ring
    rw [div_mul_div_comm, div_le_div_iff₀ hCNk_pos (mul_pos hm_pos' hCNk1_pos)]
    linarith
  let oneR : EuclideanSpace ℝ (KSet N (k - 1)) := eInd (k := k - 1) ∅
  let oneT : EuclideanSpace ℝ (KSet N k) := eInd (k := k) ∅
  let uB0 := uB - β • oneR
  let vh0 := vh - γ • oneT
  have hsum_uB : ∑ R : KSet N (k - 1), uB.ofLp R = (b : ℝ) := by
    simp only [uB, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcardB]
  have hsum_vh : ∑ T : KSet N k, vh.ofLp T = (c : ℝ) := by
    simp only [vh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcardH]
  have hmean_uB0 : ∑ R : KSet N (k - 1), uB0.ofLp R = 0 := by
    simp only [uB0, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      oneR, eInd, Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul, hsum_uB]
    have hβ_eq : β = (b : ℝ) / (N.choose (k - 1) : ℝ) := rfl
    rw [hβ_eq]; field_simp [hCNk1_pos.ne']; ring
  have hmean_vh0 : ∑ T : KSet N k, vh0.ofLp T = 0 := by
    simp only [vh0, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      oneT, eInd, Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul, hsum_vh]
    dsimp only [γ]; field_simp [hCNk_pos.ne']; ring
  have hnorm_uB0 : inner ℝ uB0 uB0 / (N.choose (k - 1) : ℝ) = β * (1 - β) := by
    have h1 : inner ℝ uB0 uB0 = (b : ℝ) - 2 * β * (b : ℝ) + β ^ 2 * (N.choose (k - 1) : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, uB0,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneR, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      have hsq : ∀ R : KSet N (k - 1), (uB.ofLp R - β) * (uB.ofLp R - β) =
          uB.ofLp R - 2 * β * uB.ofLp R + β ^ 2 := fun R => by dsimp only [uB]; split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_uB,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul]
      ring
    rw [h1]
    have hβ_eq : β = (b : ℝ) / (N.choose (k - 1) : ℝ) := rfl
    rw [hβ_eq]; field_simp [hCNk1_pos.ne']; ring
  have hnorm_vh0 : inner ℝ vh0 vh0 / (N.choose k : ℝ) = γ * (1 - γ) := by
    have h1 : inner ℝ vh0 vh0 = (c : ℝ) - 2 * γ * (c : ℝ) + γ ^ 2 * (N.choose k : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, vh0,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneT, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      have hsq : ∀ T : KSet N k, (vh.ofLp T - γ) * (vh.ofLp T - γ) =
          vh.ofLp T - 2 * γ * vh.ofLp T + γ ^ 2 := fun T => by dsimp only [vh]; split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_vh,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul]
      ring
    rw [h1]; dsimp only [γ]; field_simp [hCNk_pos.ne']; ring
  let opM := opK N k + ω • opU N k
  obtain ⟨hM_one, hmean_M⟩ := opM_const_and_mean hk hn ω
  have hinner_decomp : inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ) =
      (1 + ω) * β * γ + inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
    have huB_eq : uB = β • oneR + uB0 := by dsimp only [uB0]; abel
    have hvh_eq : vh = γ • oneT + vh0 := by dsimp only [vh0]; abel
    have h11 : inner ℝ oneR oneR = (N.choose (k - 1) : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, oneR, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, card_kSets, nsmul_eq_mul]
    have h1_uB0 : inner ℝ uB0 oneR = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, oneR, eInd] using hmean_uB0
    have h1_Mvh0 : inner ℝ oneR (opM vh0) = 0 := by
      have hm := hmean_M vh0 hmean_vh0
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, oneR, eInd, opM] using hm
    calc inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ)
        = inner ℝ (β • oneR + uB0) (γ • ((1 + ω) • oneR) + opM vh0) / (N.choose (k - 1) : ℝ) := by
            rw [huB_eq, hvh_eq, map_add, map_smul]; rw [show opM oneT = (1 + ω) • oneR from hM_one]
      _ = (β * (γ * (1 + ω)) * inner ℝ oneR oneR + inner ℝ uB0 (opM vh0)) / (N.choose (k - 1) : ℝ) := by
            rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
              inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
              h1_uB0, h1_Mvh0]
            simp only [conj_trivial]; ring
      _ = (1 + ω) * β * γ + inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
            rw [h11, add_div, mul_div_cancel_right₀ _ hCNk1_pos.ne']; ring
  have hinner_lb : β * (g_lb / (m.choose k : ℝ)) ≤ inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ) := by
    have hsum_lb : (b : ℝ) * (g_lb / (m.choose k : ℝ)) ≤ inner ℝ uB (opM vh) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opM,
        LinearMap.add_apply, LinearMap.smul_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc (b : ℝ) * (g_lb / (m.choose k : ℝ))
          = ∑ R : KSet N (k - 1), if isB R then g_lb / (m.choose k : ℝ) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardB]
        _ ≤ ∑ R : KSet N (k - 1), ((opK N k vh).ofLp R + ω * (opU N k vh).ofLp R) * uB.ofLp R := by
              refine Finset.sum_le_sum (fun R _ => ?_)
              dsimp only [uB]
              by_cases hR : isB R
              · rw [if_pos hR, if_pos hR, hUh_zero R hR, mul_zero, add_zero, mul_one]
                exact hKh_ge R hR
              · simp [hR]
    dsimp only [β]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_lb (le_of_lt hCNk1_pos)
  have hM_norm_sq : inner ℝ (opM vh0) (opM vh0) / (N.choose (k - 1) : ℝ) ≤
      (r * (1 + r) / 2) ^ 2 * (inner ℝ vh0 vh0 / (N.choose k : ℝ)) :=
    opM_norm_sq_le hk hn vh0 hmean_vh0
  have hCS : (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ)) ^ 2 ≤
      β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (γ * (1 - γ))) := by
    have h1 : (inner ℝ uB0 (opM vh0)) ^ 2 ≤ inner ℝ uB0 uB0 * inner ℝ (opM vh0) (opM vh0) := by
      have hnorm := abs_real_inner_le_norm uB0 (opM vh0)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
      exact hsq
    have h2 : (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ)) ^ 2 ≤
        (inner ℝ uB0 uB0 / (N.choose (k - 1) : ℝ)) *
        (inner ℝ (opM vh0) (opM vh0) / (N.choose (k - 1) : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    rw [hnorm_uB0] at h2
    have hβ_fac : 0 ≤ β * (1 - β) := mul_nonneg (le_of_lt hβ_pos) (by linarith)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hβ_fac)
    rw [← hnorm_vh0]; exact hM_norm_sq
  have hgr_rel : g_lb / (m.choose k : ℝ) = r * gr := by
    dsimp only [r, gr]; rw [hm_eq_nk, ← hm_def]
    have hid : (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) = (k : ℝ) * (m.choose k : ℝ) := by
      have hnat : m * (m - 1).choose (k - 1) = k * m.choose k := by
        have := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        have h1 : m - 1 + 1 = m := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      exact_mod_cast hnat
    rw [div_mul_div_comm, div_eq_div_iff hCm_pos.ne' (mul_ne_zero hm_pos'.ne' hCm1_pos.ne')]
    calc g_lb * ((m : ℝ) * ((m - 1).choose (k - 1) : ℝ))
        = g_lb * ((k : ℝ) * (m.choose k : ℝ)) := by rw [hid]
      _ = (k : ℝ) * g_lb * (m.choose k : ℝ) := by ring
  have hlb_ip : β * (r * gr) ≤ (1 + r * (1 - r) / 2) * β * γ +
      inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
    rw [← hgr_rel, ← hinner_decomp]; exact hinner_lb
  exact prop_2_1_algebra r β γ gr (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ))
    hr_pos hr_le hβ_pos hβ_le1 hγ_nonneg hγ_le_rβ hlb_ip hCS

/-- Helper for Lemma 2.2: averaging a block `(SU, SM)` over `Perm (3k-2) × Perm 3` equals `|Gj j| / |Aj j|`. -/
lemma lemma_2_2_avg_block {k : ℕ} (hk : 2 ≤ k) (y : Fin (3 * k + 1) → ℝ)
    (j : ℕ) (_hj3 : j ≤ 3) (hjk : j ≤ k)
    (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3))
    (hSU : SU.card = k - j) (hSM : SM.card = j) :
    let uEmb : Fin (3 * k - 2) ↪ Fin (3 * k + 1) :=
      ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let mEmb : Fin 3 ↪ Fin (3 * k + 1) :=
      ⟨fun i => ⟨3 * k - 2 + i.val, by have := i.isLt; omega⟩,
       fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
    let Aj := (kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)
    let Gj := (nonnegSets y k).filter (fun S => (S ∩ M).card = j)
    let G := Equiv.Perm (Fin (3 * k - 2)) × Equiv.Perm (Fin 3)
    (∑ g : G, if (SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)) ∈ nonnegSets y k
      then (1 : ℝ) else 0) / (Fintype.card G : ℝ) =
    (Gj.card : ℝ) / (Aj.card : ℝ) := by
  classical
  intro uEmb mEmb M Aj Gj G
  let U : Finset (Fin (3 * k + 1)) := univ.filter (fun i => i.val < 3 * k - 2)
  have hUM_disj : Disjoint U M := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [U, M, Finset.mem_filter] at h1 h2; omega
  have hUM_union : U ∪ M = univ := by
    ext i; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hu_lt : ∀ i : Fin (3 * k - 2), (uEmb i).val < 3 * k - 2 := fun i => i.isLt
  have hm_ge : ∀ i : Fin 3, 3 * k - 2 ≤ (mEmb i).val := fun i => by
    change 3 * k - 2 ≤ 3 * k - 2 + i.val; omega
  let f (g : G) : Finset (Fin (3 * k + 1)) :=
    SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)
  have hf_mem : ∀ g : G, f g ∈ Aj := by
    intro g
    have hdisj : Disjoint (SU.map (g.1.toEmbedding.trans uEmb)) (SM.map (g.2.toEmbedding.trans mEmb)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨i1, _, rfl⟩ := h1; obtain ⟨i2, _, h2'⟩ := h2
      have hlt := hu_lt (g.1 i1); have hge := hm_ge (g.2 i2); rw [h2'] at hge; omega
    have hM_inter : f g ∩ M = SM.map (g.2.toEmbedding.trans mEmb) := by
      ext a; simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, M, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i1, _, rfl⟩ | ⟨i2, hi2, rfl⟩, ha⟩
        · have := hu_lt (g.1 i1); omega
        · exact ⟨i2, hi2, rfl⟩
      · rintro ⟨i2, hi2, rfl⟩
        exact ⟨Or.inr ⟨i2, hi2, rfl⟩, hm_ge (g.2 i2)⟩
    simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hSU, hSM]; omega
    · rw [hM_inter, Finset.card_map, hSM]
  let fib (T : Finset (Fin (3 * k + 1))) : Finset G := univ.filter (fun g => f g = T)
  have hfib_eq : ∀ T₁ ∈ Aj, ∀ T₂ ∈ Aj, (fib T₁).card = (fib T₂).card := by
    intro T₁ hT₁ T₂ hT₂
    let U1 : Finset (Fin (3 * k - 2)) := univ.filter (fun i => uEmb i ∈ T₁)
    let U2 : Finset (Fin (3 * k - 2)) := univ.filter (fun i => uEmb i ∈ T₂)
    let M1 : Finset (Fin 3) := univ.filter (fun i => mEmb i ∈ T₁)
    let M2 : Finset (Fin 3) := univ.filter (fun i => mEmb i ∈ T₂)
    have hT_split : ∀ T ∈ Aj,
        (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).map uEmb ∪
        (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).map mEmb = T ∧
        (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).card = k - j ∧
        (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).card = j := by
      intro T hT
      simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hMU : (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).map mEmb = T ∩ M := by
        ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, M]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hm_ge i⟩
        · rintro ⟨haT, haM⟩
          let idx : Fin 3 := ⟨a.val - (3 * k - 2), by have := a.isLt; omega⟩
          have heq : mEmb idx = a := Fin.ext (by change 3 * k - 2 + (a.val - (3 * k - 2)) = a.val; omega)
          exact ⟨idx, by rwa [heq], heq⟩
      have hUU : (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).map uEmb = T ∩ U := by
        ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, U]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hu_lt i⟩
        · rintro ⟨haT, haU⟩
          exact ⟨⟨a.val, haU⟩, haT, Fin.ext rfl⟩
      have hunion : T ∩ U ∪ T ∩ M = T := by
        rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
      have hdisj : Disjoint (T ∩ U) (T ∩ M) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUM_disj
      have hcM : (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).card = j := by
        rw [← Finset.card_map mEmb, hMU, hT.2]
      have hcU : (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).card = k - j := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, hT.1.2, hT.2] at hsum
        rw [← Finset.card_map uEmb, hUU]; omega
      exact ⟨by rw [hUU, hMU, hunion], hcU, hcM⟩
    obtain ⟨hT1_eq, hU1_c, hM1_c⟩ := hT_split T₁ hT₁
    obtain ⟨hT2_eq, hU2_c, hM2_c⟩ := hT_split T₂ hT₂
    obtain ⟨πU, hπU⟩ := exists_perm_map_eq hU1_c hU2_c
    obtain ⟨πM, hπM⟩ := exists_perm_map_eq hM1_c hM2_c
    have hact : ∀ g : G, f g = T₁ ↔ f (πU * g.1, πM * g.2) = T₂ := by
      intro g
      have hmap_comp : ∀ (σ : Equiv.Perm (Fin (3 * k - 2))) (τ : Equiv.Perm (Fin 3)),
          f (σ, τ) = (SU.map σ.toEmbedding).map uEmb ∪ (SM.map τ.toEmbedding).map mEmb := by
        intro σ τ; simp [f, Finset.map_map]
      have hsep : ∀ (A₁ A₂ : Finset (Fin (3 * k - 2))) (B₁ B₂ : Finset (Fin 3)),
          A₁.map uEmb ∪ B₁.map mEmb = A₂.map uEmb ∪ B₂.map mEmb ↔ A₁ = A₂ ∧ B₁ = B₂ := by
        intro A₁ A₂ B₁ B₂
        constructor
        · intro heq
          have hA : A₁ = A₂ := by
            ext i
            have hi : uEmb i ∈ A₁.map uEmb ∪ B₁.map mEmb ↔ uEmb i ∈ A₂.map uEmb ∪ B₂.map mEmb := by rw [heq]
            have hnot : ∀ B : Finset (Fin 3), uEmb i ∉ B.map mEmb := by
              intro B hb; simp only [Finset.mem_map] at hb
              obtain ⟨j', _, hj'⟩ := hb; have := hu_lt i; have hge := hm_ge j'; rw [hj'] at hge; omega
            simpa [Finset.mem_union, hnot] using hi
          have hB : B₁ = B₂ := by
            ext i
            have hi : mEmb i ∈ A₁.map uEmb ∪ B₁.map mEmb ↔ mEmb i ∈ A₂.map uEmb ∪ B₂.map mEmb := by rw [heq]
            have hnot : ∀ A : Finset (Fin (3 * k - 2)), mEmb i ∉ A.map uEmb := by
              intro A ha; simp only [Finset.mem_map] at ha
              obtain ⟨j', _, hj'⟩ := ha; have := hm_ge i; have hlt := hu_lt j'; rw [hj'] at hlt; omega
            simpa [Finset.mem_union, hnot] using hi
          exact ⟨hA, hB⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rw [hmap_comp, hmap_comp, ← hT1_eq, ← hT2_eq, hsep, hsep]
      have h1 : (SU.map (πU * g.1).toEmbedding = U2) ↔ (SU.map g.1.toEmbedding = U1) := by
        have hcomp : SU.map (πU * g.1).toEmbedding = (SU.map g.1.toEmbedding).map πU.toEmbedding := by
          rw [Finset.map_map]; rfl
        rw [hcomp]
        dsimp only [U2, U1]
        rw [← hπU]
        exact ⟨fun h => Finset.map_injective πU.toEmbedding h, fun h => by rw [h]⟩
      have h2 : (SM.map (πM * g.2).toEmbedding = M2) ↔ (SM.map g.2.toEmbedding = M1) := by
        have hcomp : SM.map (πM * g.2).toEmbedding = (SM.map g.2.toEmbedding).map πM.toEmbedding := by
          rw [Finset.map_map]; rfl
        rw [hcomp]
        dsimp only [M2, M1]
        rw [← hπM]
        exact ⟨fun h => Finset.map_injective πM.toEmbedding h, fun h => by rw [h]⟩
      rw [h1, h2]
    refine Finset.card_bij (fun g _ => (πU * g.1, πM * g.2)) ?_ ?_ ?_
    · intro g hg
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (hact g).mp hg
    · intro g₁ _ g₂ _ heq
      ext1
      · exact mul_left_cancel (congrArg Prod.fst heq)
      · exact mul_left_cancel (congrArg Prod.snd heq)
    · intro g hg
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨(πU⁻¹ * g.1, πM⁻¹ * g.2), ?_, by ext1 <;> simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hact]; simpa using hg
  let T0 : Finset (Fin (3 * k + 1)) := f (1, 1)
  have hT0 : T0 ∈ Aj := hf_mem (1, 1)
  have hG_eq : (Fintype.card G : ℝ) = (Aj.card : ℝ) * ((fib T0).card : ℝ) := by
    have hnat : Fintype.card G = Aj.card * (fib T0).card := by
      calc Fintype.card G = (univ : Finset G).card := rfl
        _ = ∑ T ∈ Aj, (fib T).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, fib,
                Finset.mem_filter, true_and, true_iff]
              exact ⟨f g, hf_mem g, rfl⟩
            · intro T₁ _ T₂ _ hne
              change Disjoint (fib T₁) (fib T₂)
              rw [Finset.disjoint_left]; intro g h1 h2
              simp only [fib, Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
        _ = ∑ _T ∈ Aj, (fib T0).card := Finset.sum_congr rfl (fun T hT => hfib_eq T hT T0 hT0)
        _ = Aj.card * (fib T0).card := by simp
    exact_mod_cast hnat
  have hnum_eq : ∑ g : G, (if f g ∈ nonnegSets y k then (1 : ℝ) else 0) =
      (Gj.card : ℝ) * ((fib T0).card : ℝ) := by
    have hnat : (univ.filter (fun g : G => f g ∈ nonnegSets y k)).card = Gj.card * (fib T0).card := by
      calc (univ.filter (fun g : G => f g ∈ nonnegSets y k)).card
          = ∑ T ∈ Gj, (fib T).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext g
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib, Gj]
                constructor
                · intro hgood
                  exact ⟨f g, ⟨hgood, (Finset.mem_filter.mp (hf_mem g)).2⟩, rfl⟩
                · rintro ⟨T, ⟨hTgood, _⟩, rfl⟩; exact hTgood
              · intro T₁ _ T₂ _ hne
                change Disjoint (fib T₁) (fib T₂)
                rw [Finset.disjoint_left]; intro g h1 h2
                simp only [fib, Finset.mem_filter] at h1 h2
                exact hne (h1.2.symm.trans h2.2)
        _ = ∑ _T ∈ Gj, (fib T0).card := by
              refine Finset.sum_congr rfl (fun T hT => ?_)
              have hTAj : T ∈ Aj := by
                simp only [Gj, nonnegSets, Aj, Finset.mem_filter] at hT ⊢
                exact ⟨hT.1.1, hT.2⟩
              exact hfib_eq T hTAj T0 hT0
        _ = Gj.card * (fib T0).card := by simp
    calc ∑ g : G, (if f g ∈ nonnegSets y k then (1 : ℝ) else 0)
        = ((univ.filter (fun g : G => f g ∈ nonnegSets y k)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (Gj.card : ℝ) * ((fib T0).card : ℝ) := by exact_mod_cast hnat
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1, 1)⟩; exact_mod_cast this
  have hfib_pos : ((fib T0).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hG_eq; linarith
  rw [hnum_eq, hG_eq, mul_div_mul_right _ _ hfib_pos]

/-- Generic 3-block partition inequality for Lemma 2.2: given a partition of `Fin (3k-2)` into
`(SU0, SU1, SU2)` and of `{0, 1} ⊆ Fin 3` into `(SM0, SM1, SM2)` such that `|SU_i| + |SM_i| = k`,
if every marked weight is negative and `∑ y ≥ 0`, then `p_{|SM0|} + p_{|SM1|} + p_{|SM2|} ≥ 1`. -/
lemma lemma_2_2_part_ineq {k : ℕ} (hk : 2 ≤ k) (y : Fin (3 * k + 1) → ℝ)
    (hy_sum : 0 ≤ ∑ i, y i)
    (hM_neg : ∀ i : Fin (3 * k + 1), 3 * k - 2 ≤ i.val → y i < 0)
    (j0 j1 j2 : ℕ) (hj0 : j0 ≤ 3) (hj1 : j1 ≤ 3) (hj2 : j2 ≤ 3)
    (hj0k : j0 ≤ k) (hj1k : j1 ≤ k) (hj2k : j2 ≤ k)
    (SU0 SU1 SU2 : Finset (Fin (3 * k - 2)))
    (SM0 SM1 SM2 : Finset (Fin 3))
    (hSU0 : SU0.card = k - j0) (hSU1 : SU1.card = k - j1) (hSU2 : SU2.card = k - j2)
    (hSM0 : SM0.card = j0) (hSM1 : SM1.card = j1) (hSM2 : SM2.card = j2)
    (hdU01 : Disjoint SU0 SU1) (hdU02 : Disjoint SU0 SU2) (hdU12 : Disjoint SU1 SU2)
    (huU : SU0 ∪ SU1 ∪ SU2 = univ)
    (hdM01 : Disjoint SM0 SM1) (hdM02 : Disjoint SM0 SM2) (hdM12 : Disjoint SM1 SM2)
    (huM : SM0 ∪ SM1 ∪ SM2 = (univ : Finset (Fin 3)).erase ⟨2, by decide⟩) :
    let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
    let p (j : ℕ) : ℝ :=
      (((nonnegSets y k).filter (fun S => (S ∩ M).card = j)).card : ℝ) /
      (((kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)).card : ℝ)
    1 ≤ p j0 + p j1 + p j2 := by
  classical
  intro M p
  let uEmb : Fin (3 * k - 2) ↪ Fin (3 * k + 1) :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let mEmb : Fin 3 ↪ Fin (3 * k + 1) :=
    ⟨fun i => ⟨3 * k - 2 + i.val, by have := i.isLt; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hu_lt : ∀ i : Fin (3 * k - 2), (uEmb i).val < 3 * k - 2 := fun i => i.isLt
  have hm_ge : ∀ i : Fin 3, 3 * k - 2 ≤ (mEmb i).val := fun i => by
    change 3 * k - 2 ≤ 3 * k - 2 + i.val; omega
  let G := Equiv.Perm (Fin (3 * k - 2)) × Equiv.Perm (Fin 3)
  let mkB (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3)) (g : G) : Finset (Fin (3 * k + 1)) :=
    SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)
  have hmk_disj : ∀ (SUa SUb : Finset (Fin (3 * k - 2))) (SMa SMb : Finset (Fin 3)) (g : G),
      Disjoint SUa SUb → Disjoint SMa SMb → Disjoint (mkB SUa SMa g) (mkB SUb SMb g) := by
    intro SUa SUb SMa SMb g hdU hdM
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [mkB, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding] at h1 h2
    rcases h1 with ⟨i1, hi1, rfl⟩ | ⟨j1, hj1, rfl⟩
    · rcases h2 with ⟨i2, hi2, heq⟩ | ⟨j2, _, heq⟩
      · exact Finset.disjoint_left.mp hdU hi1 (g.1.injective (uEmb.injective heq) ▸ hi2)
      · have := hu_lt (g.1 i1); have hge := hm_ge (g.2 j2); rw [heq] at hge; omega
    · rcases h2 with ⟨i2, _, heq⟩ | ⟨j2, hj2, heq⟩
      · have := hm_ge (g.2 j1); have hlt := hu_lt (g.1 i2); rw [heq] at hlt; omega
      · exact Finset.disjoint_left.mp hdM hj1 (g.2.injective (mEmb.injective heq) ▸ hj2)
  have hmk_card : ∀ (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3)) (j : ℕ) (g : G),
      j ≤ k → SU.card = k - j → SM.card = j → (mkB SU SM g).card = k := by
    intro SU SM j g hjk hU hM
    have hd : Disjoint (SU.map (g.1.toEmbedding.trans uEmb)) (SM.map (g.2.toEmbedding.trans mEmb)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨i, _, rfl⟩ := h1; obtain ⟨l, _, heq⟩ := h2
      have := hu_lt (g.1 i); have hge := hm_ge (g.2 l); rw [heq] at hge; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hU, hM]; omega
  let B0 := mkB SU0 SM0
  let B1 := mkB SU1 SM1
  let B2 := mkB SU2 SM2
  have hgood_g : ∀ g : G, (1 : ℝ) ≤
      (if B0 g ∈ nonnegSets y k then 1 else 0) +
      (if B1 g ∈ nonnegSets y k then 1 else 0) +
      (if B2 g ∈ nonnegSets y k then 1 else 0) := by
    intro g
    let del := mEmb (g.2 ⟨2, by decide⟩)
    have hdel_neg : y del < 0 := hM_neg del (hm_ge _)
    have hd01 := hmk_disj SU0 SU1 SM0 SM1 g hdU01 hdM01
    have hd02 := hmk_disj SU0 SU2 SM0 SM2 g hdU02 hdM02
    have hd12 := hmk_disj SU1 SU2 SM1 SM2 g hdU12 hdM12
    have hunion : B0 g ∪ B1 g ∪ B2 g = (univ : Finset (Fin (3 * k + 1))).erase del := by
      ext a
      have hU_mem : ∀ x : Fin (3 * k - 2), x ∈ SU0 ∨ x ∈ SU1 ∨ x ∈ SU2 := fun x => by
        have hx : x ∈ SU0 ∪ SU1 ∪ SU2 := huU.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hx; tauto
      have hM_mem : ∀ x : Fin 3, x ∈ SM0 ∨ x ∈ SM1 ∨ x ∈ SM2 ↔ x ≠ ⟨2, by decide⟩ := fun x => by
        have hx : x ∈ SM0 ∪ SM1 ∪ SM2 ↔ x ∈ (univ : Finset (Fin 3)).erase ⟨2, by decide⟩ := by rw [huM]
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hx; tauto
      simp only [B0, B1, B2, mkB, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h
        have hcases : (∃ i : Fin (3 * k - 2), uEmb (g.1 i) = a) ∨
            (∃ l : Fin 3, (l ∈ SM0 ∨ l ∈ SM1 ∨ l ∈ SM2) ∧ mEmb (g.2 l) = a) := by
          rcases h with ((⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩) | (⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩)) | (⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩)
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inl hl, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inr (Or.inl hl), rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inr (Or.inr hl), rfl⟩
        rcases hcases with ⟨i, rfl⟩ | ⟨l, hl, rfl⟩
        · intro heq; have h1 := hu_lt (g.1 i); have h2 := hm_ge (g.2 ⟨2, by decide⟩)
          have h3 : (uEmb (g.1 i)).val = (mEmb (g.2 ⟨2, by decide⟩)).val := congrArg Fin.val heq
          omega
        · intro heq; exact (hM_mem l).mp hl (g.2.injective (mEmb.injective heq))
      · intro hne
        by_cases ha : a.val < 3 * k - 2
        · let i := g.1.symm ⟨a.val, ha⟩
          have ha_eq : uEmb (g.1 i) = a := by
            apply Fin.ext; change (g.1 i).val = a.val; simp [i]
          rcases hU_mem i with h0 | h1 | h2
          · exact Or.inl (Or.inl (Or.inl ⟨i, h0, ha_eq⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨i, h1, ha_eq⟩))
          · exact Or.inr (Or.inl ⟨i, h2, ha_eq⟩)
        · let l := g.2.symm ⟨a.val - (3 * k - 2), by have := a.isLt; omega⟩
          have ha_eq : mEmb (g.2 l) = a := by
            apply Fin.ext; change 3 * k - 2 + (g.2 l).val = a.val; simp [l]; omega
          have hl_ne : l ≠ ⟨2, by decide⟩ := fun h => hne (by rw [← ha_eq, h])
          rcases (hM_mem l).mpr hl_ne with h0 | h1 | h2
          · exact Or.inl (Or.inl (Or.inr ⟨l, h0, ha_eq⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨l, h1, ha_eq⟩))
          · exact Or.inr (Or.inr ⟨l, h2, ha_eq⟩)
    have hsum_pos : 0 < ssum y (B0 g) + ssum y (B1 g) + ssum y (B2 g) := by
      have hsum_eq : ssum y (B0 g) + ssum y (B1 g) + ssum y (B2 g) = ∑ i, y i - y del := by
        simp only [ssum]
        rw [← Finset.sum_union hd01,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), hunion]
        linarith [Finset.add_sum_erase univ y (Finset.mem_univ del)]
      linarith
    have hc0 := hmk_card SU0 SM0 j0 g hj0k hSU0 hSM0
    have hc1 := hmk_card SU1 SM1 j1 g hj1k hSU1 hSM1
    have hc2 := hmk_card SU2 SM2 j2 g hj2k hSU2 hSM2
    by_cases h0 : 0 ≤ ssum y (B0 g)
    · have hm : B0 g ∈ nonnegSets y k := by
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hc0⟩, h0⟩
      rw [if_pos hm]; split_ifs <;> linarith
    · by_cases h1 : 0 ≤ ssum y (B1 g)
      · have hm : B1 g ∈ nonnegSets y k := by
          rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc1⟩, h1⟩
        rw [if_pos hm]; split_ifs <;> linarith
      · have h2 : 0 ≤ ssum y (B2 g) := by linarith
        have hm : B2 g ∈ nonnegSets y k := by
          rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc2⟩, h2⟩
        rw [if_pos hm]; split_ifs <;> linarith
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1, 1)⟩; exact_mod_cast this
  have havg_sum : 1 ≤
      (∑ g : G, if B0 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
      (∑ g : G, if B1 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
      (∑ g : G, if B2 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) := by
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      le_div_iff₀ hG_pos, one_mul]
    calc (Fintype.card G : ℝ) = ∑ _g : G, (1 : ℝ) := by simp
      _ ≤ ∑ g : G, ((if B0 g ∈ nonnegSets y k then 1 else 0) +
          (if B1 g ∈ nonnegSets y k then 1 else 0) +
          (if B2 g ∈ nonnegSets y k then 1 else 0)) := Finset.sum_le_sum (fun g _ => hgood_g g)
  rw [lemma_2_2_avg_block hk y j0 hj0 hj0k SU0 SM0 hSU0 hSM0,
      lemma_2_2_avg_block hk y j1 hj1 hj1k SU1 SM1 hSU1 hSM1,
      lemma_2_2_avg_block hk y j2 hj2 hj2k SU2 SM2 hSU2 hSM2] at havg_sum
  exact havg_sum

/-- Strengthened Lemma 2.2: for all `k ≥ 2`,
`4 * (2k - 1) * |G| ≥ (7k - 2) * C(3k - 2, k)` for any `3k + 1` real weights with nonnegative sum! -/
lemma lemma_2_2_strong {k : ℕ} (hk : 2 ≤ k) (x : Fin (3 * k + 1) → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (7 * k - 2) * (3 * k - 2).choose k ≤ 4 * (2 * k - 1) * (nonnegSets x k).card := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_perm x
  rw [← nonnegSets_card_comp_equiv x e]
  set y := x ∘ e
  have hy_sum : 0 ≤ ∑ i, y i := by
    have : ∑ i, y i = ∑ i, x i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    linarith
  have hy_anti : Antitone y := he
  let U : Finset (Fin (3 * k + 1)) := univ.filter (fun i => i.val < 3 * k - 2)
  let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
  have hU_card : U.card = 3 * k - 2 := by
    have hbij : (univ : Finset (Fin (3 * k - 2))).card = U.card := by
      refine Finset.card_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i _; simp [U, i.isLt]
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hUM_disj : Disjoint U M := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [U, M, Finset.mem_filter] at h1 h2; omega
  have hUM_union : U ∪ M = univ := by
    ext i; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hM_card : M.card = 3 := by
    have := Finset.card_union_of_disjoint hUM_disj
    rw [hUM_union, Finset.card_univ, Fintype.card_fin, hU_card] at this; omega
  by_cases hall : ∀ S ∈ U.powersetCard k, 0 ≤ ssum y S
  · have hsub : U.powersetCard k ⊆ nonnegSets y k := by
      intro S hS
      rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hS).2⟩, hall S hS⟩
    have h1 : (3 * k - 2).choose k ≤ (nonnegSets y k).card := by
      rw [← hU_card, ← Finset.card_powersetCard]; exact Finset.card_le_card hsub
    exact Nat.mul_le_mul (by omega : 7 * k - 2 ≤ 4 * (2 * k - 1)) h1
  push Not at hall
  obtain ⟨S0, hS0_mem, hS0_neg⟩ := hall
  have hM_neg : ∀ m : Fin (3 * k + 1), 3 * k - 2 ≤ m.val → y m < 0 := by
    intro m hm
    have hle_all : ∀ s ∈ S0, y m ≤ y s := by
      intro s hs
      have hsU := (Finset.mem_powersetCard.mp hS0_mem).1 hs
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hsU
      exact hy_anti (show s ≤ m by change s.val ≤ m.val; omega)
    have hsum_le : (k : ℝ) * y m ≤ ssum y S0 := by
      calc (k : ℝ) * y m = ∑ _s ∈ S0, y m := by
            rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS0_mem).2, nsmul_eq_mul]
        _ ≤ ∑ s ∈ S0, y s := Finset.sum_le_sum hle_all
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith
  let Aj (j : ℕ) := (kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)
  let Gj (j : ℕ) := (nonnegSets y k).filter (fun S => (S ∩ M).card = j)
  have hAj_card : ∀ j, j ≤ 3 → j ≤ k → (Aj j).card = (3).choose j * (3 * k - 2).choose (k - j) := by
    intro j _ hjk
    have hbij : (Aj j).card = (M.powersetCard j ×ˢ U.powersetCard (k - j)).card := by
      refine Finset.card_bij (fun S _ => (S ∩ M, S ∩ U)) ?_ ?_ ?_
      · intro S hS
        simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
        have hunion : S ∩ U ∪ S ∩ M = S := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        have hdisj : Disjoint (S ∩ U) (S ∩ M) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUM_disj
        have hsum := Finset.card_union_of_disjoint hdisj
        have hSc : S.card = k := hS.1.2
        have hSMc : (S ∩ M).card = j := hS.2
        rw [hunion, hSc, hSMc] at hsum
        dsimp only; omega
      · intro S₁ _ S₂ _ heq
        have h1 : S₁ ∩ M = S₂ ∩ M := congrArg Prod.fst heq
        have h2 : S₁ ∩ U = S₂ ∩ U := congrArg Prod.snd heq
        have hu1 : S₁ ∩ U ∪ S₁ ∩ M = S₁ := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        have hu2 : S₂ ∩ U ∪ S₂ ∩ M = S₂ := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        rw [← hu1, ← hu2, h1, h2]
      · rintro ⟨B, C⟩ hBC
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hBC
        have hdisj : Disjoint B C := Disjoint.mono hBC.1.1 hBC.2.1 hUM_disj.symm
        have hBM : (B ∪ C) ∩ M = B := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBC.1.1,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hBC.2.1 hUM_disj),
            Finset.union_empty]
        have hCU : (B ∪ C) ∩ U = C := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBC.2.1,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hBC.1.1 hUM_disj.symm),
            Finset.empty_union]
        refine ⟨B ∪ C, ?_, by exact Prod.ext hBM hCU⟩
        simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hBM, hBC.1.2]⟩
        rw [Finset.card_union_of_disjoint hdisj, hBC.1.2, hBC.2.2]; omega
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hM_card, hU_card]
  have hcard_int : ∀ a b : ℕ, a ≤ b → b ≤ 3 * k - 2 →
      ((univ : Finset (Fin (3 * k - 2))).filter (fun i => a ≤ i.val ∧ i.val < b)).card = b - a := by
    intro a b hab hb
    have hbij : (univ : Finset (Fin (b - a))).card =
        ((univ : Finset (Fin (3 * k - 2))).filter (fun i => a ≤ i.val ∧ i.val < b)).card := by
      refine Finset.card_bij (fun i _ => ⟨a + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
      · intro a₁ _ a₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro b' hb'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        exact ⟨⟨b'.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  let p0 : ℝ := ((Gj 0).card : ℝ) / ((Aj 0).card : ℝ)
  let p1 : ℝ := ((Gj 1).card : ℝ) / ((Aj 1).card : ℝ)
  let p2 : ℝ := ((Gj 2).card : ℝ) / ((Aj 2).card : ℝ)
  have hineq1 : 1 ≤ p0 + 2 * p1 := by
    let SU0 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 0 ≤ i.val ∧ i.val < k)
    let SU1 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => k ≤ i.val ∧ i.val < 2 * k - 1)
    let SU2 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 2 * k - 1 ≤ i.val ∧ i.val < 3 * k - 2)
    let SM1 : Finset (Fin 3) := {⟨0, by decide⟩}
    let SM2 : Finset (Fin 3) := {⟨1, by decide⟩}
    have h := lemma_2_2_part_ineq hk y hy_sum hM_neg 0 1 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) SU0 SU1 SU2 ∅ SM1 SM2
      (by rw [hcard_int 0 k (by omega) (by omega)])
      (by rw [hcard_int k (2 * k - 1) (by omega) (by omega)]; omega)
      (by rw [hcard_int (2 * k - 1) (3 * k - 2) (by omega) le_rfl]; omega)
      (by simp) (by simp [SM1]) (by simp [SM2])
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU1, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU2, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU1, SU2, Finset.mem_filter] at h1 h2; omega)
      (by ext i; simp only [SU0, SU1, SU2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; have := i.isLt; omega)
      (by simp) (by simp) (by decide)
      (by decide)
    linarith
  have hineq2 : 1 ≤ 2 * p0 + p2 := by
    let SU0 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 0 ≤ i.val ∧ i.val < k)
    let SU1 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => k ≤ i.val ∧ i.val < 2 * k)
    let SU2 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 2 * k ≤ i.val ∧ i.val < 3 * k - 2)
    let SM2 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have h := lemma_2_2_part_ineq hk y hy_sum hM_neg 0 0 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) SU0 SU1 SU2 ∅ ∅ SM2
      (by rw [hcard_int 0 k (by omega) (by omega)])
      (by rw [hcard_int k (2 * k) (by omega) (by omega)]; omega)
      (by rw [hcard_int (2 * k) (3 * k - 2) (by omega) le_rfl]; omega)
      (by simp) (by simp) (by decide)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU1, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU2, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU1, SU2, Finset.mem_filter] at h1 h2; omega)
      (by ext i; simp only [SU0, SU1, SU2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; have := i.isLt; omega)
      (by simp) (by simp) (by simp)
      (by decide)
    linarith
  have hG_ge : (Gj 0).card + (Gj 1).card + (Gj 2).card ≤ (nonnegSets y k).card := by
    have hd01 : Disjoint (Gj 0) (Gj 1) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hd02 : Disjoint (Gj 0) (Gj 2) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hd12 : Disjoint (Gj 1) (Gj 2) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hsub : Gj 0 ∪ Gj 1 ∪ Gj 2 ⊆ nonnegSets y k :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01] at hcard
    exact hcard
  have hA0 : (Aj 0).card = (3 * k - 2).choose k := by simpa using hAj_card 0 (by omega) (by omega)
  have hA1 : (Aj 1).card = 3 * (3 * k - 2).choose (k - 1) := by simpa using hAj_card 1 (by omega) (by omega)
  have hA2 : (Aj 2).card = 3 * (3 * k - 2).choose (k - 2) := by simpa using hAj_card 2 (by omega) (by omega)
  have hA0_pos : (0 : ℝ) < ((3 * k - 2).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k - 2)
  have hA1_pos : (0 : ℝ) < ((Aj 1).card : ℝ) := by
    rw [hA1]; exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega : k - 1 ≤ 3 * k - 2))
  have hA2_pos : (0 : ℝ) < ((Aj 2).card : ℝ) := by
    rw [hA2]; exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega : k - 2 ≤ 3 * k - 2))
  have hnat1 : (2 * k - 1) * (3 * k - 2).choose (k - 1) = k * (3 * k - 2).choose k := by
    have := Nat.choose_succ_right_eq (3 * k - 2) (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : 3 * k - 2 - (k - 1) = 2 * k - 1 := by omega
    rw [h1, h2] at this; linarith
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith only [hk2_r]
  have hratio1 : ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) = (3 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
    rw [hA0, hA1]
    have hc : ((2 * k - 1 : ℕ) : ℝ) * ((3 * k - 2).choose (k - 1) : ℝ) =
        (k : ℝ) * ((3 * k - 2).choose k : ℝ) := by exact_mod_cast hnat1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
    rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff hA0_pos.ne' h2k1_pos.ne']
    calc (3 : ℝ) * ((3 * k - 2).choose (k - 1) : ℝ) * (2 * (k : ℝ) - 1)
        = 3 * ((2 * (k : ℝ) - 1) * ((3 * k - 2).choose (k - 1) : ℝ)) := by ring
      _ = 3 * ((k : ℝ) * ((3 * k - 2).choose k : ℝ)) := by rw [hc]
      _ = 3 * (k : ℝ) * ((3 * k - 2).choose k : ℝ) := by ring
  have hratio2 : (1 : ℝ) / 2 ≤ ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) := by
    rw [hA0, hA2]
    have hnat2 : (2 * k) * (3 * k - 2).choose (k - 2) = (k - 1) * (3 * k - 2).choose (k - 1) := by
      have := Nat.choose_succ_right_eq (3 * k - 2) (k - 2)
      have h1 : k - 2 + 1 = k - 1 := by omega
      have h2 : 3 * k - 2 - (k - 2) = 2 * k := by omega
      rw [h1, h2] at this; linarith
    have hnat_fin : (3 * k - 2).choose k ≤ 2 * (3 * (3 * k - 2).choose (k - 2)) := by
      have hmul : (2 * k) * (2 * k - 1) * (3 * k - 2).choose k ≤
          (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2))) := by
        have hL : (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2))) =
            6 * (k - 1) * k * (3 * k - 2).choose k := by
          calc (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2)))
              = 6 * (2 * k - 1) * (2 * k * (3 * k - 2).choose (k - 2)) := by ring
            _ = 6 * (2 * k - 1) * ((k - 1) * (3 * k - 2).choose (k - 1)) := by rw [hnat2]
            _ = 6 * (k - 1) * ((2 * k - 1) * (3 * k - 2).choose (k - 1)) := by ring
            _ = 6 * (k - 1) * (k * (3 * k - 2).choose k) := by rw [hnat1]
            _ = 6 * (k - 1) * k * (3 * k - 2).choose k := by ring
        rw [hL]
        have hk1 : (k - 1) + 1 = k := by omega
        have h2k1 : (2 * k - 1) + 1 = 2 * k := by omega
        exact Nat.mul_le_mul_right _ (by nlinarith only [hk, hk1, h2k1])
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
    have hr : ((3 * k - 2).choose k : ℝ) ≤ 2 * (3 * ((3 * k - 2).choose (k - 2) : ℝ)) := by
      exact_mod_cast hnat_fin
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hA0_pos]
    linarith only [hr]
  have hp2_nn : 0 ≤ p2 := by dsimp only [p2]; positivity
  have hcomb_real : ((7 * (k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1))) ≤
      ((nonnegSets y k).card : ℝ) / ((3 * k - 2).choose k : ℝ) := by
    have hsum_G : p0 + ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) * p1 +
        ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 ≤
        ((nonnegSets y k).card : ℝ) / ((3 * k - 2).choose k : ℝ) := by
      have h1 : p0 + ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) * p1 +
          ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 =
          (((Gj 0).card : ℝ) + ((Gj 1).card : ℝ) + ((Gj 2).card : ℝ)) / ((3 * k - 2).choose k : ℝ) := by
        dsimp only [p0, p1, p2]; rw [hA0] at *
        field_simp [hA0_pos.ne', hA1_pos.ne', hA2_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hG_ge) (le_of_lt hA0_pos)
    rw [hratio1] at hsum_G
    let a : ℝ := 3 * (k : ℝ) / (2 * (2 * (k : ℝ) - 1))
    let b : ℝ := ((k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1))
    have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have hb_nn : 0 ≤ b := by
      dsimp only [b]; exact div_nonneg (by linarith only [hk2_r]) (by positivity)
    have hab : a + b = (7 * (k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1)) := by
      dsimp only [a, b]; field_simp [h2k1_pos.ne']; ring
    have hc0 : a + 2 * b = 1 := by
      dsimp only [a, b]
      have hne2 : 2 * (2 * (k : ℝ) - 1) ≠ 0 := by positivity
      have hne4 : 4 * (2 * (k : ℝ) - 1) ≠ 0 := by positivity
      rw [mul_div_assoc', div_add_div _ _ hne2 hne4, div_eq_one_iff_eq (mul_ne_zero hne2 hne4)]
      ring
    have hc1 : 2 * a = 3 * (k : ℝ) / (2 * (k : ℝ) - 1) := by dsimp only [a]; field_simp [h2k1_pos.ne']
    have hc2 : b ≤ 1 / 2 := by
      dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith only [hk2_r]
    have hstep1 : a + b ≤ a * (p0 + 2 * p1) + b * (2 * p0 + p2) := by
      nlinarith only [ha_nn, hb_nn, hineq1, hineq2]
    have hlin : a * (p0 + 2 * p1) + b * (2 * p0 + p2) =
        (a + 2 * b) * p0 + (2 * a) * p1 + b * p2 := by ring
    rw [hlin, hc0, hc1, one_mul] at hstep1
    have hp2_le : b * p2 ≤ ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 :=
      mul_le_mul_of_nonneg_right (hc2.trans hratio2) hp2_nn
    linarith only [hab, hstep1, hp2_le, hsum_G]
  have hfin_r : (7 * (k : ℝ) - 2) * ((3 * k - 2).choose k : ℝ) ≤
      4 * (2 * (k : ℝ) - 1) * ((nonnegSets y k).card : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hA0_pos] at hcomb_real; linarith only [hcomb_real]
  have hc7 : ((7 * k - 2 : ℕ) : ℝ) = 7 * (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 7 * k), Nat.cast_mul]; norm_num
  have hc2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul]; norm_num
  have hfin_cast : (((7 * k - 2) * (3 * k - 2).choose k : ℕ) : ℝ) ≤
      ((4 * (2 * k - 1) * (nonnegSets y k).card : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc7, hc2, Nat.cast_ofNat]
    exact hfin_r
  exact_mod_cast hfin_cast

/- ### Section 4: Moment inequalities (Lemmas 3.1, 3.2, Prop 3.3, Lemma 3.4, Polynomial Holder) -/

/-- Convenience quantities attached to a `NormWeights N k`. -/
noncomputable def NormWeights.x0 {N k : ℕ} (W : NormWeights N k) : ℝ :=
  W.x ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩

noncomputable def NormWeights.d {N k : ℕ} (W : NormWeights N k) : ℝ :=
  ∑ i : Fin N, (W.x i) ^ 2

noncomputable def NormWeights.dp {N k : ℕ} (W : NormWeights N k) : ℝ :=
  avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) / lam N k

noncomputable def NormWeights.dm {N k : ℕ} (W : NormWeights N k) : ℝ :=
  avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) / lam N k

noncomputable def NormWeights.mu {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) / (N.choose k : ℝ)

noncomputable def NormWeights.beta {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S =>
    (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin N) ∈ S ∧
    ssum W.x S < 0)).card : ℝ) / ((N - 1).choose (k - 1) : ℝ)

noncomputable def NormWeights.gamma {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S =>
    (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin N) ∉ S ∧
    0 < ssum W.x S)).card : ℝ) / ((N - 1).choose k : ℝ)

noncomputable def NormWeights.bhat {N k : ℕ} (W : NormWeights N k) : ℝ :=
  ((N : ℝ) - 1) * W.beta / (k : ℝ)

lemma NormWeights.dp_add_dm {N k : ℕ} (W : NormWeights N k) : W.dp + W.dm = W.d := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dp NormWeights.dm NormWeights.d
  rw [← add_div]
  have hsum : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) +
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = avgK N k (fun S => (ssum W.x S) ^ 2) := by
    unfold avgK
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  rw [hsum, avgK_ssum_sq W.hk W.hkN W.hsum, mul_div_cancel_left₀ _ hlam.ne']

lemma NormWeights.dp_nonneg {N k : ℕ} (W : NormWeights N k) : 0 ≤ W.dp := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dp avgK
  exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
    (le_of_lt hlam)

lemma NormWeights.dm_nonneg {N k : ℕ} (W : NormWeights N k) : 0 ≤ W.dm := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dm avgK
  exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
    (le_of_lt hlam)

lemma NormWeights.mu_pos_and_dp_ge {N k : ℕ} (W : NormWeights N k) :
    0 < W.mu ∧ lam N k / W.mu ≤ W.dp := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hsum1 : ∑ S ∈ P, ssum W.x S = (N.choose k : ℝ) * lam N k := by
    have h1 := W.hnorm
    unfold avgK at h1
    have h2 : ∑ S ∈ kSets N k, max (ssum W.x S) 0 = (N.choose k : ℝ) * lam N k := by
      rw [div_eq_iff hC_pos.ne'] at h1; linarith
    rw [← h2]
    calc ∑ S ∈ P, ssum W.x S
        = ∑ S ∈ kSets N k, if 0 < ssum W.x S then ssum W.x S else 0 := Finset.sum_filter _ _
      _ = ∑ S ∈ kSets N k, max (ssum W.x S) 0 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]
  have hsum2 : ∑ S ∈ P, (ssum W.x S) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
    have h1 : ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
      unfold NormWeights.dp avgK
      field_simp [hC_pos.ne', hlam.ne']
    rw [← h1]
    calc ∑ S ∈ P, (ssum W.x S) ^ 2
        = ∑ S ∈ kSets N k, if 0 < ssum W.x S then (ssum W.x S) ^ 2 else 0 := Finset.sum_filter _ _
      _ = ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]; ring
  have hCS : (∑ S ∈ P, ssum W.x S) ^ 2 ≤ (P.card : ℝ) * ∑ S ∈ P, (ssum W.x S) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum1, hsum2] at hCS
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hCS
    have : 0 < ((N.choose k : ℝ) * lam N k) ^ 2 := sq_pos_of_pos (mul_pos hC_pos hlam)
    linarith
  have hmu_pos : 0 < W.mu := div_pos hP_pos hC_pos
  refine ⟨hmu_pos, ?_⟩
  rw [div_le_iff₀ hmu_pos]
  dsimp only [NormWeights.mu]
  have hfac : ((N.choose k : ℝ) * lam N k) * lam N k ≤
      ((N.choose k : ℝ) * lam N k) * (W.dp * ((P.card : ℝ) / (N.choose k : ℝ))) := by
    have hL : ((N.choose k : ℝ) * lam N k) ^ 2 = (N.choose k : ℝ) * (((N.choose k : ℝ) * lam N k) * lam N k) := by ring
    have hR : (P.card : ℝ) * ((N.choose k : ℝ) * lam N k * W.dp) =
        (N.choose k : ℝ) * (((N.choose k : ℝ) * lam N k) * (W.dp * ((P.card : ℝ) / (N.choose k : ℝ)))) := by
      field_simp [hC_pos.ne']
    rw [hL, hR] at hCS
    exact le_of_mul_le_mul_left hCS hC_pos
  exact le_of_mul_le_mul_left hfac (mul_pos hC_pos hlam)

lemma NormWeights.d_pos {N k : ℕ} (W : NormWeights N k) : 0 < W.d := by
  obtain ⟨hmu, hdp⟩ := W.mu_pos_and_dp_ge
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hdp_pos : 0 < W.dp := lt_of_lt_of_le (div_pos hlam hmu) hdp
  linarith [W.dp_add_dm, W.dm_nonneg]

lemma NormWeights.x0_ge_lam_div_k_mu {N k : ℕ} (W : NormWeights N k) :
    lam N k ≤ (k : ℝ) * W.x0 * W.mu := by
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  have hsum_le : ∑ S ∈ kSets N k, max (ssum W.x S) 0 ≤
      (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) * ((k : ℝ) * W.x0) := by
    calc ∑ S ∈ kSets N k, max (ssum W.x S) 0
        = ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S), ssum W.x S := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]
      _ ≤ ∑ _S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S), ((k : ℝ) * W.x0) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hSc : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            calc ssum W.x S = ∑ i ∈ S, W.x i := rfl
              _ ≤ ∑ _i ∈ S, W.x0 := Finset.sum_le_sum (fun i _ => W.hmax i)
              _ = (k : ℝ) * W.x0 := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
      _ = (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) * ((k : ℝ) * W.x0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := W.hnorm
  unfold avgK at h1
  rw [← h1]
  unfold NormWeights.mu
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith only [hsum_le]) (le_of_lt hC_pos)

lemma NormWeights.mu_decomp {N k : ℕ} (W : NormWeights N k) :
    W.mu = ((k : ℝ) / (N : ℝ)) * (1 - W.beta) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.gamma := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  let P1 := (kSets N k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let B1 := (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  have hP_card : P.card = P1.card + P0.card := by
    have hd : Disjoint P1 P0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [P1, P0, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    have hu : P1 ∪ P0 = P := by
      ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hS1_part : P1.card + B1.card = (N - 1).choose (k - 1) := by
    have hd : Disjoint P1 B1 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [P1, B1, Finset.mem_filter] at h1 h2; linarith
    have hu : P1 ∪ B1 = S1 := by
      ext S; simp only [P1, B1, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
      · rintro ⟨hS, hi⟩
        rcases lt_or_gt_of_ne (W.hnonzero S hS) with hlt | hgt
        · exact Or.inr ⟨hS, hi, hlt⟩
        · exact Or.inl ⟨hS, hi, hgt⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
    exact card_kSets_mem hk (le_of_lt hkN) i0
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by
        rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hP1_r : (P1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ) := by
    have : (P1.card : ℝ) + (B1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hS1_part
    linarith
  have hP_r : (P.card : ℝ) = (P1.card : ℝ) + (P0.card : ℝ) := by exact_mod_cast hP_card
  change (P.card : ℝ) / (N.choose k : ℝ) =
    ((k : ℝ) / (N : ℝ)) * (1 - (B1.card : ℝ) / ((N - 1).choose (k - 1) : ℝ)) +
    (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((P0.card : ℝ) / ((N - 1).choose k : ℝ))
  have h1 : ((k : ℝ) / (N : ℝ)) * (1 - (B1.card : ℝ) / ((N - 1).choose (k - 1) : ℝ)) =
      (P1.card : ℝ) / (N.choose k : ℝ) := by
    rw [hP1_r]
    field_simp [hN_pos.ne', hC_pos.ne', hC1_pos.ne']
    linear_combination (((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ)) * hid1.symm
  have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) =
      (P0.card : ℝ) / (N.choose k : ℝ) := by
    field_simp [hN_pos.ne', hC_pos.ne', hC0_pos.ne']
    linear_combination (P0.card : ℝ) * hid0.symm
  rw [h1, h2, ← add_div, ← hP_r]

/-- Exchange bijection between pairs `(S_s, j)` (`i0 ∈ S_s, j ∉ S_s`) and `(S_o, j)` (`i0 ∉ S_o, j ∈ S_o`):
summing any `φ S_s S_o j` over `(S_s, j)` equals summing over `(S_o, j)`. -/
lemma star_exchange_sum {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    (φ : Finset (Fin N) → Finset (Fin N) → Fin N → ℝ) :
    let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
    ∑ Ss ∈ (kSets N k).filter (fun S => i0 ∈ S),
      ∑ j ∈ (Ssᶜ : Finset (Fin N)), φ Ss (insert j (Ss.erase i0)) j =
    ∑ So ∈ (kSets N k).filter (fun S => i0 ∉ S),
      ∑ j ∈ So, φ (insert i0 (So.erase j)) So j := by
  classical
  intro i0
  let A := ((kSets N k).filter (fun S => i0 ∈ S)).sigma (fun Ss => (Ssᶜ : Finset (Fin N)))
  let B := ((kSets N k).filter (fun S => i0 ∉ S)).sigma (fun So => So)
  let fA : (_ : Finset (Fin N)) × Fin N → ℝ := fun p => φ p.1 (insert p.2 (p.1.erase i0)) p.2
  let fB : (_ : Finset (Fin N)) × Fin N → ℝ := fun p => φ (insert i0 (p.1.erase p.2)) p.1 p.2
  have hLA : ∑ Ss ∈ (kSets N k).filter (fun S => i0 ∈ S),
        ∑ j ∈ (Ssᶜ : Finset (Fin N)), φ Ss (insert j (Ss.erase i0)) j = ∑ p ∈ A, fA p :=
    (Finset.sum_sigma _ _ fA).symm
  have hRB : ∑ So ∈ (kSets N k).filter (fun S => i0 ∉ S),
        ∑ j ∈ So, φ (insert i0 (So.erase j)) So j = ∑ p ∈ B, fB p :=
    (Finset.sum_sigma _ _ fB).symm
  rw [hLA, hRB]
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 (p.1.erase i0), p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Ss, j⟩ hp
    simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl, kSets,
      Finset.mem_powersetCard] at hp ⊢
    have hj_not : j ∉ Ss.erase i0 := fun h => hp.2 (Finset.mem_of_mem_erase h)
    have hj_ne0 : j ≠ i0 := fun h => hp.2 (h ▸ hp.1.2)
    refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self j _⟩
    · rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hp.1.2, hp.1.1.2]; omega
    · simp only [Finset.mem_insert, Finset.mem_erase]; push Not; exact ⟨hj_ne0.symm, fun h => absurd rfl h⟩
  · rintro ⟨S1, j1⟩ hp1 ⟨S2, j2⟩ hp2 heq
    simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp1 hp2
    have hj : j1 = j2 := by
      have := congrArg Sigma.snd heq; exact this
    subst hj
    have hS : insert j1 (S1.erase i0) = insert j1 (S2.erase i0) := by
      have := congrArg Sigma.fst heq; exact this
    have hj1 : j1 ∉ S1.erase i0 := fun h => hp1.2 (Finset.mem_of_mem_erase h)
    have hj2 : j1 ∉ S2.erase i0 := fun h => hp2.2 (Finset.mem_of_mem_erase h)
    have her : S1.erase i0 = S2.erase i0 := by
      have := congrArg (fun T => T.erase j1) hS
      simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
    have hSeq : S1 = S2 := by
      rw [← Finset.insert_erase hp1.1.2, ← Finset.insert_erase hp2.1.2, her]
    exact Sigma.ext hSeq (heq_of_eq rfl)
  · rintro ⟨So, j⟩ hp
    simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl, kSets,
      Finset.mem_powersetCard] at hp ⊢
    have hi0_not : i0 ∉ So.erase j := fun h => hp.1.2 (Finset.mem_of_mem_erase h)
    have hj_ne0 : j ≠ i0 := fun h => hp.1.2 (h ▸ hp.2)
    refine ⟨⟨insert i0 (So.erase j), j⟩, ?_, ?_⟩
    · refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hi0_not, Finset.card_erase_of_mem hp.2, hp.1.1.2]; omega
      · simp only [Finset.mem_insert, Finset.mem_erase]; push Not; exact ⟨hj_ne0, fun h => absurd rfl h⟩
    · apply Sigma.ext
      · dsimp only
        rw [Finset.erase_insert hi0_not, Finset.insert_erase hp.2]
      · exact heq_of_eq rfl
  · rintro ⟨Ss, j⟩ hp
    simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp
    have hj_not : j ∉ Ss.erase i0 := fun h => hp.2 (Finset.mem_of_mem_erase h)
    dsimp only [fA, fB]
    rw [Finset.erase_insert hj_not, Finset.insert_erase hp.1.2]

/-- Lemma 3.1 (Fan-Chen): for normalized weights `W : NormWeights N k`:
1. `(3.3)`: `W.x0 * W.bhat ≤ 1`.
2. `(3.4)`: if `2 ≤ k` and `s = (k : ℝ) * W.x0 / ((k : ℝ) - 1)`, then
   `(1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤ lam N k * (1 - W.x0 * W.bhat)`. -/
lemma lemma_3_1 {N k : ℕ} (W : NormWeights N k) :
    W.x0 * W.bhat ≤ 1 ∧
    (2 ≤ k →
      let s : ℝ := (k : ℝ) * W.x0 / ((k : ℝ) - 1)
      (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
        lam N k * (1 - W.x0 * W.bhat)) := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  have hS1_card : S1.card = (N - 1).choose (k - 1) := card_kSets_mem hk (le_of_lt hkN) i0
  have hS0_card : S0.card = (N - 1).choose k := by
    have hd : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hu : S1 ∪ S0 = kSets N k := by
      ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
    have hsum := Finset.card_union_of_disjoint hd
    rw [hu, card_kSets, hS1_card] at hsum
    have hpas : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
      have := Nat.choose_succ_succ (N - 1) (k - 1)
      have h1 : (N - 1).succ = N := by omega
      have h2 : (k - 1).succ = k := by omega
      rw [h1, h2] at this; linarith
    omega
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let Es : ℝ := (∑ S ∈ S1, max (-ssum W.x S) 0) / ((N - 1).choose (k - 1) : ℝ)
  let Eo : ℝ := (∑ S ∈ S0, max (-ssum W.x S) 0) / ((N - 1).choose k : ℝ)
  have hEs_nn : 0 ≤ Es := div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (le_of_lt hC1_pos)
  have hid_C1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid_C0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid_C1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hid_ex : ((N - 1).choose (k - 1) : ℝ) * ((N : ℝ) - (k : ℝ)) = ((N - 1).choose k : ℝ) * (k : ℝ) := by
    have hnat : (N - 1).choose (k - 1) * (N - k) = (N - 1).choose k * k := by
      have := Nat.choose_succ_right_eq (N - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - 1 - (k - 1) = N - k := by omega
      rw [h1, h2] at this; linarith
    have hc : ((N - 1).choose (k - 1) : ℝ) * ((N - k : ℕ) : ℝ) = ((N - 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hmix : ((k : ℝ) / (N : ℝ)) * Es + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = lam N k := by
    have hsplit : ∑ S ∈ kSets N k, max (-ssum W.x S) 0 =
        (∑ S ∈ S1, max (-ssum W.x S) 0) + (∑ S ∈ S0, max (-ssum W.x S) 0) := by
      have hd : Disjoint S1 S0 := by
        rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hu : S1 ∪ S0 = kSets N k := by
        ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.sum_union hd]
    have htot := W.avgK_neg_eq
    unfold avgK at htot
    rw [hsplit, add_div] at htot
    have h1 : ((k : ℝ) / (N : ℝ)) * Es = (∑ S ∈ S1, max (-ssum W.x S) 0) / (N.choose k : ℝ) := by
      dsimp only [Es]; field_simp [hN_pos.ne', hC1_pos.ne', hC_pos.ne']
      linear_combination (∑ S ∈ S1, max (-ssum W.x S) 0) * hid_C1.symm
    have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = (∑ S ∈ S0, max (-ssum W.x S) 0) / (N.choose k : ℝ) := by
      dsimp only [Eo]; field_simp [hN_pos.ne', hC0_pos.ne', hC_pos.ne']
      linear_combination (∑ S ∈ S0, max (-ssum W.x S) 0) * hid_C0.symm
    rw [h1, h2, htot]
  have hex_diff : W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ)) ≤ Eo - Es := by
    have hswap := star_exchange_sum hk hkN (fun Ss So _ => max (-ssum W.x So) 0 - max (-ssum W.x Ss) 0)
    have hLHS_ge : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
        (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) ≤
        ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
          (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) := by
      refine Finset.sum_le_sum (fun Ss hSs => Finset.sum_le_sum (fun j hj => ?_))
      have hi0S : i0 ∈ Ss := (Finset.mem_filter.mp hSs).2
      have hj_not : j ∉ Ss := Finset.mem_compl.mp hj
      have hj_not' : j ∉ Ss.erase i0 := fun h => hj_not (Finset.mem_of_mem_erase h)
      have hss_eq : ssum W.x (insert j (Ss.erase i0)) = ssum W.x Ss - W.x i0 + W.x j := by
        simp only [ssum, Finset.sum_insert hj_not']
        linarith [Finset.add_sum_erase Ss W.x hi0S]
      have hle_x : W.x j ≤ W.x i0 := W.hmax j
      by_cases hneg : ssum W.x Ss < 0
      · rw [if_pos hneg, hss_eq, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [if_neg hneg, hss_eq]
        have : -ssum W.x Ss ≤ -(ssum W.x Ss - W.x i0 + W.x j) := by linarith
        linarith [max_le_max_right 0 this]
    have hLHS_eval : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
        (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) =
        ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ))) := by
      have hinner : ∀ Ss ∈ S1,
          ∑ j ∈ (Ssᶜ : Finset (Fin N)), (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) =
          (if ssum W.x Ss < 0 then ((N : ℝ) - (k : ℝ)) * W.x0 else 0) - max (-ssum W.x Ss) 0 := by
        intro Ss hSs
        have hSc : Ss.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2
        have hcompl_sum : ∑ j ∈ (Ssᶜ : Finset (Fin N)), W.x j = -ssum W.x Ss := by
          have := Finset.sum_add_sum_compl Ss W.x; rw [W.hsum] at this; unfold ssum; linarith
        have hcompl_card : ((Ssᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
          rw [Finset.card_compl, Fintype.card_fin, hSc, Nat.cast_sub (le_of_lt hkN)]
        by_cases hneg : ssum W.x Ss < 0
        · rw [if_pos hneg, max_eq_left (by linarith)]
          simp only [if_pos hneg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            hcompl_card, hcompl_sum]
          change ((N : ℝ) - (k : ℝ)) * W.x0 - (-ssum W.x Ss) = ((N : ℝ) - (k : ℝ)) * W.x0 - (-ssum W.x Ss)
          rfl
        · rw [if_neg hneg, max_eq_right (by linarith)]
          simp [if_neg hneg]
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
      have hterm1 : ∑ Ss ∈ S1, (if ssum W.x Ss < 0 then ((N : ℝ) - (k : ℝ)) * W.x0 else 0) =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (W.x0 * W.beta) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : S1.filter (fun Ss => ssum W.x Ss < 0) =
            (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0) := by
          ext S; simp only [S1, Finset.mem_filter]; tauto
        rw [hfilt]
        dsimp only [NormWeights.beta]
        field_simp [hC1_pos.ne']; ring
      have hterm2 : ∑ Ss ∈ S1, max (-ssum W.x Ss) 0 = ((N - 1).choose (k - 1) : ℝ) * Es := by
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [hterm1, hterm2]
      field_simp [hNk_pos.ne']
    have hRHS_eval : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
          (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) =
        ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (Eo - Es) := by
      have hsplit : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
            (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) =
          (∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x (insert j (Ss.erase i0))) 0) -
          (∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hsplit, star_exchange_sum hk hkN (fun _ So _ => max (-ssum W.x So) 0)]
      have h1 : ∑ So ∈ S0, ∑ _j ∈ So, max (-ssum W.x So) 0 = (k : ℝ) * ((N - 1).choose k : ℝ) * Eo := by
        have hcon : ∀ So ∈ S0, ∑ _j ∈ So, max (-ssum W.x So) 0 = (k : ℝ) * max (-ssum W.x So) 0 := by
          intro So hSo
          rw [Finset.sum_const, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSo).1).2, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Eo]; field_simp [hC0_pos.ne']
      have h2 : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * Es := by
        have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
            ((N : ℝ) - (k : ℝ)) * max (-ssum W.x Ss) 0 := by
          intro Ss hSs
          rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
            Nat.cast_sub (le_of_lt hkN)]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [h1, h2]
      linear_combination Eo * hid_ex.symm
    rw [hLHS_eval, hRHS_eval] at hLHS_ge
    exact le_of_mul_le_mul_left hLHS_ge (mul_pos hNk_pos hC1_pos)
  have hEs_ub : (((N : ℝ) - 1) / (N : ℝ)) * Es ≤ lam N k * (1 - W.x0 * W.bhat) := by
    have hq_pos : (0 : ℝ) < ((N : ℝ) - (k : ℝ)) / (N : ℝ) := div_pos hNk_pos hN_pos
    have hmul := mul_le_mul_of_nonneg_left hex_diff (le_of_lt hq_pos)
    have hqb : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.beta = lam N k * W.bhat := by
      unfold lam NormWeights.bhat
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne']
    have hsub1 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ))) =
        lam N k * (W.x0 * W.bhat) - Es / (N : ℝ) := by
      calc (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ)))
          = W.x0 * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.beta) -
            (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Es / ((N : ℝ) - (k : ℝ))) := by ring
        _ = W.x0 * (lam N k * W.bhat) - Es / (N : ℝ) := by
            rw [hqb]; congr 1; field_simp [hNk_pos.ne', hN_pos.ne']
        _ = lam N k * (W.x0 * W.bhat) - Es / (N : ℝ) := by ring
    have hsub2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Eo - Es) = lam N k - Es := by
      have h1 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = lam N k - ((k : ℝ) / (N : ℝ)) * Es := by
        linarith only [hmix]
      have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Eo - Es) =
          (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo - (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es := by ring
      rw [h2, h1]
      field_simp [hN_pos.ne']; ring
    rw [hsub1, hsub2] at hmul
    have h3 : (((N : ℝ) - 1) / (N : ℝ)) * Es = Es - Es / (N : ℝ) := by
      field_simp [hN_pos.ne']
    linarith only [hmul, h3]
  constructor
  · -- Deduce `W.x0 * W.bhat ≤ 1` from `0 ≤ ((N-1)/N) * Es ≤ lam * (1 - x0 * bhat)`!
    have hlhs_nn : 0 ≤ (((N : ℝ) - 1) / (N : ℝ)) * Es := mul_nonneg (div_nonneg (le_of_lt hNm1_pos) (le_of_lt hN_pos)) hEs_nn
    nlinarith only [hEs_ub, hlhs_nn, hlam_pos]
  · -- Part 2: `(3.4)` for `2 ≤ k`!
    intro hk2 s
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
    have hS0_jensen : (1 - 1 / (k : ℝ)) *
        ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) ≤ Es := by
      have hpt : ∀ So ∈ S0, ((k : ℝ) - 1) * max (max (-ssum W.x So) 0 - s) 0 ≤
          ∑ j ∈ So, max (-ssum W.x (insert i0 (So.erase j))) 0 := by
        intro So hSo
        have hSc : So.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSo).1).2
        have hi0_not : i0 ∉ So := (Finset.mem_filter.mp hSo).2
        have hsum_Fs : ∑ j ∈ So, ssum W.x (insert i0 (So.erase j)) =
            (k : ℝ) * W.x0 + ((k : ℝ) - 1) * ssum W.x So := by
          have hterm : ∀ j ∈ So, ssum W.x (insert i0 (So.erase j)) = W.x0 + ssum W.x So - W.x j := by
            intro j hj
            have hi0_not' : i0 ∉ So.erase j := fun h => hi0_not (Finset.mem_of_mem_erase h)
            simp only [ssum, Finset.sum_insert hi0_not']
            have := Finset.add_sum_erase So W.x hj
            change W.x i0 + ∑ i ∈ So.erase j, W.x i = W.x i0 + ∑ i ∈ So, W.x i - W.x j
            linarith
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
          change (k : ℝ) * (W.x0 + ssum W.x So) - ssum W.x So = _
          ring
        have hjensen : max (-(∑ j ∈ So, ssum W.x (insert i0 (So.erase j)))) 0 ≤
            ∑ j ∈ So, max (-ssum W.x (insert i0 (So.erase j))) 0 := by
          rw [max_le_iff]
          constructor
          · rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum (fun j _ => le_max_left _ _)
          · exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
        rw [hsum_Fs] at hjensen
        have heq_pos : ((k : ℝ) - 1) * max (max (-ssum W.x So) 0 - s) 0 =
            max (-((k : ℝ) * W.x0 + ((k : ℝ) - 1) * ssum W.x So)) 0 := by
          have hks : ((k : ℝ) - 1) * s = (k : ℝ) * W.x0 := by
            dsimp only [s]; field_simp [hkm1_pos.ne']
          have hx0_pos : 0 < W.x0 := W.x0_pos
          have hs_pos : 0 < s := by dsimp only [s]; positivity
          rcases le_or_gt 0 (ssum W.x So) with hge | hlt
          · rw [max_eq_right (by linarith : -ssum W.x So ≤ 0), max_eq_right (by linarith),
              mul_zero, max_eq_right (by nlinarith only [hk_pos, hx0_pos, hkm1_pos, hge])]
          · rw [max_eq_left (by linarith : 0 ≤ -ssum W.x So),
              mul_max_of_nonneg _ _ (le_of_lt hkm1_pos), mul_zero, mul_sub, hks]
            congr 1; ring
        rwa [heq_pos]
      have hsum_le := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hsum_le
      have hswap := star_exchange_sum hk hkN (fun Ss _ _ => max (-ssum W.x Ss) 0)
      rw [← hswap] at hsum_le
      have hRHS : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * Es := by
        have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
            ((N : ℝ) - (k : ℝ)) * max (-ssum W.x Ss) 0 := by
          intro Ss hSs
          rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
            Nat.cast_sub (le_of_lt hkN)]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [hRHS, mul_comm ((N : ℝ) - (k : ℝ)) ((N - 1).choose (k - 1) : ℝ), hid_ex] at hsum_le
      have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt (mul_pos hC0_pos hk_pos))
      have hL : ((k : ℝ) - 1) * (∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) /
          (((N - 1).choose k : ℝ) * (k : ℝ)) =
          (1 - 1 / (k : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) := by
        field_simp [hC0_pos.ne', hk_pos.ne']
      have hR : ((N - 1).choose k : ℝ) * (k : ℝ) * Es / (((N - 1).choose k : ℝ) * (k : ℝ)) = Es := by
        field_simp [hC0_pos.ne', hk_pos.ne']
      rwa [hL, hR] at hdiv
    have hS1_triv : (∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ) ≤ Es := by
      dsimp only [Es]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun Ss _ => ?_)) (le_of_lt hC1_pos)
      have hs_nn : 0 ≤ s := by dsimp only [s]; have := W.x0_pos; positivity
      exact max_le (by linarith [le_max_left (-ssum W.x Ss) 0]) (le_max_right _ _)
    have hsplit_avg : avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) =
        ((k : ℝ) / (N : ℝ)) * ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ)) +
        (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) := by
      have hd : Disjoint S1 S0 := by
        rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hu : S1 ∪ S0 = kSets N k := by ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
      unfold avgK; rw [← hu, Finset.sum_union hd, add_div]
      congr 1
      · field_simp [hN_pos.ne', hC1_pos.ne', hC_pos.ne']
        linear_combination (∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) * hid_C1
      · field_simp [hN_pos.ne', hC0_pos.ne', hC_pos.ne']
        linear_combination (∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) * hid_C0
    have h1v_nn : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
    have hcomb : (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
        (((N : ℝ) - 1) / (N : ℝ)) * Es := by
      rw [hsplit_avg, mul_add]
      have ha : (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) *
          ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ))) ≤
          (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) * Es) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1_triv (div_nonneg (le_of_lt hk_pos) (le_of_lt hN_pos))) h1v_nn
      have hb : (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
          ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ))) ≤
          (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es := by
        calc (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)))
            = (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((1 - 1 / (k : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ))) := by ring
          _ ≤ (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es :=
              mul_le_mul_of_nonneg_left hS0_jensen (div_nonneg (le_of_lt hNk_pos) (le_of_lt hN_pos))
      have hwsum : (1 - 1 / (k : ℝ)) * ((k : ℝ) / (N : ℝ)) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) =
          ((N : ℝ) - 1) / (N : ℝ) := by
        field_simp [hk_pos.ne', hN_pos.ne']; ring
      calc (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) *
              ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ))) +
           (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)))
          ≤ (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) * Es) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es :=
            add_le_add ha hb
        _ = ((1 - 1 / (k : ℝ)) * ((k : ℝ) / (N : ℝ)) + (((N : ℝ) - (k : ℝ)) / (N : ℝ))) * Es := by ring
        _ = (((N : ℝ) - 1) / (N : ℝ)) * Es := by rw [hwsum]
    exact hcomb.trans hEs_ub

/-- Lemma 3.2 lower bound `(3.6)`: for normalized weights `W` and any `h : ℝ`,
`W.dp ≥ 2 * h - W.mu * h^2 / lam N k + ((N - 1) / N) * W.gamma * (W.x0 - h / k)^2`. -/
lemma lemma_3_2_lb {N k : ℕ} (W : NormWeights N k) (h : ℝ) :
    2 * h - W.mu * h ^ 2 / lam N k +
      (((N : ℝ) - 1) / (N : ℝ)) * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤ W.dp := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
  have hp_pos : 0 < p := div_pos hk_pos hN_pos
  have hq_pos : 0 < q := div_pos hNk_pos hN_pos
  have hid_C1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid_C0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid_C1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hid_ex : ((N - 1).choose (k - 1) : ℝ) * ((N : ℝ) - (k : ℝ)) = ((N - 1).choose k : ℝ) * (k : ℝ) := by
    have hnat : (N - 1).choose (k - 1) * (N - k) = (N - 1).choose k * k := by
      have := Nat.choose_succ_right_eq (N - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - 1 - (k - 1) = N - k := by omega
      rw [h1, h2] at this; linarith
    have hc : ((N - 1).choose (k - 1) : ℝ) * ((N - k : ℕ) : ℝ) = ((N - 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  have hpt : ∀ So ∈ P0,
      p * q * (W.x0 - h / (k : ℝ)) ^ 2 ≤
      p * ((∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) +
      q * (ssum W.x So - h) ^ 2 := by
    intro So hSo
    have hSo' := Finset.mem_filter.mp hSo
    have hSc : So.card = k := (Finset.mem_powersetCard.mp hSo'.1).2
    have hi0_not : i0 ∉ So := hSo'.2.1
    let A : ℝ := (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h)) / (k : ℝ)
    let B : ℝ := ssum W.x So - h
    let c : ℝ := 1 - 1 / (k : ℝ)
    have hA_diff : A - c * B = W.x0 - h / (k : ℝ) := by
      have hsum_Fs : ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) =
          (k : ℝ) * (W.x0 - h) + ((k : ℝ) - 1) * ssum W.x So := by
        have hterm : ∀ j ∈ So, ssum W.x (insert i0 (So.erase j)) - h = (W.x0 - h + ssum W.x So) - W.x j := by
          intro j hj
          have hi0_not' : i0 ∉ So.erase j := fun h => hi0_not (Finset.mem_of_mem_erase h)
          simp only [ssum, Finset.sum_insert hi0_not']
          have := Finset.add_sum_erase So W.x hj
          change W.x i0 + ∑ i ∈ So.erase j, W.x i - h = W.x i0 - h + ∑ i ∈ So, W.x i - W.x j
          linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
        change (k : ℝ) * (W.x0 - h + ssum W.x So) - ssum W.x So = _
        ring
      dsimp only [A, B, c]
      rw [hsum_Fs]; field_simp [hk_pos.ne']; ring
    have hc_le1 : c ^ 2 ≤ 1 := by
      have hc0 : 0 ≤ c := by dsimp only [c]; rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
      have hc1 : c ≤ 1 := by
        dsimp only [c]
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      nlinarith only [hc0, hc1]
    have hCS_alg : p * q * (A - c * B) ^ 2 ≤ p * A ^ 2 + q * B ^ 2 := by
      have hid : p * A ^ 2 + q * B ^ 2 - p * q * (A - c * B) ^ 2 =
          (p * A + q * c * B) ^ 2 + q * (1 - c ^ 2) * B ^ 2 +
          (1 - (p + q)) * (p * A ^ 2 + q * c ^ 2 * B ^ 2) := by ring
      rw [hpq, sub_self, zero_mul, add_zero] at hid
      have h1 : 0 ≤ (p * A + q * c * B) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ q * (1 - c ^ 2) * B ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hq_pos) (by linarith only [hc_le1])) (sq_nonneg _)
      linarith only [hid, h1, h2]
    have hJen : A ^ 2 ≤ (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ) := by
      have hsq : (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h)) ^ 2 ≤
          (So.card : ℝ) * ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hSc] at hsq
      dsimp only [A]
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
      nlinarith only [hsq, hk_pos]
    rw [← hA_diff]
    have h1 := mul_le_mul_of_nonneg_left hJen (le_of_lt hp_pos)
    linarith only [hCS_alg, h1]
  have hsum_P0 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_P0
  have hterm1_le : (∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) /
      ((N - 1).choose k : ℝ) ≤
      (∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2) / ((N - 1).choose (k - 1) : ℝ) := by
    rw [← Finset.sum_div, div_div]
    have hP0_sub : ∑ So ∈ P0, ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 ≤
        ∑ So ∈ S0, ∑ j ∈ So,
          if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 := by
      have hsub : P0 ⊆ S0 := by
        intro S hS; simp only [P0, S0, Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
      calc ∑ So ∈ P0, ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2
          ≤ ∑ So ∈ P0, ∑ j ∈ So,
              if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 := by
            refine Finset.sum_le_sum (fun So hSo => Finset.sum_le_sum (fun j hj => ?_))
            have hSo' := Finset.mem_filter.mp hSo
            have hi0_not' : i0 ∉ So.erase j := fun h => hSo'.2.1 (Finset.mem_of_mem_erase h)
            have hFs_ge : ssum W.x So ≤ ssum W.x (insert i0 (So.erase j)) := by
              simp only [ssum, Finset.sum_insert hi0_not']
              linarith [Finset.add_sum_erase So W.x hj, W.hmax j]
            rw [if_pos (lt_of_lt_of_le hSo'.2.2 hFs_ge)]
        _ ≤ ∑ So ∈ S0, ∑ j ∈ So,
              if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    rw [← star_exchange_sum hk hkN (fun Ss _ _ => if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0)] at hP0_sub
    have hRHS_eq : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)),
          (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) =
        ((N : ℝ) - (k : ℝ)) * ∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2 := by
      have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)),
            (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) =
          ((N : ℝ) - (k : ℝ)) * (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) := by
        intro Ss hSs
        rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
          Nat.cast_sub (le_of_lt hkN)]
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [hRHS_eq] at hP0_sub
    have hdiv := div_le_div_of_nonneg_right hP0_sub (le_of_lt (mul_pos hk_pos hC0_pos))
    refine hdiv.trans_eq ?_
    rw [mul_comm (k : ℝ) ((N - 1).choose k : ℝ), ← hid_ex]
    field_simp [hNk_pos.ne', hC1_pos.ne']
  have havg_ineq : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤
      avgK N k (fun S => if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) := by
    have hdiv := div_le_div_of_nonneg_right hsum_P0 (le_of_lt hC0_pos)
    have hdiv' : p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) ≤
        p * ((∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) / ((N - 1).choose k : ℝ)) +
        q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by
      have hL : (P0.card : ℝ) * (p * q * (W.x0 - h / (k : ℝ)) ^ 2) / ((N - 1).choose k : ℝ) =
          p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) := by ring
      have hR : (p * (∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) +
            q * ∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ) =
          p * ((∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) / ((N - 1).choose k : ℝ)) +
          q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by ring
      linarith only [hdiv, hL, hR]
    have h1 := mul_le_mul_of_nonneg_left hterm1_le (le_of_lt hp_pos)
    have hcomb : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤
        p * ((∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2) / ((N - 1).choose (k - 1) : ℝ)) +
        q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by
      have hL : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 =
          p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) := by
        unfold NormWeights.gamma; ring
      rw [hL]; linarith only [hdiv', h1]
    refine hcomb.trans_eq ?_
    have hd : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hu : S1 ∪ S0 = kSets N k := by ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
    unfold avgK; rw [← hu, Finset.sum_union hd, add_div]
    have hP0_eq : P0 = S0.filter (fun S => 0 < ssum W.x S) := by
      ext S; simp only [P0, S0, Finset.mem_filter]; tauto
    rw [hP0_eq, Finset.sum_filter (s := S1), Finset.sum_filter (s := S0)]
    congr 1
    · dsimp only [p]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN_pos.ne' hC1_pos.ne') hC_pos.ne']
      linear_combination -(∑ x ∈ S1, if 0 < ssum W.x x then (ssum W.x x - h) ^ 2 else 0) * hid_C1
    · dsimp only [q]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN_pos.ne' hC0_pos.ne') hC_pos.ne']
      linear_combination -(∑ x ∈ S0, if 0 < ssum W.x x then (ssum W.x x - h) ^ 2 else 0) * hid_C0
  have hexpand : avgK N k (fun S => if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) =
      lam N k * W.dp - 2 * h * lam N k + W.mu * h ^ 2 := by
    have hpt_exp : ∀ S ∈ kSets N k,
        (if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) =
        (max (ssum W.x S) 0) ^ 2 - 2 * h * max (ssum W.x S) 0 +
          (if 0 < ssum W.x S then (1 : ℝ) else 0) * h ^ 2 := by
      intro S _
      rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
      · rw [if_pos hpos, if_pos hpos, max_eq_left (le_of_lt hpos)]; ring
      · rw [if_neg (not_lt.mpr hle), if_neg (not_lt.mpr hle), max_eq_right hle]; ring
    unfold avgK
    rw [Finset.sum_congr rfl hpt_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, add_div, sub_div, mul_div_assoc]
    have h1 : (∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dp := by
      unfold NormWeights.dp avgK; field_simp [hlam_pos.ne']
    have h2 : (∑ S ∈ kSets N k, max (ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.hnorm
    have h3 : (∑ S ∈ kSets N k, if 0 < ssum W.x S then (1 : ℝ) else 0) / (N.choose k : ℝ) = W.mu := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [h1, h2]
    have h3' : (∑ i ∈ kSets N k, if 0 < ssum W.x i then (1 : ℝ) else 0) * h ^ 2 / (N.choose k : ℝ) = W.mu * h ^ 2 := by
      rw [mul_div_right_comm, h3]
    rw [h3']
  rw [hexpand] at havg_ineq
  have hpq_lam : p * q / lam N k = ((N : ℝ) - 1) / (N : ℝ) := by
    dsimp only [p, q]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', hNk_pos.ne']
  have hdiv := div_le_div_of_nonneg_right havg_ineq (le_of_lt hlam_pos)
  have hL : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 / lam N k =
      (((N : ℝ) - 1) / (N : ℝ)) * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 := by
    rw [← hpq_lam]; ring
  have hR : (lam N k * W.dp - 2 * h * lam N k + W.mu * h ^ 2) / lam N k =
      W.dp - 2 * h + W.mu * h ^ 2 / lam N k := by
    field_simp [hlam_pos.ne']
  rw [hL, hR] at hdiv
  linarith only [hdiv]

/-- Per-group exchange inequality for Lemma 3.2 upper bound `(3.7)` (lines 708-741 of Fan-Chen). -/
lemma lemma_3_2_group_bound {N k : ℕ} (W : NormWeights N k)
    (H : ℝ) (hH_x0 : W.x0 ≤ H) (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H)
    (R : Finset (Fin N)) (hR : R.card = k - 1) (l : Fin N) (_hl : l ∉ R)
    (hyl : ssum W.x R + W.x l < 0) :
    let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
    let p : ℝ := (k : ℝ) / (N : ℝ)
    let t : ℝ := ssum W.x R
    let J := (Rᶜ : Finset (Fin N)).filter (fun j => 0 < t + W.x j)
    ∑ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l)) ≤
      (q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)) * ∑ j ∈ J, (W.x j - W.x l) := by
  intro q p t J
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hH_x0
  have hp_pos : 0 < p := div_pos hk_pos hN_pos
  have hq_pos : 0 < q := div_pos hNk_pos hN_pos
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
  have hd_nn : 0 ≤ W.d := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let Wsum : ℝ := ∑ j ∈ J, (W.x j - W.x l)
  let Nsum : ℝ := ∑ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l))
  have hterm_pos : ∀ j ∈ J, 0 < W.x j - W.x l := by
    intro j hj; have hyj : 0 < t + W.x j := (Finset.mem_filter.mp hj).2; linarith
  by_cases hJemp : J = ∅
  · simp [hJemp]
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
  have hW_pos : 0 < Wsum := Finset.sum_pos hterm_pos hJne
  let φ : ℝ := Nsum / Wsum
  have hN_eq : Nsum = φ * Wsum := by dsimp only [φ]; field_simp [hW_pos.ne']
  change Nsum ≤ (q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)) * Wsum
  rw [hN_eq]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hW_pos)
  have hφ_le_pt : φ - q * H ≤ p * t := by
    have hpt : ∀ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l)) ≤
        (W.x j - W.x l) * (p * t + q * H) := by
      intro j hj
      have hxj : W.x j ≤ H := (W.hmax j).trans hH_x0
      have hval : t + q * (W.x j + W.x l) ≤ p * t + q * H := by
        have hid : t + q * (W.x j + W.x l) = (1 - q) * t + q * (W.x j + (t + W.x l)) := by ring
        rw [hid, show 1 - q = p by linarith only [hpq]]
        nlinarith only [hq_pos, hxj, hyl]
      exact mul_le_mul_of_nonneg_left hval (le_of_lt (hterm_pos j hj))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul] at hsum
    have h1 : φ ≤ p * t + q * H := by
      dsimp only [φ]; rw [div_le_iff₀ hW_pos]; linarith only [hsum]
    linarith only [h1]
  by_cases hle : φ ≤ q * H
  · have : 0 ≤ p * W.d / (((N : ℝ) - (k : ℝ)) * H) := by positivity
    linarith only [hle, this]
  push Not at hle
  have ht_pos : 0 < t := by nlinarith only [hle, hφ_le_pt, hp_pos]
  have hxl_abs : |W.x l| ≤ 1 := W.abs_le_one l
  have ht_lt1 : t < 1 := by
    have : -1 ≤ W.x l := (abs_le.mp hxl_abs).1
    linarith only [hyl, this]
  have hcompl_x : ∑ i ∈ (Rᶜ : Finset (Fin N)), W.x i = -t := by
    have := Finset.sum_add_sum_compl R W.x; rw [W.hsum] at this; dsimp only [t, ssum]; linarith
  have hcompl_card : ((Rᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hR]
    have hnat : N - (k - 1) = (N - k) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_sub (le_of_lt hkN), Nat.cast_one]
  have hW_ge : ((N : ℝ) - (k : ℝ)) * t ≤ Wsum := by
    calc ((N : ℝ) - (k : ℝ)) * t
        = ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcompl_card, hcompl_x]; ring
      _ ≤ ∑ i ∈ J, (t + W.x i) := by
            have hsub : J ⊆ (Rᶜ : Finset (Fin N)) := Finset.filter_subset _ _
            have hpart : ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) =
                (∑ i ∈ J, (t + W.x i)) + ∑ i ∈ (Rᶜ : Finset (Fin N)) \ J, (t + W.x i) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
            have hnonpos : ∑ i ∈ (Rᶜ : Finset (Fin N)) \ J, (t + W.x i) ≤ 0 := by
              refine Finset.sum_nonpos (fun i hi => ?_)
              have hiR := (Finset.mem_sdiff.mp hi).1
              have hiJ := (Finset.mem_sdiff.mp hi).2
              simp only [J, Finset.mem_filter, hiR, true_and, not_lt] at hiJ
              exact hiJ
            linarith only [hpart, hnonpos]
      _ ≤ ∑ i ∈ J, (W.x i - W.x l) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            linarith only [hyl]
  have hnum_sq : ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) ≤
      ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d := by
    have h1 : ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) ≤ ∑ j ∈ J, (t + W.x j) ^ 2 :=
      Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (t + W.x l)])
    have h2 : ∑ j ∈ J, (t + W.x j) ^ 2 ≤ ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h3 : ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 =
        ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + ∑ i ∈ (Rᶜ : Finset (Fin N)), (W.x i) ^ 2 := by
      have hexp : ∀ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 = t ^ 2 + 2 * t * W.x i + (W.x i) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcompl_card, ← Finset.mul_sum, hcompl_x]
      ring
    have h4 : ∑ i ∈ (Rᶜ : Finset (Fin N)), (W.x i) ^ 2 ≤ W.d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    linarith only [h1, h2, h3, h4]
  have hN_rew : Nsum = (1 - 2 * q) * t * Wsum + q * ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) := by
    dsimp only [Nsum, Wsum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hNtφ : (N : ℝ) * t * φ ≤ ((k : ℝ) - 1) * t ^ 2 + W.d := by
    have hφ_eq : φ = (1 - 2 * q) * t + q * ((∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2)) / Wsum) := by
      dsimp only [φ]; rw [hN_rew, add_div, mul_div_cancel_right₀ _ hW_pos.ne', mul_div_assoc]
    have hB_nn : 0 ≤ ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d := by
      have hNk1 : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
        linarith
      nlinarith only [hNk1, sq_nonneg t, hd_nn]
    have hdiv_le : (∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2)) / Wsum ≤
        (((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d) / (((N : ℝ) - (k : ℝ)) * t) :=
      (div_le_div_of_nonneg_right hnum_sq (le_of_lt hW_pos)).trans
        (div_le_div_of_nonneg_left hB_nn (mul_pos hNk_pos ht_pos) hW_ge)
    have hφ_le : φ ≤ (1 - 2 * q) * t +
        q * ((((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d) / (((N : ℝ) - (k : ℝ)) * t)) := by
      rw [hφ_eq]; linarith only [mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hq_pos)]
    have hmul := mul_le_mul_of_nonneg_left hφ_le (le_of_lt (mul_pos hN_pos ht_pos))
    refine hmul.trans_eq ?_
    dsimp only [q]
    field_simp [hN_pos.ne', hNk_pos.ne', ht_pos.ne']
    ring
  have hbrack_nn : 0 ≤ ((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t := by
    have hH_mul : (k : ℝ) - 1 ≤ ((N : ℝ) - (k : ℝ)) * H := by
      have h1 := (div_le_iff₀ hNk_pos).mp hH_fl
      linarith only [h1]
    have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith only [hH_mul, ht_lt1, hkm1_nn]
  have hpd_ge1 : p * W.d ≥ p * (N : ℝ) * t * (φ - q * H) + p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) := by
    have hNq : (N : ℝ) * q = (N : ℝ) - (k : ℝ) := by dsimp only [q]; field_simp [hN_pos.ne']
    have hid : p * (N : ℝ) * t * (φ - q * H) + p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) =
        p * ((N : ℝ) * t * φ - ((k : ℝ) - 1) * t ^ 2) := by
      linear_combination -p * t * H * hNq
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith only [hNtφ]) (le_of_lt hp_pos)
  have hpd_ge2 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H + t) ≤ p * W.d := by
    have hpN : p * (N : ℝ) = (k : ℝ) := by dsimp only [p]; field_simp [hN_pos.ne']
    have h1 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) ≤
        p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) :=
      mul_le_mul_of_nonneg_right hφ_le_pt hbrack_nn
    have hid : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H + t) =
        (k : ℝ) * t * (φ - q * H) + (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) := by ring
    have hkt : (k : ℝ) * t * (φ - q * H) = p * (N : ℝ) * t * (φ - q * H) := by rw [hpN]
    linarith only [hpd_ge1, h1, hid, hkt]
  have hpd_ge3 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H) ≤ p * W.d := by
    have : 0 < (φ - q * H) * t := mul_pos (by linarith only [hle]) ht_pos
    linarith only [hpd_ge2, this]
  have hdiv : φ - q * H ≤ p * W.d / (((N : ℝ) - (k : ℝ)) * H) := by
    rw [le_div_iff₀ (mul_pos hNk_pos hH_pos)]
    exact hpd_ge3
  linarith only [hdiv]

/-- Antisymmetric cancellation and `(R, l)` grouping for positive-set exchanges. -/
lemma pos_exchange_group {N k : ℕ} (W : NormWeights N k)
    (φ : Finset (Fin N) → Fin N → Fin N → ℝ)
    (hφ_symm : ∀ R j l, φ R j l = φ R l j) :
    ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
      ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l =
    ∑ R ∈ kSets N (k - 1),
      ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
        ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
          (W.x j - W.x l) * φ R j l := by
  have hk := W.hk; have hkN := W.hkN
  have hstep1 :
      ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
        ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l =
      ∑ R ∈ kSets N (k - 1),
        ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
          ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l := by
    let A1 := ((kSets N k).filter (fun S => 0 < ssum W.x S)).sigma (fun S => S)
    let B1 := (kSets N (k - 1)).sigma (fun R => (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j))
    let f1 : (_ : Finset (Fin N)) × Fin N → ℝ :=
      fun p => ∑ l ∈ (p.1ᶜ : Finset (Fin N)), (W.x p.2 - W.x l) * φ (p.1.erase p.2) p.2 l
    let g1 : (_ : Finset (Fin N)) × Fin N → ℝ :=
      fun q => ∑ l ∈ (q.1ᶜ : Finset (Fin N)), (W.x q.2 - W.x l) * φ q.1 q.2 l
    have hL1 : ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
          ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l = ∑ p ∈ A1, f1 p :=
      (Finset.sum_sigma _ _ f1).symm
    have hR1 : ∑ R ∈ kSets N (k - 1),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l = ∑ q ∈ B1, g1 q :=
      (Finset.sum_sigma _ _ g1).symm
    rw [hL1, hR1]
    refine Finset.sum_nbij'
      (fun p : (_ : Finset (Fin N)) × Fin N => ⟨p.1.erase p.2, p.2⟩)
      (fun q : (_ : Finset (Fin N)) × Fin N => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨S, j⟩ hp
      simp only [A1, B1, Finset.mem_sigma, Finset.mem_filter, kSets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_compl] at hp ⊢
      refine ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1.1], Finset.notMem_erase j S, ?_⟩
      have hs : ssum W.x (S.erase j) + W.x j = ssum W.x S := by
        unfold ssum; linarith [Finset.add_sum_erase S W.x hp.2]
      linarith [hp.1.2]
    · intro ⟨R, j⟩ hq
      simp only [A1, B1, Finset.mem_sigma, Finset.mem_filter, kSets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_compl] at hq ⊢
      refine ⟨⟨by rw [Finset.card_insert_of_notMem hq.2.1, hq.1]; omega, ?_⟩, Finset.mem_insert_self j R⟩
      have hs : ssum W.x (insert j R) = W.x j + ssum W.x R := by
        unfold ssum; exact Finset.sum_insert hq.2.1
      linarith [hq.2.2]
    · intro ⟨S, j⟩ hp
      simp only [A1, Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · intro ⟨R, j⟩ hq
      simp only [B1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hq
      exact Sigma.ext (Finset.erase_insert hq.2.1) (heq_of_eq rfl)
    · intro ⟨S, j⟩ hp
      simp only [A1, Finset.mem_sigma] at hp
      dsimp only [f1, g1]
      have hcompl : ((S.erase j)ᶜ : Finset (Fin N)) = insert j (Sᶜ : Finset (Fin N)) := by
        ext l; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        by_cases hlj : l = j
        · subst hlj; simp [hp.2]
        · simp [hlj]
      rw [hcompl, Finset.sum_insert (by simp [hp.2])]
      simp
  rw [hstep1]
  refine Finset.sum_congr rfl (fun R hR => ?_)
  have hRc : R.card = k - 1 := (Finset.mem_powersetCard.mp hR).2
  set Jp := (Rᶜ : Finset (Fin N)).filter (fun i => 0 < ssum W.x R + W.x i)
  set Jn := (Rᶜ : Finset (Fin N)).filter (fun i => ssum W.x R + W.x i < 0)
  have hdisj : Disjoint Jp Jn := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Jp, Jn, Finset.mem_filter] at h1 h2; linarith
  have hunion : Jp ∪ Jn = (Rᶜ : Finset (Fin N)) := by
    ext i; simp only [Jp, Jn, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      have hiR : i ∉ R := Finset.mem_compl.mp hi
      have hins : insert i R ∈ kSets N k := by
        rw [kSets, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiR, hRc]; omega⟩
      have hne : ssum W.x R + W.x i ≠ 0 := by
        have := W.hnonzero (insert i R) hins
        unfold ssum at this ⊢; rw [Finset.sum_insert hiR] at this
        intro h0; exact this (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; exact ⟨hi, hlt⟩
      · left; exact ⟨hi, hgt⟩
  have hsplit : ∀ j ∈ Jp, ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l =
      (∑ l ∈ Jp, (W.x j - W.x l) * φ R j l) + ∑ l ∈ Jn, (W.x j - W.x l) * φ R j l := by
    intro j _; rw [← hunion, Finset.sum_union hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hzero : ∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l = 0 := by
    have hneg : ∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l =
        -(∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hφ_symm R j l]; ring
    linarith
  rw [hzero, zero_add, Finset.sum_comm]

/-- Lemma 3.2 upper bound `(3.7)`:
`d_+ ≤ ((N - k) / (N - 1)) * H + (μ + k / ((N - k)(N - 1) H)) * d`. -/
lemma lemma_3_2_ub {N k : ℕ} (W : NormWeights N k)
    (H : ℝ) (hH_x0 : W.x0 ≤ H) (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H) :
    W.dp ≤ (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) * H +
      (W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hH_x0
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
  let M : ℝ := q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)
  let Ppos := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hper1 : ∀ S ∈ kSets N k, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) = (N : ℝ) * ssum W.x S := by
    intro S hS
    have hSc : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hS).2
    have hcc : ((Sᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, Nat.cast_sub (le_of_lt hkN)]
    have hcs : ∑ l ∈ (Sᶜ : Finset (Fin N)), W.x l = -ssum W.x S := by
      have := Finset.sum_add_sum_compl S W.x; rw [W.hsum] at this; unfold ssum; linarith
    have hin : ∀ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) =
        ((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S := by
      intro j _; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcc, hcs]; ring
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hSc]
    change ((N : ℝ) - (k : ℝ)) * ssum W.x S + (k : ℝ) * ssum W.x S = (N : ℝ) * ssum W.x S
    ring
  have hper2 : ∀ S ∈ kSets N k,
      ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
      ((N : ℝ) - 1) * ((ssum W.x S) ^ 2 - lam N k * W.d) := by
    intro S hS
    have hSc : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hS).2
    have hcc : ((Sᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, Nat.cast_sub (le_of_lt hkN)]
    have hcs : ∑ l ∈ (Sᶜ : Finset (Fin N)), W.x l = -ssum W.x S := by
      have := Finset.sum_add_sum_compl S W.x; rw [W.hsum] at this; unfold ssum; linarith
    have hsq_split : (∑ j ∈ S, (W.x j) ^ 2) + ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 = W.d :=
      Finset.sum_add_sum_compl S (fun i => (W.x i) ^ 2)
    have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
    have hin : ∀ j ∈ S,
        ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
        ssum W.x S * (((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S) -
        p * ((N : ℝ) - (k : ℝ)) * (W.x j) ^ 2 - q * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 -
        W.x j * ssum W.x S := by
      intro j hj
      have her : ssum W.x (S.erase j) = ssum W.x S - W.x j := by
        unfold ssum; linarith [Finset.add_sum_erase S W.x hj]
      have hpt : ∀ l ∈ (Sᶜ : Finset (Fin N)),
          (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
          (ssum W.x S * W.x j - p * (W.x j) ^ 2) + (-ssum W.x S + W.x j) * W.x l - q * (W.x l) ^ 2 := by
        intro l _; rw [her]; dsimp only [p, q]; field_simp [hN_pos.ne']; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcc, ← Finset.mul_sum, ← Finset.mul_sum, hcs]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hSc]
    have hsum1 : ∑ j ∈ S, ssum W.x S * (((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S) =
        (N : ℝ) * (ssum W.x S) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hSc]
      change ssum W.x S * (((N : ℝ) - (k : ℝ)) * ssum W.x S + (k : ℝ) * ssum W.x S) = _
      ring
    have hsum2 : ∑ j ∈ S, p * ((N : ℝ) - (k : ℝ)) * (W.x j) ^ 2 =
        p * ((N : ℝ) - (k : ℝ)) * ∑ j ∈ S, (W.x j) ^ 2 := by rw [← Finset.mul_sum]
    have hsum4 : ∑ j ∈ S, W.x j * ssum W.x S = (ssum W.x S) ^ 2 := by
      rw [← Finset.sum_mul]; change ssum W.x S * ssum W.x S = _; ring
    rw [hsum1, hsum2, hsum4]
    have hpNk : p * ((N : ℝ) - (k : ℝ)) = ((N : ℝ) - 1) * lam N k := by
      dsimp only [p]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    have hqk : q * (k : ℝ) = ((N : ℝ) - 1) * lam N k := by
      dsimp only [q]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    rw [hpNk]
    have hsub3 : (k : ℝ) * (q * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2) =
        ((N : ℝ) - 1) * lam N k * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 := by
      linear_combination (∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2) * hqk
    rw [hsub3]
    linear_combination -((N : ℝ) - 1) * lam N k * hsq_split
  have hG1 := pos_exchange_group W (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => rfl)
  have hG2 := pos_exchange_group W (fun R j l => ssum W.x R + q * (W.x j + W.x l)) (fun R j l => by ring)
  have hLHS1 : ∑ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * 1 =
      (N : ℝ) * (N.choose k : ℝ) * lam N k := by
    have h1 : ∀ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * 1 = (N : ℝ) * ssum W.x S := by
      intro S hS; simp_rw [mul_one]; exact hper1 S (Finset.mem_filter.mp hS).1
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hsum_pos : ∑ S ∈ Ppos, ssum W.x S = (N.choose k : ℝ) * lam N k := by
      have hnorm := W.hnorm; unfold avgK at hnorm
      have hsum_max : ∑ S ∈ kSets N k, max (ssum W.x S) 0 = ∑ S ∈ Ppos, ssum W.x S := by
        dsimp only [Ppos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
        · rw [if_pos hpos, max_eq_left (le_of_lt hpos)]
        · rw [if_neg (not_lt.mpr hle), max_eq_right hle]
      rw [← hsum_max]; field_simp [hC_pos.ne'] at hnorm ⊢; linarith
    rw [hsum_pos]; ring
  have hLHS2 : ∑ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)),
        (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
      ((N : ℝ) - 1) * (N.choose k : ℝ) * lam N k * (W.dp - W.mu * W.d) := by
    have h2 : ∀ S ∈ Ppos,
        ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
        ((N : ℝ) - 1) * ((ssum W.x S) ^ 2 - lam N k * W.d) :=
      fun S hS => hper2 S (Finset.mem_filter.mp hS).1
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsq_pos : ∑ S ∈ Ppos, (ssum W.x S) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
      have hdp : W.dp = (∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) / lam N k := rfl
      have hsum_sq : ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 = ∑ S ∈ Ppos, (ssum W.x S) ^ 2 := by
        dsimp only [Ppos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
        · rw [if_pos hpos, max_eq_left (le_of_lt hpos)]
        · rw [if_neg (not_lt.mpr hle), max_eq_right hle, zero_pow two_ne_zero]
      rw [← hsum_sq]; field_simp [hC_pos.ne', hlam_pos.ne'] at hdp ⊢; linarith
    have hmu_eq : (Ppos.card : ℝ) = (N.choose k : ℝ) * W.mu := by
      dsimp only [NormWeights.mu, Ppos]; field_simp [hC_pos.ne']
    rw [hsq_pos, hmu_eq]; ring
  have hgroup_le :
      ∑ R ∈ kSets N (k - 1),
        ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            (W.x j - W.x l) * (ssum W.x R + q * (W.x j + W.x l)) ≤
      M * ∑ R ∈ kSets N (k - 1),
        ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            (W.x j - W.x l) * 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun R hR => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    simp_rw [mul_one]
    have hRc : R.card = k - 1 := (Finset.mem_powersetCard.mp hR).2
    have hl' := Finset.mem_filter.mp hl
    exact lemma_3_2_group_bound W H hH_x0 hH_fl R hRc l (Finset.mem_compl.mp hl'.1) hl'.2
  rw [← hG2, hLHS2, ← hG1, hLHS1] at hgroup_le
  have hbase : ((N : ℝ) - 1) * (W.dp - W.mu * W.d) ≤ M * (N : ℝ) := by
    have hfac : 0 < (N.choose k : ℝ) * lam N k := mul_pos hC_pos hlam_pos
    nlinarith only [hgroup_le, hfac]
  have hdiv : W.dp - W.mu * W.d ≤ M * (N : ℝ) / ((N : ℝ) - 1) := by
    rw [le_div_iff₀ hNm1_pos]; linarith only [hbase]
  have hMN : M * (N : ℝ) / ((N : ℝ) - 1) =
      (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) * H +
      ((k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
    dsimp only [M, p, q]
    field_simp [hN_pos.ne', hNm1_pos.ne', hNk_pos.ne', hH_pos.ne']
  rw [hMN] at hdiv
  linarith only [hdiv]

/-- Core spectral inequality of Proposition 3.3 for normalized weights with `2k < N` (`k ≥ 2`):
for both `u = w` and `u = 1 - w`, `u * ((r + e) * u - e) ≤ (1 - e) * (lam / d)`. -/
lemma prop_3_3_core {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N) :
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
    let w : ℝ := W.dp / W.d
    w * ((r + e) * w - e) ≤ (1 - e) * (lam N k / W.d) ∧
    (1 - w) * ((r + e) * (1 - w) - e) ≤ (1 - e) * (lam N k / W.d) := by
  intro r e w
  have hk := W.hk; have hkN := W.hkN
  have h2kle : 2 * k ≤ N := le_of_lt h2k
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hd_pos : 0 < W.d := W.d_pos
  have hq1 : qEig N k 1 = r := qEig_one hk h2kle
  have hq2 : qEig N k 2 = e := qEig_two hk2 h2kle
  let oneVec : EuclideanSpace ℝ (KSet N k) := eInd (N := N) (k := k) ∅
  let fVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => ssum W.x T.1)
  have hone_ofLp : ∀ T : KSet N k, oneVec.ofLp T = 1 := fun _ => by simp [oneVec, eInd]
  have hf_eq_sum : fVec = ∑ i : Fin N, W.x i • eInd (N := N) (k := k) {i} := by
    ext T
    simp only [fVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, eInd, Finset.singleton_subset_iff]
    unfold ssum
    have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i => i ∈ T.1) = T.1 := by
      ext i; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ T.1 <;> simp [hi]
  have hP_one : opP N k oneVec = oneVec := by
    have h := (opP_filtration h2kle).1 oneVec (Submodule.subset_span ⟨∅, le_rfl, rfl⟩)
    rwa [one_smul] at h
  have hP_f : opP N k fVec = (-r) • fVec := by
    rw [hf_eq_sum, map_sum]
    have hterm : ∀ i : Fin N, opP N k (W.x i • eInd (N := N) (k := k) {i}) =
        (r * W.x i) • oneVec + ((-r) * W.x i) • eInd (N := N) (k := k) {i} := by
      intro i
      rw [map_smul, opP_eInd h2kle {i} (by simpa using hk)]
      have hpow : ({i} : Finset (Fin N)).powerset = {∅, {i}} := by
        ext J; simp [Finset.subset_singleton_iff]
      rw [hpow, Finset.sum_pair (by simp : (∅ : Finset (Fin N)) ≠ {i})]
      simp only [Finset.card_singleton, hq1, Finset.card_empty, pow_zero, mul_one, pow_one,
        mul_neg_one, smul_add, smul_smul]
      change (W.x i * r) • oneVec + (W.x i * -r) • eInd {i} = _
      congr 1 <;> congr 1 <;> ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_smul]
    have hzero : (∑ i : Fin N, r * W.x i) = 0 := by rw [← Finset.mul_sum, W.hsum, mul_zero]
    rw [hzero, zero_smul, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
  have hsum_kset : ∀ g : Finset (Fin N) → ℝ,
      ∑ T : KSet N k, g T.1 = (N.choose k : ℝ) * avgK N k g := by
    intro g
    unfold avgK
    have h1 : ∑ T : KSet N k, g T.1 = ∑ S ∈ kSets N k, g S := by
      simpa [KSet, kSets] using (Finset.sum_coe_sort (kSets N k) g)
    rw [h1]; field_simp [hC_pos.ne']
  have hinner_one : inner ℝ oneVec oneVec = (N.choose k : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hone_ofLp, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, KSet, nsmul_eq_mul]
    exact_mod_cast card_kSets N k
  have hinner_one_f : inner ℝ oneVec fVec = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hone_ofLp, mul_one, fVec]
    rw [hsum_kset (ssum W.x), avgK_ssum hk (le_of_lt hkN) W.x, W.hsum, mul_zero, mul_zero]
  have hinner_f_f : inner ℝ fVec fVec = (N.choose k : ℝ) * lam N k * W.d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, fVec]
    have h1 : ∑ T : KSet N k, ssum W.x T.1 * ssum W.x T.1 = ∑ T : KSet N k, (ssum W.x T.1) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hsum_kset (fun S => (ssum W.x S) ^ 2), avgK_ssum_sq hk hkN W.hsum]
    change (N.choose k : ℝ) * (lam N k * W.d) = _; ring
  have hmain : ∀ (gVec : EuclideanSpace ℝ (KSet N k)) (s u : ℝ),
      (∀ T, 0 ≤ gVec.ofLp T) →
      (s = 1 ∨ s = -1) →
      inner ℝ oneVec gVec = (N.choose k : ℝ) * lam N k →
      inner ℝ fVec gVec = (s * u) * ((N.choose k : ℝ) * lam N k * W.d) →
      inner ℝ gVec gVec = u * ((N.choose k : ℝ) * lam N k * W.d) →
      u * ((r + e) * u - e) ≤ (1 - e) * (lam N k / W.d) := by
    intro gVec s u hg_nn hs h1g hfg hgg
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let hVec : EuclideanSpace ℝ (KSet N k) := gVec - lam N k • oneVec - (s * u) • fVec
    have hmean_h : ∑ T : KSet N k, hVec.ofLp T = 0 := by
      have h1 : inner ℝ oneVec hVec = 0 := by
        dsimp only [hVec]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          h1g, hinner_one, hinner_one_f]; ring
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
      simpa [hone_ofLp, star_trivial] using h1
    have hinner_f_one : inner ℝ fVec oneVec = 0 := by rw [real_inner_comm, hinner_one_f]
    have horth_f : inner ℝ fVec hVec = 0 := by
      dsimp only [hVec]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hfg, hinner_f_one, hinner_f_f]; ring
    have horth_one : inner ℝ oneVec hVec = 0 := by
      dsimp only [hVec]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        h1g, hinner_one, hinner_one_f]; ring
    have hg_eq : gVec = lam N k • oneVec + (s * u) • fVec + hVec := by dsimp only [hVec]; abel
    have h1h : inner ℝ hVec oneVec = 0 := by rw [real_inner_comm, horth_one]
    have hfh : inner ℝ hVec fVec = 0 := by rw [real_inner_comm, horth_f]
    have hnorm_h : inner ℝ hVec hVec =
        (N.choose k : ℝ) * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2) := by
      have hexp : inner ℝ gVec gVec =
          (lam N k) ^ 2 * inner ℝ oneVec oneVec + (s * u) ^ 2 * inner ℝ fVec fVec + inner ℝ hVec hVec := by
        conv_lhs => rw [hg_eq]
        rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
          inner_add_right, inner_add_right, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, hinner_one_f, hinner_f_one, horth_one, horth_f, h1h, hfh]
        ring
      rw [hgg, hinner_one, hinner_f_f] at hexp
      have hsu2 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
      rw [hsu2] at hexp
      linarith only [hexp]
    have hPg_eq : inner ℝ gVec (opP N k gVec) =
        (lam N k) ^ 2 * inner ℝ oneVec oneVec - r * (s * u) ^ 2 * inner ℝ fVec fVec +
        inner ℝ hVec (opP N k hVec) := by
      conv_lhs => rw [hg_eq]
      rw [map_add, map_add, map_smul, map_smul, hP_one, hP_f, smul_smul]
      have h3 : inner ℝ oneVec (opP N k hVec) = 0 := by rw [opP_symm, hP_one, horth_one]
      have h4 : inner ℝ fVec (opP N k hVec) = 0 := by
        rw [opP_symm, hP_f, inner_smul_left]; simp [horth_f]
      rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hinner_one_f, hinner_f_one, h1h, hfh, h3, h4]
      ring
    have hPg_nn : 0 ≤ inner ℝ gVec (opP N k gVec) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_nonneg (fun T _ => ?_)
      simp only [star_trivial]
      refine mul_nonneg ?_ (hg_nn T)
      change 0 ≤ (∑ T' : KSet N k, if Disjoint T.1 T'.1 then gVec.ofLp T' else 0) / ((N - k).choose k : ℝ)
      exact div_nonneg (Finset.sum_nonneg (fun T' _ => by split_ifs; exact hg_nn T'; exact le_rfl))
        (Nat.cast_nonneg _)
    have hPh_le : inner ℝ hVec (opP N k hVec) ≤ e * inner ℝ hVec hVec := by
      rw [← hq2]; exact opP_rayleigh_le hk2 h2kle hVec hmean_h
    rw [hinner_one, hinner_f_f, show (s * u) ^ 2 = u ^ 2 by rw [mul_pow, hs2, one_mul]] at hPg_eq
    have hcomb : 0 ≤ (N.choose k : ℝ) * ((lam N k) ^ 2 - r * u ^ 2 * lam N k * W.d +
        e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2)) := by
      have hsub : e * inner ℝ hVec hVec =
          (N.choose k : ℝ) * (e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2)) := by
        rw [hnorm_h]; ring
      linarith only [hPg_nn, hPg_eq, hPh_le, hsub]
    have hdiv1 : 0 ≤ (lam N k) ^ 2 - r * u ^ 2 * lam N k * W.d +
        e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2) := by
      nlinarith only [hcomb, hC_pos]
    have hrearr : (u * ((r + e) * u - e)) * (lam N k * W.d) ≤ (1 - e) * (lam N k) ^ 2 := by
      linarith only [hdiv1]
    rw [← le_div_iff₀ (mul_pos hlam_pos hd_pos)] at hrearr
    refine hrearr.trans_eq ?_
    field_simp [hlam_pos.ne', hd_pos.ne']
  constructor
  · let fpVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => max (ssum W.x T.1) 0)
    refine hmain fpVec 1 w (fun _ => le_max_right _ _) (Or.inl rfl) ?_ ?_ ?_
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hone_ofLp, mul_one, fpVec]
      rw [hsum_kset (fun S => max (ssum W.x S) 0), W.hnorm]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fVec, fpVec]
      have hpt : ∀ T : KSet N k, max (ssum W.x T.1) 0 * ssum W.x T.1 = (max (ssum W.x T.1) 0) ^ 2 := by
        intro T; rcases le_or_gt 0 (ssum W.x T.1) with h | h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right (le_of_lt h)]; ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (ssum W.x S) 0) ^ 2)]
      have hdp : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) = lam N k * W.dp := by
        unfold NormWeights.dp; field_simp [hlam_pos.ne']
      rw [hdp]; dsimp only [w]; field_simp [hd_pos.ne']
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fpVec]
      have hpt : ∀ T : KSet N k, max (ssum W.x T.1) 0 * max (ssum W.x T.1) 0 = (max (ssum W.x T.1) 0) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (ssum W.x S) 0) ^ 2)]
      have hdp : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) = lam N k * W.dp := by
        unfold NormWeights.dp; field_simp [hlam_pos.ne']
      rw [hdp]; dsimp only [w]; field_simp [hd_pos.ne']
  · let ymVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => max (-ssum W.x T.1) 0)
    have h1mw : 1 - w = W.dm / W.d := by
      dsimp only [w]; field_simp [hd_pos.ne']; linarith [W.dp_add_dm]
    refine hmain ymVec (-1) (1 - w) (fun _ => le_max_right _ _) (Or.inr rfl) ?_ ?_ ?_
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hone_ofLp, mul_one, ymVec]
      rw [hsum_kset (fun S => max (-ssum W.x S) 0), W.avgK_neg_eq]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fVec, ymVec]
      have hpt : ∀ T : KSet N k, max (-ssum W.x T.1) 0 * ssum W.x T.1 = -((max (-ssum W.x T.1) 0) ^ 2) := by
        intro T; rcases le_or_gt 0 (-ssum W.x T.1) with h | h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right (le_of_lt h)]; ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), Finset.sum_neg_distrib,
        hsum_kset (fun S => (max (-ssum W.x S) 0) ^ 2)]
      have hdm : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = lam N k * W.dm := by
        unfold NormWeights.dm; field_simp [hlam_pos.ne']
      rw [hdm, h1mw]; field_simp [hd_pos.ne']
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, ymVec]
      have hpt : ∀ T : KSet N k, max (-ssum W.x T.1) 0 * max (-ssum W.x T.1) 0 = (max (-ssum W.x T.1) 0) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (-ssum W.x S) 0) ^ 2)]
      have hdm : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = lam N k * W.dm := by
        unfold NormWeights.dm; field_simp [hlam_pos.ne']
      rw [hdm, h1mw]; field_simp [hd_pos.ne']

/-- Proposition 3.3 part 1 `(3.11)`: for `2k < N` (`k ≥ 2`) and `μ ≤ t * (k / N)`,
`1 + (1 + r) * w^2 ≤ (2 + r + t * (1 - r)) * w`. -/
lemma prop_3_3_w {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N)
    (t : ℝ) (hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ))) :
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let w : ℝ := W.dp / W.d
    1 + (1 + r) * w ^ 2 ≤ (2 + r + t * (1 - r)) * w := by
  intro r w
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hd_pos : 0 < W.d := W.d_pos
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hr_pos : 0 < r := div_pos hk_pos hNk_pos
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one hNk_pos]
    have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
    linarith
  let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
  have he_le_r2 : e ≤ r ^ 2 := by
    dsimp only [e, r]
    rw [div_pow, div_le_div_iff₀ (mul_pos hNk_pos hNk1_pos) (sq_pos_of_pos hNk_pos)]
    have h2kr : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
    have hstep : (k : ℝ) * ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ)) ≤ (k : ℝ) ^ 2 * ((N : ℝ) - (k : ℝ) - 1) := by
      nlinarith only [hk_pos, h2kr]
    nlinarith only [hstep, hNk_pos]
  have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
  have hw_le1 : w ≤ 1 := by
    dsimp only [w]; rw [div_le_one hd_pos]; linarith only [W.dp_add_dm, W.dm_nonneg]
  have hcore := (prop_3_3_core W hk2 h2k).2
  have hcs_h : lam N k / W.d ≤ w * (1 - w) := by
    have havg_nn : 0 ≤ avgK N k (fun S => (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    have hexp : avgK N k (fun S => (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2) =
        lam N k * W.d * w * (1 - w) - (lam N k) ^ 2 := by
      have hpt : ∀ S ∈ kSets N k,
          (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2 =
          (1 - 2 * (1 - w)) * (max (-ssum W.x S) 0) ^ 2 + (1 - w) ^ 2 * (ssum W.x S) ^ 2 +
          (-2 * lam N k) * max (-ssum W.x S) 0 + (2 * (1 - w) * (-lam N k)) * ssum W.x S + (lam N k) ^ 2 := by
        intro S _
        have hfy : ssum W.x S * max (-ssum W.x S) 0 = -(max (-ssum W.x S) 0) ^ 2 := by
          rcases le_or_gt 0 (-ssum W.x S) with h | h
          · rw [max_eq_left h]; ring
          · rw [max_eq_right (le_of_lt h)]; ring
        linear_combination (2 * (1 - w)) * hfy
      unfold avgK
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, add_div, add_div, add_div, add_div,
        mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
      have hcard : ((kSets N k).card : ℝ) = (N.choose k : ℝ) := by
        simp [kSets, Finset.card_powersetCard]
      rw [hcard, mul_div_cancel_left₀ _ hC_pos.ne']
      have hdm : (∑ S ∈ kSets N k, (max (-ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dm := by
        unfold NormWeights.dm avgK; field_simp [hlam_pos.ne']
      have hf2 : (∑ S ∈ kSets N k, (ssum W.x S) ^ 2) / (N.choose k : ℝ) = lam N k * W.d :=
        avgK_ssum_sq hk hkN W.hsum
      have hy1 : (∑ S ∈ kSets N k, max (-ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.avgK_neg_eq
      have hf1 : (∑ S ∈ kSets N k, ssum W.x S) / (N.choose k : ℝ) = 0 := by
        change avgK N k (ssum W.x) = 0; rw [avgK_ssum hk (le_of_lt hkN) W.x, W.hsum, mul_zero]
      rw [hdm, hf2, hy1, hf1]
      have hdm_eq : W.dm = (1 - w) * W.d := by
        dsimp only [w]; field_simp [hd_pos.ne']; linarith [W.dp_add_dm]
      rw [hdm_eq]; ring
    rw [hexp] at havg_nn
    rw [div_le_iff₀ hd_pos]
    nlinarith only [havg_nn, hlam_pos]
  have hr2_ineq : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) ≤ (1 - r ^ 2) * (lam N k / W.d) := by
    have hdiff : ((1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) - (1 - r ^ 2) * (lam N k / W.d)) -
        ((1 - w) * ((r + e) * (1 - w) - e) - (1 - e) * (lam N k / W.d)) =
        -(r ^ 2 - e) * (w * (1 - w) - lam N k / W.d) := by ring
    have hnonpos : -(r ^ 2 - e) * (w * (1 - w) - lam N k / W.d) ≤ 0 := by
      nlinarith only [he_le_r2, hcs_h]
    linarith only [hcore, hdiff, hnonpos]
  have hmu_pos := W.mu_pos_and_dp_ge.1
  have hdp_ge := W.mu_pos_and_dp_ge.2
  have hlam_d_le : lam N k / W.d ≤ W.mu * w := by
    dsimp only [w]
    rw [div_le_iff₀ hd_pos, mul_div_assoc', div_mul_cancel₀ _ hd_pos.ne']
    exact (div_le_iff₀ hmu_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr_pos, hr_lt1]
  have hstep : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) ≤ (1 - r ^ 2) * (t * ((k : ℝ) / (N : ℝ)) * w) := by
    refine hr2_ineq.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt h1r2_pos))
    exact hlam_d_le.trans (mul_le_mul_of_nonneg_right hmu hw_nn)
  have hkn_eq : (k : ℝ) / (N : ℝ) = r / (1 + r) := by
    dsimp only [r]; field_simp [hN_pos.ne', hNk_pos.ne']; ring
  rw [hkn_eq] at hstep
  have h1r_pos : 0 < 1 + r := by linarith only [hr_pos]
  have hfac : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) = r * ((1 - w) * (1 - (1 + r) * w)) := by ring
  have hfacR : (1 - r ^ 2) * (t * (r / (1 + r)) * w) = r * (t * (1 - r) * w) := by
    field_simp [h1r_pos.ne']; ring
  rw [hfac, hfacR] at hstep
  have hcancel : (1 - w) * (1 - (1 + r) * w) ≤ t * (1 - r) * w := le_of_mul_le_mul_left hstep hr_pos
  linarith only [hcancel]

/-- Proposition 3.3 part 2 (counting bound for `2k < N`, `k ≥ 2`):
for any weights with `0 ≤ ∑ x_i`, `((nonnegSets x k).card : ℝ) ≥ (k / (2 * (N - 1))) * C(N, k)`. -/
lemma prop_3_3_count {N k : ℕ} (hk2 : 2 ≤ k) (h2k : 2 * k < N)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    ((k : ℝ) / (2 * ((N : ℝ) - 1))) * (N.choose k : ℝ) ≤ ((nonnegSets x k).card : ℝ) := by
  have hk : 1 ≤ k := by omega
  have hkN : k < N := by omega
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  by_cases hall : ∀ S ∈ kSets N k, 0 ≤ ssum x S
  · -- All `k`-sets are nonnegative, so `card = C(N, k)`!
    have heq : nonnegSets x k = kSets N k := by
      ext S; simp only [nonnegSets, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hall S h⟩⟩
    rw [heq, show ((kSets N k).card : ℝ) = (N.choose k : ℝ) by simp [kSets, Finset.card_powersetCard]]
    have hfrac : (k : ℝ) / (2 * ((N : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by linarith only [hNm1_pos])]
      have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    nlinarith only [hfrac, hC_pos]
  · push Not at hall
    obtain ⟨Sneg, hSneg_mem, hSneg_lt⟩ := hall
    obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
    let y : Fin N → ℝ := x ∘ σ
    have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
      have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x
      linarith
    have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
      fun i => hσ_anti (Nat.zero_le i.val)
    have hy_neg : ∃ S ∈ kSets N k, ssum y S < 0 := by
      refine ⟨Sneg.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [kSets, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hSneg_mem).2]⟩
      · unfold ssum at hSneg_lt ⊢; rw [Finset.sum_map]; simpa [y] using hSneg_lt
    have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := by
      refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
      · intro S hS
        rw [nonnegSets, Finset.mem_filter] at hS ⊢
        refine ⟨?_, ?_⟩
        · rw [kSets, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩
        · unfold ssum; rw [Finset.sum_map]; exact hS.2
      · intro S₁ _ S₂ _ heq
        ext a
        have hmem : σ a ∈ S₁.map σ.toEmbedding ↔ σ a ∈ S₂.map σ.toEmbedding := by rw [heq]
        simpa [Finset.mem_map] using hmem
      · intro T hT
        rw [nonnegSets, Finset.mem_filter] at hT
        refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
        · rw [nonnegSets, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [kSets, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩
          · unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y] using hT.2
        · ext a; simp
    rw [← hcard_eq]
    obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      rw [nonnegSets, Finset.mem_filter]
      exact ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hmu_le : W.mu * (N.choose k : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      have h1 : W.mu * (N.choose k : ℝ) = (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) := by
        unfold NormWeights.mu; field_simp [hC_pos.ne']
      rw [h1]; exact_mod_cast hcard_le
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
    let w : ℝ := W.dp / W.d
    have hcore := prop_3_3_core W hk2 h2k
    have hd_pos : 0 < W.d := W.d_pos
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp_ge := W.mu_pos_and_dp_ge.2
    have hlam_d_le : lam N k / W.d ≤ W.mu * w := by
      dsimp only [w]
      rw [div_le_iff₀ hd_pos, mul_div_assoc', div_mul_cancel₀ _ hd_pos.ne']
      exact (div_le_iff₀ hmu_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
    have he_lt_r : e < r := by
      dsimp only [e, r]
      rw [div_lt_div_iff₀ (mul_pos hNk_pos hNk1_pos) hNk_pos]
      have h2kr : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      have hstep : (k : ℝ) * ((k : ℝ) - 1) < (k : ℝ) * ((N : ℝ) - (k : ℝ) - 1) := by
        nlinarith only [hk_pos, h2kr]
      nlinarith only [hstep, hNk_pos]
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one hNk_pos]
      have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      linarith
    have h1me_pos : 0 < 1 - e := by linarith only [he_lt_r, hr_lt1]
    have he_nn : 0 ≤ e := by
      dsimp only [e]
      have hkm1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : 0 ≤ k - 1)
      positivity
    have hw_pos : 0 < w := by
      have hdp_pos : 0 < W.dp := lt_of_lt_of_le (div_pos (lam_pos hk hkN) hmu_pos) hdp_ge
      exact div_pos hdp_pos hd_pos
    have hmu_ge : (r - e) / (2 * (1 - e)) ≤ W.mu := by
      let u := max w (1 - w)
      have hu_ge_half : (1 : ℝ) / 2 ≤ u := by dsimp only [u]; rcases le_or_gt w (1/2) with h | h <;> [exact le_trans (by linarith) (le_max_right _ _); exact le_trans (le_of_lt h) (le_max_left _ _)]
      have hu_ge_w : w ≤ u := le_max_left _ _
      have hu_ineq : u * ((r + e) * u - e) ≤ (1 - e) * (W.mu * w) := by
        have hstep : u * ((r + e) * u - e) ≤ (1 - e) * (lam N k / W.d) := by
          dsimp only [u]; rcases le_total (1 - w) w with h | h
          · rw [max_eq_left h]; exact hcore.1
          · rw [max_eq_right h]; exact hcore.2
        exact hstep.trans (mul_le_mul_of_nonneg_left hlam_d_le (le_of_lt h1me_pos))
      have hbr_ge : (r - e) / 2 ≤ (r + e) * u - e := by
        have hre_pos : 0 < r + e := by linarith only [he_lt_r, he_nn]
        nlinarith only [hu_ge_half, hre_pos]
      have h1 : w * ((r - e) / 2) ≤ u * ((r + e) * u - e) := by
        have hbr_nn : 0 ≤ (r - e) / 2 := by linarith only [he_lt_r]
        nlinarith only [hu_ge_w, hbr_ge, hw_pos, hbr_nn]
      have h2 : (r - e) / 2 ≤ (1 - e) * W.mu := by
        nlinarith only [h1, hu_ineq, hw_pos]
      rw [div_le_iff₀ (by linarith only [h1me_pos])]
      linarith only [h2]
    have hratio : (r - e) / (2 * (1 - e)) = (k : ℝ) / (2 * ((N : ℝ) - 1)) := by
      have hnum : r - e = (k : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
        dsimp only [r, e]; field_simp [hNk_pos.ne', hNk1_pos.ne']; ring
      have hden : 1 - e = ((N : ℝ) - 1) * ((N : ℝ) - 2 * (k : ℝ)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
        dsimp only [e]; field_simp [hNk_pos.ne', hNk1_pos.ne']; ring
      have hN2k : (N : ℝ) - 2 * (k : ℝ) ≠ 0 := by
        have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
        linarith
      rw [hnum, hden, div_eq_div_iff
        (mul_ne_zero two_ne_zero (div_ne_zero (mul_ne_zero hNm1_pos.ne' hN2k) (mul_ne_zero hNk_pos.ne' hNk1_pos.ne')))
        (mul_ne_zero two_ne_zero hNm1_pos.ne')]
      ring
    rw [hratio] at hmu_ge
    exact (mul_le_mul_of_nonneg_right hmu_ge (le_of_lt hC_pos)).trans hmu_le

/-- Pointwise 5-term indicator identity for 4th-moment computation (for any `a b c d : Fin N`). -/
lemma fourth_moment_pt {N : ℕ} (b1 b2 b3 b4 : ℝ) (a b c d : Fin N) :
    let δ (u v : Fin N) : ℝ := if u = v then 1 else 0
    let E2 := δ a b + δ a c + δ a d + δ b c + δ b d + δ c d
    let E22 := δ a b * δ c d + δ a c * δ b d + δ a d * δ b c
    let E3 := δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d
    let E4 := δ a b * δ b c * δ c d
    (match ({a, b, c, d} : Finset (Fin N)).card with
      | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) =
      b4 + (b3 - b4) * E2 + (b2 - 2 * b3 + b4) * E22 + (b2 - 3 * b3 + 2 * b4) * E3 +
      ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)) * E4 := by
  intro δ E2 E22 E3 E4
  dsimp only [E2, E22, E3, E4, δ]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp; ring
      · simp [had]; ring
    · by_cases had : a = d
      · subst had; simp [hac, Ne.symm hac]; ring
      · by_cases hcd : c = d
        · subst hcd; simp [hac]; ring
        · simp [hac, had, hcd]
  · by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp [hab, Ne.symm hab]; ring
      · by_cases hbd : b = d
        · subst hbd; simp [hab, Ne.symm hab]; ring
        · have hc3 : ({a, b, a, d} : Finset (Fin N)).card = 3 := by
            have hset : ({a, b, a, d} : Finset (Fin N)) = {a, b, d} := by ext x; simp; tauto
            rw [hset, Finset.card_insert_of_notMem (by simp [hab, had]),
              Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
          rw [hc3]; simp [hab, Ne.symm hab, had, hbd]
    · by_cases hbc : b = c
      · subst hbc
        by_cases had : a = d
        · subst had; simp [hab, Ne.symm hab]; ring
        · by_cases hbd : b = d
          · subst hbd; simp [hab]; ring
          · have hc3 : ({a, b, b, d} : Finset (Fin N)).card = 3 := by
              have hset : ({a, b, b, d} : Finset (Fin N)) = {a, b, d} := by ext x; simp
              rw [hset, Finset.card_insert_of_notMem (by simp [hab, had]),
                Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
            rw [hc3]; simp [hab, had, hbd]
      · by_cases had : a = d
        · subst had
          have hc3 : ({a, b, c, a} : Finset (Fin N)).card = 3 := by
            have hset : ({a, b, c, a} : Finset (Fin N)) = {a, b, c} := by ext x; simp; tauto
            rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
          rw [hc3]; simp [hab, Ne.symm hab, hac, Ne.symm hac, hbc]
        · by_cases hbd : b = d
          · subst hbd
            have hc3 : ({a, b, c, b} : Finset (Fin N)).card = 3 := by
              have hset : ({a, b, c, b} : Finset (Fin N)) = {a, b, c} := by ext x; simp; tauto
              rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
            rw [hc3]; simp [hab, hac, hbc, Ne.symm hbc]
          · by_cases hcd : c = d
            · subst hcd
              have hc3 : ({a, b, c, c} : Finset (Fin N)).card = 3 := by
                have hset : ({a, b, c, c} : Finset (Fin N)) = {a, b, c} := by ext x; simp
                rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
                  Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
              rw [hc3]; simp [hab, hac, hbc]
            · have hcard : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
                  Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                  Finset.card_insert_of_notMem (by simp [hcd]),
                  Finset.card_singleton]
              rw [hcard]; simp [hab, hac, had, hbc, hbd, hcd]

/-- Exact 4th-moment formula `avgK F^4` for zero-sum weights (`N ≥ 4`, `1 ≤ k < N`). -/
lemma avgK_ssum_fourth {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) (hN4 : 4 ≤ N)
    (x : Fin N → ℝ) (hsum : ∑ i : Fin N, x i = 0) :
    let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
    avgK N k (fun S => (ssum x S) ^ 4) =
      lam N k * (3 * θ * (∑ i : Fin N, (x i) ^ 2) ^ 2 + (1 - 6 * θ) * ∑ i : Fin N, (x i) ^ 4) := by
  intro θ
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hNm3_pos : (0 : ℝ) < (N : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < N))
  let b1 : ℝ := (k : ℝ) / (N : ℝ)
  let b2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))
  let b3 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))
  let b4 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))
  have hcnt : ∀ (A : Finset (Fin N)), 1 ≤ A.card → A.card ≤ 4 →
      (((kSets N k).filter (fun S => A ⊆ S)).card : ℝ) / (N.choose k : ℝ) =
      match A.card with | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
    intro A hA1 hA4
    have hcard_eq : ((kSets N k).filter (fun S => A ⊆ S)).card =
        if A.card ≤ k then (N - A.card).choose (k - A.card) else 0 := by
      split_ifs with hAk
      · have hbij : ((kSets N k).filter (fun S => A ⊆ S)).card =
            ((Aᶜ : Finset (Fin N)).powersetCard (k - A.card)).card := by
          refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
          · intro S hS
            have hS' := Finset.mem_filter.mp hS
            rw [Finset.mem_powersetCard]
            refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS'.2,
              (Finset.mem_powersetCard.mp hS'.1).2]
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 := (Finset.mem_filter.mp hS₁).2
            have h2 := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          · intro R hR
            rw [Finset.mem_powersetCard] at hR
            have hdisj : Disjoint R A := by
              rw [Finset.disjoint_left]; intro i hi; exact Finset.mem_compl.mp (hR.1 hi)
            refine ⟨R ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
            rw [Finset.card_union_of_disjoint hdisj, hR.2]; omega
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun S hS hAS => ?_))
        have := Finset.card_le_card hAS
        rw [(Finset.mem_powersetCard.mp hS).2] at this
        omega
    rw [hcard_eq]
    have hm_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    have hstep1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    rcases hm_cases with h1 | h2 | h3 | h4
    · simp only [h1, if_pos hk]; dsimp only [b1]
      rw [div_eq_div_iff hC_pos.ne' hN_pos.ne']; linear_combination hstep1
    · simp only [h2]; dsimp only [b2]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2]
        have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
          have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
          have ha : N - 2 + 1 = N - 1 := by omega
          have hb : k - 2 + 1 = k - 1 := by omega
          rw [ha, hb] at this; linarith
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero hN_pos.ne' hNm1_pos.ne')]
        linear_combination (N : ℝ) * h2r + ((k : ℝ) - 1) * hstep1
      · rw [if_neg hk2]; have hk1 : k = 1 := by omega
        subst hk1; simp
    · simp only [h3]; dsimp only [b3]
      by_cases hk3 : 3 ≤ k
      · rw [if_pos hk3]
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
            have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
            have ha : N - 2 + 1 = N - 1 := by omega
            have hb : k - 2 + 1 = k - 1 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        have h3r : ((N : ℝ) - 2) * ((N - 3).choose (k - 3) : ℝ) = ((k : ℝ) - 2) * ((N - 2).choose (k - 2) : ℝ) := by
          have hnat : (N - 2) * (N - 3).choose (k - 3) = (k - 2) * (N - 2).choose (k - 2) := by
            have := Nat.add_one_mul_choose_eq (N - 3) (k - 3)
            have ha : N - 3 + 1 = N - 2 := by omega
            have hb : k - 3 + 1 = k - 2 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 2 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) =
              ((k - 2 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero (mul_ne_zero hN_pos.ne' hNm1_pos.ne') hNm2_pos.ne')]
        linear_combination (N : ℝ) * ((N : ℝ) - 1) * h3r + (N : ℝ) * ((k : ℝ) - 2) * h2r +
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * hstep1
      · rw [if_neg hk3]
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl <;> norm_num
    · simp only [h4]; dsimp only [b4]
      by_cases hk4 : 4 ≤ k
      · rw [if_pos hk4]
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
            have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
            have ha : N - 2 + 1 = N - 1 := by omega
            have hb : k - 2 + 1 = k - 1 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        have h3r : ((N : ℝ) - 2) * ((N - 3).choose (k - 3) : ℝ) = ((k : ℝ) - 2) * ((N - 2).choose (k - 2) : ℝ) := by
          have hnat : (N - 2) * (N - 3).choose (k - 3) = (k - 2) * (N - 2).choose (k - 2) := by
            have := Nat.add_one_mul_choose_eq (N - 3) (k - 3)
            have ha : N - 3 + 1 = N - 2 := by omega
            have hb : k - 3 + 1 = k - 2 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 2 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) =
              ((k - 2 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hc
        have h4r : ((N : ℝ) - 3) * ((N - 4).choose (k - 4) : ℝ) = ((k : ℝ) - 3) * ((N - 3).choose (k - 3) : ℝ) := by
          have hnat : (N - 3) * (N - 4).choose (k - 4) = (k - 3) * (N - 3).choose (k - 3) := by
            have := Nat.add_one_mul_choose_eq (N - 4) (k - 4)
            have ha : N - 4 + 1 = N - 3 := by omega
            have hb : k - 4 + 1 = k - 3 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 3 : ℕ) : ℝ) * ((N - 4).choose (k - 4) : ℝ) =
              ((k - 3 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_ofNat] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero hN_pos.ne' hNm1_pos.ne') hNm2_pos.ne') hNm3_pos.ne')]
        linear_combination (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * h4r +
          (N : ℝ) * ((N : ℝ) - 1) * ((k : ℝ) - 3) * h3r +
          (N : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * h2r +
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * hstep1
      · rw [if_neg hk4]
        have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk123 with rfl | rfl | rfl <;> norm_num
  have hexp4 : avgK N k (fun S => (ssum x S) ^ 4) =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        x a * x b * x c * x d *
          (match ({a, b, c, d} : Finset (Fin N)).card with
            | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) := by
    have hpt4 : ∀ S ∈ kSets N k, (ssum x S) ^ 4 =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          if ({a, b, c, d} : Finset (Fin N)) ⊆ S then x a * x b * x c * x d else 0 := by
      intro S _
      have h1 : (ssum x S) ^ 4 = (ssum x S) * ((ssum x S) * ((ssum x S) * (ssum x S))) := by ring
      rw [h1]
      have hs : ssum x S = ∑ i : Fin N, if i ∈ S then x i else 0 := by
        unfold ssum; rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hs]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
      have hsub : ({a, b, c, d} : Finset (Fin N)) ⊆ S ↔ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by
        simp [Finset.insert_subset_iff]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
        simp [hsub, ha, hb, hc, hd, mul_assoc]
    unfold avgK
    rw [Finset.sum_congr rfl hpt4]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := kSets N k)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
    have hA1 : 1 ≤ ({a, b, c, d} : Finset (Fin N)).card :=
      Finset.card_pos.mpr ⟨a, by simp⟩
    have hA4 : ({a, b, c, d} : Finset (Fin N)).card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [hcnt {a, b, c, d} hA1 hA4]
  rw [hexp4]
  let δ (u v : Fin N) : ℝ := if u = v then 1 else 0
  have hsum_zero : ∀ (f : Fin N → Fin N → Fin N → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * f b c d = 0 := by
    intro f
    have h1 : ∀ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * f b c d =
        x a * ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, f b c d := by
      intro a; simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_mul, hsum, zero_mul]
  have hS0 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d = 0 := by
    simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * x d))
  have hpair_zero : ∀ (u : Fin N), ∑ v : Fin N, x v = 0 := fun _ => hsum
  have hS_E2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) = 0 := by
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a b = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a b =
        (x a * x b * δ a b) * x c * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a c = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a c =
        (x a * x b * x c * δ a c) * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a d = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a d =
        (x a * x b * δ a d * x d) * x c by intros; ring]
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b c = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ b c)))
    have h5 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b d = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ b d)))
    have h6 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ c d = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ c d)))
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a b) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a d) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b d) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ c d) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, h4, h5, h6]; ring
  have hS_E3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) = 0 := by
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b c) = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a b * δ b c) =
        (x a * x b * x c * (δ a b * δ b c)) * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b d) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      simp_rw [show ∀ c : Fin N, x a * x b * x c * x d * (δ a b * δ b d) =
        (x a * x b * x d * (δ a b * δ b d)) * x c by intros; ring]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ c d) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      simp_rw [show ∀ b : Fin N, x a * x b * x c * x d * (δ a c * δ c d) =
        (x a * x c * x d * (δ a c * δ c d)) * x b by intros; ring]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ b c * δ c d) = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * (δ b c * δ c d))))
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b c)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ c d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ b c * δ c d)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, h4]; ring
  have hS_E22 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) =
      3 * (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
    have hδ : ∀ u : Fin N, ∑ v : Fin N, x v * δ u v = x u := by
      intro u; dsimp only [δ]; simp [mul_ite]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d)
          = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, (x a * (x b * δ a b)) * (x c * ∑ d : Fin N, x d * δ c d) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
        _ = (∑ i : Fin N, x i * x i) * ∑ c : Fin N, x c * x c := by
              simp_rw [hδ, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
        _ = (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
              have hsq : ∀ i : Fin N, x i * x i = (x i) ^ 2 := fun i => by ring
              rw [Finset.sum_congr rfl (fun i _ => hsq i)]; ring
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ b d) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      have hre : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a c * δ b d) =
          (x a * (x c * δ a c)) * (x b * (x d * δ b d)) := by intros; ring
      simp_rw [hre, ← Finset.mul_sum, hδ]
      have hswap : ∀ a : Fin N,
          ∑ b : Fin N, ∑ c : Fin N, x a * (x c * δ a c) * (x b * x b) =
          ∑ c : Fin N, ∑ b : Fin N, x a * (x c * δ a c) * (x b * x b) := fun _ => Finset.sum_comm
      simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
      simp_rw [show ∀ i : Fin N, x i * x i = (x i) ^ 2 by intro i; ring]; ring
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a d * δ b c) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      have hre : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a d * δ b c) =
          (x b * (x c * δ b c)) * (x a * (x d * δ a d)) := by intros; ring
      simp_rw [hre, ← Finset.mul_sum, hδ, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
      simp_rw [show ∀ i : Fin N, x i * x i = (x i) ^ 2 by intro i; ring]; ring
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ b d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a d * δ b c)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]; ring
  have hS_E4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ b c * δ c d) = ∑ i : Fin N, (x i) ^ 4 := by
    have hδ : ∀ u : Fin N, ∑ v : Fin N, x v * δ u v = x u := by
      intro u; dsimp only [δ]; simp [mul_ite]
    have hre1 : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a b * δ b c * δ c d) =
        (x a * x b * x c * (δ a b * δ b c)) * (x d * δ c d) := by intros; ring
    simp_rw [hre1, ← Finset.mul_sum, hδ]
    have hre2 : ∀ a b c : Fin N, x a * x b * x c * (δ a b * δ b c) * x c =
        (x a * x b * δ a b) * ((x c) ^ 2 * δ b c) := by intros; ring
    simp_rw [hre2, ← Finset.mul_sum]
    have hδ2 : ∀ u : Fin N, ∑ v : Fin N, (x v) ^ 2 * δ u v = (x u) ^ 2 := by
      intro u; dsimp only [δ]; simp [mul_ite]
    simp_rw [hδ2]
    have hre3 : ∀ a b : Fin N, x a * x b * δ a b * (x b) ^ 2 = x a * ((x b) ^ 3 * δ a b) := by intros; ring
    simp_rw [hre3, ← Finset.mul_sum]
    have hδ3 : ∀ u : Fin N, ∑ v : Fin N, (x v) ^ 3 * δ u v = (x u) ^ 3 := by
      intro u; dsimp only [δ]; simp [mul_ite]
    simp_rw [hδ3]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsub_pt : ∀ a b c d : Fin N,
      x a * x b * x c * x d *
        (match ({a, b, c, d} : Finset (Fin N)).card with
          | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) =
      b4 * (x a * x b * x c * x d) +
      (b3 - b4) * (x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)) +
      (b2 - 2 * b3 + b4) * (x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c)) +
      (b2 - 3 * b3 + 2 * b4) * (x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d)) +
      ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)) * (x a * x b * x c * x d * (δ a b * δ b c * δ c d)) := by
    intro a b c d
    rw [fourth_moment_pt b1 b2 b3 b4 a b c d]; ring
  have hpull4 : ∀ (c : ℝ) (f : Fin N → Fin N → Fin N → Fin N → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ c' : Fin N, ∑ d : Fin N, c * f a b c' d =
      c * ∑ a : Fin N, ∑ b : Fin N, ∑ c' : Fin N, ∑ d : Fin N, f a b c' d := by
    intro c f; simp_rw [← Finset.mul_sum]
  simp_rw [hsub_pt, Finset.sum_add_distrib]
  rw [hpull4 b4, hpull4 (b3 - b4), hpull4 (b2 - 2 * b3 + b4), hpull4 (b2 - 3 * b3 + 2 * b4),
    hpull4 ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)), hS0, hS_E2, hS_E22, hS_E3, hS_E4]
  have hid1 : b2 - 2 * b3 + b4 = lam N k * θ := by
    dsimp only [b2, b3, b4, θ]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne', hNm2_pos.ne', hNm3_pos.ne']; ring
  have hid2 : b1 - b2 = lam N k := by
    dsimp only [b1, b2]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne']; ring
  rw [hid1, hid2]; ring

/-- Lemma 3.4: 4th-moment bounds (`K ≤ max (3θ) (1 - 3θ)`, `E[Y^4]/λ ≤ K d^2 - d_+^3`, `d_+^3 + d_-^3 ≤ K d^2`, `d ≤ 4K`). -/
lemma lemma_3_4 {N k : ℕ} (W : NormWeights N k) (hN4 : 4 ≤ N) :
    let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
    let K : ℝ := avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2)
    K ≤ max (3 * θ) (1 - 3 * θ) ∧
    avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 ∧
    W.dp ^ 3 + W.dm ^ 3 ≤ K * W.d ^ 2 ∧
    W.d ≤ 4 * K := by
  intro θ K
  have hk := W.hk; have hkN := W.hkN
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hd_pos : 0 < W.d := W.d_pos
  have hK_eq : K = 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) := by
    dsimp only [K]
    rw [avgK_ssum_fourth hk hkN hN4 W.x W.hsum]
    change lam N k * (3 * θ * W.d ^ 2 + (1 - 6 * θ) * ∑ i : Fin N, (W.x i) ^ 4) / (lam N k * W.d ^ 2) = _
    field_simp [hlam_pos.ne', hd_pos.ne']
  have hratio_nn : 0 ≤ (∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2 :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (sq_nonneg _)
  have hratio_le1 : (∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hd_pos)]
    have hle : ∑ i : Fin N, (W.x i) ^ 4 ≤ (∑ i : Fin N, (W.x i) ^ 2) ^ 2 := by
      have hsq_exp : (∑ i : Fin N, (W.x i) ^ 2) ^ 2 =
          ∑ i : Fin N, ((W.x i) ^ 4 + (W.x i) ^ 2 * ∑ j ∈ (Finset.univ.erase i), (W.x j) ^ 2) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.add_sum_erase Finset.univ (fun j => (W.x j) ^ 2) (Finset.mem_univ i)]
        ring
      rw [hsq_exp]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have : 0 ≤ (W.x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (W.x j) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    exact hle
  have hK_ub : K ≤ max (3 * θ) (1 - 3 * θ) := by
    rw [hK_eq]
    by_cases h6 : 0 ≤ 1 - 6 * θ
    · have : 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) ≤ 3 * θ + (1 - 6 * θ) * 1 := by
        nlinarith only [h6, hratio_le1]
      exact (this.trans_eq (by ring)).trans (le_max_right _ _)
    · push Not at h6
      have : 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) ≤ 3 * θ := by
        nlinarith only [h6, hratio_nn]
      exact this.trans (le_max_left _ _)
  have h4_lb : ∀ (g : Finset (Fin N) → ℝ) (α : ℝ),
      (∀ S ∈ kSets N k, 0 ≤ g S) → 0 ≤ α →
      avgK N k g = lam N k → avgK N k (fun S => (g S) ^ 2) = lam N k * α →
      lam N k * α ^ 3 ≤ avgK N k (fun S => (g S) ^ 4) := by
    intro g α hg_nn hα_nn hg1 hg2
    have hpt : ∀ S ∈ kSets N k, 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S ≤ (g S) ^ 4 := by
      intro S hS
      have h1 : (g S) ^ 4 - (3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) =
          g S * (g S - α) ^ 2 * (g S + 2 * α) := by ring
      have hnn : 0 ≤ g S * (g S - α) ^ 2 * (g S + 2 * α) := by
        have := hg_nn S hS; positivity
      linarith only [h1, hnn]
    have havg : avgK N k (fun S => 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) ≤
        avgK N k (fun S => (g S) ^ 4) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    have hlhs : avgK N k (fun S => 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) = lam N k * α ^ 3 := by
      unfold avgK at hg1 hg2 ⊢
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_div, mul_div_assoc,
        mul_div_assoc, hg2, hg1]; ring
    linarith only [havg, hlhs]
  have hFp4 : lam N k * W.dp ^ 3 ≤ avgK N k (fun S => (max (ssum W.x S) 0) ^ 4) :=
    h4_lb (fun S => max (ssum W.x S) 0) W.dp (fun _ _ => le_max_right _ _) W.dp_nonneg W.hnorm
      (by unfold NormWeights.dp; field_simp [hlam_pos.ne'])
  have hYm4 : lam N k * W.dm ^ 3 ≤ avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) :=
    h4_lb (fun S => max (-ssum W.x S) 0) W.dm (fun _ _ => le_max_right _ _) W.dm_nonneg W.avgK_neg_eq
      (by unfold NormWeights.dm; field_simp [hlam_pos.ne'])
  have hsplit4 : avgK N k (fun S => (ssum W.x S) ^ 4) =
      avgK N k (fun S => (max (ssum W.x S) 0) ^ 4) +
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) := by
    unfold avgK; rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have hF4_eq : avgK N k (fun S => (ssum W.x S) ^ 4) = lam N k * K * W.d ^ 2 := by
    dsimp only [K]; field_simp [hlam_pos.ne', hd_pos.ne']
  have hY4_ub : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 := by
    rw [div_le_iff₀ hlam_pos]; linarith only [hsplit4, hF4_eq, hFp4]
  have hsum_cubes : W.dp ^ 3 + W.dm ^ 3 ≤ K * W.d ^ 2 := by
    have : lam N k * (W.dp ^ 3 + W.dm ^ 3) ≤ lam N k * (K * W.d ^ 2) := by
      linarith only [hsplit4, hF4_eq, hFp4, hYm4]
    exact le_of_mul_le_mul_left this hlam_pos
  have hd_le_4K : W.d ≤ 4 * K := by
    have hcube : W.d ^ 3 ≤ 4 * (W.dp ^ 3 + W.dm ^ 3) := by
      have hid : 4 * (W.dp ^ 3 + W.dm ^ 3) - (W.dp + W.dm) ^ 3 = 3 * (W.dp + W.dm) * (W.dp - W.dm) ^ 2 := by ring
      rw [W.dp_add_dm] at hid
      nlinarith only [hid, hd_pos, sq_nonneg (W.dp - W.dm)]
    have h3 : W.d ^ 3 ≤ 4 * K * W.d ^ 2 := by linarith only [hcube, hsum_cubes]
    have hd2 : 0 < W.d ^ 2 := sq_pos_of_pos hd_pos
    nlinarith only [h3, hd2]
  exact ⟨hK_ub, hY4_ub, hsum_cubes, hd_le_4K⟩

/-- Linearized polynomial Hölder inequality `(A.1)` (ZERO `Real.rpow`, ZERO `Real.sqrt`!):
for all `h ≥ 0` and any upper bound `K` on `E[F^4] / (lam * d^2)`,
`(1 - 1/k) * (d_+^3 + 3 h^2 d_- - K d^2) ≤ 3 h^2 x_0 + 2 h^3 (1 - x_0 bhat)`. -/
lemma holder_linear {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (K h : ℝ) (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K) (hh : 0 ≤ h) :
    (1 - 1 / (k : ℝ)) * (W.dp ^ 3 + 3 * h ^ 2 * W.dm - K * W.d ^ 2) ≤
      3 * h ^ 2 * W.x0 + 2 * h ^ 3 * (1 - W.x0 * W.bhat) := by
  have hk := W.hk; have hkN := W.hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let s : ℝ := W.x0 / (1 - 1 / (k : ℝ))
  have hs_nn : 0 ≤ s := div_nonneg (le_of_lt W.x0_pos) (le_of_lt h1mv_pos)
  have hpt : ∀ S ∈ kSets N k,
      let u := max (-ssum W.x S) 0
      let v := max (u - s) 0
      3 * h ^ 2 * (u ^ 2 - s * u) ≤ u ^ 4 + 2 * h ^ 3 * v := by
    intro S _ u v
    have hu_nn : 0 ≤ u := le_max_right _ _
    have hv_nn : 0 ≤ v := le_max_right _ _
    have hv_le_u : v ≤ u := max_le (by linarith only [hs_nn]) hu_nn
    have huv_ge : u ^ 2 - s * u ≤ u * v := by
      dsimp only [v]
      rcases le_or_gt 0 (u - s) with hge | hlt
      · rw [max_eq_left hge]; ring_nf; exact le_rfl
      · rw [max_eq_right (le_of_lt hlt)]; nlinarith only [hu_nn, hlt]
    have hpoly : 3 * h ^ 2 * (u * v) ≤ u ^ 4 + 2 * h ^ 3 * v := by
      have hid : u ^ 4 + 2 * h ^ 3 * v - 3 * h ^ 2 * (u * v) =
          (u - v) * u ^ 3 + v * (u - h) ^ 2 * (u + 2 * h) := by ring
      have hnn : 0 ≤ (u - v) * u ^ 3 + v * (u - h) ^ 2 * (u + 2 * h) := by
        have h1 : 0 ≤ u - v := by linarith only [hv_le_u]
        positivity
      linarith only [hid, hnn]
    nlinarith only [huv_ge, hpoly, sq_nonneg h]
  have havg : avgK N k (fun S => 3 * h ^ 2 * ((max (-ssum W.x S) 0) ^ 2 - s * max (-ssum W.x S) 0)) ≤
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4 + 2 * h ^ 3 * max (max (-ssum W.x S) 0 - s) 0) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
  have hL : avgK N k (fun S => 3 * h ^ 2 * ((max (-ssum W.x S) 0) ^ 2 - s * max (-ssum W.x S) 0)) / lam N k =
      3 * h ^ 2 * (W.dm - s) := by
    unfold avgK
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
    have hdm : (∑ S ∈ kSets N k, (max (-ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dm := by
      unfold NormWeights.dm avgK; field_simp [hlam_pos.ne']
    have hy1 : (∑ S ∈ kSets N k, max (-ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.avgK_neg_eq
    rw [hdm, hy1]; field_simp [hlam_pos.ne']
  have hR_eq : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4 + 2 * h ^ 3 * max (max (-ssum W.x S) 0 - s) 0) / lam N k =
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k +
      2 * h ^ 3 * (avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k) := by
    unfold avgK
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, add_div, mul_div_assoc, mul_div_assoc]
  have hdiv := div_le_div_of_nonneg_right havg (le_of_lt hlam_pos)
  rw [hL, hR_eq] at hdiv
  have hY4 := (lemma_3_4 W hN4).2.1
  have hY4_K : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 := by
    have : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) * W.d ^ 2 ≤ K * W.d ^ 2 :=
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    linarith only [hY4, this]
  have hs_eq : s = (k : ℝ) * W.x0 / ((k : ℝ) - 1) := by
    dsimp only [s]
    have hkm1 : (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    field_simp [hk_pos.ne', hkm1, h1mv_pos.ne']
  have htail := (lemma_3_1 W).2 hk2
  have htail_div : avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k ≤
      (1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ)) := by
    have h1 : (1 - 1 / (k : ℝ)) * (avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k) ≤
        1 - W.x0 * W.bhat := by
      have : (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
          lam N k * (1 - W.x0 * W.bhat) := by
        simpa only [hs_eq] using htail
      rw [mul_div_assoc', div_le_iff₀ hlam_pos]; linarith only [this]
    rwa [le_div_iff₀' h1mv_pos]
  have hcomb : 3 * h ^ 2 * (W.dm - s) ≤
      (K * W.d ^ 2 - W.dp ^ 3) + 2 * h ^ 3 * ((1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ))) := by
    have h2h3 : 0 ≤ 2 * h ^ 3 := by positivity
    nlinarith only [hdiv, hY4_K, htail_div, h2h3]
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1mv_pos)
  have hks : (1 - 1 / (k : ℝ)) * s = W.x0 := by
    dsimp only [s]; exact mul_div_cancel₀ W.x0 h1mv_pos.ne'
  have h2 : (1 - 1 / (k : ℝ)) * (2 * h ^ 3 * ((1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ)))) =
      2 * h ^ 3 * (1 - W.x0 * W.bhat) := by
    rw [← mul_assoc, mul_comm (1 - 1 / (k : ℝ)) (2 * h ^ 3), mul_assoc, mul_div_cancel₀ _ h1mv_pos.ne']
  have h3 : (1 - 1 / (k : ℝ)) * (3 * h ^ 2 * (W.dm - s)) =
      (1 - 1 / (k : ℝ)) * (3 * h ^ 2 * W.dm) - 3 * h ^ 2 * W.x0 := by
    linear_combination -(3 * h ^ 2) * hks
  linarith only [hmul, h2, h3]

/-- Cubed polynomial Hölder inequality `(3.15)` (ZERO `Real.rpow`!):
whenever `K ≤ 9 / 16` (e.g. `k ≥ 7`, `4k ≤ N ≤ 5k`),
`((1 - 1/k) * d_- - x_0)^3 ≤ (9/16) * (1 - 1/k) * d^2 * (1 - x_0 * bhat)^2`. -/
lemma holder_cubic {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 9 / 16) :
    ((1 - 1 / (k : ℝ)) * W.dm - W.x0) ^ 3 ≤
      (9 / 16) * (1 - 1 / (k : ℝ)) * W.d ^ 2 * (1 - W.x0 * W.bhat) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  let A : ℝ := (1 - 1 / (k : ℝ)) * W.dm - W.x0
  let B : ℝ := 1 - W.x0 * W.bhat
  let C : ℝ := (9 / 16) * (1 - 1 / (k : ℝ)) * W.d ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; linarith only [(lemma_3_1 W).1]
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hlin : ∀ h : ℝ, 0 ≤ h → 3 * h ^ 2 * A - 2 * h ^ 3 * B ≤ C := by
    intro h hh
    have h1 := holder_linear W hk2 hN4 (9 / 16) h hK hh
    have hdp3 : 0 ≤ (1 - 1 / (k : ℝ)) * W.dp ^ 3 := mul_nonneg (le_of_lt h1mv_pos) (pow_nonneg W.dp_nonneg 3)
    dsimp only [A, B, C]
    linarith only [h1, hdp3]
  change A ^ 3 ≤ C * B ^ 2
  rcases le_or_gt A 0 with hA_le | hA_pos
  · have h1 : A ^ 3 ≤ 0 := by nlinarith only [hA_le, sq_nonneg A]
    have h2 : 0 ≤ C * B ^ 2 := mul_nonneg hC_nn (sq_nonneg B)
    linarith only [h1, h2]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · exfalso
      let h : ℝ := 1 + C / (3 * A)
      have hh_ge1 : 1 ≤ h := by dsimp only [h]; have : 0 ≤ C / (3 * A) := div_nonneg hC_nn (by linarith); linarith
      have h1 := hlin h (by linarith only [hh_ge1])
      rw [← hB0, mul_zero, sub_zero] at h1
      have hsq : h ≤ h ^ 2 := by nlinarith only [hh_ge1]
      have h3hA : 3 * h * A = 3 * A + C := by dsimp only [h]; field_simp [hA_pos.ne']
      nlinarith only [h1, hsq, h3hA, hA_pos]
    · have h1 := hlin (A / B) (div_nonneg (le_of_lt hA_pos) (le_of_lt hB_pos))
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
      have hL : (3 * (A / B) ^ 2 * A - 2 * (A / B) ^ 3 * B) * B ^ 2 = A ^ 3 := by
        field_simp [hB_pos.ne']; ring
      rw [hL] at hmul
      exact hmul

/-
  ========================================================================
  SECTION 5: EXACT BERNSTEIN ENGINE, LEMMA A.1, PROP 2.3, LEMMA 2.4, PROP 3.5
  ========================================================================
-/

/-- Degree-2 Bernstein positivity on `[0, 1]`. -/
lemma pos_of_deg2_bernstein (c0 c1 c2 s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 < c0) (h1 : 0 ≤ 2 * c0 + c1) (h2 : 0 < c0 + c1 + c2) :
    0 < c0 + c1 * s + c2 * s ^ 2 := by
  have hid : c0 + c1 * s + c2 * s ^ 2 =
      c0 * (1 - s) ^ 2 + (2 * c0 + c1) * s * (1 - s) + (c0 + c1 + c2) * s ^ 2 := by ring
  rw [hid]
  have h1ms : 0 ≤ 1 - s := by linarith only [hs1]
  have hmid : 0 ≤ (2 * c0 + c1) * s * (1 - s) := by positivity
  rcases le_or_gt (1 / 2 : ℝ) s with hs | hs
  · have : 0 < (c0 + c1 + c2) * s ^ 2 := by positivity
    have : 0 ≤ c0 * (1 - s) ^ 2 := by positivity
    linarith
  · have h1ms_pos : 0 < 1 - s := by linarith only [hs]
    have : 0 < c0 * (1 - s) ^ 2 := by positivity
    have : 0 ≤ (c0 + c1 + c2) * s ^ 2 := by positivity
    linarith

/-- Degree-4 Bernstein positivity on `[0, 1]`. -/
lemma pos_of_deg4_bernstein (c0 c1 c2 c3 c4 s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 < c0) (h1 : 0 ≤ 4 * c0 + c1) (h2 : 0 ≤ 6 * c0 + 3 * c1 + c2)
    (h3 : 0 ≤ 4 * c0 + 3 * c1 + 2 * c2 + c3) (h4 : 0 < c0 + c1 + c2 + c3 + c4) :
    0 < c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 := by
  have hid : c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 =
      c0 * (1 - s) ^ 4 + (4 * c0 + c1) * s * (1 - s) ^ 3 +
      (6 * c0 + 3 * c1 + c2) * s ^ 2 * (1 - s) ^ 2 +
      (4 * c0 + 3 * c1 + 2 * c2 + c3) * s ^ 3 * (1 - s) +
      (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by ring
  rw [hid]
  have h1ms : 0 ≤ 1 - s := by linarith only [hs1]
  have hm1 : 0 ≤ (4 * c0 + c1) * s * (1 - s) ^ 3 := by positivity
  have hm2 : 0 ≤ (6 * c0 + 3 * c1 + c2) * s ^ 2 * (1 - s) ^ 2 := by positivity
  have hm3 : 0 ≤ (4 * c0 + 3 * c1 + 2 * c2 + c3) * s ^ 3 * (1 - s) := by positivity
  rcases le_or_gt (1 / 2 : ℝ) s with hs | hs
  · have : 0 < (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by positivity
    have : 0 ≤ c0 * (1 - s) ^ 4 := by positivity
    linarith
  · have h1ms_pos : 0 < 1 - s := by linarith only [hs]
    have : 0 < c0 * (1 - s) ^ 4 := by positivity
    have : 0 ≤ (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by positivity
    linarith

/-- Pure-real algebraic identity for `x0 * G(dhi)` in `concave_A1_contradiction`. -/
lemma concave_A1_hi_poly (v dp0 K_ub dhi h Q Ap Bp bhat0 a0 δ s x0 : ℝ)
    (hx0_pos : 0 < x0) (hx0_eq : x0 = a0 + δ * s) :
    x0 * ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) - K_ub * dhi ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
    ((1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * a0 + 3 * h ^ 2 * ((1 - Ap) * dhi * a0 - Bp * dhi - Q * a0 ^ 2)) -
      (3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)) * a0) +
    ((1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * δ + 3 * h ^ 2 * ((1 - Ap) * dhi * δ - 2 * Q * a0 * δ)) -
      (6 * h ^ 2 * a0 + 2 * h ^ 3 - 4 * h ^ 3 * bhat0 * a0) * δ) * s +
    (((1 - v) * (-3 * h ^ 2 * Q) - (3 * h ^ 2 - 2 * h ^ 3 * bhat0)) * δ ^ 2) * s ^ 2 := by
  have h1 : x0 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) =
      (1 - Ap) * dhi * x0 - Bp * dhi - Q * x0 ^ 2 := by
    field_simp [hx0_pos.ne']; ring
  have h2 : x0 * ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) - K_ub * dhi ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
      (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * x0 + 3 * h ^ 2 * ((1 - Ap) * dhi * x0 - Bp * dhi - Q * x0 ^ 2)) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0)) * x0 := by
    linear_combination (1 - v) * (3 * h ^ 2) * h1
  rw [h2, hx0_eq]; ring

/-- Pure-real algebraic identity for `(Ap * x0 + Bp)^2 * G(d0_val)` in `concave_A1_contradiction`. -/
lemma concave_A1_lo_poly (v dp0 K_ub h Q Ap Bp bhat0 a0 δ s x0 : ℝ)
    (hx0_pos : 0 < x0) (_hP_pos : 0 < Ap + Bp / x0) (hPnum_pos : 0 < Ap * x0 + Bp)
    (hx0_eq : x0 = a0 + δ * s) :
    let d0_val : ℝ := (dp0 - Q * x0) / (Ap + Bp / x0)
    let p0 : ℝ := Ap * a0 + Bp
    let p1 : ℝ := Ap * δ
    let d0 : ℝ := a0 * (dp0 - Q * a0)
    let d1 : ℝ := δ * (dp0 - 2 * Q * a0)
    let d2 : ℝ := -Q * δ ^ 2
    let r0 : ℝ := 3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)
    let r1 : ℝ := (3 * h ^ 2 - 2 * h ^ 3 * bhat0) * δ
    let α : ℝ := (1 - v) * (dp0 ^ 3 - 3 * h ^ 2 * dp0)
    let β : ℝ := (1 - v) * (3 * h ^ 2)
    let γ : ℝ := -(1 - v) * K_ub
    (Ap * x0 + Bp) ^ 2 *
      ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * d0_val - Q * x0) - K_ub * d0_val ^ 2) -
        (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
    ((α - r0) * p0 ^ 2 + β * d0 * p0 + γ * d0 ^ 2) +
    ((α - r0) * (2 * p0 * p1) - r1 * p0 ^ 2 + β * (d0 * p1 + d1 * p0) + γ * (2 * d0 * d1)) * s +
    ((α - r0) * p1 ^ 2 - r1 * (2 * p0 * p1) + β * (d1 * p1 + d2 * p0) + γ * (d1 ^ 2 + 2 * d0 * d2)) * s ^ 2 +
    (-r1 * p1 ^ 2 + β * (d2 * p1) + γ * (2 * d1 * d2)) * s ^ 3 +
    (γ * d2 ^ 2) * s ^ 4 := by
  intro d0_val p0 p1 d0 d1 d2 r0 r1 α β γ
  have hdm0 : (1 - (Ap + Bp / x0)) * d0_val - Q * x0 = d0_val - dp0 := by
    dsimp only [d0_val]; field_simp [_hP_pos.ne']; ring
  rw [hdm0]
  have hd0_eq : d0_val = x0 * (dp0 - Q * x0) / (Ap * x0 + Bp) := by
    dsimp only [d0_val]; field_simp [hx0_pos.ne', _hP_pos.ne', hPnum_pos.ne']
  rw [hd0_eq]
  have hclear : (Ap * x0 + Bp) ^ 2 *
      ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * (x0 * (dp0 - Q * x0) / (Ap * x0 + Bp) - dp0) -
        K_ub * (x0 * (dp0 - Q * x0) / (Ap * x0 + Bp)) ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
      (α - (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) * (Ap * x0 + Bp) ^ 2 +
      β * (x0 * (dp0 - Q * x0)) * (Ap * x0 + Bp) +
      γ * (x0 * (dp0 - Q * x0)) ^ 2 := by
    dsimp only [α, β, γ]; field_simp [hPnum_pos.ne']; ring
  have hp_eq : Ap * x0 + Bp = p0 + p1 * s := by rw [hx0_eq]; dsimp only [p0, p1]; ring
  have hd_eq : x0 * (dp0 - Q * x0) = d0 + d1 * s + d2 * s ^ 2 := by rw [hx0_eq]; dsimp only [d0, d1, d2]; ring
  have hr_eq : 3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0) = r0 + r1 * s := by rw [hx0_eq]; dsimp only [r0, r1]; ring
  rw [hclear, hp_eq, hd_eq, hr_eq]
  ring

/-- Shared rigorous concave-quadratic `(A.1)` contradiction engine on `x0 ∈ [a0, a1]`.
Certifies `False` purely from 8 rational inequalities checked by `norm_num`! -/
lemma concave_A1_contradiction {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (t_mu bhat0 K_ub h a0 a1 : ℝ)
    (ht_pos : 0 < t_mu) (hmu : W.mu ≤ t_mu * ((k : ℝ) / (N : ℝ)))
    (hbhat : bhat0 ≤ W.bhat)
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K_ub)
    (hK_pos : 0 < K_ub) (hh_nn : 0 ≤ h)
    (hx0_lo : a0 ≤ W.x0) (hx0_hi : W.x0 ≤ a1)
    (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ a0)
    (ha0_pos : 0 < a0)
    (hg0 :
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let dhi : ℝ := 4 * K_ub
      let v : ℝ := 1 / (k : ℝ)
      let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
      let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
      let δ : ℝ := a1 - a0
      let g0 : ℝ := (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * a0 + 3 * h ^ 2 * ((1 - Ap) * dhi * a0 - Bp * dhi - Q * a0 ^ 2)) -
        (3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)) * a0
      let g1 : ℝ := (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * δ + 3 * h ^ 2 * ((1 - Ap) * dhi * δ - 2 * Q * a0 * δ)) -
        (6 * h ^ 2 * a0 + 2 * h ^ 3 - 4 * h ^ 3 * bhat0 * a0) * δ
      let g2 : ℝ := ((1 - v) * (-3 * h ^ 2 * Q) - (3 * h ^ 2 - 2 * h ^ 3 * bhat0)) * δ ^ 2
      0 < g0 ∧ 0 ≤ 2 * g0 + g1 ∧ 0 < g0 + g1 + g2)
    (hc0 :
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let v : ℝ := 1 / (k : ℝ)
      let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
      let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
      let δ : ℝ := a1 - a0
      let p0 : ℝ := Ap * a0 + Bp
      let p1 : ℝ := Ap * δ
      let d0 : ℝ := a0 * (dp0 - Q * a0)
      let d1 : ℝ := δ * (dp0 - 2 * Q * a0)
      let d2 : ℝ := -Q * δ ^ 2
      let r0 : ℝ := 3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)
      let r1 : ℝ := (3 * h ^ 2 - 2 * h ^ 3 * bhat0) * δ
      let α : ℝ := (1 - v) * (dp0 ^ 3 - 3 * h ^ 2 * dp0)
      let β : ℝ := (1 - v) * (3 * h ^ 2)
      let γ : ℝ := -(1 - v) * K_ub
      let c0 : ℝ := (α - r0) * p0 ^ 2 + β * d0 * p0 + γ * d0 ^ 2
      let c1 : ℝ := (α - r0) * (2 * p0 * p1) - r1 * p0 ^ 2 + β * (d0 * p1 + d1 * p0) + γ * (2 * d0 * d1)
      let c2 : ℝ := (α - r0) * p1 ^ 2 - r1 * (2 * p0 * p1) + β * (d1 * p1 + d2 * p0) + γ * (d1 ^ 2 + 2 * d0 * d2)
      let c3 : ℝ := -r1 * p1 ^ 2 + β * (d2 * p1) + γ * (2 * d1 * d2)
      let c4 : ℝ := γ * d2 ^ 2
      0 < c0 ∧ 0 ≤ 4 * c0 + c1 ∧ 0 ≤ 6 * c0 + 3 * c1 + c2 ∧
        0 ≤ 4 * c0 + 3 * c1 + 2 * c2 + c3 ∧ 0 < c0 + c1 + c2 + c3 + c4) :
    False := by
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
  let dp0 : ℝ := Q / t_mu
  let dhi : ℝ := 4 * K_ub
  let v : ℝ := 1 / (k : ℝ)
  let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
  let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
  let δ : ℝ := a1 - a0
  have hx0_pos : 0 < W.x0 := lt_of_lt_of_le ha0_pos hx0_lo
  have hP_pos : 0 < Ap + Bp / W.x0 := by
    have hAp : 0 < Ap := by dsimp only [Ap]; positivity
    have hBp : 0 < Bp := by dsimp only [Bp]; positivity
    positivity
  have hPnum_pos : 0 < Ap * W.x0 + Bp := by
    have hAp : 0 < Ap := by dsimp only [Ap]; positivity
    have hBp : 0 < Bp := by dsimp only [Bp]; positivity
    positivity
  have hs_ex : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ W.x0 = a0 + δ * s := by
    rcases eq_or_lt_of_le (hx0_lo.trans hx0_hi) with heq | hlt
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have : W.x0 = a0 := le_antisymm (heq ▸ hx0_hi) hx0_lo
      rw [this, mul_zero, add_zero]
    · have hδ_pos : 0 < δ := sub_pos.mpr hlt
      refine ⟨(W.x0 - a0) / δ, div_nonneg (sub_nonneg.mpr hx0_lo) (le_of_lt hδ_pos), ?_, ?_⟩
      · rw [div_le_one hδ_pos]; dsimp only [δ]; linarith only [hx0_hi]
      · dsimp only [δ]; field_simp [hδ_pos.ne']; ring
  obtain ⟨s, hs0, hs1, hx0_eq⟩ := hs_ex
  have hdp_ge : dp0 ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t_mu * ((k : ℝ) / (N : ℝ))) = dp0 := by
      dsimp only [dp0, Q]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', ht_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hdp_le : W.dp ≤ Q * W.x0 + (Ap + Bp / W.x0) * W.d := by
    have hub := lemma_3_2_ub W W.x0 le_rfl (hH_fl.trans hx0_lo)
    have hcoeff : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * W.x0) ≤ Ap + Bp / W.x0 := by
      have hBp_eq : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * W.x0) = Bp / W.x0 := by
        dsimp only [Bp]; field_simp [hNk_pos.ne', hNm1_pos.ne', hx0_pos.ne']
      rw [hBp_eq]; linarith only [hmu]
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    have hmul := mul_le_mul_of_nonneg_right hcoeff hd_nn
    linarith only [hub, hmul]
  let P : ℝ := Ap + Bp / W.x0
  let d0_val : ℝ := (dp0 - Q * W.x0) / P
  have hd_lo : d0_val ≤ W.d := by
    dsimp only [d0_val, P]; rw [div_le_iff₀ hP_pos]; linarith only [hdp_ge, hdp_le]
  have hd_hi : W.d ≤ dhi := by
    have h4 := (lemma_3_4 W hN4).2.2.2
    dsimp only [dhi]; linarith only [h4, hK]
  have hdm_ge : (1 - P) * W.d - Q * W.x0 ≤ W.dm := by
    linarith only [W.dp_add_dm, hdp_le]
  let G : ℝ → ℝ := fun d =>
    (1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - P) * d - Q * W.x0) - K_ub * d ^ 2) -
    (3 * h ^ 2 * W.x0 + 2 * h ^ 3 * (1 - bhat0 * W.x0))
  have hGW_le : G W.d ≤ 0 := by
    have hlin := holder_linear W hk2 hN4 K_ub h hK hh_nn
    have hdp0_nn : 0 ≤ dp0 := by dsimp only [dp0, Q]; positivity
    have hdp3 : dp0 ^ 3 ≤ W.dp ^ 3 := pow_le_pow_left₀ hdp0_nn hdp_ge 3
    have hdm_mul : 3 * h ^ 2 * ((1 - P) * W.d - Q * W.x0) ≤ 3 * h ^ 2 * W.dm :=
      mul_le_mul_of_nonneg_left hdm_ge (by positivity)
    have hb_mul : 2 * h ^ 3 * (1 - W.x0 * W.bhat) ≤ 2 * h ^ 3 * (1 - bhat0 * W.x0) := by
      have h1 : bhat0 * W.x0 ≤ W.x0 * W.bhat := by
        rw [mul_comm bhat0 W.x0]; exact mul_le_mul_of_nonneg_left hbhat (le_of_lt hx0_pos)
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
    have h1mv_mul : (1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - P) * W.d - Q * W.x0) - K_ub * W.d ^ 2) ≤
        (1 - v) * (W.dp ^ 3 + 3 * h ^ 2 * W.dm - K_ub * W.d ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdp3, hdm_mul]) (le_of_lt h1mv_pos)
    dsimp only [G, v] at h1mv_mul ⊢
    linarith only [hlin, h1mv_mul, hb_mul]
  have hGhi_pos : 0 < G dhi := by
    have hdeg2 := pos_of_deg2_bernstein _ _ _ s hs0 hs1 hg0.1 hg0.2.1 hg0.2.2
    have hrew := concave_A1_hi_poly v dp0 K_ub dhi h Q Ap Bp bhat0 a0 δ s W.x0 hx0_pos hx0_eq
    have hmul_pos : 0 < W.x0 * G dhi := by dsimp only [G, P]; linarith only [hdeg2, hrew]
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hx0_pos)
  have hGlo_pos : 0 < G d0_val := by
    have hdeg4 := pos_of_deg4_bernstein _ _ _ _ _ s hs0 hs1 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2.1 hc0.2.2.2.2
    have hrew := concave_A1_lo_poly v dp0 K_ub h Q Ap Bp bhat0 a0 δ s W.x0 hx0_pos hP_pos hPnum_pos hx0_eq
    have hmul_pos : 0 < (Ap * W.x0 + Bp) ^ 2 * G d0_val := by
      dsimp only [G, d0_val, P]; exact lt_of_lt_of_eq hdeg4 hrew.symm
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)
  rcases eq_or_lt_of_le (hd_lo.trans hd_hi) with heq | hlt
  · have : W.d = d0_val := le_antisymm (heq ▸ hd_hi) hd_lo
    rw [this] at hGW_le; linarith only [hGW_le, hGlo_pos]
  · have hconc : (dhi - d0_val) * G W.d =
        (dhi - W.d) * G d0_val + (W.d - d0_val) * G dhi +
        (1 - v) * K_ub * (dhi - d0_val) * (W.d - d0_val) * (dhi - W.d) := by
      dsimp only [G]; ring
    have hquad_nn : 0 ≤ (1 - v) * K_ub * (dhi - d0_val) * (W.d - d0_val) * (dhi - W.d) := by
      have h1 : 0 ≤ dhi - d0_val := by linarith only [hlt]
      have h2 : 0 ≤ W.d - d0_val := by linarith only [hd_lo]
      have h3 : 0 ≤ dhi - W.d := by linarith only [hd_hi]
      dsimp only [v]; positivity
    have hlin_pos : 0 < (dhi - W.d) * G d0_val + (W.d - d0_val) * G dhi := by
      rcases eq_or_lt_of_le hd_lo with hlo_eq | hlo_lt
      · rw [← hlo_eq, sub_self, zero_mul, add_zero]
        exact mul_pos (by linarith only [hlt]) hGlo_pos
      · have h1 : 0 ≤ (dhi - W.d) * G d0_val := mul_nonneg (by linarith only [hd_hi]) (le_of_lt hGlo_pos)
        have h2 : 0 < (W.d - d0_val) * G dhi := mul_pos (by linarith only [hlo_lt]) hGhi_pos
        linarith only [h1, h2]
    have hprod_pos : 0 < (dhi - d0_val) * G W.d := by linarith only [hconc, hquad_nn, hlin_pos]
    have hdiff_pos : 0 < dhi - d0_val := by linarith only [hlt]
    nlinarith only [hprod_pos, hdiff_pos, hGW_le]

/- Computable 2D integer polynomial Bernstein reflection engine (pure kernel `decide`). -/
abbrev P1 := List ℤ
abbrev P2 := List P1

def p1Add : P1 → P1 → P1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

def p1Neg (p : P1) : P1 := p.map (- ·)
def p1Sub (p q : P1) : P1 := p1Add p (p1Neg q)
def p1Scale (c : ℤ) (p : P1) : P1 := if c == 0 then [] else p.map (c * ·)

def p1Mul : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

def p2Add : P2 → P2 → P2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

def p2Neg (p : P2) : P2 := p.map p1Neg
def p2Sub (p q : P2) : P2 := p2Add p (p2Neg q)
def p2Scale (c : ℤ) (p : P2) : P2 := if c == 0 then [] else p.map (p1Scale c)
def p2Mul1 (a : P1) (q : P2) : P2 := q.map (p1Mul a)

def p2Mul : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => p2Add (p2Mul1 a q) ([] :: p2Mul p q)

def p2Sq (p : P2) : P2 := p2Mul p p
def p2Cube (p : P2) : P2 := p2Mul p (p2Sq p)

def step1 (b : P1) : P1 := p1Add b (0 :: b)

def elev1 : ℕ → P1 → P1
  | 0, b => b
  | n + 1, b => elev1 n (step1 b)

def toBern1 : ℕ → P1 → P1
  | _, [] => []
  | d, [c] => elev1 d [c]
  | d, c :: rest => p1Add (elev1 d [c]) (0 :: toBern1 (d - 1) rest)

def step2 (b : P2) : P2 := p2Add b ([] :: b)

def elev2 : ℕ → P2 → P2
  | 0, b => b
  | n + 1, b => elev2 n (step2 b)

def toBern2Outer : ℕ → P2 → P2
  | _, [] => []
  | d, [row] => elev2 d [row]
  | d, row :: rest => p2Add (elev2 d [row]) ([] :: toBern2Outer (d - 1) rest)

def toBern2 (ds dt : ℕ) (p : P2) : P2 :=
  (toBern2Outer ds p).map (toBern1 dt)

def allPos1 (d : ℕ) (b : P1) : Bool :=
  (b.length == d + 1) && b.all (fun c => decide (0 < c))

def allPos2 (ds dt : ℕ) (p : P2) : Bool :=
  (p.length == ds + 1) && p.all (allPos1 dt)

def checkDeg2 (ds dt : ℕ) (p : P2) : Bool :=
  (p.length ≤ ds + 1) && p.all (fun row => decide (row.length ≤ dt + 1))

def eval1 (p : P1) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | c :: rest => (c : ℝ) + x * eval1 rest x

def eval2 (p : P2) (s t : ℝ) : ℝ :=
  match p with
  | [] => 0
  | row :: rest => eval1 row t + s * eval2 rest s t

def evalBernR : ℕ → List ℝ → ℝ → ℝ
  | _, [], _ => 0
  | d, c :: rest, x => c * (1 - x) ^ d + x * evalBernR (d - 1) rest x

def evalBern1 (d : ℕ) (b : P1) (x : ℝ) : ℝ :=
  evalBernR d (b.map (fun c : ℤ => (c : ℝ))) x

def evalBern2 (ds dt : ℕ) (p : P2) (s t : ℝ) : ℝ :=
  evalBernR ds (p.map (fun row => evalBern1 dt row t)) s

lemma eval1_add (p q : P1) (x : ℝ) : eval1 (p1Add p q) x = eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil => simp [p1Add, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, eval1]
    | cons b q => simp [p1Add, eval1, ih]; ring

lemma eval1_neg (p : P1) (x : ℝ) : eval1 (p1Neg p) x = -eval1 p x := by
  induction p with
  | nil => simp [p1Neg, eval1]
  | cons a p ih =>
    simp only [p1Neg, List.map_cons, eval1, Int.cast_neg]
    change -(a : ℝ) + x * eval1 (p1Neg p) x = -((a : ℝ) + x * eval1 p x)
    rw [ih]; ring

lemma eval1_scale (c : ℤ) (p : P1) (x : ℝ) : eval1 (p1Scale c p) x = (c : ℝ) * eval1 p x := by
  unfold p1Scale
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, eval1]
  · induction p with
    | nil => simp [eval1]
    | cons a p ih => simp [eval1, ih]; ring

lemma eval1_mul (p q : P1) (x : ℝ) : eval1 (p1Mul p q) x = eval1 p x * eval1 q x := by
  induction p with
  | nil => simp [p1Mul, eval1]
  | cons a p ih => simp [p1Mul, eval1_add, eval1_scale, eval1, ih]; ring

lemma eval2_add (p q : P2) (s t : ℝ) : eval2 (p2Add p q) s t = eval2 p s t + eval2 q s t := by
  induction p generalizing q with
  | nil => simp [p2Add, eval2]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, eval2]
    | cons b q => simp [p2Add, eval2, eval1_add, ih]; ring

lemma eval2_neg (p : P2) (s t : ℝ) : eval2 (p2Neg p) s t = -eval2 p s t := by
  induction p with
  | nil => simp [p2Neg, eval2]
  | cons a p ih =>
    simp only [p2Neg, List.map_cons, eval2, eval1_neg]
    change -eval1 a t + s * eval2 (p2Neg p) s t = -(eval1 a t + s * eval2 p s t)
    rw [ih]; ring

lemma eval2_sub (p q : P2) (s t : ℝ) : eval2 (p2Sub p q) s t = eval2 p s t - eval2 q s t := by
  simp [p2Sub, eval2_add, eval2_neg, sub_eq_add_neg]

lemma eval2_scale (c : ℤ) (p : P2) (s t : ℝ) : eval2 (p2Scale c p) s t = (c : ℝ) * eval2 p s t := by
  unfold p2Scale
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, eval2]
  · induction p with
    | nil => simp [eval2]
    | cons a p ih => simp [eval2, eval1_scale, ih]; ring

lemma eval2_mul1 (a : P1) (q : P2) (s t : ℝ) : eval2 (p2Mul1 a q) s t = eval1 a t * eval2 q s t := by
  induction q with
  | nil => simp [p2Mul1, eval2]
  | cons b q ih =>
    simp only [p2Mul1, List.map_cons, eval2, eval1_mul]
    change eval1 a t * eval1 b t + s * eval2 (p2Mul1 a q) s t = eval1 a t * (eval1 b t + s * eval2 q s t)
    rw [ih]; ring

lemma eval2_mul (p q : P2) (s t : ℝ) : eval2 (p2Mul p q) s t = eval2 p s t * eval2 q s t := by
  induction p with
  | nil => simp [p2Mul, eval2]
  | cons a p ih => simp [p2Mul, eval2_add, eval2_mul1, eval2, eval1, ih]; ring

lemma eval2_sq (p : P2) (s t : ℝ) : eval2 (p2Sq p) s t = (eval2 p s t) ^ 2 := by
  simp [p2Sq, eval2_mul, sq]

lemma eval2_cube (p : P2) (s t : ℝ) : eval2 (p2Cube p) s t = (eval2 p s t) ^ 3 := by
  simp [p2Cube, eval2_mul, eval2_sq]; ring

lemma evalBern1_add (d : ℕ) (p q : P1) (x : ℝ) :
    evalBern1 d (p1Add p q) x = evalBern1 d p x + evalBern1 d q x := by
  induction p generalizing d q with
  | nil => simp [p1Add, evalBern1, evalBernR]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, evalBern1, evalBernR]
    | cons b q =>
      simp only [p1Add, evalBern1, List.map_cons, evalBernR, Int.cast_add]
      have := ih (d - 1) q
      simp only [evalBern1] at this
      rw [this]; ring

lemma evalBern1_succ_zero (d : ℕ) (b : P1) (x : ℝ) :
    evalBern1 (d + 1) (0 :: b) x = x * evalBern1 d b x := by
  simp [evalBern1, evalBernR]

lemma evalBern1_mul_one_sub (d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + 1) b x = (1 - x) * evalBern1 d b x := by
  induction b generalizing d with
  | nil => simp [evalBern1, evalBernR]
  | cons a rest ih =>
    simp only [evalBern1, List.map_cons, evalBernR, Nat.add_sub_cancel]
    cases rest with
    | nil => simp [evalBernR, pow_succ]; ring
    | cons b bs =>
      have hlen : (b :: bs).length ≤ d := by simp only [List.length_cons] at hb ⊢; omega
      have hd1 : 1 ≤ d := by simp only [List.length_cons] at hlen; omega
      have hsub : d = (d - 1) + 1 := by omega
      have ih' := ih (d - 1) (by omega)
      simp only [evalBern1] at ih'
      rw [← hsub] at ih'
      rw [ih', pow_succ]; ring

lemma evalBern1_step (d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + 1) (step1 b) x = evalBern1 d b x := by
  unfold step1
  rw [evalBern1_add, evalBern1_mul_one_sub d b x hb, evalBern1_succ_zero]
  ring

lemma length_p1Add_le (p q : P1) : (p1Add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [p1Add]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add]
    | cons b q => simp only [p1Add, List.length_cons]; have := ih q; omega

lemma length_step1_le (b : P1) : (step1 b).length ≤ b.length + 1 := by
  unfold step1
  have := length_p1Add_le b (0 :: b)
  simp only [List.length_cons] at this
  omega

lemma evalBern1_elev1 (n d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + n) (elev1 n b) x = evalBern1 d b x := by
  induction n generalizing d b with
  | zero => simp [elev1]
  | succ m ih =>
    simp only [elev1]
    have h1 : d + (m + 1) = (d + 1) + m := by omega
    rw [h1, ih (d + 1) (step1 b) (by have := length_step1_le b; omega)]
    exact evalBern1_step d b x hb

lemma evalBern1_toBern1 (d : ℕ) (p : P1) (x : ℝ) (hp : p.length ≤ d + 1) :
    evalBern1 d (toBern1 d p) x = eval1 p x := by
  induction p generalizing d with
  | nil => simp [toBern1, evalBern1, evalBernR, eval1]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [toBern1, eval1, mul_zero, add_zero]
      have h := evalBern1_elev1 d 0 [c] x (by simp)
      simp only [Nat.zero_add, evalBern1, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h
      exact h
    | cons a as =>
      simp only [toBern1, eval1]
      rw [evalBern1_add]
      have h1 : evalBern1 d (elev1 d [c]) x = (c : ℝ) := by
        have h := evalBern1_elev1 d 0 [c] x (by simp)
        rw [Nat.zero_add] at h
        simpa [evalBern1, evalBernR] using h
      have hd1 : 1 ≤ d := by simp at hp; omega
      have hsub : d = (d - 1) + 1 := by omega
      have h2 : evalBern1 d (0 :: toBern1 (d - 1) (a :: as)) x =
          x * evalBern1 (d - 1) (toBern1 (d - 1) (a :: as)) x := by
        conv_lhs => rw [hsub]
        exact evalBern1_succ_zero (d - 1) _ x
      rw [h1, h2, ih (d - 1) (by simp at hp ⊢; omega)]
      rfl

lemma evalBern2_map_eval1_add (d : ℕ) (p q : P2) (s t : ℝ) :
    evalBernR d ((p2Add p q).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s + evalBernR d (q.map (fun row => eval1 row t)) s := by
  induction p generalizing d q with
  | nil => simp [p2Add, evalBernR]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, evalBernR]
    | cons b q =>
      simp only [p2Add, List.map_cons, evalBernR, eval1_add]
      rw [ih (d - 1) q]; ring

lemma evalBern2_map_eval1_mul_one_sub (d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + 1) (p.map (fun row => eval1 row t)) s =
    (1 - s) * evalBernR d (p.map (fun row => eval1 row t)) s := by
  induction p generalizing d with
  | nil => simp [evalBernR]
  | cons a rest ih =>
    simp only [List.map_cons, evalBernR, Nat.add_sub_cancel]
    cases rest with
    | nil => simp [evalBernR, pow_succ]; ring
    | cons b bs =>
      have hd1 : 1 ≤ d := by simp at hp; omega
      have hsub : d = (d - 1) + 1 := by omega
      have ih' := ih (d - 1) (by simp at hp ⊢; omega)
      rw [← hsub] at ih'
      rw [ih', pow_succ]; ring

lemma evalBern2_map_eval1_step2 (d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + 1) ((step2 p).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s := by
  unfold step2
  rw [evalBern2_map_eval1_add, evalBern2_map_eval1_mul_one_sub d p s t hp]
  simp only [List.map_cons, evalBernR, eval1, zero_mul, zero_add, Nat.add_sub_cancel]
  ring

lemma length_p2Add_le (p q : P2) : (p2Add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [p2Add]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add]
    | cons b q => simp only [p2Add, List.length_cons]; have := ih q; omega

lemma length_step2_le (p : P2) : (step2 p).length ≤ p.length + 1 := by
  unfold step2; have := length_p2Add_le p ([] :: p); simp only [List.length_cons] at this; omega

lemma rowlen_p2Add (dt : ℕ) (p q : P2)
    (hp : ∀ r ∈ p, r.length ≤ dt + 1) (hq : ∀ r ∈ q, r.length ≤ dt + 1) :
    ∀ r ∈ p2Add p q, r.length ≤ dt + 1 := by
  induction p generalizing q with
  | nil => simpa [p2Add] using hq
  | cons a p ih =>
    cases q with
    | nil => simpa [p2Add] using hp
    | cons b q =>
      intro r hr
      simp only [p2Add, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have h1 := length_p1Add_le a b
        have ha := hp a (by simp)
        have hb := hq b (by simp)
        omega
      · exact ih q (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) r hr

lemma rowlen_step2 (dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ step2 p, r.length ≤ dt + 1 := by
  unfold step2
  refine rowlen_p2Add dt p ([] :: p) hp ?_
  intro r hr; simp only [List.mem_cons] at hr
  rcases hr with rfl | hr
  · simp
  · exact hp r hr

lemma rowlen_elev2 (n dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ elev2 n p, r.length ≤ dt + 1 := by
  induction n generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (step2 p) (rowlen_step2 dt p hp)

lemma rowlen_toBern2Outer (ds dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ toBern2Outer ds p, r.length ≤ dt + 1 := by
  induction p generalizing ds with
  | nil => simp [toBern2Outer]
  | cons row rest ih =>
    cases rest with
    | nil =>
      simp only [toBern2Outer]
      exact rowlen_elev2 ds dt [row] hp
    | cons b bs =>
      simp only [toBern2Outer]
      refine rowlen_p2Add dt (elev2 ds [row]) ([] :: toBern2Outer (ds - 1) (b :: bs))
        (rowlen_elev2 ds dt [row] (fun x hx => hp x (by simp_all))) ?_
      intro r hr; simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact ih (ds - 1) (fun x hx => hp x (by simp [hx])) r hr

lemma evalBern2_map_eval1_elev2 (n d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + n) ((elev2 n p).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s := by
  induction n generalizing d p with
  | zero => simp [elev2]
  | succ m ih =>
    simp only [elev2]
    have h1 : d + (m + 1) = (d + 1) + m := by omega
    rw [h1, ih (d + 1) (step2 p) (by have := length_step2_le p; omega)]
    exact evalBern2_map_eval1_step2 d p s t hp

lemma evalBern2_outer_eq (ds : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ ds + 1) :
    evalBernR ds ((toBern2Outer ds p).map (fun row => eval1 row t)) s = eval2 p s t := by
  induction p generalizing ds with
  | nil => simp [toBern2Outer, evalBernR, eval2]
  | cons row rest ih =>
    cases rest with
    | nil =>
      simp only [toBern2Outer, eval2, mul_zero, add_zero]
      have h := evalBern2_map_eval1_elev2 ds 0 [row] s t (by simp)
      simp only [Nat.zero_add, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h
      exact h
    | cons b bs =>
      simp only [toBern2Outer, eval2]
      rw [evalBern2_map_eval1_add]
      have h1 := evalBern2_map_eval1_elev2 ds 0 [row] s t (by simp)
      simp only [Nat.zero_add, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h1
      have hd1 : 1 ≤ ds := by simp at hp; omega
      have hsub : ds = (ds - 1) + 1 := by omega
      have h2 : evalBernR ds (([] :: toBern2Outer (ds - 1) (b :: bs)).map (fun r => eval1 r t)) s =
          s * evalBernR (ds - 1) ((toBern2Outer (ds - 1) (b :: bs)).map (fun r => eval1 r t)) s := by
        conv_lhs => rw [hsub]
        simp [evalBernR, eval1]
      rw [h1, h2, ih (ds - 1) (by simp at hp ⊢; omega)]
      rfl

lemma evalBern2_toBern2 (ds dt : ℕ) (p : P2) (s t : ℝ)
    (hdeg : checkDeg2 ds dt p = true) :
    evalBern2 ds dt (toBern2 ds dt p) s t = eval2 p s t := by
  simp only [checkDeg2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdeg
  unfold evalBern2 toBern2
  rw [List.map_map]
  have hcongr : (toBern2Outer ds p).map ((fun row => evalBern1 dt row t) ∘ toBern1 dt) =
      (toBern2Outer ds p).map (fun row => eval1 row t) := by
    refine List.map_congr_left (fun row hrow => ?_)
    exact evalBern1_toBern1 dt row t (rowlen_toBern2Outer ds dt p hdeg.2 row hrow)
  rw [hcongr]
  exact evalBern2_outer_eq ds p s t hdeg.1

lemma pos_of_evalBernR (d : ℕ) (xs : List ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hlen : xs.length = d + 1) (hpos : ∀ r ∈ xs, 0 < r) :
    0 < evalBernR d xs x := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [evalBernR, pow_zero, mul_one, mul_zero, add_zero]
        exact hpos a (by simp)
      | cons _ _ => simp at hlen
  | succ m ih =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      simp only [evalBernR, Nat.add_sub_cancel]
      have ha : 0 < a := hpos a (by simp)
      have hrest : 0 < evalBernR m rest x :=
        ih rest (by simp at hlen; omega) (fun r hr => hpos r (by simp [hr]))
      have h1mx : 0 ≤ 1 - x := by linarith only [hx1]
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp [ha]
      · have h1 : 0 ≤ a * (1 - x) ^ (m + 1) := by positivity
        have h2 : 0 < x * evalBernR m rest x := mul_pos hx_pos hrest
        linarith only [h1, h2]

lemma pos_of_allPos2 (ds dt : ℕ) (p : P2) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdeg : checkDeg2 ds dt p = true) (hpos : allPos2 ds dt (toBern2 ds dt p) = true) :
    0 < eval2 p s t := by
  rw [← evalBern2_toBern2 ds dt p s t hdeg]
  unfold evalBern2
  simp only [allPos2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpos
  refine pos_of_evalBernR ds _ s hs0 hs1 (by simp [hpos.1]) ?_
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨row, hrow, rfl⟩ := hr
  have hrow_pos := hpos.2 row hrow
  simp only [allPos1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hrow_pos
  unfold evalBern1
  refine pos_of_evalBernR dt _ t ht0 ht1 (by simp [hrow_pos.1]) ?_
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  exact_mod_cast hrow_pos.2 c hc

/-- Lemma A.1 polynomial construction in `(s, t) ∈ [0, 1]^2` for Boxes 1 and 2. -/
def mkA1Poly (aP : P2) : P2 :=
  let s21 : P2 := [[21], [1]]
  let s28 : P2 := [[28], [1]]
  let s7m : P2 := [[7], [-1]]
  let p2S : P2 := [[], [1]]
  let pnumP : P2 := p2Add (p2Scale 7 (p2Mul aP s21)) (p2Scale 24 (p2Mul p2S s28))
  let pdenP : P2 := p2Mul aP (p2Mul s21 s28)
  let dP : P2 := p2Sub [[5920], [192]] (p2Mul [[55], [3]] aP)
  let x4P : P2 := p2Scale 4 (p2Add [[1480], [48]] (p2Scale 2 aP))
  let n1P : P2 := p2Sub (p2Mul s7m (p2Sub (p2Mul pdenP dP) (p2Mul x4P pnumP)))
                        (p2Scale 588 (p2Mul aP pnumP))
  let kP : P2 := p2Sub [[6048]] (p2Mul [[112], [9]] aP)
  p2Sub (p2Scale 1152 (p2Cube n1P))
        (p2Scale 7 (p2Mul s7m (p2Mul pnumP (p2Mul (p2Sq pdenP) (p2Mul (p2Sq dP) (p2Sq kP))))))

def box1A : P2 := [[24, 15], [0, -2]]
def box2A : P2 := [[39, 15], [-2, -2]]

lemma box1_deg : checkDeg2 18 7 (mkA1Poly box1A) = true := by decide
lemma box2_deg : checkDeg2 18 7 (mkA1Poly box2A) = true := by decide
lemma box1_pos : allPos2 18 7 (toBern2 18 7 (mkA1Poly box1A)) = true := by decide
lemma box2_pos : allPos2 18 7 (toBern2 18 7 (mkA1Poly box2A)) = true := by decide

/-- Factored real evaluation of the Lemma A.1 integer polynomial at `(s, ap)`. -/
def evalA1Core (s ap : ℝ) : ℝ :=
  let pnump : ℝ := 7 * ap * (21 + s) + 24 * s * (28 + s)
  let pdenp : ℝ := ap * (21 + s) * (28 + s)
  let dp_ : ℝ := 5920 + 192 * s - (55 + 3 * s) * ap
  let n1p : ℝ := (7 - s) * (pdenp * dp_ - 4 * (1480 + 48 * s + 2 * ap) * pnump) - 588 * ap * pnump
  let kp : ℝ := 6048 - (112 + 9 * s) * ap
  1152 * n1p ^ 3 - 7 * (7 - s) * pnump * pdenp ^ 2 * dp_ ^ 2 * kp ^ 2

lemma eval2_mkA1Poly (aP : P2) (s t : ℝ) :
    eval2 (mkA1Poly aP) s t = evalA1Core s (eval2 aP s t) := by
  unfold mkA1Poly evalA1Core
  simp only [eval2_sub, eval2_scale, eval2_add, eval2_mul, eval2_sq, eval2_cube, eval2, eval1,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- Pure-variable scaling identity connecting `evalA1Core` to `F(v, a)`. -/
lemma lemma_A_1_scale_alg (v N1 Pnum Pden D_ K_ : ℝ) :
    1152 * ((7 * 1176 * 8064) * N1) ^ 3 -
      7 * (7 * (1 - v)) * (1176 * Pnum) * (1176 * Pden) ^ 2 * (8064 * D_) ^ 2 * (6048 * K_) ^ 2 =
    (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) *
      (N1 ^ 3 - (9 / 16) * (1 - v) * Pnum * (Pden * D_) ^ 2 * K_ ^ 2) := by
  ring

/-- 2-box Bernstein positivity of `evalA1Core (7 * v) (96 * a)`. -/
lemma lemma_A_1_F_int_pos (v a : ℝ) (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 9 / (16 + 9 * v)) :
    0 < evalA1Core (7 * v) (96 * a) := by
  let s : ℝ := 7 * v
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith only [hv0]
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith only [hv7]
  have hv_eq : v = s / 7 := by dsimp only [s]; ring
  have ha_trap : a ≤ (27 - 2 * s) / 48 := by
    have hden_pos : 0 < 16 + 9 * v := by linarith only [hv0]
    have hle : 9 / (16 + 9 * v) ≤ (27 - 2 * s) / 48 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 48), hv_eq]
      have hid : (27 - 2 * s) * (16 + 9 * (s / 7)) - 9 * 48 = s * (19 - 18 * s) / 7 := by ring
      have hnn : 0 ≤ s * (19 - 18 * s) / 7 := by nlinarith only [hs0, hs1]
      linarith only [hid, hnn]
    exact ha_hi.trans hle
  have h15_pos : 0 < 15 - 2 * s := by linarith only [hs1]
  let t_full : ℝ := (48 * a - 12) / (15 - 2 * s)
  have htf0 : 0 ≤ t_full := div_nonneg (by linarith only [ha_lo]) (le_of_lt h15_pos)
  have htf1 : t_full ≤ 1 := by
    dsimp only [t_full]; rw [div_le_one h15_pos]; linarith only [ha_trap]
  have ha_from_tf : 96 * a = 24 + 2 * t_full * (15 - 2 * s) := by
    dsimp only [t_full]; field_simp [h15_pos.ne']; ring
  rcases le_or_gt t_full (1 / 2) with hle | hgt
  · let t : ℝ := 2 * t_full
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [htf0]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hle]
    have hpos := pos_of_allPos2 18 7 (mkA1Poly box1A) s t hs0 hs1 ht0 ht1 box1_deg box1_pos
    have hap_eq : eval2 box1A s t = 96 * a := by
      simp only [box1A, eval2, eval1, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, mul_zero,
        add_zero, zero_add]
      dsimp only [t]; linarith only [ha_from_tf]
    rw [eval2_mkA1Poly, hap_eq] at hpos
    exact hpos
  · let t : ℝ := 2 * t_full - 1
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hgt]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [htf1]
    have hpos := pos_of_allPos2 18 7 (mkA1Poly box2A) s t hs0 hs1 ht0 ht1 box2_deg box2_pos
    have hap_eq : eval2 box2A s t = 96 * a := by
      simp only [box2A, eval2, eval1, Int.cast_ofNat, Int.cast_neg, mul_zero, add_zero]
      dsimp only [t]; linarith only [ha_from_tf]
    rw [eval2_mkA1Poly, hap_eq] at hpos
    exact hpos

/-- Exact positivity of `F(v, a)` on `0 ≤ v ≤ 1/7`, `1/4 ≤ a ≤ 9 / (16 + 9v)` via 2-box Bernstein certificate! -/
lemma lemma_A_1_F_pos (v a : ℝ) (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 9 / (16 + 9 * v)) :
    let Q : ℝ := (3 + v) / 4
    let X : ℝ := 185 / 252 + v / 6 + 2 * a / 21
    let P : ℝ := 1 / (4 + v) + v / (4 * a * (3 + v))
    let d0 : ℝ := (X - Q * a) / P
    let κ : ℝ := 16 / 9 + v
    0 < ((1 - v) * (d0 - X) - a) ^ 3 - (9 / 16) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 := by
  intro Q X P d0 κ
  have hFint_pos : 0 < evalA1Core (7 * v) (96 * a) := lemma_A_1_F_int_pos v a hv0 hv7 ha_lo ha_hi
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  let s : ℝ := 7 * v
  let ap : ℝ := 96 * a
  have hv_eq : v = s / 7 := by dsimp only [s]; ring
  let Pnum : ℝ := 4 * a * (3 + v) + v * (4 + v)
  let Pden : ℝ := 4 * a * (3 + v) * (4 + v)
  let D_ : ℝ := X - Q * a
  let N1 : ℝ := (1 - v) * (Pden * D_ - X * Pnum) - a * Pnum
  let K_ : ℝ := 1 - κ * a
  have hPnum_pos : 0 < Pnum := by dsimp only [Pnum]; positivity
  have hPden_pos : 0 < Pden := by dsimp only [Pden]; positivity
  have hP_eq : P = Pnum / Pden := by
    dsimp only [P, Pnum, Pden]; field_simp [ha_pos.ne', h3v_pos.ne', h4v_pos.ne']
  have hscale :
      evalA1Core s ap =
      (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) * Pnum ^ 3 *
        (((1 - v) * (d0 - X) - a) ^ 3 - (9 / 16) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2) := by
    have hd0_eq : d0 = Pden * D_ / Pnum := by
      dsimp only [d0, D_]; rw [hP_eq]; field_simp [hPnum_pos.ne', hPden_pos.ne']
    have hN1_eq : (1 - v) * (d0 - X) - a = N1 / Pnum := by
      rw [hd0_eq]; dsimp only [N1]; field_simp [hPnum_pos.ne']
    rw [hN1_eq, hd0_eq]
    have hclear : Pnum ^ 3 * ((N1 / Pnum) ^ 3 - (9 / 16) * (1 - v) * (Pden * D_ / Pnum) ^ 2 * K_ ^ 2) =
        N1 ^ 3 - (9 / 16) * (1 - v) * Pnum * (Pden * D_) ^ 2 * K_ ^ 2 := by
      field_simp [hPnum_pos.ne']
    have hK_eq : 1 - κ * a = K_ := rfl
    rw [hK_eq, mul_assoc (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ), hclear]
    unfold evalA1Core
    dsimp only
    have h7s : 7 - s = 7 * (1 - v) := by rw [hv_eq]; ring
    have h1 : 7 * ap * (21 + s) + 24 * s * (28 + s) = 1176 * Pnum := by dsimp only [Pnum, ap]; rw [hv_eq]; ring
    have h2 : ap * (21 + s) * (28 + s) = 1176 * Pden := by dsimp only [Pden, ap]; rw [hv_eq]; ring
    have h3 : 5920 + 192 * s - (55 + 3 * s) * ap = 8064 * D_ := by dsimp only [D_, X, Q, ap]; rw [hv_eq]; ring
    have hx4 : 4 * (1480 + 48 * s + 2 * ap) = 8064 * X := by dsimp only [X, ap]; rw [hv_eq]; ring
    have h588 : 588 * ap = 7 * 8064 * a := by dsimp only [ap]; ring
    have h4 : (7 - s) * (ap * (21 + s) * (28 + s) * (5920 + 192 * s - (55 + 3 * s) * ap) -
        4 * (1480 + 48 * s + 2 * ap) * (7 * ap * (21 + s) + 24 * s * (28 + s))) -
        588 * ap * (7 * ap * (21 + s) + 24 * s * (28 + s)) = (7 * 1176 * 8064) * N1 := by
      rw [h7s, h1, h2, h3, hx4, h588]; dsimp only [N1]; ring
    have h5 : 6048 - (112 + 9 * s) * ap = 6048 * K_ := by dsimp only [K_, κ, ap]; rw [hv_eq]; ring
    rw [h4, h7s, h1, h2, h3, h5]
    exact lemma_A_1_scale_alg v N1 Pnum Pden D_ K_
  have hfac_pos : 0 < (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) * Pnum ^ 3 := by positivity
  exact pos_of_mul_pos_right (hscale ▸ hFint_pos) (le_of_lt hfac_pos)

/-- Helper 1 for Lemma A.1: rule out `a ≤ H0 = (1 - v) / (3 + v)`. -/
lemma lemma_A_1_a_gt_H0 (v T a dp d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7) (hT_lo : 4 + v ≤ T)
    (hd_pos : 0 < d) (hw_ge : 2 / 5 ≤ dp / d) (hQT_le_dp : (T - 1) / (T - v) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    (1 - v) / (3 + v) < a := by
  let S : ℝ := 4 + v
  let H0 : ℝ := (1 - v) / (3 + v)
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  have hS_pos : 0 < S := h4v_pos
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hH0_pos : 0 < H0 := div_pos h1mv_pos h3v_pos
  have hS1 : S - 1 = 3 + v := by dsimp only [S]; ring
  have hSv : S - v = 4 := by dsimp only [S]; ring
  have hSm1 : 0 < S - 1 := by rw [hS1]; exact h3v_pos
  have hSmv : 0 < S - v := by rw [hSv]; norm_num
  by_contra hle; push Not at hle
  have hH0_fl : (1 - v) / (T - 1) ≤ H0 := by
    dsimp only [H0]; exact div_le_div_of_nonneg_left (le_of_lt h1mv_pos) h3v_pos (by linarith only [hT_lo])
  have hub := hUB H0 hle hH0_fl
  have hQT_H0 : ((T - 1) / (T - v)) * H0 ≤ dp * H0 := mul_le_mul_of_nonneg_right hQT_le_dp (le_of_lt hH0_pos)
  have hPT_le_PS : 1 / T + v / (H0 * (T - 1) * (T - v)) ≤ 1 / S + v / (H0 * (S - 1) * (S - v)) := by
    have h1 : 1 / T ≤ 1 / S := one_div_le_one_div_of_le hS_pos hT_lo
    have h2 : v / (H0 * (T - 1) * (T - v)) ≤ v / (H0 * (S - 1) * (S - v)) := by
      refine div_le_div_of_nonneg_left hv0 (by positivity) ?_
      have hTm1 : 0 < T - 1 := by linarith only [hT_lo, hv0]
      have ha : H0 * (S - 1) ≤ H0 * (T - 1) := mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hH0_pos)
      exact mul_le_mul ha (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hSmv) (by positivity)
    linarith only [h1, h2]
  have h1mH0 : 0 < 1 - H0 := by
    dsimp only [H0]; rw [sub_pos, div_lt_one h3v_pos]; linarith only [hv0]
  have hdp_d : dp * (1 - H0) ≤ (1 / S + v / (H0 * (S - 1) * (S - v))) * d := by
    have h1 : (1 / T + v / (H0 * (T - 1) * (T - v))) * d ≤
        (1 / S + v / (H0 * (S - 1) * (S - v))) * d := mul_le_mul_of_nonneg_right hPT_le_PS (le_of_lt hd_pos)
    linarith only [hub, hQT_H0, h1]
  have hdiv : (2 / 5 : ℝ) * (1 - H0) ≤ 1 / S + v / (H0 * (S - 1) * (S - v)) := by
    have h1 : (2 / 5 : ℝ) * d ≤ dp := (le_div_iff₀ hd_pos).mp hw_ge
    have h2 : (2 / 5 : ℝ) * (1 - H0) * d ≤ dp * (1 - H0) := by nlinarith only [h1, h1mH0]
    nlinarith only [h2, hdp_d, hd_pos]
  have hpoly : 4 ≤ 4 * v + 79 * v ^ 2 + 21 * v ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt (by positivity : (0 : ℝ) < 20 * (1 - v) * (3 + v) * (4 + v)))
    have hL : 20 * (1 - v) * (3 + v) * (4 + v) * ((2 / 5 : ℝ) * (1 - H0)) =
        16 * (1 - v) * (1 + v) * (4 + v) := by
      dsimp only [H0]; field_simp [h3v_pos.ne']; ring
    have hR : 20 * (1 - v) * (3 + v) * (4 + v) * (1 / S + v / (H0 * (S - 1) * (S - v))) =
        20 * (1 - v) * (3 + v) + 5 * v * (3 + v) * (4 + v) := by
      rw [hS1, hSv]; dsimp only [S, H0]; field_simp [h1mv_pos.ne', h3v_pos.ne', h4v_pos.ne']; ring
    rw [hL, hR] at hmul
    linarith only [hmul]
  have hbad : 4 * v + 79 * v ^ 2 + 21 * v ^ 3 < 4 := by
    have hv2 : v ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith only [hv0, hv7]
    have hv3 : v ^ 3 ≤ (1 / 7 : ℝ) ^ 3 := by nlinarith only [hv0, hv7, hv2]
    linarith only [hv7, hv2, hv3]
  linarith only [hpoly, hbad]

/-- Helper 2 for Lemma A.1: reduce lower and upper bounds from `T ∈ [4 + v, 5]` to `S = 4 + v`. -/
lemma lemma_A_1_reduce_T (v T a dp dm d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7) (hT_lo : 4 + v ≤ T) (hT_hi : T ≤ 5)
    (ha_gt_H0 : (1 - v) / (3 + v) < a) (ha_ge_quarter : 1 / 4 ≤ a) (ha_le_916 : a ≤ 9 / 16)
    (hd_eq : d = dp + dm) (hd_pos : 0 < d) (hdm_nn : 0 ≤ dm)
    (hLB : (T - 1) / (T - v) + (16 / 9 + v) * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    let S : ℝ := 4 + v
    let κ : ℝ := 16 / 9 + v
    ((S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) ≤ dp) ∧
    (dp ≤ (1 / S + v / (a * (S - 1) * (S - v))) * d + ((S - 1) / (S - v)) * a) := by
  intro S κ
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have hS_pos : 0 < S := by dsimp only [S]; linarith only [hv0]
  have hSm1 : 0 < S - 1 := by dsimp only [S]; linarith only [hv0]
  have hSmv : 0 < S - v := by dsimp only [S]; norm_num
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hTmv_pos : 0 < T - v := by linarith only [hT_lo, hv0]
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have ha_pos : 0 < a := by linarith only [ha_ge_quarter]
  have hQT_le_dp : (T - 1) / (T - v) ≤ dp := by
    have : 0 ≤ κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) := by positivity
    dsimp only [κ] at this; linarith only [hLB, this]
  have hQT_le_78 : (T - 1) / (T - v) ≤ 7 / 8 := by
    rw [div_le_div_iff₀ hTmv_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hT_hi, hv7]
  have hz_sq : (a - 7 * v / 8) ^ 2 ≤ (a - v * ((T - 1) / (T - v))) ^ 2 := by
    have h1 : 0 ≤ a - 7 * v / 8 := by linarith only [ha_ge_quarter, hv7]
    have h2 : a - 7 * v / 8 ≤ a - v * ((T - 1) / (T - v)) := by nlinarith only [hv0, hQT_le_78]
    nlinarith only [h1, h2]
  constructor
  · have h1 : (T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) ≤ dp := by
      have : κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) ≤
          κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq (le_of_lt hκ_pos)) (by positivity)
      dsimp only [κ] at this ⊢; linarith only [hLB, this]
    have hmono : (S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) ≤
        (T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) := by
      have hdiff : ((T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1))) -
          ((S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1))) =
          (T - S) * ((1 - v) / ((T - v) * (S - v)) -
            κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1))) := by
        field_simp [hTmv_pos.ne', hSmv.ne', hT_pos.ne', hTm1_pos.ne', hS_pos.ne', hSm1.ne']; ring
      have hbr_nn : 0 ≤ (1 - v) / ((T - v) * (S - v)) -
          κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1)) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        have hLHS_ub : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) ≤ 729 / 128 := by
          have hκ2 : κ ≤ 2 := by dsimp only [κ]; linarith only [hv7]
          have hz_le : a - 7 * v / 8 ≤ 9 / 16 := by linarith only [ha_le_916, hv0]
          have hz_nn : 0 ≤ a - 7 * v / 8 := by linarith only [ha_ge_quarter, hv7]
          have hz2 : (a - 7 * v / 8) ^ 2 ≤ 81 / 256 := by nlinarith only [hz_nn, hz_le]
          have hTS : T + S - 1 ≤ 9 := by dsimp only [S]; linarith only [hT_hi, hv7]
          have hTS_nn : 0 ≤ T + S - 1 := by dsimp only [S]; linarith only [hT_lo, hv0]
          have hkz2 : κ * (a - 7 * v / 8) ^ 2 ≤ 81 / 128 := by nlinarith only [hκ_pos, hκ2, hz2, sq_nonneg (a - 7 * v / 8)]
          nlinarith only [hkz2, hTS, hTS_nn]
        have hRHS_lb : (54 / 7 : ℝ) ≤ (1 - v) * (T - 1) * (S - 1) := by
          have h1 : (6 / 7 : ℝ) ≤ 1 - v := by linarith only [hv7]
          have h2 : (3 : ℝ) ≤ T - 1 := by linarith only [hT_lo, hv0]
          have h3 : (3 : ℝ) ≤ S - 1 := by dsimp only [S]; linarith only [hv0]
          have h12 : (18 / 7 : ℝ) ≤ (1 - v) * (T - 1) := by nlinarith only [h1, h2]
          nlinarith only [h12, h3]
        have hTv : (T - v) * (S - v) ≤ T * S := by nlinarith only [hv0, hT_pos, hS_pos, hTmv_pos, hSmv]
        have hTS_pos : 0 < T * S := mul_pos hT_pos hS_pos
        have hprod1 : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) * ((T - v) * (S - v)) ≤ (729 / 128 : ℝ) * (T * S) := by
          have h0 : 0 ≤ (T - v) * (S - v) := by positivity
          have h1 : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) * ((T - v) * (S - v)) ≤
              (729 / 128 : ℝ) * ((T - v) * (S - v)) := mul_le_mul_of_nonneg_right hLHS_ub h0
          nlinarith only [h1, hTv]
        have hprod2 : (54 / 7 : ℝ) * (T * S) ≤ (1 - v) * (T * (T - 1) * S * (S - 1)) := by
          have : (1 - v) * (T * (T - 1) * S * (S - 1)) = ((1 - v) * (T - 1) * (S - 1)) * (T * S) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hRHS_lb (le_of_lt hTS_pos)
        nlinarith only [hprod1, hprod2, hTS_pos]
      have hTS_nn : 0 ≤ T - S := by dsimp only [S]; linarith only [hT_lo]
      have hprod_nn : 0 ≤ (T - S) * ((1 - v) / ((T - v) * (S - v)) -
          κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1))) :=
        mul_nonneg hTS_nn hbr_nn
      linarith only [hdiff, hprod_nn]
    linarith only [hmono, h1]
  · have ha_fl : (1 - v) / (T - 1) ≤ a := by
      have : (1 - v) / (T - 1) ≤ (1 - v) / (3 + v) :=
        div_le_div_of_nonneg_left (le_of_lt h1mv_pos) h3v_pos (by linarith only [hT_lo])
      linarith only [this, ha_gt_H0]
    have hub := hUB a le_rfl ha_fl
    have hv_le : v / (a * (T - 1) * (T - v)) ≤ v / (a * (S - 1) * (S - v)) := by
      refine div_le_div_of_nonneg_left hv0 (by positivity) ?_
      have ha : a * (S - 1) ≤ a * (T - 1) := mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt ha_pos)
      exact mul_le_mul ha (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hSmv) (by positivity)
    have hmain_le : (1 / T) * d + ((T - 1) / (T - v)) * a ≤ (1 / S) * d + ((S - 1) / (S - v)) * a := by
      have hdiff : ((1 / S) * d + ((S - 1) / (S - v)) * a) - ((1 / T) * d + ((T - 1) / (T - v)) * a) =
          (T - S) * (d / (S * T) - (1 - v) * a / ((T - v) * (S - v))) := by
        field_simp [hS_pos.ne', hT_pos.ne', hTmv_pos.ne', hSmv.ne']; ring
      have hbr_nn : 0 ≤ d / (S * T) - (1 - v) * a / ((T - v) * (S - v)) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        have hd_ge34 : (3 / 4 : ℝ) ≤ d := by
          have h1 : (3 / 4 : ℝ) ≤ (T - 1) / (T - v) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hTmv_pos]; linarith only [hT_lo, hv0]
          have h2 : dp ≤ d := by linarith only [hd_eq, hdm_nn]
          linarith only [h1, hQT_le_dp, h2]
        have hTv : (27 / 28 : ℝ) * T ≤ T - v := by linarith only [hT_lo, hv7]
        have hSv : (28 / 29 : ℝ) * S ≤ S - v := by dsimp only [S]; linarith only [hv7]
        have hprod_den : (27 / 29 : ℝ) * (S * T) ≤ (T - v) * (S - v) := by
          have h1 : (27 / 28 : ℝ) * T * ((28 / 29 : ℝ) * S) ≤ (T - v) * (S - v) :=
            mul_le_mul hTv hSv (by positivity) (le_of_lt hTmv_pos)
          linarith only [h1]
        have h1mva : (1 - v) * a ≤ 9 / 16 := by nlinarith only [ha_le_916, ha_pos, hv0]
        have hST_pos : 0 < S * T := mul_pos hS_pos hT_pos
        have hA : (1 - v) * a * (S * T) ≤ (9 / 16 : ℝ) * (S * T) :=
          mul_le_mul_of_nonneg_right h1mva (le_of_lt hST_pos)
        have hB : (81 / 116 : ℝ) * (S * T) ≤ d * ((T - v) * (S - v)) := by
          have h1 : (3 / 4 : ℝ) * ((27 / 29 : ℝ) * (S * T)) ≤ d * ((T - v) * (S - v)) :=
            mul_le_mul hd_ge34 hprod_den (by positivity) (le_of_lt hd_pos)
          linarith only [h1]
        nlinarith only [hA, hB, hST_pos]
      have hTS_nn : 0 ≤ T - S := by dsimp only [S]; linarith only [hT_lo]
      have : 0 ≤ (T - S) * (d / (S * T) - (1 - v) * a / ((T - v) * (S - v))) := mul_nonneg hTS_nn hbr_nn
      linarith only [hdiff, this]
    have hvd : (v / (a * (T - 1) * (T - v))) * d ≤ (v / (a * (S - 1) * (S - v))) * d :=
      mul_le_mul_of_nonneg_right hv_le (le_of_lt hd_pos)
    linarith only [hub, hmain_le, hvd]

/-- Helper 3 for Lemma A.1: cubic monotonicity `(A0 + c*Δ)^3 * d0^2 ≥ A0^3 * (d0 + Δ)^2`. -/
lemma lemma_A_1_cubic_mono (A0 c d0 Δ : ℝ)
    (hA0 : 0 < A0) (hd0 : 0 < d0) (hΔ : 0 ≤ Δ) (hc : 0 < c) (hlt : A0 < c * d0) :
    A0 ^ 3 * (d0 + Δ) ^ 2 ≤ (A0 + c * Δ) ^ 3 * d0 ^ 2 := by
  have hid : (A0 + c * Δ) ^ 3 * d0 ^ 2 - A0 ^ 3 * (d0 + Δ) ^ 2 =
      Δ * (A0 ^ 2 * d0 * (3 * c * d0 - 2 * A0) + A0 * (3 * (c * d0) ^ 2 - A0 ^ 2) * Δ +
        c ^ 3 * d0 ^ 2 * Δ ^ 2) := by ring
  have h1 : 0 < 3 * c * d0 - 2 * A0 := by linarith only [hA0, hlt]
  have h2 : 0 < 3 * (c * d0) ^ 2 - A0 ^ 2 := by nlinarith only [hA0, hlt]
  have hbr_nn : 0 ≤ A0 ^ 2 * d0 * (3 * c * d0 - 2 * A0) + A0 * (3 * (c * d0) ^ 2 - A0 ^ 2) * Δ +
      c ^ 3 * d0 ^ 2 * Δ ^ 2 := by positivity
  have hprod_nn := mul_nonneg hΔ hbr_nn
  linarith only [hid, hprod_nn]

/-- Lemma A.1 (Fan-Chen, cubed form without `Real.rpow`!):
compares second-moment exchange bounds with cubed Hölder inequality `(3.15)`. -/
lemma lemma_A_1 (v T a dp dm d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (hT_lo : 4 + v ≤ T) (hT_hi : T ≤ 5)
    (_ha0 : 0 ≤ a) (ha_ub : a ≤ 1 / (16 / 9 + v))
    (hd_eq : d = dp + dm) (hd_pos : 0 < d) (_hdp_nn : 0 ≤ dp) (hdm_nn : 0 ≤ dm)
    (hw_ge : 2 / 5 ≤ dp / d)
    (hLB : (T - 1) / (T - v) + (16 / 9 + v) * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    (9 / 16) * (1 - v) * d ^ 2 * (1 - (16 / 9 + v) * a) ^ 2 < ((1 - v) * dm - a) ^ 3 := by
  let S : ℝ := 4 + v
  let κ : ℝ := 16 / 9 + v
  let Q : ℝ := (3 + v) / 4
  let P : ℝ := 1 / (4 + v) + v / (4 * a * (3 + v))
  let X : ℝ := 185 / 252 + v / 6 + 2 * a / 21
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have hQT_le_dp : (T - 1) / (T - v) ≤ dp := by
    have : 0 ≤ κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) := by positivity
    dsimp only [κ] at this; linarith only [hLB, this]
  have ha_gt_H0 : (1 - v) / (3 + v) < a :=
    lemma_A_1_a_gt_H0 v T a dp d hv0 hv7 hT_lo hd_pos hw_ge hQT_le_dp hUB
  have ha_ge_quarter : 1 / 4 ≤ a := by
    have h1 : (1 / 4 : ℝ) ≤ (1 - v) / (3 + v) := by
      rw [le_div_iff₀ h3v_pos]; linarith only [hv7]
    linarith only [h1, ha_gt_H0]
  have ha_pos : 0 < a := by linarith only [ha_ge_quarter]
  have ha_le_916 : a ≤ 9 / 16 := by
    have : 1 / κ ≤ 9 / 16 := by
      rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 16)]; dsimp only [κ]; linarith only [hv0]
    exact ha_ub.trans this
  obtain ⟨hLB_S, hUB_S⟩ := lemma_A_1_reduce_T v T a dp dm d hv0 hv7 hT_lo hT_hi
    ha_gt_H0 ha_ge_quarter ha_le_916 hd_eq hd_pos hdm_nn hLB hUB
  have hS1 : S - 1 = 3 + v := by dsimp only [S]; ring
  have hSv : S - v = 4 := by dsimp only [S]; ring
  have hQ_eq : (S - 1) / (S - v) = Q := by rw [hS1, hSv]
  have hP_eq : 1 / S + v / (a * (S - 1) * (S - v)) = P := by
    rw [hS1, hSv]; dsimp only [S, P]; congr 1; field_simp [ha_pos.ne', h3v_pos.ne']
  have hdp_ge_X : X ≤ dp := by
    have hkap_div : (1 / 7 : ℝ) ≤ κ / (S * (S - 1)) := by
      rw [hS1]; dsimp only [κ, S]
      have hden : 0 < (4 + v) * (3 + v) := mul_pos h4v_pos h3v_pos
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hden]
      have : v ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith only [hv0, hv7]
      linarith only [this]
    have hz_lin : 2 * (a - 7 * v / 8) / 3 - 1 / 9 ≤ (a - 7 * v / 8) ^ 2 := by
      nlinarith only [sq_nonneg (a - 7 * v / 8 - 1 / 3)]
    have h1a : (1 / 7 : ℝ) * (2 * (a - 7 * v / 8) / 3 - 1 / 9) ≤ (1 / 7 : ℝ) * (a - 7 * v / 8) ^ 2 :=
      mul_le_mul_of_nonneg_left hz_lin (by norm_num)
    have h1b : (1 / 7 : ℝ) * (a - 7 * v / 8) ^ 2 ≤ (κ / (S * (S - 1))) * (a - 7 * v / 8) ^ 2 :=
      mul_le_mul_of_nonneg_right hkap_div (sq_nonneg _)
    have h1 := h1a.trans h1b
    have h2 : Q + (1 / 7 : ℝ) * (2 * (a - 7 * v / 8) / 3 - 1 / 9) = X := by dsimp only [Q, X]; ring
    rw [hQ_eq] at hLB_S
    have h3 : (κ / (S * (S - 1))) * (a - 7 * v / 8) ^ 2 = κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) := by ring
    linarith only [hLB_S, h1, h2, h3]
  have hdp_le_PQ : dp ≤ P * d + Q * a := by rwa [hQ_eq, hP_eq] at hUB_S
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hP_lt1 : P < 1 := by
    have h1 : 1 / (4 + v) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h4v_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hv0]
    have h2 : v / (4 * a * (3 + v)) ≤ 1 / 21 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 21)]
      have : (3 : ℝ) ≤ 4 * a * (3 + v) := by nlinarith only [ha_ge_quarter, hv0]
      nlinarith only [hv7, this]
    dsimp only [P]; linarith only [h1, h2]
  have hX_gt_Qa : Q * a < X := by
    dsimp only [Q, X]; nlinarith only [ha_le_916, ha_pos, hv0, hv7]
  let d0 : ℝ := (X - Q * a) / P
  have hd0_pos : 0 < d0 := div_pos (by linarith only [hX_gt_Qa]) hP_pos
  have hd_ge_d0 : d0 ≤ d := by
    dsimp only [d0]; rw [div_le_iff₀ hP_pos]; linarith only [hdp_ge_X, hdp_le_PQ]
  have hF_pos := lemma_A_1_F_pos v a hv0 hv7 ha_ge_quarter (by
    have : 1 / (16 / 9 + v) = 9 / (16 + 9 * v) := by
      have h1 : 16 + 9 * v ≠ 0 := by linarith only [hv0]
      have h2 : 16 / 9 + v ≠ 0 := hκ_pos.ne'
      field_simp [h2, h1]
    linarith only [ha_ub, this])
  let A0 : ℝ := (1 - v) * (d0 - X) - a
  let c : ℝ := (1 - v) * (1 - P)
  let Δ : ℝ := d - d0
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hd_ge_d0]
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith only [h1mv_pos, hP_lt1]
  have hA0_pos : 0 < A0 := by
    have hcube : 0 < A0 ^ 3 := by
      have hrhs : 0 ≤ (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 := by positivity
      dsimp only [A0, d0, Q, X, P, κ] at hF_pos hrhs ⊢
      linarith only [hF_pos, hrhs]
    by_contra hle; push Not at hle
    have : A0 ^ 3 ≤ 0 := by nlinarith only [hle, sq_nonneg A0]
    linarith only [hcube, this]
  have hc_d0_gt_A0 : A0 < c * d0 := by
    have hid : c * d0 - A0 = ((1 - v) * Q + 1) * a := by
      have hPd0 : P * d0 = X - Q * a := mul_div_cancel₀ _ hP_pos.ne'
      dsimp only [c, A0]; linear_combination -(1 - v) * hPd0
    have hQ_pos : 0 < Q := by dsimp only [Q]; linarith only [hv0]
    have : 0 < ((1 - v) * Q + 1) * a := by positivity
    linarith only [hid, this]
  have hmono_cube : A0 ^ 3 * d ^ 2 ≤ (A0 + c * Δ) ^ 3 * d0 ^ 2 := by
    have hd_rew : d = d0 + Δ := by dsimp only [Δ]; ring
    rw [hd_rew]
    exact lemma_A_1_cubic_mono A0 c d0 Δ hA0_pos hd0_pos hΔ_nn hc_pos hc_d0_gt_A0
  have hdm_lb : A0 + c * Δ ≤ (1 - v) * dm - a := by
    have hdm_ge : (1 - P) * d - Q * a ≤ dm := by linarith only [hd_eq, hdp_le_PQ]
    have hPd0 : P * d0 = X - Q * a := mul_div_cancel₀ _ hP_pos.ne'
    have hrew : A0 + c * Δ = (1 - v) * ((1 - P) * d - Q * a) - a := by
      dsimp only [A0, c, Δ]; linear_combination (1 - v) * hPd0
    rw [hrew]; nlinarith only [h1mv_pos, hdm_ge]
  have hA0_cΔ_nn : 0 ≤ A0 + c * Δ := by nlinarith only [hA0_pos, hc_pos, hΔ_nn]
  have hcube_le : (A0 + c * Δ) ^ 3 ≤ ((1 - v) * dm - a) ^ 3 :=
    pow_le_pow_left₀ hA0_cΔ_nn hdm_lb 3
  have hF_scaled : (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 * d ^ 2 < A0 ^ 3 * d ^ 2 := by
    have h1 : (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 < A0 ^ 3 := by
      dsimp only [A0, d0, Q, X, P, κ] at hF_pos ⊢; linarith only [hF_pos]
    exact mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hd_pos)
  have hstep : (9 / 16 : ℝ) * (1 - v) * d ^ 2 * (1 - κ * a) ^ 2 * d0 ^ 2 <
      ((1 - v) * dm - a) ^ 3 * d0 ^ 2 := by
    have hcomm : (9 / 16 : ℝ) * (1 - v) * d ^ 2 * (1 - κ * a) ^ 2 * d0 ^ 2 =
        (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 * d ^ 2 := by ring
    have h2 : (A0 + c * Δ) ^ 3 * d0 ^ 2 ≤ ((1 - v) * dm - a) ^ 3 * d0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcube_le (sq_nonneg d0)
    linarith only [hcomm, hF_scaled, hmono_cube, h2]
  exact lt_of_mul_lt_mul_right hstep (sq_nonneg d0)

/-- Double-counting lower bound `(2.1)` combined with `prop_3_3_count`:
if `W : NormWeights N k` has `2 ≤ k`, `3 * k + 2 ≤ N`, and `μ ≤ t * (k / N)` with `t < 1`, then
`W.bhat ≥ 2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v))` (and `≥ (1 - t) * (3 + v) * (2 + v)`). -/
lemma bhat_lb_of_prop_3_3 {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN : 3 * k + 2 ≤ N)
    (t : ℝ) (hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ))) :
    let T : ℝ := (N : ℝ) / (k : ℝ)
    let v : ℝ := 1 / (k : ℝ)
    2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) ≤ W.bhat := by
  intro T v
  have hk : 1 ≤ k := by omega
  have hkN : k < N := by omega
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let B1 := (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P1 := (kSets N k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdeg_B1 : ∀ S ∈ B1,
      ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ) ≤
      ((P0.filter (fun T' => Disjoint S T')).card : ℝ) := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS'.1).2
    have hcompl_card : (Sᶜ : Finset (Fin N)).card = N - k := by
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    let e : Fin (N - k) ≃ {i : Fin N // i ∈ (Sᶜ : Finset (Fin N))} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    let y : Fin (N - k) → ℝ := fun j => W.x (e j).1
    have hy_sum : 0 ≤ ∑ j : Fin (N - k), y j := by
      have h1 : ∑ j : Fin (N - k), y j = ∑ i ∈ (Sᶜ : Finset (Fin N)), W.x i := by
        rw [← Finset.sum_coe_sort (Sᶜ : Finset (Fin N)) W.x]
        exact Equiv.sum_comp e (fun z : {i : Fin N // i ∈ (Sᶜ : Finset (Fin N))} => W.x z.1)
      have h2 := Finset.sum_add_sum_compl S W.x
      rw [W.hsum] at h2
      have hneg := hS'.2.2; unfold ssum at hneg
      linarith
    have hcnt := prop_3_3_count hk2 (by omega : 2 * k < N - k) y hy_sum
    have hinj : (nonnegSets y k).card ≤ (P0.filter (fun T' => Disjoint S T')).card := by
      refine Finset.card_le_card_of_injOn (fun R => R.image (fun j => (e j).1)) ?_ ?_
      · intro R hR
        rw [Finset.mem_coe, nonnegSets, Finset.mem_filter, kSets, Finset.mem_powersetCard] at hR
        rw [Finset.mem_coe, Finset.mem_filter]
        have he_inj : Function.Injective (fun j : Fin (N - k) => (e j).1) :=
          Subtype.val_injective.comp e.injective
        have hcard : (R.image (fun j => (e j).1)).card = k := by
          rw [Finset.card_image_of_injective R he_inj, hR.1.2]
        have hmem_k : R.image (fun j => (e j).1) ∈ kSets N k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
        have hdisj : Disjoint S (R.image (fun j => (e j).1)) := by
          rw [Finset.disjoint_right]
          intro a ha; rw [Finset.mem_image] at ha; obtain ⟨j, _, rfl⟩ := ha
          exact Finset.mem_compl.mp (e j).2
        have hi0_not : i0 ∉ R.image (fun j => (e j).1) :=
          Finset.disjoint_left.mp hdisj hS'.2.1
        have hss : ssum W.x (R.image (fun j => (e j).1)) = ssum y R := by
          unfold ssum; rw [Finset.sum_image (fun a _ b _ hab => he_inj hab)]
        have hpos : 0 < ssum W.x (R.image (fun j => (e j).1)) := by
          have hne := W.hnonzero _ hmem_k
          have hnn : 0 ≤ ssum W.x (R.image (fun j => (e j).1)) := hss ▸ hR.2
          exact lt_of_le_of_ne hnn hne.symm
        exact ⟨Finset.mem_filter.mpr ⟨hmem_k, hi0_not, hpos⟩, hdisj⟩
      · intro R₁ _ R₂ _ heq
        have he_inj : Function.Injective (fun j : Fin (N - k) => (e j).1) :=
          Subtype.val_injective.comp e.injective
        exact Finset.image_injective he_inj heq
    have hid_c : ((k : ℝ) / (2 * (((N - k : ℕ) : ℝ) - 1))) * ((N - k).choose k : ℝ) =
        ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ) := by
      have hnat : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
        have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
        have h1 : N - k - 1 + 1 = N - k := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      have hr : ((N : ℝ) - (k : ℝ)) * ((N - k - 1).choose (k - 1) : ℝ) = (k : ℝ) * ((N - k).choose k : ℝ) := by
        have hc : ((N - k : ℕ) : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) = (k : ℝ) * ((N - k).choose k : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub (le_of_lt hkN)] at hc
      rw [Nat.cast_sub (le_of_lt hkN)]
      have hNk1_ne : (N : ℝ) - (k : ℝ) - 1 ≠ 0 := by
        have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
        linarith
      field_simp [hNk1_ne]; linear_combination -hr
    rw [← hid_c]
    exact hcnt.trans (by exact_mod_cast hinj)
  have hdeg_P0 : ∀ T' ∈ P0, (B1.filter (fun S => Disjoint S T')).card ≤ (N - k - 1).choose (k - 1) := by
    intro T' hT'
    have hT'' := Finset.mem_filter.mp hT'
    have hTc : T'.card = k := (Finset.mem_powersetCard.mp hT''.1).2
    have hcard_c : (((insert i0 T')ᶜ : Finset (Fin N)).powersetCard (k - 1)).card = (N - k - 1).choose (k - 1) := by
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        Finset.card_insert_of_notMem hT''.2.1, hTc]; rfl
    rw [← hcard_c]
    refine Finset.card_le_card_of_injOn (fun S => S.erase i0) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      have hS' := Finset.mem_filter.mp hS.1
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun a ha => ?_, by rw [Finset.card_erase_of_mem hS'.2.1, (Finset.mem_powersetCard.mp hS'.1).2]⟩
      rw [Finset.mem_compl, Finset.mem_insert]; push Not
      exact ⟨(Finset.mem_erase.mp ha).1, Finset.disjoint_left.mp hS.2 (Finset.mem_of_mem_erase ha)⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1).2.1
      dsimp only at heq
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  have hdc : ∑ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) =
      ∑ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) := by
    have h1 : ∀ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) =
        ∑ T' ∈ P0, if Disjoint S T' then (1 : ℝ) else 0 := by
      intro S _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∀ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) =
        ∑ S ∈ B1, if Disjoint S T' then (1 : ℝ) else 0 := by
      intro T' _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hB1_P0 : ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * (B1.card : ℝ) ≤ (P0.card : ℝ) := by
    have hlb : (B1.card : ℝ) * (((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ)) ≤
        ∑ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) := by
      have := Finset.sum_le_sum hdeg_B1
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hub : ∑ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) ≤
        (P0.card : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) := by
      have := Finset.sum_le_sum (fun T' hT' => (by exact_mod_cast hdeg_P0 T' hT' :
        ((B1.filter (fun S => Disjoint S T')).card : ℝ) ≤ ((N - k - 1).choose (k - 1) : ℝ)))
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hCsub_pos : (0 : ℝ) < ((N - k - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - k - 1)
    nlinarith only [hlb, hub, hdc, hCsub_pos]
  have hP_eq : (P.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ) + (P0.card : ℝ) := by
    have h1 : P.card = P1.card + P0.card := by
      have hd : Disjoint P1 P0 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, P0, Finset.mem_filter] at a b; exact b.2.1 a.2.1
      have hu : P1 ∪ P0 = P := by ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have h2 : P1.card + B1.card = (N - 1).choose (k - 1) := by
      have hd : Disjoint P1 B1 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, B1, Finset.mem_filter] at a b; linarith
      have hu : P1 ∪ B1 = (kSets N k).filter (fun S => i0 ∈ S) := by
        ext S; simp only [P1, B1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
        · rintro ⟨hS, hi⟩; rcases lt_or_gt_of_ne (W.hnonzero S hS) with h | h <;> [right; left] <;> exact ⟨hS, hi, h⟩
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem hk (le_of_lt hkN) i0]
    have h1r : (P.card : ℝ) = (P1.card : ℝ) + (P0.card : ℝ) := by exact_mod_cast h1
    have h2r : (P1.card : ℝ) + (B1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast h2
    linarith only [h1r, h2r]
  have hP_le : (P.card : ℝ) ≤ t * ((N - 1).choose (k - 1) : ℝ) := by
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    have h1 : (P.card : ℝ) / (N.choose k : ℝ) ≤ t * ((k : ℝ) / (N : ℝ)) := hmu
    have h2 : (P.card : ℝ) ≤ t * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) := (div_le_iff₀ hC_pos).mp h1
    have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    rw [mul_assoc, h3] at h2
    exact h2
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hNk2_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 2 := by
    have : (k : ℝ) + 2 < (N : ℝ) := by exact_mod_cast (by omega : k + 2 < N)
    linarith
  have hbeta_ge : (1 - t) * (2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2)) ≤ W.beta := by
    have h1 : (1 - t) * ((N - 1).choose (k - 1) : ℝ) ≤ (B1.card : ℝ) - (P0.card : ℝ) := by
      linarith only [hP_eq, hP_le]
    have h2 : (B1.card : ℝ) - (P0.card : ℝ) ≤
        (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := by
      have hcoef : 1 - ((N : ℝ) - (k : ℝ)) / (2 * ((N : ℝ) - (k : ℝ) - 1)) =
          ((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1)) := by
        field_simp [hNk1_pos.ne']; ring
      have hsub : (B1.card : ℝ) - (P0.card : ℝ) ≤
          (1 - ((N : ℝ) - (k : ℝ)) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := by
        linarith only [hB1_P0]
      rwa [hcoef] at hsub
    have h3 : (1 - t) * ((N - 1).choose (k - 1) : ℝ) ≤
        (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := h1.trans h2
    have h4 : (1 - t) ≤ (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * W.beta := by
      have hdiv := div_le_div_of_nonneg_right h3 (le_of_lt hC1_pos)
      rw [mul_div_cancel_right₀ _ hC1_pos.ne', mul_div_assoc] at hdiv
      exact hdiv
    have hpos_f : 0 < 2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h4 (le_of_lt hpos_f)
    refine hmul.trans_eq ?_
    field_simp [hNk1_pos.ne', hNk2_pos.ne']
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hmul := mul_le_mul_of_nonneg_left hbeta_ge (le_of_lt (div_pos hNm1_pos hk_pos))
  unfold NormWeights.bhat
  simp only [div_mul_eq_mul_div] at hmul
  refine le_trans ?_ hmul
  have hid : ((N : ℝ) - 1) / (k : ℝ) * ((1 - t) * (2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2))) =
      2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
    dsimp only [T, v]
    have hTden : (N : ℝ) / (k : ℝ) - 1 - 2 * (1 / (k : ℝ)) ≠ 0 := by
      have : (N : ℝ) / (k : ℝ) - 1 - 2 * (1 / (k : ℝ)) = ((N : ℝ) - (k : ℝ) - 2) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      rw [this]; exact div_ne_zero hNk2_pos.ne' hk_pos.ne'
    field_simp [hk_pos.ne', hNk2_pos.ne', hTden]; ring
  rw [← div_mul_eq_mul_div ((N : ℝ) - 1), hid]

/-- Helper 1 for `prop_2_3_ge5`: fourth-moment constant bound `K ≤ 2/3` for `k ≥ 5`, `3k+2 ≤ N < 4k`. -/
lemma prop_2_3_ge5_K_le {N k : ℕ} (hk5 : 5 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (W : NormWeights N k) :
    avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 2 / 3 := by
  have hN4 : 4 ≤ N := by omega
  have hK_ub := (lemma_3_4 W hN4).1
  let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
  have hNm2 : (0 : ℝ) < (N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hNm3 : (0 : ℝ) < (N : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < N))
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  have hN1 : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hN2 : (N : ℝ) ≤ 4 * (k : ℝ) - 1 := by
    have : (N : ℝ) + 1 ≤ 4 * (k : ℝ) := by exact_mod_cast hN_hi
    linarith
  have hθ_lo : 1 / 9 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) (mul_pos hNm2 hNm3)]
    let fN (u : ℝ) := 9 * ((k : ℝ) - 1) * (u - (k : ℝ) - 1) - (u - 2) * (u - 3)
    have hf1 : 0 ≤ fN (3 * (k : ℝ) + 2) := by dsimp only [fN]; rw [hk_eq]; nlinarith only [hxk_nn]
    have hf2 : 0 ≤ fN (4 * (k : ℝ) - 1) := by dsimp only [fN]; rw [hk_eq]; nlinarith only [hxk_nn]
    have hlen : 0 < (4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2) := by rw [hk_eq]; linarith only [hxk_nn]
    have hid : ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * fN (N : ℝ) =
        ((4 * (k : ℝ) - 1) - (N : ℝ)) * fN (3 * (k : ℝ) + 2) +
        ((N : ℝ) - (3 * (k : ℝ) + 2)) * fN (4 * (k : ℝ) - 1) +
        ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * ((N : ℝ) - (3 * (k : ℝ) + 2)) * ((4 * (k : ℝ) - 1) - (N : ℝ)) := by
      dsimp only [fN]; ring
    have h1 : 0 ≤ ((4 * (k : ℝ) - 1) - (N : ℝ)) * fN (3 * (k : ℝ) + 2) := mul_nonneg (by linarith only [hN2]) hf1
    have h2 : 0 ≤ ((N : ℝ) - (3 * (k : ℝ) + 2)) * fN (4 * (k : ℝ) - 1) := mul_nonneg (by linarith only [hN1]) hf2
    have h3 : 0 ≤ ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * ((N : ℝ) - (3 * (k : ℝ) + 2)) * ((4 * (k : ℝ) - 1) - (N : ℝ)) := by
      have ha : 0 ≤ (N : ℝ) - (3 * (k : ℝ) + 2) := by linarith only [hN1]
      have hb : 0 ≤ (4 * (k : ℝ) - 1) - (N : ℝ) := by linarith only [hN2]
      positivity
    have hfN_nn : 0 ≤ fN (N : ℝ) := by nlinarith only [hid, h1, h2, h3, hlen]
    dsimp only [fN] at hfN_nn; linarith only [hfN_nn]
  have hθ_hi : θ ≤ 2 / 9 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (mul_pos hNm2 hNm3) (by norm_num : (0 : ℝ) < 9)]
    let dN : ℝ := (N : ℝ) - (3 * (k : ℝ) + 2)
    have hdN_nn : 0 ≤ dN := by dsimp only [dN]; linarith only [hN1]
    have hN_eq : (N : ℝ) = 3 * (k : ℝ) + 2 + dN := by dsimp only [dN]; ring
    have hid : 2 * (((N : ℝ) - 2) * ((N : ℝ) - 3)) - 9 * (((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1)) =
        (3 * xk + 24) + (3 * xk + 22) * dN + 2 * dN ^ 2 := by
      rw [hN_eq, hk_eq]; ring
    have hpos : 0 ≤ (3 * xk + 24) + (3 * xk + 22) * dN + 2 * dN ^ 2 := by positivity
    linarith only [hid, hpos]
  exact hK_ub.trans (max_le (by linarith only [hθ_hi]) (by linarith only [hθ_lo]))

/-- Helper 2 for `prop_2_3_ge5`: affine functional `J(a)` is strictly positive at `a = 1/2` and `a = 7/10`. -/
lemma prop_2_3_ge5_J_pos {k : ℕ} (hk5 : 5 ≤ k) :
    let t : ℝ := 41 / 54
    let v : ℝ := 1 / (k : ℝ)
    let Q : ℝ := (2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1)
    let κ : ℝ := (1 - t) * (3 + v) * (2 + v)
    let J : ℝ → ℝ := fun a =>
      (1 - v) * ((48 / t) * (1 / t - a) - (24 / t) * Q + 1) + (54 * κ - 27) * a - 54
    0 < J (1 / 2) ∧ 0 < J (7 / 10) := by
  intro t v Q κ J
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h3k1_pos : (0 : ℝ) < 3 * (k : ℝ) + 1 := by positivity
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  constructor
  · have hnum : J (1 / 2) * (2 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1)) =
        1907088 + 1320827 * xk + 344171 * xk ^ 2 + 31083 * xk ^ 3 := by
      dsimp only [J, κ, Q, t, v]
      field_simp [hk_pos.ne', h3k1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 2 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 1907088 + 1320827 * xk + 344171 * xk ^ 2 + 31083 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  · have hnum : J (7 / 10) * (10 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1)) =
        28287856 + 10444277 * xk + 1124305 * xk ^ 2 + 32169 * xk ^ 3 := by
      dsimp only [J, κ, Q, t, v]
      field_simp [hk_pos.ne', h3k1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 10 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 28287856 + 10444277 * xk + 1124305 * xk ^ 2 + 32169 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]

/-- Proposition 2.3 uniform proof for ALL `k ≥ 5`, `3k + 2 ≤ N < 4k` (Appendix A of Fan-Chen, sharpened from `k ≥ 8` to `k ≥ 5`!). -/
lemma prop_2_3_ge5 {N k : ℕ} (hk5 : 5 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_contra hle; push Not at hle
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < N := by omega
  have h2k : 2 * k < N := by omega
  have hN4 : 4 ≤ N := by omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin N → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
    have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
    fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hle
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  let t : ℝ := 41 / 54
  let v : ℝ := 1 / (k : ℝ)
  let T : ℝ := (N : ℝ) / (k : ℝ)
  let S : ℝ := 3 + 2 * v
  let Q : ℝ := (S - 1) / (S - v)
  let QT : ℝ := (T - 1) / (T - v)
  let P : ℝ := t / S + 2 * v / ((S - 1) * (S - v))
  let κ : ℝ := (1 - t) * (3 + v) * (2 + v)
  have hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ)) := by
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu
    rw [div_le_iff₀ hC_pos]
    have hcard_r : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      exact_mod_cast hcard_le
    have h1 : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ t * ((N - 1).choose (k - 1) : ℝ) :=
      hcard_r.trans hle
    have h2 : t * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = t * ((N - 1).choose (k - 1) : ℝ) := by
      have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
        rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
      rw [mul_assoc, h3]
    exact h1.trans_eq h2.symm
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  have hT_ge_S : S ≤ T := by
    dsimp only [S, T, v]
    have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
    rw [le_div_iff₀ hk_pos]; field_simp [hk_pos.ne']; linarith
  have hT_lt4 : T < 4 := by
    dsimp only [T]; rw [div_lt_iff₀ hk_pos]; exact_mod_cast hN_hi
  have hv_pos : 0 < v := div_pos one_pos hk_pos
  have hv_le : v ≤ 1 / 5 := by dsimp only [v]; rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 5)]; linarith only [hk_eq, hxk_nn]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_le]
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hSm1_pos : 0 < S - 1 := by dsimp only [S]; linarith only [hv_pos]
  have hSmv_pos : 0 < S - v := by dsimp only [S]; linarith only [hv_pos]
  have hTmv_pos : 0 < T - v := by linarith only [hT_ge_S, hSmv_pos]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_ge_S, hSm1_pos]
  have hbhat_ge : κ ≤ W.bhat := by
    have h1 := bhat_lb_of_prop_3_3 W hk2 hN_lo t hmu
    have hmono : (3 + v) * (2 + v) ≤ 2 * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
      have hT2_pos : 0 < T - 1 - 2 * v := by dsimp only [S] at hT_ge_S; linarith only [hT_ge_S]
      have hS2 : S - 1 - 2 * v = 2 := by dsimp only [S]; ring
      have hdiff : 2 * (T + v * (1 + v) / (T - 1 - 2 * v)) - (3 + v) * (2 + v) =
          2 * (T - S) * (1 - v * (1 + v) / (2 * (T - 1 - 2 * v))) := by
        dsimp only [S]; field_simp [hT2_pos.ne']; ring
      have hbr : 0 ≤ 1 - v * (1 + v) / (2 * (T - 1 - 2 * v)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        have h1 : 2 ≤ T - 1 - 2 * v := by dsimp only [S] at hT_ge_S; linarith only [hT_ge_S]
        have h2 : v * (1 + v) ≤ 1 := by nlinarith only [hv_pos, hv_le]
        linarith only [h1, h2]
      have : 0 ≤ 2 * (T - S) * (1 - v * (1 + v) / (2 * (T - 1 - 2 * v))) := by
        have : 0 ≤ T - S := by linarith only [hT_ge_S]
        positivity
      linarith only [hdiff, this]
    have h1mt : (0 : ℝ) < 1 - t := by dsimp only [t]; norm_num
    have h2 : κ ≤ 2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
      dsimp only [κ]; nlinarith only [hmono, h1mt]
    exact h2.trans h1
  have hκ_pos : 0 < κ := by dsimp only [κ, t]; positivity
  have hx0_le_invκ : W.x0 ≤ 1 / κ := by
    have h1 := (lemma_3_1 W).1
    have h2 : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left hbhat_ge (le_of_lt W.x0_pos)
    rw [le_div_iff₀ hκ_pos]; linarith only [h1, h2]
  have hx0_le_710 : W.x0 ≤ 7 / 10 := by
    have h1 : (10 / 7 : ℝ) ≤ κ := by
      dsimp only [κ, t]; nlinarith only [hv_pos]
    have h2 : 1 / κ ≤ 7 / 10 := by
      rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 10)]; linarith only [h1]
    exact hx0_le_invκ.trans h2
  have h3k1_pos : (0 : ℝ) < 3 * (k : ℝ) + 1 := by positivity
  have h3k2_pos : (0 : ℝ) < 3 * (k : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS_k : S = (3 * (k : ℝ) + 2) / (k : ℝ) := by
    dsimp only [S, v]; field_simp [hk_pos.ne']
  have hSm1_k : S - 1 = (2 * (k : ℝ) + 2) / (k : ℝ) := by
    rw [hS_k]; field_simp [hk_pos.ne']; ring
  have hSmv_k : S - v = (3 * (k : ℝ) + 1) / (k : ℝ) := by
    dsimp only [S, v]; field_simp [hk_pos.ne']; ring
  have hP_eq_k : P = t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)) := by
    dsimp only [P]; rw [hSm1_k, hSmv_k, hS_k]; dsimp only [v]
    field_simp [hk_pos.ne', h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']
  have hQ_eq_k : Q = (2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1) := by
    dsimp only [Q]; rw [hSm1_k, hSmv_k]
    field_simp [hk_pos.ne', h3k1_pos.ne']
  have hP_le_tQ2 : P ≤ t * Q / 2 := by
    rw [hP_eq_k, hQ_eq_k, ← sub_nonneg]
    have hnum : (t * ((2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1)) / 2 -
        (t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)))) *
        (54 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1)) =
        822 + 158 * xk + 2 * xk ^ 2 := by
      dsimp only [t]; field_simp [h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 54 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) ≤ 822 + 158 * xk + 2 * xk ^ 2 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  have hP_lt_49 : P < (4 / 9 : ℝ) * (1 - t / 2) := by
    rw [hP_eq_k, ← sub_pos]
    have hnum : ((4 / 9 : ℝ) * (1 - t / 2) -
        (t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)))) *
        (486 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1)) =
        258 + 2338 * xk + 963 * xk ^ 2 + 99 * xk ^ 3 := by
      dsimp only [t]; field_simp [h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 486 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 258 + 2338 * xk + 963 * xk ^ 2 + 99 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  have hdp_ge_QTt : QT / t ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t * ((k : ℝ) / (N : ℝ))) = QT / t := by
      dsimp only [QT, T, v]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', hTmv_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hQT_ge_Q : Q ≤ QT := by
    dsimp only [Q, QT]
    rw [div_le_div_iff₀ hSmv_pos hTmv_pos]
    nlinarith only [hT_ge_S, h1mv_pos]
  have hdp_ub : ∀ H : ℝ, W.x0 ≤ H → 1 / 2 ≤ H → W.dp ≤ QT * H + P * W.d := by
    intro H hHx hHhalf
    have hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H := by
      have : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 2)]
        have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
        linarith
      exact this.trans hHhalf
    have hub := lemma_3_2_ub W H hHx hH_fl
    have hQT_eq : ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) = QT := by
      dsimp only [QT, T, v]; field_simp [hNm1_pos.ne', hk_pos.ne', hTmv_pos.ne']
    have hcoef_le : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤ P := by
      have h1 : W.mu ≤ t / S := by
        have : (k : ℝ) / (N : ℝ) ≤ 1 / S := by
          dsimp only [T] at hT_ge_S
          rw [div_le_div_iff₀ hN_pos hS_pos]
          have hTmul : S * (k : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hk_pos).mp hT_ge_S
          linarith only [hTmul]
        have ht_nn : (0 : ℝ) ≤ t := by dsimp only [t]; norm_num
        exact hmu.trans (by
          have := mul_le_mul_of_nonneg_left this ht_nn
          rwa [mul_one_div] at this)
      have h2 : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤ 2 * v / ((S - 1) * (S - v)) := by
        have hrew : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) =
            v / ((T - 1) * (T - v) * H) := by
          dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hNm1_pos.ne', hTm1_pos.ne', hTmv_pos.ne', (by linarith only [hHhalf] : H ≠ 0)]
        rw [hrew]
        have hden : (S - 1) * (S - v) * (1 / 2) ≤ (T - 1) * (T - v) * H := by
          have ha : (S - 1) * (S - v) ≤ (T - 1) * (T - v) :=
            mul_le_mul (by linarith only [hT_ge_S]) (by linarith only [hT_ge_S]) (le_of_lt hSmv_pos) (le_of_lt hTm1_pos)
          exact mul_le_mul ha hHhalf (by norm_num) (by positivity)
        have hstep := div_le_div_of_nonneg_left (le_of_lt hv_pos) (by positivity) hden
        refine hstep.trans_eq ?_
        field_simp [hSm1_pos.ne', hSmv_pos.ne']
      dsimp only [P]; linarith only [h1, h2]
    rw [hQT_eq] at hub
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    nlinarith only [hub, hcoef_le, hd_nn]
  have hx0_gt_half : 1 / 2 < W.x0 := by
    by_contra hle; push Not at hle
    let w : ℝ := W.dp / W.d
    have hd_pos : 0 < W.d := W.d_pos
    have hw_gt_49 : 4 / 9 < w := by
      have h311 := prop_3_3_w W hk2 h2k t hmu
      let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]; rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 2)]
        have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
        linarith
      have hr_gt_13 : 1 / 3 < r := by
        dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNk_pos]
        have : (N : ℝ) < 4 * (k : ℝ) := by exact_mod_cast hN_hi
        linarith
      have hr_pos : 0 < r := div_pos hk_pos hNk_pos
      have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
      by_contra hw_le; push Not at hw_le
      have hpoly : 0 < 1 + (1 + r) * w ^ 2 - (2 + r + t * (1 - r)) * w := by
        have h1 : (2 + r + t * (1 - r)) * w - (1 + (1 + r) * w ^ 2) =
            ((2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9)) * (w - 4 / 9) +
            ((2 + r + t * (1 - r)) * (4 / 9) - (1 + (1 + r) * (4 / 9) ^ 2)) := by ring
        have hslope : 0 ≤ (2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9) := by
          dsimp only [t]; nlinarith only [hr_pos, hr_le, hw_nn, hw_le]
        have h49 : (2 + r + t * (1 - r)) * (4 / 9) - (1 + (1 + r) * (4 / 9) ^ 2) < 0 := by
          dsimp only [t]; linarith only [hr_gt_13]
        have hprod : ((2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9)) * (w - 4 / 9) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hslope (by linarith only [hw_le])
        have hneg : (2 + r + t * (1 - r)) * w - (1 + (1 + r) * w ^ 2) < 0 := by
          rw [h1]; exact add_lt_of_le_of_neg hprod h49
        linarith only [hneg]
      dsimp only [r, w] at hpoly h311; linarith only [hpoly, h311]
    have hub := hdp_ub (1 / 2) hle le_rfl
    have hQT_le : QT ≤ t * W.dp := by
      have ht_pos : (0 : ℝ) < t := by dsimp only [t]; norm_num
      exact (div_le_iff₀ ht_pos).mp hdp_ge_QTt |>.trans_eq (mul_comm _ _)
    have hw_ub : (1 - t / 2) * w ≤ P := by
      have hQThalf : QT * (1 / 2) ≤ (t / 2) * W.dp := by
        have h := mul_le_mul_of_nonneg_right hQT_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hrew : t * W.dp * (1 / 2) = (t / 2) * W.dp := by ring
        linarith only [h, hrew]
      have h1 : W.dp ≤ (t / 2) * W.dp + P * W.d := by linarith only [hub, hQThalf]
      have h2 : (1 - t / 2) * W.dp ≤ P * W.d := by linarith only [h1]
      dsimp only [w]; rw [mul_div_assoc', div_le_iff₀ hd_pos]; linarith only [h2]
    have h1mt2 : (0 : ℝ) < 1 - t / 2 := by dsimp only [t]; norm_num
    nlinarith only [hw_gt_49, hw_ub, hP_lt_49, h1mt2]
  have hub := hdp_ub W.x0 le_rfl (le_of_lt hx0_gt_half)
  have ht_pos : (0 : ℝ) < t := by dsimp only [t]; norm_num
  have hP_pos : 0 < P := by dsimp only [P, t]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hd_ge : (2 / t) * (1 / t - W.x0) ≤ W.d := by
    have h1 : QT * (1 / t - W.x0) ≤ P * W.d := by
      have : QT * (1 / t - W.x0) = QT / t - QT * W.x0 := by ring
      linarith only [hdp_ge_QTt, hub, this]
    have h2 : Q * (1 / t - W.x0) ≤ (t * Q / 2) * W.d := by
      have h1tx : 0 < 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have hqa : Q * (1 / t - W.x0) ≤ QT * (1 / t - W.x0) := mul_le_mul_of_nonneg_right hQT_ge_Q (le_of_lt h1tx)
      have hpd : P * W.d ≤ (t * Q / 2) * W.d := mul_le_mul_of_nonneg_right hP_le_tQ2 (le_of_lt W.d_pos)
      linarith only [hqa, h1, hpd]
    have h3 : (2 / t) * (1 / t - W.x0) * (t * Q / 2) = Q * (1 / t - W.x0) := by
      field_simp [ht_pos.ne']
    have htQ2_pos : 0 < t * Q / 2 := by positivity
    nlinarith only [h2, h3, htQ2_pos]
  have hdm_ge : (2 / t) * (1 / t - W.x0) - Q / t ≤ W.dm := by
    have h1 : W.dm = W.d - W.dp := by linarith only [W.dp_add_dm]
    have h2 : W.d - W.dp ≥ (1 - P) * W.d - QT * W.x0 := by linarith only [hub]
    have hdm1 : QT * ((1 / t - W.x0) / P - 1 / t) ≤ W.dm := by
      have hPd : QT * (1 / t - W.x0) ≤ P * W.d := by
        have : QT * (1 / t - W.x0) = QT / t - QT * W.x0 := by ring
        linarith only [hdp_ge_QTt, hub, this]
      have h1mP : 0 ≤ 1 - P := by dsimp only [t] at hP_lt_49; linarith only [hP_lt_49]
      have hd_lb_P : QT * (1 / t - W.x0) / P ≤ W.d := (div_le_iff₀ hP_pos).mpr (by linarith only [hPd])
      have hmul : (1 - P) * (QT * (1 / t - W.x0) / P) ≤ (1 - P) * W.d := mul_le_mul_of_nonneg_left hd_lb_P h1mP
      have hid : (1 - P) * (QT * (1 / t - W.x0) / P) - QT * W.x0 = QT * ((1 / t - W.x0) / P - 1 / t) := by
        field_simp [hP_pos.ne', ht_pos.ne']; ring
      linarith only [h1, h2, hmul, hid]
    have hbr_ge : (2 / (t * Q)) * (1 / t - W.x0) - 1 / t ≤ (1 / t - W.x0) / P - 1 / t := by
      have h1tx : 0 < 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have hdiv := div_le_div_of_nonneg_left (le_of_lt h1tx) hP_pos hP_le_tQ2
      have hrew : (1 / t - W.x0) / (t * Q / 2) = (2 / (t * Q)) * (1 / t - W.x0) := by
        field_simp [ht_pos.ne', hQ_pos.ne']
      linarith only [hdiv, hrew]
    have hbr_pos : 0 ≤ (2 / (t * Q)) * (1 / t - W.x0) - 1 / t := by
      have hQ_le1 : Q ≤ 1 := by dsimp only [Q, S]; rw [div_le_one hSmv_pos]; linarith only [hv_le]
      have h1tx : 1 / 2 ≤ 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have h1 : 1 / t ≤ (2 / (t * Q)) * (1 / 2) := by
        have : (2 / (t * Q)) * (1 / 2) = 1 / (t * Q) := by field_simp [ht_pos.ne', hQ_pos.ne']
        rw [this]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos hQ_pos) (by nlinarith only [ht_pos, hQ_le1])
      have h2 : (2 / (t * Q)) * (1 / 2) ≤ (2 / (t * Q)) * (1 / t - W.x0) := by
        have : 0 < 2 / (t * Q) := by positivity
        nlinarith only [h1tx, this]
      linarith only [h1, h2]
    have hstep : Q * ((2 / (t * Q)) * (1 / t - W.x0) - 1 / t) ≤ QT * ((1 / t - W.x0) / P - 1 / t) :=
      mul_le_mul hQT_ge_Q hbr_ge hbr_pos (le_of_lt (lt_of_lt_of_le hQ_pos hQT_ge_Q))
    have hrew : Q * ((2 / (t * Q)) * (1 / t - W.x0) - 1 / t) = (2 / t) * (1 / t - W.x0) - Q / t := by
      field_simp [ht_pos.ne', hQ_pos.ne']
    linarith only [hdm1, hstep, hrew]
  have hK_le : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 2 / 3 :=
    prop_2_3_ge5_K_le hk5 hN_lo hN_hi W
  have hA1 := holder_linear W hk2 hN4 (2 / 3) 3 hK_le (by norm_num)
  have hd_le_83 : W.d ≤ 8 / 3 := by
    have h4 := (lemma_3_4 W hN4).2.2.2
    linarith only [h4, hK_le]
  have hd_ge_32 : 3 / 2 ≤ W.d := by
    have h1 : 3 / 2 ≤ (2 / t) * (1 / t - W.x0) := by dsimp only [t]; linarith only [hx0_le_710]
    linarith only [h1, hd_ge]
  have hKd2_le : (2 / 3 : ℝ) * W.d ^ 2 ≤ 3 * W.d - 3 := by
    have hid : (3 * W.d - 3) - (2 / 3 : ℝ) * W.d ^ 2 = (1 / 3 : ℝ) * (2 * W.d - 3) * (3 - W.d) := by ring
    have hnn : 0 ≤ (1 / 3 : ℝ) * (2 * W.d - 3) * (3 - W.d) := by nlinarith only [hd_ge_32, hd_le_83]
    linarith only [hid, hnn]
  have hdp3_ge : 3 * W.dp - 2 ≤ W.dp ^ 3 := by
    have hid : W.dp ^ 3 - (3 * W.dp - 2) = (W.dp - 1) ^ 2 * (W.dp + 2) := by ring
    have hnn : 0 ≤ (W.dp - 1) ^ 2 * (W.dp + 2) := by nlinarith only [W.dp_nonneg, sq_nonneg (W.dp - 1)]
    linarith only [hid, hnn]
  let J : ℝ → ℝ := fun a =>
    (1 - v) * ((48 / t) * (1 / t - a) - (24 / t) * Q + 1) + (54 * κ - 27) * a - 54
  have hJ_le : J W.x0 ≤ 0 := by
    have h1 : 24 * W.dm + 1 ≤ W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2 := by
      have : W.dp + W.dm = W.d := W.dp_add_dm
      linarith only [hdp3_ge, hKd2_le, this]
    have h2 : (48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1 ≤ 24 * W.dm + 1 := by
      have hrew : (48 / t) * (1 / t - W.x0) - (24 / t) * Q = 24 * ((2 / t) * (1 / t - W.x0) - Q / t) := by ring
      linarith only [hdm_ge, hrew]
    have h3 : (1 - v) * ((48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1) ≤
        (1 - v) * (W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2) :=
      mul_le_mul_of_nonneg_left (h2.trans h1) (le_of_lt h1mv_pos)
    have h4 : 3 * (3 : ℝ) ^ 2 * W.x0 + 2 * (3 : ℝ) ^ 3 * (1 - W.x0 * W.bhat) ≤
        54 - (54 * κ - 27) * W.x0 := by
      have hxb : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left hbhat_ge (le_of_lt W.x0_pos)
      linarith only [hxb]
    have hA1' : (1 - v) * (W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2) ≤
        3 * (3 : ℝ) ^ 2 * W.x0 + 2 * (3 : ℝ) ^ 3 * (1 - W.x0 * W.bhat) := hA1
    have hJ_def : J W.x0 = (1 - v) * ((48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1) + (54 * κ - 27) * W.x0 - 54 := rfl
    linarith only [hA1', h3, h4, hJ_def]
  have hJ_ends := prop_2_3_ge5_J_pos hk5
  have hJ_half : 0 < J (1 / 2) := by
    have h := hJ_ends.1; dsimp only [J]; rw [hQ_eq_k]; exact h
  have hJ_710 : 0 < J (7 / 10) := by
    have h := hJ_ends.2; dsimp only [J]; rw [hQ_eq_k]; exact h
  have haff : (7 / 10 - 1 / 2 : ℝ) * J W.x0 =
      (7 / 10 - W.x0) * J (1 / 2) + (W.x0 - 1 / 2) * J (7 / 10) := by
    dsimp only [J]; ring
  have hpos : 0 < (7 / 10 - W.x0) * J (1 / 2) + (W.x0 - 1 / 2) * J (7 / 10) := by
    have h1 : 0 ≤ (7 / 10 - W.x0) * J (1 / 2) := mul_nonneg (by linarith only [hx0_le_710]) (le_of_lt hJ_half)
    have h2 : 0 < (W.x0 - 1 / 2) * J (7 / 10) := mul_pos (by linarith only [hx0_gt_half]) hJ_710
    linarith only [h1, h2]
  linarith only [haff, hpos, hJ_le]

/-- Helper: rule out `W.x0 ≤ H` via either `(3.11)` or the 4th-moment inequality `dp0*(1 - 3w + 3w^2) ≤ K_ub * w`. -/
lemma x0_gt_of_w_contradiction {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N) (hN4 : 4 ≤ N)
    (t_mu K_ub H : ℝ) (ht_pos : 0 < t_mu) (hmu : W.mu ≤ t_mu * ((k : ℝ) / (N : ℝ)))
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K_ub)
    (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H) (hH_pos : 0 < H) (htH_lt1 : t_mu * H < 1)
    (hcontra :
      let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let u : ℝ := (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) / (1 - t_mu * H)
      u ≤ 1 / 2 ∧ (0 < 1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u ∨
        0 < dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u)) :
    H < W.x0 := by
  by_contra hle; push Not at hle
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hd_pos : 0 < W.d := W.d_pos
  let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
  let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
  let dp0 : ℝ := Q / t_mu
  let w : ℝ := W.dp / W.d
  let u : ℝ := (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) / (1 - t_mu * H)
  have hdp_ge : dp0 ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t_mu * ((k : ℝ) / (N : ℝ))) = dp0 := by
      dsimp only [dp0, Q]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', ht_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hw_le_u : w ≤ u := by
    have hub := lemma_3_2_ub W H hle hH_fl
    have hQ_le : Q * H ≤ t_mu * H * W.dp := by
      have : Q ≤ t_mu * W.dp := (div_le_iff₀ ht_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
      nlinarith only [this, hH_pos]
    have hcoef : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤
        t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) := by
      linarith only [hmu]
    have h1 : (1 - t_mu * H) * W.dp ≤
        (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
      have h2 := mul_le_mul_of_nonneg_right hcoef (le_of_lt hd_pos)
      dsimp only [Q] at hQ_le; linarith only [hub, hQ_le, h2]
    dsimp only [w, u]
    rw [div_le_div_iff₀ hd_pos (by linarith only [htH_lt1])]
    linarith only [h1]
  have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
  have hu_le : u ≤ 1 / 2 := hcontra.1
  rcases hcontra.2 with h311_bad | h4th_bad
  · have h311 := prop_3_3_w W hk2 h2k t_mu hmu
    have hr_pos : 0 < r := div_pos hk_pos hNk_pos
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one hNk_pos]
      have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      linarith
    have hdec : 1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u ≤
        1 + (1 + r) * w ^ 2 - (2 + r + t_mu * (1 - r)) * w := by
      have hid : (1 + (1 + r) * w ^ 2 - (2 + r + t_mu * (1 - r)) * w) -
          (1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u) =
          (u - w) * ((2 + r + t_mu * (1 - r)) - (1 + r) * (w + u)) := by ring
      have hslope : 0 ≤ (2 + r + t_mu * (1 - r)) - (1 + r) * (w + u) := by
        nlinarith only [hr_pos, hr_lt1, ht_pos, hw_nn, hw_le_u, hu_le]
      have : 0 ≤ (u - w) * ((2 + r + t_mu * (1 - r)) - (1 + r) * (w + u)) :=
        mul_nonneg (by linarith only [hw_le_u]) hslope
      linarith only [hid, this]
    dsimp only [r, w] at hdec h311; linarith only [h311_bad, hdec, h311]
  · -- 4th-moment bound: `dp0 * (1 - 3 w + 3 w^2) ≤ K_ub * w`, decreasing in `w` on `[0, 1/2]`!
    have h4th_w : dp0 * (1 - 3 * w + 3 * w ^ 2) ≤ K_ub * w := by
      have hcub := (lemma_3_4 W hN4).2.2.1
      have hcub_K : W.dp ^ 3 + W.dm ^ 3 ≤ K_ub * W.d ^ 2 := by
        have : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) * W.d ^ 2 ≤ K_ub * W.d ^ 2 :=
          mul_le_mul_of_nonneg_right hK (sq_nonneg _)
        linarith only [hcub, this]
      have hid : W.dp ^ 3 + W.dm ^ 3 = W.d ^ 3 * (1 - 3 * w + 3 * w ^ 2) := by
        have hdm : W.dm = (1 - w) * W.d := by
          dsimp only [w]; field_simp [hd_pos.ne']; linarith only [W.dp_add_dm]
        have hdp : W.dp = w * W.d := by dsimp only [w]; field_simp [hd_pos.ne']
        rw [hdp, hdm]; ring
      rw [hid] at hcub_K
      have hd_poly : W.d * (1 - 3 * w + 3 * w ^ 2) ≤ K_ub := by
        have hd2 : 0 < W.d ^ 2 := sq_pos_of_pos hd_pos
        nlinarith only [hcub_K, hd2]
      have h13w_pos : 0 < 1 - 3 * w + 3 * w ^ 2 := by nlinarith only [sq_nonneg (w - 1 / 2)]
      have hmul := mul_le_mul_of_nonneg_right hd_poly hw_nn
      have hw_d : W.d * w = W.dp := by dsimp only [w]; field_simp [hd_pos.ne']
      have hL : W.d * (1 - 3 * w + 3 * w ^ 2) * w = W.dp * (1 - 3 * w + 3 * w ^ 2) := by
        linear_combination (1 - 3 * w + 3 * w ^ 2) * hw_d
      have hdp_m : dp0 * (1 - 3 * w + 3 * w ^ 2) ≤ W.dp * (1 - 3 * w + 3 * w ^ 2) :=
        mul_le_mul_of_nonneg_right hdp_ge (le_of_lt h13w_pos)
      linarith only [hmul, hL, hdp_m]
    have hK_nn : 0 ≤ K_ub := by
      have h1 : 0 ≤ avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) :=
        div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _))
          (by have := lam_pos hk hkN; positivity)
      exact h1.trans hK
    have hdp0_nn : 0 ≤ dp0 := by dsimp only [dp0, Q]; positivity
    have hdec : dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u ≤ dp0 * (1 - 3 * w + 3 * w ^ 2) - K_ub * w := by
      have hid : (dp0 * (1 - 3 * w + 3 * w ^ 2) - K_ub * w) -
          (dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u) =
          (u - w) * (dp0 * (3 - 3 * (w + u)) + K_ub) := by ring
      have hslope : 0 ≤ dp0 * (3 - 3 * (w + u)) + K_ub := by
        nlinarith only [hdp0_nn, hK_nn, hw_le_u, hu_le]
      have : 0 ≤ (u - w) * (dp0 * (3 - 3 * (w + u)) + K_ub) := mul_nonneg (by linarith only [hw_le_u]) hslope
      linarith only [hid, this]
    linarith only [h4th_bad, hdec, h4th_w]

/-- Proposition 2.3 small cases `(k, N) ∈ {(3, 11), (4, 14), (4, 15)}`. -/
lemma prop_2_3_small {N k : ℕ} (hcase : (k = 3 ∧ N = 11) ∨ (k = 4 ∧ N = 14) ∨ (k = 4 ∧ N = 15))
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_contra hle; push Not at hle
  have hk : 1 ≤ k := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hk2 : 2 ≤ k := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hkN : k < N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h2k : 2 * k < N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hN4 : 4 ≤ N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h3k2 : 3 * k + 2 ≤ N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin N → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
    have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
    fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hle
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hmu : W.mu ≤ (41 / 54 : ℝ) * ((k : ℝ) / (N : ℝ)) := by
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu; rw [div_le_iff₀ hC_pos]
    have hcard_r : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      exact_mod_cast hcard_le
    have h1 : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) :=
      hcard_r.trans hle
    have h2 : (41 / 54 : ℝ) * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by
      have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
        rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
      rw [mul_assoc, h3]
    linarith only [h1, h2]
  have hbhat_raw := bhat_lb_of_prop_3_3 W hk2 h3k2 (41 / 54) hmu
  have hK_raw := (lemma_3_4 W hN4).1
  have hx0_bhat := (lemma_3_1 W).1
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(k, N) = (3, 11)`: `bhat ≥ 455/243`, `K ≤ 7/12`, `x0 ∈ [1/2, 243/455]`, `h = 3`!
    have hb : (455 / 243 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 11 3 (fun S => (ssum W.x S) ^ 4) / (lam 11 3 * W.d ^ 2) ≤ 7 / 12 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (7 / 12) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 243 / 455 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (455 / 243) (7 / 12) 3 (1 / 2) (243 / 455)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- `(k, N) = (4, 14)`: `bhat ≥ 169/96`, `K ≤ 27/44`, `x0 ∈ [1/2, 96/169]`, `h = 3`!
    have hb : (169 / 96 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 14 4 (fun S => (ssum W.x S) ^ 4) / (lam 14 4 * W.d ^ 2) ≤ 27 / 44 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (27 / 44) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inl (by norm_num)⟩
    have hx_hi : W.x0 ≤ 96 / 169 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (169 / 96) (27 / 44) 3 (1 / 2) (96 / 169)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- `(k, N) = (4, 15)`: `bhat ≥ 455/243`, `K ≤ 15/26`, `x0 ∈ [1/2, 243/455]`, `h = 3`!
    have hb : (455 / 243 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 15 4 (fun S => (ssum W.x S) ^ 4) / (lam 15 4 * W.d ^ 2) ≤ 15 / 26 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (15 / 26) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inl (by norm_num)⟩
    have hx_hi : W.x0 ≤ 243 / 455 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (455 / 243) (15 / 26) 3 (1 / 2) (243 / 455)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Proposition 2.3 (100% self-contained for ALL `k ≥ 3`, `3k + 2 ≤ N < 4k`!):
`((nonnegSets x k).card : ℝ) > (41 / 54) * C(N - 1, k - 1)`. -/
lemma prop_2_3 {N k : ℕ} (hk3 : 3 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_cases hk5 : 5 ≤ k
  · exact prop_2_3_ge5 hk5 hN_lo hN_hi x hsum
  · exact prop_2_3_small (by omega) x hsum

/-- Lemma 2.4 (Fan-Chen): for `k ≥ 7` and `4k < n < 5k`, if `W : NormWeights n k` has `0 < W.beta`
and `W.mu ≤ k / n` (i.e. `|G| ≤ C(n - 1, k - 1)`), then `16 / 9 + 1 / k < W.bhat`. -/
lemma lemma_2_4 {n k : ℕ} (W : NormWeights n k) (hk7 : 7 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (hbeta_pos : 0 < W.beta) (hmu : W.mu ≤ (k : ℝ) / (n : ℝ)) :
    16 / 9 + 1 / (k : ℝ) < W.bhat := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hn4k : 4 * k ≤ n := le_of_lt hn_lo
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNm1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : k < n))
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  let i0 : Fin n := ⟨0, by omega⟩
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P0' := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum W.x S)
  let P1 := (kSets n k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  have hP0_eq : P0' = P0 := by
    ext S; simp only [P0', P0, Finset.mem_filter]
    exact ⟨fun ⟨hS, hi, hle⟩ => ⟨hS, hi, lt_of_le_of_ne hle (W.hnonzero S hS).symm⟩,
           fun ⟨hS, hi, hlt⟩ => ⟨hS, hi, le_of_lt hlt⟩⟩
  have hB1_pos : 0 < B1.card := by
    by_contra h0; push Not at h0
    have hcard0 : B1.card = 0 := Nat.eq_zero_of_le_zero h0
    have hb0 : W.beta = 0 := by
      unfold NormWeights.beta
      have h0r : (((kSets n k).filter (fun S => (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin n) ∈ S ∧ ssum W.x S < 0)).card : ℝ) = 0 := by
        exact_mod_cast hcard0
      rw [h0r, zero_div]
    linarith only [hbeta_pos, hb0]
  have hP_card : P.card + B1.card = (n - 1).choose (k - 1) + P0.card := by
    have h1 : P.card = P1.card + P0.card := by
      have hd : Disjoint P1 P0 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, P0, Finset.mem_filter] at a b; exact b.2.1 a.2.1
      have hu : P1 ∪ P0 = P := by ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have h2 : P1.card + B1.card = (n - 1).choose (k - 1) := by
      have hd : Disjoint P1 B1 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, B1, Finset.mem_filter] at a b; linarith
      have hu : P1 ∪ B1 = (kSets n k).filter (fun S => i0 ∈ S) := by
        ext S; simp only [P1, B1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
        · rintro ⟨hS, hi⟩; rcases lt_or_gt_of_ne (W.hnonzero S hS) with h | h <;> [right; left] <;> exact ⟨hS, hi, h⟩
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem (by omega) (by omega) i0]
    omega
  have hP_le : P.card ≤ (n - 1).choose (k - 1) := by
    have hid1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    have h1 : (P.card : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) := (div_le_iff₀ hC_pos).mp hmu
    have h2 : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    exact_mod_cast (h1.trans_eq h2)
  have hP0'_le_B1 : P0'.card ≤ B1.card := by rw [hP0_eq]; omega
  let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
  have hr_pos : 0 < r := div_pos hk_pos hNk_pos
  have hr_le_13 : r ≤ 1 / 3 := by
    dsimp only [r]; rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 3)]
    have : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4k
    linarith
  have hbeta_le1 : W.beta ≤ 1 := by
    unfold NormWeights.beta
    rw [div_le_one hC1_pos]
    have hsub : B1 ⊆ (kSets n k).filter (fun S => i0 ∈ S) := by
      intro S hS; simp only [B1, Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_kSets_mem (by omega) (by omega) i0)
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  by_cases hn1 : n = 4 * k + 1
  · -- Case `n = 4 * k + 1`: use `lemma_2_2_strong` + `prop_2_1`!
    subst hn1
    have hglb : ∀ y : Fin (4 * k + 1 - k) → ℝ, 0 ≤ ∑ i, y i →
        (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) ≤
        ((nonnegSets y k).card : ℝ) := by
      intro y hy
      have heq_dim : 4 * k + 1 - k = 3 * k + 1 := by omega
      let e : Fin (3 * k + 1) ≃ Fin (4 * k + 1 - k) := finCongr heq_dim.symm
      let y' : Fin (3 * k + 1) → ℝ := y ∘ e
      have hy'_sum : 0 ≤ ∑ i : Fin (3 * k + 1), y' i := by
        have : ∑ i : Fin (3 * k + 1), y' i = ∑ i : Fin (4 * k + 1 - k), y i := Equiv.sum_comp e y
        linarith
      have h22 := lemma_2_2_strong hk2 y' hy'_sum
      have hcard_eq : (nonnegSets y' k).card = (nonnegSets y k).card := by
        refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
        · intro S hS; rw [nonnegSets, Finset.mem_filter] at hS ⊢
          exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩,
            by unfold ssum; rw [Finset.sum_map]; exact hS.2⟩
        · intro S₁ _ S₂ _ heq; ext a
          have hmem : e a ∈ S₁.map e.toEmbedding ↔ e a ∈ S₂.map e.toEmbedding := by rw [heq]
          simpa [Finset.mem_map] using hmem
        · intro T hT; rw [nonnegSets, Finset.mem_filter] at hT
          refine ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩,
              by unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y'] using hT.2⟩, by ext a; simp⟩
      rw [← hcard_eq]
      have h22r : ((7 * k - 2 : ℕ) : ℝ) * ((3 * k - 2).choose k : ℝ) ≤
          4 * ((2 * k - 1 : ℕ) : ℝ) * ((nonnegSets y' k).card : ℝ) := by exact_mod_cast h22
      have hden : (0 : ℝ) < 4 * ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * (2 * k - 1))
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith only [h22r]
    have hp21 : (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
        ((4 * k + 1 - k - 1).choose (k - 1) : ℝ) ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) :=
      (prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax _ hglb hB1_pos hP0'_le_B1).2
    have hgr_gt : 41 / 54 + 5 / (24 * (k : ℝ)) <
        (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
        ((4 * k + 1 - k - 1).choose (k - 1) : ℝ) := by
      have hsub_eq : 4 * k + 1 - k - 1 = 3 * k := by omega
      rw [hsub_eq]
      have hratio_nat : 3 * k * (3 * k - 1) * (3 * k - 2).choose k =
          2 * (2 * k + 1) * (2 * k - 1) * (3 * k).choose (k - 1) := by
        have h1 : 3 * k * (3 * k - 1).choose (2 * k) = (2 * k + 1) * (3 * k).choose (2 * k + 1) := by
          have := Nat.add_one_mul_choose_eq (3 * k - 1) (2 * k)
          have ha : 3 * k - 1 + 1 = 3 * k := by omega
          rw [ha] at this; linarith
        have h2 : (3 * k - 1) * (3 * k - 2).choose (2 * k - 1) = (2 * k) * (3 * k - 1).choose (2 * k) := by
          have := Nat.add_one_mul_choose_eq (3 * k - 2) (2 * k - 1)
          have ha : 3 * k - 2 + 1 = 3 * k - 1 := by omega
          have hb : 2 * k - 1 + 1 = 2 * k := by omega
          rw [ha, hb] at this; linarith
        have h3 : (3 * k - 2).choose (2 * k - 1) * (2 * k - 1) = (3 * k - 2).choose (2 * k - 2) * k := by
          have := Nat.choose_succ_right_eq (3 * k - 2) (2 * k - 2)
          have ha : 2 * k - 2 + 1 = 2 * k - 1 := by omega
          have hb : 3 * k - 2 - (2 * k - 2) = k := by omega
          rw [ha, hb] at this; linarith
        have hsym1 : (3 * k).choose (2 * k + 1) = (3 * k).choose (k - 1) := by
          rw [← Nat.choose_symm (by omega : 2 * k + 1 ≤ 3 * k)]; congr 1; omega
        have hsym2 : (3 * k - 2).choose (2 * k - 2) = (3 * k - 2).choose k := by
          rw [← Nat.choose_symm (by omega : 2 * k - 2 ≤ 3 * k - 2)]; congr 1; omega
        rw [hsym1] at h1; rw [hsym2] at h3
        have hmul1 : (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1) =
            (3 * k) * (3 * k - 1) * k * (3 * k - 2).choose k := by
          calc (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1)
              = (3 * k) * (3 * k - 1) * ((3 * k - 2).choose (2 * k - 1) * (2 * k - 1)) := by ring
            _ = (3 * k) * (3 * k - 1) * ((3 * k - 2).choose k * k) := by rw [h3]
            _ = (3 * k) * (3 * k - 1) * k * (3 * k - 2).choose k := by ring
        have hmul2 : (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1) =
            2 * (2 * k + 1) * (2 * k - 1) * k * (3 * k).choose (k - 1) := by
          calc (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1)
              = (2 * k - 1) * (3 * k) * ((3 * k - 1) * (3 * k - 2).choose (2 * k - 1)) := by ring
            _ = (2 * k - 1) * (3 * k) * ((2 * k) * (3 * k - 1).choose (2 * k)) := by rw [h2]
            _ = (2 * k - 1) * (2 * k) * (3 * k * (3 * k - 1).choose (2 * k)) := by ring
            _ = (2 * k - 1) * (2 * k) * ((2 * k + 1) * (3 * k).choose (k - 1)) := by rw [h1]
            _ = 2 * (2 * k + 1) * (2 * k - 1) * k * (3 * k).choose (k - 1) := by ring
        have hk0 : 0 < k := by omega
        have heq : k * (3 * k * (3 * k - 1) * (3 * k - 2).choose k) =
            k * (2 * (2 * k + 1) * (2 * k - 1) * (3 * k).choose (k - 1)) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hk0 heq
      have hc3k : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast; ring
      have hc2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      have hc7k : ((7 * k - 2 : ℕ) : ℝ) = 7 * (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 7 * k)]; push_cast; ring
      have hratio_r : ((3 * k - 2).choose k : ℝ) / ((3 * k).choose (k - 1) : ℝ) =
          (2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1)) / (3 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by
        have hC3k_pos : (0 : ℝ) < ((3 * k).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 3 * k)
        have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
        rw [div_eq_div_iff hC3k_pos.ne' (by positivity)]
        have hc : (3 * (k : ℝ)) * ((3 * k - 1 : ℕ) : ℝ) * ((3 * k - 2).choose k : ℝ) =
            2 * (2 * (k : ℝ) + 1) * ((2 * k - 1 : ℕ) : ℝ) * ((3 * k).choose (k - 1) : ℝ) := by exact_mod_cast hratio_nat
        rw [hc3k, hc2k] at hc
        linear_combination hc
      have hRHS_eq : (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
          ((3 * k).choose (k - 1) : ℝ) =
          (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by
        rw [mul_div_assoc, hratio_r, hc7k, hc2k, div_mul_div_comm]
        have h2km1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith only [hk1r]
        have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hRHS_eq, ← sub_pos]
      have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
      have hnum : ((7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
          (41 / 54 + 5 / (24 * (k : ℝ)))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) =
          12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by
        have ha : (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) *
            (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) = 36 * (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
        have hb : (5 / (24 * (k : ℝ))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) = 45 * (3 * (k : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
        calc ((7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (41 / 54 + 5 / (24 * (k : ℝ)))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1))
            = (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) *
                (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (41 / 54 : ℝ) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (5 / (24 * (k : ℝ))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by ring
          _ = 36 * (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) - (41 / 54 : ℝ) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
                45 * (3 * (k : ℝ) - 1) := by rw [ha, hb]
          _ = 12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by ring
      have hden_pos : (0 : ℝ) < 216 * (k : ℝ) * (3 * (k : ℝ) - 1) := by positivity
      have hpos : 0 < 12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by nlinarith only [hk1r]
      nlinarith only [hnum, hden_pos, hpos]
    have hRHS_ub : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤ 7 / 18 + (5 / 6) * W.beta := by
      have hid : (7 / 18 + (5 / 6) * W.beta) - ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) =
          (1 / 3 - r) * (5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta) / 8 := by ring
      have hbr : 0 ≤ 5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta := by
        have h1 : (1 + 9 * (1 / 3 + r)) * W.beta ≤ 1 + 9 * (1 / 3 + r) := by nlinarith only [hr_pos, hbeta_le1]
        linarith only [h1, hr_le_13]
      have hprod : 0 ≤ (1 / 3 - r) * (5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta) / 8 := by
        have : 0 ≤ 1 / 3 - r := by linarith only [hr_le_13]
        positivity
      linarith only [hid, hprod]
    have hbeta_gt : 4 / 9 + 1 / (4 * (k : ℝ)) < W.beta := by
      have hrew : (5 / 6 : ℝ) * (1 / (4 * (k : ℝ))) = 5 / (24 * (k : ℝ)) := by ring
      linarith only [hgr_gt, hp21, hRHS_ub, hrew]
    have hbhat_eq : W.bhat = 4 * W.beta := by
      unfold NormWeights.bhat
      have hcast : ((4 * k + 1 : ℕ) : ℝ) - 1 = 4 * (k : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hk_pos.ne']
    rw [hbhat_eq]
    have h4 : 4 * (4 / 9 + 1 / (4 * (k : ℝ))) = 16 / 9 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    linarith only [hbeta_gt, h4]
  · -- Case `4 * k + 2 ≤ n < 5 * k`: use `prop_2_3` + `prop_2_1`!
    have hn2 : 4 * k + 2 ≤ n := by omega
    have hglb : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i →
        (41 / 54 : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      intro y hy
      exact le_of_lt (prop_2_3 hk3 (by omega : 3 * k + 2 ≤ n - k) (by omega : n - k < 4 * k) y hy)
    have hp21 : (41 / 54 : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) / ((n - k - 1).choose (k - 1) : ℝ) ≤
        ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) :=
      (prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax _ hglb hB1_pos hP0'_le_B1).2
    have hCsub_pos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
    rw [mul_div_cancel_right₀ _ hCsub_pos.ne'] at hp21
    by_contra hle; push Not at hle
    have hr_ub : r ≤ (k : ℝ) / (3 * (k : ℝ) + 2) := by
      dsimp only [r]
      refine div_le_div_of_nonneg_left (le_of_lt hk_pos) (by positivity) ?_
      have : 4 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hbeta_ub : W.beta ≤ (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1)) := by
      have h1 : W.beta ≤ (16 / 9 + 1 / (k : ℝ)) * ((k : ℝ) / ((n : ℝ) - 1)) := by
        unfold NormWeights.bhat at hle
        have hmul : ((n : ℝ) - 1) * W.beta ≤ (16 / 9 + 1 / (k : ℝ)) * (k : ℝ) := (div_le_iff₀ hk_pos).mp hle
        rw [← mul_div_assoc, le_div_iff₀ hNm1_pos]
        linarith only [hmul]
      have h2 : (16 / 9 + 1 / (k : ℝ)) * ((k : ℝ) / ((n : ℝ) - 1)) = (16 * (k : ℝ) + 9) / (9 * ((n : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hNm1_pos.ne']
      have h3 : (16 * (k : ℝ) + 9) / (9 * ((n : ℝ) - 1)) ≤ (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have : 4 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith only [h1, h2, h3]
    let r0 : ℝ := (k : ℝ) / (3 * (k : ℝ) + 2)
    let β0 : ℝ := (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1))
    have hr0_le_13 : r0 ≤ 1 / 3 := by
      dsimp only [r0]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]; linarith only [hk_pos]
    have hβ0_le1 : β0 ≤ 1 := by
      dsimp only [β0]; rw [div_le_one (by positivity)]; linarith only [hk_pos]
    have hmono : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤
        ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) := by
      have hstep1 : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤
          ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) := by
        have ha : 0 ≤ (1 + r) / 8 := by positivity
        have hb : 0 ≤ 8 - 9 * r := by linarith only [hr_le_13]
        have h1 : (8 - 9 * r) * W.beta ≤ (8 - 9 * r) * β0 := mul_le_mul_of_nonneg_left hbeta_ub hb
        exact mul_le_mul_of_nonneg_left (by linarith only [h1]) ha
      have hstep2 : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) ≤
          ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) := by
        have hid : ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) -
            ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) =
            (r0 - r) * (5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0) / 8 := by ring
        have hbr : 0 ≤ 5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0 := by
          have h1 : (1 + 9 * (r0 + r)) * β0 ≤ 1 + 9 * (r0 + r) := by nlinarith only [hr_pos, hr_ub, hβ0_le1]
          linarith only [h1, hr_le_13, hr0_le_13]
        have hprod : 0 ≤ (r0 - r) * (5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0) / 8 := by
          have : 0 ≤ r0 - r := by linarith only [hr_ub]
          positivity
        linarith only [hid, hprod]
      exact hstep1.trans hstep2
    have hlt41 : ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) < 41 / 54 := by
      rw [← sub_pos]
      have h3k2 : (0 : ℝ) < 3 * (k : ℝ) + 2 := by positivity
      have h4k1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
      have hnum : (41 / 54 - ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0)) *
          (54 * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ^ 2) =
          21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 := by
        dsimp only [r0, β0]; field_simp [h3k2.ne', h4k1.ne']; ring
      have hden_pos : (0 : ℝ) < 54 * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ^ 2 := by positivity
      have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      have hpos : 0 < 21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 := by
        have hid : 21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 = ((k : ℝ) - 7) * (21 * (k : ℝ) + 20) + 61 := by ring
        nlinarith only [hid, hk7r]
      nlinarith only [hnum, hden_pos, hpos]
    linarith only [hp21, hmono, hlt41]

/-- Proposition 3.5 (Fan-Chen): MMS conjecture holds for ALL `k ≥ 7` and `4k < n < 5k`! -/
lemma prop_3_5 {n k : ℕ} (hk7 : 7 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  by_contra hlt; push Not at hlt
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < n := by omega
  have h2k : 2 * k < n := by omega
  have hN4 : 4 ≤ n := by omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin n → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin n, y i := by
    have : ∑ i : Fin n, y i = ∑ i : Fin n, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin n, y i ≤ y ⟨0, by omega⟩ := fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hlt
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNm1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  let i0 : Fin n := ⟨0, by omega⟩
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  have hP_lt : P.card < (n - 1).choose (k - 1) := by
    have hle : P.card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    exact lt_of_le_of_lt hle hlt
  have hbeta_pos : 0 < W.beta := by
    have hB1_pos : 0 < B1.card := by
      by_contra h0; push Not at h0
      have hcard0 : B1.card = 0 := Nat.eq_zero_of_le_zero h0
      have hsub : (kSets n k).filter (fun S => i0 ∈ S) ⊆ P := by
        intro S hS
        have hS' := Finset.mem_filter.mp hS
        rw [Finset.mem_filter]
        refine ⟨hS'.1, ?_⟩
        rcases lt_or_gt_of_ne (W.hnonzero S hS'.1) with hneg | hpos
        · exfalso
          have hmem : S ∈ B1 := Finset.mem_filter.mpr ⟨hS'.1, hS'.2, hneg⟩
          have : 0 < B1.card := Finset.card_pos.mpr ⟨S, hmem⟩
          omega
        · exact hpos
      have hge := Finset.card_le_card hsub
      rw [card_kSets_mem hk (le_of_lt hkN) i0] at hge
      omega
    exact div_pos (by exact_mod_cast hB1_pos) hC1_pos
  have hmu_le : W.mu ≤ (k : ℝ) / (n : ℝ) := by
    have hid1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu; rw [div_le_iff₀ hC_pos]
    have h1 : (P.card : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast le_of_lt hP_lt
    have h2 : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    linarith only [h1, h2]
  let v : ℝ := 1 / (k : ℝ)
  let T : ℝ := (n : ℝ) / (k : ℝ)
  let κ : ℝ := 16 / 9 + v
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv7 : v ≤ 1 / 7 := by
    have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    dsimp only [v]; rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 7)]; linarith only [hk7r]
  have hT_lo : 4 + v ≤ T := by
    dsimp only [T, v]; have : 4 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * k + 1 ≤ n)
    rw [le_div_iff₀ hk_pos]; field_simp [hk_pos.ne']; linarith
  have hT_hi : T ≤ 5 := by
    dsimp only [T]; rw [div_le_iff₀ hk_pos]; exact_mod_cast le_of_lt hn_hi
  have hbhat_gt : κ < W.bhat := lemma_2_4 W hk7 hn_lo hn_hi hbeta_pos hmu_le
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have hx0_ub : W.x0 ≤ 1 / κ := by
    have h1 := (lemma_3_1 W).1
    have h2 : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left (le_of_lt hbhat_gt) (le_of_lt W.x0_pos)
    rw [le_div_iff₀ hκ_pos]; linarith only [h1, h2]
  have hK_le : avgK n k (fun S => (ssum W.x S) ^ 4) / (lam n k * W.d ^ 2) ≤ 9 / 16 := by
    have hK_ub := (lemma_3_4 W hN4).1
    let θ : ℝ := ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1) / (((n : ℝ) - 2) * ((n : ℝ) - 3))
    have hNm2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < n))
    have hNm3 : (0 : ℝ) < (n : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < n))
    have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    have hn4r : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn_lo
    have hn5r : (n : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast le_of_lt hn_hi
    have hθ_hi : θ ≤ 3 / 16 := by
      dsimp only [θ]; rw [div_le_div_iff₀ (mul_pos hNm2 hNm3) (by norm_num : (0 : ℝ) < 16)]
      let m : ℝ := (n : ℝ) - 4 * (k : ℝ)
      have hm0 : 0 ≤ m := by dsimp only [m]; linarith only [hn4r]
      have hn_eq : (n : ℝ) = 4 * (k : ℝ) + m := by dsimp only [m]; ring
      have hid : 3 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) - 16 * (((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1)) =
          2 + 4 * (k : ℝ) + 8 * (k : ℝ) * m + m + 3 * m ^ 2 := by rw [hn_eq]; ring
      have hpos : 0 ≤ 2 + 4 * (k : ℝ) + 8 * (k : ℝ) * m + m + 3 * m ^ 2 := by positivity
      linarith only [hid, hpos]
    have hθ_lo : 7 / 48 ≤ θ := by
      dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 48) (mul_pos hNm2 hNm3)]
      let fN (u : ℝ) := 48 * ((k : ℝ) - 1) * (u - (k : ℝ) - 1) - 7 * (u - 2) * (u - 3)
      have hf1 : 0 ≤ fN (4 * (k : ℝ)) := by
        dsimp only [fN]; nlinarith only [hk7r]
      have hf2 : 0 ≤ fN (5 * (k : ℝ)) := by
        dsimp only [fN]
        have hid : 48 * ((k : ℝ) - 1) * (5 * (k : ℝ) - (k : ℝ) - 1) - 7 * (5 * (k : ℝ) - 2) * (5 * (k : ℝ) - 3) =
            ((k : ℝ) - 7) * (17 * (k : ℝ) + 54) + 384 := by ring
        nlinarith only [hid, hk7r]
      have hid : (k : ℝ) * fN (n : ℝ) =
          (5 * (k : ℝ) - (n : ℝ)) * fN (4 * (k : ℝ)) + ((n : ℝ) - 4 * (k : ℝ)) * fN (5 * (k : ℝ)) +
          7 * (k : ℝ) * ((n : ℝ) - 4 * (k : ℝ)) * (5 * (k : ℝ) - (n : ℝ)) := by
        dsimp only [fN]; ring
      have h1 : 0 ≤ (5 * (k : ℝ) - (n : ℝ)) * fN (4 * (k : ℝ)) := mul_nonneg (by linarith only [hn5r]) hf1
      have h2 : 0 ≤ ((n : ℝ) - 4 * (k : ℝ)) * fN (5 * (k : ℝ)) := mul_nonneg (by linarith only [hn4r]) hf2
      have h3 : 0 ≤ 7 * (k : ℝ) * ((n : ℝ) - 4 * (k : ℝ)) * (5 * (k : ℝ) - (n : ℝ)) := by
        have ha : 0 ≤ (n : ℝ) - 4 * (k : ℝ) := by linarith only [hn4r]
        have hb : 0 ≤ 5 * (k : ℝ) - (n : ℝ) := by linarith only [hn5r]
        positivity
      nlinarith only [hid, h1, h2, h3, hk_pos]
    exact hK_ub.trans (max_le (by linarith only [hθ_hi]) (by linarith only [hθ_lo]))
  have hw_ge : 2 / 5 ≤ W.dp / W.d := by
    have h311 := prop_3_3_w W hk2 h2k 1 (by simpa using hmu_le)
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let w : ℝ := W.dp / W.d
    have hr_gt : 1 / 4 < r := by
      dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNk_pos]
      have : (n : ℝ) < 5 * (k : ℝ) := by exact_mod_cast hn_hi
      linarith
    have h54 : 1 + (5 / 4 : ℝ) * w ^ 2 ≤ 3 * w := by
      have : (5 / 4 : ℝ) * w ^ 2 ≤ (1 + r) * w ^ 2 := by nlinarith only [hr_gt, sq_nonneg w]
      dsimp only [r, w] at h311 this ⊢; linarith only [h311, this]
    have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt W.d_pos)
    by_contra hlt_w; push Not at hlt_w
    have hid : 1 + (5 / 4 : ℝ) * w ^ 2 - 3 * w = (2 / 5 - w) * (5 / 2 - (5 / 4) * w) := by ring
    have hpos : 0 < (2 / 5 - w) * (5 / 2 - (5 / 4) * w) := by nlinarith only [hw_nn, hlt_w]
    dsimp only [w] at h54 hid hpos; linarith only [h54, hid, hpos]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hTmv_pos : 0 < T - v := by linarith only [hT_lo, hv0]
  have hLB : (T - 1) / (T - v) + κ * (W.x0 - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ W.dp := by
    let Q : ℝ := (T - 1) / (T - v)
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let t : ℝ := W.mu / p
    have hp_pos : 0 < p := div_pos hk_pos hN_pos
    have ht_le1 : t ≤ 1 := (div_le_one hp_pos).mpr hmu_le
    have hQ_eq : Q = ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) := by
      dsimp only [Q, T, v]; field_simp [hk_pos.ne', hNm1_pos.ne', hTmv_pos.ne']
    have hlam_eq : lam n k = p * Q := by
      rw [hQ_eq]; dsimp only [p]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    have hlb := lemma_3_2_lb W Q
    have hqγ : (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * W.gamma = p * (W.beta - (1 - t)) := by
      have hdecomp := W.mu_decomp
      have hmu_eq : W.mu = p * t := by dsimp only [t]; field_simp [hp_pos.ne']
      dsimp only [p] at hmu_eq ⊢; linarith only [hdecomp, hmu_eq]
    have hcoeff_γ : (((n : ℝ) - 1) / (n : ℝ)) * W.gamma = (p / Q) * (W.beta - (1 - t)) := by
      have h1 : (((n : ℝ) - 1) / (n : ℝ)) * W.gamma = (1 / Q) * ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) * W.gamma) := by
        rw [hQ_eq]; field_simp [hN_pos.ne', hNk_pos.ne', hNm1_pos.ne']
      rw [h1, hqγ]; ring
    have hrew : 2 * Q - W.mu * Q ^ 2 / lam n k + (((n : ℝ) - 1) / (n : ℝ)) * W.gamma * (W.x0 - Q / (k : ℝ)) ^ 2 =
        Q + (p / Q) * W.beta * (W.x0 - v * Q) ^ 2 + (1 - t) * (Q - (p / Q) * (W.x0 - v * Q) ^ 2) := by
      have hvQ : Q / (k : ℝ) = v * Q := by dsimp only [v]; ring
      have hmu_eq : W.mu = p * t := by dsimp only [t]; field_simp [hp_pos.ne']
      rw [hcoeff_γ, hlam_eq, hmu_eq, hvQ]
      have hQ_pos : 0 < Q := div_pos hTm1_pos hTmv_pos
      field_simp [hp_pos.ne', hQ_pos.ne']; ring
    rw [hrew] at hlb
    have hterm_nn : 0 ≤ (1 - t) * (Q - (p / Q) * (W.x0 - v * Q) ^ 2) := by
      have hQ_ge : 3 / 4 ≤ Q := by
        rw [hQ_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNm1_pos]
        have : 4 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * k + 1 ≤ n)
        linarith
      have hp_le : p ≤ 1 / 4 := by
        dsimp only [p]; rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
        have : 4 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hn_lo
        linarith
      have hQ_le1 : Q ≤ 1 := by
        rw [hQ_eq, div_le_one hNm1_pos]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hvQ_nn : 0 ≤ v * Q := by positivity
      have hvQ_le1 : v * Q ≤ 1 := by nlinarith only [hv0, hv7, hQ_le1]
      have hx0_le1 : W.x0 ≤ 1 := (abs_le.mp (W.abs_le_one ⟨0, by omega⟩)).2
      have hx0_pos : 0 < W.x0 := W.x0_pos
      have hdiff_sq : (W.x0 - v * Q) ^ 2 ≤ 1 := by
        have h1 : -1 ≤ W.x0 - v * Q := by linarith only [hx0_pos, hvQ_le1]
        have h2 : W.x0 - v * Q ≤ 1 := by linarith only [hx0_le1, hvQ_nn]
        nlinarith only [h1, h2]
      have hQ_pos : 0 < Q := by linarith only [hQ_ge]
      have hfrac_le : (p / Q) * (W.x0 - v * Q) ^ 2 ≤ 1 / 3 := by
        have h1 : p / Q ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hp_le, hQ_ge]
        nlinarith only [h1, hdiff_sq, sq_nonneg (W.x0 - v * Q), hp_pos, hQ_pos]
      have hbr : 0 ≤ Q - (p / Q) * (W.x0 - v * Q) ^ 2 := by linarith only [hQ_ge, hfrac_le]
      exact mul_nonneg (by linarith only [ht_le1]) hbr
    have hpb_eq : (p / Q) * W.beta = W.bhat / (T * (T - 1)) := by
      rw [hQ_eq]; dsimp only [p, T]; unfold NormWeights.bhat
      field_simp [hN_pos.ne', hNm1_pos.ne', hNk_pos.ne', hk_pos.ne', hT_pos.ne', hTm1_pos.ne']
    have hκ_step : κ * (W.x0 - v * Q) ^ 2 / (T * (T - 1)) ≤ (p / Q) * W.beta * (W.x0 - v * Q) ^ 2 := by
      rw [hpb_eq, show W.bhat / (T * (T - 1)) * (W.x0 - v * Q) ^ 2 = W.bhat * (W.x0 - v * Q) ^ 2 / (T * (T - 1)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hbhat_gt) (sq_nonneg _)) (by positivity)
    linarith only [hlb, hterm_nn, hκ_step]
  have hUB : ∀ H : ℝ, W.x0 ≤ H → (1 - v) / (T - 1) ≤ H →
      W.dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * W.d + ((T - 1) / (T - v)) * H := by
    intro H hHx hHfl
    have hH_fl' : ((k : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) ≤ H := by
      have heq : (1 - v) / (T - 1) = ((k : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) := by
        dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hTm1_pos.ne']
      rwa [← heq]
    have hub := lemma_3_2_ub W H hHx hH_fl'
    have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hHx
    have hQT_eq : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) = (T - 1) / (T - v) := by
      dsimp only [T, v]; field_simp [hk_pos.ne', hNm1_pos.ne', hTmv_pos.ne']
    have hmu_T : W.mu ≤ 1 / T := by
      dsimp only [T]; rwa [one_div_div]
    have hv_eq : (k : ℝ) / (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1) * H) = v / (H * (T - 1) * (T - v)) := by
      dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hNm1_pos.ne', hH_pos.ne', hTm1_pos.ne', hTmv_pos.ne']
    rw [hQT_eq, hv_eq] at hub
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    nlinarith only [hub, hmu_T, hd_nn]
  have hA1 := lemma_A_1 v T W.x0 W.dp W.dm W.d hv0 hv7 hT_lo hT_hi (le_of_lt W.x0_pos) hx0_ub
    W.dp_add_dm.symm W.d_pos W.dp_nonneg W.dm_nonneg hw_ge hLB hUB
  have hhc := holder_cubic W hk2 hN4 hK_le
  have h1m_le : (1 - W.x0 * W.bhat) ^ 2 ≤ (1 - κ * W.x0) ^ 2 := by
    have h1 : 0 ≤ 1 - W.x0 * W.bhat := by linarith only [(lemma_3_1 W).1]
    have hxb : κ * W.x0 < W.x0 * W.bhat := by
      rw [mul_comm κ W.x0]; exact mul_lt_mul_of_pos_left hbhat_gt W.x0_pos
    have h2 : 1 - W.x0 * W.bhat ≤ 1 - κ * W.x0 := by linarith only [hxb]
    nlinarith only [h1, h2]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hRHS_le : (9 / 16 : ℝ) * (1 - v) * W.d ^ 2 * (1 - W.x0 * W.bhat) ^ 2 ≤
      (9 / 16 : ℝ) * (1 - v) * W.d ^ 2 * (1 - κ * W.x0) ^ 2 :=
    mul_le_mul_of_nonneg_left h1m_le (by positivity)
  dsimp only [v, κ] at hA1 hRHS_le
  linarith only [hA1, hhc, hRHS_le]

/-
  ========================================================================
  SECTION 6: ALL 14 FINITE CASES (k in {3, 4, 5, 6}), MAIN INDUCTION, OMA.solution
  ========================================================================
-/

/-- Fast factorial evaluation of `Nat.choose` (avoids recursive blowup for `n ≤ 25`). -/
lemma nat_choose_eq_of_fac {n k v : ℕ} (hk : k ≤ n)
    (h : n.factorial / (k.factorial * (n - k).factorial) = v) : n.choose k = v := by
  rw [Nat.choose_eq_factorial_div_factorial hk]; exact h

/-- Shared setup for finite cases `3 ≤ k`, `4k < n < 5k`:
extracts normalized weights `W` with `0 < W.beta`, `W.mu ≤ k / n`, and `prop_2_1`. -/
lemma finite_case_setup {n k : ℕ} (hk3 : 3 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i)
    (hlt : (nonnegSets x k).card < (n - 1).choose (k - 1)) :
    ∃ W : NormWeights n k,
      0 < W.beta ∧ W.mu ≤ (k : ℝ) / (n : ℝ) ∧
      ∀ (g_lb : ℝ),
        (∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i → g_lb ≤ ((nonnegSets y k).card : ℝ)) →
        let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
        let ω : ℝ := r * (1 - r) / 2
        let gr : ℝ := g_lb / ((n - k - 1).choose (k - 1) : ℝ)
        (0 ≤ gr - (1 + ω) * W.beta →
          (gr - (1 + ω) * W.beta) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - W.beta) * (1 - r * W.beta)) ∧
        gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) := by
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < n := by omega
  have hn4k : 4 * k ≤ n := le_of_lt hn_lo
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin n → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin n, y i := by
    have : ∑ i : Fin n, y i = ∑ i : Fin n, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin n, y i ≤ y ⟨0, by omega⟩ := fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hlt
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  let i0 : Fin n := ⟨0, by omega⟩
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P0' := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum W.x S)
  let P1 := (kSets n k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  have hP0_eq : P0' = P0 := by
    ext S; simp only [P0', P0, Finset.mem_filter]
    exact ⟨fun ⟨hS, hi, hle⟩ => ⟨hS, hi, lt_of_le_of_ne hle (W.hnonzero S hS).symm⟩,
           fun ⟨hS, hi, hlt'⟩ => ⟨hS, hi, le_of_lt hlt'⟩⟩
  have hP_lt : P.card < (n - 1).choose (k - 1) := by
    have hle : P.card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    exact lt_of_le_of_lt hle hlt
  have hP_card : P.card + B1.card = (n - 1).choose (k - 1) + P0.card := by
    have h1 : P.card = P1.card + P0.card := by
      have hd : Disjoint P1 P0 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, P0, Finset.mem_filter] at a b; exact b.2.1 a.2.1
      have hu : P1 ∪ P0 = P := by ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have h2 : P1.card + B1.card = (n - 1).choose (k - 1) := by
      have hd : Disjoint P1 B1 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, B1, Finset.mem_filter] at a b; linarith
      have hu : P1 ∪ B1 = (kSets n k).filter (fun S => i0 ∈ S) := by
        ext S; simp only [P1, B1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
        · rintro ⟨hS, hi⟩; rcases lt_or_gt_of_ne (W.hnonzero S hS) with h | h <;> [right; left] <;> exact ⟨hS, hi, h⟩
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem hk (le_of_lt hkN) i0]
    omega
  have hB1_pos : 0 < B1.card := by omega
  have hP0'_le_B1 : P0'.card ≤ B1.card := by rw [hP0_eq]; omega
  have hbeta_pos : 0 < W.beta := div_pos (by exact_mod_cast hB1_pos) hC1_pos
  have hmu_le : W.mu ≤ (k : ℝ) / (n : ℝ) := by
    have hid1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu; rw [div_le_iff₀ hC_pos]
    have h1 : (P.card : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast le_of_lt hP_lt
    have h2 : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    linarith only [h1, h2]
  refine ⟨W, hbeta_pos, hmu_le, ?_⟩
  intro g_lb hg
  exact prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax g_lb hg hB1_pos hP0'_le_B1

/-- Integer ceiling lower bound on `g(3k + 1, k)` from `lemma_2_2_strong`. -/
lemma g_3k1_ge_of_strong {k g_min : ℕ} (hk2 : 2 ≤ k)
    (hceil : 4 * (2 * k - 1) * (g_min - 1) < (7 * k - 2) * (3 * k - 2).choose k)
    (y : Fin (4 * k + 1 - k) → ℝ) (hy : 0 ≤ ∑ i, y i) :
    (g_min : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
  have heq : 4 * k + 1 - k = 3 * k + 1 := by omega
  let e : Fin (3 * k + 1) ≃ Fin (4 * k + 1 - k) := finCongr heq.symm
  let y' : Fin (3 * k + 1) → ℝ := y ∘ e
  have hy' : 0 ≤ ∑ i : Fin (3 * k + 1), y' i := by
    have : ∑ i : Fin (3 * k + 1), y' i = ∑ i : Fin (4 * k + 1 - k), y i := Equiv.sum_comp e y
    linarith
  have h22 := lemma_2_2_strong hk2 y' hy'
  have hcard_eq : (nonnegSets y' k).card = (nonnegSets y k).card := by
    refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
    · intro S hS; rw [nonnegSets, Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩,
        by unfold ssum; rw [Finset.sum_map]; exact hS.2⟩
    · intro S₁ _ S₂ _ heq'; ext a
      have hmem : e a ∈ S₁.map e.toEmbedding ↔ e a ∈ S₂.map e.toEmbedding := by rw [heq']
      simpa [Finset.mem_map] using hmem
    · intro T hT; rw [nonnegSets, Finset.mem_filter] at hT
      refine ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩,
          by unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y'] using hT.2⟩, by ext a; simp⟩
  rw [← hcard_eq]
  have hnat : g_min ≤ (nonnegSets y' k).card := by
    by_contra hlt; push Not at hlt
    have h1 : (nonnegSets y' k).card ≤ g_min - 1 := by omega
    have h2 : 4 * (2 * k - 1) * (nonnegSets y' k).card ≤ 4 * (2 * k - 1) * (g_min - 1) :=
      Nat.mul_le_mul_left _ h1
    omega
  exact_mod_cast hnat

/-- Finite cases `k ∈ {3, 4}`, `4k < n < 5k`: `(3,13), (3,14), (4,17), (4,18), (4,19)`. -/
lemma mms_small_k34 {n k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup hk3 hn_lo hn_hi x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : (k = 3 ∧ n = 13) ∨ (k = 3 ∧ n = 14) ∨ (k = 4 ∧ n = 17) ∨ (k = 4 ∧ n = 18) ∨ (k = 4 ∧ n = 19) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (3, 13): `g(10,3) ≥ 34`, `bhat ≥ 16904/6201`, `x0 ∈ [5/18, 6201/16904]`, `h = 2`!
    have hch1 : (3 * 3 - 2).choose 3 = 35 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (13 - 3 - 1).choose (3 - 1) = 36 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (34 : ℝ) (g_3k1_ge_of_strong (k := 3) (g_min := 34) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (16904 / 6201 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 13 3 (fun S => (ssum W.x S) ^ 4) / (lam 13 3 * W.d ^ 2) ≤ 28 / 55 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (5 / 18 : ℝ) ≤ W.x0 := by
      have h1 : lam 13 3 ≤ (3 : ℝ) * W.x0 * W.mu := W.x0_ge_lam_div_k_mu
      have hlam : lam 13 3 = 5 / 26 := by unfold lam; norm_num
      have hx0_pos : 0 < W.x0 := W.x0_pos
      have h2 : (3 : ℝ) * W.x0 * W.mu ≤ (3 : ℝ) * W.x0 * ((3 : ℝ) / (13 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa using hmu_le) (by positivity)
      linarith only [h1, hlam, h2]
    have hx_hi : W.x0 ≤ 6201 / 16904 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (16904 / 6201) (28 / 55) 2 (5 / 18) (6201 / 16904)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) hx_lo hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (3, 14): Prop 2.1 quadratic gives `beta ≥ 489/1000`, `bhat ≥ 2119/1000`, split `[341/1000, 2/5]` & `[2/5, 1000/2119]`!
    have hC_pos : (0 : ℝ) < ((14 - 3 - 1).choose (3 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hq := (hp21 ((41 / 54 : ℝ) * ((14 - 3 - 1).choose (3 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).1
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hq
    have hbeta : (489 / 1000 : ℝ) ≤ W.beta := by
      by_contra hlt_b; push Not at hlt_b
      have hpos_arg : 0 ≤ (41 / 54 : ℝ) -
          (1 + ((3 : ℝ) / ((14 : ℝ) - (3 : ℝ))) * (1 - (3 : ℝ) / ((14 : ℝ) - (3 : ℝ))) / 2) * W.beta := by
        norm_num; linarith
      have hq' := hq hpos_arg
      norm_num at hq'
      let dt : ℝ := 489 / 1000 - W.beta
      have hdt : 0 < dt := by dsimp only [dt]; linarith only [hlt_b]
      have hbw : W.beta = 489 / 1000 - dt := by dsimp only [dt]; ring
      rw [hbw] at hq'
      nlinarith only [hq', hdt, sq_nonneg dt]
    have hb : (2119 / 1000 : ℝ) ≤ W.bhat := by unfold NormWeights.bhat; norm_num; linarith
    have hK : avgK 14 3 (fun S => (ssum W.x S) ^ 4) / (lam 14 3 * W.d ^ 2) ≤ 6 / 11 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (341 / 1000 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (6 / 11) (341 / 1000) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1000 / 2119 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    rcases le_or_gt W.x0 (2 / 5) with hle | hgt
    · exact concave_A1_contradiction W (by omega) (by omega) 1 (2119 / 1000) (6 / 11) (3 / 2) (341 / 1000) (2 / 5)
        (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hle (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact concave_A1_contradiction W (by omega) (by omega) 1 (2119 / 1000) (6 / 11) 2 (2 / 5) (1000 / 2119)
        (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hgt) hx_hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  · -- (4, 17): `g(13,4) ≥ 195`, `bhat ≥ 7759/3179`, `x0 ∈ [7/25, 3179/7759]`, `h = 2`!
    have hch1 : (3 * 4 - 2).choose 4 = 210 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (17 - 4 - 1).choose (4 - 1) = 220 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (195 : ℝ) (g_3k1_ge_of_strong (k := 4) (g_min := 195) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (7759 / 3179 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 17 4 (fun S => (ssum W.x S) ^ 4) / (lam 17 4 * W.d ^ 2) ≤ 18 / 35 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (7 / 25 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (18 / 35) (7 / 25) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 3179 / 7759 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (7759 / 3179) (18 / 35) 2 (7 / 25) (3179 / 7759)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (4, 18): `bhat ≥ 74647/36936`, `K ≤ 41/80`, `x0 ∈ [37/100, 36936/74647]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((18 - 4 - 1).choose (4 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((18 - 4 - 1).choose (4 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (74647 / 36936 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 18 4 (fun S => (ssum W.x S) ^ 4) / (lam 18 4 * W.d ^ 2) ≤ 41 / 80 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (37 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (41 / 80) (37 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 36936 / 74647 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (74647 / 36936) (41 / 80) 2 (37 / 100) (36936 / 74647)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (4, 19): `bhat ≥ 2333/1064`, `K ≤ 73/136`, `x0 ∈ [41/100, 1064/2333]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((19 - 4 - 1).choose (4 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((19 - 4 - 1).choose (4 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (2333 / 1064 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 19 4 (fun S => (ssum W.x S) ^ 4) / (lam 19 4 * W.d ^ 2) ≤ 73 / 136 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (41 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (73 / 136) (41 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1064 / 2333 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (2333 / 1064) (73 / 136) 2 (41 / 100) (1064 / 2333)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Finite cases `k = 5`, `20 < n < 25`: `(5,21), (5,22), (5,23), (5,24)`. -/
lemma mms_small_k5 {n : ℕ} (hn_lo : 20 < n) (hn_hi : n < 25)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose 4 ≤ (nonnegSets x 5).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup (k := 5) (by omega) (by omega) (by omega) x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- (5, 21): `g(16,5) ≥ 1180`, `bhat ≥ 1107760/475839`, `K ≤ 10/19`, `x0 ∈ [59/200, 475839/1107760]`, `h = 2`!
    have hch1 : (3 * 5 - 2).choose 5 = 1287 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (21 - 5 - 1).choose (5 - 1) = 1365 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (1180 : ℝ) (g_3k1_ge_of_strong (k := 5) (g_min := 1180) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (1107760 / 475839 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 21 5 (fun S => (ssum W.x S) ^ 4) / (lam 21 5 * W.d ^ 2) ≤ 10 / 19 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (59 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (10 / 19) (59 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 475839 / 1107760 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (1107760 / 475839) (10 / 19) 2 (59 / 200) (475839 / 1107760)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 22): `bhat ≥ 12709/6435`, `K ≤ 48/95`, `x0 ∈ [19/50, 6435/12709]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((22 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((22 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (12709 / 6435 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 22 5 (fun S => (ssum W.x S) ^ 4) / (lam 22 5 * W.d ^ 2) ≤ 48 / 95 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (19 / 50 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (48 / 95) (19 / 50) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 6435 / 12709 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (12709 / 6435) (48 / 95) 2 (19 / 50) (6435 / 12709)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 23): `bhat ≥ 2188/1035`, `K ≤ 18/35`, `x0 ∈ [83/200, 1035/2188]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((23 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((23 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (2188 / 1035 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 23 5 (fun S => (ssum W.x S) ^ 4) / (lam 23 5 * W.d ^ 2) ≤ 18 / 35 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (83 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (18 / 35) (83 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1035 / 2188 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (2188 / 1035) (18 / 35) 2 (83 / 200) (1035 / 2188)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 24): `bhat ≥ 195109/86670`, `K ≤ 41/77`, `x0 ∈ [11/25, 86670/195109]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((24 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((24 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (195109 / 86670 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 24 5 (fun S => (ssum W.x S) ^ 4) / (lam 24 5 * W.d ^ 2) ≤ 41 / 77 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (11 / 25 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (41 / 77) (11 / 25) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 86670 / 195109 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (195109 / 86670) (41 / 77) 2 (11 / 25) (86670 / 195109)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Finite cases `k = 6`, `24 < n < 30`: `(6,25), (6,26), (6,27), (6,28), (6,29)`. -/
lemma mms_small_k6 {n : ℕ} (hn_lo : 24 < n) (hn_hi : n < 30)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose 5 ≤ (nonnegSets x 6).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup (k := 6) (by omega) (by omega) (by omega) x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- (6, 25): `g(19,6) ≥ 7280`, `bhat ≥ 84386/37485`, `K ≤ 135/253`, `x0 ∈ [61/200, 37485/84386]`, `h = 2`!
    have hch1 : (3 * 6 - 2).choose 6 = 8008 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (25 - 6 - 1).choose (6 - 1) = 8568 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (7280 : ℝ) (g_3k1_ge_of_strong (k := 6) (g_min := 7280) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (84386 / 37485 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 25 6 (fun S => (ssum W.x S) ^ 4) / (lam 25 6 * W.d ^ 2) ≤ 135 / 253 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (61 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (135 / 253) (61 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 37485 / 84386 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (84386 / 37485) (135 / 253) 2 (61 / 200) (37485 / 84386)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 26): `bhat ≥ 108475/55809`, `K ≤ 95/184`, `x0 ∈ [37/100, 55809/108475]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((26 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((26 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (108475 / 55809 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 26 6 (fun S => (ssum W.x S) ^ 4) / (lam 26 6 * W.d ^ 2) ≤ 95 / 184 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (37 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (95 / 184) (37 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 55809 / 108475 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (108475 / 55809) (95 / 184) 2 (37 / 100) (55809 / 108475)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 27): `bhat ≥ 57083/27702`, `K ≤ 1/2`, `x0 ∈ [21/50, 27702/57083]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((27 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((27 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (57083 / 27702 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 27 6 (fun S => (ssum W.x S) ^ 4) / (lam 27 6 * W.d ^ 2) ≤ 1 / 2 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (21 / 50 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (1 / 2) (21 / 50) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 27702 / 57083 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (57083 / 27702) (1 / 2) 2 (21 / 50) (27702 / 57083)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 28): `bhat ≥ 5575/2562`, `K ≤ 67/130`, `x0 ∈ [87/200, 2562/5575]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((28 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((28 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (5575 / 2562 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 28 6 (fun S => (ssum W.x S) ^ 4) / (lam 28 6 * W.d ^ 2) ≤ 67 / 130 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (87 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (67 / 130) (87 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 2562 / 5575 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (5575 / 2562) (67 / 130) 2 (87 / 200) (2562 / 5575)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 29): closed purely by `91/200 < x0 ≤ 30537/69937`!
    have hC_pos : (0 : ℝ) < ((29 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((29 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (69937 / 30537 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 29 6 (fun S => (ssum W.x S) ^ 4) / (lam 29 6 * W.d ^ 2) ≤ 62 / 117 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (91 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (62 / 117) (91 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 30537 / 69937 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    linarith only [hx_lo, hx_hi]

/-- Main theorem: Manickam-Miklos-Singhi conjecture for all `k ≥ 1`, `n ≥ 4k`, and `0 ≤ ∑ x`. -/
lemma mms_all : ∀ (n k : ℕ), 1 ≤ k → 4 * k ≤ n →
    ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro k hk hn x hx
  by_cases hk1 : k = 1
  · subst hk1; exact mms_k1 (by omega) x hx
  by_cases hk2 : k = 2
  · subst hk2; exact mms_k2 (by omega) x hx
  by_cases hn4 : n = 4 * k
  · exact mms_of_dvd hk (by omega) ⟨4, by omega⟩ x hx
  by_cases hn5 : 5 * k ≤ n
  · exact mms_step_sub hk (by omega) (fun y hy => ih (n - k) (by omega) k hk (by omega) y hy) x hx
  by_cases hk7 : 7 ≤ k
  · exact prop_3_5 hk7 (by omega) (by omega) x hx
  by_cases hk4 : k ≤ 4
  · exact mms_small_k34 (by omega) hk4 (by omega) (by omega) x hx
  by_cases hk5 : k = 5
  · subst hk5; exact mms_small_k5 (by omega) (by omega) x hx
  · have hk6 : k = 6 := by omega
    subst hk6; exact mms_small_k6 (by omega) (by omega) x hx

end MMSProof

theorem OMA.rootSolution_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture :
    type_of% @ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture := by
  intro n k hk hn x hx
  exact MMSProof.mms_all n k hk hn x (le_of_eq hx.symm)

-- Step proof (proverF2s for @YevhenDiachenko0): the copied root theorem (it needs only 1 <= k and 4k <= n).
theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1.H2 :=
  fun n k hk hn _ _ x hx => OMA.rootSolution_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture n k (by omega) hn x hx
