import OMAReductions.R_arxiv_2608_04760_R2

/-!
# Reduction arxiv-2608.04760.R2.H2.R1

Credit: @gityosnax

Step H2 of arxiv-2608.04760.R2 (the case `l ≥ 2k - 2`, `a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture). Its proof
is an induction on `k = |A|` whose base and induction step use the bounds of the other three regimes for smaller
sets; since one step cannot use another, this file proves the small-diameter and boundary bounds itself (Lev 2000;
Wang and Tang, Contrib. Discrete Math. 2025; the proofs are reproduced below), takes the third regime as step H1
here, and passes all three to each further step as an explicit premise (the first conjunct-triple of each
statement below).

* H1: the third regime, `l ≥ 2k - 2` and `a_{k-2} < 2k - 4` (Wang and Tang, arXiv 2402.01471, Theorem G);
* H2: the base, this case for `8 ≤ k ≤ 11` (collision-cover certificates);
* H3: given the base through 11, this case for `k = 12, 13` (reconstruction certificates);
* H4: given the base through 13, this case for every `k ≥ 14` (the analytic induction).

The same split is used for step H4 of arxiv-2608.04760.R1 (reduction arxiv-2608.04760.R1.H4.R1), whose statement
is the same as this step's.
-/

namespace OMA.R_arxiv_2608_04760_R2_H2_R1

/-- The third regime: `l ≥ 2k - 2` with second largest element `a_{k-2} < 2k - 4`. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- The base: H4 for `8 ≤ k ≤ 11`, given the bounds of the other three regimes. -/
def H2 : Prop :=
  ((∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 11 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)

/-- H4 for `k = 12, 13`, given the other regimes and the base through 11. -/
def H3 : Prop :=
  ((∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 11 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 12 ≤ A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)

/-- The induction: H4 for every `k ≥ 14`, given the other regimes and the base through 13. -/
def H4 : Prop :=
  ((∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 14 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)

/-! ## The small-diameter bound (Lev 2000; the proof of step H1 of arxiv-2608.04760.R1) -/

namespace Step1
namespace H1Proof

lemma reflect_lt (l x a : ℕ) (hx : x < l) (ha : a < l) :
    (if a ≤ x then x - a else l + x - a) < l := by
  split_ifs <;> omega

lemma reflect_injective (l x a b : ℕ) (_hx : x < l) (ha : a < l)
    (hb : b < l)
    (h : (if a ≤ x then x - a else l + x - a) =
      (if b ≤ x then x - b else l + x - b)) : a = b := by
  split_ifs at h <;> omega

lemma reflect_fixed (l x a : ℕ) (ha : a < l)
    (h : (if a ≤ x then x - a else l + x - a) = a) :
    a ∈ ({x / 2, (l + x) / 2} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs at h with hax
  · left
    omega
  · right
    omega

lemma missing_pair_bound (A : Finset ℕ) (l x : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hx : 0 < x) (hxl : x < l)
    (hxS : x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hlxS : l + x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    2 * A.card ≤ l + 4 := by
  classical
  let B := A.erase l
  let f := fun a : ℕ => if a ≤ x then x - a else l + x - a
  have hB : ∀ a ∈ B, a < l := by
    intro a ha
    have haA := Finset.mem_of_mem_erase ha
    have hal := Finset.ne_of_mem_erase ha
    have hle := hA a haA
    omega
  have hf : (B.image f).card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact reflect_injective l x a b hxl (hB a ha) (hB b hb) hab
  have hu : B ∪ B.image f ⊆ Finset.range l := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_range.mpr (hB a ha)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (reflect_lt l x b hxl (hB b hb))
  have hi : B ∩ B.image f ⊆ ({x / 2, (l + x) / 2} : Finset ℕ) := by
    intro a ha
    obtain ⟨haB, haF⟩ := Finset.mem_inter.mp ha
    obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp haF
    have haA : a ∈ A := Finset.mem_of_mem_erase haB
    have hbA : b ∈ A := Finset.mem_of_mem_erase hbB
    have hbl := hB b hbB
    change (if b ≤ x then x - b else l + x - b) = a at hba
    have hab : a = b := by
      by_contra hab
      have hs := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset haA hbA hab
      by_cases hbx : b ≤ x
      · rw [if_pos hbx] at hba
        have he : a + b = x := by omega
        exact hxS (he ▸ hs)
      · rw [if_neg hbx] at hba
        have he : a + b = l + x := by omega
        exact hlxS (he ▸ hs)
    apply reflect_fixed l x a (hB a haB)
    simpa only [← hab] using hba
  have huc : (B ∪ B.image f).card ≤ l := by
    simpa only [Finset.card_range] using Finset.card_le_card hu
  have hic : (B ∩ B.image f).card ≤ 2 := by
    have htwo : ({x / 2, (l + x) / 2} : Finset ℕ).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le (x / 2) ({(l + x) / 2} : Finset ℕ)
    exact (Finset.card_le_card hi).trans htwo
  have hc := Finset.card_union_add_card_inter B (B.image f)
  have hbc : B.card = A.card - 1 := Finset.card_erase_of_mem hl
  rw [hf, hbc] at hc
  omega

lemma sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ Finset.Icc 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨habA, hne⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply Finset.mem_Icc.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

lemma missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ Finset.Icc 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := Finset.mem_Icc.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [Nat.zero_add, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [Nat.zero_add] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)

lemma missing_injective (A : Finset ℕ) (l : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hdense : l + 5 ≤ 2 * A.card) :
    Set.InjOn (fun s : ℕ => if s < l then s else s - l)
      ↑(Finset.Icc 1 (2 * l - 1) \ OMA.S_arxiv_2608_04760.restrictedSumset A) := by
  intro s hs t ht he
  obtain ⟨hsI, hsS⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htI, htS⟩ := Finset.mem_sdiff.mp ht
  have hsbound := Finset.mem_Icc.mp hsI
  have htbound := Finset.mem_Icc.mp htI
  have hpair : ∀ x : ℕ, 0 < x → x < l →
      x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A →
      l + x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A → False := by
    intro x hx hxl hxS hlxS
    have hb := missing_pair_bound A l x hl hA hx hxl hxS hlxS
    omega
  by_cases hsl : s < l
  · by_cases htl : t < l
    · simpa only [if_pos hsl, if_pos htl] using he
    · simp only [if_pos hsl, if_neg htl] at he
      have ht : l + s = t := by omega
      exact False.elim (hpair s (by omega) hsl hsS (by rwa [ht]))
  · by_cases htl : t < l
    · simp only [if_neg hsl, if_pos htl] at he
      have hs : l + t = s := by omega
      exact False.elim (hpair t (by omega) htl htS (by rwa [hs]))
    · simp only [if_neg hsl, if_neg htl] at he
      omega

lemma dense_bound (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l)
    (hdense : l + 5 ≤ 2 * A.card) :
    l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  classical
  let S := OMA.S_arxiv_2608_04760.restrictedSumset A
  let M := Finset.Icc 1 (2 * l - 1) \ S
  let H := Finset.range (l + 1) \ A
  have hM : M.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn (fun s : ℕ => if s < l then s else s - l)
    · intro s hs
      obtain ⟨hsI, hsS⟩ := Finset.mem_sdiff.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsS
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (hi.2.1.trans (Nat.lt_succ_self l)), hi.2.2⟩
    · exact missing_injective A l hl hA hdense
  have hsubA : A ⊆ Finset.range (l + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha))
  have hholes := Finset.card_sdiff_add_card_eq_card hsubA
  change H.card + A.card = (Finset.range (l + 1)).card at hholes
  rw [Finset.card_range] at hholes
  have hsums := Finset.card_sdiff_add_card_eq_card (sumset_subset A l hA)
  change M.card + S.card = (Finset.Icc 1 (2 * l - 1)).card at hsums
  rw [Nat.card_Icc] at hsums
  change l + A.card - 2 ≤ S.card
  omega

end H1Proof

theorem proved :
    ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  intro A l hk hkl h0 hl hA _hg hdense
  exact H1Proof.dense_bound A l (by omega) h0 hl hA hdense

end Step1

/-! ## The boundary-diameter bound (Wang and Tang 2025; the proof of step H2 of arxiv-2608.04760.R1) -/

namespace Step2
namespace H2Proof

lemma small_mod (n t s : ℕ) (ht : t < 2 * n) (_hs : s < n)
    (h : t % n = s) : t = s ∨ t = s + n := by
  by_cases hn : t < n
  · rw [Nat.mod_eq_of_lt hn] at h
    exact Or.inl h
  · have htn : n ≤ t := by omega
    have hsub : t - n < n := by omega
    rw [Nat.mod_eq_sub_mod htn, Nat.mod_eq_of_lt hsub] at h
    exact Or.inr (by omega)

lemma double_val {n : ℕ} [NeZero n] (x s : ZMod n) (h : x + x = s) :
    2 * x.val = s.val ∨ 2 * x.val = s.val + n := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_add] at hv
  have hx := ZMod.val_lt x
  simpa only [two_mul] using small_mod n (x.val + x.val) s.val
    (by omega) (ZMod.val_lt s) hv

lemma fixed_card_bound (n : ℕ) [NeZero n] (s : ZMod n) :
    (Finset.univ.filter (fun x : ZMod n => x + x = s)).card ≤ 2 - n % 2 := by
  classical
  let F := Finset.univ.filter (fun x : ZMod n => x + x = s)
  have hinj := ZMod.val_injective n
  by_cases hn : n % 2 = 0
  · rw [hn]
    change F.card ≤ 2
    apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
      (t := {s.val / 2, (s.val + n) / 2}) ?_ (by
        intro a ha b hb he
        exact hinj he)).trans Finset.card_le_two
    intro x hx
    have he := double_val x s (Finset.mem_filter.mp hx).2
    change x.val ∈ ({s.val / 2, (s.val + n) / 2} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hn1 : n % 2 = 1 := by omega
    rw [hn1]
    change F.card ≤ 1
    by_cases hs : s.val % 2 = 0
    · apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        (t := {s.val / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (Finset.mem_filter.mp hx).2
      change x.val ∈ ({s.val / 2} : Finset ℕ)
      simp only [Finset.mem_singleton]
      omega
    · apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        (t := {(s.val + n) / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (Finset.mem_filter.mp hx).2
      change x.val ∈ ({(s.val + n) / 2} : Finset ℕ)
      simp only [Finset.mem_singleton]
      omega

lemma cyclic_reflection (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    (∀ x : ZMod n, (if x ∈ B then (1 : ℤ) else 0) +
      (if s - x ∈ B then (1 : ℤ) else 0) = 1 +
      (if x + x = s then (1 : ℤ) else 0)) ∧
      ∃ x : ZMod n, x + x = s := by
  classical
  let C := B.image (fun x => s - x)
  let F := Finset.univ.filter (fun x : ZMod n => x + x = s)
  have hC : C.card = B.card := Finset.card_image_of_injective _
    (fun x y h => sub_right_injective h)
  have hi : B ∩ C ⊆ F := by
    intro x hx
    obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxC
    have hxy : x + y = s := by rw [← he]; abel
    have hsame := hs x hxB y hy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hsame] using hxy⟩
  have huc : (B ∪ C).card ≤ n := by
    simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_le_card (Finset.subset_univ (B ∪ C))
  have hic := Finset.card_le_card hi
  have hfc := fixed_card_bound n s
  change F.card ≤ 2 - n % 2 at hfc
  have hcount := Finset.card_union_add_card_inter B C
  rw [hC, hB] at hcount
  have heuc : (B ∪ C).card = n := by omega
  have heic : F.card ≤ (B ∩ C).card := by omega
  have heI : B ∩ C = F := Finset.eq_of_subset_of_card_le hi heic
  have heU : B ∪ C = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simpa only [Finset.card_univ, ZMod.card] using heuc.ge)
  have hmemC (x : ZMod n) : x ∈ C ↔ s - x ∈ B := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hsy : s - x = y := by rw [← he]; abel
      simpa only [hsy] using hy
    · intro hx
      exact Finset.mem_image.mpr ⟨s - x, hx, by abel⟩
  constructor
  · intro x
    have hu : x ∈ B ∨ s - x ∈ B := by
      rw [← hmemC, ← Finset.mem_union, heU]
      exact Finset.mem_univ x
    have hf : (x ∈ B ∧ s - x ∈ B) ↔ x + x = s := by
      rw [← hmemC, ← Finset.mem_inter, heI]
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  · have hpos : 0 < F.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

lemma three_missing (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s t u : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (ht : ∀ x ∈ B, ∀ y ∈ B, x + y = t → x = y)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x + y = u → x = y)
    (hst : s ≠ t) (hsu : s ≠ u) : t + t = u + u := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have hb (x : ZMod n) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f]
    split_ifs <;> omega
  obtain ⟨hrS, a, ha⟩ := cyclic_reflection n B hB s hs
  have hrT := (cyclic_reflection n B hB t ht).1
  have hrU := (cyclic_reflection n B hB u hu).1
  change ∀ x, f x + f (s - x) = 1 + if x + x = s then 1 else 0 at hrS
  change ∀ x, f x + f (t - x) = 1 + if x + x = t then 1 else 0 at hrT
  change ∀ x, f x + f (u - x) = 1 + if x + x = u then 1 else 0 at hrU
  have hsa : s - a = a := by rw [← ha]; abel
  have hfa : f a = 1 := by
    have hh := hrS a
    rw [hsa, if_pos ha] at hh
    omega
  have hft : f (t - a) = 0 := by
    have hh := hrT a
    rw [hfa, if_neg (by simpa only [ha] using hst)] at hh
    omega
  have hfu : f (u - a) = 0 := by
    have hh := hrU a
    rw [hfa, if_neg (by simpa only [ha] using hsu)] at hh
    omega
  have hftu : f (t - (u - a)) = 1 := by
    have hh := hrT (u - a)
    have hhbound := hb (t - (u - a))
    rw [hfu] at hh
    split_ifs at hh <;> omega
  have hfut : f (u - (t - a)) = 1 := by
    have hh := hrU (t - a)
    have hhbound := hb (u - (t - a))
    rw [hft] at hh
    split_ifs at hh <;> omega
  have hearg : s - (t - (u - a)) = u - (t - a) := by rw [← ha]; abel
  have he : (t - (u - a)) + (t - (u - a)) = s := by
    have hh := hrS (t - (u - a))
    rw [hearg, hftu, hfut] at hh
    split_ifs at hh with hhfix
    · exact hhfix
    · omega
  linear_combination he - ha

lemma cyclic_missing_bound (n : ℕ) [NeZero n] (B M : Finset (ZMod n))
    (hB : B.card = n / 2 + 1)
    (hM : ∀ s ∈ M, ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    M.card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨s, hs, t, ht, u, hu, hst, hsu, htu⟩ := Finset.two_lt_card.mp
    (by omega : 2 < M.card)
  have htu2 := three_missing n B hB s t u (hM s hs) (hM t ht) (hM u hu) hst hsu
  have hsu2 := three_missing n B hB t s u (hM t ht) (hM s hs) (hM u hu) hst.symm htu
  have hsub : ({s, t, u} : Finset (ZMod n)) ⊆
      Finset.univ.filter (fun x => x + x = u + u) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hsu2, htu2]
  have hcard : ({s, t, u} : Finset (ZMod n)).card = 3 := by
    simp [hst, hsu, htu]
  have hc1 := Finset.card_le_card hsub
  have hc2 := fixed_card_bound n (u + u)
  rw [hcard] at hc1
  omega

lemma sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ Finset.Icc 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨habA, hne⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply Finset.mem_Icc.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

lemma missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ Finset.Icc 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := Finset.mem_Icc.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [Nat.zero_add, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [Nat.zero_add] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)


lemma gap_count (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := Finset.range (l + 1) \ A
    R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
      l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := Finset.range (l + 1) \ A
  let L := H.filter (fun b => b ∉ R)
  let U := H.filter (fun b => l + b ∉ R)
  let M := Finset.Icc 1 (2 * l - 1) \ R
  have hH (b : ℕ) (hb : b ∈ H) : 0 < b ∧ b < l := by
    obtain ⟨hbI, hbA⟩ := Finset.mem_sdiff.mp hb
    have hbnd := Finset.mem_range.mp hbI
    have hb0 : b ≠ 0 := fun he => hbA (he ▸ h0)
    have hbl : b ≠ l := fun he => hbA (he ▸ hl)
    omega
  have heM : M = L ∪ U.image (fun b => l + b) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsI, hsR⟩ := Finset.mem_sdiff.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsR
      by_cases hsl : s < l
      · simp only [if_pos hsl] at hi
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, hsR⟩
      · simp only [if_neg hsl] at hi
        apply Finset.mem_union_right
        have he : l + (s - l) = s := by omega
        refine Finset.mem_image.mpr ⟨s - l, ?_, he⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, by rwa [he]⟩
    · intro hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨hsH, hsR⟩ := Finset.mem_filter.mp hs
        have hi := hH s hsH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hsR⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hbH, hbR⟩ := Finset.mem_filter.mp hb
        have hi := hH b hbH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hbR⟩
  have hd : Disjoint L (U.image (fun b => l + b)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hi := hH s (Finset.mem_filter.mp hs).1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ht
    omega
  have hcM : M.card = L.card + U.card := by
    rw [heM, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (add_right_injective l)]
  have heW : H.filter (fun b => b ∉ R ∧ l + b ∉ R) = L ∩ U := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_inter]
    tauto
  have heD : H.filter (fun b => b ∈ R ∧ l + b ∈ R) = H \ (L ∪ U) := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : L ∪ U ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hcD := Finset.card_sdiff_add_card_eq_card hsub
  have hcLU := Finset.card_union_add_card_inter L U
  have hcH := Finset.card_sdiff_add_card_eq_card (show A ⊆ Finset.range (l + 1) from
    fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha)))
  change H.card + A.card = (Finset.range (l + 1)).card at hcH
  rw [Finset.card_range] at hcH
  have hcR := Finset.card_sdiff_add_card_eq_card (sumset_subset A l hA)
  change M.card + R.card = (Finset.Icc 1 (2 * l - 1)).card at hcR
  rw [Nat.card_Icc] at hcR
  change R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
    l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card
  rw [heW, heD]
  omega

lemma cast_injective_below (n : ℕ) [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

lemma cyclic_image_card (A : Finset ℕ) (n : ℕ) [NeZero n]
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n) :
    ((A.erase n).image (fun a : ℕ => (a : ZMod n))).card = A.card - 1 := by
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hn]
  intro a ha b hb he
  have ha1 := hA a (Finset.mem_of_mem_erase ha)
  have ha2 := Finset.ne_of_mem_erase ha
  have hb1 := hA b (Finset.mem_of_mem_erase hb)
  have hb2 := Finset.ne_of_mem_erase hb
  exact cast_injective_below n (by omega) (by omega) he

lemma mem_cyclic_image (A : Finset ℕ) (n x : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hx : x < n) :
    (x : ZMod n) ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)) ↔ x ∈ A := by
  constructor
  · intro hh
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hh
    have ha1 := hA a (Finset.mem_of_mem_erase ha)
    have ha2 := Finset.ne_of_mem_erase ha
    have hae := cast_injective_below n (by omega : a < n) hx he
    exact hae ▸ Finset.mem_of_mem_erase ha
  · intro hh
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨by omega, hh⟩, rfl⟩

lemma nat_cyclic_missing (A : Finset ℕ) (n w : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hw : w < n)
    (hwR : w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hnwR : n + w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    ∀ x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
    ∀ y ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
      x + y = (w : ZMod n) → x = y := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have haA := Finset.mem_of_mem_erase ha
  have hbA := Finset.mem_of_mem_erase hb
  have han := hA a haA
  have hbn := hA b hbA
  have hane := Finset.ne_of_mem_erase ha
  have hbne := Finset.ne_of_mem_erase hb
  by_cases hab : a = b
  · exact congrArg Nat.cast hab
  · have hs := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset haA hbA hab
    have hv : (a + b) % n = w := by
      have hh := congrArg ZMod.val hxy
      simpa only [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hw] using hh
    rcases small_mod n (a + b) w (by omega) hw hv with he | he
    · exact False.elim (hwR (he ▸ hs))
    · exact False.elim (hnwR (by simpa only [he, Nat.add_comm w n] using hs))

lemma gap_bound (A : Finset ℕ) (n : ℕ) (hnpos : 0 < n)
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : A.card = n / 2 + 2) :
    ((Finset.range (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)).card ≤ 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let W := (Finset.range (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
  let B := (A.erase n).image (fun a : ℕ => (a : ZMod n))
  have hW (w : ℕ) (hw : w ∈ W) : w < n := by
    obtain ⟨hh, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hi, ha⟩ := Finset.mem_sdiff.mp hh
    have hi' := Finset.mem_range.mp hi
    have hne : w ≠ n := fun he => ha (he ▸ hn)
    omega
  have hcB : B.card = n / 2 + 1 := by
    dsimp [B]
    rw [cyclic_image_card A n hn hA, hd]
    omega
  have hcW : (W.image (fun a : ℕ => (a : ZMod n))).card = W.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact cast_injective_below n (hW a ha) (hW b hb) he
  have hh := cyclic_missing_bound n B (W.image (fun a : ℕ => (a : ZMod n))) hcB (by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
    exact nat_cyclic_missing A n w hA (hW w hw) hw1 hw2)
  rwa [hcW] at hh

lemma odd_diameter_bound (A : Finset ℕ) (n : ℕ) (hk : 7 < A.card)
    (h0 : 0 ∈ A) (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : n + 3 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hnpos : 0 < n := by omega
  have hc := gap_count A n hnpos h0 hn hA
  have hw := gap_bound A n hnpos hn hA (by omega)
  dsimp only at hc
  omega

lemma periodic_gcd (n h : ℕ) (f : ZMod n → ℤ)
    (hp : Function.Periodic f (h : ZMod n)) :
    Function.Periodic f (n.gcd h : ZMod n) := by
  have he : (n.gcd h : ZMod n) = (n.gcdB h : ℤ) • (h : ZMod n) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab n h)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
      zero_mul, mul_zero, zero_add, zsmul_eq_mul, mul_comm] using hh
  rw [he]
  exact hp.zsmul (n.gcdB h)

lemma periodic_residue (n q : ℕ) [NeZero n] (f : ZMod n → ℤ)
    (hp : Function.Periodic f (q : ZMod n)) (x y : ZMod n)
    (he : x.val % q = y.val % q) : f x = f y := by
  have hv (z : ZMod n) : f z = f (z.val % q : ZMod n) := by
    have hz : z = (z.val % q : ZMod n) + (z.val / q) • (q : ZMod n) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add,
        Nat.mul_comm (z.val / q) q, Nat.mod_add_div, ZMod.natCast_zmod_val]
    conv_lhs => rw [hz]
    exact hp.nsmul (z.val / q) (z.val % q : ZMod n)
  rw [hv x, hv y, he]

lemma even_double_roots (m : ℕ) [NeZero (2 * m)] (a x : ZMod (2 * m)) :
    x + x = a + a ↔ x = a ∨ x = a + (m : ZMod (2 * m)) := by
  have hm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  constructor
  · intro he
    have hh : (x - a) + (x - a) = 0 := by linear_combination he
    have hv := double_val (x - a) 0 hh
    simp only [ZMod.val_zero, Nat.zero_add] at hv
    rcases hv with hv | hv
    · left
      have hhval : (x - a).val = 0 := by omega
      have hhzero : x - a = 0 := by
        apply ZMod.val_injective (2 * m)
        simpa only [ZMod.val_zero] using hhval
      exact sub_eq_zero.mp hhzero
    · right
      have hhval : (x - a).val = m := by omega
      have hhcast : x - a = (m : ZMod (2 * m)) := by
        rw [← ZMod.natCast_zmod_val (x - a), hhval]
      linear_combination hhcast
  · rintro (rfl | rfl)
    · rfl
    · linear_combination hm

lemma even_translation (m : ℕ) [NeZero (2 * m)] (B : Finset (ZMod (2 * m)))
    (hB : B.card = m + 1) (u v : ZMod (2 * m))
    (hu : ∀ x ∈ B, ∀ y ∈ B, x + y = u + u → x = y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x + y = v + v → x = y) :
    let f := fun x => if x ∈ B then (1 : ℤ) else 0
    (∀ x, f (x + (v + v - (u + u))) - f x =
      (if x + x = (u + u - v) + (u + u - v) then 1 else 0) -
      (if x + x = u + u then 1 else 0)) ∧
    Function.Periodic (fun x => f (x + (m : ZMod (2 * m))) - f x)
      (v + v - (u + u)) := by
  classical
  let f := fun x => if x ∈ B then (1 : ℤ) else 0
  have hc : B.card = (2 * m) / 2 + 1 := by omega
  have hru := (cyclic_reflection (2 * m) B hc (u + u) hu).1
  have hrv := (cyclic_reflection (2 * m) B hc (v + v) hv).1
  have he (x : ZMod (2 * m)) : f (x + (v + v - (u + u))) - f x =
      (if x + x = (u + u - v) + (u + u - v) then 1 else 0) -
      (if x + x = u + u then 1 else 0) := by
    have hh1 := hru x
    have hh2 := hrv (u + u - x)
    have harg : v + v - (u + u - x) = x + (v + v - (u + u)) := by abel
    have hfix : (u + u - x) + (u + u - x) = v + v ↔
        x + x = (u + u - v) + (u + u - v) := by
      constructor <;> intro h <;> linear_combination -h
    simp only [harg, hfix] at hh2
    change f x + f (u + u - x) = _ at hh1
    change f (u + u - x) + f (x + (v + v - (u + u))) = _ at hh2
    omega
  refine ⟨he, ?_⟩
  intro x
  have hm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hh1 := he x
  have hh2 := he (x + (m : ZMod (2 * m)))
  have hdbl : (x + (m : ZMod (2 * m))) + (x + m) = x + x := by
    linear_combination hm
  rw [hdbl] at hh2
  have harg : x + (m : ZMod (2 * m)) + (v + v - (u + u)) =
      x + (v + v - (u + u)) + m := by abel
  rw [harg] at hh2
  change f (x + (v + v - (u + u)) + m) - f (x + (v + v - (u + u))) =
    f (x + m) - f x
  omega

lemma support_same_fiber {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] (f : G → ℤ) (ψ : G →+ K) (h a u z : G)
    (hh : ψ h = 0)
    (hd : ∀ x, f (x + h) - f x =
      (if x = a ∨ x = a + z then 1 else 0) -
      (if x = u ∨ x = u + z then 1 else 0)) :
    ψ a = ψ u ∨ ψ (a + z) = ψ u := by
  classical
  by_contra hc
  have hn1 : ψ a ≠ ψ u := fun he => hc (Or.inl he)
  have hn2 : ψ (a + z) ≠ ψ u := fun he => hc (Or.inr he)
  let C := Finset.univ.filter (fun x => ψ x = ψ u)
  have hsum : ∑ x ∈ C, f (x + h) = ∑ x ∈ C, f x := by
    apply Finset.sum_bij (fun x _ => x + h)
    · intro x hx
      have hx1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx1, hh]⟩
    · intro x hx y hy he
      exact add_right_cancel he
    · intro y hy
      refine ⟨y - h, ?_, by abel⟩
      have hy1 := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy1, hh]⟩
    · intro x hx
      rfl
  have hz : ∑ x ∈ C, (f (x + h) - f x) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have he : ∑ x ∈ C, (f (x + h) - f x) =
      -(∑ x ∈ C, if x = u ∨ x = u + z then (1 : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxc := (Finset.mem_filter.mp hx).2
    have hne : ¬(x = a ∨ x = a + z) := by
      rintro (rfl | rfl)
      · exact hn1 hxc
      · exact hn2 hxc
    rw [hd x, if_neg hne, zero_sub]
  rw [he, Finset.sum_boole] at hz
  have hpos : 0 < (C.filter (fun x => x = u ∨ x = u + z)).card := by
    apply Finset.card_pos.mpr
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩, Or.inl rfl⟩⟩
  omega

lemma even_orbit_odd (m d : ℕ) [NeZero (2 * m)]
    (hdpos : 0 < d) (hdm : d < m) (f : ZMod (2 * m) → ℤ)
    (u : ZMod (2 * m))
    (hd : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = u - (d : ZMod (2 * m)) ∨ x = u - d + m then 1 else 0) -
      (if x = u ∨ x = u + m then 1 else 0)) :
    ((2 * m) / (2 * m).gcd (2 * d)) % 2 = 1 ∧
      3 ≤ (2 * m) / (2 * m).gcd (2 * d) := by
  let q := (2 * m).gcd (2 * d)
  let r := (2 * m) / q
  have hmpos : 0 < m := by omega
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left _ (by omega)
  have hqn : q ∣ 2 * m := Nat.gcd_dvd_left _ _
  have hqh : q ∣ 2 * d := Nat.gcd_dvd_right _ _
  have hqr : q * r = 2 * m := by
    dsimp [r]
    exact Nat.mul_div_cancel' hqn
  have hqg : q = 2 * m.gcd d := Nat.gcd_mul_left 2 m d
  have hqle : q ≤ 2 * d := Nat.le_of_dvd (by omega) hqh
  have hrgt : 1 < r := by nlinarith
  have hrodd : r % 2 = 1 := by
    by_contra hodd
    have heven : r = 2 * (r / 2) := by omega
    have hqm : q ∣ m := by
      refine ⟨r / 2, ?_⟩
      nlinarith [hqr]
    let ψ := ZMod.castHom hqn (ZMod q)
    have hψh : ψ (2 * d : ℕ) = 0 := by
      simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff (2 * d) q).mpr hqh
    have hψm : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hqm
    have hs := support_same_fiber f ψ.toAddMonoidHom (2 * d : ℕ)
      (u - (d : ZMod (2 * m))) u (m : ℕ) hψh hd
    have hψd : (d : ZMod q) = 0 := by
      rcases hs with hs | hs
      · change ψ (u - d) = ψ u at hs
        simp only [map_sub, map_natCast] at hs
        linear_combination -hs
      · change ψ (u - d + m) = ψ u at hs
        simp only [map_add, map_sub, map_natCast, hψm, add_zero] at hs
        linear_combination -hs
    have hqd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp hψd
    have hqgcd : q ∣ m.gcd d := Nat.dvd_gcd hqm hqd
    have hgpos : 0 < m.gcd d := Nat.gcd_pos_of_pos_left _ hmpos
    have hle := Nat.le_of_dvd hgpos hqgcd
    omega
  change r % 2 = 1 ∧ 3 ≤ r
  exact ⟨hrodd, by omega⟩

lemma residue_add {n q : ℕ} [NeZero n] (hqn : q ∣ n) (x y : ZMod n) :
    (x + y).val % q = (x.val + y.val) % q := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hqn]

lemma residue_natCast {n q : ℕ} (hqn : q ∣ n) (x : ℕ) :
    (x : ZMod n).val % q = x % q := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hqn]

lemma residue_class_card (n q c : ℕ) [NeZero n] (hq : 0 < q)
    (hqn : q ∣ n) (hc : c < q) :
    (Finset.univ.filter (fun x : ZMod n => x.val % q = c)).card = n / q := by
  classical
  let S := (Finset.range (n / q)).image (fun i : ℕ => ((c + q * i : ℕ) : ZMod n))
  have hn : q * (n / q) = n := Nat.mul_div_cancel' hqn
  have hlt (i : ℕ) (hi : i < n / q) : c + q * i < n := by nlinarith
  have he : Finset.univ.filter (fun x : ZMod n => x.val % q = c) = S := by
    ext x
    constructor
    · intro hx
      have hr := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨x.val / q, Finset.mem_range.mpr ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith [ZMod.val_lt x])
      · rw [← hr, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hival := hlt i (Finset.mem_range.mp hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt hival]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hnateq := cast_injective_below n (hlt i (Finset.mem_range.mp hi))
    (hlt j (Finset.mem_range.mp hj)) hij
  nlinarith

lemma reflection_count (n : ℕ) [NeZero n] (B C : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (hC : ∀ x, x ∈ C ↔ s - x ∈ C) :
    2 * (C.filter (fun x => x ∈ B)).card = C.card +
      (C.filter (fun x => x + x = s)).card := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have he : ∑ x ∈ C, f (s - x) = ∑ x ∈ C, f x := by
    apply Finset.sum_bij (fun x _ => s - x)
    · intro x hx
      exact (hC x).mp hx
    · intro x hx y hy he
      exact sub_right_injective he
    · intro y hy
      refine ⟨s - y, (hC y).mp hy, ?_⟩
      abel
    · intro x hx
      rfl
  have hh := Finset.sum_congr (s₁ := C) (s₂ := C) rfl
    (fun x _ => (cyclic_reflection n B hB s hs).1 x)
  change (∑ x ∈ C, (f x + f (s - x))) = _ at hh
  rw [Finset.sum_add_distrib, he] at hh
  simp only [f, Finset.sum_boole, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  omega

lemma residue_add_multiple {n q : ℕ} [NeZero n] (hqn : q ∣ n)
    (x : ZMod n) (d : ℕ) (hd : q ∣ d) :
    (x + (d : ZMod n)).val % q = x.val % q := by
  rw [residue_add hqn, Nat.add_mod, residue_natCast hqn,
    Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

lemma residue_sub_multiple {n q : ℕ} [NeZero n] (hqn : q ∣ n)
    (x : ZMod n) (d : ℕ) (hd : q ∣ d) :
    (x - (d : ZMod n)).val % q = x.val % q := by
  have hh := residue_add_multiple hqn (x - (d : ZMod n)) d hd
  rw [sub_add_cancel] at hh
  exact hh.symm

lemma same_mod_half (t a b : ℕ) (ht : 0 < t) (ha : a < 2 * t)
    (hb : b < 2 * t) (he : a % t = b % t) :
    a = b ∨ a = (b + t) % (2 * t) := by
  have ha' := small_mod t a (a % t) ha (Nat.mod_lt _ ht) rfl
  have hb' := small_mod t b (b % t) hb (Nat.mod_lt _ ht) rfl
  rw [he] at ha'
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · left; omega
  · right
    have hle : 2 * t ≤ b + t := by omega
    have hlt : b + t - 2 * t < 2 * t := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
    omega
  · right
    rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt b ht; omega)]
    omega
  · left; omega

lemma even_half_period (m d t : ℕ) [NeZero (2 * m)]
    (ht : 0 < t) (hq : (2 * m).gcd (2 * d) = 2 * t)
    (hmrem : m % (2 * t) = t) (f : ZMod (2 * m) → ℤ)
    (u : ZMod (2 * m))
    (hg : Function.Periodic (fun x => f (x + (m : ZMod (2 * m))) - f x)
      (2 * d : ℕ))
    (hu : f u = f (u + (m : ZMod (2 * m)))) :
    ∀ x, x.val % t = u.val % t → f (x + (m : ZMod (2 * m))) = f x := by
  let g := fun x : ZMod (2 * m) => f (x + (m : ZMod (2 * m))) - f x
  have hgq : Function.Periodic g (2 * t : ℕ) := by
    simpa only [hq] using periodic_gcd (2 * m) (2 * d) g hg
  have hqn : 2 * t ∣ 2 * m := hq ▸ Nat.gcd_dvd_left (2 * m) (2 * d)
  have htm : t ∣ 2 * t := dvd_mul_left t 2
  have hgu : g u = 0 := by dsimp [g]; omega
  have hgum : g (u + (m : ZMod (2 * m))) = 0 := by
    have harg : u + (m : ZMod (2 * m)) + m = u := by
      have hh : (m : ZMod (2 * m)) + m = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      linear_combination hh
    dsimp [g]
    rw [harg]
    omega
  intro x hx
  have ha : x.val % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
  have hb : u.val % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
  have he : (x.val % (2 * t)) % t = (u.val % (2 * t)) % t := by
    simpa only [Nat.mod_mod_of_dvd _ htm] using hx
  have hum : (u + (m : ZMod (2 * m))).val % (2 * t) =
      (u.val % (2 * t) + t) % (2 * t) := by
    rw [residue_add hqn, Nat.add_mod, residue_natCast hqn, hmrem]
  have hgx : g x = 0 := by
    rcases same_mod_half t _ _ ht ha hb he with he | he
    · exact (periodic_residue (2 * m) (2 * t) g hgq x u he).trans hgu
    · rw [← hum] at he
      exact (periodic_residue (2 * m) (2 * t) g hgq x (u + m) he).trans hgum
  dsimp [g] at hgx
  omega

lemma even_constant_classes (m d t : ℕ) [NeZero (2 * m)]
    (hq : (2 * m).gcd (2 * d) = 2 * t) (htm : t ∣ m) (htd : t ∣ d)
    (f : ZMod (2 * m) → ℤ) (u : ZMod (2 * m))
    (hd : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = u - (d : ZMod (2 * m)) ∨ x = u - d + m then 1 else 0) -
      (if x = u ∨ x = u + m then 1 else 0)) :
    ∀ x y, x.val % (2 * t) = y.val % (2 * t) →
      x.val % t ≠ u.val % t → f x = f y := by
  classical
  let F := fun x : ZMod (2 * m) => if x.val % t = u.val % t then (0 : ℤ) else f x
  have htn : t ∣ 2 * m := dvd_mul_of_dvd_right htm 2
  have hth : t ∣ 2 * d := dvd_mul_of_dvd_right htd 2
  have hu1 : (u - (d : ZMod (2 * m))).val % t = u.val % t :=
    residue_sub_multiple htn u d htd
  have hu2 : (u - (d : ZMod (2 * m)) + m).val % t = u.val % t := by
    rw [residue_add_multiple htn _ m htm, hu1]
  have hu3 : (u + (m : ZMod (2 * m))).val % t = u.val % t :=
    residue_add_multiple htn u m htm
  have hFp : Function.Periodic F (2 * d : ℕ) := by
    intro x
    have hshift := residue_add_multiple htn x (2 * d) hth
    dsimp [F]
    rw [hshift]
    by_cases hx : x.val % t = u.val % t
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      have hn1 : ¬(x = u - (d : ZMod (2 * m)) ∨ x = u - d + m) := by
        rintro (rfl | rfl)
        · exact hx hu1
        · exact hx hu2
      have hn2 : ¬(x = u ∨ x = u + (m : ZMod (2 * m))) := by
        rintro (rfl | rfl)
        · exact hx rfl
        · exact hx hu3
      have hh := hd x
      rw [if_neg hn1, if_neg hn2] at hh
      omega
  have hFq : Function.Periodic F (2 * t : ℕ) := by
    simpa only [hq] using periodic_gcd (2 * m) (2 * d) F hFp
  intro x y hxy hx
  have hxy' : x.val % t = y.val % t := by
    have hh := congrArg (fun a => a % t) hxy
    simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2)] using hh
  have hy : y.val % t ≠ u.val % t := by rwa [← hxy']
  have hh := periodic_residue (2 * m) (2 * t) F hFq x y hxy
  simpa only [F, if_neg hx, if_neg hy] using hh

lemma residue_eq_cast {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n)
    (x y : ZMod n) : x.val % q = y.val % q ↔
      ZMod.castHom hqn (ZMod q) x = ZMod.castHom hqn (ZMod q) y := by
  have hv (z : ZMod n) : (ZMod.castHom hqn (ZMod q) z).val = z.val % q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast]
  constructor
  · intro he
    apply ZMod.val_injective q
    rwa [hv, hv]
  · intro he
    have hh := congrArg ZMod.val he
    rwa [hv, hv] at hh

lemma center_class_count (m q : ℕ) [NeZero (2 * m)] [NeZero q]
    (hqn : q ∣ 2 * m) (B : Finset (ZMod (2 * m)))
    (hB : B.card = m + 1) (a : ZMod (2 * m))
    (ha : ∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y) :
    2 * ((Finset.univ.filter (fun x : ZMod (2 * m) => x.val % q = a.val % q)).filter
      (fun x => x ∈ B)).card = (2 * m) / q + if q ∣ m then 2 else 1 := by
  classical
  let C := Finset.univ.filter (fun x : ZMod (2 * m) => x.val % q = a.val % q)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmpos : 0 < m := by have := NeZero.ne (2 * m); omega
  let ψ := ZMod.castHom hqn (ZMod q)
  have hC : ∀ x, x ∈ C ↔ a + a - x ∈ C := by
    intro x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [residue_eq_cast hqn, residue_eq_cast hqn]
    change ψ x = ψ a ↔ ψ (a + a - x) = ψ a
    simp only [map_sub, map_add]
    constructor <;> intro hh <;> linear_combination -hh
  have hshift : (a + (m : ZMod (2 * m))).val % q = a.val % q ↔ q ∣ m := by
    rw [residue_eq_cast hqn]
    change ψ (a + (m : ZMod (2 * m))) = ψ a ↔ q ∣ m
    rw [map_add, map_natCast, add_eq_left, ZMod.natCast_eq_zero_iff]
  have hane : a ≠ a + (m : ZMod (2 * m)) := by
    intro he
    have hz : (m : ZMod (2 * m)) = 0 := by linear_combination -he
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hh
    omega
  have hF : (C.filter (fun x => x + x = a + a)).card = if q ∣ m then 2 else 1 := by
    by_cases hqm : q ∣ m
    · rw [if_pos hqm]
      have he : C.filter (fun x => x + x = a + a) = {a, a + (m : ZMod (2 * m))} := by
        ext x
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
          even_double_roots, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun hh => hh.2
        · rintro (rfl | rfl)
          · exact ⟨rfl, Or.inl rfl⟩
          · exact ⟨hshift.mpr hqm, Or.inr rfl⟩
      rw [he]
      simp [hane]
    · rw [if_neg hqm]
      have he : C.filter (fun x => x + x = a + a) = {a} := by
        ext x
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
          even_double_roots, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact False.elim (hqm (hshift.mp hx))
        · rintro rfl
          exact ⟨rfl, Or.inl rfl⟩
      rw [he, Finset.card_singleton]
  have hc := reflection_count (2 * m) B C (by omega) (a + a) ha hC
  have hcc : C.card = (2 * m) / q :=
    residue_class_card (2 * m) q (a.val % q) hqpos hqn (Nat.mod_lt _ hqpos)
  rw [hcc, hF] at hc
  exact hc

lemma paired_card (m : ℕ) [NeZero (2 * m)] (P : Finset (ZMod (2 * m)))
    (hp : ∀ x, x ∈ P ↔ x + (m : ZMod (2 * m)) ∈ P) :
    P.card = 2 * ((Finset.range m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P)).card := by
  classical
  let E := (Finset.range m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P)
  let L := E.image (fun x : ℕ => (x : ZMod (2 * m)))
  let U := E.image (fun x : ℕ => ((x + m : ℕ) : ZMod (2 * m)))
  have hm : 0 < m := by have := NeZero.ne (2 * m); omega
  have hE (x : ℕ) (hx : x ∈ E) : x < m :=
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have he : P = L ∪ U := by
    ext z
    constructor
    · intro hz
      have hzlt := ZMod.val_lt z
      by_cases hzlo : z.val < m
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzlo, by
          simpa only [ZMod.natCast_zmod_val] using hz⟩
      · have hsub : z.val - m < m := by omega
        have hsum : z.val - m + m = z.val := by omega
        have hzcast : ((z.val - m : ℕ) : ZMod (2 * m)) + m = z := by
          rw [← Nat.cast_add, hsum, ZMod.natCast_zmod_val]
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨z.val - m, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub,
            (hp _).mpr (by rwa [hzcast])⟩
        · rw [hsum, ZMod.natCast_zmod_val]
    · intro hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hx).2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [Nat.cast_add]
        exact (hp _).mp (Finset.mem_filter.mp hx).2
  have hd : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro z hzL hzU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hzU
    have hxlt := hE x hx
    have hylt := hE y hy
    have hnat := cast_injective_below (2 * m) (by omega : y + m < 2 * m)
      (by omega : x < 2 * m) he
    omega
  have hL : L.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact cast_injective_below (2 * m) (by have := hE x hx; omega)
      (by have := hE y hy; omega) he
  have hU : U.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hnat := cast_injective_below (2 * m) (by have := hE x hx; omega : x + m < 2 * m)
      (by have := hE y hy; omega : y + m < 2 * m) he
    omega
  change P.card = 2 * E.card
  calc
    P.card = L.card + U.card := by rw [he, Finset.card_union_of_disjoint hd]
    _ = 2 * E.card := by rw [hL, hU]; omega

lemma doubled_sum_mem (A : Finset ℕ) (m x y : ℕ)
    (hx : x < m) (hy : y < m) (hne : x ≠ y)
    (hxA : x ∈ A) (hxmA : x + m ∈ A) (hyA : y ∈ A) (hymA : y + m ∈ A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) :
    x + y ∈ A := by
  by_contra hh
  apply hD (x + y) (by omega) hh
  · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxA hyA hne
  · have hs := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxmA hymA
      (by omega : x + m ≠ y + m)
    have he : x + m + (y + m) = 2 * m + (x + y) := by omega
    exact he ▸ hs

lemma cyclic_period_from_lower (A : Finset ℕ) (m : ℕ) [NeZero (2 * m)]
    (hA : ∀ a ∈ A, a ≤ 2 * m)
    (hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A)) :
    ∀ x : ZMod (2 * m),
      x ∈ (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m))) ↔
      x + m ∈ (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m))) := by
  intro x
  have hxlt := ZMod.val_lt x
  have hx : x = (x.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val x).symm
  by_cases hlo : x.val < m
  · rw [hx, ← Nat.cast_add, mem_cyclic_image A (2 * m) x.val hA hxlt,
      mem_cyclic_image A (2 * m) (x.val + m) hA (by omega)]
    exact hp x.val hlo
  · have hsub : x.val - m < m := by omega
    have hsum : x.val - m + m = x.val := by omega
    have he : (x.val : ZMod (2 * m)) + m = ((x.val - m : ℕ) : ZMod (2 * m)) := by
      have hh : x.val + m = (x.val - m) + 2 * m := by omega
      rw [← Nat.cast_add, hh, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hx, he, mem_cyclic_image A (2 * m) x.val hA hxlt,
      mem_cyclic_image A (2 * m) (x.val - m) hA (by omega)]
    simpa only [hsum] using (hp (x.val - m) hsub).symm

lemma periodic_no_double_impossible (A : Finset ℕ) (m : ℕ) (hm : 6 ≤ m)
    (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  let E := (Finset.range m).filter (fun a => a ∈ A)
  let C := E.image (fun a : ℕ => (a : ZMod m))
  have hE (a : ℕ) (ha : a ∈ E) : a < m ∧ a ∈ A := by
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    exact ⟨Finset.mem_range.mp ha1, ha2⟩
  have hCB : B.card = m + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  have hEB : ((Finset.range m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ B)) = E := by
    apply Finset.filter_congr
    intro x hx
    exact mem_cyclic_image A (2 * m) x hA (by have := Finset.mem_range.mp hx; omega)
  have h2E : 2 * E.card = m + 1 := by
    have hh := paired_card m B (cyclic_period_from_lower A m hA hp)
    rw [hCB, hEB] at hh
    exact hh.symm
  have hCC : C.card = E.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact cast_injective_below m (hE a ha).1 (hE b hb).1 he
  have hCdense : C.card = m / 2 + 1 := by omega
  have hmiss : ∀ s ∈ Finset.univ \ C, ∀ x ∈ C, ∀ y ∈ C, x + y = s → x = y := by
    intro s hs x hx y hy hxy
    have hsnot := (Finset.mem_sdiff.mp hs).2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    by_cases hab : a = b
    · exact congrArg Nat.cast hab
    · have ha1 := hE a ha
      have hb1 := hE b hb
      have hsA := doubled_sum_mem A m a b ha1.1 hb1.1 hab ha1.2
        ((hp a ha1.1).mp ha1.2) hb1.2 ((hp b hb1.1).mp hb1.2) hD
      let z := (a + b) % m
      have hz : z < m := Nat.mod_lt _ (by omega)
      have hzA : z ∈ A := by
        rcases small_mod m (a + b) z (by omega) hz rfl with he | he
        · exact he ▸ hsA
        · exact (hp z hz).mpr (he ▸ hsA)
      have hzE : z ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hzA⟩
      have hcast : (z : ZMod m) = (a : ZMod m) + b := by simp [z, Nat.cast_add]
      exact False.elim (hsnot (Finset.mem_image.mpr ⟨z, hzE, hcast.trans hxy⟩))
  have hmisscard := cyclic_missing_bound m C (Finset.univ \ C) hCdense hmiss
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  rw [Finset.card_univ, ZMod.card] at htotal
  omega

lemma natural_class_card (A : Finset ℕ) (n q c : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) :
    ((Finset.univ.filter (fun x : ZMod n => x.val % q = c)).filter
      (fun x => x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)))).card =
    ((Finset.range n).filter (fun a => a % q = c ∧ a ∈ A)).card := by
  classical
  let E := (Finset.range n).filter (fun a => a % q = c ∧ a ∈ A)
  have he : E.image (fun a : ℕ => (a : ZMod n)) =
      (Finset.univ.filter (fun x : ZMod n => x.val % q = c)).filter
      (fun x => x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
      have hal := Finset.mem_range.mp ha1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [ZMod.val_natCast_of_lt hal] using ha2⟩,
        (mem_cyclic_image A n a hA hal).mpr ha3⟩
    · intro hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hxrem := (Finset.mem_filter.mp hx1).2
      refine Finset.mem_image.mpr ⟨x.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x), hxrem, ?_⟩, ZMod.natCast_zmod_val x⟩
      exact (mem_cyclic_image A n x.val hA (ZMod.val_lt x)).mp
        (by simpa only [ZMod.natCast_zmod_val] using hx2)
  rw [← he]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact cast_injective_below n (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab

lemma indicator_membership {α : Type*} [DecidableEq α] (B : Finset α) (x y : α)
    (h : (if x ∈ B then (1 : ℤ) else 0) = (if y ∈ B then (1 : ℤ) else 0)) :
    x ∈ B ↔ y ∈ B := by
  split_ifs at h <;> simp_all

lemma three_mod (t p x : ℕ) (ht : 0 < t) (hx : x < 3 * t)
    (he : x % t = p) : x = p ∨ x = p + t ∨ x = p + 2 * t := by
  have hq : x / t < 3 := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  have hh := Nat.mod_add_div x t
  rw [he] at hh
  interval_cases h : x / t <;> omega

lemma mod_double_class (t p x : ℕ) (ht : 0 < t) (hp : p < t)
    (hx : x % t = p) : x % (2 * t) = p ∨ x % (2 * t) = p + t := by
  have hlt := Nat.mod_lt x (by omega : 0 < 2 * t)
  have hmod : x % (2 * t) % t = p := by
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2)]
  exact small_mod t _ p hlt hp hmod

lemma same_class_sum (t p x y : ℕ) (ht : 0 < t) (hp : p < t)
    (hx : x % t = p) (hxy : x % (2 * t) = y % (2 * t)) :
    (x + y) % (2 * t) = 2 * p := by
  rw [Nat.add_mod, ← hxy]
  rcases mod_double_class t p x ht hp hx with hh | hh
  · rw [hh, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hh]
    have he : p + t + (p + t) = 2 * p + 2 * t := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma full_zero_no_double_impossible (A : Finset ℕ) (m t r p : ℕ)
    (ht : 0 < t) (hp : 0 < p) (hpt : p < t) (hr : 3 ≤ r) (hm : m = t * r)
    (hEcard : 2 * ((Finset.range m).filter (fun x => x % t = p ∧ x ∈ A)).card = r + 1)
    (hpair : ∀ x, x < m → x % t = p → (x ∈ A ↔ x + m ∈ A))
    (hfull : ∀ x, x < 2 * m → x % (2 * t) = 0 → x ∈ A)
    (hempty : ∀ x, x < 2 * m → x % (2 * t) = 2 * p → x ∉ A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  let E := (Finset.range m).filter (fun x => x % t = p ∧ x ∈ A)
  have hi (x : ℕ) (hx : x ∈ E) : x < m ∧ x % t = p ∧ x ∈ A := by
    obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
    exact ⟨Finset.mem_range.mp hx1, hx2, hx3⟩
  have hinj : Set.InjOn (fun x => x % (2 * t)) (E : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne
    have hxi := hi x hx
    have hyi := hi y hy
    have hs := doubled_sum_mem A m x y hxi.1 hyi.1 hne hxi.2.2
      ((hpair x hxi.1 hxi.2.1).mp hxi.2.2) hyi.2.2
      ((hpair y hyi.1 hyi.2.1).mp hyi.2.2) hD
    exact hempty (x + y) (by omega) (same_class_sum t p x y ht hpt hxi.2.1 hxy) hs
  have hE2 : E.card ≤ 2 := by
    apply (Finset.card_le_card_of_injOn (fun x => x % (2 * t))
      (t := {p, p + t}) ?_ hinj).trans Finset.card_le_two
    intro x hx
    change x % (2 * t) ∈ ({p, p + t} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact mod_double_class t p x ht hpt (hi x hx).2.1
  change 2 * E.card = r + 1 at hEcard
  have hr3 : r = 3 := by omega
  have hEeq : E.card = 2 := by omega
  have hm3 : m = 3 * t := by rw [hm, hr3]; omega
  have hsub : E ⊆ {p, p + t, p + 2 * t} := by
    intro x hx
    have hxi := hi x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact three_mod t p x ht (by omega) hxi.2.1
  have hnotboth : ¬(p ∈ E ∧ p + 2 * t ∈ E) := by
    rintro ⟨h1, h2⟩
    have he := hinj h1 h2 (by simp [Nat.add_mod_right])
    omega
  have hmiddle : p + t ∈ E := by
    by_contra hh
    have hsmall : E.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx1 := hsub hx
      have hy1 := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
      rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
      all_goals first | rfl | exact False.elim (hh hx) | exact False.elim (hh hy) |
        exact False.elim (hnotboth ⟨hx, hy⟩) | exact False.elim (hnotboth ⟨hy, hx⟩)
    omega
  have hends : p ∈ E ∨ p + 2 * t ∈ E := by
    by_contra hh
    have hsmall : E.card ≤ 1 := by
      apply (Finset.card_le_card (show E ⊆ {p + t} from ?_)).trans (by simp)
      intro x hx
      have hx1 := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
      rcases hx1 with rfl | rfl | rfl
      · exact False.elim (hh (Or.inl hx))
      · rfl
      · exact False.elim (hh (Or.inr hx))
    omega
  have h2t : 2 * t ∈ A := hfull (2 * t) (by omega) (by simp)
  have h4t : 4 * t ∈ A := hfull (4 * t) (by omega) (by
    have he : 4 * t = 2 * t * 2 := by omega
    rw [he, Nat.mul_mod_right])
  have hmidA : p + t ∈ A := (hi _ hmiddle).2.2
  rcases hends with hleft | hright
  · have hleftA := (hi _ hleft).2.2
    have hrightnot : p + 2 * t ∉ A := by
      intro hh
      exact hnotboth ⟨hleft, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simp [Nat.add_mod, Nat.mod_eq_of_lt hpt], hh⟩⟩
    have hhigh : p + 4 * t ∈ A := by
      have hh := (hpair (p + t) (by omega) (by simp [Nat.mod_eq_of_lt hpt])).mp hmidA
      have he : p + t + m = p + 4 * t := by omega
      exact he ▸ hh
    apply hD (p + 2 * t) (by omega) hrightnot
    · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hleftA h2t (by omega)
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hhigh h4t (by omega)
      have he : p + 4 * t + 4 * t = 2 * m + (p + 2 * t) := by omega
      exact he ▸ hh
  · have hrightA := (hi _ hright).2.2
    have hleftnot : p ∉ A := by
      intro hh
      exact hnotboth ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.mod_eq_of_lt hpt, hh⟩, hright⟩
    have hholenot : p + 3 * t ∉ A := by
      intro hh
      apply hleftnot
      apply (hpair p (by omega) (Nat.mod_eq_of_lt hpt)).mpr
      simpa only [hm3] using hh
    have hhigh : p + 5 * t ∈ A := by
      have hh := (hpair (p + 2 * t) (by omega)
        (by simp [Nat.add_mod, Nat.mod_eq_of_lt hpt])).mp hrightA
      have he : p + 2 * t + m = p + 5 * t := by omega
      exact he ▸ hh
    apply hD (p + 3 * t) (by omega) hholenot
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hmidA h2t (by omega)
      have he : p + t + 2 * t = p + 3 * t := by omega
      exact he ▸ hh
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hhigh h4t (by omega)
      have he : p + 5 * t + 4 * t = 2 * m + (p + 3 * t) := by omega
      exact he ▸ hh

set_option maxHeartbeats 800000 in
lemma shifted_full_no_double_impossible (A : Finset ℕ) (m t r c : ℕ)
    (ht : 0 < t) (hr : 3 ≤ r) (hm : m = t * r) (hmrem : m % (2 * t) = t)
    (hc : c < 2 * t) (hcpart : c % t ≠ 0) (hcA : c ∈ A) (hcmA : c + m ∉ A)
    (hclass : 2 ≤ ((Finset.range (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card)
    (hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ 0 → (x ∈ A ↔ y ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  let S := (Finset.range (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)
  change 2 ≤ S.card at hclass
  have hordered : ∃ x ∈ S, ∃ y ∈ S, x < y := by
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ⟨x, hx, y, hy, hh⟩
    · exact ⟨y, hy, x, hx, hh⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hordered
  obtain ⟨hx1, hxr, hxA⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy1, hyr, hyA⟩ := Finset.mem_filter.mp hy
  have hxn := Finset.mem_range.mp hx1
  have hyn := Finset.mem_range.mp hy1
  have hxd := Nat.mod_add_div x (2 * t)
  have hyd := Nat.mod_add_div y (2 * t)
  rw [hxr] at hxd
  rw [hyr] at hyd
  have hquot : x / (2 * t) < y / (2 * t) := by
    by_contra hh
    have hmul := Nat.mul_le_mul_left (2 * t) (by omega : y / (2 * t) ≤ x / (2 * t))
    omega
  have hyquot : y / (2 * t) < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  let j := y / (2 * t) - x / (2 * t)
  have hj : 1 ≤ j ∧ j < r := by
    exact (show ∀ a b k : ℕ, a < b → b < k → 1 ≤ b - a ∧ b - a < k by
      intro a b k hab hbk
      omega) _ _ _ hquot hyquot
  have hjq : x / (2 * t) + j = y / (2 * t) := by dsimp only [j]; omega
  have hstep : y = x + j * (2 * t) := by
    have hmul := congrArg (fun a => (2 * t) * a) hjq
    nlinarith only [hxd, hyd, hmul]
  let z := c + (r - j) * (2 * t)
  have hcn : c < 2 * m := by nlinarith
  have hcmn : c + m < 2 * m := by nlinarith
  have hzn : z < 2 * m := by
    have hmul := Nat.mul_le_mul_right (2 * t) (show r - j + 1 ≤ r by omega)
    dsimp only [z]
    nlinarith only [hm, hc, hmul]
  have hzr : z % (2 * t) = c := by
    dsimp [z]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  have hzt : z % t = c % t := by
    dsimp [z]
    simp [Nat.add_mod, Nat.mul_mod]
  have hzA : z ∈ A := (hconst z c hzn hcn (by rwa [Nat.mod_eq_of_lt hc])
    (by rwa [hzt])).mpr hcA
  have hxt : x % t = 0 := by
    have hh := congrArg (fun a => a % t) hxr
    simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2), Nat.mod_self] using hh
  have hxc : x ≠ c := by
    intro he
    rw [he] at hxt
    exact hcpart hxt
  have hyz : y ≠ z := by
    intro he
    have hyt : y % t = 0 := by
      have hh := congrArg (fun a => a % t) hyr
      simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2), Nat.mod_self] using hh
    rw [he, hzt] at hyt
    exact hcpart hyt
  have hsum : 2 * m + (x + c) = y + z := by
    dsimp only [z]
    have hjr : r - j + j = r := by omega
    have hmul := congrArg (fun a => a * (2 * t)) hjr
    nlinarith only [hm, hstep, hmul]
  have hbn : x + c < 2 * m := by omega
  have hbr : (x + c) % (2 * t) = (c + m) % (2 * t) := by
    rw [Nat.add_mod, hxr, Nat.add_mod c m, hmrem]
    exact congrArg (fun z => z % (2 * t)) (Nat.add_comm t (c % (2 * t)))
  have hbt : (x + c) % t ≠ 0 := by
    simpa only [Nat.add_mod, hxt, zero_add, Nat.mod_mod] using hcpart
  have hbnot : x + c ∉ A := fun hh => hcmA ((hconst (x + c) (c + m) hbn hcmn hbr hbt).mp hh)
  apply hD (x + c) hbn hbnot
  · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxA hcA hxc
  · rw [hsum]
    exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hyA hzA hyz

lemma partial_zero_no_double_impossible (A : Finset ℕ) (m t r : ℕ)
    (ht : 0 < t) (hr : 3 ≤ r) (hm : m = t * r) (hmrem : m % (2 * t) = t)
    (hm6 : 6 ≤ m) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hclass : 2 ≤ ((Finset.range (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card)
    (hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ 0 → (x ∈ A ↔ y ∈ A))
    (hpair : ∀ x, x < m → x % t = 0 → (x ∈ A ↔ x + m ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  by_cases hs : ∃ c, c < 2 * t ∧ c % t ≠ 0 ∧ c ∈ A ∧ c + m ∉ A
  · obtain ⟨c, hc, hct, hcA, hcmA⟩ := hs
    exact shifted_full_no_double_impossible A m t r c ht hr hm hmrem hc hct hcA hcmA hclass hconst hD
  · have hshift (c : ℕ) (hc : c < 2 * t) (hct : c % t ≠ 0) (hcA : c ∈ A) : c + m ∈ A := by
      by_contra hh
      exact hs ⟨c, hc, hct, hcA, hh⟩
    have htm : t ∣ m := ⟨r, hm⟩
    have hqn : 2 * t ∣ 2 * m := ⟨r, by nlinarith⟩
    have hforward (x y : ℕ) (hxn : x < 2 * m) (hyn : y < 2 * m)
        (hxt : x % t ≠ 0) (hyt : y % t ≠ 0)
        (hxy : y % (2 * t) = (x + m) % (2 * t)) (hxA : x ∈ A) : y ∈ A := by
      let c := x % (2 * t)
      have hc : c < 2 * t := Nat.mod_lt _ (by omega)
      have hcn : c < 2 * m := by nlinarith
      have hcmn : c + m < 2 * m := by nlinarith
      have hct : c % t ≠ 0 := by
        dsimp [c]
        rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2)]
      have hcA : c ∈ A := (hconst x c hxn hcn
        (by dsimp [c]; rw [Nat.mod_mod]) hxt).mp hxA
      have hcmA := hshift c hc hct hcA
      have hrem : y % (2 * t) = (c + m) % (2 * t) := by
        rw [hxy]
        dsimp [c]
        simp only [Nat.add_mod, Nat.mod_mod]
      exact (hconst y (c + m) hyn hcmn hrem hyt).mpr hcmA
    have hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A) := by
      intro x hx
      by_cases hxt : x % t = 0
      · exact hpair x hx hxt
      · have hxmt : (x + m) % t ≠ 0 := by
          simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd htm, add_zero, Nat.mod_mod] using hxt
        constructor
        · exact hforward x (x + m) (by omega) (by omega) hxt hxmt rfl
        · apply hforward (x + m) x (by omega) (by omega) hxmt hxt
          have he : x + m + m = x + 2 * m := by omega
          rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hqn, add_zero, Nat.mod_mod]
    exact periodic_no_double_impossible A m hm6 hn hA hk hp hD

set_option maxHeartbeats 1000000 in
lemma even_centers_no_double_impossible (A : Finset ℕ) (m u v : ℕ)
    (hm6 : 6 ≤ m) (h0 : 0 ∈ A) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m)
    (hk : A.card = m + 2) (huv : u < v) (hvm : v < m) (huA : 2 * u ∉ A)
    (huR : 2 * u ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (humR : 2 * m + 2 * u ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hvR : 2 * v ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hvmR : 2 * m + 2 * v ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  let f := fun x : ZMod (2 * m) => if x ∈ B then (1 : ℤ) else 0
  let d := v - u
  let t := m.gcd d
  let r := m / t
  let p := u % t
  have hum : u < m := by omega
  have hdpos : 0 < d := by dsimp only [d]; omega
  have hdm : d < m := by dsimp only [d]; omega
  have ht : 0 < t := Nat.gcd_pos_of_pos_left d (by omega)
  have : NeZero t := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have htm : t ∣ m := Nat.gcd_dvd_left m d
  have htd : t ∣ d := Nat.gcd_dvd_right m d
  have hm : m = t * r := (Nat.mul_div_cancel' htm).symm
  have hq : (2 * m).gcd (2 * d) = 2 * t := Nat.gcd_mul_left 2 m d
  have hqn : 2 * t ∣ 2 * m := ⟨r, by nlinarith only [hm]⟩
  have htn : t ∣ 2 * m := dvd_mul_of_dvd_right htm 2
  have hpt : p < t := Nat.mod_lt u ht
  have hBc : B.card = m + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  have huc : ∀ x ∈ B, ∀ y ∈ B, x + y = (u : ZMod (2 * m)) + u → x = y := by
    intro x hx y hy hxy
    have he : ((2 * u : ℕ) : ZMod (2 * m)) = (u : ZMod (2 * m)) + u := by push_cast; ring
    exact nat_cyclic_missing A (2 * m) (2 * u) hA (by omega) huR humR x hx y hy (hxy.trans he.symm)
  have hvc : ∀ x ∈ B, ∀ y ∈ B, x + y = (v : ZMod (2 * m)) + v → x = y := by
    intro x hx y hy hxy
    have he : ((2 * v : ℕ) : ZMod (2 * m)) = (v : ZMod (2 * m)) + v := by push_cast; ring
    exact nat_cyclic_missing A (2 * m) (2 * v) hA (by omega) hvR hvmR x hx y hy (hxy.trans he.symm)
  have hvud : u + d = v := by dsimp only [d]; omega
  have hvudc : (u : ZMod (2 * m)) + d = v := by rw [← Nat.cast_add, hvud]
  have hshift : (v : ZMod (2 * m)) + v - (u + u) = ((2 * d : ℕ) : ZMod (2 * m)) := by
    push_cast
    linear_combination -2 * hvudc
  have hcenter : (u : ZMod (2 * m)) + u - v = u - d := by linear_combination hvudc
  have htr := even_translation m B hBc (u : ZMod (2 * m)) v huc hvc
  have htrans : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = (u : ZMod (2 * m)) - d ∨ x = u - d + m then 1 else 0) -
      (if x = (u : ZMod (2 * m)) ∨ x = u + m then 1 else 0) := by
    simpa only [hshift, hcenter, even_double_roots] using htr.1
  have hg : Function.Periodic (fun x => f (x + (m : ZMod (2 * m))) - f x) (2 * d : ℕ) := by
    simpa only [hshift] using htr.2
  have hrdiv : (2 * m) / (2 * m).gcd (2 * d) = r := by
    rw [hq, show 2 * m = (2 * t) * r by nlinarith only [hm]]
    exact Nat.mul_div_cancel_left r (by omega)
  have horbit := even_orbit_odd m d hdpos hdm f (u : ZMod (2 * m)) htrans
  rw [hrdiv] at horbit
  obtain ⟨hrodd, hr⟩ := horbit
  have hmrem : m % (2 * t) = t := by
    have hrform : r = 2 * (r / 2) + 1 := by omega
    have hmul := congrArg (fun a => t * a) hrform
    have he : m = (2 * t) * (r / 2) + t := by nlinarith only [hm, hmul]
    rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add]
    simp only [Nat.mod_eq_of_lt (show t < 2 * t by omega)]
  have hmzero : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hfixed (x : ZMod (2 * m)) (hx : x + x = (u : ZMod (2 * m)) + u) : f x = 1 := by
    have hh := (cyclic_reflection (2 * m) B (by omega) ((u : ZMod (2 * m)) + u) huc).1 x
    have harg : (u : ZMod (2 * m)) + u - x = x := by linear_combination -hx
    rw [harg, if_pos hx] at hh
    change f x + f x = _ at hh
    omega
  have hfu := hfixed (u : ZMod (2 * m)) rfl
  have hfum := hfixed ((u : ZMod (2 * m)) + m) (by linear_combination hmzero)
  have hhalf := even_half_period m d t ht hq hmrem f (u : ZMod (2 * m)) hg (hfu.trans hfum.symm)
  have hconstant := even_constant_classes m d t hq htm htd f (u : ZMod (2 * m)) htrans
  have hpair : ∀ x, x < m → x % t = p → (x ∈ A ↔ x + m ∈ A) := by
    intro x hx hxp
    have hh := hhalf (x : ZMod (2 * m)) (by
      simpa only [ZMod.val_natCast_of_lt (by omega : x < 2 * m),
        ZMod.val_natCast_of_lt (by omega : u < 2 * m)] using hxp)
    have hi := indicator_membership B ((x : ZMod (2 * m)) + m) (x : ZMod (2 * m)) hh
    rw [← Nat.cast_add, mem_cyclic_image A (2 * m) (x + m) hA (by omega),
      mem_cyclic_image A (2 * m) x hA (by omega)] at hi
    exact hi.symm
  have hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ p → (x ∈ A ↔ y ∈ A) := by
    intro x y hx hy hxy hxp
    have hh := hconstant (x : ZMod (2 * m)) (y : ZMod (2 * m))
      (by simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using hxy)
      (by simpa only [ZMod.val_natCast_of_lt hx,
        ZMod.val_natCast_of_lt (by omega : u < 2 * m)] using hxp)
    have hi := indicator_membership B (x : ZMod (2 * m)) (y : ZMod (2 * m)) hh
    rwa [mem_cyclic_image A (2 * m) x hA hx, mem_cyclic_image A (2 * m) y hA hy] at hi
  let P := (Finset.univ.filter (fun x : ZMod (2 * m) => x.val % t = (u : ZMod (2 * m)).val % t)).filter
    (fun x => x ∈ B)
  have hPc : P.card = r + 1 := by
    have hh := center_class_count m t htn B hBc (u : ZMod (2 * m)) huc
    change 2 * P.card = _ at hh
    rw [if_pos htm] at hh
    have hdiv : (2 * m) / t = 2 * r := by
      rw [show 2 * m = t * (2 * r) by nlinarith only [hm]]
      exact Nat.mul_div_cancel_left (2 * r) ht
    rw [hdiv] at hh
    omega
  have hPperiod : ∀ x, x ∈ P ↔ x + (m : ZMod (2 * m)) ∈ P := by
    intro x
    have hres := residue_add_multiple htn x m htm
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hres]
    by_cases hx : x.val % t = (u : ZMod (2 * m)).val % t
    · have hh := indicator_membership B (x + (m : ZMod (2 * m))) x (hhalf x hx)
      exact and_congr Iff.rfl hh.symm
    · simp only [hx, false_and]
  have hEident : (Finset.range m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P) =
      (Finset.range m).filter (fun x => x % t = p ∧ x ∈ A) := by
    apply Finset.filter_congr
    intro x hx
    have hxl := Finset.mem_range.mp hx
    simp only [P, B, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast_of_lt (by omega : x < 2 * m),
      ZMod.val_natCast_of_lt (by omega : u < 2 * m),
      mem_cyclic_image A (2 * m) x hA (by omega)]
    rfl
  have hEcard : 2 * ((Finset.range m).filter (fun x => x % t = p ∧ x ∈ A)).card = r + 1 := by
    have hh := paired_card m P hPperiod
    rw [hPc, hEident] at hh
    exact hh.symm
  by_cases hp0 : p = 0
  · have hclass : 2 ≤ ((Finset.range (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card := by
      have haex : ∃ a : ZMod (2 * m), a.val % (2 * t) = t ∧ a + a = (u : ZMod (2 * m)) + u := by
        have huclasses := mod_double_class t p u ht hpt rfl
        rw [hp0, zero_add] at huclasses
        rcases huclasses with hh | hh
        · refine ⟨(u : ZMod (2 * m)) + m, ?_, by linear_combination hmzero⟩
          rw [residue_add hqn, Nat.add_mod, residue_natCast hqn, residue_natCast hqn,
            hh, hmrem, zero_add, Nat.mod_eq_of_lt (by omega)]
        · exact ⟨(u : ZMod (2 * m)), by rwa [residue_natCast hqn], rfl⟩
      obtain ⟨a, har, ha2⟩ := haex
      have haM : ∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y := by
        intro x hx y hy he
        exact huc x hx y hy (he.trans ha2)
      have hh := center_class_count m (2 * t) hqn B hBc a haM
      have hnmid : ¬(2 * t ∣ m) := by
        intro hh
        have hz := Nat.mod_eq_zero_of_dvd hh
        omega
      rw [har, natural_class_card A (2 * m) (2 * t) t hA, if_neg hnmid] at hh
      have hdiv : (2 * m) / (2 * t) = r := by
        rw [show 2 * m = (2 * t) * r by nlinarith only [hm]]
        exact Nat.mul_div_cancel_left r (by omega)
      rw [hdiv] at hh
      omega
    apply partial_zero_no_double_impossible A m t r ht hr hm hmrem hm6 hn hA hk hclass
    · simpa only [hp0] using hconst
    · simpa only [hp0] using hpair
    · exact hD
  · have hppos : 0 < p := by omega
    have hfull : ∀ x, x < 2 * m → x % (2 * t) = 0 → x ∈ A := by
      intro x hx hxr
      have hxt : x % t = 0 := by
        have hh := congrArg (fun a => a % t) hxr
        simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left t 2), Nat.zero_mod] using hh
      exact (hconst x 0 hx (by omega) (by simpa only [Nat.zero_mod] using hxr)
        (by omega)).mpr h0
    have hu2rem : (2 * u) % (2 * t) = 2 * p := by
      have hh := Nat.mod_add_div u t
      change p + t * (u / t) = u at hh
      have he : 2 * u = 2 * p + (2 * t) * (u / t) := by nlinarith only [hh]
      rw [he, Nat.add_mod, Nat.mul_mod_right, add_zero]
      simp only [Nat.mod_eq_of_lt (show 2 * p < 2 * t by omega)]
    have hempty : ∀ x, x < 2 * m → x % (2 * t) = 2 * p → x ∉ A := by
      intro x hx hxr hxA
      have hxt : x % t ≠ p := by
        intro he
        have hh := mod_double_class t p x ht hpt he
        omega
      exact huA ((hconst x (2 * u) hx (by omega) (hxr.trans hu2rem.symm) hxt).mp hxA)
    exact full_zero_no_double_impossible A m t r p ht hppos hpt hr hm hEcard hpair hfull hempty hD

lemma even_gap_parity (A : Finset ℕ) (m w : ℕ) (hm : 0 < m)
    (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hw : w < 2 * m)
    (hwR : w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hmwR : 2 * m + w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    w = 2 * (w / 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  have hc : B.card = (2 * m) / 2 + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  obtain ⟨x, hx⟩ := (cyclic_reflection (2 * m) B hc (w : ZMod (2 * m))
    (nat_cyclic_missing A (2 * m) w hA hw hwR hmwR)).2
  have hh := double_val x (w : ZMod (2 * m)) hx
  rw [ZMod.val_natCast_of_lt hw] at hh
  omega

lemma even_gap_refinement (A : Finset ℕ) (m : ℕ) (hm : 6 ≤ m)
    (h0 : 0 ∈ A) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := Finset.range (2 * m + 1) \ A
    2 ≤ (H.filter (fun w => w ∉ R ∧ 2 * m + w ∉ R)).card →
      0 < (H.filter (fun b => b ∈ R ∧ 2 * m + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := Finset.range (2 * m + 1) \ A
  let W := H.filter (fun w => w ∉ R ∧ 2 * m + w ∉ R)
  let D := H.filter (fun b => b ∈ R ∧ 2 * m + b ∈ R)
  change 2 ≤ W.card → 0 < D.card
  intro hW
  by_contra hDzero
  have hD : ∀ b, b < 2 * m → b ∉ A → b ∈ R → 2 * m + b ∈ R → False := by
    intro b hb hbA hbR hmbR
    apply hDzero
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), hbA⟩, hbR, hmbR⟩⟩
  have hwinfo (w : ℕ) (hw : w ∈ W) : w < 2 * m ∧ w ∉ A ∧ w ∉ R ∧ 2 * m + w ∉ R := by
    obtain ⟨hwH, hwR, hmwR⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwr, hwA⟩ := Finset.mem_sdiff.mp hwH
    have hwb := Finset.mem_range.mp hwr
    have hwne : w ≠ 2 * m := fun he => hwA (he ▸ hn)
    exact ⟨by omega, hwA, hwR, hmwR⟩
  have hordered : ∃ w ∈ W, ∃ z ∈ W, w < z := by
    obtain ⟨w, hw, z, hz, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
    rcases lt_or_gt_of_ne hne with he | he
    · exact ⟨w, hw, z, hz, he⟩
    · exact ⟨z, hz, w, hw, he⟩
  obtain ⟨w, hw, z, hz, hwz⟩ := hordered
  obtain ⟨hwm, hwA, hwR, hmwR⟩ := hwinfo w hw
  obtain ⟨hzm, hzA, hzR, hmzR⟩ := hwinfo z hz
  have hwe := even_gap_parity A m w (by omega) hn hA hk hwm hwR hmwR
  have hze := even_gap_parity A m z (by omega) hn hA hk hzm hzR hmzR
  apply even_centers_no_double_impossible A m (w / 2) (z / 2) hm h0 hn hA hk
    (by omega) (by omega)
  · simpa only [← hwe] using hwA
  · simpa only [← hwe] using hwR
  · simpa only [← hwe] using hmwR
  · simpa only [← hze] using hzR
  · simpa only [← hze] using hmzR
  · exact hD

lemma even_diameter_bound (A : Finset ℕ) (n : ℕ) (hk : 7 < A.card)
    (h0 : 0 ∈ A) (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : n + 4 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  classical
  let m := A.card - 2
  have hm : 6 ≤ m := by dsimp only [m]; omega
  have hkc : A.card = m + 2 := by dsimp only [m]; omega
  have hnm : n = 2 * m := by omega
  have hnpos : 0 < n := by omega
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := Finset.range (n + 1) \ A
  let W := H.filter (fun w => w ∉ R ∧ n + w ∉ R)
  let D := H.filter (fun b => b ∈ R ∧ n + b ∈ R)
  have hc := gap_count A n hnpos h0 hn hA
  change R.card + W.card + 2 = n + A.card + D.card at hc
  have hW := gap_bound A n hnpos hn hA (by omega)
  change W.card ≤ 2 at hW
  have hD : 2 ≤ W.card → 0 < D.card := by
    have hh := even_gap_refinement A m hm h0 (by rwa [← hnm])
      (by simpa only [← hnm] using hA) hkc
    simpa only [← hnm] using hh
  change 3 * A.card - 7 ≤ R.card
  by_cases hh : 2 ≤ W.card
  · have hpos := hD hh
    omega
  · omega

end H2Proof

theorem proved :
    ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  intro A l hk h0 hl hA _hg hlo hhi
  by_cases hd : l + 3 = 2 * A.card
  · exact H2Proof.odd_diameter_bound A l hk h0 hl hA hd
  · exact H2Proof.even_diameter_bound A l hk h0 hl hA (by omega)

end Step2

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2.H2 := by
  intro r3 h1 h2 h3
  have g0 := And.intro Step1.proved (And.intro Step2.proved r3)
  have b11 := h1 g0
  have b13 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) := by
    intro A l hk hk13 h0 hl hle hg hd hx
    by_cases h11 : A.card ≤ 11
    · exact b11 A l hk h11 h0 hl hle hg hd hx
    · exact h2 g0 b11 A l (by omega) hk13 h0 hl hle hg hd hx
  have big := h3 g0 b13
  intro A l hk h0 hl hle hg hd hx
  by_cases h13 : A.card ≤ 13
  · exact b13 A l hk h13 h0 hl hle hg hd hx
  · exact big A l (by omega) h0 hl hle hg hd hx

end OMA.R_arxiv_2608_04760_R2_H2_R1
