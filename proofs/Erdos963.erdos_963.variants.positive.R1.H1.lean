import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1

-- Step Erdos963.erdos_963.variants.positive.R1.H1: hypothesis H1 of reduction Erdos963.erdos_963.variants.positive.R1
-- Credit: @7fff-zip
-- H1 := ∀ O : Finset ℤ, (∀ o ∈ O, 0 < o ∧ Odd o) →     (∀ D ⊆ O, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) → O.card ≤ 2 ^ 6

/-
Proof of H1 (in fact `O.card ≤ 63`), with no computation.

A relation on a finite set `D` of integers is a function `ε` with values in `{-1, 0, 1}` on `D` and
`∑ ε d * d = 0`. `NoRel D` says that only the zero relation exists; it implies `AddDissociated D`
(`diss_of_noRel`). A relation is balanced when `∑ ε d = 0`; `BalFree D` excludes those.

1. Three-adic levels (`T_bound`, `T_step`). Split an odd positive set `X` into the elements prime to `3`
   and the multiples of `3`. A set without relation among the multiples, divided by `3`, stays without
   relation after tripling and adding one element prime to `3` (reduce the relation modulo `3`). So if `X`
   has no `(e+2)`-subset without relation, the multiples of `3` number at most `2^e - 1` (induction on
   `e`) and it remains to bound sets prime to `6`.
2. Sign normalisation (`hat`, `C_of_good`). Replacing `y` congruent to `5` modulo `6` by `-y` makes all
   points congruent to `1` modulo `6`, so every relation has `6 ∣ ∑ ε`. On at most seven points this
   leaves balanced relations and relations with six equal signs, in which six of the points sum to `0`
   (`noRel_of_good`, `six_contra`).
3. Balanced relations (`exists_split`, `balFree_insert`). A set `Z` of at least two integers splits into
   two nonempty classes modulo `2g`, `g` the gcd of the differences, and a set without balanced relation
   inside one class keeps this property after adding one point of the other class.
4. Side conditions (`liftH`, `liftK`). `Has Z j Λ`: some `j`-subset without balanced relation has its sum
   outside `Λ`; `HasK Z j Λ κ` asks moreover that the sum plus `κ` is not an element of the subset. One
   step of the induction on the split: either one class is large enough for the statement with one more
   forbidden value (fix any point of the other class), or the other class has enough points to choose
   one avoiding the forbidden values. This gives the thresholds `5, 9, 17` for `Has` with one forbidden
   value (`H4`, `H5`, `H6`) and `9, 15, 21, 27, 33` for `HasK` (`K3` to `K7`).
5. Conclusion. Sets prime to `6` without a `(k+1)`-subset without relation have at most
   `1, 2, 4, 8, 16, 32` elements for `k = 1, …, 6` (`good2` to `good7`), hence `X.card ≤ 2^6 - 1` (`T6`).
-/

open Finset


namespace OMA.E963H1

/-- `ε` takes values in `{0, 1, -1}` on `B`. -/
def Sgn (ε : ℤ → ℤ) (B : Finset ℤ) : Prop := ∀ b ∈ B, ε b = 0 ∨ ε b = 1 ∨ ε b = -1

/-- No nontrivial signed relation. -/
def NoRel (B : Finset ℤ) : Prop :=
  ∀ ε : ℤ → ℤ, Sgn ε B → ∑ b ∈ B, ε b * b = 0 → ∀ b ∈ B, ε b = 0

/-- No nontrivial balanced signed relation. -/
def BalFree (B : Finset ℤ) : Prop :=
  ∀ ε : ℤ → ℤ, Sgn ε B → ∑ b ∈ B, ε b = 0 → ∑ b ∈ B, ε b * b = 0 → ∀ b ∈ B, ε b = 0

theorem diss_of_noRel {B : Finset ℤ} (h : NoRel B) : AddDissociated (B : Set ℤ) := by
  classical
  intro s hs t ht hst
  have hs' : s ⊆ B := by exact_mod_cast hs
  have ht' : t ⊆ B := by exact_mod_cast ht
  have hst' : ∑ x ∈ s, x = ∑ x ∈ t, x := hst
  have hsgn : Sgn (fun b => (if b ∈ s then (1:ℤ) else 0) - (if b ∈ t then (1:ℤ) else 0)) B := by
    intro b _
    by_cases h1 : b ∈ s <;> by_cases h2 : b ∈ t <;> simp [h1, h2]
  have hsum : ∑ b ∈ B, ((if b ∈ s then (1:ℤ) else 0) - (if b ∈ t then (1:ℤ) else 0)) * b = 0 := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs',
      Finset.inter_eq_right.2 ht', hst', sub_self]
  have h0 := h _ hsgn hsum
  ext b
  constructor
  · intro hb
    have h1 := h0 b (hs' hb)
    by_contra hbt
    simp [hb, hbt] at h1
  · intro hb
    have h1 := h0 b (ht' hb)
    by_contra hbs
    simp [hb, hbs] at h1

theorem balFree_two {x y : ℤ} (hxy : x ≠ y) : BalFree ({x, y} : Finset ℤ) := by
  intro ε hs h1 h2
  have hx := hs x (by simp)
  have hy := hs y (by simp)
  rw [Finset.sum_pair hxy] at h1 h2
  have h3 : ε x = 0 ∧ ε y = 0 := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      rw [hx, hy] at h1 h2 <;> refine ⟨?_, ?_⟩ <;> omega
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact h3.1
  · exact h3.2

theorem balFree_three {x y z : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    BalFree ({x, y, z} : Finset ℤ) := by
  intro ε hs h1 h2
  have hx := hs x (by simp)
  have hy := hs y (by simp)
  have hz := hs z (by simp)
  have hx' : x ∉ ({y, z} : Finset ℤ) := by simp [hxy, hxz]
  rw [Finset.sum_insert hx', Finset.sum_pair hyz] at h1 h2
  have h3 : ε x = 0 ∧ ε y = 0 ∧ ε z = 0 := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
      rw [hx, hy, hz] at h1 h2 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

/-- The two classes of a split with modulus `M`. -/
def IsSplit (M : ℤ) (Z1 Z2 : Finset ℤ) : Prop :=
  (∀ a ∈ Z1, ∀ b ∈ Z1, 2 * M ∣ a - b) ∧ (∀ a ∈ Z2, ∀ b ∈ Z2, 2 * M ∣ a - b) ∧
    (∀ a ∈ Z1, ∀ b ∈ Z2, 2 * M ∣ a - b - M)

theorem IsSplit.symm {M : ℤ} {Z1 Z2 : Finset ℤ} (h : IsSplit M Z1 Z2) : IsSplit M Z2 Z1 := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro a ha b hb
  obtain ⟨k, hk⟩ := h.2.2 b hb a ha
  exact ⟨-k - 1, by linarith⟩

theorem exists_split (Z : Finset ℤ) (hZ : 2 ≤ Z.card) :
    ∃ (M : ℤ) (Z1 Z2 : Finset ℤ), 0 < M ∧ Z1 ⊆ Z ∧ Z2 ⊆ Z ∧ Z1.card + Z2.card = Z.card ∧
      Z1.Nonempty ∧ Z2.Nonempty ∧ IsSplit M Z1 Z2 := by
  classical
  obtain ⟨a0, ha0, a1, ha1, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
  set g : ℤ := Z.gcd (fun a => a - a0) with hg
  have hgdvd : ∀ a ∈ Z, g ∣ a - a0 := fun a ha => Finset.gcd_dvd ha
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgdvd a1 ha1
    rw [h0, zero_dvd_iff] at this
    exact hne (by linarith)
  have hgnn : 0 ≤ g := by
    have := Finset.normalize_gcd (s := Z) (f := fun a => a - a0)
    rw [← hg] at this
    exact Int.nonneg_of_normalize_eq_self this
  have hgpos : 0 < g := lt_of_le_of_ne hgnn (Ne.symm hg0)
  refine ⟨g, Z.filter (fun a => 2 * g ∣ a - a0), Z.filter (fun a => ¬ 2 * g ∣ a - a0), hgpos,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.card_filter_add_card_filter_not _, ⟨a0, by simp [ha0]⟩, ?_, ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : ∀ a ∈ Z, 2 * g ∣ a - a0 := fun a ha => by
      have := hemp ha
      simpa using this
    have h2 : 2 * g ∣ g := Finset.dvd_gcd hall
    have := Int.le_of_dvd hgpos h2
    omega
  · have hodd : ∀ a ∈ Z, ¬ 2 * g ∣ a - a0 → 2 * g ∣ a - a0 - g := by
      intro a ha hn
      obtain ⟨k, hk⟩ := hgdvd a ha
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨m, by rw [hk, hm]; ring⟩ hn
      · exact ⟨m, by rw [hk, hm]; ring⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub ha.2 hb.2
      rwa [show a - a0 - (b - a0) = a - b by ring] at this
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub (hodd a ha.1 ha.2) (hodd b hb.1 hb.2)
      rwa [show a - a0 - g - (b - a0 - g) = a - b by ring] at this
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub (dvd_sub ha.2 (hodd b hb.1 hb.2)) (dvd_refl (2 * g))
      rwa [show a - a0 - (b - a0 - g) - 2 * g = a - b - g by ring] at this

theorem split_notMem {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) {z : ℤ} (hz : z ∈ Z2) : z ∉ C := by
  intro hzC
  have := h.2.2 z (hC hzC) z hz
  rw [show z - z - M = -M by ring, dvd_neg] at this
  have := Int.le_of_dvd hM this
  omega

theorem balFree_insert {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) (hbal : BalFree C) {z : ℤ} (hz : z ∈ Z2) :
    BalFree (insert z C) := by
  have hzC : z ∉ C := split_notMem hM h hC hz
  intro ε hs h1 h2
  rw [Finset.sum_insert hzC] at h1 h2
  have hsC : Sgn ε C := fun b hb => hs b (Finset.mem_insert_of_mem hb)
  have hdvd : 2 * M ∣ ∑ c ∈ C, ε c * (c - z - M) :=
    Finset.dvd_sum fun c hc => Dvd.dvd.mul_left (h.2.2 c (hC hc) z hz) _
  have heq : ∑ c ∈ C, ε c * (c - z - M) = ε z * M := by
    have : ∑ c ∈ C, ε c * (c - z - M) = ∑ c ∈ C, ε c * c - (z + M) * ∑ c ∈ C, ε c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]
    have e1 : ∑ c ∈ C, ε c = - ε z := by linarith
    have e2 : ∑ c ∈ C, ε c * c = - (ε z * z) := by linarith
    rw [e1, e2]; ring
  rw [heq] at hdvd
  have h2dvd : (2 : ℤ) ∣ ε z := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have : M * ε z = M * (2 * k) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hM) this
  have hz0 : ε z = 0 := by
    rcases hs z (Finset.mem_insert_self z C) with h0 | h0 | h0
    · exact h0
    · rw [h0] at h2dvd; omega
    · rw [h0] at h2dvd; omega
  rw [hz0] at h1 h2
  have hC0 := hbal ε hsC (by linarith) (by linarith)
  intro b hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact hz0
  · exact hC0 b hb


/-- `Z` has a `j`-subset without balanced relation whose sum avoids `Λ`. -/
def Has (Z : Finset ℤ) (j : ℕ) (Λ : Finset ℤ) : Prop :=
  ∃ B ⊆ Z, B.card = j ∧ BalFree B ∧ ∑ b ∈ B, b ∉ Λ

/-- As `Has`, and moreover the sum shifted by `κ` is not an element of the subset. -/
def HasK (Z : Finset ℤ) (j : ℕ) (Λ : Finset ℤ) (κ : ℤ) : Prop :=
  ∃ B ⊆ Z, B.card = j ∧ BalFree B ∧ ∑ b ∈ B, b ∉ Λ ∧ (∑ b ∈ B, b) + κ ∉ B

theorem has3 (Z Λ : Finset ℤ) (h : Λ.card + 3 ≤ Z.card) : Has Z 3 Λ := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
  have hcard : (insert x (insert y (Λ.image (fun l => l - x - y)))).card < Z.card := by
    have h1 := Finset.card_insert_le x (insert y (Λ.image (fun l => l - x - y)))
    have h2 := Finset.card_insert_le y (Λ.image (fun l => l - x - y))
    have h3 := Finset.card_image_le (s := Λ) (f := fun l => l - x - y)
    omega
  obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hrn
  obtain ⟨hrx, hry, hrΛ⟩ := hrn
  have hx' : x ∉ ({y, r} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxy, fun h => hrx h.symm⟩
  refine ⟨{x, y, r}, ?_, ?_, balFree_three hxy (fun h => hrx h.symm) (fun h => hry h.symm), ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_eq_three]
    exact ⟨x, y, r, hxy, fun h => hrx h.symm, fun h => hry h.symm, rfl⟩
  · rw [Finset.sum_insert hx', Finset.sum_pair (fun h => hry h.symm)]
    intro hmem
    exact hrΛ _ hmem (by ring)

theorem hasK3 (Z Λ : Finset ℤ) (κ : ℤ) (h : Λ.card + 5 ≤ Z.card) : HasK Z 3 Λ κ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
  have hc1 : (insert x ({-κ - x} : Finset ℤ)).card < Z.card := by
    have h1 := Finset.card_insert_le x ({-κ - x} : Finset ℤ)
    have h2 : ({-κ - x} : Finset ℤ).card = 1 := Finset.card_singleton _
    omega
  obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyn
  obtain ⟨hyx, hyk⟩ := hyn
  have hcard : (insert x (insert y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y)))))).card < Z.card := by
    have h1 := Finset.card_insert_le x (insert y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y)))))
    have h2 := Finset.card_insert_le y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y))))
    have h3 := Finset.card_insert_le (-κ - x) (insert (-κ - y) (Λ.image (fun l => l - x - y)))
    have h4 := Finset.card_insert_le (-κ - y) (Λ.image (fun l => l - x - y))
    have h5 := Finset.card_image_le (s := Λ) (f := fun l => l - x - y)
    omega
  obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hrn
  obtain ⟨hrx, hry, hrkx, hrky, hrΛ⟩ := hrn
  have hx' : x ∉ ({y, r} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hyx h.symm, fun h => hrx h.symm⟩
  have hsum : ∑ b ∈ ({x, y, r} : Finset ℤ), b = x + (y + r) := by
    rw [Finset.sum_insert hx', Finset.sum_pair (fun h => hry h.symm)]
  refine ⟨{x, y, r}, ?_, ?_,
    balFree_three (fun h => hyx h.symm) (fun h => hrx h.symm) (fun h => hry h.symm), ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_eq_three]
    exact ⟨x, y, r, fun h => hyx h.symm, fun h => hrx h.symm, fun h => hry h.symm, rfl⟩
  · rw [hsum]
    intro hmem
    exact hrΛ _ hmem (by ring)
  · rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem insert_facts {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) {z : ℤ} (hz : z ∈ Z2) :
    (insert z C).card = C.card + 1 ∧ ∑ b ∈ insert z C, b = z + ∑ b ∈ C, b :=
  ⟨Finset.card_insert_of_notMem (split_notMem hM h hC hz),
    Finset.sum_insert (split_notMem hM h hC hz)⟩

theorem liftK_core {M : ℤ} {Z1 Z2 Z : Finset ℤ} (hM : 0 < M) (hs : IsSplit M Z1 Z2)
    (h1 : Z1 ⊆ Z) (h2 : Z2 ⊆ Z) (hne2 : Z2.Nonempty) {j lam N1 NA : ℕ}
    (hB : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam + 1 → N1 ≤ Z.card → HasK Z j Λ κ)
    (hA : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → NA ≤ Z.card → Has Z j Λ)
    (Λ : Finset ℤ) (κ : ℤ) (hΛ : Λ.card ≤ lam)
    (hcase : N1 ≤ Z1.card ∨ (NA ≤ Z1.card ∧ lam + j < Z2.card)) : HasK Z (j + 1) Λ κ := by
  classical
  rcases hcase with hc | ⟨hc1, hc2⟩
  · obtain ⟨z, hz⟩ := hne2
    obtain ⟨C, hCs, hCc, hCb, hCΛ, hCκ⟩ :=
      hB Z1 (insert (-κ) (Λ.image (fun l => l - z))) (κ + z)
        (by
          have h1 := Finset.card_insert_le (-κ) (Λ.image (fun l => l - z))
          have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - z)
          omega) hc
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hCΛ
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_, ?_⟩
    · rw [hsum]
      intro hmem
      exact hCΛ.2 _ hmem (by ring)
    · rw [hsum, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro heq
        exact hCΛ.1 (by linarith)
      · have e : z + ∑ b ∈ C, b + κ = ∑ b ∈ C, b + (κ + z) := by ring
        rw [e]
        exact hCκ
  · obtain ⟨C, hCs, hCc, hCb, hCΛ⟩ := hA Z1 {-κ} (by simp) hc1
    have hcard' : ((Λ.image (fun l => l - ∑ b ∈ C, b)) ∪
        (C.image (fun c => c - ∑ b ∈ C, b - κ))).card < Z2.card := by
      have h1 := Finset.card_union_le (Λ.image (fun l => l - ∑ b ∈ C, b))
        (C.image (fun c => c - ∑ b ∈ C, b - κ))
      have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - ∑ b ∈ C, b)
      have h3 := Finset.card_image_le (s := C) (f := fun c => c - ∑ b ∈ C, b - κ)
      omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hzn
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_, ?_⟩
    · rw [hsum]
      intro hmem
      exact hzn.1 _ hmem (by ring)
    · rw [hsum, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro heq
        apply hCΛ
        rw [Finset.mem_singleton]
        linarith
      · intro hmem
        exact hzn.2 _ hmem (by ring)

theorem liftK {j lam N1 NA N : ℕ} (hN1 : N1 + lam + j ≤ N) (hNA : 2 * NA ≤ N + 1) (hN2 : 2 ≤ N)
    (hB : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam + 1 → N1 ≤ Z.card → HasK Z j Λ κ)
    (hA : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → NA ≤ Z.card → Has Z j Λ) :
    ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam → N ≤ Z.card → HasK Z (j + 1) Λ κ := by
  intro Z Λ κ hΛ hZ
  obtain ⟨M, Z1, Z2, hM, h1, h2, hcard, hne1, hne2, hs⟩ := exists_split Z (by omega)
  by_cases c1 : N1 ≤ Z1.card
  · exact liftK_core hM hs h1 h2 hne2 hB hA Λ κ hΛ (Or.inl c1)
  by_cases c2 : N1 ≤ Z2.card
  · exact liftK_core hM hs.symm h2 h1 hne1 hB hA Λ κ hΛ (Or.inl c2)
  by_cases c3 : Z2.card ≤ Z1.card
  · exact liftK_core hM hs h1 h2 hne2 hB hA Λ κ hΛ (Or.inr ⟨by omega, by omega⟩)
  · exact liftK_core hM hs.symm h2 h1 hne1 hB hA Λ κ hΛ (Or.inr ⟨by omega, by omega⟩)

theorem liftH_core {M : ℤ} {Z1 Z2 Z : Finset ℤ} (hM : 0 < M) (hs : IsSplit M Z1 Z2)
    (h1 : Z1 ⊆ Z) (h2 : Z2 ⊆ Z) (hne2 : Z2.Nonempty) {j N1 NA : ℕ}
    (hB : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N1 ≤ Z.card → Has Z j Λ)
    (hA : ∀ (Z : Finset ℤ), NA ≤ Z.card → Has Z j ∅)
    (Λ : Finset ℤ) (hΛ : Λ.card ≤ 1)
    (hcase : N1 ≤ Z1.card ∨ (NA ≤ Z1.card ∧ 1 < Z2.card)) : Has Z (j + 1) Λ := by
  classical
  rcases hcase with hc | ⟨hc1, hc2⟩
  · obtain ⟨z, hz⟩ := hne2
    obtain ⟨C, hCs, hCc, hCb, hCΛ⟩ := hB Z1 (Λ.image (fun l => l - z))
      (by
        have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - z)
        omega) hc
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    simp only [Finset.mem_image, not_exists, not_and] at hCΛ
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_⟩
    rw [hsum]
    intro hmem
    exact hCΛ _ hmem (by ring)
  · obtain ⟨C, hCs, hCc, hCb, -⟩ := hA Z1 hc1
    have hcard' : (Λ.image (fun l => l - ∑ b ∈ C, b)).card < Z2.card := by
      have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - ∑ b ∈ C, b)
      omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
    simp only [Finset.mem_image, not_exists, not_and] at hzn
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_⟩
    rw [hsum]
    intro hmem
    exact hzn _ hmem (by ring)

theorem liftH {j N1 NA N : ℕ} (hN1 : N1 + 1 ≤ N) (hNA : 2 * NA ≤ N + 1) (hN2 : 2 ≤ N)
    (hB : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N1 ≤ Z.card → Has Z j Λ)
    (hA : ∀ (Z : Finset ℤ), NA ≤ Z.card → Has Z j ∅) :
    ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N ≤ Z.card → Has Z (j + 1) Λ := by
  intro Z Λ hΛ hZ
  obtain ⟨M, Z1, Z2, hM, h1, h2, hcard, hne1, hne2, hs⟩ := exists_split Z (by omega)
  by_cases c1 : N1 ≤ Z1.card
  · exact liftH_core hM hs h1 h2 hne2 hB hA Λ hΛ (Or.inl c1)
  by_cases c2 : N1 ≤ Z2.card
  · exact liftH_core hM hs.symm h2 h1 hne1 hB hA Λ hΛ (Or.inl c2)
  by_cases c3 : Z2.card ≤ Z1.card
  · exact liftH_core hM hs h1 h2 hne2 hB hA Λ hΛ (Or.inr ⟨by omega, by omega⟩)
  · exact liftH_core hM hs.symm h2 h1 hne1 hB hA Λ hΛ (Or.inr ⟨by omega, by omega⟩)

theorem H3 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 4 ≤ Z.card → Has Z 3 Λ :=
  fun Z Λ h1 h2 => has3 Z Λ (by omega)

theorem H3' : ∀ (Z : Finset ℤ), 3 ≤ Z.card → Has Z 3 ∅ :=
  fun Z h => has3 Z ∅ (by simpa using h)

theorem H4 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 5 ≤ Z.card → Has Z 4 Λ :=
  liftH (j := 3) (N1 := 4) (NA := 3) (N := 5) (by norm_num) (by norm_num) (by norm_num) H3 H3'

theorem H5 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 9 ≤ Z.card → Has Z 5 Λ :=
  liftH (j := 4) (N1 := 5) (NA := 5) (N := 9) (by norm_num) (by norm_num) (by norm_num) H4
    (fun Z h => H4 Z ∅ (by simp) h)

theorem H6 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 17 ≤ Z.card → Has Z 6 Λ :=
  liftH (j := 5) (N1 := 9) (NA := 9) (N := 17) (by norm_num) (by norm_num) (by norm_num) H5
    (fun Z h => H5 Z ∅ (by simp) h)

theorem K3 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 3 + 1 → 9 ≤ Z.card → HasK Z 3 Λ κ :=
  fun Z Λ κ h1 h2 => hasK3 Z Λ κ (by omega)

theorem K4 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 3 → 15 ≤ Z.card → HasK Z 4 Λ κ :=
  liftK (j := 3) (lam := 3) (N1 := 9) (NA := 4) (N := 15) (by norm_num) (by norm_num)
    (by norm_num) K3 H3

theorem K5 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 2 → 21 ≤ Z.card → HasK Z 5 Λ κ :=
  liftK (j := 4) (lam := 2) (N1 := 15) (NA := 5) (N := 21) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K4 Z Λ κ (by omega) h2) H4

theorem K6 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 1 → 27 ≤ Z.card → HasK Z 6 Λ κ :=
  liftK (j := 5) (lam := 1) (N1 := 21) (NA := 9) (N := 27) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K5 Z Λ κ (by omega) h2) H5

theorem K7 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 0 → 33 ≤ Z.card → HasK Z 7 Λ κ :=
  liftK (j := 6) (lam := 0) (N1 := 27) (NA := 17) (N := 33) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K6 Z Λ κ (by omega) h2) H6


theorem six_contra {B : Finset ℤ} (hcard : B.card ≤ 7)
    (h6 : B.card = 6 → ∑ b ∈ B, b ≠ 0) (h7 : B.card = 7 → ∑ b ∈ B, b ∉ B)
    (ε : ℤ → ℤ) (hs : Sgn ε B) (hrel : ∑ b ∈ B, ε b * b = 0) (hsum : ∑ b ∈ B, ε b = 6) :
    False := by
  classical
  have hδnn : ∀ b ∈ B, 0 ≤ 1 - ε b := by
    intro b hb
    rcases hs b hb with h | h | h <;> rw [h] <;> norm_num
  have hδsum : ∑ b ∈ B, (1 - ε b) = (B.card : ℤ) - 6 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hge : (6 : ℤ) ≤ B.card := by
    have := Finset.sum_nonneg hδnn
    linarith
  have hc : B.card = 6 ∨ B.card = 7 := by omega
  rcases hc with hc | hc
  · have h0 : ∑ b ∈ B, (1 - ε b) = 0 := by
      rw [hδsum, hc]
      norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hδnn).1 h0
    apply h6 hc
    rw [← hrel]
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 := hall b hb
    have e : ε b = 1 := by linarith
    rw [e, one_mul]
  · have h1 : ∑ b ∈ B, (1 - ε b) = 1 := by
      rw [hδsum, hc]
      norm_num
    have hex : ∃ b0 ∈ B, 1 - ε b0 ≠ 0 := by
      by_contra hne
      have hne' : ∀ b ∈ B, 1 - ε b = 0 := fun b hb => by
        by_contra hb0
        exact hne ⟨b, hb, hb0⟩
      have h0 := Finset.sum_eq_zero hne'
      linarith
    obtain ⟨b0, hb0, hne⟩ := hex
    obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ∑ b ∈ B.erase b0, (1 - ε b) := ⟨_, rfl⟩
    have hsplit : (1 - ε b0) + R = 1 := by
      rw [hR, Finset.add_sum_erase B (fun b => 1 - ε b) hb0]
      exact h1
    have hRnn : 0 ≤ R := by
      rw [hR]
      exact Finset.sum_nonneg fun b hb => hδnn b (Finset.mem_of_mem_erase hb)
    have hb0nn := hδnn b0 hb0
    have e0 : ε b0 = 0 := by omega
    have hrest : ∑ b ∈ B.erase b0, (1 - ε b) = 0 := by
      rw [← hR]
      omega
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb => hδnn b (Finset.mem_of_mem_erase hb))).1 hrest
    apply h7 hc
    have hrel' : ∑ b ∈ B, ε b * b = ∑ b ∈ B.erase b0, b := by
      rw [← Finset.add_sum_erase B (fun b => ε b * b) hb0, e0, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro b hb
      have hb1 := hall b hb
      have e : ε b = 1 := by linarith
      rw [e, one_mul]
    have htot : b0 + ∑ b ∈ B.erase b0, b = ∑ b ∈ B, b := Finset.add_sum_erase B (fun b => b) hb0
    have hfin : ∑ b ∈ B, b = b0 := by linarith
    rw [hfin]
    exact hb0

theorem noRel_of_good {B : Finset ℤ} (hmod : ∀ b ∈ B, b % 6 = 1) (hcard : B.card ≤ 7)
    (hbal : BalFree B) (h6 : B.card = 6 → ∑ b ∈ B, b ≠ 0)
    (h7 : B.card = 7 → ∑ b ∈ B, b ∉ B) : NoRel B := by
  intro ε hs hrel
  have hdvd : (6 : ℤ) ∣ ∑ b ∈ B, ε b := by
    have h1 : (6 : ℤ) ∣ ∑ b ∈ B, ε b * (b - 1) :=
      Finset.dvd_sum fun b hb => Dvd.dvd.mul_left (by have := hmod b hb; omega) _
    have h2 : ∑ b ∈ B, ε b * (b - 1) = ∑ b ∈ B, ε b * b - ∑ b ∈ B, ε b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2, hrel, zero_sub, dvd_neg] at h1
    exact h1
  have hub : ∑ b ∈ B, ε b ≤ (B.card : ℤ) := by
    have h := Finset.sum_le_card_nsmul B ε 1
      (fun b hb => by rcases hs b hb with h | h | h <;> rw [h] <;> norm_num)
    simpa using h
  have hlb : -(B.card : ℤ) ≤ ∑ b ∈ B, ε b := by
    have h := Finset.card_nsmul_le_sum B ε (-1)
      (fun b hb => by rcases hs b hb with h | h | h <;> rw [h] <;> norm_num)
    simpa using h
  have hcases : ∑ b ∈ B, ε b = 0 ∨ ∑ b ∈ B, ε b = 6 ∨ ∑ b ∈ B, ε b = -6 := by
    obtain ⟨k, hk⟩ := hdvd
    have hc : (B.card : ℤ) ≤ 7 := by exact_mod_cast hcard
    omega
  rcases hcases with h0 | h0 | h0
  · exact hbal ε hs h0 hrel
  · exact (six_contra hcard h6 h7 ε hs hrel h0).elim
  · have hs' : Sgn (fun b => - ε b) B := fun b hb => by
      rcases hs b hb with h | h | h <;> simp [h]
    have hrel' : ∑ b ∈ B, (- ε b) * b = 0 := by
      have e : ∑ b ∈ B, (- ε b) * b = - ∑ b ∈ B, ε b * b := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e, hrel, neg_zero]
    have hsum' : ∑ b ∈ B, (- ε b) = 6 := by
      rw [Finset.sum_neg_distrib, h0]
      norm_num
    exact (six_contra hcard h6 h7 _ hs' hrel' hsum').elim

/-- Sign normalisation: the representative congruent to `1` modulo `6`. -/
def hat (y : ℤ) : ℤ := if y % 6 = 1 then y else -y

theorem mod6_cases {y : ℤ} (h1 : Odd y) (h3 : ¬ (3 : ℤ) ∣ y) : y % 6 = 1 ∨ y % 6 = 5 := by
  obtain ⟨k, hk⟩ := h1
  have e2 : y % 6 % 2 = y % 2 := Int.emod_emod_of_dvd y (by norm_num)
  have e3 : y % 6 % 3 = y % 3 := Int.emod_emod_of_dvd y (by norm_num)
  have o2 : y % 2 = 1 := by omega
  have o3 : y % 3 ≠ 0 := fun h0 => h3 (Int.dvd_of_emod_eq_zero h0)
  have hr := Int.emod_nonneg y (by norm_num : (6 : ℤ) ≠ 0)
  have hr2 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 6)
  rw [← e2] at o2
  rw [← e3] at o3
  generalize y % 6 = r at o2 o3 hr hr2 ⊢
  omega

theorem hat_mod {y : ℤ} (h1 : Odd y) (h3 : ¬ (3 : ℤ) ∣ y) : hat y % 6 = 1 := by
  unfold hat
  rcases mod6_cases h1 h3 with h | h
  · rw [if_pos h]
    exact h
  · rw [if_neg (by omega)]
    omega

theorem abs_hat {y : ℤ} (hy : 0 < y) : |hat y| = y := by
  unfold hat
  split_ifs
  · exact abs_of_pos hy
  · rw [abs_neg]
    exact abs_of_pos hy

/-- `X` has no `k`-subset without relation. -/
def NoBig (X : Finset ℤ) (k : ℕ) : Prop := ∀ D ⊆ X, D.card = k → ¬ NoRel D

theorem C_of_good {m n : ℕ}
    (hgood : ∀ Z : Finset ℤ, (∀ z ∈ Z, z % 6 = 1) → n < Z.card →
      ∃ B ⊆ Z, B.card = m ∧ NoRel B)
    (Y : Finset ℤ) (hY : ∀ y ∈ Y, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y) (hno : NoBig Y m) :
    Y.card ≤ n := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hinj : Set.InjOn hat (Y : Set ℤ) := by
    intro a ha b hb hab
    have h1 := abs_hat (hY a (Finset.mem_coe.1 ha)).1
    have h2 := abs_hat (hY b (Finset.mem_coe.1 hb)).1
    rw [← h1, ← h2, hab]
  have hcard : (Y.image hat).card = Y.card := Finset.card_image_of_injOn hinj
  obtain ⟨B, hBs, hBc, hBn⟩ := hgood (Y.image hat)
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hat_mod (hY y hy).2.1 (hY y hy).2.2)
    (by omega)
  have habs : ∀ w ∈ B, |w| ∈ Y ∧ w ≠ 0 ∧ hat |w| = w := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hBs hw)
    have h := abs_hat (hY y hy).1
    refine ⟨by rw [h]; exact hy, ?_, by rw [h]⟩
    intro h0
    rw [h0, abs_zero] at h
    have hp := (hY y hy).1
    omega
  have hinj2 : ∀ a ∈ B, ∀ b ∈ B, |a| = |b| → a = b := by
    intro a ha b hb hab
    have h1 := (habs a ha).2.2
    have h2 := (habs b hb).2.2
    rw [← h1, ← h2, hab]
  refine hno (B.image (fun w => |w|)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    exact (habs w hw).1
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj2 a (Finset.mem_coe.1 ha) b
      (Finset.mem_coe.1 hb) h), hBc]
  · intro ε hs hrel
    rw [Finset.sum_image hinj2] at hrel
    have hs' : Sgn (fun w => if 0 < w then ε w else - ε (-w)) B := by
      intro w hw
      have hmem : |w| ∈ B.image (fun w => |w|) := Finset.mem_image_of_mem _ hw
      have h := hs _ hmem
      by_cases hpos : 0 < w
      · simp only [hpos, if_true]
        rwa [abs_of_pos hpos] at h
      · simp only [hpos, if_false]
        have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
        rw [abs_of_neg hneg] at h
        rcases h with h | h | h <;> simp [h]
    have hrel' : ∑ w ∈ B, (if 0 < w then ε w else - ε (-w)) * w = 0 := by
      refine Eq.trans ?_ hrel
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hpos : 0 < w
      · rw [if_pos hpos, abs_of_pos hpos]
      · have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
        rw [if_neg hpos, abs_of_neg hneg]
        ring
    have h0 := hBn _ hs' hrel'
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    have h := h0 w hw
    by_cases hpos : 0 < w
    · simp only [hpos, if_true] at h
      rwa [abs_of_pos hpos]
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
      simp only [hpos, if_false] at h
      rw [abs_of_neg hneg]
      linarith

theorem good2 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 0 < Z.card) :
    ∃ B ⊆ Z, B.card = 0 + 2 ∧ NoRel B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by simpa using h)
  have hc : ({x, y} : Finset ℤ).card = 2 := Finset.card_pair hxy
  refine ⟨{x, y}, ?_, hc, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  · apply noRel_of_good _ (by omega) (balFree_two hxy) (by omega) (by omega)
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hZ _ hx
    · exact hZ _ hy

theorem good_of_has {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 6 = 1) {j : ℕ} (hj : j ≤ 5)
    (h : Has Z j ∅) : ∃ B ⊆ Z, B.card = j ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, -⟩ := h
  exact ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb (by omega)
    (by omega)⟩

theorem good3 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 1 < Z.card) :
    ∃ B ⊆ Z, B.card = 1 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H3' Z (by norm_num at h; omega))

theorem good4 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 2 < Z.card) :
    ∃ B ⊆ Z, B.card = 2 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H4 Z ∅ (by simp) (by norm_num at h; omega))

theorem good5 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 3 < Z.card) :
    ∃ B ⊆ Z, B.card = 3 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H5 Z ∅ (by simp) (by norm_num at h; omega))

theorem good6 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 4 < Z.card) :
    ∃ B ⊆ Z, B.card = 4 + 2 ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, hB0⟩ := H6 Z {0} (by simp) (by norm_num at h; omega)
  refine ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb ?_ (by omega)⟩
  intro _ h0
  exact hB0 (by rw [h0]; simp)

theorem good7 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 5 < Z.card) :
    ∃ B ⊆ Z, B.card = 5 + 2 ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, -, hBk⟩ := K7 Z ∅ 0 (by simp) (by norm_num at h; omega)
  refine ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb (by omega) ?_⟩
  intro _
  rwa [add_zero] at hBk

theorem noRel_singleton {x : ℤ} (hx : x ≠ 0) : NoRel {x} := by
  intro ε _ hrel b hb
  rw [Finset.sum_singleton] at hrel
  rw [Finset.mem_singleton.1 hb]
  rcases mul_eq_zero.1 hrel with h | h
  · exact h
  · exact absurd h hx

theorem noRel_image_three {D : Finset ℤ} (h : NoRel D) : NoRel (D.image (fun d => 3 * d)) := by
  classical
  have hinj : ∀ a ∈ D, ∀ b ∈ D, 3 * a = 3 * b → a = b := fun a _ b _ hab => by omega
  intro ε hs hrel
  rw [Finset.sum_image hinj] at hrel
  have hs' : Sgn (fun d => ε (3 * d)) D := fun d hd => hs _ (Finset.mem_image_of_mem _ hd)
  have hsum3 : ∑ d ∈ D, ε (3 * d) * (3 * d) = 3 * ∑ d ∈ D, ε (3 * d) * d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsum3] at hrel
  have h0 := h _ hs' (by linarith)
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
  exact h0 d hd

theorem noRel_insert_three {D : Finset ℤ} (h : NoRel D) {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    x ∉ D.image (fun d => 3 * d) ∧ NoRel (insert x (D.image (fun d => 3 * d))) := by
  classical
  have hxn : x ∉ D.image (fun d => 3 * d) := by
    intro hmem
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hmem
    exact hx ⟨d, rfl⟩
  refine ⟨hxn, ?_⟩
  have hinj : ∀ a ∈ D, ∀ b ∈ D, 3 * a = 3 * b → a = b := fun a _ b _ hab => by omega
  intro ε hs hrel
  rw [Finset.sum_insert hxn, Finset.sum_image hinj] at hrel
  have hsum3 : ∑ d ∈ D, ε (3 * d) * (3 * d) = 3 * ∑ d ∈ D, ε (3 * d) * d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsum3] at hrel
  have hx0 : ε x = 0 := by
    rcases hs x (Finset.mem_insert_self _ _) with h0 | h0 | h0
    · exact h0
    · exfalso
      rw [h0, one_mul] at hrel
      exact hx ⟨-(∑ d ∈ D, ε (3 * d) * d), by linarith⟩
    · exfalso
      rw [h0] at hrel
      exact hx ⟨∑ d ∈ D, ε (3 * d) * d, by linarith⟩
  rw [hx0, zero_mul, zero_add] at hrel
  have hs' : Sgn (fun d => ε (3 * d)) D := fun d hd =>
    hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))
  have h0 := h _ hs' (by linarith)
  intro b hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact hx0
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
    exact h0 d hd

theorem T0 (X : Finset ℤ) (hX : ∀ x ∈ X, 0 < x ∧ Odd x) (hno : NoBig X (0 + 1)) :
    X.card + 1 ≤ 2 ^ 0 := by
  have hXe : X = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact hno {x} (Finset.singleton_subset_iff.2 hx) (Finset.card_singleton x)
      (noRel_singleton (ne_of_gt (hX x hx).1))
  simp [hXe]

theorem T_bound (e : ℕ)
    (hC : ∀ Y : Finset ℤ, (∀ y ∈ Y, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y) → NoBig Y (e + 2) →
      Y.card ≤ 2 ^ e)
    (hT : ∀ X : Finset ℤ, (∀ x ∈ X, 0 < x ∧ Odd x) → NoBig X (e + 1) → X.card + 1 ≤ 2 ^ e) :
    ∀ N : ℕ, ∀ X : Finset ℤ, (∀ x ∈ X, 0 < x ∧ Odd x ∧ x ≤ N) → NoBig X (e + 2) →
      X.card + 1 ≤ 2 ^ (e + 1) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X hX hno
    have hdiv3 : ∀ x ∈ X.filter (fun x => (3 : ℤ) ∣ x),
        0 < x / 3 ∧ Odd (x / 3) ∧ 3 * (x / 3) = x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨k, hk⟩ := hx.2
      obtain ⟨hpos, ⟨m, hm⟩, _⟩ := hX x hx.1
      exact ⟨by omega, ⟨(k - 1) / 2, by omega⟩, by omega⟩
    have hinj : Set.InjOn (fun x : ℤ => x / 3) (X.filter (fun x => (3 : ℤ) ∣ x) : Set ℤ) := by
      intro a ha b hb hab
      have h1 := (hdiv3 a (Finset.mem_coe.1 ha)).2.2
      have h2 := (hdiv3 b (Finset.mem_coe.1 hb)).2.2
      have hab' : a / 3 = b / 3 := hab
      rw [← h1, ← h2, hab']
    have himg : ∀ D' ⊆ (X.filter (fun x => (3 : ℤ) ∣ x)).image (fun x => x / 3),
        D'.image (fun d => 3 * d) ⊆ X ∧ (D'.image (fun d => 3 * d)).card = D'.card := by
      intro D' hD'
      refine ⟨?_, Finset.card_image_of_injective _ (fun a b hab => by
        have hab' : 3 * a = 3 * b := hab
        omega)⟩
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hD' hd)
      rw [(hdiv3 x hx).2.2]
      exact (Finset.mem_filter.1 hx).1
    by_cases h0 : (X.filter (fun x => ¬ (3 : ℤ) ∣ x)).Nonempty
    · obtain ⟨x0, hx0⟩ := h0
      rw [Finset.mem_filter] at hx0
      have h1 : ((X.filter (fun x => (3 : ℤ) ∣ x)).image (fun x => x / 3)).card + 1 ≤ 2 ^ e := by
        apply hT
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact ⟨(hdiv3 x hx).1, (hdiv3 x hx).2.1⟩
        · intro D' hD' hc hn
          obtain ⟨hsub, hcard⟩ := himg D' hD'
          obtain ⟨hxn, hnr⟩ := noRel_insert_three hn hx0.2
          refine hno (insert x0 (D'.image (fun d => 3 * d))) (Finset.insert_subset hx0.1 hsub)
            ?_ hnr
          rw [Finset.card_insert_of_notMem hxn, hcard, hc]
      have h2 : (X.filter (fun x => ¬ (3 : ℤ) ∣ x)).card ≤ 2 ^ e := by
        apply hC
        · intro y hy
          rw [Finset.mem_filter] at hy
          exact ⟨(hX y hy.1).1, (hX y hy.1).2.1, hy.2⟩
        · intro D hD hc hn
          exact hno D (hD.trans (Finset.filter_subset _ _)) hc hn
      have h3 := Finset.card_filter_add_card_filter_not (s := X) (fun x => (3 : ℤ) ∣ x)
      rw [Finset.card_image_of_injOn hinj] at h1
      rw [pow_succ]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h0
      by_cases hXe : X = ∅
      · rw [hXe]
        simpa using Nat.one_le_two_pow
      · have hall : X.filter (fun x => (3 : ℤ) ∣ x) = X := by
          rw [Finset.filter_eq_self]
          intro x hx
          by_contra hnd
          have hmem : x ∈ X.filter (fun x => ¬ (3 : ℤ) ∣ x) := Finset.mem_filter.2 ⟨hx, hnd⟩
          rw [h0] at hmem
          exact absurd hmem (Finset.notMem_empty _)
        obtain ⟨x1, hx1⟩ := Finset.nonempty_iff_ne_empty.2 hXe
        have hN : 0 < N := by
          have h := hX x1 hx1
          omega
        have hrec := ih (N / 3) (Nat.div_lt_self hN (by norm_num))
          ((X.filter (fun x => (3 : ℤ) ∣ x)).image (fun x => x / 3))
          (by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            have hb := (hX x (Finset.mem_filter.1 hx).1).2.2
            have h3 := (hdiv3 x hx).2.2
            exact ⟨(hdiv3 x hx).1, (hdiv3 x hx).2.1, by omega⟩)
          (by
            intro D' hD' hc hn
            obtain ⟨hsub, hcard⟩ := himg D' hD'
            exact hno _ hsub (by rw [hcard, hc]) (noRel_image_three hn))
        rw [Finset.card_image_of_injOn hinj, hall] at hrec
        exact hrec

theorem T_step (e : ℕ)
    (hC : ∀ Y : Finset ℤ, (∀ y ∈ Y, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y) → NoBig Y (e + 2) →
      Y.card ≤ 2 ^ e)
    (hT : ∀ X : Finset ℤ, (∀ x ∈ X, 0 < x ∧ Odd x) → NoBig X (e + 1) → X.card + 1 ≤ 2 ^ e) :
    ∀ X : Finset ℤ, (∀ x ∈ X, 0 < x ∧ Odd x) → NoBig X (e + 1 + 1) →
      X.card + 1 ≤ 2 ^ (e + 1) := by
  intro X hX hno
  refine T_bound e hC hT (∑ x ∈ X, x.toNat) X ?_ hno
  intro x hx
  refine ⟨(hX x hx).1, (hX x hx).2, ?_⟩
  have h1 : x.toNat ≤ ∑ x ∈ X, x.toNat :=
    Finset.single_le_sum (f := fun x : ℤ => x.toNat) (fun i _ => Nat.zero_le _) hx
  have h2 : x ≤ (x.toNat : ℤ) := Int.self_le_toNat x
  have h3 : (x.toNat : ℤ) ≤ ((∑ x ∈ X, x.toNat : ℕ) : ℤ) := by exact_mod_cast h1
  linarith

theorem T6 : ∀ X : Finset ℤ, (∀ x ∈ X, 0 < x ∧ Odd x) → NoBig X (5 + 1 + 1) →
    X.card + 1 ≤ 2 ^ (5 + 1) :=
  T_step 5 (C_of_good good7) (T_step 4 (C_of_good good6) (T_step 3 (C_of_good good5)
    (T_step 2 (C_of_good good4) (T_step 1 (C_of_good good3) (T_step 0 (C_of_good good2) T0)))))

end OMA.E963H1

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R1.H1 := by
  intro O hO hD
  have hno : OMA.E963H1.NoBig O (5 + 1 + 1) :=
    fun D hDO hc hn => hD D hDO hc (OMA.E963H1.diss_of_noRel hn)
  have h := OMA.E963H1.T6 O hO hno
  norm_num at h ⊢
  omega
