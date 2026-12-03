import OMAStatements.S_oeis_a260160

namespace Proof_oeis_a260160

open OMA.S_oeis_a260160

/-!
## Part 1: Closed form for the recurrence `a` (OEIS A260160)
-/

lemma a_even (m : ℕ) : a (2 * m) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | m + 5 =>
      have hrec : a (2 * (m + 5)) = a (2 * (m + 4)) + a (2 * (m + 2)) - a (2 * (m + 1)) := by
        show a ((2 * m + 1) + 9) = _
        simp only [a]
        have e1 : 2 * m + 1 + 7 = 2 * (m + 4) := by omega
        have e2 : 2 * m + 1 + 3 = 2 * (m + 2) := by omega
        have e3 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [e1, e2, e3]
      rw [hrec, ih (m + 4) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega)]
      ring

lemma a_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k - 1) = ((k / 3 : ℕ) : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h4 : k ≤ 4
    · interval_cases k <;> decide
    · have hrec : a (2 * k - 1) = a (2 * (k - 1) - 1) + a (2 * (k - 3) - 1) - a (2 * (k - 4) - 1) := by
        obtain ⟨r, hr⟩ : ∃ r, 2 * k - 1 = r + 9 := ⟨2 * k - 10, by omega⟩
        rw [hr]
        simp only [a]
        have e1 : r + 7 = 2 * (k - 1) - 1 := by omega
        have e2 : r + 3 = 2 * (k - 3) - 1 := by omega
        have e3 : r + 1 = 2 * (k - 4) - 1 := by omega
        rw [e1, e2, e3]
      rw [hrec, ih (k - 1) (by omega) (by omega), ih (k - 3) (by omega) (by omega),
        ih (k - 4) (by omega) (by omega)]
      have hdiv : (k / 3 : ℕ) + (k - 4) / 3 = (k - 1) / 3 + (k - 3) / 3 := by omega
      omega

/-!
## Part 2: Valid diagonal sets and the even-grid case (`n = 2m`)
-/

def Valid (n : ℕ) (S : Finset (ℕ × ℕ × Bool)) : Prop :=
  (∀ p ∈ S, p.1 < n ∧ p.2.1 < n) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1) ∧ Disjoint (ends p) (ends q))

lemma valid_card_le_total {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : Valid n S) :
    S.card ≤ 2 * n * n := by
  have hsub : S ⊆ (Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact hS.1 p hp
  calc S.card ≤ ((Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card hsub
    _ = n * (n * 2) := by simp
    _ = 2 * n * n := by ring

lemma A264041_eq_of_bounds {n N : ℕ}
    (hub : ∀ S, Valid n S → S.card ≤ N)
    (hlb : ∃ S, Valid n S ∧ S.card = N) :
    A264041 n = N := by
  unfold A264041
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, by simp, by simp, by simp⟩
    · rintro k ⟨S, h1, h2, rfl⟩
      exact hub S ⟨h1, h2⟩
  · apply le_csSup
    · refine ⟨2 * n * n, ?_⟩
      rintro k ⟨S, h1, h2, rfl⟩
      exact valid_card_le_total ⟨h1, h2⟩
    · obtain ⟨S, ⟨h1, h2⟩, hcard⟩ := hlb
      exact ⟨S, h1, h2, hcard⟩

def oddYEnd (p : ℕ × ℕ × Bool) : ℕ × ℕ :=
  if p.2.1 % 2 = 0 then
    if p.2.2 then (p.1, p.2.1 + 1) else (p.1 + 1, p.2.1 + 1)
  else
    if p.2.2 then (p.1 + 1, p.2.1) else (p.1, p.2.1)

lemma oddYEnd_mem_ends (p : ℕ × ℕ × Bool) : oddYEnd p ∈ ends p := by
  unfold oddYEnd ends
  split_ifs <;> simp

lemma oddYEnd_mod (p : ℕ × ℕ × Bool) : (oddYEnd p).2 % 2 = 1 := by
  unfold oddYEnd
  split_ifs <;> dsimp <;> omega

lemma even_upper_bound (m : ℕ) (S : Finset (ℕ × ℕ × Bool)) (hS : Valid (2 * m) S) :
    S.card ≤ m * (2 * m + 1) := by
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (2 * m + 1)) ×ˢ ((Finset.range m).image fun b => 2 * b + 1)
  have hmaps : ∀ p ∈ S, oddYEnd p ∈ T := by
    intro p hp
    have hlt := hS.1 p hp
    have hmod := oddYEnd_mod p
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_image]
    refine ⟨?_, (oddYEnd p).2 / 2, ?_, ?_⟩
    · unfold oddYEnd; split_ifs <;> dsimp <;> omega
    · unfold oddYEnd at hmod ⊢; split_ifs at hmod ⊢ <;> dsimp at hmod ⊢ <;> omega
    · omega
  have hinj : Set.InjOn oddYEnd (S : Set (ℕ × ℕ × Bool)) := by
    intro p hp q hq heq
    by_contra hne
    have hdisj := (hS.2 p hp q hq hne).2
    have h1 := oddYEnd_mem_ends p
    have h2 := oddYEnd_mem_ends q
    rw [heq] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hle := Finset.card_le_card_of_injOn oddYEnd hmaps hinj
  have hTcard : T.card = m * (2 * m + 1) := by
    simp only [T, Finset.card_product, Finset.card_range]
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    ring
  omega

def evenDiags (m : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range m ×ˢ Finset.range m).image fun ab => (2 * ab.1, 2 * ab.2, false)) ∪
  (((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1).image
      fun ab => (2 * ab.1 + 1, 2 * ab.2, false)) ∪
  (((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2).image
      fun ab => (2 * ab.1, 2 * ab.2 + 1, false))

lemma mem_evenDiags_iff (m : ℕ) (p : ℕ × ℕ × Bool) :
    p ∈ evenDiags m ↔
      p.2.2 = false ∧ p.1 < 2 * m ∧ p.2.1 < 2 * m ∧
      ((p.1 % 2 = 0 ∧ p.2.1 % 2 = 0) ∨
       (p.1 % 2 = 1 ∧ p.2.1 % 2 = 0 ∧ p.2.1 / 2 ≤ p.1 / 2) ∨
       (p.1 % 2 = 0 ∧ p.2.1 % 2 = 1 ∧ p.1 / 2 ≤ p.2.1 / 2)) := by
  simp only [evenDiags, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ((⟨a, b, ⟨ha, hb⟩, rfl⟩ | ⟨a, b, ⟨⟨ha, hb⟩, hle⟩, rfl⟩) | ⟨a, b, ⟨⟨ha, hb⟩, hle⟩, rfl⟩)
    · dsimp; exact ⟨rfl, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · dsimp; exact ⟨rfl, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · dsimp; exact ⟨rfl, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩
  · rintro ⟨hb, h1, h2, hpar⟩
    rcases p with ⟨i, j, c⟩
    dsimp at hb h1 h2 hpar
    subst hb
    rcases hpar with ⟨hi, hj⟩ | ⟨hi, hj, hle⟩ | ⟨hi, hj, hle⟩
    · left; left; exact ⟨i / 2, j / 2, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · left; right; exact ⟨i / 2, j / 2, ⟨⟨by omega, by omega⟩, hle⟩, by ext <;> dsimp <;> omega⟩
    · right; exact ⟨i / 2, j / 2, ⟨⟨by omega, by omega⟩, hle⟩, by ext <;> dsimp <;> omega⟩

lemma even_lower_bound (m : ℕ) : Valid (2 * m) (evenDiags m) ∧ (evenDiags m).card = m * (2 * m + 1) := by
  constructor
  · refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · have h := (mem_evenDiags_iff m p).mp hp
      exact ⟨h.2.1, h.2.2.1⟩
    · have hp' := (mem_evenDiags_iff m p).mp hp
      have hq' := (mem_evenDiags_iff m q).mp hq
      rcases p with ⟨i1, j1, b1⟩
      rcases q with ⟨i2, j2, b2⟩
      dsimp at hp' hq'
      rcases hp' with ⟨rfl, h11, h12, hpar1⟩
      rcases hq' with ⟨rfl, h21, h22, hpar2⟩
      have hcell : i1 ≠ i2 ∨ j1 ≠ j2 := by
        by_contra hc; push Not at hc
        exact hne (by rw [hc.1, hc.2])
      refine ⟨hcell, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [ends, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
        simp only [Prod.mk.injEq] at h <;>
        rcases hpar1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        rcases hpar2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · set A := (Finset.range m ×ˢ Finset.range m).image fun ab => (2 * ab.1, 2 * ab.2, false)
    set B := ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1).image
      fun ab => (2 * ab.1 + 1, 2 * ab.2, false)
    set C := ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2).image
      fun ab => (2 * ab.1, 2 * ab.2 + 1, false)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image, Prod.exists] at hxA hxB
      rcases hxA with ⟨a1, b1, _, rfl⟩
      rcases hxB with ⟨a2, b2, _, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro x hxAB hxC
      simp only [A, B, C, Finset.mem_union, Finset.mem_image, Prod.exists] at hxAB hxC
      rcases hxC with ⟨a3, b3, _, rfl⟩
      rcases hxAB with ⟨a1, b1, _, heq⟩ | ⟨a2, b2, _, heq⟩ <;>
        (simp only [Prod.mk.injEq] at heq; omega)
    have hcardA : A.card = m * m := by
      rw [Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; ext <;> omega)]
      simp
    have hcardB : B.card = ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1).card :=
      Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hcardC : C.card = ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2).card :=
      Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hBCsum :
        ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1).card +
        ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2).card =
        m * m + m := by
      have hu : ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1) ∪
          ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2) =
          Finset.range m ×ˢ Finset.range m := by
        ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]; constructor <;> intro h <;> omega
      have hi : ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1) ∩
          ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2) =
          (Finset.range m).image fun a => (a, a) := by
        ext ⟨a, b⟩; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, h1⟩, ⟨_, h2⟩⟩; exact ⟨a, ha, rfl, by omega⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
      have hcard := Finset.card_union_add_card_inter
        ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.2 ≤ ab.1)
        ((Finset.range m ×ˢ Finset.range m).filter fun ab => ab.1 ≤ ab.2)
      rw [hu, hi, Finset.card_product, Finset.card_range,
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range] at hcard
      omega
    show (A ∪ B ∪ C).card = m * (2 * m + 1)
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
      hcardA, hcardB, hcardC]
    linarith

/-!
## Part 3: Fisher-Fitzpatrick Theorem via 2-pass separation and discrete IVT
-/

def IsFullSE (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ s ≤ 2 * k - 2, f s < k ∧ f s ≤ s ∧ s - f s < k) ∧
  (∀ s < 2 * k - 2, f (s + 1) = f s ∨ f (s + 1) = f s + 1)

def sePts (k : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * k - 1)).image fun s => (f s, s - f s)

noncomputable def kth {p : ℕ} (v : Fin p → ℕ) (i : ℕ) : ℕ :=
  sInf {x : ℕ | i + 1 ≤ (Finset.univ.filter fun j : Fin p => v j ≤ x).card}

lemma kth_le_iff {p : ℕ} (v : Fin p → ℕ) {i : ℕ} (hi : i < p) (y : ℕ) :
    kth v i ≤ y ↔ i + 1 ≤ (Finset.univ.filter fun j : Fin p => v j ≤ y).card := by
  set S : Set ℕ := {x : ℕ | i + 1 ≤ (Finset.univ.filter fun j : Fin p => v j ≤ x).card}
  have hne : S.Nonempty := by
    refine ⟨Finset.univ.sup v, ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin p => v j ≤ Finset.univ.sup v) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_sup (Finset.mem_univ j)
    show i + 1 ≤ _
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  constructor
  · intro hle
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    have hsub : (Finset.univ.filter fun j : Fin p => v j ≤ sInf S) ⊆
        (Finset.univ.filter fun j : Fin p => v j ≤ y) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hle
    exact le_trans hmem (Finset.card_le_card hsub)
  · intro hy
    exact Nat.sInf_le hy

lemma kth_mono_idx {p : ℕ} (v : Fin p → ℕ) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2 : i₂ < p) :
    kth v i₁ ≤ kth v i₂ := by
  rw [kth_le_iff v (by omega)]
  have h := (kth_le_iff v h2 (kth v i₂)).mp le_rfl
  omega

lemma kth_mono_val {p : ℕ} {v w : Fin p → ℕ} (hvw : ∀ j, v j ≤ w j) {i : ℕ} (hi : i < p) :
    kth v i ≤ kth w i := by
  rw [kth_le_iff v hi]
  have h := (kth_le_iff w hi (kth w i)).mp le_rfl
  refine h.trans (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (hvw j).trans hj

lemma kth_step_le {p : ℕ} {v w : Fin p → ℕ} (hvw : ∀ j, w j ≤ v j + 1) {i : ℕ} (hi : i < p) :
    kth w i ≤ kth v i + 1 := by
  rw [kth_le_iff w hi]
  have h := (kth_le_iff v hi (kth v i)).mp le_rfl
  refine h.trans (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have := hvw j; omega

lemma kth_ge_of_forall {p : ℕ} {v : Fin p → ℕ} {a : ℕ} (ha : ∀ j, a ≤ v j) {i : ℕ} (hi : i < p) :
    a ≤ kth v i := by
  by_contra hlt
  push Not at hlt
  have h := (kth_le_iff v hi (kth v i)).mp le_rfl
  have hemp : (Finset.univ.filter fun j : Fin p => v j ≤ kth v i) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := ha j; omega
  rw [hemp] at h; simp at h

lemma kth_le_of_forall {p : ℕ} {v : Fin p → ℕ} {b : ℕ} (hb : ∀ j, v j ≤ b) {i : ℕ} (hi : i < p) :
    kth v i ≤ b := by
  rw [kth_le_iff v hi]
  have hfilt : (Finset.univ.filter fun j : Fin p => v j ≤ b) = Finset.univ := by
    ext j; simp [hb j]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  omega

lemma exists_kth_eq {p : ℕ} (v : Fin p → ℕ) (j₀ : Fin p) :
    ∃ i < p, kth v i = v j₀ := by
  set F := Finset.univ.filter fun j : Fin p => v j ≤ v j₀
  have hj₀ : j₀ ∈ F := by simp [F]
  have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨j₀, hj₀⟩
  have hle : F.card ≤ p := by
    calc F.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = p := by simp
  refine ⟨F.card - 1, by omega, ?_⟩
  have hi : F.card - 1 < p := by omega
  have h1 : kth v (F.card - 1) ≤ v j₀ := by
    rw [kth_le_iff v hi]; show F.card - 1 + 1 ≤ F.card; omega
  by_contra hne
  have hlt : kth v (F.card - 1) < v j₀ := by omega
  have h2 := (kth_le_iff v hi (kth v (F.card - 1))).mp le_rfl
  have hssub : (Finset.univ.filter fun j : Fin p => v j ≤ kth v (F.card - 1)) ⊂ F := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j₀, hj₀, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hj hlt.le
  have hcard_lt := Finset.card_lt_card hssub
  omega

def pass1 (r : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => r 0 s
  | i + 1, s => max (r (i + 1) s) (pass1 r i s + 1)

lemma pass1_strictMono (r : ℕ → ℕ → ℕ) (s : ℕ) {i₁ i₂ : ℕ} (h : i₁ < i₂) :
    pass1 r i₁ s + (i₂ - i₁) ≤ pass1 r i₂ s := by
  induction i₂ with
  | zero => omega
  | succ i₂ ih =>
    by_cases heq : i₁ = i₂
    · subst heq; simp only [pass1, Nat.add_sub_cancel_left]; exact le_max_right _ _
    · have h1 := ih (by omega)
      have h2 : pass1 r i₂ s + 1 ≤ pass1 r (i₂ + 1) s := le_max_right _ _
      omega

lemma pass1_step (r : ℕ → ℕ → ℕ) {s : ℕ}
    (hr : ∀ i, r i (s + 1) = r i s ∨ r i (s + 1) = r i s + 1) (i : ℕ) :
    pass1 r i (s + 1) = pass1 r i s ∨ pass1 r i (s + 1) = pass1 r i s + 1 := by
  induction i with
  | zero => exact hr 0
  | succ i ih =>
    simp only [pass1]
    have h1 := hr (i + 1)
    rcases h1 with h1 | h1 <;> rcases ih with h2 | h2 <;> omega

lemma pass1_ge_r0 (r : ℕ → ℕ → ℕ) (i s : ℕ) : r 0 s + i ≤ pass1 r i s := by
  induction i with
  | zero => simp [pass1]
  | succ i ih =>
    have h : pass1 r i s + 1 ≤ pass1 r (i + 1) s := le_max_right _ _
    omega

lemma exists_pass1_eq {r : ℕ → ℕ → ℕ} {p s : ℕ}
    (hmono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < p → r i₁ s ≤ r i₂ s)
    {j : ℕ} (hj : j < p) :
    ∃ t < p, pass1 r t s = r j s := by
  -- Pick smallest i ≤ j with r i s = r j s
  have hne : {i : ℕ | i ≤ j ∧ r i s = r j s}.Nonempty := ⟨j, le_rfl, rfl⟩
  set i := sInf {i : ℕ | i ≤ j ∧ r i s = r j s}
  have hi_mem : i ≤ j ∧ r i s = r j s := Nat.sInf_mem hne
  have hi_lt : i < p := by omega
  by_cases hi0 : i = 0
  · exact ⟨0, by omega, by simp [pass1, ← hi0, hi_mem.2]⟩
  · have hprev_lt : r (i - 1) s < r i s := by
      have hle := hmono (i - 1) i (by omega) hi_lt
      by_contra hge
      have heq : r (i - 1) s = r j s := by omega
      have hle_inf : i ≤ i - 1 := Nat.sInf_le ⟨by omega, heq⟩
      omega
    by_cases hcase : pass1 r (i - 1) s < r i s
    · refine ⟨i, hi_lt, ?_⟩
      obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have h1 : pass1 r i' s < r (i' + 1) s := by simpa [hi'] using hcase
      have h2 : r (i' + 1) s = r j s := by simpa [hi'] using hi_mem.2
      rw [hi']
      show max (r (i' + 1) s) (pass1 r i' s + 1) = r j s
      omega
    · push Not at hcase
      have h0_lt : pass1 r 0 s < r i s := by
        have := hmono 0 (i - 1) (by omega) (by omega)
        simp only [pass1]; omega
      -- Find largest t < i with pass1 r t s ≤ r i s
      have hex : ∃ t < i, pass1 r t s = r i s := by
        -- Induction on m from 0 to i - 1: since pass1 r 0 s < r i s ≤ pass1 r (i-1) s
        suffices ∀ m < i, r i s ≤ pass1 r m s → ∃ t ≤ m, pass1 r t s = r i s by
          obtain ⟨t, ht1, ht2⟩ := this (i - 1) (by omega) hcase
          exact ⟨t, by omega, ht2⟩
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hm hle
          by_cases hpm : r i s ≤ pass1 r m s
          · obtain ⟨t, ht1, ht2⟩ := ih (by omega) hpm
            exact ⟨t, by omega, ht2⟩
          · refine ⟨m + 1, le_rfl, ?_⟩
            have hrm : r (m + 1) s < r i s := by
              have := hmono (m + 1) (i - 1) (by omega) (by omega)
              omega
            simp only [pass1] at hle ⊢
            omega
      obtain ⟨t, ht1, ht2⟩ := hex
      exact ⟨t, by omega, ht2.trans hi_mem.2⟩

def pass2 (k p : ℕ) (r : ℕ → ℕ → ℕ) (i s : ℕ) : ℕ :=
  min (pass1 r i s) (min (k - 1) s - (p - 1 - i))

lemma pass2_strictMono (k p : ℕ) (r : ℕ → ℕ → ℕ) {s : ℕ} (hs : p - 1 ≤ s) (hpk : p ≤ k)
    {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (hi₂ : i₂ < p) :
    pass2 k p r i₁ s < pass2 k p r i₂ s := by
  have ha := pass1_strictMono r s h12
  simp only [pass2]
  omega

lemma pass2_step (k p : ℕ) (r : ℕ → ℕ → ℕ) {s : ℕ}
    (hr : ∀ i, r i (s + 1) = r i s ∨ r i (s + 1) = r i s + 1) {i : ℕ} :
    pass2 k p r i (s + 1) = pass2 k p r i s ∨ pass2 k p r i (s + 1) = pass2 k p r i s + 1 := by
  have ha := pass1_step r hr i
  simp only [pass2]
  rcases ha with ha | ha <;> omega

lemma pass2_bounds (k p : ℕ) (r : ℕ → ℕ → ℕ) {s : ℕ}
    (hs1 : p - 1 ≤ s) (hs2 : s ≤ 2 * k - 1 - p) (hpk : p ≤ k)
    (hr0 : ∀ s' ≤ 2 * k - 2, s' - r 0 s' < k) {i : ℕ} (hi : i < p) :
    pass2 k p r i s < k ∧ pass2 k p r i s ≤ s ∧ s - pass2 k p r i s < k := by
  have hge := pass1_ge_r0 r i s
  have h0 := hr0 s (by omega)
  simp only [pass2]
  omega

lemma pass2_start (k p : ℕ) (r : ℕ → ℕ → ℕ) (hpk : p ≤ k) {i : ℕ} (hi : i < p) :
    pass2 k p r i (p - 1) = i := by
  have hge := pass1_ge_r0 r i (p - 1)
  simp only [pass2]
  omega

lemma pass2_end (k p : ℕ) (r : ℕ → ℕ → ℕ) (hpk : p ≤ k)
    (hr0 : 2 * k - 1 - p - r 0 (2 * k - 1 - p) < k) {i : ℕ} (hi : i < p) :
    pass2 k p r i (2 * k - 1 - p) = k - p + i := by
  have hge := pass1_ge_r0 r i (2 * k - 1 - p)
  simp only [pass2]
  omega

lemma exists_pass2_eq {k p : ℕ} {r : ℕ → ℕ → ℕ} {s : ℕ} (_hs : p - 1 ≤ s) (_hpk : p ≤ k)
    (hmono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < p → r i₁ s ≤ r i₂ s)
    (hub : ∀ j < p, r j s ≤ min (k - 1) s)
    {j : ℕ} (hj : j < p) :
    ∃ i < p, pass2 k p r i s = r j s := by
  obtain ⟨t, ht, hta⟩ := exists_pass1_eq hmono hj
  set u := min (k - 1) s
  have hru : r j s ≤ u := hub j hj
  by_cases hcase : r j s ≤ u - (p - 1 - t)
  · refine ⟨t, ht, ?_⟩
    simp only [pass2, hta]
    omega
  · set i := (p - 1) - (u - r j s)
    have hti : t < i := by omega
    have hip : i < p := by omega
    have hai : pass1 r t s + (i - t) ≤ pass1 r i s := pass1_strictMono r s hti
    refine ⟨i, hip, ?_⟩
    simp only [pass2]
    omega

lemma discrete_ivt (N : ℕ) (h : ℕ → ℤ)
    (h0 : h 0 ≤ 0) (hN : 0 ≤ h N)
    (heven : ∀ t ≤ N, h t % 2 = 0)
    (hstep : ∀ t < N, h (t + 1) - h t = 0 ∨ h (t + 1) - h t = 2) :
    ∃ t ≤ N, h t = 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases h' : 0 ≤ h N
    · obtain ⟨t, ht1, ht2⟩ := ih h' (fun t ht => heven t (by omega)) (fun t ht => hstep t (by omega))
      exact ⟨t, by omega, ht2⟩
    · have hN_ev := heven N (by omega)
      have hst := hstep N (by omega)
      exact ⟨N + 1, le_rfl, by omega⟩

-- Cardinality of {v ∈ [0,k-1]^2 : v.1 + v.2 < p - 1} is p*(p-1)/2 (for p ≤ k)
lemma card_corner_tl {k p : ℕ} (hpk : p ≤ k) :
    ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p - 1).card =
      p * (p - 1) / 2 := by
  cases p with
  | zero => simp
  | succ p =>
    simp only [Nat.add_sub_cancel]
    induction p with
    | zero => simp
    | succ p ih =>
      have hsplit : ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p + 1) =
          ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p) ∪
          ((Finset.range (p + 1)).image fun r => (r, p - r)) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hr, hc⟩, hlt⟩
          by_cases h : r + c < p
          · left; exact ⟨⟨hr, hc⟩, h⟩
          · right; exact ⟨r, by omega, rfl, by omega⟩
        · rintro (⟨⟨hr, hc⟩, hlt⟩ | ⟨x, hx, rfl, rfl⟩)
          · exact ⟨⟨hr, hc⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p)
          ((Finset.range (p + 1)).image fun r => (r, p - r)) := by
        rw [Finset.disjoint_left]
        rintro ⟨r, c⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨x, hx, rfl, rfl⟩
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega),
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
      have hdiv : (p + 1) * p / 2 + (p + 1) = (p + 2) * (p + 1) / 2 := by
        have hmul : (p + 2) * (p + 1) = (p + 1) * p + 2 * (p + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
      simpa only [show p + 1 + 1 = p + 2 by omega] using hdiv

lemma card_corner_br {k p : ℕ} (hpk : p ≤ k) :
    ((Finset.range k ×ˢ Finset.range k).filter fun v => 2 * k - 1 - p < v.1 + v.2).card =
      p * (p - 1) / 2 := by
  have hbij : ((Finset.range k ×ˢ Finset.range k).filter fun v => 2 * k - 1 - p < v.1 + v.2).card =
      ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p - 1).card := by
    refine Finset.card_bij (fun v _ => (k - 1 - v.1, k - 1 - v.2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro u hu v hv heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu hv
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hw
      refine ⟨(k - 1 - w.1, k - 1 - w.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · ext <;> dsimp <;> omega
  rw [hbij, card_corner_tl hpk]

-- 2-pass separation package for p SE-paths on {0, ..., k - 1}^2
structure SepSE (k p : ℕ) where
  r : Fin p → ℕ → ℕ
  bounds : ∀ i s, p - 1 ≤ s → s ≤ 2 * k - 1 - p → r i s < k ∧ r i s ≤ s ∧ s - r i s < k
  step : ∀ i s, p - 1 ≤ s → s < 2 * k - 1 - p → r i (s + 1) = r i s ∨ r i (s + 1) = r i s + 1
  strictMono : ∀ (i₁ i₂ : Fin p) s, i₁ < i₂ → p - 1 ≤ s → s ≤ 2 * k - 1 - p → r i₁ s < r i₂ s
  start_eq : ∀ i : Fin p, r i (p - 1) = i.val
  end_eq : ∀ i : Fin p, r i (2 * k - 1 - p) = k - p + i.val

def SepSE.pathPts {k p : ℕ} (S : SepSE k p) (i : Fin p) : Finset (ℕ × ℕ) :=
  (Finset.Icc (p - 1) (2 * k - 1 - p)).image fun s => (S.r i s, s - S.r i s)

def SepSE.unionSet {k p : ℕ} (S : SepSE k p) : Finset (ℕ × ℕ) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p - 1) ∪
  ((Finset.range k ×ˢ Finset.range k).filter fun v => 2 * k - 1 - p < v.1 + v.2) ∪
  Finset.univ.biUnion S.pathPts

lemma SepSE.pathPts_disjoint {k p : ℕ} (S : SepSE k p) {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) :
    Disjoint (S.pathPts i₁) (S.pathPts i₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [SepSE.pathPts, Finset.mem_image, Finset.mem_Icc] at hv1 hv2
  rcases hv1 with ⟨s1, ⟨hs1a, hs1b⟩, rfl⟩
  rcases hv2 with ⟨s2, ⟨hs2a, hs2b⟩, heq⟩
  have hb1 := S.bounds i₁ s1 hs1a hs1b
  have hb2 := S.bounds i₂ s2 hs2a hs2b
  simp only [Prod.mk.injEq] at heq
  have hs : s1 = s2 := by omega
  subst hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := S.strictMono i₁ i₂ s1 hlt hs1a hs1b; omega
  · have := S.strictMono i₂ i₁ s1 hgt hs1a hs1b; omega

lemma SepSE.card_unionSet {k p : ℕ} (S : SepSE k p) (hk : 1 ≤ k) (hpk : p ≤ k) :
    S.unionSet.card = 2 * k * p - p * p := by
  cases p with
  | zero =>
    simp only [SepSE.unionSet, Nat.zero_sub, Nat.not_lt_zero, Finset.filter_false, Finset.empty_union,
      Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty, mul_zero, Nat.sub_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    simp only [Finset.mem_product, Finset.mem_range] at hv
    omega
  | succ p =>
    set TL := (Finset.range k ×ˢ Finset.range k).filter fun v => v.1 + v.2 < p
    set BR := (Finset.range k ×ˢ Finset.range k).filter fun v => 2 * k - 1 - (p + 1) < v.1 + v.2
    set M := Finset.univ.biUnion S.pathPts
    have hTLBR : Disjoint TL BR := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [TL, BR, Finset.mem_filter] at h1 h2; omega
    have hM_sum : ∀ v ∈ M, p ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ 2 * k - 1 - (p + 1) := by
      intro v hv
      simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and, SepSE.pathPts,
        Finset.mem_image, Finset.mem_Icc] at hv
      rcases hv with ⟨i, s, ⟨hs1, hs2⟩, rfl⟩
      have hb := S.bounds i s hs1 hs2
      dsimp; omega
    have hdisjM : Disjoint (TL ∪ BR) M := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hm := hM_sum v h2
      simp only [TL, BR, Finset.mem_union, Finset.mem_filter] at h1
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    have hcard_path : ∀ i : Fin (p + 1), (S.pathPts i).card = 2 * k + 1 - 2 * (p + 1) := by
      intro i
      unfold SepSE.pathPts
      rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hs1 hs2
        have hb1 := S.bounds i s1 hs1.1 hs1.2
        have hb2 := S.bounds i s2 hs2.1 hs2.2
        simp only [Prod.mk.injEq] at heq
        omega
    have hcardM : M.card = (p + 1) * (2 * k + 1 - 2 * (p + 1)) := by
      rw [Finset.card_biUnion (fun i _ j _ hij => S.pathPts_disjoint hij)]
      simp only [hcard_path, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hTL : TL.card = (p + 1) * p / 2 := card_corner_tl hpk
    have hBR : BR.card = (p + 1) * p / 2 := card_corner_br hpk
    show (TL ∪ BR ∪ M).card = 2 * k * (p + 1) - (p + 1) * (p + 1)
    rw [Finset.card_union_of_disjoint hdisjM, Finset.card_union_of_disjoint hTLBR, hTL, hBR, hcardM]
    have hev : 2 ∣ (p + 1) * p := (Nat.even_mul_pred_self (p + 1)).two_dvd
    have hmul : (p + 1) * (2 * k + 1 - 2 * (p + 1)) = (p + 1) * (2 * k + 1) - (p + 1) * (2 * (p + 1)) :=
      Nat.mul_sub_left_distrib _ _ _
    have hle1 : 2 * (p + 1) ≤ 2 * k + 1 := by omega
    have hle2 : (p + 1) * (2 * (p + 1)) ≤ (p + 1) * (2 * k + 1) := Nat.mul_le_mul_left _ hle1
    obtain ⟨t, ht⟩ := hev
    have ht' : (p + 1) * p / 2 = t := by omega
    rw [ht']
    zify [hle2, show (p + 1) * (p + 1) ≤ 2 * k * (p + 1) by nlinarith] at hmul ⊢
    have htz : (2 : ℤ) * (t : ℤ) = ((p + 1 : ℕ) : ℤ) * (p : ℕ) := by exact_mod_cast ht.symm
    push_cast at hmul htz ⊢
    linarith

lemma exists_sepSE {k p : ℕ} (hk : 1 ≤ k) (hpk : p ≤ k)
    (F : Fin p → ℕ → ℕ) (hF : ∀ j, IsFullSE k (F j)) :
    ∃ S : SepSE k p, ∀ j : Fin p, sePts k (F j) ⊆ S.unionSet := by
  let r : ℕ → ℕ → ℕ := fun i s => kth (fun j => F j s) i
  have hr_step : ∀ s < 2 * k - 2, ∀ i < p, r i (s + 1) = r i s ∨ r i (s + 1) = r i s + 1 := by
    intro s hs i hi
    have hle : r i s ≤ r i (s + 1) := kth_mono_val (fun j => by
      rcases (hF j).2 s hs with h | h <;> omega) hi
    have hup : r i (s + 1) ≤ r i s + 1 := kth_step_le (fun j => by
      rcases (hF j).2 s hs with h | h <;> omega) hi
    omega
  -- Extend r slightly so pass1_step works for all i (define r' i s = if i < p then r i s else 0)
  let r' : ℕ → ℕ → ℕ := fun i s => if i < p then r i s else 0
  have hr'_step : ∀ s < 2 * k - 2, ∀ i, r' i (s + 1) = r' i s ∨ r' i (s + 1) = r' i s + 1 := by
    intro s hs i
    by_cases hi : i < p
    · simpa [r', hi] using hr_step s hs i hi
    · simp [r', hi]
  have hr'0_bound : ∀ s ≤ 2 * k - 2, p > 0 → s - r' 0 s < k := by
    intro s hs hp
    have hge : s + 1 - k ≤ r 0 s := by
      apply kth_ge_of_forall _ hp
      intro j; have := (hF j).1 s hs; omega
    simp only [r', hp, ↓reduceIte]
    omega
  have hr'0_eq : ∀ s, p > 0 → r' 0 s = r 0 s := by intro s hp; simp [r', hp]
  refine ⟨{
    r := fun i s => pass2 k p r' i.val s
    bounds := fun i s hs1 hs2 => by
      have hp : 0 < p := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      exact pass2_bounds k p r' hs1 hs2 hpk (fun s' hs' => hr'0_bound s' hs' hp) i.isLt
    step := fun i s _ hs2 =>
      pass2_step k p r' (hr'_step s (by have := i.isLt; omega))
    strictMono := fun i₁ i₂ s h12 hs1 _ =>
      pass2_strictMono k p r' hs1 hpk h12 i₂.isLt
    start_eq := fun i => pass2_start k p r' hpk i.isLt
    end_eq := fun i => by
      have hp : 0 < p := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      exact pass2_end k p r' hpk (hr'0_bound (2 * k - 1 - p) (by omega) hp) i.isLt
  }, ?_⟩
  intro j v hv
  simp only [sePts, Finset.mem_image, Finset.mem_range] at hv
  rcases hv with ⟨s, hs, rfl⟩
  have hb := (hF j).1 s (by omega)
  have hsum : F j s + (s - F j s) = s := by omega
  simp only [SepSE.unionSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, SepSE.pathPts,
    Finset.mem_image, Finset.mem_Icc]
  by_cases hlt : s < p - 1
  · left; left; exact ⟨⟨hb.1, hb.2.2⟩, by omega⟩
  · by_cases hgt : 2 * k - 1 - p < s
    · left; right; exact ⟨⟨hb.1, hb.2.2⟩, by omega⟩
    · right
      obtain ⟨idx, hidx, heq⟩ := exists_kth_eq (fun j' => F j' s) j
      have hmono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < p → r' i₁ s ≤ r' i₂ s := by
        intro i₁ i₂ h12 h2
        simp only [r', h2, show i₁ < p by omega, ↓reduceIte]
        exact kth_mono_idx _ h12 h2
      have hub : ∀ idx' < p, r' idx' s ≤ min (k - 1) s := by
        intro idx' hidx'
        simp only [r', hidx', ↓reduceIte]
        apply kth_le_of_forall _ hidx'
        intro j'; have := (hF j').1 s (by omega); omega
      obtain ⟨i, hi, hpass⟩ := exists_pass2_eq (k := k) (p := p) (r := r') (s := s)
        (by omega) hpk hmono hub hidx
      refine ⟨⟨i, hi⟩, s, ⟨by omega, by omega⟩, ?_⟩
      have hr'eq : r' idx s = F j s := by simp [r', hidx, r, heq]
      dsimp
      rw [hpass, hr'eq]

-- Full SW path is just a horizontally flipped full SE path!
def IsFullSW (k : ℕ) (g : ℕ → ℕ) : Prop := IsFullSE k g

def swPts (k : ℕ) (g : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * k - 1)).image fun t => (g t, k - 1 - (t - g t))

lemma fisher_fitzpatrick {k p q : ℕ} (hk : 1 ≤ k)
    (A : Fin p → ℕ → ℕ) (hA : ∀ i, IsFullSE k (A i))
    (B : Fin q → ℕ → ℕ) (hB : ∀ j, IsFullSW k (B j))
    (hcov : ∀ r < k, ∀ c < k, (∃ i, (r, c) ∈ sePts k (A i)) ∨ (∃ j, (r, c) ∈ swPts k (B j))) :
    2 * k ≤ 3 * (p + q) := by
  by_cases hpq : k < p + q
  · omega
  push Not at hpq
  have hpk : p ≤ k := by omega
  have hqk : q ≤ k := by omega
  obtain ⟨SA, hSA⟩ := exists_sepSE hk hpk A hA
  obtain ⟨SB, hSB⟩ := exists_sepSE hk hqk B hB
  -- Flip SB horizontally to get UB and Btilde_j!
  let flip : ℕ × ℕ → ℕ × ℕ := fun v => (v.1, k - 1 - v.2)
  have hflip_inj : ∀ u v : ℕ × ℕ, u.1 < k → u.2 < k → v.1 < k → v.2 < k →
      flip u = flip v → u = v := by
    intro u v _ hu2 _ hv2 heq
    simp only [flip, Prod.mk.injEq] at heq
    ext <;> omega
  have hSB_sub : SB.unionSet ⊆ Finset.range k ×ˢ Finset.range k := by
    intro v hv
    simp only [SepSE.unionSet, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, SepSE.pathPts, Finset.mem_image, Finset.mem_Icc] at hv
    rcases hv with (⟨h, _⟩ | ⟨h, _⟩) | ⟨j, t, ⟨ht1, ht2⟩, rfl⟩
    · exact h
    · exact h
    · have hb := SB.bounds j t ht1 ht2
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hb.1, hb.2.2⟩
  let UA := SA.unionSet
  let UB := SB.unionSet.image flip
  have hcardUA : UA.card = 2 * k * p - p * p := SA.card_unionSet hk hpk
  have hcardUB : UB.card = 2 * k * q - q * q := by
    rw [Finset.card_image_of_injOn]
    · exact SB.card_unionSet hk hqk
    · intro u hu v hv heq
      have hu' := Finset.mem_product.mp (hSB_sub hu)
      have hv' := Finset.mem_product.mp (hSB_sub hv)
      exact hflip_inj u v (Finset.mem_range.mp hu'.1) (Finset.mem_range.mp hu'.2)
        (Finset.mem_range.mp hv'.1) (Finset.mem_range.mp hv'.2) heq
  have hcov_U : Finset.range k ×ˢ Finset.range k ⊆ UA ∪ UB := by
    intro v hv
    simp only [Finset.mem_product, Finset.mem_range] at hv
    rcases hcov v.1 hv.1 v.2 hv.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Finset.mem_union_left _ (hSA i hi)
    · apply Finset.mem_union_right
      simp only [UB, Finset.mem_image]
      refine ⟨(v.1, k - 1 - v.2), ?_, ?_⟩
      · apply hSB j
        simp only [swPts, Finset.mem_image, Finset.mem_range] at hj
        rcases hj with ⟨t, ht, hvt⟩
        simp only [sePts, Finset.mem_image, Finset.mem_range]
        have hbt := (hB j).1 t (by omega)
        refine ⟨t, ht, ?_⟩
        simp only [Prod.mk.injEq] at hvt ⊢
        exact ⟨hvt.1, by omega⟩
      · ext
        · simp [flip]
        · simp [flip]; omega
  -- Prove (UA ∩ UB).card ≥ p * q via disjoint Btilde j ⊆ UB with |(UA ∩ Btilde j)| ≥ p!
  let Btilde : Fin q → Finset (ℕ × ℕ) := fun j =>
    (SB.pathPts j).image flip ∪
    ((Finset.Ioo (k - q + j.val) k).image fun c => (j.val, c)) ∪
    ((Finset.Ioo (k - q + j.val) k).image fun r => (r, j.val))
  have hBtilde_sub : ∀ j : Fin q, Btilde j ⊆ UB := by
    intro j v hv
    simp only [Btilde, Finset.mem_union, Finset.mem_image, Finset.mem_Ioo] at hv
    rcases hv with (⟨u, hu, rfl⟩ | ⟨c, ⟨hc1, hc2⟩, rfl⟩) | ⟨r, ⟨hr1, hr2⟩, rfl⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩))
    · simp only [UB, Finset.mem_image]
      refine ⟨(j.val, k - 1 - c), ?_, by simp only [flip, Prod.mk.injEq, true_and]; omega⟩
      apply Finset.mem_union_left; apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [UB, Finset.mem_image]
      refine ⟨(r, k - 1 - j.val), ?_, by simp only [flip, Prod.mk.injEq, true_and]; omega⟩
      apply Finset.mem_union_left; apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hBtilde_disj : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ → Disjoint (Btilde j₁) (Btilde j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hdiff_path : ∀ (j : Fin q) (u : ℕ × ℕ), u ∈ (SB.pathPts j).image flip →
        (q : ℤ) - (k : ℤ) ≤ (u.1 : ℤ) - (u.2 : ℤ) ∧ (u.1 : ℤ) - (u.2 : ℤ) ≤ (k : ℤ) - (q : ℤ) := by
      intro j u hu
      simp only [Finset.mem_image, SepSE.pathPts, Finset.mem_Icc] at hu
      rcases hu with ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      have hb := SB.bounds j t ht1 ht2
      dsimp [flip]; omega
    simp only [Btilde, Finset.mem_union] at hv1 hv2
    rcases hv1 with (h1 | h1) | h1 <;> rcases hv2 with (h2 | h2) | h2
    · simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨u1, hu1, rfl⟩
      rcases h2 with ⟨u2, hu2, heq⟩
      have hu1_in := Finset.mem_product.mp
        (hSB_sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hu1⟩)))
      have hu2_in := Finset.mem_product.mp
        (hSB_sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hu2⟩)))
      have hEq : u1 = u2 := hflip_inj u1 u2
        (Finset.mem_range.mp hu1_in.1) (Finset.mem_range.mp hu1_in.2)
        (Finset.mem_range.mp hu2_in.1) (Finset.mem_range.mp hu2_in.2) heq.symm
      subst hEq
      exact Finset.disjoint_left.mp (SB.pathPts_disjoint hne) hu1 hu2
    · have hd := hdiff_path j₁ v h1
      simp only [Finset.mem_image, Finset.mem_Ioo] at h2
      rcases h2 with ⟨c, ⟨hc1, hc2⟩, rfl⟩; dsimp at hd; omega
    · have hd := hdiff_path j₁ v h1
      simp only [Finset.mem_image, Finset.mem_Ioo] at h2
      rcases h2 with ⟨r, ⟨hr1, hr2⟩, rfl⟩; dsimp at hd; omega
    · have hd := hdiff_path j₂ v h2
      simp only [Finset.mem_image, Finset.mem_Ioo] at h1
      rcases h1 with ⟨c, ⟨hc1, hc2⟩, rfl⟩; dsimp at hd; omega
    · simp only [Finset.mem_image, Finset.mem_Ioo] at h1 h2
      rcases h1 with ⟨c1, _, rfl⟩; rcases h2 with ⟨c2, _, heq⟩
      exact hne (Fin.ext (Prod.mk.inj heq).1.symm)
    · simp only [Finset.mem_image, Finset.mem_Ioo] at h1 h2
      rcases h1 with ⟨c1, ⟨hc1, _⟩, rfl⟩; rcases h2 with ⟨r2, ⟨hr2, _⟩, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
    · have hd := hdiff_path j₂ v h2
      simp only [Finset.mem_image, Finset.mem_Ioo] at h1
      rcases h1 with ⟨r, ⟨hr1, hr2⟩, rfl⟩; dsimp at hd; omega
    · simp only [Finset.mem_image, Finset.mem_Ioo] at h1 h2
      rcases h1 with ⟨r1, ⟨hr1, _⟩, rfl⟩; rcases h2 with ⟨c2, ⟨hc2, _⟩, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
    · simp only [Finset.mem_image, Finset.mem_Ioo] at h1 h2
      rcases h1 with ⟨r1, _, rfl⟩; rcases h2 with ⟨r2, _, heq⟩
      exact hne (Fin.ext (Prod.mk.inj heq).2.symm)
  -- For each j : Fin q, prove p ≤ (UA ∩ Btilde j).card!
  have hinter_j : ∀ j : Fin q, p ≤ (UA ∩ Btilde j).card := by
    intro j
    -- Define the unique point ptB j d on main diagonal d ∈ [-(k - 1 - j), k - 1 - j]
    -- and extended anti-diagonal sum sB j d on all d : ℤ!
    let ptB : ℤ → ℕ × ℕ := fun d =>
      if d < (q : ℤ) - (k : ℤ) then
        (j.val, (j.val - d).toNat)
      else if (k : ℤ) - (q : ℤ) < d then
        ((j.val + d).toNat, j.val)
      else
        let t := (d + (k : ℤ) - 1).toNat
        (SB.r j t, k - 1 - (t - SB.r j t))
    let sB : ℤ → ℤ := fun d =>
      if d < -((k - 1 - j.val : ℕ) : ℤ) then
        2 * (j.val : ℤ) - d
      else if ((k - 1 - j.val : ℕ) : ℤ) < d then
        d + 2 * (j.val : ℤ)
      else
        ((ptB d).1 : ℤ) + ((ptB d).2 : ℤ)
    have hptB_in : ∀ d : ℤ, -((k - 1 - j.val : ℕ) : ℤ) ≤ d → d ≤ ((k - 1 - j.val : ℕ) : ℤ) →
        ptB d ∈ Btilde j ∧ ((ptB d).1 : ℤ) - ((ptB d).2 : ℤ) = d := by
      intro d hd1 hd2
      have hjq : j.val < q := j.isLt
      simp only [ptB]
      split_ifs with hlt hgt
      · refine ⟨?_, by omega⟩
        apply Finset.mem_union_left; apply Finset.mem_union_right
        simp only [Finset.mem_image, Finset.mem_Ioo]
        exact ⟨(j.val - d).toNat, ⟨by omega, by omega⟩, rfl⟩
      · refine ⟨?_, by omega⟩
        apply Finset.mem_union_right
        simp only [Finset.mem_image, Finset.mem_Ioo]
        exact ⟨(j.val + d).toNat, ⟨by omega, by omega⟩, rfl⟩
      · set t := (d + (k : ℤ) - 1).toNat
        have ht1 : q - 1 ≤ t := by omega
        have ht2 : t ≤ 2 * k - 1 - q := by omega
        have hb := SB.bounds j t ht1 ht2
        refine ⟨?_, by dsimp; omega⟩
        apply Finset.mem_union_left; apply Finset.mem_union_left
        simp only [Finset.mem_image, SepSE.pathPts, Finset.mem_Icc]
        exact ⟨(SB.r j t, t - SB.r j t), ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
    have hsB_even : ∀ d : ℤ, (sB d - d) % 2 = 0 := by
      intro d
      simp only [sB]
      split_ifs with h1 h2
      · omega
      · omega
      · have hp := (hptB_in d (by omega) (by omega)).2; omega
    have hsB_step : ∀ d : ℤ, sB (d + 1) - sB d = 1 ∨ sB (d + 1) - sB d = -1 := by
      intro d
      have hjq : j.val < q := j.isLt
      have hstart := SB.start_eq j
      have hend := SB.end_eq j
      -- Compute sB at each regime explicitly
      have hval_lo : ∀ x : ℤ, x < (q : ℤ) - (k : ℤ) → sB x = 2 * (j.val : ℤ) - x := by
        intro x hx; simp only [sB, ptB]
        split_ifs <;> omega
      have hval_hi : ∀ x : ℤ, (k : ℤ) - (q : ℤ) < x → sB x = x + 2 * (j.val : ℤ) := by
        intro x hx; simp only [sB, ptB]
        split_ifs <;> omega
      have hval_mid : ∀ x : ℤ, (q : ℤ) - (k : ℤ) ≤ x → x ≤ (k : ℤ) - (q : ℤ) →
          sB x = 2 * (SB.r j (x + (k : ℤ) - 1).toNat : ℤ) - x := by
        intro x hx1 hx2
        have h1 : ¬ x < -((k - 1 - j.val : ℕ) : ℤ) := by omega
        have h2 : ¬ ((k - 1 - j.val : ℕ) : ℤ) < x := by omega
        have h3 : ¬ x < (q : ℤ) - (k : ℤ) := by omega
        have h4 : ¬ (k : ℤ) - (q : ℤ) < x := by omega
        simp only [sB, h1, h2, ↓reduceIte, ptB, h3, h4]
        have hb := SB.bounds j (x + (k : ℤ) - 1).toNat (by omega) (by omega)
        omega
      by_cases h1 : d + 1 < (q : ℤ) - (k : ℤ)
      · rw [hval_lo (d + 1) h1, hval_lo d (by omega)]; right; ring
      · by_cases h2 : d < (q : ℤ) - (k : ℤ)
        · have hd_eq : d + 1 = (q : ℤ) - (k : ℤ) := by omega
          rw [hval_lo d h2, hval_mid (d + 1) (by omega) (by omega)]
          have ht : ((d + 1 + (k : ℤ) - 1).toNat) = q - 1 := by omega
          rw [ht, hstart]; right; omega
        · by_cases h3 : (k : ℤ) - (q : ℤ) < d
          · rw [hval_hi (d + 1) (by omega), hval_hi d h3]; left; ring
          · by_cases h4 : (k : ℤ) - (q : ℤ) < d + 1
            · have hd_eq : d = (k : ℤ) - (q : ℤ) := by omega
              rw [hval_hi (d + 1) h4, hval_mid d (by omega) (by omega)]
              have ht : ((d + (k : ℤ) - 1).toNat) = 2 * k - 1 - q := by omega
              rw [ht, hend]; left; omega
            · rw [hval_mid (d + 1) (by omega) (by omega), hval_mid d (by omega) (by omega)]
              set t := (d + (k : ℤ) - 1).toNat
              have ht1 : (d + 1 + (k : ℤ) - 1).toNat = t + 1 := by omega
              rw [ht1]
              rcases SB.step j t (by omega) (by omega) with hst | hst <;> omega
    -- Now for each i : Fin p, exhibit w_i ∈ UA ∩ Btilde j cleanly in 3 disjoint regions!
    have hex_w : ∀ i : Fin p, ∃ w ∈ UA ∩ Btilde j,
        (w.1 + w.2 < p - 1 ∧ (w.1 : ℤ) - (w.2 : ℤ) = 2 * (i.val : ℤ) + 1 - (p : ℤ)) ∨
        (2 * k - 1 - p < w.1 + w.2 ∧ (w.1 : ℤ) - (w.2 : ℤ) = 2 * (i.val : ℤ) + 1 - (p : ℤ)) ∨
        w ∈ SA.pathPts i := by
      intro i
      set di : ℤ := 2 * (i.val : ℤ) + 1 - (p : ℤ)
      have hdi1 : -((k - 1 - j.val : ℕ) : ℤ) ≤ di := by omega
      have hdi2 : di ≤ ((k - 1 - j.val : ℕ) : ℤ) := by omega
      have hpt_i := hptB_in di hdi1 hdi2
      have hpt_in_grid : (ptB di).1 < k ∧ (ptB di).2 < k := by
        have hsub := hBtilde_sub j hpt_i.1
        simp only [UB, Finset.mem_image] at hsub
        rcases hsub with ⟨u, hu, hu_eq⟩
        have hug := hSB_sub hu
        simp only [Finset.mem_product, Finset.mem_range] at hug
        rw [← hu_eq]; simp only [flip]; omega
      have hsB_di : sB di = ((ptB di).1 : ℤ) + ((ptB di).2 : ℤ) := by
        simp only [sB, show ¬ di < -((k - 1 - j.val : ℕ) : ℤ) by omega,
          show ¬ ((k - 1 - j.val : ℕ) : ℤ) < di by omega, ↓reduceIte]
      by_cases hcase1 : (ptB di).1 + (ptB di).2 < p - 1
      · refine ⟨ptB di, Finset.mem_inter.mpr ⟨?_, hpt_i.1⟩, Or.inl ⟨hcase1, hpt_i.2⟩⟩
        apply Finset.mem_union_left; apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨hpt_in_grid, hcase1⟩
      · by_cases hcase2 : 2 * k - 1 - p < (ptB di).1 + (ptB di).2
        · refine ⟨ptB di, Finset.mem_inter.mpr ⟨?_, hpt_i.1⟩, Or.inr (Or.inl ⟨hcase2, hpt_i.2⟩)⟩
          apply Finset.mem_union_left; apply Finset.mem_union_right
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨hpt_in_grid, hcase2⟩
        · -- Case 3: p - 1 ≤ sB di ≤ 2k - 1 - p, apply discrete_ivt along SA.pathPts i!
          set N : ℕ := 2 * k - 2 * p
          let h : ℕ → ℤ := fun t =>
            let s := p - 1 + t
            (s : ℤ) - sB (2 * (SA.r i s : ℤ) - (s : ℤ))
          have hh0 : h 0 ≤ 0 := by
            simp only [h, add_zero, SA.start_eq i]
            have hdeq : 2 * (i.val : ℤ) - ((p - 1 : ℕ) : ℤ) = di := by omega
            rw [hdeq, hsB_di]; omega
          have hhN : 0 ≤ h N := by
            simp only [h]
            have hs_eq : p - 1 + N = 2 * k - 1 - p := by omega
            rw [hs_eq, SA.end_eq i]
            have hdeq : 2 * ((k - p + i.val : ℕ) : ℤ) - ((2 * k - 1 - p : ℕ) : ℤ) = di := by omega
            rw [hdeq, hsB_di]; omega
          have hheven : ∀ t ≤ N, h t % 2 = 0 := by
            intro t _
            simp only [h]
            have := hsB_even (2 * (SA.r i (p - 1 + t) : ℤ) - ((p - 1 + t : ℕ) : ℤ))
            omega
          have hhstep : ∀ t < N, h (t + 1) - h t = 0 ∨ h (t + 1) - h t = 2 := by
            intro t ht
            simp only [h]
            have hs1 : p - 1 ≤ p - 1 + t := by omega
            have hs2 : p - 1 + t < 2 * k - 1 - p := by omega
            have hst := SA.step i (p - 1 + t) hs1 hs2
            have heq : p - 1 + (t + 1) = (p - 1 + t) + 1 := by omega
            rw [heq]
            set d0 : ℤ := 2 * (SA.r i (p - 1 + t) : ℤ) - ((p - 1 + t : ℕ) : ℤ)
            rcases hst with hst | hst
            · have hdeq : 2 * (SA.r i (p - 1 + t + 1) : ℤ) - ((p - 1 + t + 1 : ℕ) : ℤ) = d0 - 1 := by
                rw [hst]; push_cast; omega
              rw [hdeq]
              have hsB' := hsB_step (d0 - 1)
              rw [show d0 - 1 + 1 = d0 by ring] at hsB'
              push_cast; rcases hsB' with hsB' | hsB' <;> omega
            · have hdeq : 2 * (SA.r i (p - 1 + t + 1) : ℤ) - ((p - 1 + t + 1 : ℕ) : ℤ) = d0 + 1 := by
                rw [hst]; push_cast; omega
              rw [hdeq]
              have hsB' := hsB_step d0
              push_cast; rcases hsB' with hsB' | hsB' <;> omega
          obtain ⟨t0, ht0, hzero⟩ := discrete_ivt N h hh0 hhN hheven hhstep
          set s0 := p - 1 + t0
          set r0 := SA.r i s0
          set c0 := s0 - r0
          have hb0 := SA.bounds i s0 (by omega) (by omega)
          set d0 : ℤ := (r0 : ℤ) - (c0 : ℤ)
          have hd0_eq : 2 * (r0 : ℤ) - (s0 : ℤ) = d0 := by omega
          have hsz : (s0 : ℤ) = sB d0 := by
            simp only [h] at hzero
            have : (s0 : ℤ) - sB d0 = 0 := by rwa [← hd0_eq]
            omega
          -- Show d0 ∈ [-(k - 1 - j), k - 1 - j] because outside that range sB d0 > s0!
          have hd0_lo : -((k - 1 - j.val : ℕ) : ℤ) ≤ d0 := by
            by_contra hlt; push Not at hlt
            have hsB' : sB d0 = 2 * (j.val : ℤ) - d0 := by simp [sB, hlt]
            omega
          have hd0_hi : d0 ≤ ((k - 1 - j.val : ℕ) : ℤ) := by
            by_contra hgt; push Not at hgt
            have hsB' : sB d0 = d0 + 2 * (j.val : ℤ) := by
              simp [sB, hgt, show ¬ d0 < -((k - 1 - j.val : ℕ) : ℤ) by omega]
            omega
          have hpt0 := hptB_in d0 hd0_lo hd0_hi
          have hsB0 : sB d0 = ((ptB d0).1 : ℤ) + ((ptB d0).2 : ℤ) := by
            simp [sB, show ¬ d0 < -((k - 1 - j.val : ℕ) : ℤ) by omega,
              show ¬ ((k - 1 - j.val : ℕ) : ℤ) < d0 by omega]
          have hw_eq : (r0, c0) = ptB d0 := by
            ext <;> omega
          have hw_in_A : (r0, c0) ∈ SA.pathPts i := by
            simp only [SepSE.pathPts, Finset.mem_image, Finset.mem_Icc]
            exact ⟨s0, ⟨by omega, by omega⟩, rfl⟩
          refine ⟨(r0, c0), Finset.mem_inter.mpr ⟨?_, hw_eq ▸ hpt0.1⟩, Or.inr (Or.inr hw_in_A)⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw_in_A⟩)
    choose w hw_mem hw_tag using hex_w
    have hw_inj : Function.Injective w := by
      intro i1 i2 heq
      have ht1 := hw_tag i1
      have ht2 := hw_tag i2
      rw [heq] at ht1
      have hpath_sum : ∀ (i : Fin p) (u : ℕ × ℕ), u ∈ SA.pathPts i →
          p - 1 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ 2 * k - 1 - p := by
        intro i u hu
        simp only [SepSE.pathPts, Finset.mem_image, Finset.mem_Icc] at hu
        rcases hu with ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hb := SA.bounds i s hs1 hs2; dsimp; omega
      rcases ht1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1 <;>
        rcases ht2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2
      · exact Fin.ext (by omega)
      · omega
      · have := hpath_sum i2 (w i2) h2; omega
      · omega
      · exact Fin.ext (by omega)
      · have := hpath_sum i2 (w i2) h2; omega
      · have := hpath_sum i1 (w i2) h1; omega
      · have := hpath_sum i1 (w i2) h1; omega
      · by_contra hne
        exact Finset.disjoint_left.mp (SA.pathPts_disjoint hne) h1 h2
    calc p = (Finset.univ : Finset (Fin p)).card := by simp
      _ ≤ (UA ∩ Btilde j).card :=
        Finset.card_le_card_of_injOn w (fun i _ => hw_mem i) (fun a _ b _ h => hw_inj h)
  -- Sum over j : Fin q!
  have hinter_tot : p * q ≤ (UA ∩ UB).card := by
    have hsub : (Finset.univ.biUnion fun j : Fin q => UA ∩ Btilde j) ⊆ UA ∩ UB := by
      intro v hv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter] at hv
      rcases hv with ⟨j, hvA, hvB⟩
      exact Finset.mem_inter.mpr ⟨hvA, hBtilde_sub j hvB⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) (fun j => UA ∩ Btilde j) := by
      intro j1 _ j2 _ hne
      exact (hBtilde_disj j1 j2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    calc p * q = ∑ _j : Fin q, p := by simp [mul_comm]
      _ ≤ ∑ j : Fin q, (UA ∩ Btilde j).card := Finset.sum_le_sum fun j _ => hinter_j j
      _ = (Finset.univ.biUnion fun j : Fin q => UA ∩ Btilde j).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (UA ∩ UB).card := Finset.card_le_card hsub
  -- Combine via inclusion-exclusion: k^2 ≤ |UA ∪ UB| = |UA| + |UB| - |UA ∩ UB|
  have hkk : k * k ≤ (UA ∪ UB).card := by
    calc k * k = (Finset.range k ×ˢ Finset.range k).card := by simp
      _ ≤ (UA ∪ UB).card := Finset.card_le_card hcov_U
  have hie := Finset.card_union_add_card_inter UA UB
  have h1 : (k * k : ℤ) + (p * q : ℤ) ≤ (2 * k * p - p * p : ℕ) + (2 * k * q - q * q : ℕ) := by
    have : k * k + p * q ≤ UA.card + UB.card := by omega
    rw [hcardUA, hcardUB] at this
    exact_mod_cast this
  have hp_le : p * p ≤ 2 * k * p := by nlinarith
  have hq_le : q * q ≤ 2 * k * q := by nlinarith
  zify [hp_le, hq_le] at h1
  nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]

/-!
## Part 4: Odd-grid upper bound (`n = 2k - 1`) via chain-to-path extension and Fisher-Fitzpatrick
-/

def IsSEChain (k : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ v ∈ P, v.1 < k ∧ v.2 < k) ∧
  (∀ u ∈ P, ∀ v ∈ P, u.1 + u.2 ≤ v.1 + v.2 → u.1 ≤ v.1 ∧ u.2 ≤ v.2)

def extendSE (k : ℕ) (P : Finset (ℕ × ℕ)) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    let r := extendSE k P s
    if r + 1 < k ∧ ∀ v ∈ P, s < v.1 + v.2 → r + 1 ≤ v.1 then r + 1 else r

lemma extendSE_spec {k : ℕ} (hk : 1 ≤ k) {P : Finset (ℕ × ℕ)} (hP : IsSEChain k P) :
    IsFullSE k (extendSE k P) ∧ P ⊆ sePts k (extendSE k P) := by
  have hinv : ∀ s ≤ 2 * k - 2,
      (extendSE k P s < k ∧ extendSE k P s ≤ s ∧ s - extendSE k P s < k) ∧
      (∀ v ∈ P, s ≤ v.1 + v.2 → extendSE k P s ≤ v.1 ∧ s - extendSE k P s ≤ v.2) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [extendSE]
      refine ⟨⟨by omega, le_rfl, by omega⟩, fun v _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    | succ s ih =>
      intro hs
      obtain ⟨⟨hrk, hrs, hsrk⟩, hv_ih⟩ := ih (by omega)
      set r := extendSE k P s
      simp only [extendSE]
      split_ifs with hcond
      · refine ⟨⟨hcond.1, by omega, by omega⟩, fun v hv hsv => ?_⟩
        have hprev := hv_ih v hv (by omega)
        exact ⟨hcond.2 v hv (by omega), by omega⟩
      · by_cases hr1k : r + 1 < k
        · have hex : ∃ v₀ ∈ P, s < v₀.1 + v₀.2 ∧ ¬ (r + 1 ≤ v₀.1) := by
            by_contra hall
            push Not at hall
            exact hcond ⟨hr1k, hall⟩
          obtain ⟨v₀, hv₀P, hv₀s, hv₀r⟩ := hex
          have hv₀b := hP.1 v₀ hv₀P
          have hv₀prev := hv_ih v₀ hv₀P (by omega)
          have hr_eq : r = v₀.1 := by omega
          refine ⟨⟨hrk, by omega, by omega⟩, fun v hv hsv => ?_⟩
          have hprev := hv_ih v hv (by omega)
          refine ⟨hprev.1, ?_⟩
          by_cases hcmp : v₀.1 + v₀.2 ≤ v.1 + v.2
          · have hch := hP.2 v₀ hv₀P v hv hcmp
            omega
          · have hch := hP.2 v hv v₀ hv₀P (by omega)
            omega
        · refine ⟨⟨hrk, by omega, by omega⟩, fun v hv hsv => ?_⟩
          have hprev := hv_ih v hv (by omega)
          have hvb := hP.1 v hv
          exact ⟨hprev.1, by omega⟩
  refine ⟨⟨fun s hs => (hinv s hs).1, fun s _ => ?_⟩, ?_⟩
  · simp only [extendSE]
    split_ifs <;> simp
  · intro v hv
    have hvb := hP.1 v hv
    set s := v.1 + v.2
    have hs : s ≤ 2 * k - 2 := by omega
    have h1 := (hinv s hs).1
    have h2 := (hinv s hs).2 v hv le_rfl
    simp only [sePts, Finset.mem_image, Finset.mem_range]
    refine ⟨s, by omega, ?_⟩
    ext <;> dsimp <;> omega

def isEvenDiag (d : ℕ × ℕ × Bool) : Bool :=
  if d.2.2 then decide ((d.1 + d.2.1) % 2 = 1) else decide ((d.1 + d.2.1) % 2 = 0)

def blk00 (d : ℕ × ℕ × Bool) : ℕ × ℕ :=
  match d.1 % 2, d.2.1 % 2, d.2.2 with
  | 0, 0, false => (d.1 / 2, d.2.1 / 2)
  | 1, 1, false => (d.1 / 2 + 1, d.2.1 / 2 + 1)
  | 0, 1, true  => (d.1 / 2, d.2.1 / 2 + 1)
  | 1, 0, true  => (d.1 / 2 + 1, d.2.1 / 2)
  | _, _, _     => (0, 0)

def blk11 (d : ℕ × ℕ × Bool) : ℕ × ℕ :=
  (d.1 / 2, d.2.1 / 2)

lemma blk00_mem_ends {d : ℕ × ℕ × Bool} (he : isEvenDiag d = true) :
    (2 * (blk00 d).1, 2 * (blk00 d).2) ∈ ends d := by
  rcases d with ⟨i, j, b⟩
  unfold isEvenDiag at he
  unfold blk00 ends
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he ⊢
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj]
    · left; omega
    · omega
    · omega
    · right; omega
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj]
    · omega
    · left; omega
    · right; omega
    · omega

lemma blk11_mem_ends {d : ℕ × ℕ × Bool} (he : isEvenDiag d = true) :
    (2 * (blk11 d).1 + 1, 2 * (blk11 d).2 + 1) ∈ ends d := by
  rcases d with ⟨i, j, b⟩
  unfold isEvenDiag at he
  unfold blk11 ends
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he ⊢
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · right; omega
    · omega
    · omega
    · left; omega
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · omega
    · right; omega
    · left; omega
    · omega

lemma blk11_le_blk00 {d : ℕ × ℕ × Bool} (he : isEvenDiag d = true) :
    (blk11 d).1 ≤ (blk00 d).1 ∧ (blk11 d).2 ≤ (blk00 d).2 := by
  rcases d with ⟨i, j, b⟩
  unfold isEvenDiag at he
  unfold blk00 blk11
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at he
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj] <;> omega
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj] <;> omega

lemma blk00_eq_blk11_iff {d : ℕ × ℕ × Bool} (he : isEvenDiag d = true) :
    blk00 d = blk11 d ↔ d = (2 * (blk11 d).1, 2 * (blk11 d).2, false) := by
  rcases d with ⟨i, j, b⟩
  unfold isEvenDiag at he
  unfold blk00 blk11
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Prod.mk.injEq] at he ⊢
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj, Prod.mk.injEq, and_true] <;>
      constructor <;> intro h <;> first | trivial | exact ⟨by omega, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj, Prod.mk.injEq, Bool.true_eq_false, and_false] <;>
      constructor <;> intro h <;> (try exact False.elim h) <;> omega

lemma blk_bounds {k : ℕ} {d : ℕ × ℕ × Bool} (he : isEvenDiag d = true)
    (h1 : d.1 < 2 * k - 1) (h2 : d.2.1 < 2 * k - 1) :
    (blk00 d).1 < k ∧ (blk00 d).2 < k ∧ (blk11 d).1 < k ∧ (blk11 d).2 < k := by
  rcases d with ⟨i, j, b⟩
  dsimp at h1 h2
  unfold isEvenDiag at he
  unfold blk00 blk11
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at he
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj] <;> omega
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj] <;> omega

def iterOpt {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (iterOpt f n x).bind f

lemma even_chains_cover {k : ℕ} (hk : 1 ≤ k) (S : Finset (ℕ × ℕ × Bool)) (hS : Valid (2 * k - 1) S) :
    let S_even := S.filter fun d => isEvenDiag d = true
    S_even.card ≤ k * k ∧
    ∃ A : Fin (k * k - S_even.card) → ℕ → ℕ,
      (∀ i, IsFullSE k (A i)) ∧
      (∀ r < k, ∀ c < k, (2 * r, 2 * c, false) ∉ S → ∃ i, (r, c) ∈ sePts k (A i)) := by
  intro S_even
  set G : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  have hblk00_inj : ∀ d1 ∈ S_even, ∀ d2 ∈ S_even, blk00 d1 = blk00 d2 → d1 = d2 := by
    intro d1 hd1 d2 hd2 heq
    rw [Finset.mem_filter] at hd1 hd2
    by_contra hne
    have hdisj := (hS.2 d1 hd1.1 d2 hd2.1 hne).2
    have h1 := blk00_mem_ends hd1.2
    have h2 := blk00_mem_ends hd2.2
    rw [heq] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hblk11_inj : ∀ d1 ∈ S_even, ∀ d2 ∈ S_even, blk11 d1 = blk11 d2 → d1 = d2 := by
    intro d1 hd1 d2 hd2 heq
    rw [Finset.mem_filter] at hd1 hd2
    by_contra hne
    have hdisj := (hS.2 d1 hd1.1 d2 hd2.1 hne).2
    have h1 := blk11_mem_ends hd1.2
    have h2 := blk11_mem_ends hd2.2
    rw [heq] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  have himg_sub : S_even.image blk00 ⊆ G := by
    intro v hv
    simp only [Finset.mem_image] at hv
    rcases hv with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter] at hd
    have hlt := hS.1 d hd.1
    have hb := blk_bounds hd.2 hlt.1 hlt.2
    simp only [G, Finset.mem_product, Finset.mem_range]
    exact ⟨hb.1, hb.2.1⟩
  have himg_card : (S_even.image blk00).card = S_even.card :=
    Finset.card_image_of_injOn (fun d1 hd1 d2 hd2 h => hblk00_inj d1 hd1 d2 hd2 h)
  have hcard_le : S_even.card ≤ k * k := by
    calc S_even.card = (S_even.image blk00).card := himg_card.symm
      _ ≤ G.card := Finset.card_le_card himg_sub
      _ = k * k := by simp [G]
  refine ⟨hcard_le, ?_⟩
  set Starts : Finset (ℕ × ℕ) := G \ (S_even.image blk00)
  have hStarts_card : Starts.card = k * k - S_even.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card]
    simp [G]
  classical
  let nextE : ℕ × ℕ → Option (ℕ × ℕ) := fun w =>
    if h : ∃ d ∈ S_even, blk11 d = w ∧ blk00 d ≠ w then
      some (blk00 (Classical.choose h))
    else none
  have hnext_iff : ∀ w u : ℕ × ℕ, nextE w = some u ↔
      ∃ d ∈ S_even, blk11 d = w ∧ blk00 d = u ∧ u ≠ w := by
    intro w u
    constructor
    · intro h
      simp only [nextE] at h
      split_ifs at h with hex
      obtain ⟨hd, h11, hne⟩ := Classical.choose_spec hex
      have hu : blk00 (Classical.choose hex) = u := Option.some.inj h
      exact ⟨Classical.choose hex, hd, h11, hu, hu ▸ hne⟩
    · rintro ⟨d, hd, h11, h00, hne⟩
      have hex : ∃ d' ∈ S_even, blk11 d' = w ∧ blk00 d' ≠ w := ⟨d, hd, h11, h00.symm ▸ hne⟩
      simp only [nextE, hex, ↓reduceDIte, Option.some.injEq]
      obtain ⟨hd', h11', _⟩ := Classical.choose_spec hex
      have hd_eq : Classical.choose hex = d := hblk11_inj _ hd' d hd (h11'.trans h11.symm)
      rw [hd_eq, h00]
  have hnext_step : ∀ w u, nextE w = some u →
      u ∈ G ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w.1 + w.2 + 1 ≤ u.1 + u.2 := by
    intro w u h
    obtain ⟨d, hd, rfl, rfl, hne⟩ := (hnext_iff w u).mp h
    rw [Finset.mem_filter] at hd
    have hlt := hS.1 d hd.1
    have hb := blk_bounds hd.2 hlt.1 hlt.2
    have hle := blk11_le_blk00 hd.2
    have hne' : (blk00 d).1 ≠ (blk11 d).1 ∨ (blk00 d).2 ≠ (blk11 d).2 := by
      by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
    refine ⟨by simp only [G, Finset.mem_product, Finset.mem_range]; exact ⟨hb.1, hb.2.1⟩,
      hle.1, hle.2, by omega⟩
  have hiter_mono : ∀ s n d u v, iterOpt nextE n s = some u → iterOpt nextE (n + d) s = some v →
      u.1 ≤ v.1 ∧ u.2 ≤ v.2 ∧ u.1 + u.2 + d ≤ v.1 + v.2 := by
    intro s n d
    induction d with
    | zero =>
      intro u v hu hv
      simp only [add_zero] at hv
      have : u = v := Option.some.inj (hu.symm.trans hv)
      subst this; exact ⟨le_rfl, le_rfl, by omega⟩
    | succ d ih =>
      intro u v hu hv
      rw [show n + (d + 1) = (n + d) + 1 by omega] at hv
      simp only [iterOpt] at hv
      cases hmid : iterOpt nextE (n + d) s with
      | none => simp [hmid] at hv
      | some w =>
        simp only [hmid, Option.bind_some] at hv
        have h1 := ih u w hu hmid
        have h2 := hnext_step w v hv
        omega
  have hiter_in_G : ∀ s ∈ G, ∀ n v, iterOpt nextE n s = some v → v ∈ G := by
    intro s hs n
    induction n with
    | zero =>
      intro v hv; simp only [iterOpt, Option.some.injEq] at hv; exact hv ▸ hs
    | succ n ih =>
      intro v hv
      simp only [iterOpt] at hv
      cases hmid : iterOpt nextE n s with
      | none => simp [hmid] at hv
      | some w =>
        simp only [hmid, Option.bind_some] at hv
        exact (hnext_step w v hv).1
  let orbit : ℕ × ℕ → Finset (ℕ × ℕ) := fun s =>
    (Finset.range (2 * k + 1)).biUnion fun n => (iterOpt nextE n s).toFinset
  have hmem_orbit : ∀ s ∈ G, ∀ v, v ∈ orbit s ↔ ∃ n, iterOpt nextE n s = some v := by
    intro s hs v
    simp only [orbit, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
    constructor
    · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      have hvG := hiter_in_G s hs n v hn
      have hsum := (hiter_mono s 0 n s v rfl (by simpa using hn)).2.2
      simp only [G, Finset.mem_product, Finset.mem_range] at hvG
      exact ⟨n, by omega, hn⟩
  have horbit_chain : ∀ s ∈ G, IsSEChain k (orbit s) := by
    intro s hs
    refine ⟨fun v hv => ?_, fun u hu v hv hsum => ?_⟩
    · obtain ⟨n, hn⟩ := (hmem_orbit s hs v).mp hv
      have hvG := hiter_in_G s hs n v hn
      simpa only [G, Finset.mem_product, Finset.mem_range] using hvG
    · obtain ⟨n, hn⟩ := (hmem_orbit s hs u).mp hu
      obtain ⟨m, hm⟩ := (hmem_orbit s hs v).mp hv
      by_cases hnm : n ≤ m
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have h := hiter_mono s n d u v hn hm
        exact ⟨h.1, h.2.1⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
        have h := hiter_mono s m d v u hm hn
        omega
  have hex_start : ∀ u ∈ G, (2 * u.1, 2 * u.2, false) ∉ S → ∃ s ∈ Starts, u ∈ orbit s := by
    intro u
    induction hsum : u.1 + u.2 using Nat.strong_induction_on generalizing u with
    | h m ih =>
      intro huG hnotS
      by_cases huSt : u ∈ Starts
      · refine ⟨u, huSt, (hmem_orbit u huG u).mpr ⟨0, rfl⟩⟩
      · have huImg : u ∈ S_even.image blk00 := by
          simp only [Starts, Finset.mem_sdiff] at huSt
          tauto
        simp only [Finset.mem_image] at huImg
        obtain ⟨d, hd, h00⟩ := huImg
        set w := blk11 d
        have hd' := Finset.mem_filter.mp hd
        have hne : u ≠ w := by
          intro heq
          have heq' : blk00 d = blk11 d := h00.trans heq
          have hd_eq : d = (2 * w.1, 2 * w.2, false) := (blk00_eq_blk11_iff hd'.2).mp heq'
          rw [← heq] at hd_eq
          exact hnotS (hd_eq ▸ hd'.1)
        have hnext : nextE w = some u := (hnext_iff w u).mpr ⟨d, hd, rfl, h00, hne⟩
        have hlt := hS.1 d hd'.1
        have hwb := blk_bounds hd'.2 hlt.1 hlt.2
        have hwG : w ∈ G := by
          simp only [G, Finset.mem_product, Finset.mem_range]; exact ⟨hwb.2.2.1, hwb.2.2.2⟩
        have hw_sum : w.1 + w.2 < m := by
          have := (hnext_step w u hnext).2.2.2; omega
        have hw_notS : (2 * w.1, 2 * w.2, false) ∉ S := by
          intro hwS
          have hw_ev : isEvenDiag (2 * w.1, 2 * w.2, false) = true := by
            simp only [isEvenDiag, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
          have hw_in : (2 * w.1, 2 * w.2, false) ∈ S_even := Finset.mem_filter.mpr ⟨hwS, hw_ev⟩
          have hw11 : blk11 (2 * w.1, 2 * w.2, false) = w := by
            simp only [blk11]; ext <;> dsimp <;> omega
          have hd_eq := hblk11_inj d hd _ hw_in (by simp [w, hw11])
          have h00_eq : blk00 (2 * w.1, 2 * w.2, false) = w :=
            ((blk00_eq_blk11_iff hw_ev).mpr (by rw [hw11])).trans hw11
          rw [hd_eq, h00_eq] at h00
          exact hne h00.symm
        obtain ⟨s, hsSt, hws⟩ := ih (w.1 + w.2) hw_sum w rfl hwG hw_notS
        have hsG : s ∈ G := (Finset.mem_sdiff.mp hsSt).1
        obtain ⟨n, hn⟩ := (hmem_orbit s hsG w).mp hws
        refine ⟨s, hsSt, (hmem_orbit s hsG u).mpr ⟨n + 1, ?_⟩⟩
        simp only [iterOpt, hn, Option.bind_some, hnext]
  let e : {x // x ∈ Starts} ≃ Fin (k * k - S_even.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hStarts_card])
  refine ⟨fun i => extendSE k (orbit (e.symm i).val), fun i => ?_, fun r hr c hc hnotS => ?_⟩
  · have hsG : (e.symm i).val ∈ G := (Finset.mem_sdiff.mp (e.symm i).property).1
    exact (extendSE_spec hk (horbit_chain _ hsG)).1
  · have huG : (r, c) ∈ G := by simp only [G, Finset.mem_product, Finset.mem_range]; exact ⟨hr, hc⟩
    obtain ⟨s, hsSt, hus⟩ := hex_start (r, c) huG hnotS
    refine ⟨e ⟨s, hsSt⟩, ?_⟩
    have hsG : s ∈ G := (Finset.mem_sdiff.mp hsSt).1
    have hsub := (extendSE_spec hk (horbit_chain s hsG)).2
    simpa only [Equiv.symm_apply_apply] using hsub hus

def flipDiag (n : ℕ) (d : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (d.1, n - 1 - d.2.1, !d.2.2)

lemma flipDiag_invol {n : ℕ} {d : ℕ × ℕ × Bool} (h : d.2.1 < n) :
    flipDiag n (flipDiag n d) = d := by
  rcases d with ⟨i, j, b⟩
  dsimp [flipDiag] at h ⊢
  simp only [Prod.mk.injEq, Bool.not_not, true_and, and_true]
  omega

lemma flipDiag_ends {n : ℕ} {d : ℕ × ℕ × Bool} (h : d.2.1 < n) :
    ends (flipDiag n d) = (ends d).image fun v => (v.1, n - v.2) := by
  rcases d with ⟨i, j, b⟩
  dsimp [flipDiag] at h ⊢
  cases b <;> simp only [ends, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Finset.image_insert, Finset.image_singleton]
  · ext ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor <;> rintro (⟨rfl, hy⟩ | ⟨rfl, hy⟩)
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  · ext ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor <;> rintro (⟨rfl, hy⟩ | ⟨rfl, hy⟩)
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩

lemma flipDiag_valid {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : Valid n S) :
    Valid n (S.image (flipDiag n)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
  · simp only [Finset.mem_image] at hp
    rcases hp with ⟨d, hd, rfl⟩
    have hlt := hS.1 d hd
    dsimp [flipDiag]; omega
  · simp only [Finset.mem_image] at hp hq
    rcases hp with ⟨d1, hd1, rfl⟩
    rcases hq with ⟨d2, hd2, rfl⟩
    have hdne : d1 ≠ d2 := fun h => hne (congrArg (flipDiag n) h)
    have h1 := hS.1 d1 hd1
    have h2 := hS.1 d2 hd2
    have hsep := hS.2 d1 hd1 d2 hd2 hdne
    refine ⟨?_, ?_⟩
    · dsimp [flipDiag]; omega
    · rw [flipDiag_ends h1.2, flipDiag_ends h2.2, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_image] at hv1 hv2
      rcases hv1 with ⟨u1, hu1, rfl⟩
      rcases hv2 with ⟨u2, hu2, heq⟩
      have hu1_le : u1.2 ≤ n := by
        rcases d1 with ⟨i, j, b⟩
        dsimp at h1; unfold ends at hu1; split_ifs at hu1 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 <;>
          rcases hu1 with rfl | rfl <;> dsimp <;> omega
      have hu2_le : u2.2 ≤ n := by
        rcases d2 with ⟨i, j, b⟩
        dsimp at h2; unfold ends at hu2; split_ifs at hu2 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 <;>
          rcases hu2 with rfl | rfl <;> dsimp <;> omega
      have hu_eq : u1 = u2 := by
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      subst hu_eq
      exact Finset.disjoint_left.mp hsep.2 hu1 hu2

lemma flipDiag_isEvenDiag {k : ℕ} (hk : 1 ≤ k) {d : ℕ × ℕ × Bool} (h : d.2.1 < 2 * k - 1) :
    isEvenDiag (flipDiag (2 * k - 1) d) = !isEvenDiag d := by
  rcases d with ⟨i, j, b⟩
  dsimp [flipDiag] at h ⊢
  cases b <;> simp only [isEvenDiag, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · by_cases hpar : (i + j) % 2 = 0
    · have hpar' : (i + (2 * k - 1 - 1 - j)) % 2 = 0 := by omega
      simp [hpar, show ¬ (i + (2 * k - 1 - 1 - j)) % 2 = 1 by omega]
    · have hpar' : (i + (2 * k - 1 - 1 - j)) % 2 = 1 := by omega
      simp [hpar, hpar']
  · by_cases hpar : (i + j) % 2 = 1
    · have hpar' : (i + (2 * k - 1 - 1 - j)) % 2 = 1 := by omega
      simp [hpar, show ¬ (i + (2 * k - 1 - 1 - j)) % 2 = 0 by omega]
    · have hpar' : (i + (2 * k - 1 - 1 - j)) % 2 = 0 := by omega
      simp [hpar, hpar']

lemma odd_upper_bound (k : ℕ) (hk : 1 ≤ k) (S : Finset (ℕ × ℕ × Bool)) (hS : Valid (2 * k - 1) S) :
    S.card ≤ 2 * k * k - (2 * k + 2) / 3 := by
  set S_even := S.filter fun d => isEvenDiag d = true
  set S' := S.image (flipDiag (2 * k - 1))
  set S'_even := S'.filter fun d => isEvenDiag d = true
  have hS' : Valid (2 * k - 1) S' := flipDiag_valid hS
  obtain ⟨hce, A, hA_full, hA_cov⟩ := even_chains_cover hk S hS
  obtain ⟨hco, B, hB_full, hB_cov⟩ := even_chains_cover hk S' hS'
  -- S_even.card + S'_even.card = S.card
  have hsum_card : S_even.card + S'_even.card = S.card := by
    have hS'_even_eq : S'_even = (S.filter fun d => isEvenDiag d = false).image (flipDiag (2 * k - 1)) := by
      ext d
      simp only [S'_even, S', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hev⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        have := flipDiag_isEvenDiag hk (hS.1 x hx).2
        rw [hev] at this
        cases hx' : isEvenDiag x <;> simp [hx'] at this ⊢
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [flipDiag_isEvenDiag hk (hS.1 x hx).2, hne]; rfl
    have hinj : Set.InjOn (flipDiag (2 * k - 1)) ((S.filter fun d => isEvenDiag d = false) : Set (ℕ × ℕ × Bool)) := by
      intro x hx y hy heq
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hfx := flipDiag_invol (hS.1 x hx').2
      have hfy := flipDiag_invol (hS.1 y hy').2
      rw [← hfx, heq, hfy]
    rw [hS'_even_eq, Finset.card_image_of_injOn hinj]
    have hdisj : Disjoint S_even (S.filter fun d => isEvenDiag d = false) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hunion : S_even ∪ (S.filter fun d => isEvenDiag d = false) = S := by
      ext d; simp only [S_even, Finset.mem_union, Finset.mem_filter]
      cases isEvenDiag d <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcov : ∀ r < k, ∀ c < k,
      (∃ i, (r, c) ∈ sePts k (A i)) ∨ (∃ j, (r, c) ∈ swPts k (B j)) := by
    intro r hr c hc
    by_cases hf : (2 * r, 2 * c, false) ∈ S
    · right
      have ht : (2 * r, 2 * c, true) ∉ S := by
        intro htS
        have hsep := (hS.2 _ hf _ htS (by simp)).1
        dsimp at hsep; omega
      have hf' : (2 * r, 2 * (k - 1 - c), false) ∉ S' := by
        intro hmem
        simp only [S', Finset.mem_image] at hmem
        rcases hmem with ⟨d, hd, hdeq⟩
        have hinv := flipDiag_invol (hS.1 d hd).2
        rw [hdeq] at hinv
        have hfl : flipDiag (2 * k - 1) (2 * r, 2 * (k - 1 - c), false) = (2 * r, 2 * c, true) := by
          simp only [flipDiag, Bool.not_false, Prod.mk.injEq, true_and, and_true]; omega
        rw [hfl] at hinv
        exact ht (hinv ▸ hd)
      obtain ⟨j, hj⟩ := hB_cov r hr (k - 1 - c) (by omega) hf'
      refine ⟨j, ?_⟩
      simp only [sePts, Finset.mem_image, Finset.mem_range] at hj
      simp only [swPts, Finset.mem_image, Finset.mem_range]
      rcases hj with ⟨t, ht, hteq⟩
      have hbt := (hB_full j).1 t (by omega)
      refine ⟨t, ht, ?_⟩
      simp only [Prod.mk.injEq] at hteq ⊢
      exact ⟨hteq.1, by omega⟩
    · left
      exact hA_cov r hr c hc hf
  have hff := fisher_fitzpatrick hk A hA_full B hB_full hcov
  have h2kk : 2 * k * k = k * k + k * k := by ring
  change S_even.card ≤ k * k at hce
  change S'_even.card ≤ k * k at hco
  change 2 * k ≤ 3 * ((k * k - S_even.card) + (k * k - S'_even.card)) at hff
  omega

/-!
## Part 5: Odd-grid lower bound (`n = 2k - 1`) via explicit constructions and final theorem
-/

abbrev inP (t r c : ℕ) : Prop :=
  (r < t ∧ r + c < 2 * t) ∨
  (t ≤ c ∧ c < 2 * t ∧ 2 * t ≤ r + c + 1 ∧ r + c + 1 ≤ 4 * t) ∨
  (2 * t ≤ r ∧ 4 * t ≤ r + c + 1)

abbrev hP (t r c : ℕ) : Prop :=
  (r < t ∧ r + c + 1 < 2 * t) ∨ (2 * t ≤ r ∧ 4 * t ≤ r + c + 1)

abbrev vP (t r c : ℕ) : Prop :=
  t ≤ c ∧ c < 2 * t ∧ 2 * t ≤ r + c + 1 ∧ r + c + 2 ≤ 4 * t

abbrev inQ (t r c : ℕ) : Prop :=
  (2 * t ≤ c ∧ r + t ≤ c) ∨
  (t ≤ r ∧ r < 2 * t ∧ r ≤ c + t ∧ c ≤ r + t) ∨
  (c < t ∧ t + c ≤ r)

abbrev hQ (t r c : ℕ) : Prop :=
  t ≤ r ∧ r < 2 * t ∧ r ≤ c + t ∧ c + 1 ≤ r + t

abbrev vQ (t r c : ℕ) : Prop :=
  (2 * t ≤ c ∧ r + 1 + t ≤ c) ∨ (c < t ∧ t + c ≤ r)

def diags3tE1 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => ¬ inP t rc.1 rc.2).image
    fun rc => (2 * rc.1, 2 * rc.2, false)

def diags3tE2 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => rc.2 + 1 < k ∧ hP t rc.1 rc.2).image
    fun rc => (2 * rc.1, 2 * rc.2 + 1, true)

def diags3tE3 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => rc.1 + 1 < k ∧ vP t rc.1 rc.2).image
    fun rc => (2 * rc.1 + 1, 2 * rc.2, true)

def diags3tO1 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => ¬ inQ t rc.1 rc.2).image
    fun rc => (2 * rc.1, 2 * rc.2, true)

def diags3tO2 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => rc.2 + 1 < k ∧ hQ t rc.1 rc.2).image
    fun rc => (2 * rc.1, 2 * rc.2 + 1, false)

def diags3tO3 (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range k ×ˢ Finset.range k).filter fun rc => rc.1 + 1 < k ∧ vQ t rc.1 rc.2).image
    fun rc => (2 * rc.1 + 1, 2 * rc.2, false)

def diags3tEven (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  diags3tE1 t k ∪ diags3tE2 t k ∪ diags3tE3 t k

def diags3tOdd (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  diags3tO1 t k ∪ diags3tO2 t k ∪ diags3tO3 t k

def diags3t (t k : ℕ) : Finset (ℕ × ℕ × Bool) :=
  diags3tEven t k ∪ diags3tOdd t k

def owner3t (t k : ℕ) (v : ℕ × ℕ) : Option (ℕ × ℕ × Bool) :=
  let r := v.1 / 2
  let c := v.2 / 2
  match v.1 % 2, v.2 % 2 with
  | 0, 0 =>
    if ¬ inP t r c then some (2 * r, 2 * c, false)
    else if c > 0 ∧ hP t r (c - 1) then some (2 * r, 2 * (c - 1) + 1, true)
    else if r > 0 ∧ vP t (r - 1) c then some (2 * (r - 1) + 1, 2 * c, true)
    else none
  | 1, 1 =>
    if ¬ inP t r c then some (2 * r, 2 * c, false)
    else if c + 1 < k ∧ hP t r c then some (2 * r, 2 * c + 1, true)
    else if r + 1 < k ∧ vP t r c then some (2 * r + 1, 2 * c, true)
    else none
  | 0, 1 =>
    if ¬ inQ t r c then some (2 * r, 2 * c, true)
    else if c + 1 < k ∧ hQ t r c then some (2 * r, 2 * c + 1, false)
    else if r > 0 ∧ vQ t (r - 1) c then some (2 * (r - 1) + 1, 2 * c, false)
    else none
  | 1, 0 =>
    if ¬ inQ t r c then some (2 * r, 2 * c, true)
    else if c > 0 ∧ hQ t r (c - 1) then some (2 * r, 2 * (c - 1) + 1, false)
    else if r + 1 < k ∧ vQ t r c then some (2 * r + 1, 2 * c, false)
    else none
  | _, _ => none

lemma owner3t_00 (t k r c : ℕ) :
    owner3t t k (2 * r, 2 * c) =
      if ¬ inP t r c then some (2 * r, 2 * c, false)
      else if c > 0 ∧ hP t r (c - 1) then some (2 * r, 2 * (c - 1) + 1, true)
      else if r > 0 ∧ vP t (r - 1) c then some (2 * (r - 1) + 1, 2 * c, true)
      else none := by
  unfold owner3t
  have h1 : (2 * r) % 2 = 0 := by omega
  have h2 : (2 * c) % 2 = 0 := by omega
  have h3 : (2 * r) / 2 = r := by omega
  have h4 : (2 * c) / 2 = c := by omega
  simp only [h1, h2, h3, h4]

lemma owner3t_11 (t k r c : ℕ) :
    owner3t t k (2 * r + 1, 2 * c + 1) =
      if ¬ inP t r c then some (2 * r, 2 * c, false)
      else if c + 1 < k ∧ hP t r c then some (2 * r, 2 * c + 1, true)
      else if r + 1 < k ∧ vP t r c then some (2 * r + 1, 2 * c, true)
      else none := by
  unfold owner3t
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * c + 1) % 2 = 1 := by omega
  have h3 : (2 * r + 1) / 2 = r := by omega
  have h4 : (2 * c + 1) / 2 = c := by omega
  simp only [h1, h2, h3, h4]

lemma owner3t_01 (t k r c : ℕ) :
    owner3t t k (2 * r, 2 * c + 1) =
      if ¬ inQ t r c then some (2 * r, 2 * c, true)
      else if c + 1 < k ∧ hQ t r c then some (2 * r, 2 * c + 1, false)
      else if r > 0 ∧ vQ t (r - 1) c then some (2 * (r - 1) + 1, 2 * c, false)
      else none := by
  unfold owner3t
  have h1 : (2 * r) % 2 = 0 := by omega
  have h2 : (2 * c + 1) % 2 = 1 := by omega
  have h3 : (2 * r) / 2 = r := by omega
  have h4 : (2 * c + 1) / 2 = c := by omega
  simp only [h1, h2, h3, h4]

lemma owner3t_10 (t k r c : ℕ) :
    owner3t t k (2 * r + 1, 2 * c) =
      if ¬ inQ t r c then some (2 * r, 2 * c, true)
      else if c > 0 ∧ hQ t r (c - 1) then some (2 * r, 2 * (c - 1) + 1, false)
      else if r + 1 < k ∧ vQ t r c then some (2 * r + 1, 2 * c, false)
      else none := by
  unfold owner3t
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * c) % 2 = 0 := by omega
  have h3 : (2 * r + 1) / 2 = r := by omega
  have h4 : (2 * c) / 2 = c := by omega
  simp only [h1, h2, h3, h4]

lemma owner3t_of_mem_ends {t k : ℕ} (ht : 1 ≤ t) (_hk : k = 3 * t ∨ k = 3 * t - 1)
    {d : ℕ × ℕ × Bool} (hd : d ∈ diags3t t k) {v : ℕ × ℕ} (hv : v ∈ ends d) :
    owner3t t k v = some d := by
  simp only [diags3t, diags3tEven, diags3tOdd, diags3tE1, diags3tE2, diags3tE3,
    diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Prod.exists] at hd
  rcases hd with ((⟨r, c, ⟨⟨hr, hc⟩, hcond⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩) |
      ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩) |
    ((⟨r, c, ⟨⟨hr, hc⟩, hcond⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩) |
      ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩)
  · simp only [ends, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [owner3t_00, if_pos hcond]
    · rw [owner3t_11, if_pos hcond]
  · simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [show (2 * r, 2 * c + 1 + 1) = (2 * r, 2 * (c + 1)) by simp only [Prod.mk.injEq, true_and]; omega, owner3t_00]
      have hin : inP t r (c + 1) := by omega
      have h2 : c + 1 > 0 ∧ hP t r (c + 1 - 1) := ⟨by omega, by simpa using hcond⟩
      rw [if_neg (not_not.mpr hin), if_pos h2]; rfl
    · rw [owner3t_11]
      have hin : inP t r c := by omega
      have h2 : c + 1 < k ∧ hP t r c := ⟨hlt, hcond⟩
      rw [if_neg (not_not.mpr hin), if_pos h2]
  · simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [owner3t_11]
      have hin : inP t r c := by omega
      have hnh : ¬ (c + 1 < k ∧ hP t r c) := by omega
      have h3 : r + 1 < k ∧ vP t r c := ⟨hlt, hcond⟩
      rw [if_neg (not_not.mpr hin), if_neg hnh, if_pos h3]
    · rw [show (2 * r + 1 + 1, 2 * c) = (2 * (r + 1), 2 * c) by simp only [Prod.mk.injEq, and_true]; omega, owner3t_00]
      have hin : inP t (r + 1) c := by omega
      have hnh : ¬ (c > 0 ∧ hP t (r + 1) (c - 1)) := by omega
      have h3 : r + 1 > 0 ∧ vP t (r + 1 - 1) c := ⟨by omega, by simpa using hcond⟩
      rw [if_neg (not_not.mpr hin), if_neg hnh, if_pos h3]; rfl
  · simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [owner3t_01, if_pos hcond]
    · rw [owner3t_10, if_pos hcond]
  · simp only [ends, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [owner3t_01]
      have hin : inQ t r c := by omega
      have h2 : c + 1 < k ∧ hQ t r c := ⟨hlt, hcond⟩
      rw [if_neg (not_not.mpr hin), if_pos h2]
    · rw [show (2 * r + 1, 2 * c + 1 + 1) = (2 * r + 1, 2 * (c + 1)) by simp only [Prod.mk.injEq, true_and]; omega, owner3t_10]
      have hin : inQ t r (c + 1) := by omega
      have h2 : c + 1 > 0 ∧ hQ t r (c + 1 - 1) := ⟨by omega, by simpa using hcond⟩
      rw [if_neg (not_not.mpr hin), if_pos h2]; rfl
  · simp only [ends, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [owner3t_10]
      have hin : inQ t r c := by omega
      have hnh : ¬ (c > 0 ∧ hQ t r (c - 1)) := by omega
      have h3 : r + 1 < k ∧ vQ t r c := ⟨hlt, hcond⟩
      rw [if_neg (not_not.mpr hin), if_neg hnh, if_pos h3]
    · rw [show (2 * r + 1 + 1, 2 * c + 1) = (2 * (r + 1), 2 * c + 1) by simp only [Prod.mk.injEq, and_true]; omega, owner3t_01]
      have hin : inQ t (r + 1) c := by omega
      have hnh : ¬ (c + 1 < k ∧ hQ t (r + 1) c) := by omega
      have h3 : r + 1 > 0 ∧ vQ t (r + 1 - 1) c := ⟨by omega, by simpa using hcond⟩
      rw [if_neg (not_not.mpr hin), if_neg hnh, if_pos h3]; rfl

def blk10 (d : ℕ × ℕ × Bool) : ℕ × ℕ :=
  if d.2.2 then (d.1 / 2, d.2.1 / 2)
  else if d.2.1 % 2 = 1 then (d.1 / 2, d.2.1 / 2 + 1)
  else (d.1 / 2, d.2.1 / 2)

lemma diags3t_spec {t k : ℕ} (ht : 1 ≤ t) (hk : k = 3 * t ∨ k = 3 * t - 1) :
    Valid (2 * k - 1) (diags3t t k) ∧ (diags3t t k).card = 2 * k * k - 2 * t := by
  have hk_ge : t ≤ k := by omega
  have hvalid : Valid (2 * k - 1) (diags3t t k) := by
    refine ⟨fun d hd => ?_, fun d1 hd1 d2 hd2 hne => ?_⟩
    · simp only [diags3t, diags3tEven, diags3tOdd, diags3tE1, diags3tE2, diags3tE3,
        diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Prod.exists] at hd
      rcases hd with ((⟨r, c, ⟨⟨hr, hc⟩, _⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, _⟩, rfl⟩) |
          ⟨r, c, ⟨⟨hr, hc⟩, hlt, _⟩, rfl⟩) |
        ((⟨r, c, ⟨⟨hr, hc⟩, _⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, _⟩, rfl⟩) |
          ⟨r, c, ⟨⟨hr, hc⟩, hlt, _⟩, rfl⟩) <;> dsimp <;> omega
    · refine ⟨?_, ?_⟩
      · by_contra hcell
        push Not at hcell
        rcases d1 with ⟨i1, j1, b1⟩
        rcases d2 with ⟨i2, j2, b2⟩
        dsimp at hcell
        rcases hcell with ⟨rfl, rfl⟩
        have hbne : b1 ≠ b2 := fun h => hne (by rw [h])
        simp only [diags3t, diags3tEven, diags3tOdd, diags3tE1, diags3tE2, diags3tE3,
          diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq] at hd1 hd2
        rcases hd1 with ((⟨r1, c1, ⟨⟨_, _⟩, h1⟩, rfl, rfl, rfl⟩ |
            ⟨r1, c1, ⟨⟨_, _⟩, _, h1⟩, rfl, rfl, rfl⟩) |
            ⟨r1, c1, ⟨⟨_, _⟩, _, h1⟩, rfl, rfl, rfl⟩) |
          ((⟨r1, c1, ⟨⟨_, _⟩, h1⟩, rfl, rfl, rfl⟩ |
            ⟨r1, c1, ⟨⟨_, _⟩, _, h1⟩, rfl, rfl, rfl⟩) |
            ⟨r1, c1, ⟨⟨_, _⟩, _, h1⟩, rfl, rfl, rfl⟩) <;>
        rcases hd2 with ((⟨r2, c2, ⟨⟨_, _⟩, h2⟩, hi, hj, hb⟩ |
            ⟨r2, c2, ⟨⟨_, _⟩, _, h2⟩, hi, hj, hb⟩) |
            ⟨r2, c2, ⟨⟨_, _⟩, _, h2⟩, hi, hj, hb⟩) |
          ((⟨r2, c2, ⟨⟨_, _⟩, h2⟩, hi, hj, hb⟩ |
            ⟨r2, c2, ⟨⟨_, _⟩, _, h2⟩, hi, hj, hb⟩) |
            ⟨r2, c2, ⟨⟨_, _⟩, _, h2⟩, hi, hj, hb⟩) <;>
        first | (subst hb; exact hbne rfl) | omega
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        have ho1 := owner3t_of_mem_ends ht hk hd1 hv1
        have ho2 := owner3t_of_mem_ends ht hk hd2 hv2
        exact hne (Option.some.inj (ho1.symm.trans ho2))
  refine ⟨hvalid, ?_⟩
  -- Prove disjointness of Even and Odd, and count each via bijection with range k × range k minus t starts/ends!
  have hdisjEO : Disjoint (diags3tEven t k) (diags3tOdd t k) := by
    rw [Finset.disjoint_left]
    intro d hE hO
    simp only [diags3tEven, diags3tOdd, diags3tE1, diags3tE2, diags3tE3,
      diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Prod.exists] at hE hO
    rcases hE with (⟨r1, c1, _, rfl⟩ | ⟨r1, c1, _, rfl⟩) | ⟨r1, c1, _, rfl⟩ <;>
    rcases hO with (⟨r2, c2, _, h⟩ | ⟨r2, c2, _, h⟩) | ⟨r2, c2, _, h⟩ <;>
    simp only [Prod.mk.injEq] at h <;> omega
  have hcardE : (diags3tEven t k).card = k * k - t := by
    set T := (Finset.range k ×ˢ Finset.range k) \ ((Finset.range t).image fun r => (r, 0))
    have hTsub : ((Finset.range t).image fun r => (r, 0)) ⊆ Finset.range k ×ˢ Finset.range k := by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_range] at hv
      rcases hv with ⟨r, hr, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have hTcard : T.card = k * k - t := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub,
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      simp
    rw [← hTcard]
    refine Finset.card_bij (fun d _ => blk00 d) ?_ ?_ ?_
    · intro d hd
      simp only [diags3tEven, diags3tE1, diags3tE2, diags3tE3, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists] at hd
      simp only [T, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        not_exists, not_and]
      rcases hd with (⟨r, c, ⟨⟨hr, hc⟩, hcond⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩) |
          ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩
      · have h00 : blk00 (2 * r, 2 * c, false) = (r, c) := by
          unfold blk00
          simp only [show (2 * r) % 2 = 0 by omega, show (2 * c) % 2 = 0 by omega,
            show (2 * r) / 2 = r by omega, show (2 * c) / 2 = c by omega]
        rw [h00]; exact ⟨⟨hr, hc⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
      · have h00 : blk00 (2 * r, 2 * c + 1, true) = (r, c + 1) := by
          unfold blk00
          simp only [show (2 * r) % 2 = 0 by omega, show (2 * c + 1) % 2 = 1 by omega,
            show (2 * r) / 2 = r by omega, show (2 * c + 1) / 2 = c by omega]
        rw [h00]; exact ⟨⟨hr, hlt⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
      · have h00 : blk00 (2 * r + 1, 2 * c, true) = (r + 1, c) := by
          unfold blk00
          simp only [show (2 * r + 1) % 2 = 1 by omega, show (2 * c) % 2 = 0 by omega,
            show (2 * r + 1) / 2 = r by omega, show (2 * c) / 2 = c by omega]
        rw [h00]; exact ⟨⟨hlt, hc⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
    · intro d1 hd1 d2 hd2 heq
      have hev : ∀ d ∈ diags3tEven t k, isEvenDiag d = true := by
        intro d hd
        simp only [diags3tEven, diags3tE1, diags3tE2, diags3tE3, Finset.mem_union, Finset.mem_image,
          Prod.exists] at hd
        rcases hd with (⟨r, c, _, rfl⟩ | ⟨r, c, _, rfl⟩) | ⟨r, c, _, rfl⟩ <;>
          (simp only [isEvenDiag, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega)
      have h1 := owner3t_of_mem_ends ht hk (Finset.mem_union_left _ hd1) (blk00_mem_ends (hev d1 hd1))
      have h2 := owner3t_of_mem_ends ht hk (Finset.mem_union_left _ hd2) (blk00_mem_ends (hev d2 hd2))
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · rintro ⟨r, c⟩ hrc
      simp only [T, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq, not_exists, not_and] at hrc
      rcases hrc with ⟨⟨hr, hc⟩, hnot⟩
      have hnot' : ¬ (c = 0 ∧ r < t) := fun ⟨hc0, hrt⟩ => hnot r hrt rfl hc0.symm
      by_cases hp : ¬ inP t r c
      · refine ⟨(2 * r, 2 * c, false), ?_, ?_⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          simp only [diags3tE1, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Prod.exists]
          exact ⟨r, c, ⟨⟨hr, hc⟩, hp⟩, rfl⟩
        · unfold blk00
          simp only [show (2 * r) % 2 = 0 by omega, show (2 * c) % 2 = 0 by omega,
            show (2 * r) / 2 = r by omega, show (2 * c) / 2 = c by omega]
      · by_cases hhc : c > 0 ∧ hP t r (c - 1)
        · refine ⟨(2 * r, 2 * (c - 1) + 1, true), ?_, ?_⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            simp only [diags3tE2, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Prod.exists]
            exact ⟨r, c - 1, ⟨⟨hr, by omega⟩, by omega, hhc.2⟩, rfl⟩
          · unfold blk00
            simp only [show (2 * r) % 2 = 0 by omega, show (2 * (c - 1) + 1) % 2 = 1 by omega,
              show (2 * r) / 2 = r by omega, show (2 * (c - 1) + 1) / 2 = c - 1 by omega,
              Prod.mk.injEq, true_and]
            omega
        · have hvr : r > 0 ∧ vP t (r - 1) c := by omega
          refine ⟨(2 * (r - 1) + 1, 2 * c, true), ?_, ?_⟩
          · apply Finset.mem_union_right
            simp only [diags3tE3, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Prod.exists]
            exact ⟨r - 1, c, ⟨⟨by omega, hc⟩, by omega, hvr.2⟩, rfl⟩
          · unfold blk00
            simp only [show (2 * (r - 1) + 1) % 2 = 1 by omega, show (2 * c) % 2 = 0 by omega,
              show (2 * (r - 1) + 1) / 2 = r - 1 by omega, show (2 * c) / 2 = c by omega,
              Prod.mk.injEq, and_true]
            omega
  have hcardO : (diags3tOdd t k).card = k * k - t := by
    set T := (Finset.range k ×ˢ Finset.range k) \ ((Finset.range t).image fun c => (k - 1, c))
    have hTsub : ((Finset.range t).image fun c => (k - 1, c)) ⊆ Finset.range k ×ˢ Finset.range k := by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_range] at hv
      rcases hv with ⟨c, hc, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have hTcard : T.card = k * k - t := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub,
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      simp
    rw [← hTcard]
    refine Finset.card_bij (fun d _ => blk10 d) ?_ ?_ ?_
    · intro d hd
      simp only [diags3tOdd, diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists] at hd
      simp only [T, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        not_exists, not_and]
      rcases hd with (⟨r, c, ⟨⟨hr, hc⟩, hcond⟩, rfl⟩ | ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩) |
          ⟨r, c, ⟨⟨hr, hc⟩, hlt, hcond⟩, rfl⟩
      · have h10 : blk10 (2 * r, 2 * c, true) = (r, c) := by
          unfold blk10; simp only [↓reduceIte, show (2 * r) / 2 = r by omega, show (2 * c) / 2 = c by omega]
        rw [h10]; exact ⟨⟨hr, hc⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
      · have h10 : blk10 (2 * r, 2 * c + 1, false) = (r, c + 1) := by
          unfold blk10
          simp only [Bool.false_eq_true, ↓reduceIte, show (2 * c + 1) % 2 = 1 by omega,
            show (2 * r) / 2 = r by omega, show (2 * c + 1) / 2 = c by omega]
        rw [h10]; exact ⟨⟨hr, hlt⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
      · have h10 : blk10 (2 * r + 1, 2 * c, false) = (r, c) := by
          unfold blk10
          simp only [Bool.false_eq_true, ↓reduceIte, show (2 * c) % 2 = 0 by omega,
            show (0 : ℕ) ≠ 1 by decide, show (2 * r + 1) / 2 = r by omega, show (2 * c) / 2 = c by omega]
        rw [h10]; exact ⟨⟨hr, hc⟩, fun x hx heq => by simp only [Prod.mk.injEq] at heq; omega⟩
    · intro d1 hd1 d2 hd2 heq
      have h10_mem : ∀ d ∈ diags3tOdd t k, (2 * (blk10 d).1 + 1, 2 * (blk10 d).2) ∈ ends d := by
        intro d hd
        simp only [diags3tOdd, diags3tO1, diags3tO2, diags3tO3, Finset.mem_union, Finset.mem_image,
          Prod.exists] at hd
        rcases hd with (⟨r, c, _, rfl⟩ | ⟨r, c, _, rfl⟩) | ⟨r, c, _, rfl⟩
        · unfold blk10 ends
          simp only [↓reduceIte, show (2 * r) / 2 = r by omega, show (2 * c) / 2 = c by omega,
            Finset.mem_insert, Finset.mem_singleton, or_true]
        · unfold blk10 ends
          dsimp
          simp only [↓reduceIte, show (2 * c + 1) % 2 = 1 by omega,
            show (2 * r) / 2 = r by omega, show (2 * c + 1) / 2 = c by omega,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          right; exact ⟨trivial, by omega⟩
        · unfold blk10 ends
          dsimp
          simp only [↓reduceIte, show (2 * c) % 2 = 0 by omega,
            show (0 : ℕ) ≠ 1 by decide, show (2 * r + 1) / 2 = r by omega, show (2 * c) / 2 = c by omega,
            Finset.mem_insert, Finset.mem_singleton, true_or]
      have h1 := owner3t_of_mem_ends ht hk (Finset.mem_union_right _ hd1) (h10_mem d1 hd1)
      have h2 := owner3t_of_mem_ends ht hk (Finset.mem_union_right _ hd2) (h10_mem d2 hd2)
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · rintro ⟨r, c⟩ hrc
      simp only [T, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq, not_exists, not_and] at hrc
      rcases hrc with ⟨⟨hr, hc⟩, hnot⟩
      have hnot' : ¬ (r = k - 1 ∧ c < t) := fun ⟨hrk, hct⟩ => hnot c hct hrk.symm rfl
      by_cases hq : ¬ inQ t r c
      · refine ⟨(2 * r, 2 * c, true), ?_, ?_⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          simp only [diags3tO1, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Prod.exists]
          exact ⟨r, c, ⟨⟨hr, hc⟩, hq⟩, rfl⟩
        · unfold blk10
          simp only [↓reduceIte, show (2 * r) / 2 = r by omega, show (2 * c) / 2 = c by omega]
      · by_cases hhc : c > 0 ∧ hQ t r (c - 1)
        · refine ⟨(2 * r, 2 * (c - 1) + 1, false), ?_, ?_⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            simp only [diags3tO2, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Prod.exists]
            exact ⟨r, c - 1, ⟨⟨hr, by omega⟩, by omega, hhc.2⟩, rfl⟩
          · unfold blk10
            simp only [Bool.false_eq_true, ↓reduceIte, show (2 * (c - 1) + 1) % 2 = 1 by omega,
              show (2 * r) / 2 = r by omega, show (2 * (c - 1) + 1) / 2 = c - 1 by omega,
              Prod.mk.injEq, true_and]
            omega
        · have hvr : r + 1 < k ∧ vQ t r c := by omega
          refine ⟨(2 * r + 1, 2 * c, false), ?_, ?_⟩
          · apply Finset.mem_union_right
            simp only [diags3tO3, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Prod.exists]
            exact ⟨r, c, ⟨⟨hr, hc⟩, hvr.1, hvr.2⟩, rfl⟩
          · unfold blk10
            simp only [Bool.false_eq_true, ↓reduceIte, show (2 * c) % 2 = 0 by omega,
              show (0 : ℕ) ≠ 1 by decide, show (2 * r + 1) / 2 = r by omega, show (2 * c) / 2 = c by omega]
  rw [diags3t, Finset.card_union_of_disjoint hdisjEO, hcardE, hcardO]
  have h2kk : 2 * k * k = k * k + k * k := by ring
  have htk : t ≤ k * k := le_trans hk_ge (Nat.le_mul_self k)
  omega

def diags3m1 (m : ℕ) : Finset (ℕ × ℕ × Bool) :=
  let k := 3 * m + 1
  let S0 : Finset (ℕ × ℕ × Bool) := if m = 0 then ∅ else diags3t m (3 * m)
  (S0.image fun d => (d.1 + 2, d.2.1, d.2.2)) ∪
  ((Finset.range (2 * k - 1)).image fun j => (0, j, true)) ∪
  ((Finset.Ico 1 (2 * k - 1)).image fun i => (i, 2 * k - 2, true))

lemma diags3m1_spec (m : ℕ) :
    Valid (2 * (3 * m + 1) - 1) (diags3m1 m) ∧
    (diags3m1 m).card = 2 * (3 * m + 1) * (3 * m + 1) - (2 * m + 1) := by
  set k := 3 * m + 1
  set S0 : Finset (ℕ × ℕ × Bool) := if m = 0 then ∅ else diags3t m (3 * m)
  set A := S0.image fun d => (d.1 + 2, d.2.1, d.2.2)
  set B := (Finset.range (2 * k - 1)).image fun j => (0, j, true)
  set C := (Finset.Ico 1 (2 * k - 1)).image fun i => (i, 2 * k - 2, true)
  have hS0_valid : Valid (6 * m - 1) S0 ∧ S0.card = 2 * (3 * m) * (3 * m) - 2 * m := by
    by_cases hm : m = 0
    · subst hm; simp [S0, Valid]
    · simp only [S0, hm, ↓reduceIte]
      have h := diags3t_spec (t := m) (k := 3 * m) (by omega) (Or.inl rfl)
      simpa only [show 2 * (3 * m) - 1 = 6 * m - 1 by omega] using h
  have hA_bounds : ∀ d ∈ A, 1 ≤ m ∧ 2 ≤ d.1 ∧ d.1 < 2 * k - 1 ∧ d.2.1 < 6 * m - 1 := by
    intro d hd
    simp only [A, Finset.mem_image] at hd
    rcases hd with ⟨d0, hd0, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp [S0] at hd0
    have hlt := hS0_valid.1.1 d0 hd0
    dsimp; omega
  have hA_ends : ∀ d ∈ A, ∀ v ∈ ends d, 1 ≤ m ∧ 2 ≤ v.1 ∧ v.2 ≤ 6 * m - 1 := by
    intro d hd v hv
    have hb := hA_bounds d hd
    rcases d with ⟨i, j, b⟩
    dsimp at hb
    unfold ends at hv
    split_ifs at hv <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl <;> dsimp <;> omega
  have hB_ends : ∀ d ∈ B, ∀ v ∈ ends d, v.1 ≤ 1 ∧ v.2 ≤ 2 * k - 1 ∧ (v.1 = 1 → v.2 ≤ 2 * k - 2) := by
    intro d hd v hv
    simp only [B, Finset.mem_image, Finset.mem_range] at hd
    rcases hd with ⟨j, hj, rfl⟩
    simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega
  have hC_ends : ∀ d ∈ C, ∀ v ∈ ends d, 1 ≤ v.1 ∧ 2 * k - 2 ≤ v.2 ∧ (v.1 = 1 → v.2 = 2 * k - 1) := by
    intro d hd v hv
    simp only [C, Finset.mem_image, Finset.mem_Ico] at hd
    rcases hd with ⟨i, ⟨hi1, hi2⟩, rfl⟩
    simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega
  have hA_valid : Valid (2 * k - 1) A := by
    refine ⟨fun d hd => ⟨(hA_bounds d hd).2.2.1, by have := (hA_bounds d hd).2.2.2; omega⟩, ?_⟩
    intro d1 hd1 d2 hd2 hne
    simp only [A, Finset.mem_image] at hd1 hd2
    rcases hd1 with ⟨x1, hx1, rfl⟩
    rcases hd2 with ⟨x2, hx2, rfl⟩
    have hxne : x1 ≠ x2 := fun h => hne (by rw [h])
    have hsep := hS0_valid.1.2 x1 hx1 x2 hx2 hxne
    refine ⟨by dsimp; omega, ?_⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hshift : ∀ (x : ℕ × ℕ × Bool) (u : ℕ × ℕ),
        u ∈ ends (x.1 + 2, x.2.1, x.2.2) → 2 ≤ u.1 ∧ (u.1 - 2, u.2) ∈ ends x := by
      rintro ⟨i, j, b⟩ u hu
      unfold ends at hu ⊢
      split_ifs at hu ⊢ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢ <;>
        rcases hu with rfl | rfl <;> dsimp <;> refine ⟨by omega, ?_⟩
      · left; simp only [Prod.mk.injEq, and_true]; omega
      · right; simp only [Prod.mk.injEq, and_true]; omega
      · left; simp only [Prod.mk.injEq, and_true]; omega
      · right; simp only [Prod.mk.injEq, and_true]; omega
    exact Finset.disjoint_left.mp hsep.2 (hshift x1 v hv1).2 (hshift x2 v hv2).2
  have hB_valid : Valid (2 * k - 1) B := by
    refine ⟨fun d hd => ?_, fun d1 hd1 d2 hd2 hne => ?_⟩
    · simp only [B, Finset.mem_image, Finset.mem_range] at hd
      rcases hd with ⟨j, hj, rfl⟩; dsimp; omega
    · simp only [B, Finset.mem_image, Finset.mem_range] at hd1 hd2
      rcases hd1 with ⟨j1, _, rfl⟩
      rcases hd2 with ⟨j2, _, rfl⟩
      have hjne : j1 ≠ j2 := fun h => hne (by rw [h])
      refine ⟨Or.inr hjne, ?_⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  have hC_valid : Valid (2 * k - 1) C := by
    refine ⟨fun d hd => ?_, fun d1 hd1 d2 hd2 hne => ?_⟩
    · simp only [C, Finset.mem_image, Finset.mem_Ico] at hd
      rcases hd with ⟨i, ⟨_, hi2⟩, rfl⟩; dsimp; omega
    · simp only [C, Finset.mem_image, Finset.mem_Ico] at hd1 hd2
      rcases hd1 with ⟨i1, _, rfl⟩
      rcases hd2 with ⟨i2, _, rfl⟩
      have hine : i1 ≠ i2 := fun h => hne (by rw [h])
      refine ⟨Or.inl hine, ?_⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [ends, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro d hA hB
    have ha := hA_bounds d hA
    simp only [B, Finset.mem_image] at hB
    rcases hB with ⟨j, _, rfl⟩; dsimp at ha; omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro d hA hC
    have ha := hA_bounds d hA
    simp only [C, Finset.mem_image] at hC
    rcases hC with ⟨i, _, rfl⟩; dsimp at ha; omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro d hB hC
    simp only [B, C, Finset.mem_image, Finset.mem_Ico] at hB hC
    rcases hB with ⟨j, _, rfl⟩
    rcases hC with ⟨i, ⟨hi1, _⟩, heq⟩
    simp only [Prod.mk.injEq] at heq; omega
  constructor
  · show Valid (2 * k - 1) (A ∪ B ∪ C)
    refine ⟨fun d hd => ?_, fun d1 hd1 d2 hd2 hne => ?_⟩
    · simp only [Finset.mem_union] at hd
      rcases hd with (h | h) | h
      · exact hA_valid.1 d h
      · exact hB_valid.1 d h
      · exact hC_valid.1 d h
    · simp only [Finset.mem_union] at hd1 hd2
      rcases hd1 with (h1 | h1) | h1 <;> rcases hd2 with (h2 | h2) | h2
      · exact hA_valid.2 d1 h1 d2 h2 hne
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · have ha := hA_bounds d1 h1
          simp only [B, Finset.mem_image] at h2; rcases h2 with ⟨j, _, rfl⟩; dsimp at ha ⊢; omega
        · have e1 := hA_ends d1 h1 v hv1; have e2 := hB_ends d2 h2 v hv2; omega
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · have ha := hA_bounds d1 h1
          simp only [C, Finset.mem_image] at h2; rcases h2 with ⟨i, _, rfl⟩; dsimp at ha ⊢; omega
        · have e1 := hA_ends d1 h1 v hv1; have e2 := hC_ends d2 h2 v hv2; omega
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · have ha := hA_bounds d2 h2
          simp only [B, Finset.mem_image] at h1; rcases h1 with ⟨j, _, rfl⟩; dsimp at ha ⊢; omega
        · have e1 := hB_ends d1 h1 v hv1; have e2 := hA_ends d2 h2 v hv2; omega
      · exact hB_valid.2 d1 h1 d2 h2 hne
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · simp only [B, C, Finset.mem_image, Finset.mem_Ico] at h1 h2
          rcases h1 with ⟨j, _, rfl⟩; rcases h2 with ⟨i, ⟨hi1, _⟩, rfl⟩; dsimp; omega
        · have e1 := hB_ends d1 h1 v hv1; have e2 := hC_ends d2 h2 v hv2; omega
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · have ha := hA_bounds d2 h2
          simp only [C, Finset.mem_image] at h1; rcases h1 with ⟨i, _, rfl⟩; dsimp at ha ⊢; omega
        · have e1 := hC_ends d1 h1 v hv1; have e2 := hA_ends d2 h2 v hv2; omega
      · refine ⟨?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
        · simp only [B, C, Finset.mem_image, Finset.mem_Ico] at h1 h2
          rcases h1 with ⟨i, ⟨hi1, _⟩, rfl⟩; rcases h2 with ⟨j, _, rfl⟩; dsimp; omega
        · have e1 := hC_ends d1 h1 v hv1; have e2 := hB_ends d2 h2 v hv2; omega
      · exact hC_valid.2 d1 h1 d2 h2 hne
  · show (A ∪ B ∪ C).card = 2 * k * k - (2 * m + 1)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB]
    have hcardA : A.card = S0.card :=
      Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp at h; simp only [Prod.mk.injEq]; exact ⟨by omega, h.2.1, h.2.2⟩)
    have hcardB : B.card = 2 * k - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      simp
    have hcardC : C.card = 2 * k - 2 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      rw [Nat.card_Ico]; omega
    rw [hcardA, hS0_valid.2, hcardB, hcardC]
    have hmm : m ≤ m * m := Nat.le_mul_self m
    have hkk : k ≤ k * k := Nat.le_mul_self k
    have hle1 : 2 * m ≤ 2 * (3 * m) * (3 * m) := by
      have : 2 * (3 * m) * (3 * m) = 18 * (m * m) := by ring
      omega
    have hle2 : 2 * m + 1 ≤ 2 * k * k := by
      have : 2 * k * k = 2 * (k * k) := by ring
      omega
    zify [hle1, hle2, show 1 ≤ 2 * k by omega, show 2 ≤ 2 * k by omega]
    have hk_z : (k : ℤ) = 3 * (m : ℤ) + 1 := by omega
    rw [hk_z]; ring

lemma odd_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ S, Valid (2 * k - 1) S ∧ S.card = 2 * k * k - (2 * k + 2) / 3 := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · set t := k / 3
    have ht : 1 ≤ t := by omega
    have hkeq : k = 3 * t := by omega
    refine ⟨diags3t t k, ?_⟩
    have h := diags3t_spec ht (Or.inl hkeq)
    have hdiv : (2 * k + 2) / 3 = 2 * t := by omega
    rw [hdiv]; exact h
  · set m := k / 3
    have hkeq : k = 3 * m + 1 := by omega
    refine ⟨diags3m1 m, ?_⟩
    have h := diags3m1_spec m
    have hdiv : (2 * k + 2) / 3 = 2 * m + 1 := by omega
    rw [hdiv, hkeq]
    exact h
  · set t := (k + 1) / 3
    have ht : 1 ≤ t := by omega
    have hkeq : k = 3 * t - 1 := by omega
    refine ⟨diags3t t k, ?_⟩
    have h := diags3t_spec ht (Or.inr hkeq)
    have hdiv : (2 * k + 2) / 3 = 2 * t := by omega
    rw [hdiv]; exact h

theorem main_proved : ∀ n : ℕ, 0 < n → (A264041 n : ℤ) = a n + ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : m + m = 2 * m := by omega
    rw [h1, a_even, A264041_eq_of_bounds (even_upper_bound m) ⟨evenDiags m, even_lower_bound m⟩]
    have hdiv : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
      rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
        Nat.mul_div_right _ (by norm_num)]
    rw [hdiv]; push_cast; ring
  · set k := m + 1
    have h1 : 2 * m + 1 = 2 * k - 1 := by omega
    rw [h1, a_odd k (by omega),
      A264041_eq_of_bounds (odd_upper_bound k (by omega)) (odd_lower_bound k (by omega))]
    have hdiv : (2 * k - 1) * (2 * k - 1 + 1) / 2 = k * (2 * k - 1) := by
      rw [show 2 * k - 1 + 1 = 2 * k by omega,
        show (2 * k - 1) * (2 * k) = 2 * (k * (2 * k - 1)) by ring,
        Nat.mul_div_right _ (by norm_num)]
    rw [hdiv]
    have hkk : k ≤ k * k := Nat.le_mul_self k
    have h2kk : 2 * k * k = 2 * (k * k) := by ring
    have hsub1 : (2 * k + 2) / 3 ≤ 2 * k * k := by omega
    have hsub2 : k ≤ 2 * k * k := by omega
    have hmul : k * (2 * k - 1) = 2 * k * k - k := by
      rw [Nat.mul_sub_left_distrib]; ring_nf
    rw [hmul]
    zify [hsub1, hsub2]
    have hq : (k : ℤ) / 3 + (2 * (k : ℤ) + 2) / 3 = (k : ℤ) := by omega
    linarith

end Proof_oeis_a260160

theorem OMA.solution : type_of% @OMA.S_oeis_a260160.main :=
  Proof_oeis_a260160.main_proved
