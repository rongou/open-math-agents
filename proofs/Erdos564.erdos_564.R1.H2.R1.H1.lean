import OMAReductions.R_Erdos564_erdos_564_R1_H2_R1
import Mathlib

/-!
Proves `Erdos564.erdos_564.R1.H2.R1.H1`: eventually `2 * (4 ^ (30 * n) + 1) ≤ hypergraphRamsey 3 n`.

Union bound over random 2-colourings: if every colouring of `Fin m` has a monochromatic
`n`-set, then counting colourings constant on the triples of a fixed `n`-set gives
`2 ^ (n.choose 3) ≤ 2 * m.choose n`, which fails for `m < 2 ^ (60 n + 2)` once `n ≥ 400`.
The finiteness of hypergraph Ramsey numbers (needed so the `sInf` is not over the empty set)
is the stepping-up argument from `proofs/Erdos562.erdos_562.R1.H1.lean` (by linche89), reused verbatim.
-/

namespace OMA.Proof_Erdos564_R1_H2_R1_H1


open Combinatorics Filter Asymptotics

private def HasRamsey (r n m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color

private lemma hasRamsey_one (n : ℕ) : HasRamsey 1 n (2 * n) := by
  intro c
  classical
  let A : Finset (Fin (2 * n)) := Finset.univ.filter fun x => c {x} = false
  let B : Finset (Fin (2 * n)) := Finset.univ.filter fun x => c {x} = true
  have hsum : A.card + B.card = 2 * n := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      simp [h1] at h2
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c {x} <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases hA : n ≤ A.card
  · obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hA
    refine ⟨S, hScard, false, fun e heS hecard => ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hecard
    have hxA : x ∈ A := hSA (heS (Finset.mem_singleton_self x))
    exact (Finset.mem_filter.mp hxA).2
  · have hB : n ≤ B.card := by omega
    obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hB
    refine ⟨S, hScard, true, fun e heS hecard => ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hecard
    have hxB : x ∈ B := hSB (heS (Finset.mem_singleton_self x))
    exact (Finset.mem_filter.mp hxB).2

private lemma exists_large_fiber {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Finset α) (f : α → β) (k : ℕ) (hk : Fintype.card β * k < A.card) :
    ∃ b : β, k + 1 ≤ (A.filter fun x => f x = b).card := by
  by_contra h
  push Not at h
  have hsum : A.card = ∑ b : β, (A.filter fun x => f x = b).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hle : ∑ b : β, (A.filter fun x => f x = b).card ≤ ∑ _ : β, k :=
    Finset.sum_le_sum fun b _ => Nat.le_of_lt_succ (h b)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

private def pool (d M : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => 1 + 2 ^ (M ^ d) * pool d M t

private lemma pool_pos (d M t : ℕ) : 1 ≤ pool d M t := by
  cases t <;> simp [pool]

private lemma finset_card_eq_image_fin {α : Type*} [DecidableEq α] {k d : ℕ}
    (v : Fin k → α) (F : Finset α) (hFsub : F ⊆ Finset.univ.image v) (hFcard : F.card = d) :
    ∃ u : Fin d → Fin k, Finset.univ.image (v ∘ u) = F := by
  classical
  let e : Fin d ≃ F := (Fintype.equivFinOfCardEq (by simpa using hFcard)).symm
  have hpre : ∀ i : Fin d, ∃ j : Fin k, v j = (e i).1 := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hFsub (e i).2)
    exact ⟨j, hj⟩
  choose u hu using hpre
  refine ⟨u, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [hu i]
    exact (e i).2
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    rw [hu]
    simp

/-- From the greedy construction at `k = M`, every `(d + 1)`-subset of `{v 0, ..., v (M - 2)}`
gets a well-defined color when extended by any later `v j`, including `v (M - 1)`. -/
private lemma erdos_rado_step_seq {d M N : ℕ} (c : Finset (Fin N) → Bool)
    (hN : pool d M M ≤ N) :
    ∃ v : Fin M → Fin N,
      Function.Injective v ∧
      ∀ (F : Finset (Fin M)) (j₁ j₂ : Fin M),
        F.card = d + 1 →
        (∀ i ∈ F, i < j₁) → (∀ i ∈ F, i < j₂) →
        c (insert (v j₁) (F.image v)) = c (insert (v j₂) (F.image v)) := by
  classical
  suffices h : ∀ k : ℕ, k ≤ M →
      ∃ (v : Fin k → Fin N) (A : Finset (Fin N)),
        Function.Injective v ∧
        (∀ i : Fin k, v i ∉ A) ∧
        pool d M (M - k) ≤ A.card ∧
        (∀ F : Finset (Fin k), F.card = d + 1 →
          ∀ x ∈ A, ∀ y ∈ A, c (insert x (F.image v)) = c (insert y (F.image v))) ∧
        (∀ (F : Finset (Fin k)) (j₁ j₂ : Fin k), F.card = d + 1 →
          (∀ i ∈ F, i < j₁) → (∀ i ∈ F, i < j₂) →
          c (insert (v j₁) (F.image v)) = c (insert (v j₂) (F.image v))) ∧
        (∀ (F : Finset (Fin k)) (j : Fin k) (x : Fin N), F.card = d + 1 →
          (∀ i ∈ F, i < j) → x ∈ A →
          c (insert (v j) (F.image v)) = c (insert x (F.image v))) by
    obtain ⟨v, _, hv_inj, _, _, _, hseq, _⟩ := h M (le_refl M)
    exact ⟨v, hv_inj, hseq⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Finset.univ, fun i => i.elim0, fun i => i.elim0, by simpa using hN,
      ?_, ?_, ?_⟩
    · intro F hF; exfalso; rw [Finset.eq_empty_of_isEmpty F] at hF; simp at hF
    · intro F j₁; exact j₁.elim0
    · intro F j; exact j.elim0
  | succ k ih =>
    intro hkM
    obtain ⟨v, A, hv_inj, hv_disj, hA_card, hInvA, hSeq, hCross⟩ := ih (Nat.le_of_succ_le hkM)
    have hsub : M - k = (M - (k + 1)) + 1 := by omega
    rw [hsub] at hA_card
    have hA_ne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (pool_pos d M _) hA_card)
    obtain ⟨w, hwA⟩ := hA_ne
    let A0 : Finset (Fin N) := A.erase w
    have hA0_card : 2 ^ (M ^ d) * pool d M (M - (k + 1)) ≤ A0.card := by
      have her : A0.card + 1 = A.card := by simpa [A0] using Finset.card_erase_add_one hwA
      have hdef : pool d M ((M - (k + 1)) + 1) = 1 + 2 ^ (M ^ d) * pool d M (M - (k + 1)) := rfl
      omega
    let f : Fin N → ((Fin d → Fin k) → Bool) :=
      fun x u => c (insert x (insert w (Finset.univ.image (v ∘ u))))
    have hcardβ : Fintype.card ((Fin d → Fin k) → Bool) ≤ 2 ^ (M ^ d) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) d)
    have hp_pos : 1 ≤ pool d M (M - (k + 1)) := pool_pos d M _
    have hstrict : Fintype.card ((Fin d → Fin k) → Bool) * (pool d M (M - (k + 1)) - 1) < A0.card := by
      have hmul : Fintype.card ((Fin d → Fin k) → Bool) * (pool d M (M - (k + 1)) - 1) ≤
          2 ^ (M ^ d) * (pool d M (M - (k + 1)) - 1) :=
        Nat.mul_le_mul_right _ hcardβ
      have hpow_pos : 1 ≤ 2 ^ (M ^ d) := Nat.one_le_pow _ _ (by decide)
      have hlt : 2 ^ (M ^ d) * (pool d M (M - (k + 1)) - 1) < 2 ^ (M ^ d) * pool d M (M - (k + 1)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    obtain ⟨g, hg_card⟩ := exists_large_fiber A0 f (pool d M (M - (k + 1)) - 1) hstrict
    let A' : Finset (Fin N) := A0.filter fun x => f x = g
    have hA'_card : pool d M (M - (k + 1)) ≤ A'.card := by
      change pool d M (M - (k + 1)) ≤ (A0.filter fun x => f x = g).card
      omega
    have hA'_sub_A0 : A' ⊆ A0 := Finset.filter_subset _ _
    have hA'_sub_A : A' ⊆ A := hA'_sub_A0.trans (Finset.erase_subset _ _)
    let v' : Fin (k + 1) → Fin N := Fin.snoc v w
    have hv'_inj : Function.Injective v' := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro h
        simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (h ▸ hwA) (hv_disj j')
      · intro h
        simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (h.symm ▸ hwA) (hv_disj i')
      · intro h
        simp only [v', Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (hv_inj h)
    have hv'_disj : ∀ i : Fin (k + 1), v' i ∉ A' := by
      intro i hi
      refine Fin.lastCases ?_ (fun i' => ?_) i hi
      · intro h; simp only [v', Fin.snoc_last] at h; exact (Finset.notMem_erase w A) (hA'_sub_A0 h)
      · intro h; simp only [v', Fin.snoc_castSucc] at h; exact hv_disj i' (hA'_sub_A h)
    have hpull : ∀ (F : Finset (Fin (k + 1))), Fin.last k ∉ F →
        ∃ F0 : Finset (Fin k), F = F0.image Fin.castSucc ∧ F0.card = F.card ∧ F.image v' = F0.image v := by
      intro F hlast
      let F0 : Finset (Fin k) := Finset.univ.filter fun i => i.castSucc ∈ F
      have hFeq : F = F0.image Fin.castSucc := by
        ext j
        simp only [F0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          refine Fin.lastCases (fun h => absurd h hlast) (fun j' h => ⟨j', h, rfl⟩) j hj
        · rintro ⟨i, hi, rfl⟩; exact hi
      have hcard : F0.card = F.card := by
        rw [hFeq, Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
      have himg : F.image v' = F0.image v := by
        rw [hFeq, Finset.image_image]
        congr 1; ext i; simp [v']
      exact ⟨F0, hFeq, hcard, himg⟩
    have hInvA' : ∀ F : Finset (Fin (k + 1)), F.card = d + 1 →
        ∀ x ∈ A', ∀ y ∈ A', c (insert x (F.image v')) = c (insert y (F.image v')) := by
      intro F hFcard x hx y hy
      by_cases hlast : Fin.last k ∈ F
      · have hnotlast : Fin.last k ∉ F.erase (Fin.last k) := Finset.notMem_erase _ _
        obtain ⟨F0, _, hF0card, hF0img⟩ := hpull (F.erase (Fin.last k)) hnotlast
        have hF0d : F0.card = d := by
          have := Finset.card_erase_add_one hlast
          omega
        obtain ⟨u, hu⟩ := finset_card_eq_image_fin v (F0.image v)
          (Finset.image_subset_image (Finset.subset_univ _))
          (by rw [Finset.card_image_of_injective _ hv_inj, hF0d])
        have hw_eq : w = v' (Fin.last k) := by simp [v']
        have hFimg : F.image v' = insert w (Finset.univ.image (v ∘ u)) := by
          rw [hu, ← hF0img, hw_eq, ← Finset.image_insert, Finset.insert_erase hlast]
        have hfx : f x = g := (Finset.mem_filter.mp hx).2
        have hfy : f y = g := (Finset.mem_filter.mp hy).2
        have hfg : f x u = f y u := by rw [hfx, hfy]
        simpa [f, hFimg] using hfg
      · obtain ⟨F0, _, hF0card, hF0img⟩ := hpull F hlast
        rw [hF0img]
        exact hInvA F0 (by omega) x (hA'_sub_A hx) y (hA'_sub_A hy)
    have hSeq' : ∀ (F : Finset (Fin (k + 1))) (j₁ j₂ : Fin (k + 1)), F.card = d + 1 →
        (∀ i ∈ F, i < j₁) → (∀ i ∈ F, i < j₂) →
        c (insert (v' j₁) (F.image v')) = c (insert (v' j₂) (F.image v')) := by
      intro F j₁ j₂ hFcard hj₁ hj₂
      have hlast : Fin.last k ∉ F := by
        intro hl
        have hlt := hj₁ (Fin.last k) hl
        exact absurd hlt (not_lt.mpr (Fin.le_last j₁))
      obtain ⟨F0, hFeq, hF0card, hF0img⟩ := hpull F hlast
      rw [hF0img]
      refine Fin.lastCases ?_ (fun j₁' => ?_) j₁ hj₁
      · intro _
        refine Fin.lastCases (fun _ => rfl) (fun j₂' hj₂' => ?_) j₂ hj₂
        simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
        have hlt2 : ∀ i ∈ F0, i < j₂' := fun i hi => by
          have := hj₂' i.castSucc (hFeq ▸ Finset.mem_image_of_mem _ hi)
          exact Fin.castSucc_lt_castSucc_iff.mp this
        exact (hCross F0 j₂' w (by omega) hlt2 hwA).symm
      · intro hj₁'
        have hlt1 : ∀ i ∈ F0, i < j₁' := fun i hi => by
          have := hj₁' i.castSucc (hFeq ▸ Finset.mem_image_of_mem _ hi)
          exact Fin.castSucc_lt_castSucc_iff.mp this
        refine Fin.lastCases ?_ (fun j₂' hj₂' => ?_) j₂ hj₂
        · intro _
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
          exact hCross F0 j₁' w (by omega) hlt1 hwA
        · simp only [v', Fin.snoc_castSucc]
          have hlt2 : ∀ i ∈ F0, i < j₂' := fun i hi => by
            have := hj₂' i.castSucc (hFeq ▸ Finset.mem_image_of_mem _ hi)
            exact Fin.castSucc_lt_castSucc_iff.mp this
          exact hSeq F0 j₁' j₂' (by omega) hlt1 hlt2
    have hCross' : ∀ (F : Finset (Fin (k + 1))) (j : Fin (k + 1)) (x : Fin N), F.card = d + 1 →
        (∀ i ∈ F, i < j) → x ∈ A' →
        c (insert (v' j) (F.image v')) = c (insert x (F.image v')) := by
      intro F j x hFcard hj hx
      have hlast : Fin.last k ∉ F := by
        intro hl
        exact absurd (hj (Fin.last k) hl) (not_lt.mpr (Fin.le_last j))
      obtain ⟨F0, hFeq, hF0card, hF0img⟩ := hpull F hlast
      rw [hF0img]
      refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
      · intro _
        simp only [v', Fin.snoc_last]
        exact hInvA F0 (by omega) w hwA x (hA'_sub_A hx)
      · simp only [v', Fin.snoc_castSucc]
        have hlt : ∀ i ∈ F0, i < j' := fun i hi => by
          have := hj' i.castSucc (hFeq ▸ Finset.mem_image_of_mem _ hi)
          exact Fin.castSucc_lt_castSucc_iff.mp this
        exact hCross F0 j' x (by omega) hlt (hA'_sub_A hx)
    exact ⟨v', A', hv'_inj, hv'_disj, hA'_card, hInvA', hSeq', hCross'⟩

private lemma hasRamsey_succ {d n m : ℕ} (hm : HasRamsey (d + 1) n m) :
    HasRamsey (d + 2) (n + 1) (pool d (m + 1) (m + 1)) := by
  classical
  intro c
  obtain ⟨v, hv_inj, hseq⟩ := erdos_rado_step_seq (d := d) (M := m + 1) c (le_refl _)
  let c' : Finset (Fin m) → Bool :=
    fun E => c (insert (v (Fin.last m)) ((E.image Fin.castSucc).image v))
  obtain ⟨S0, hS0card, col, hS0mono⟩ := hm c'
  let S : Finset (Fin (m + 1)) := insert (Fin.last m) (S0.image Fin.castSucc)
  have hlast_notmem : Fin.last m ∉ S0.image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h
    exact Fin.castSucc_ne_last i h
  have hScard : (S.image v).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_insert_of_notMem hlast_notmem,
      Finset.card_image_of_injective _ (Fin.castSucc_injective m), hS0card]
  refine ⟨S.image v, hScard, col, ?_⟩
  intro e heS hecard
  let U : Finset (Fin (m + 1)) := S.filter fun i => v i ∈ e
  have hU_img : U.image v = e := by
    ext z
    simp only [U, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hzi⟩, rfl⟩; exact hzi
    · intro hz
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (heS hz)
      exact ⟨i, ⟨hiS, hz⟩, rfl⟩
  have hU_card : U.card = d + 2 := by
    rw [← Finset.card_image_of_injective U hv_inj, hU_img, hecard]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let top : Fin (m + 1) := U.max' hU_ne
  have htop_mem : top ∈ U := Finset.max'_mem U hU_ne
  let F : Finset (Fin (m + 1)) := U.erase top
  have hF_card : F.card = d + 1 := by
    have := Finset.card_erase_add_one htop_mem
    dsimp [F]
    omega
  have hF_lt_top : ∀ i ∈ F, i < top := by
    intro i hi
    have hne : i ≠ top := (Finset.mem_erase.mp hi).1
    have hle : i ≤ top := Finset.le_max' U i (Finset.mem_erase.mp hi).2
    exact lt_of_le_of_ne hle hne
  have hF_lt_last : ∀ i ∈ F, i < Fin.last m :=
    fun i hi => lt_of_lt_of_le (hF_lt_top i hi) (Fin.le_last top)
  have hF_sub_S0 : F ⊆ S0.image Fin.castSucc := by
    intro i hi
    have hiU : i ∈ U := (Finset.mem_erase.mp hi).2
    have hiS : i ∈ S := (Finset.mem_filter.mp hiU).1
    rcases Finset.mem_insert.mp hiS with rfl | hmem
    · exact absurd (hF_lt_last _ hi) (lt_irrefl _)
    · exact hmem
  let E : Finset (Fin m) := S0.filter fun i => i.castSucc ∈ F
  have hE_sub : E ⊆ S0 := Finset.filter_subset _ _
  have hE_img : E.image Fin.castSucc = F := by
    ext j
    simp only [E, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiF⟩, rfl⟩; exact hiF
    · intro hjF
      obtain ⟨i, hiS0, rfl⟩ := Finset.mem_image.mp (hF_sub_S0 hjF)
      exact ⟨i, ⟨hiS0, hjF⟩, rfl⟩
  have hE_card : E.card = d + 1 := by
    rw [← Finset.card_image_of_injective E (Fin.castSucc_injective m), hE_img, hF_card]
  have he_eq : e = insert (v top) (F.image v) := by
    rw [← hU_img, ← Finset.image_insert, Finset.insert_erase htop_mem]
  rw [he_eq, hseq F top (Fin.last m) hF_card hF_lt_top hF_lt_last, ← hE_img]
  exact hS0mono E hE_sub hE_card

private lemma hasRamsey_mono_n {r n₁ n₂ m : ℕ} (h : HasRamsey r n₂ m) (hle : n₁ ≤ n₂) :
    HasRamsey r n₁ m := by
  intro c
  obtain ⟨S, hScard, col, hmono⟩ := h c
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (hScard ▸ hle)
  exact ⟨S', hS'card, col, fun e he => hmono e (he.trans hS'sub)⟩

private lemma exists_hasRamsey : ∀ r n : ℕ, 1 ≤ r → ∃ m : ℕ, HasRamsey r n m := by
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ r ih =>
    cases r with
    | zero => intro n _; exact ⟨2 * n, hasRamsey_one n⟩
    | succ d =>
      intro n _
      obtain ⟨m, hm⟩ := ih n (by omega)
      exact ⟨pool d (m + 1) (m + 1), hasRamsey_mono_n (hasRamsey_succ hm) (Nat.le_succ n)⟩

private lemma card_fix (m : ℕ) (T : Finset (Finset (Fin m))) (b : Bool) :
    (Fintype.piFinset (fun e : Finset (Fin m) =>
      if e ∈ T then ({b} : Finset Bool) else Finset.univ)).card * 2 ^ T.card = 2 ^ (2 ^ m) := by
  classical
  rw [Fintype.card_piFinset]
  have h1 : ∀ e : Finset (Fin m), (if e ∈ T then ({b} : Finset Bool) else Finset.univ).card =
      if e ∈ T then 1 else 2 := by
    intro e; split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← pow_add]
  congr 1
  rw [show (Finset.univ.filter fun x => x ∉ T) = Tᶜ by ext; simp, Finset.card_compl,
    Fintype.card_finset, Fintype.card_fin]
  have := T.card_le_univ
  rw [Fintype.card_finset, Fintype.card_fin] at this
  omega

private lemma key {n m : ℕ} (h : HasRamsey 3 n m) : 2 ^ (n.choose 3) ≤ 2 * m.choose n := by
  classical
  let A : Finset (Fin m) → Bool → Finset (Finset (Fin m) → Bool) := fun S b =>
    Fintype.piFinset (fun e => if e ∈ S.powersetCard 3 then ({b} : Finset Bool) else Finset.univ)
  have cover : (Finset.univ : Finset (Finset (Fin m) → Bool)) ⊆
      (Finset.univ.powersetCard n).biUnion (fun S => Finset.univ.biUnion (A S)) := by
    intro c _
    obtain ⟨S, hS, b, hb⟩ := h c
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_univ, true_and,
      Finset.subset_univ]
    refine ⟨S, hS, b, ?_⟩
    rw [Fintype.mem_piFinset]
    intro e
    split_ifs with he
    · rw [Finset.mem_powersetCard] at he
      simp [hb e he.1 he.2]
    · simp
  have hc := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun S _ => Finset.card_biUnion_le))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_bool] at hc
  have hmul := Nat.mul_le_mul_right (2 ^ n.choose 3) hc
  rw [Finset.sum_mul] at hmul
  have hS : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
      (∑ b, (A S b).card) * 2 ^ n.choose 3 = 2 * 2 ^ (2 ^ m) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_mul]
    have : ∀ b, (A S b).card * 2 ^ n.choose 3 = 2 ^ (2 ^ m) := by
      intro b
      have := card_fix m (S.powersetCard 3) b
      rwa [Finset.card_powersetCard, hS.2] at this
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hmul
  have hp : 0 < 2 ^ (2 ^ m) := by positivity
  have : 2 ^ (2 ^ m) * 2 ^ n.choose 3 ≤ 2 ^ (2 ^ m) * (2 * m.choose n) := by
    calc 2 ^ (2 ^ m) * 2 ^ n.choose 3 = 2 ^ 2 ^ m * 2 ^ n.choose 3 := rfl
      _ ≤ m.choose n * (2 * 2 ^ 2 ^ m) := hmul
      _ = 2 ^ (2 ^ m) * (2 * m.choose n) := by ring
  exact Nat.le_of_mul_le_mul_left this hp

private lemma choose3 (n : ℕ) (hn : 400 ≤ n) : 60 * n * n + 2 * n + 2 ≤ n.choose 3 := by
  have h6 : n.descFactorial 3 = Nat.factorial 3 * n.choose 3 := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h6
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 400 + k - 2 = 398 + k := by omega
  have e2 : 400 + k - 1 = 399 + k := by omega
  rw [e1, e2, Nat.sub_zero, mul_one] at h6
  norm_num at h6
  nlinarith

theorem bound : ∀ᶠ n : ℕ in atTop, 2 * (4 ^ (30 * n) + 1) ≤ hypergraphRamsey 3 n := by
  filter_upwards [eventually_ge_atTop 400] with n hn
  apply le_csInf (exists_hasRamsey 3 n (by norm_num))
  intro m hm
  by_contra hlt
  push Not at hlt
  have hk := key hm
  have h4 : 1 ≤ 4 ^ (30 * n) := Nat.one_le_pow _ _ (by norm_num)
  have hm4 : m ≤ 2 ^ (60 * n + 2) := by
    have : 2 ^ (60 * n + 2) = 4 * 4 ^ (30 * n) := by
      rw [show 60 * n + 2 = 2 * (30 * n + 1) by ring, pow_mul]; norm_num [pow_succ]; ring
    omega
  have hc : m.choose n ≤ m ^ n := Nat.choose_le_pow m n
  have hp : m ^ n ≤ (2 ^ (60 * n + 2)) ^ n := Nat.pow_le_pow_left hm4 n
  rw [← pow_mul] at hp
  have : 2 ^ n.choose 3 ≤ 2 ^ ((60 * n + 2) * n + 1) := by
    rw [pow_succ]; omega
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have := choose3 n hn
  nlinarith

end OMA.Proof_Erdos564_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H2_R1.H1 :=
  OMA.Proof_Erdos564_R1_H2_R1_H1.bound
