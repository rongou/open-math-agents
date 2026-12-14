import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R2

-- Credit: generalized from the 2-color Bool Erdős–Rado stepping-up proof in
-- `proofs/Erdos564.erdos_564.R1.H2.R1.H1.lean` and `proofs/Erdos562.erdos_562.R1.H1.lean`
-- (by @linche89).

/-!
Proves `Erdos564.erdos_564.R2.H2.R1.H2.R2.H2`:
the 4-color 3-uniform Erdős–Rado stepping-up upper bound `R_3(l; 4) ≤ 2 ^ (2 ^ (30 * l))`
for all `l ≥ 1`.

Using the 4-color pool recurrence `pool4 d M 0 = 1`,
`pool4 d M (t + 1) = 1 + 4 ^ (M ^ d) * pool4 d M t`:
1. Base `r = 1`: `HasRamsey4 1 l (4 * l)` for `l ≥ 1`.
2. Step `r = 1 → 2` (`d = 0`, `M = 4 * l + 1`): `hasRamsey4_succ` yields
   `HasRamsey4 2 (l + 1) m₂` with `m₂ ≤ 5 ^ (4 * l + 1) ≤ 2 ^ (13 * l)`.
3. Step `r = 2 → 3` (`d = 1`, `M = m₂ + 1 ≤ 2 ^ (14 * l)`): `hasRamsey4_succ` and
   `hasRamsey4_mono_n` yield `HasRamsey4 3 l m₃` with
   `m₃ ≤ (4 ^ M + 1) ^ M ≤ 2 ^ (2 * (M + 1) * M) ≤ 2 ^ (2 ^ (30 * l))`.
4. Monotonicity (`OMA.R_Erdos564_erdos_564_R2_H2_R1.ramsey3_mono`) lifts `m₃` to `2 ^ (2 ^ (30 * l))`.
-/

namespace OMA.Proof_Erdos564_R2_H2_R1_H2_R2_H2

private def HasRamsey4 (r n m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Fin 4,
    ∃ S : Finset (Fin m), S.card = n ∧
      ∃ color : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color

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

private lemma hasRamsey4_one {l : ℕ} (hl : 1 ≤ l) : HasRamsey4 1 l (4 * l) := by
  intro c
  classical
  have hlt : Fintype.card (Fin 4) * (l - 1) < (Finset.univ : Finset (Fin (4 * l))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, hcol⟩ :=
    exists_large_fiber (Finset.univ : Finset (Fin (4 * l))) (fun x => c {x}) (l - 1) hlt
  have hcard : l ≤ (Finset.univ.filter fun x : Fin (4 * l) => c {x} = col).card := by
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S, hScard, col, fun e heS hecard => ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hecard
  have hx := hSsub (heS (Finset.mem_singleton_self x))
  exact (Finset.mem_filter.mp hx).2

private def pool4 (d M : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => 1 + 4 ^ (M ^ d) * pool4 d M t

private lemma pool4_pos (d M t : ℕ) : 1 ≤ pool4 d M t := by
  cases t <;> simp [pool4]

private lemma pool4_le (d M t : ℕ) : pool4 d M t ≤ (4 ^ (M ^ d) + 1) ^ t := by
  induction t with
  | zero => simp [pool4]
  | succ t ih =>
    have h1 : 1 ≤ (4 ^ (M ^ d) + 1) ^ t := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      pool4 d M (t + 1) = 1 + 4 ^ (M ^ d) * pool4 d M t := rfl
      _ ≤ 1 + 4 ^ (M ^ d) * (4 ^ (M ^ d) + 1) ^ t :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) 1
      _ ≤ (4 ^ (M ^ d) + 1) ^ t + 4 ^ (M ^ d) * (4 ^ (M ^ d) + 1) ^ t :=
        Nat.add_le_add_right h1 _
      _ = (4 ^ (M ^ d) + 1) ^ (t + 1) := by ring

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
private lemma erdos_rado_step_seq4 {d M N : ℕ} (c : Finset (Fin N) → Fin 4)
    (hN : pool4 d M M ≤ N) :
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
        pool4 d M (M - k) ≤ A.card ∧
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
    have hA_ne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (pool4_pos d M _) hA_card)
    obtain ⟨w, hwA⟩ := hA_ne
    let A0 : Finset (Fin N) := A.erase w
    have hA0_card : 4 ^ (M ^ d) * pool4 d M (M - (k + 1)) ≤ A0.card := by
      have her : A0.card + 1 = A.card := by simpa [A0] using Finset.card_erase_add_one hwA
      have hdef : pool4 d M ((M - (k + 1)) + 1) =
          1 + 4 ^ (M ^ d) * pool4 d M (M - (k + 1)) := rfl
      omega
    let f : Fin N → ((Fin d → Fin k) → Fin 4) :=
      fun x u => c (insert x (insert w (Finset.univ.image (v ∘ u))))
    have hcardβ : Fintype.card ((Fin d → Fin k) → Fin 4) ≤ 4 ^ (M ^ d) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (by omega) d)
    have hp_pos : 1 ≤ pool4 d M (M - (k + 1)) := pool4_pos d M _
    have hstrict : Fintype.card ((Fin d → Fin k) → Fin 4) *
        (pool4 d M (M - (k + 1)) - 1) < A0.card := by
      have hmul : Fintype.card ((Fin d → Fin k) → Fin 4) * (pool4 d M (M - (k + 1)) - 1) ≤
          4 ^ (M ^ d) * (pool4 d M (M - (k + 1)) - 1) :=
        Nat.mul_le_mul_right _ hcardβ
      have hpow_pos : 1 ≤ 4 ^ (M ^ d) := Nat.one_le_pow _ _ (by norm_num)
      have hlt : 4 ^ (M ^ d) * (pool4 d M (M - (k + 1)) - 1) <
          4 ^ (M ^ d) * pool4 d M (M - (k + 1)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    obtain ⟨g, hg_card⟩ := exists_large_fiber A0 f (pool4 d M (M - (k + 1)) - 1) hstrict
    let A' : Finset (Fin N) := A0.filter fun x => f x = g
    have hA'_card : pool4 d M (M - (k + 1)) ≤ A'.card := by
      change pool4 d M (M - (k + 1)) ≤ (A0.filter fun x => f x = g).card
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
        ∃ F0 : Finset (Fin k),
          F = F0.image Fin.castSucc ∧ F0.card = F.card ∧ F.image v' = F0.image v := by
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

private lemma hasRamsey4_succ {d n m : ℕ} (hm : HasRamsey4 (d + 1) n m) :
    HasRamsey4 (d + 2) (n + 1) (pool4 d (m + 1) (m + 1)) := by
  classical
  intro c
  obtain ⟨v, hv_inj, hseq⟩ := erdos_rado_step_seq4 (d := d) (M := m + 1) c (le_refl _)
  let c' : Finset (Fin m) → Fin 4 :=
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

private lemma hasRamsey4_mono_n {r n₁ n₂ m : ℕ} (h : HasRamsey4 r n₂ m) (hle : n₁ ≤ n₂) :
    HasRamsey4 r n₁ m := by
  intro c
  obtain ⟨S, hScard, col, hmono⟩ := h c
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (hScard ▸ hle)
  exact ⟨S', hS'card, col, fun e he => hmono e (he.trans hS'sub)⟩

theorem bound4 : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2.H2 := by
  refine ⟨30, by norm_num, Filter.eventually_atTop.mpr ⟨1, fun l hl => ?_⟩⟩
  have h1 : HasRamsey4 1 l (4 * l) := hasRamsey4_one hl
  let m₂ : ℕ := pool4 0 (4 * l + 1) (4 * l + 1)
  have h2 : HasRamsey4 2 (l + 1) m₂ := hasRamsey4_succ h1
  have hm₂_le_pow5 : m₂ ≤ 5 ^ (4 * l + 1) := by
    simpa [m₂] using pool4_le 0 (4 * l + 1) (4 * l + 1)
  have hm₂_le : m₂ ≤ 2 ^ (13 * l) := by
    have h54 : (5 ^ 4 : ℕ) ≤ 2 ^ 10 := by norm_num
    have h5 : (5 : ℕ) ≤ 2 ^ 3 := by norm_num
    have h5l : 5 ^ (4 * l) ≤ 2 ^ (10 * l) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left h54 l
    have hpow : 5 ^ (4 * l + 1) ≤ 2 ^ (13 * l) := by
      calc
        5 ^ (4 * l + 1) = 5 ^ (4 * l) * 5 := by rw [pow_succ]
        _ ≤ 2 ^ (10 * l) * 2 ^ 3 := Nat.mul_le_mul h5l h5
        _ = 2 ^ (10 * l + 3) := by rw [← pow_add]
        _ ≤ 2 ^ (13 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm₂_le_pow5.trans hpow
  let M : ℕ := m₂ + 1
  have hM_le : M ≤ 2 ^ (14 * l) := by
    have hpow_pos : 1 ≤ 2 ^ (13 * l) := Nat.one_le_pow _ _ (by norm_num)
    calc
      M = m₂ + 1 := rfl
      _ ≤ 2 ^ (13 * l) + 2 ^ (13 * l) := by omega
      _ = 2 ^ (13 * l + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (14 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let m₃ : ℕ := pool4 1 M M
  have h3_succ : HasRamsey4 3 (l + 2) m₃ := hasRamsey4_succ h2
  have h3 : HasRamsey4 3 l m₃ := hasRamsey4_mono_n h3_succ (by omega)
  have hm₃_le_pow : m₃ ≤ (4 ^ M + 1) ^ M := by
    simpa [m₃] using pool4_le 1 M M
  have hm₃_le_mid : m₃ ≤ 2 ^ (2 * (M + 1) * M) := by
    have h4M : 4 ^ M + 1 ≤ 2 ^ (2 * (M + 1)) := by
      have h4_eq : 4 ^ M = 2 ^ (2 * M) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hpow_pos : 1 ≤ 2 ^ (2 * M) := Nat.one_le_pow _ _ (by norm_num)
      calc
        4 ^ M + 1 = 2 ^ (2 * M) + 1 := by rw [h4_eq]
        _ ≤ 2 ^ (2 * M) + 2 ^ (2 * M) := by omega
        _ = 2 ^ (2 * M + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (2 * (M + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      m₃ ≤ (4 ^ M + 1) ^ M := hm₃_le_pow
      _ ≤ (2 ^ (2 * (M + 1))) ^ M := Nat.pow_le_pow_left h4M M
      _ = 2 ^ (2 * (M + 1) * M) := by rw [← pow_mul]
  have hexp : 2 * (M + 1) * M ≤ 2 ^ (30 * l) := by
    have hpow_pos : 1 ≤ 2 ^ (14 * l) := Nat.one_le_pow _ _ (by norm_num)
    have hM1_le : M + 1 ≤ 2 ^ (14 * l + 1) := by
      calc
        M + 1 ≤ 2 ^ (14 * l) + 2 ^ (14 * l) := by omega
        _ = 2 ^ (14 * l + 1) := by rw [pow_succ]; ring
    calc
      2 * (M + 1) * M ≤ 2 * 2 ^ (14 * l + 1) * 2 ^ (14 * l) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM1_le) hM_le
      _ = 2 ^ (28 * l + 2) := by
        have : 2 * 2 ^ (14 * l + 1) * 2 ^ (14 * l) =
            2 ^ 1 * 2 ^ (14 * l + 1) * 2 ^ (14 * l) := by norm_num
        rw [this, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (30 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm₃_le : m₃ ≤ 2 ^ (2 ^ (30 * l)) :=
    hm₃_le_mid.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  exact OMA.R_Erdos564_erdos_564_R2_H2_R1.ramsey3_mono hm₃_le h3

end OMA.Proof_Erdos564_R2_H2_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2.H2 :=
  OMA.Proof_Erdos564_R2_H2_R1_H2_R2_H2.bound4
