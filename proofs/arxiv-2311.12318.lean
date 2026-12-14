import OMAStatements.S_arxiv_2311_12318
import Mathlib


open Finset OMA.S_arxiv_2311_12318

private theorem q1 (N : ℕ) [NeZero N] :
    Function.Injective (fun a : ZMod N => (a + a, decide (a.val + a.val < N))) := by
  intro a b z3
  have z7 : a + a = b + b := congrArg Prod.fst z3
  have z2 := congrArg Prod.snd z3
  change decide (a.val + a.val < N) = decide (b.val + b.val < N) at z2
  have hv : (a + a).val = (b + b).val := congrArg ZMod.val z7
  apply ZMod.val_injective N
  by_cases ha : a.val + a.val < N
  · have hb : b.val + b.val < N := by simpa [ha, eq_comm] using z2
    rw [ZMod.val_add_of_lt ha, ZMod.val_add_of_lt hb] at hv
    omega
  · have hb : ¬ b.val + b.val < N := by simpa [ha, eq_comm] using z2
    have z13 := ZMod.val_add_val_of_le (a := a) (b := a) (by omega)
    have z14 := ZMod.val_add_val_of_le (a := b) (b := b) (by omega)
    omega

private theorem q2 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hfree : CubeFree (A : Set (ZMod N))) : 3 * A.card ≤ 2 * N := by
  classical
  let B : Finset (ZMod N) := univ \ A
  have hB (a : ZMod N) : a ∈ B ↔ a ∉ A := by simp [B]
  have z11 : B.card + A.card = N := by
    simpa [B, ZMod.card] using card_sdiff_add_card_eq_card (subset_univ A)
  by_contra! hdense
  have hx : ∃ x ∈ A, x + x ∈ A := by
    by_contra! h
    have z4 : A.card ≤ (B ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn _ ?_ (q1 N).injOn
      intro a ha
      exact mem_product.mpr ⟨(hB _).mpr (h a ha), mem_univ _⟩
    rw [card_product, card_univ, Fintype.card_bool] at z4
    omega
  obtain ⟨x, hx, hxx⟩ := hx
  let T (y : ZMod N) := B.image fun b => b - y
  have hT (y : ZMod N) : (T y).card = B.card := by
    apply card_image_of_injective
    intro a b z3
    change a - y = b - y at z3
    exact sub_left_inj.mp z3
  have z0 (y z : ZMod N) (h : y + z ∉ A) : z ∈ T y := by
    apply mem_image.mpr
    refine ⟨y + z, (hB _).mpr h, ?_⟩
    abel
  let C := (B ∪ T x) ∪ T (x + x)
  have hc : C.card < N := by
    have h₁ := card_union_le B (T x)
    have h₂ := card_union_le (B ∪ T x) (T (x + x))
    rw [hT] at h₁
    rw [hT] at h₂
    change C.card ≤ _ at h₂
    omega
  have z6 : ¬ univ ⊆ C := by
    intro h
    have z4 := card_le_card h
    rw [card_univ, ZMod.card] at z4
    omega
  obtain ⟨z, _, hz⟩ := Finset.not_subset.mp z6
  have z10 : z ∈ A := by
    by_contra hn
    exact hz (mem_union_left _ (mem_union_left _ ((hB _).mpr hn)))
  have hxz : x + z ∈ A := by
    by_contra hn
    exact hz (mem_union_left _ (mem_union_right _ (z0 x z hn)))
  have z8 : x + x + z ∈ A := by
    by_contra hn
    exact hz (mem_union_right _ (z0 (x + x) z hn))
  apply hfree x x z
  simp only [cube, Set.insert_subset_iff, Set.singleton_subset_iff, Finset.mem_coe]
  exact ⟨hx, hx, z10, hxx, hxz, hxz, z8⟩

private theorem q3 (N : ℕ) [NeZero N] (hN : 3 ∣ N) :
    ∃ A : Finset (ZMod N),
      (∀ a : ZMod N, a ∈ A ↔ a.val % 3 = 1 ∨ a.val % 3 = 2) ∧
      CubeFree (A : Set (ZMod N)) ∧ 3 * A.card = 2 * N := by
  classical
  have hm : 3 * (N / 3) = N := by
    obtain ⟨k, hk⟩ := hN
    omega
  let f (p : Fin (N / 3) × Fin 2) : ZMod N :=
    ((3 * (p.1 : ℕ) + (p.2 : ℕ) + 1 : ℕ) : ZMod N)
  let A := univ.image f
  have hf (p : Fin (N / 3) × Fin 2) :
      (f p).val = 3 * (p.1 : ℕ) + (p.2 : ℕ) + 1 := by
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have z5 : Function.Injective f := by
    intro p q z9
    apply Prod.ext <;> apply Fin.ext
    all_goals
      have hp := p.2.isLt
      have hq := q.2.isLt
      have he := congrArg ZMod.val z9
      rw [hf, hf] at he
      omega
  have z0 (a : ZMod N) : a ∈ A ↔ a.val % 3 = 1 ∨ a.val % 3 = 2 := by
    constructor
    · intro ha
      obtain ⟨p, _, rfl⟩ := mem_image.mp ha
      rw [hf]
      have hp := p.2.isLt
      omega
    · intro ha
      have z12 := ZMod.val_lt a
      let i : Fin (N / 3) := ⟨a.val / 3, by omega⟩
      let j : Fin 2 := ⟨a.val % 3 - 1, by omega⟩
      refine mem_image.mpr ⟨(i, j), mem_univ _, ZMod.val_injective N ?_⟩
      rw [hf]
      change 3 * (a.val / 3) + (a.val % 3 - 1) + 1 = a.val
      omega
  refine ⟨A, z0, ?_, ?_⟩
  · intro x y z hs
    simp only [cube, Set.insert_subset_iff, Set.singleton_subset_iff, Finset.mem_coe, z0] at hs
    have z1 (a b : ZMod N) :
        (a + b).val % 3 = (a.val % 3 + b.val % 3) % 3 := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hN, Nat.add_mod]
    obtain ⟨hx, hy, hz, hxy, hyz, hxz, hxyz⟩ := hs
    rw [z1 x y] at hxy
    rw [z1 y z] at hyz
    rw [z1 x z] at hxz
    rw [z1 (x + y) z, z1 x y] at hxyz
    omega
  · rw [show A = univ.image f from rfl, card_image_of_injective _ z5, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega


theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12318.main := by
  intro N hN
  exact ⟨q2 N, q3 N⟩