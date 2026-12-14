import OMAReductions.R_mo_287582_R1
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-287582.lean (author @kent234535)
-- The merged proof of the full statement, with one change: its lemma main_proof assumes
-- chi <= 1 - n (instead of deriving it by contradiction) and ends at the injectivity of pi that
-- it proves there (renamed inj_proof); the final theorem of the root is dropped.

namespace OMA.S_mo_287582

section Proof

open Finset

/-! ### Part 1: Schanuel's Lemma for finite free modules -/

private lemma lift_free {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (f₁ : (Fin a → R) →ₗ[R] M) (f₂ : (Fin b → R) →ₗ[R] M)
    (hf₂ : Function.Surjective f₂) :
    ∃ L : (Fin a → R) →ₗ[R] (Fin b → R), f₂.comp L = f₁ := by
  choose u hu using fun i : Fin a => hf₂ (f₁ (Pi.single i 1))
  let L : (Fin a → R) →ₗ[R] (Fin b → R) :=
    { toFun := fun v => ∑ i : Fin a, v i • u i
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨L, LinearMap.ext fun v => ?_⟩
  have hv : v = ∑ i : Fin a, v i • (Pi.single i (1 : R) : Fin a → R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [LinearMap.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hu]

private lemma schanuel {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (f₁ : (Fin a → R) →ₗ[R] M) (f₂ : (Fin b → R) →ₗ[R] M)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × (Fin b → R)) ≃ₗ[R] (LinearMap.ker f₂ × (Fin a → R))) := by
  rcases lift_free f₁ f₂ hf₂ with ⟨L₁, hL₁⟩
  rcases lift_free f₂ f₁ hf₁ with ⟨L₂, hL₂⟩
  have h1 : ∀ x : Fin a → R, f₂ (L₁ x) = f₁ x := LinearMap.congr_fun hL₁
  have h2 : ∀ y : Fin b → R, f₁ (L₂ y) = f₂ y := LinearMap.congr_fun hL₂
  refine ⟨{
    toFun := fun p =>
      (⟨p.2 - L₁ (L₂ p.2 + p.1.1), by
          rw [LinearMap.mem_ker, map_sub, h1, map_add, h2, p.1.2, add_zero, sub_self]⟩,
       L₂ p.2 + p.1.1)
    invFun := fun q =>
      (⟨q.2 - L₂ (L₁ q.2 + q.1.1), by
          rw [LinearMap.mem_ker, map_sub, h2, map_add, h1, q.1.2, add_zero, sub_self]⟩,
       L₁ q.2 + q.1.1)
    map_add' := fun p₁ p₂ => by
      apply Prod.ext
      · apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        abel
      · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        abel
    map_smul' := fun r p => by
      apply Prod.ext
      · apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
          map_add, RingHom.id_apply, smul_sub, smul_add]
      · simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
          RingHom.id_apply, smul_add]
    left_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext
        simp only [add_sub_cancel, add_sub_cancel_left]
      · simp only [add_sub_cancel]
    right_inv := fun q => by
      apply Prod.ext
      · apply Subtype.ext
        simp only [add_sub_cancel, add_sub_cancel_left]
      · simp only [add_sub_cancel]
  }⟩

private def finProdEquiv (R : Type*) [Semiring R] (a b : ℕ) :
    ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) where
  toFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  invFun v := (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨a + j.val, by omega⟩)
  map_add' p q := by funext i; dsimp; split_ifs <;> rfl
  map_smul' r p := by funext i; dsimp; split_ifs <;> rfl
  left_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have h : ¬ (a + j.val < a) := by omega
      simp [h]
  right_inv v := by
    funext i
    dsimp
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega

/-! ### Part 2: Augmentation, Fox derivatives, and minimal-length word lemma -/

private noncomputable def augLin (G : Type*) [Group G] :
    (Fin 1 → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] TrivialZMod G where
  toFun v := augmentation G (v 0)
  map_add' u v := map_add (augmentation G) (u 0) (v 0)
  map_smul' r v := map_mul (augmentation G) r (v 0)

private lemma augmentation_single (G : Type*) [Group G] (g : G) (c : ℤ) :
    augmentation G (MonoidAlgebra.single g c) = c := by
  change (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)) (MonoidAlgebra.single g c) = c
  rw [MonoidAlgebra.lift_single]
  simp

private lemma augLin_surj (G : Type*) [Group G] : Function.Surjective (augLin G) := by
  intro z
  refine ⟨fun _ => MonoidAlgebra.single 1 z, ?_⟩
  exact augmentation_single G 1 z

private noncomputable def delMap {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) :
    (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin 1 → MonoidAlgebra ℤ G) where
  toFun v _ := ∑ i : Fin n, v i * (MonoidAlgebra.single (π (FreeGroup.of i)) 1 - 1)
  map_add' u v := by
    funext _
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext _
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

private noncomputable def foxWord {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) : List (Fin n × Bool) → (Fin n → MonoidAlgebra ℤ G)
  | [] => 0
  | (i, true) :: rest =>
      Pi.single i (1 : MonoidAlgebra ℤ G) +
        MonoidAlgebra.single (π (FreeGroup.of i)) (1 : ℤ) • foxWord π rest
  | (i, false) :: rest =>
      - Pi.single i (MonoidAlgebra.single (π (FreeGroup.of i))⁻¹ (1 : ℤ)) +
        MonoidAlgebra.single (π (FreeGroup.of i))⁻¹ (1 : ℤ) • foxWord π rest

private lemma delMap_foxWord {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (L : List (Fin n × Bool)) :
    delMap π (foxWord π L) 0 = MonoidAlgebra.single (π (FreeGroup.mk L)) 1 - 1 := by
  induction L with
  | nil =>
      have hmk : FreeGroup.mk ([] : List (Fin n × Bool)) = 1 := rfl
      rw [hmk, map_one, ← MonoidAlgebra.one_def, sub_self]
      simp [foxWord, delMap]
  | cons hd tl ih =>
      rcases hd with ⟨i, b⟩
      cases b
      · have hmk : FreeGroup.mk ((i, false) :: tl) = (FreeGroup.of i)⁻¹ * FreeGroup.mk tl := rfl
        rw [hmk, map_mul, map_inv]
        simp only [foxWord, map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul, ih]
        have hdel : delMap π (Pi.single i (MonoidAlgebra.single (π (FreeGroup.of i))⁻¹ 1)) 0 =
            MonoidAlgebra.single (π (FreeGroup.of i))⁻¹ 1 *
              (MonoidAlgebra.single (π (FreeGroup.of i)) 1 - 1) := by
          simp [delMap, Pi.single_apply]
        rw [hdel]
        rw [mul_sub, mul_sub, mul_one, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
        rw [← MonoidAlgebra.one_def]
        abel
      · have hmk : FreeGroup.mk ((i, true) :: tl) = FreeGroup.of i * FreeGroup.mk tl := rfl
        rw [hmk, map_mul]
        simp only [foxWord, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
        have hdel : delMap π (Pi.single i (1 : MonoidAlgebra ℤ G)) 0 =
            MonoidAlgebra.single (π (FreeGroup.of i)) 1 - 1 := by
          simp [delMap, Pi.single_apply]
        rw [hdel, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
        abel

private lemma range_delMap_eq_ker_augLin {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (hπ : Function.Surjective π) :
    LinearMap.range (delMap π) = LinearMap.ker (augLin G) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    change augmentation G (∑ i : Fin n, v i * (MonoidAlgebra.single (π (FreeGroup.of i)) 1 - 1)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, map_sub, augmentation_single, map_one, sub_self, mul_zero]
  · intro hw
    have haug : augmentation G (w 0) = 0 := hw
    have hsum : w 0 = ∑ g ∈ (w 0).coeff.support, MonoidAlgebra.single g ((w 0).coeff g) := by
      simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single (w 0)).symm
    have hcoeff_sum : ∑ g ∈ (w 0).coeff.support, (w 0).coeff g = 0 := by
      have := congrArg (augmentation G) hsum
      rw [haug, map_sum] at this
      simpa [augmentation_single] using this.symm
    have hw_decomp : w 0 =
        ∑ g ∈ (w 0).coeff.support, ((w 0).coeff g : MonoidAlgebra ℤ G) * (MonoidAlgebra.single g 1 - 1) := by
      calc w 0 = ∑ g ∈ (w 0).coeff.support, MonoidAlgebra.single g ((w 0).coeff g) := hsum
        _ = ∑ g ∈ (w 0).coeff.support, MonoidAlgebra.single g ((w 0).coeff g) -
            (∑ g ∈ (w 0).coeff.support, (w 0).coeff g : ℤ) • (1 : MonoidAlgebra ℤ G) := by
          rw [hcoeff_sum, zero_smul, sub_zero]
        _ = ∑ g ∈ (w 0).coeff.support,
              (MonoidAlgebra.single g ((w 0).coeff g) - ((w 0).coeff g : MonoidAlgebra ℤ G)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          simp [zsmul_eq_mul]
        _ = ∑ g ∈ (w 0).coeff.support,
              ((w 0).coeff g : MonoidAlgebra ℤ G) * (MonoidAlgebra.single g 1 - 1) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [mul_sub, mul_one]
          congr 1
          rw [← zsmul_eq_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    choose pre hpre using hπ
    let v : Fin n → MonoidAlgebra ℤ G :=
      ∑ g ∈ (w 0).coeff.support, ((w 0).coeff g : MonoidAlgebra ℤ G) • foxWord π (pre g).toWord
    refine ⟨v, ?_⟩
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delMap_foxWord]
    conv_rhs => rw [hw_decomp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [FreeGroup.mk_toWord, hpre g]

private noncomputable def foxTerm {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (L : List (Fin n × Bool)) (t : Fin L.length) :
    Fin n → MonoidAlgebra ℤ G :=
  match L[t.val] with
  | (i, true) => Pi.single i (MonoidAlgebra.single (π (FreeGroup.mk (L.take t.val))) 1)
  | (i, false) => - Pi.single i (MonoidAlgebra.single (π (FreeGroup.mk (L.take (t.val + 1)))) 1)

private lemma foxWord_eq_sum_foxTerm {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (L : List (Fin n × Bool)) :
    foxWord π L = ∑ t : Fin L.length, foxTerm π L t := by
  induction L with
  | nil =>
      funext i
      simp [foxWord]
  | cons hd tl ih =>
      rcases hd with ⟨i, b⟩
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have htail : ∀ k : Fin tl.length,
          foxTerm π ((i, b) :: tl) k.succ =
            MonoidAlgebra.single (π (FreeGroup.mk [(i, b)])) (1 : ℤ) • foxTerm π tl k := by
        intro k
        simp only [foxTerm, Fin.val_succ, List.getElem_cons_succ]
        cases hlt : tl[k.val] with
        | mk j b' =>
            cases b'
            · have htake : ((i, b) :: tl).take (k.val + 1 + 1) = (i, b) :: tl.take (k.val + 1) := rfl
              have hmk : FreeGroup.mk ((i, b) :: tl.take (k.val + 1)) =
                  FreeGroup.mk [(i, b)] * FreeGroup.mk (tl.take (k.val + 1)) := rfl
              rw [htake, hmk, map_mul]
              funext idx
              by_cases hidx : idx = j
              · subst hidx
                simp [Pi.single_eq_same, MonoidAlgebra.single_mul_single]
              · simp [Pi.single_eq_of_ne hidx]
            · have htake : ((i, b) :: tl).take (k.val + 1) = (i, b) :: tl.take k.val := rfl
              have hmk : FreeGroup.mk ((i, b) :: tl.take k.val) =
                  FreeGroup.mk [(i, b)] * FreeGroup.mk (tl.take k.val) := rfl
              rw [htake, hmk, map_mul]
              funext idx
              by_cases hidx : idx = j
              · subst hidx
                simp [Pi.single_eq_same, MonoidAlgebra.single_mul_single]
              · simp [Pi.single_eq_of_ne hidx]
      simp_rw [htail, ← Finset.smul_sum, ← ih]
      cases b
      · have h0 : foxTerm π ((i, false) :: tl) 0 =
            - Pi.single i (MonoidAlgebra.single (π (FreeGroup.of i))⁻¹ 1) := by
          simp only [foxTerm, Fin.val_zero, List.getElem_cons_zero, zero_add, List.take_succ_cons,
            List.take_zero]
          have hmk : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
          rw [hmk, map_inv]
        have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h0, h1, map_inv]
        rfl
      · have h0 : foxTerm π ((i, true) :: tl) 0 = Pi.single i (1 : MonoidAlgebra ℤ G) := by
          simp only [foxTerm, Fin.val_zero, List.getElem_cons_zero, List.take_zero]
          have hmk : FreeGroup.mk ([] : List (Fin n × Bool)) = 1 := rfl
          rw [hmk, map_one, ← MonoidAlgebra.one_def]
        have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h0, h1]
        rfl

private lemma foxWord_ne_zero_of_minimal {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (L : List (Fin n × Bool))
    (hne : L ≠ []) (hred : FreeGroup.IsReduced L) (hker : π (FreeGroup.mk L) = 1)
    (hmin : ∀ L' : List (Fin n × Bool), L' ≠ [] → FreeGroup.IsReduced L' →
      L'.length < L.length → π (FreeGroup.mk L') ≠ 1) :
    foxWord π L ≠ 0 := by
  classical
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have h0_lt : 0 < L.length := hlen
  cases hhead : L[0]'h0_lt with
  | mk i₀ b₀ =>
      cases b₀
      · -- Case L[0] = (i₀, false)
        set g₀ : G := (π (FreeGroup.of i₀))⁻¹
        intro hzero
        have heval : (foxWord π L i₀).coeff g₀ = 0 := by rw [hzero]; simp
        rw [foxWord_eq_sum_foxTerm] at heval
        simp only [Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum] at heval
        have hterm0 : (foxTerm π L ⟨0, hlen⟩ i₀).coeff g₀ = -1 := by
          simp only [foxTerm, hhead, zero_add]
          have htake : L.take 1 = [(i₀, false)] := by
            cases L with
            | nil => exact (hne rfl).elim
            | cons x xs =>
                simp only [List.getElem_cons_zero] at hhead
                subst hhead
                rfl
          rw [htake]
          have hmk : π (FreeGroup.mk [(i₀, false)]) = g₀ := map_inv π (FreeGroup.of i₀)
          rw [hmk]
          simp [Pi.single_eq_same, MonoidAlgebra.coeff_single]
        have hle : ∀ t : Fin L.length, (foxTerm π L t i₀).coeff g₀ ≤ 0 := by
          intro t
          by_cases ht0 : t.val = 0
          · have : t = ⟨0, hlen⟩ := Fin.ext ht0
            rw [this, hterm0]; omega
          · simp only [foxTerm]
            cases hlt : L[t.val] with
            | mk j b' =>
                cases b'
                · by_cases hji : i₀ = j
                  · subst hji
                    simp only [Pi.neg_apply, Pi.single_eq_same, MonoidAlgebra.coeff_neg,
                      Finsupp.coe_neg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
                    split_ifs <;> omega
                  · simp [Pi.single_eq_of_ne hji]
                · by_cases hji : i₀ = j
                  · subst hji
                    simp only [Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply]
                    split_ifs with hg
                    · exfalso
                      have hne1 : t.val ≠ 1 := by
                        intro ht1
                        cases L with
                        | nil => exact (hne rfl).elim
                        | cons a rest =>
                            cases rest with
                            | nil =>
                                have hlt_len := t.isLt
                                simp only [List.length_singleton] at hlt_len
                                omega
                            | cons b rest' =>
                                simp only [List.getElem_cons_zero] at hhead
                                subst hhead
                                simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero] at hlt
                                subst hlt
                                rw [FreeGroup.IsReduced] at hred
                                simp at hred
                      have ht2 : 2 ≤ t.val := by omega
                      let L' : List (Fin n × Bool) := (L.take t.val).tail
                      have htake_eq : L.take t.val = (i₀, false) :: L' := by
                        cases L with
                        | nil => exact (hne rfl).elim
                        | cons a rest =>
                            simp only [List.getElem_cons_zero] at hhead
                            subst hhead
                            have htpos : 0 < t.val := by omega
                            cases htv : t.val with
                            | zero => omega
                            | succ m =>
                                simp [L', htv]
                      have hL'_ne : L' ≠ [] := by
                        intro hnil
                        have hlen_take : (L.take t.val).length = t.val :=
                          List.length_take_of_le (le_of_lt t.isLt)
                        rw [htake_eq, hnil] at hlen_take
                        simp at hlen_take
                        omega
                      have hL'_red : FreeGroup.IsReduced L' := (hred.take t.val).tail
                      have hL'_len : L'.length < L.length := by
                        have hlen_take : (L.take t.val).length = t.val :=
                          List.length_take_of_le (le_of_lt t.isLt)
                        rw [htake_eq] at hlen_take
                        simp at hlen_take
                        omega
                      have hL'_ker : π (FreeGroup.mk L') = 1 := by
                        have hmk : FreeGroup.mk (L.take t.val) =
                            (FreeGroup.of i₀)⁻¹ * FreeGroup.mk L' := by
                          rw [htake_eq]; rfl
                        rw [hmk, map_mul, map_inv] at hg
                        exact mul_left_cancel (hg.trans (mul_one g₀).symm)
                      exact hmin L' hL'_ne hL'_red hL'_len hL'_ker
                    · omega
                  · simp [Pi.single_eq_of_ne hji]
        have hsum_neg : ∑ t : Fin L.length, (foxTerm π L t i₀).coeff g₀ < 0 := by
          have hlt0 : (foxTerm π L ⟨0, hlen⟩ i₀).coeff g₀ < 0 := by rw [hterm0]; omega
          calc ∑ t : Fin L.length, (foxTerm π L t i₀).coeff g₀
              < ∑ _t : Fin L.length, (0 : ℤ) :=
                Finset.sum_lt_sum (fun t _ => hle t) ⟨⟨0, hlen⟩, Finset.mem_univ _, hlt0⟩
            _ = 0 := by simp
        omega
      · -- Case L[0] = (i₀, true)
        intro hzero
        have heval : (foxWord π L i₀).coeff 1 = 0 := by rw [hzero]; simp
        rw [foxWord_eq_sum_foxTerm] at heval
        simp only [Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum] at heval
        have hterm0 : (foxTerm π L ⟨0, hlen⟩ i₀).coeff 1 = 1 := by
          simp only [foxTerm, hhead, List.take_zero]
          have hmk : π (FreeGroup.mk ([] : List (Fin n × Bool))) = 1 := map_one π
          rw [hmk]
          simp [Pi.single_eq_same, MonoidAlgebra.coeff_single]
        have hge : ∀ t : Fin L.length, 0 ≤ (foxTerm π L t i₀).coeff 1 := by
          intro t
          by_cases ht0 : t.val = 0
          · have : t = ⟨0, hlen⟩ := Fin.ext ht0
            rw [this, hterm0]; omega
          · simp only [foxTerm]
            cases hlt : L[t.val] with
            | mk j b' =>
                cases b'
                · by_cases hji : i₀ = j
                  · subst hji
                    simp only [Pi.neg_apply, Pi.single_eq_same, MonoidAlgebra.coeff_neg,
                      Finsupp.coe_neg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
                    split_ifs with hg
                    · exfalso
                      by_cases hlast : t.val + 1 < L.length
                      · let L' := L.take (t.val + 1)
                        have hL'_ne : L' ≠ [] := by
                          intro hnil
                          have := congrArg List.length hnil
                          rw [List.length_take_of_le (le_of_lt hlast)] at this
                          simp at this
                        have hL'_red : FreeGroup.IsReduced L' := hred.take (t.val + 1)
                        have hL'_len : L'.length < L.length := by
                          rw [List.length_take_of_le (le_of_lt hlast)]; exact hlast
                        exact hmin L' hL'_ne hL'_red hL'_len hg
                      · have ht_end : t.val + 1 = L.length := by omega
                        have hlen_ge3 : 3 ≤ L.length := by
                          have hne1 : L.length ≠ 1 := by omega
                          have hne2 : L.length ≠ 2 := by
                            intro h2
                            cases L with
                            | nil => simp at h2
                            | cons a rest =>
                                cases rest with
                                | nil => simp at h2
                                | cons b rest' =>
                                    cases rest' with
                                    | nil =>
                                        simp only [List.getElem_cons_zero] at hhead
                                        subst hhead
                                        have ht1 : t.val = 1 := by omega
                                        simp only [ht1, List.getElem_cons_succ,
                                          List.getElem_cons_zero] at hlt
                                        subst hlt
                                        rw [FreeGroup.IsReduced] at hred
                                        simp at hred
                                    | cons _ _ => simp at h2
                          omega
                        let L' := L.tail.dropLast
                        have hL_eq : L = (i₀, true) :: (L' ++ [(i₀, false)]) := by
                          cases L with
                          | nil => exact (hne rfl).elim
                          | cons a rest =>
                              simp only [List.getElem_cons_zero] at hhead
                              subst hhead
                              have hrest_ne : rest ≠ [] := by
                                intro hnil; subst hnil; simp at hlen_ge3
                              have hlast_eq : rest.getLast hrest_ne = (i₀, false) := by
                                rw [List.getLast_eq_getElem]
                                have hidx : t.val = rest.length := by
                                  simp at ht_end; omega
                                have hlt' : rest[rest.length - 1]'(by
                                    exact Nat.sub_lt (List.length_pos_of_ne_nil hrest_ne) Nat.zero_lt_one) =
                                    ((i₀, true) :: rest)[t.val] := by
                                  have h1 : t.val = (rest.length - 1) + 1 := by omega
                                  simp only [h1, List.getElem_cons_succ]
                                rw [hlt', hlt]
                              have hdrop : rest.dropLast ++ [rest.getLast hrest_ne] = rest :=
                                List.dropLast_append_getLast hrest_ne
                              rw [hlast_eq] at hdrop
                              simp [L', hdrop]
                        have hL'_ne : L' ≠ [] := by
                          intro hnil
                          have := congrArg List.length hL_eq
                          rw [hnil] at this
                          simp at this
                          omega
                        have hL'_red : FreeGroup.IsReduced L' := hred.tail.dropLast
                        have hL'_len : L'.length < L.length := by
                          have := congrArg List.length hL_eq
                          simp at this
                          omega
                        have hL'_ker : π (FreeGroup.mk L') = 1 := by
                          have hmk : FreeGroup.mk L =
                              FreeGroup.of i₀ * FreeGroup.mk L' * (FreeGroup.of i₀)⁻¹ := by
                            rw [hL_eq]
                            have h1 : FreeGroup.mk ((i₀, true) :: (L' ++ [(i₀, false)])) =
                                FreeGroup.of i₀ * FreeGroup.mk (L' ++ [(i₀, false)]) := rfl
                            have h2 : FreeGroup.mk (L' ++ [(i₀, false)]) =
                                FreeGroup.mk L' * (FreeGroup.of i₀)⁻¹ := by
                              rw [← FreeGroup.mul_mk]; rfl
                            rw [h1, h2, mul_assoc]
                          rw [hmk, map_mul, map_mul, map_inv] at hker
                          have h1 : π (FreeGroup.of i₀) * π (FreeGroup.mk L') =
                              π (FreeGroup.of i₀) := eq_of_mul_inv_eq_one hker
                          exact mul_left_cancel (h1.trans (mul_one _).symm)
                        exact hmin L' hL'_ne hL'_red hL'_len hL'_ker
                    · omega
                  · simp [Pi.single_eq_of_ne hji]
                · by_cases hji : i₀ = j
                  · subst hji
                    simp only [Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply]
                    split_ifs <;> omega
                  · simp [Pi.single_eq_of_ne hji]
        have hsum_pos : 0 < ∑ t : Fin L.length, (foxTerm π L t i₀).coeff 1 := by
          have hgt0 : 0 < (foxTerm π L ⟨0, hlen⟩ i₀).coeff 1 := by rw [hterm0]; omega
          calc (0 : ℤ) = ∑ _t : Fin L.length, (0 : ℤ) := by simp
            _ < ∑ t : Fin L.length, (foxTerm π L t i₀).coeff 1 :=
              Finset.sum_lt_sum (fun t _ => hge t) ⟨⟨0, hlen⟩, Finset.mem_univ _, hgt0⟩
        omega

private lemma ker_delMap_eq_bot_imp_inj {G : Type*} [Group G] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (hker : LinearMap.ker (delMap π) = ⊥) :
    Function.Injective π := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  have hex : ∃ k : ℕ, ∃ L : List (Fin n × Bool),
      L.length = k ∧ L ≠ [] ∧ FreeGroup.IsReduced L ∧ π (FreeGroup.mk L) = 1 := by
    refine ⟨w.toWord.length, w.toWord, rfl, ?_, FreeGroup.isReduced_toWord, ?_⟩
    · intro hnil; exact hw1 (FreeGroup.toWord_eq_nil_iff.mp hnil)
    · rw [FreeGroup.mk_toWord]; exact hw
  classical
  let k₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨L, hLlen, hLne, hLred, hLker⟩
  have hmin : ∀ L' : List (Fin n × Bool), L' ≠ [] → FreeGroup.IsReduced L' →
      L'.length < L.length → π (FreeGroup.mk L') ≠ 1 := by
    intro L' hne' hred' hlt' hker'
    have hlt_k₀ : L'.length < k₀ := by omega
    exact Nat.find_min hex hlt_k₀ ⟨L', rfl, hne', hred', hker'⟩
  have hne0 : foxWord π L ≠ 0 := foxWord_ne_zero_of_minimal π L hLne hLred hLker hmin
  have hmem : foxWord π L ∈ LinearMap.ker (delMap π) := by
    rw [LinearMap.mem_ker]
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [delMap_foxWord, hLker, MonoidAlgebra.one_def, sub_self]
    rfl
  rw [hker] at hmem
  exact hne0 ((Submodule.mem_bot (MonoidAlgebra ℤ G)).mp hmem)

/-! ### Part 3: Kaplansky's Direct Finiteness for `ℤ[G]` via `ℓ²(G)` -/

private abbrev L2Space (G : Type*) (p : ℕ) : Type _ :=
  lp (fun _ : Fin p × G => ℝ) 2

private noncomputable def basisVec {G : Type*} [DecidableEq G] {p : ℕ} (i : Fin p) (g : G) :
    L2Space G p :=
  lp.single 2 (i, g) (1 : ℝ)

private lemma inner_basisVec {G : Type*} [DecidableEq G] {p : ℕ} (x : L2Space G p) (i : Fin p)
    (g : G) :
    @inner ℝ (L2Space G p) _ x (basisVec i g) = x (i, g) := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single (i, g)]
  · simp [basisVec]
  · intro q hq
    simp [basisVec, Pi.single_eq_of_ne hq]

private noncomputable def rightShift {G : Type*} [Group G] {p : ℕ} (t : G) :
    L2Space G p →L[ℝ] L2Space G p := by
  let e : (Fin p × G) ≃ (Fin p × G) :=
    { toFun := fun q => (q.1, q.2 * t)
      invFun := fun q => (q.1, q.2 * t⁻¹)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hmem : ∀ x : L2Space G p, Memℓp (fun q : Fin p × G => x (e q)) 2 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact (Equiv.summable_iff e).mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2)
  let f : L2Space G p →ₗ[ℝ] L2Space G p :=
    { toFun := fun x => ⟨fun q => x (e q), hmem x⟩
      map_add' := fun x y => by ext q; rfl
      map_smul' := fun c x => by ext q; rfl }
  refine f.mkContinuous 1 fun x => ?_
  rw [one_mul]
  have hnorm : ‖f x‖ = ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact Equiv.tsum_eq e (fun q => ‖x q‖ ^ (2 : ENNReal).toReal)
  exact le_of_eq hnorm

private lemma rightShift_apply {G : Type*} [Group G] {p : ℕ} (t : G)
    (x : L2Space G p) (i : Fin p) (h : G) :
    rightShift t x (i, h) = x (i, h * t) := rfl

private lemma rightShift_inner {G : Type*} [Group G] {p : ℕ} (t : G)
    (x y : L2Space G p) :
    @inner ℝ (L2Space G p) _ (rightShift t x) (rightShift t y) =
      @inner ℝ (L2Space G p) _ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let e : (Fin p × G) ≃ (Fin p × G) :=
    { toFun := fun q => (q.1, q.2 * t)
      invFun := fun q => (q.1, q.2 * t⁻¹)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact Equiv.tsum_eq e (fun q => @inner ℝ ℝ _ (x q) (y q))

private lemma rightShift_basisVec {G : Type*} [Group G] [DecidableEq G] {p : ℕ} (t : G)
    (i : Fin p) (g : G) :
    rightShift t (basisVec i g) = basisVec i (g * t⁻¹) := by
  ext ⟨i', h⟩
  rw [rightShift_apply]
  simp only [basisVec, lp.single_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hh : h = g * t⁻¹
    · subst hh; simp
    · have hne : h * t ≠ g := fun heq => hh (eq_mul_inv_of_mul_eq heq)
      simp [hh, hne]
  · simp [hi]

private lemma rightShift_mul {G : Type*} [Group G] {p : ℕ} (t₁ t₂ : G) (x : L2Space G p) :
    rightShift t₁ (rightShift t₂ x) = rightShift (t₁ * t₂) x := by
  ext ⟨i, h⟩
  simp [rightShift_apply, mul_assoc]

private lemma rightShift_one {G : Type*} [Group G] {p : ℕ} (x : L2Space G p) :
    rightShift (1 : G) x = x := by
  ext ⟨i, h⟩
  simp [rightShift_apply]

private noncomputable def elemOp {G : Type*} [Group G] {p : ℕ}
    (i j : Fin p) (g : G) : L2Space G p →L[ℝ] L2Space G p := by
  let emb : (Fin p × G) → (Fin p × G) := fun q => (j, g⁻¹ * q.2)
  have hmem : ∀ x : L2Space G p,
      Memℓp (fun q : Fin p × G => if q.1 = i then x (j, g⁻¹ * q.2) else 0) 2 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
    let e : (Fin p × G) ≃ (Fin p × G) :=
      { toFun := fun q => (Equiv.swap i j q.1, g⁻¹ * q.2)
        invFun := fun q => (Equiv.swap i j q.1, g * q.2)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    have hsum_e : Summable (fun q : Fin p × G => ‖x (e q)‖ ^ (2 : ENNReal).toReal) :=
      (Equiv.summable_iff e).mpr hx
    refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_) hsum_e
    by_cases hq : q.1 = i
    · subst hq
      simp [e]
    · simp [hq]; positivity
  let f : L2Space G p →ₗ[ℝ] L2Space G p :=
    { toFun := fun x => ⟨fun q => if q.1 = i then x (j, g⁻¹ * q.2) else 0, hmem x⟩
      map_add' := fun x y => by
        ext q
        change (if q.1 = i then (x + y) (j, g⁻¹ * q.2) else 0) =
          (if q.1 = i then x (j, g⁻¹ * q.2) else 0) + (if q.1 = i then y (j, g⁻¹ * q.2) else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext q
        change (if q.1 = i then (c • x) (j, g⁻¹ * q.2) else 0) =
          c * (if q.1 = i then x (j, g⁻¹ * q.2) else 0)
        split_ifs <;> simp }
  refine f.mkContinuous 1 fun x => ?_
  rw [one_mul]
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hle_tsum :
      (∑' q : Fin p × G, ‖f x q‖ ^ (2 : ENNReal).toReal) ≤
        ∑' q : Fin p × G, ‖x q‖ ^ (2 : ENNReal).toReal := by
    let e : (Fin p × G) ≃ (Fin p × G) :=
      { toFun := fun q => (Equiv.swap i j q.1, g⁻¹ * q.2)
        invFun := fun q => (Equiv.swap i j q.1, g * q.2)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    rw [← Equiv.tsum_eq e (fun q => ‖x q‖ ^ (2 : ENNReal).toReal)]
    have h1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (f x).2
    have h2 : Summable (fun q : Fin p × G => ‖x (e q)‖ ^ (2 : ENNReal).toReal) :=
      (Equiv.summable_iff e).mpr
        ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2)
    refine Summable.tsum_le_tsum (fun q => ?_) h1 h2
    dsimp [f, e]
    by_cases hq : q.1 = i
    · subst hq; simp
    · simp [hq]; positivity
  exact Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hle_tsum (by positivity)

private lemma elemOp_apply {G : Type*} [Group G] {p : ℕ}
    (i j : Fin p) (g : G) (x : L2Space G p) (i' : Fin p) (h : G) :
    elemOp i j g x (i', h) = if i' = i then x (j, g⁻¹ * h) else 0 := rfl

private lemma elemOp_basisVec {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (i j k : Fin p) (g h : G) :
    elemOp i j g (basisVec k h) = if k = j then basisVec i (g * h) else 0 := by
  ext ⟨i', t⟩
  rw [elemOp_apply]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, basisVec, lp.single_apply]
    by_cases hi : i' = i
    · subst hi
      by_cases ht : t = g * h
      · subst ht; simp
      · have hne : g⁻¹ * t ≠ h := fun heq => ht (by rw [← heq, mul_inv_cancel_left])
        simp [ht, hne]
    · simp [hi]
  · simp only [hkj, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hi
    · simp [basisVec, lp.single_apply, Ne.symm hkj]
    · rfl

private noncomputable def matOp {G : Type*} [Group G] {p : ℕ}
    (M : Fin p → Fin p → MonoidAlgebra ℝ G) : L2Space G p →L[ℝ] L2Space G p :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ g ∈ (M i j).coeff.support, ((M i j).coeff g) • elemOp i j g

private lemma matOp_apply {G : Type*} [Group G] {p : ℕ}
    (M : Fin p → Fin p → MonoidAlgebra ℝ G) (x : L2Space G p) (i : Fin p) (h : G) :
    matOp M x (i, h) =
      ∑ j : Fin p, ∑ g ∈ (M i j).coeff.support, (M i j).coeff g * x (j, g⁻¹ * h) := by
  simp only [matOp, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, lp.coeFn_sum, lp.coeFn_smul, smul_eq_mul, elemOp_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun g _ => ?_
    simp [Ne.symm hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma matOp_comm_rightShift {G : Type*} [Group G] {p : ℕ}
    (M : Fin p → Fin p → MonoidAlgebra ℝ G) (t : G) (x : L2Space G p) :
    matOp M (rightShift t x) = rightShift t (matOp M x) := by
  ext ⟨i, h⟩
  simp only [matOp_apply, rightShift_apply, mul_assoc]

private lemma matOp_basisVec {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (M : Fin p → Fin p → MonoidAlgebra ℝ G) (j : Fin p) (h : G) :
    matOp M (basisVec j h) =
      ∑ i : Fin p, ∑ g ∈ (M i j).coeff.support, ((M i j).coeff g) • basisVec i (g * h) := by
  ext ⟨i, t⟩
  rw [matOp_apply]
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisVec, lp.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hgt : t = g * h
      · subst hgt; simp
      · have hne : g⁻¹ * t ≠ h := fun heq => hgt (by rw [← heq, mul_inv_cancel_left])
        simp [hgt, hne]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun g _ => ?_
      simp [Ne.symm hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun g _ => ?_
    simp [hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private noncomputable def matMul {R G : Type*} [Semiring R] [Group G] {p : ℕ}
    (M₁ M₂ : Fin p → Fin p → MonoidAlgebra R G) : Fin p → Fin p → MonoidAlgebra R G :=
  fun i k => ∑ j : Fin p, M₁ i j * M₂ j k

private noncomputable def matOne {R G : Type*} [Semiring R] [Group G] {p : ℕ} :
    Fin p → Fin p → MonoidAlgebra R G :=
  fun i j => if i = j then 1 else 0

private lemma matOp_one {G : Type*} [Group G] {p : ℕ} :
    matOp (matOne (R := ℝ) (G := G) (p := p)) = ContinuousLinearMap.id ℝ (L2Space G p) := by
  ext x ⟨i, h⟩
  rw [matOp_apply]
  simp only [ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp [matOne, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  · intro j _ hj
    simp [matOne, Ne.symm hj, MonoidAlgebra.coeff_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma matOp_mul {G : Type*} [Group G] {p : ℕ}
    (M₁ M₂ : Fin p → Fin p → MonoidAlgebra ℝ G) :
    matOp (matMul M₁ M₂) = (matOp M₁).comp (matOp M₂) := by
  ext x ⟨i, h⟩
  rw [matOp_apply, ContinuousLinearMap.comp_apply, matOp_apply]
  have hrhs : ∑ j : Fin p, ∑ g₁ ∈ (M₁ i j).coeff.support,
      (M₁ i j).coeff g₁ * (matOp M₂ x) (j, g₁⁻¹ * h) =
      ∑ k : Fin p, ∑ j : Fin p,
        ∑ g₁ ∈ (M₁ i j).coeff.support, ∑ g₂ ∈ (M₂ j k).coeff.support,
          ((M₁ i j).coeff g₁ * (M₂ j k).coeff g₂) * x (k, (g₁ * g₂)⁻¹ * h) := by
    simp_rw [matOp_apply, Finset.mul_sum]
    have hswap : ∀ j : Fin p,
        ∑ g₁ ∈ (M₁ i j).coeff.support, ∑ k : Fin p, ∑ g₂ ∈ (M₂ j k).coeff.support,
          (M₁ i j).coeff g₁ * ((M₂ j k).coeff g₂ * x (k, g₂⁻¹ * (g₁⁻¹ * h))) =
        ∑ k : Fin p, ∑ g₁ ∈ (M₁ i j).coeff.support, ∑ g₂ ∈ (M₂ j k).coeff.support,
          ((M₁ i j).coeff g₁ * (M₂ j k).coeff g₂) * x (k, (g₁ * g₂)⁻¹ * h) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g₁ _ =>
        Finset.sum_congr rfl fun g₂ _ => ?_
      rw [mul_assoc, mul_inv_rev, mul_assoc]
    simp_rw [hswap]
    rw [Finset.sum_comm]
  have hlhs : ∑ k : Fin p, ∑ g ∈ (matMul M₁ M₂ i k).coeff.support,
      (matMul M₁ M₂ i k).coeff g * x (k, g⁻¹ * h) =
      ∑ k : Fin p, ∑ j : Fin p,
        ∑ g₁ ∈ (M₁ i j).coeff.support, ∑ g₂ ∈ (M₂ j k).coeff.support,
          ((M₁ i j).coeff g₁ * (M₂ j k).coeff g₂) * x (k, (g₁ * g₂)⁻¹ * h) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    let F : G → ℝ → ℝ := fun g c => c * x (k, g⁻¹ * h)
    have hF0 : ∀ g, F g 0 = 0 := fun g => zero_mul _
    have hFadd : ∀ g c₁ c₂, F g (c₁ + c₂) = F g c₁ + F g c₂ := fun g c₁ c₂ => add_mul _ _ _
    have hdef : (matMul M₁ M₂ i k).coeff = ∑ j : Fin p, (M₁ i j * M₂ j k).coeff := by
      simp [matMul, MonoidAlgebra.coeff_sum]
    have hfinset : ∀ (s : Finset (Fin p)) (u : Fin p → G →₀ ℝ),
        (∑ j ∈ s, u j).sum F = ∑ j ∈ s, (u j).sum F := by
      intro s u
      induction s using Finset.cons_induction with
      | empty => simp [Finsupp.sum_zero_index]
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Finsupp.sum_add_index' hF0 hFadd, ih]
    change (matMul M₁ M₂ i k).coeff.sum F = _
    rw [hdef, hfinset]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul_coeff : (M₁ i j * M₂ j k).coeff =
        (M₁ i j).coeff.sum fun g₁ c₁ => (M₂ j k).coeff.sum fun g₂ c₂ =>
          Finsupp.single (g₁ * g₂) (c₁ * c₂) := by
      rw [MonoidAlgebra.mul_def]
      simp [Finsupp.sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    rw [hmul_coeff, Finsupp.sum_sum_index hF0 hFadd]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    dsimp only
    rw [Finsupp.sum_sum_index hF0 hFadd]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    dsimp only
    rw [Finsupp.sum_single_index (hF0 _)]
  rw [hlhs, hrhs]

private lemma matOp_sub {G : Type*} [Group G] {p : ℕ}
    (M₁ M₂ : Fin p → Fin p → MonoidAlgebra ℝ G) :
    matOp (fun i j => M₁ i j - M₂ i j) = matOp M₁ - matOp M₂ := by
  ext x ⟨i, h⟩
  simp only [matOp_apply, sub_apply, lp.coeFn_sub, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ g ∈ (M₁ i j - M₂ i j).coeff.support, (M₁ i j - M₂ i j).coeff g * x (j, g⁻¹ * h) =
      (M₁ i j - M₂ i j).coeff.sum (fun g c => c * x (j, g⁻¹ * h)) := rfl
  have h2 : ∑ g ∈ (M₁ i j).coeff.support, (M₁ i j).coeff g * x (j, g⁻¹ * h) =
      (M₁ i j).coeff.sum (fun g c => c * x (j, g⁻¹ * h)) := rfl
  have h3 : ∑ g ∈ (M₂ i j).coeff.support, (M₂ i j).coeff g * x (j, g⁻¹ * h) =
      (M₂ i j).coeff.sum (fun g c => c * x (j, g⁻¹ * h)) := rfl
  rw [h1, h2, h3, MonoidAlgebra.coeff_sub, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]

private noncomputable def trOp {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (B : L2Space G p →L[ℝ] L2Space G p) : ℝ :=
  ∑ i : Fin p, @inner ℝ (L2Space G p) _ (B (basisVec i 1)) (basisVec i 1)

private lemma trOp_sub {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (B₁ B₂ : L2Space G p →L[ℝ] L2Space G p) :
    trOp (B₁ - B₂) = trOp B₁ - trOp B₂ := by
  simp [trOp, inner_sub_left, Finset.sum_sub_distrib]

private lemma trOp_matOp_comm {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (M : Fin p → Fin p → MonoidAlgebra ℝ G)
    (B : L2Space G p →L[ℝ] L2Space G p)
    (hB : ∀ (t : G) (x : L2Space G p), B (rightShift t x) = rightShift t (B x)) :
    trOp ((matOp M).comp B) = trOp (B.comp (matOp M)) := by
  simp only [trOp, ContinuousLinearMap.comp_apply, inner_basisVec]
  have hlhs : ∑ i : Fin p, matOp M (B (basisVec i 1)) (i, 1) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ g ∈ (M i j).coeff.support,
        (M i j).coeff g * (B (basisVec i 1)) (j, g⁻¹) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matOp_apply]
    simp
  have hrhs : ∑ j : Fin p, B (matOp M (basisVec j 1)) (j, 1) =
      ∑ j : Fin p, ∑ i : Fin p, ∑ g ∈ (M i j).coeff.support,
        (M i j).coeff g * (B (basisVec i g)) (j, 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matOp_basisVec, map_sum, lp.coeFn_sum]
    change (∑ i : Fin p, (B (∑ g ∈ (M i j).coeff.support,
      (M i j).coeff g • basisVec i (g * 1)) : Fin p × G → ℝ)) (j, 1) = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, lp.coeFn_sum]
    change (∑ g ∈ (M i j).coeff.support, (B ((M i j).coeff g • basisVec i (g * 1)) : Fin p × G → ℝ)) (j, 1) = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun g _ => ?_
  congr 1
  have hshift : basisVec j g = rightShift g⁻¹ (basisVec j 1) := by
    rw [rightShift_basisVec]; simp
  rw [hshift, hB, rightShift_apply, one_mul]

private lemma kaplansky_direct_finite_real {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (Mf Ms : Fin p → Fin p → MonoidAlgebra ℝ G)
    (hMsMf : matMul Ms Mf = matOne) :
    matMul Mf Ms = matOne := by
  let Q : Fin p → Fin p → MonoidAlgebra ℝ G := fun i j => matOne i j - matMul Mf Ms i j
  let T : L2Space G p →L[ℝ] L2Space G p := matOp Q
  have hT_eq : T = ContinuousLinearMap.id ℝ (L2Space G p) - (matOp Mf).comp (matOp Ms) := by
    simp only [T, Q, matOp_sub, matOp_one, matOp_mul]
  have hMsMf_op : (matOp Ms).comp (matOp Mf) = ContinuousLinearMap.id ℝ (L2Space G p) := by
    rw [← matOp_mul, hMsMf, matOp_one]
  have hT_idem : IsIdempotentElem T := by
    change T.comp T = T
    rw [hT_eq]
    ext x
    have h1 : (matOp Ms) ((matOp Mf) ((matOp Ms) x)) = (matOp Ms) x := by
      have := DFunLike.congr_fun hMsMf_op ((matOp Ms) x)
      simpa using this
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, h1, sub_self, sub_zero]
  have hT_tr : trOp T = 0 := by
    rw [hT_eq, trOp_sub, trOp_matOp_comm Mf (matOp Ms) (matOp_comm_rightShift Ms),
      hMsMf_op, sub_self]
  have : T.range.HasOrthogonalProjection :=
    ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hT_idem
  let E : L2Space G p →L[ℝ] L2Space G p := T.range.starProjection
  have hE_comm : ∀ (t : G) (x : L2Space G p), E (rightShift t x) = rightShift t (E x) := by
    intro t x
    have hdecomp : x = E x + (x - E x) := (add_sub_cancel _ _).symm
    have hEx_mem : E x ∈ T.range := T.range.starProjection_apply_mem x
    have hEx_orth : x - E x ∈ T.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hshift_mem : rightShift t (E x) ∈ T.range := by
      rcases hEx_mem with ⟨y, hy⟩
      refine ⟨rightShift t y, ?_⟩
      change T (rightShift t y) = rightShift t (E x)
      change T y = E x at hy
      rw [matOp_comm_rightShift, hy]
    have hshift_orth : rightShift t (x - E x) ∈ T.rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : rightShift t⁻¹ u ∈ T.range := by
        rcases hu with ⟨y, hy⟩
        refine ⟨rightShift t⁻¹ y, ?_⟩
        change T (rightShift t⁻¹ y) = rightShift t⁻¹ u
        change T y = u at hy
        rw [matOp_comm_rightShift, hy]
      have h0 : @inner ℝ (L2Space G p) _ (rightShift t⁻¹ u) (x - E x) = 0 :=
        (Submodule.mem_orthogonal _ _).mp hEx_orth _ hu'
      have h1 : @inner ℝ (L2Space G p) _ u (rightShift t (x - E x)) =
          @inner ℝ (L2Space G p) _ (rightShift t⁻¹ u) (x - E x) := by
        rw [← rightShift_inner t (rightShift t⁻¹ u) (x - E x), rightShift_mul, mul_inv_cancel,
          rightShift_one]
      rw [h1, h0]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add]
    have hE1 : E (rightShift t (E x)) = rightShift t (E x) :=
      Submodule.starProjection_eq_self_iff.mpr hshift_mem
    have hE2 : E (rightShift t (x - E x)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hshift_orth
    rw [hE1, hE2, add_zero]
  have hTE : T.comp E = E := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    rcases T.range.starProjection_apply_mem x with ⟨y, hy⟩
    change T y = E x at hy
    rw [← hy]
    exact DFunLike.congr_fun hT_idem.eq y
  have hET : E.comp T = T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hE_tr : trOp E = 0 := by
    calc trOp E = trOp (T.comp E) := by rw [hTE]
      _ = trOp (E.comp T) := trOp_matOp_comm Q E hE_comm
      _ = trOp T := by rw [hET]
      _ = 0 := hT_tr
  have hnorm_sum : ∑ i : Fin p, ‖E (basisVec i 1)‖ ^ 2 = 0 := by
    have hterm : ∀ i : Fin p,
        ‖E (basisVec i 1)‖ ^ 2 = @inner ℝ (L2Space G p) _ (E (basisVec i 1)) (basisVec i 1) := by
      intro i
      rw [← real_inner_self_eq_norm_sq]
      have horth : @inner ℝ (L2Space G p) _ (E (basisVec i 1)) (basisVec i 1 - E (basisVec i 1)) = 0 :=
        (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _
          (T.range.starProjection_apply_mem _)
      rw [inner_sub_right] at horth
      linarith
    simp_rw [hterm]
    exact hE_tr
  have hE_basis1 : ∀ i : Fin p, E (basisVec i 1) = 0 := by
    intro i
    have hsq : ‖E (basisVec i 1)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hnorm_sum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hE_basis : ∀ (i : Fin p) (g : G), E (basisVec i g) = 0 := by
    intro i g
    have hshift : basisVec i g = rightShift g⁻¹ (basisVec i 1) := by
      rw [rightShift_basisVec]; simp
    rw [hshift, hE_comm, hE_basis1, map_zero]
  have hT_basis1 : ∀ j : Fin p, T (basisVec j 1) = 0 := by
    intro j
    have h1 : T (basisVec j 1) = E (T (basisVec j 1)) :=
      (DFunLike.congr_fun hET (basisVec j 1)).symm
    rw [h1]
    change E (matOp Q (basisVec j 1)) = 0
    rw [matOp_basisVec]
    simp [map_sum, map_smul, hE_basis]
  funext i j
  have hQij : Q i j = 0 := by
    apply MonoidAlgebra.ext
    ext g
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have h0 : T (basisVec j 1) (i, g) = 0 := by rw [hT_basis1 j]; rfl
    change matOp Q (basisVec j 1) (i, g) = 0 at h0
    rw [matOp_basisVec] at h0
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basisVec, lp.single_apply, mul_one] at h0
    rw [Finset.sum_eq_single i] at h0
    · by_cases hg : g ∈ (Q i j).coeff.support
      · rw [Finset.sum_eq_single g] at h0
        · simpa using h0
        · intro g' _ hg'
          simp [Ne.symm hg']
        · intro h'; exact (h' hg).elim
      · exact Finsupp.notMem_support_iff.mp hg
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun g' _ => ?_
      simp [Ne.symm hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact (sub_eq_zero.mp hQij).symm

private lemma kaplansky_direct_finite {G : Type*} [Group G] {p : ℕ}
    (f s : (Fin p → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin p → MonoidAlgebra ℤ G))
    (hfs : f.comp s = LinearMap.id) :
    s.comp f = LinearMap.id := by
  let Mf : Fin p → Fin p → MonoidAlgebra ℤ G := fun i j => f (Pi.single i 1) j
  let Ms : Fin p → Fin p → MonoidAlgebra ℤ G := fun i j => s (Pi.single i 1) j
  have hf_eq : ∀ (v : Fin p → MonoidAlgebra ℤ G) (j : Fin p),
      f v j = ∑ i : Fin p, v i * Mf i j := by
    intro v j
    have hv : v = ∑ i : Fin p, v i • (Pi.single i (1 : MonoidAlgebra ℤ G) : Fin p → MonoidAlgebra ℤ G) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, Finset.sum_apply, Mf]
  have hs_eq : ∀ (v : Fin p → MonoidAlgebra ℤ G) (j : Fin p),
      s v j = ∑ i : Fin p, v i * Ms i j := by
    intro v j
    have hv : v = ∑ i : Fin p, v i • (Pi.single i (1 : MonoidAlgebra ℤ G) : Fin p → MonoidAlgebra ℤ G) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, Finset.sum_apply, Ms]
  classical
  have hMsMf : matMul Ms Mf = matOne := by
    funext i k
    have h1 := congrFun (LinearMap.congr_fun hfs (Pi.single i 1)) k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hf_eq, Pi.single_apply] at h1
    simpa [matMul, matOne, Ms, eq_comm] using h1
  let emb : MonoidAlgebra ℤ G →+* MonoidAlgebra ℝ G :=
    MonoidAlgebra.mapRingHom G (Int.castRingHom ℝ)
  have hemb_apply : ∀ (a : MonoidAlgebra ℤ G) (g : G), (emb a).coeff g = ((a.coeff g : ℤ) : ℝ) :=
    fun a g => MonoidAlgebra.coeff_mapRingHom (Int.castRingHom ℝ) a g
  let MfR : Fin p → Fin p → MonoidAlgebra ℝ G := fun i j => emb (Mf i j)
  let MsR : Fin p → Fin p → MonoidAlgebra ℝ G := fun i j => emb (Ms i j)
  have hMsMfR : matMul MsR MfR = matOne := by
    funext i k
    have h1 : matMul MsR MfR i k = emb (matMul Ms Mf i k) := by
      simp [matMul, MfR, MsR, map_sum, map_mul]
    rw [h1, hMsMf]
    by_cases hik : i = k
    · subst hik; simp [matOne]
    · simp [matOne, hik]
  have hMfMsR : matMul MfR MsR = matOne := kaplansky_direct_finite_real MfR MsR hMsMfR
  have hMfMs : matMul Mf Ms = matOne := by
    funext i k
    apply MonoidAlgebra.ext
    ext g
    have h1 : (emb (matMul Mf Ms i k)).coeff g = (emb (matOne i k)).coeff g := by
      have h2 : emb (matMul Mf Ms i k) = matMul MfR MsR i k := by
        simp [matMul, MfR, MsR, map_sum, map_mul]
      have h3 : emb (matOne (R := ℤ) (G := G) (p := p) i k) =
          matOne (R := ℝ) (G := G) (p := p) i k := by
        by_cases hik : i = k
        · subst hik; simp [matOne]
        · simp [matOne, hik]
      rw [h2, h3, hMfMsR]
    rw [hemb_apply, hemb_apply] at h1
    exact Int.cast_injective h1
  apply LinearMap.ext
  intro v
  funext k
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hs_eq, hf_eq]
  calc ∑ j : Fin p, (∑ i : Fin p, v i * Mf i j) * Ms j k
      = ∑ i : Fin p, v i * (∑ j : Fin p, Mf i j * Ms j k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ i : Fin p, v i * matOne i k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact congrFun (congrFun hMfMs i) k
    _ = v k := by
        rw [Finset.sum_eq_single k]
        · simp [matOne]
        · intro i _ hik; simp [matOne, hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim

/-! ### Part 4: Combining Schanuel, rank inequality, Kaplansky, and Fox derivatives -/

private lemma rank_le_of_split_surj {G : Type*} [Group G] {p q : ℕ}
    (f : (Fin q → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin p → MonoidAlgebra ℤ G))
    (s : (Fin p → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin q → MonoidAlgebra ℤ G))
    (hfs : f.comp s = LinearMap.id) :
    p ≤ q := by
  let εQ : MonoidAlgebra ℤ G →+* ℚ := (Int.castRingHom ℚ).comp (augmentation G)
  let Mf : Fin q → Fin p → ℚ := fun i j => εQ (f (Pi.single i 1) j)
  let Ms : Fin p → Fin q → ℚ := fun i j => εQ (s (Pi.single i 1) j)
  let fQ : (Fin q → ℚ) →ₗ[ℚ] (Fin p → ℚ) :=
    { toFun := fun v j => ∑ i : Fin q, v i * Mf i j
      map_add' := fun u v => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext j; simp [mul_assoc, Finset.mul_sum] }
  let sQ : (Fin p → ℚ) →ₗ[ℚ] (Fin q → ℚ) :=
    { toFun := fun v j => ∑ i : Fin p, v i * Ms i j
      map_add' := fun u v => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext j; simp [mul_assoc, Finset.mul_sum] }
  have hfsQ : fQ.comp sQ = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext k
    have hprod : ∀ i : Fin p, ∑ j : Fin q, Ms i j * Mf j k = if i = k then 1 else 0 := by
      intro i
      have h1 := congrFun (LinearMap.congr_fun hfs (Pi.single i 1)) k
      have hf_eq : ∀ (w : Fin q → MonoidAlgebra ℤ G),
          f w k = ∑ j : Fin q, w j * f (Pi.single j 1) k := by
        intro w
        have hw : w = ∑ j : Fin q, w j • (Pi.single j (1 : MonoidAlgebra ℤ G) : Fin q → MonoidAlgebra ℤ G) := by
          funext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, Finset.sum_apply]
      rw [LinearMap.comp_apply, LinearMap.id_apply, hf_eq] at h1
      have h2 := congrArg εQ h1
      rw [map_sum] at h2
      simp only [map_mul, Mf, Ms, Pi.single_apply] at h2 ⊢
      by_cases hik : i = k
      · subst hik; simpa using h2
      · have hki : k ≠ i := Ne.symm hik
        simpa [hik, hki] using h2
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fQ, sQ, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ j : Fin q, (∑ i : Fin p, v i * Ms i j) * Mf j k
        = ∑ i : Fin p, v i * (∑ j : Fin q, Ms i j * Mf j k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ i : Fin p, v i * (if i = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hprod i]
      _ = v k := by simp
  have hinj : Function.Injective sQ := by
    intro x y hxy
    have hx := LinearMap.congr_fun hfsQ x
    have hy := LinearMap.congr_fun hfsQ y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

lemma inj_proof (G : Type) [Group G] (n : ℕ)
    (π : FreeGroup (Fin n) →* G) (hπ : Function.Surjective π)
    (res : FiniteFreeRes2 G)
    (hle0 : (res.c₀ : ℤ) - (res.c₁ : ℤ) + (res.c₂ : ℤ) ≤ 1 - (n : ℤ)) :
    Function.Injective π := by
  let A := MonoidAlgebra ℤ G
  -- First Schanuel: ker res.d₀ × A¹ ≃ ker (augLin G) × A^{c₀}
  rcases schanuel res.d₀ (augLin G) res.surj_d₀ (augLin_surj G) with ⟨e₁⟩
  -- Build two surjections onto (LinearMap.ker (augLin G) × (Fin res.c₀ → A))
  let g₁ : (Fin (res.c₁ + 1) → A) →ₗ[A] (LinearMap.ker (augLin G) × (Fin res.c₀ → A)) :=
    e₁.toLinearMap.comp
      (({ toFun := fun p => (⟨res.d₁ p.1, by
             rw [← res.exact_10]; exact ⟨p.1, rfl⟩⟩, p.2)
          map_add' := fun p q => by
            apply Prod.ext
            · apply Subtype.ext; exact map_add res.d₁ p.1 q.1
            · rfl
          map_smul' := fun r p => by
            apply Prod.ext
            · apply Subtype.ext; exact map_smul res.d₁ r p.1
            · rfl } : ((Fin res.c₁ → A) × (Fin 1 → A)) →ₗ[A]
              (LinearMap.ker res.d₀ × (Fin 1 → A))).comp
        (finProdEquiv A res.c₁ 1).symm.toLinearMap)
  have hg₁_surj : Function.Surjective g₁ := by
    intro y
    rcases e₁.surjective y with ⟨⟨⟨x, hx⟩, z⟩, hxy⟩
    rw [← res.exact_10] at hx
    rcases hx with ⟨u, rfl⟩
    refine ⟨finProdEquiv A res.c₁ 1 (u, z), ?_⟩
    simp only [g₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact hxy
  let g₂ : (Fin (n + res.c₀) → A) →ₗ[A] (LinearMap.ker (augLin G) × (Fin res.c₀ → A)) :=
    ({ toFun := fun p => (⟨delMap π p.1, by
          rw [← range_delMap_eq_ker_augLin π hπ]; exact ⟨p.1, rfl⟩⟩, p.2)
       map_add' := fun p q => by
         apply Prod.ext
         · apply Subtype.ext; exact map_add (delMap π) p.1 q.1
         · rfl
       map_smul' := fun r p => by
         apply Prod.ext
         · apply Subtype.ext; exact map_smul (delMap π) r p.1
         · rfl } : ((Fin n → A) × (Fin res.c₀ → A)) →ₗ[A]
           (LinearMap.ker (augLin G) × (Fin res.c₀ → A))).comp
      (finProdEquiv A n res.c₀).symm.toLinearMap
  have hg₂_surj : Function.Surjective g₂ := by
    rintro ⟨⟨x, hx⟩, z⟩
    rw [← range_delMap_eq_ker_augLin π hπ] at hx
    rcases hx with ⟨u, rfl⟩
    refine ⟨finProdEquiv A n res.c₀ (u, z), ?_⟩
    simp only [g₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
  -- Second Schanuel: ker g₁ × A^{n + c₀} ≃ ker g₂ × A^{c₁ + 1}
  rcases schanuel g₁ g₂ hg₁_surj hg₂_surj with ⟨e₂⟩
  -- Identify ker g₁ ≃ A^{c₂} and ker g₂ ≃ ker (delMap π)
  let ker1Equiv : (Fin res.c₂ → A) ≃ₗ[A] LinearMap.ker g₁ :=
    { toFun := fun u => ⟨finProdEquiv A res.c₁ 1 (res.d₂ u, 0), by
        rw [LinearMap.mem_ker]
        simp only [g₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hd12 : res.d₁ (res.d₂ u) = 0 := by
          have : res.d₂ u ∈ LinearMap.range res.d₂ := ⟨u, rfl⟩
          rw [res.exact_21, LinearMap.mem_ker] at this
          exact this
        have hzero : (⟨res.d₁ (res.d₂ u), by rw [← res.exact_10]; exact ⟨res.d₂ u, rfl⟩⟩,
            (0 : Fin 1 → A)) = (0 : LinearMap.ker res.d₀ × (Fin 1 → A)) := by
          apply Prod.ext
          · apply Subtype.ext; exact hd12
          · rfl
        rw [hzero, map_zero]⟩
      invFun := fun k =>
        let p := (finProdEquiv A res.c₁ 1).symm k.1
        have hp : p.1 ∈ LinearMap.range res.d₂ := by
          rw [res.exact_21, LinearMap.mem_ker]
          have hk : g₁ k.1 = 0 := k.2
          have hk' : (⟨res.d₁ p.1, by rw [← res.exact_10]; exact ⟨p.1, rfl⟩⟩, p.2) =
              (0 : LinearMap.ker res.d₀ × (Fin 1 → A)) := by
            apply e₁.injective
            rw [map_zero]
            exact hk
          exact congrArg Subtype.val (congrArg Prod.fst hk')
        Classical.choose hp
      map_add' := fun u v => by
        apply Subtype.ext
        simp only [map_add, Submodule.coe_add]
        have : (res.d₂ u + res.d₂ v, (0 : Fin 1 → A)) = (res.d₂ u, 0) + (res.d₂ v, 0) := by simp
        rw [this, map_add]
      map_smul' := fun r u => by
        apply Subtype.ext
        simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply]
        have : (r • res.d₂ u, (0 : Fin 1 → A)) = r • (res.d₂ u, (0 : Fin 1 → A)) := by simp
        rw [this, map_smul]
      left_inv := fun u => by
        apply res.inj_d₂
        dsimp only
        have hspec := Classical.choose_spec (show ((finProdEquiv A res.c₁ 1).symm
          (finProdEquiv A res.c₁ 1 (res.d₂ u, 0))).1 ∈ LinearMap.range res.d₂ by
          rw [LinearEquiv.symm_apply_apply]; exact ⟨u, rfl⟩)
        simpa using hspec
      right_inv := fun k => by
        apply Subtype.ext
        dsimp only
        let p := (finProdEquiv A res.c₁ 1).symm k.1
        have hk : g₁ k.1 = 0 := k.2
        have hk' : (⟨res.d₁ p.1, by rw [← res.exact_10]; exact ⟨p.1, rfl⟩⟩, p.2) =
            (0 : LinearMap.ker res.d₀ × (Fin 1 → A)) := by
          apply e₁.injective
          rw [map_zero]
          exact hk
        have hp2 : p.2 = 0 := congrArg Prod.snd hk'
        have hp : p.1 ∈ LinearMap.range res.d₂ := by
          rw [res.exact_21, LinearMap.mem_ker]
          exact congrArg Subtype.val (congrArg Prod.fst hk')
        have hp1 : res.d₂ (Classical.choose hp) = p.1 := Classical.choose_spec hp
        rw [hp1, ← hp2]
        exact (finProdEquiv A res.c₁ 1).apply_symm_apply k.1 }
  -- Combine into E : A^{c₂ + (n + c₀)} ≃ₗ[A] ker g₂ × A^{c₁ + 1}
  let pRank : ℕ := res.c₁ + 1
  let qRank : ℕ := res.c₂ + (n + res.c₀)
  let E : (Fin qRank → A) ≃ₗ[A] (LinearMap.ker g₂ × (Fin pRank → A)) :=
    (finProdEquiv A res.c₂ (n + res.c₀)).symm.trans
      ((LinearEquiv.prodCongr ker1Equiv (LinearEquiv.refl A (Fin (n + res.c₀) → A))).trans e₂)
  let f : (Fin qRank → A) →ₗ[A] (Fin pRank → A) :=
    (LinearMap.snd A (LinearMap.ker g₂) (Fin pRank → A)).comp E.toLinearMap
  let s : (Fin pRank → A) →ₗ[A] (Fin qRank → A) :=
    E.symm.toLinearMap.comp (LinearMap.inr A (LinearMap.ker g₂) (Fin pRank → A))
  have hfs : f.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp [f, s]
  have hpq : pRank ≤ qRank := rank_le_of_split_surj f s hfs
  have hle : (res.c₀ : ℤ) - (res.c₁ : ℤ) + (res.c₂ : ℤ) ≤ 1 - (n : ℤ) := by omega
  have heq_rank : pRank = qRank := by omega
  let castEquiv : (Fin pRank → A) ≃ₗ[A] (Fin qRank → A) :=
    LinearEquiv.funCongrLeft A A (finCongr heq_rank.symm)
  let f' : (Fin pRank → A) →ₗ[A] (Fin pRank → A) := f.comp castEquiv.toLinearMap
  let s' : (Fin pRank → A) →ₗ[A] (Fin pRank → A) := castEquiv.symm.toLinearMap.comp s
  have hfs' : f'.comp s' = LinearMap.id := by
    apply LinearMap.ext; intro v
    simp only [f', s', LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hfs v
  have hsf' : s'.comp f' = LinearMap.id := kaplansky_direct_finite f' s' hfs'
  have hsf : s.comp f = LinearMap.id := by
    apply LinearMap.ext; intro v
    have h1 := LinearMap.congr_fun hsf' (castEquiv.symm v)
    simp only [f', s', LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at h1
    have h2 := congrArg castEquiv h1
    simpa [LinearMap.comp_apply, LinearMap.id_apply] using h2
  have hker_g2 : LinearMap.ker g₂ = ⊥ := by
    ext k
    simp only [Submodule.mem_bot]
    constructor
    · intro hk
      have hfk : f (E.symm (⟨k, hk⟩, 0)) = 0 := by simp [f]
      have h0 : E.symm (⟨k, hk⟩, 0) = 0 := by
        have := LinearMap.congr_fun hsf (E.symm (⟨k, hk⟩, 0))
        simpa [hfk] using this.symm
      have h1 : ((⟨k, hk⟩ : LinearMap.ker g₂), (0 : Fin pRank → A)) = 0 := by
        have := congrArg E h0
        simpa using this
      exact congrArg Subtype.val (congrArg Prod.fst h1)
    · rintro rfl; exact Submodule.zero_mem _
  have hker_del : LinearMap.ker (delMap π) = ⊥ := by
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      have hmem : finProdEquiv A n res.c₀ (v, 0) ∈ LinearMap.ker g₂ := by
        rw [LinearMap.mem_ker]
        simp only [g₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
        apply Prod.ext
        · apply Subtype.ext; exact hv
        · rfl
      rw [hker_g2, Submodule.mem_bot] at hmem
      have hpair : (v, (0 : Fin res.c₀ → A)) = 0 :=
        (finProdEquiv A n res.c₀).injective (by simpa using hmem)
      exact congrArg Prod.fst hpair
    · rintro rfl; exact Submodule.zero_mem _
  have hinj : Function.Injective π := ker_delMap_eq_bot_imp_inj π hker_del
  exact hinj

end Proof

end OMA.S_mo_287582

theorem OMA.solution : OMA.R_mo_287582_R1.H2 := by
  intro G _ _ n π hπ res hle
  exact OMA.S_mo_287582.inj_proof G n π hπ res hle
