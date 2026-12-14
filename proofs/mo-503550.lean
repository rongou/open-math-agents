import OMAStatements.S_mo_503550
import Mathlib

open OMA.S_mo_503550

namespace OMAaux

noncomputable def F (α : Equiv.Perm ℕ) (n : ℕ) : ℕ :=
  (Finset.range ((Finset.range (n + 1)).sup α.symm + 1)).sup α

lemma F_mono (α : Equiv.Perm ℕ) : Monotone (F α) := fun _ _ hab =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab)))))

lemma pat_lt {α : Equiv.Perm ℕ} {U : Set ℕ} {i j : ℕ} (h : pattern α U i < pattern α U j) :
    α (Nat.nth (· ∈ U) i) < α (Nat.nth (· ∈ U) j) := by
  by_contra hc
  rw [not_lt] at hc
  have : pattern α U j ≤ pattern α U i :=
    Set.ncard_le_ncard (fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hc⟩)
      ((Set.finite_Iio _).subset Set.inter_subset_right)
  omega

lemma pat_le (α : Equiv.Perm ℕ) (U : Set ℕ) (n : ℕ) :
    pattern α U n ≤ α (Nat.nth (· ∈ U) n) := by
  have h1 : (Set.Iio (α (Nat.nth (· ∈ U) n))).ncard = α (Nat.nth (· ∈ U) n) := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio _)).trans h1.le

def G (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0 + 1
  | k + 1 => G g k + g (k + 1) + 1

lemma G_lt (g : ℕ → ℕ) (k : ℕ) : G g k < G g (k + 1) := by
  show G g k < G g k + g (k + 1) + 1
  omega

lemma g_lt_G (g : ℕ → ℕ) (k : ℕ) : g k < G g k := by
  cases k with
  | zero => show g 0 < g 0 + 1; omega
  | succ k => show g (k + 1) < G g k + g (k + 1) + 1; omega

lemma G_inj (g : ℕ → ℕ) : Function.Injective (G g) :=
  (strictMono_nat_of_lt_succ (G_lt g)).injective

noncomputable def bfun (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  @dite ℕ (∃ k, n = 2 * G g k) (Classical.propDecidable _)
    (fun h => 2 * G g (h.choose + 1) + 1)
    (fun _ => @dite ℕ (∃ k, n = 2 * G g (k + 1) + 1) (Classical.propDecidable _)
      (fun h' => 2 * G g h'.choose) (fun _ => n))

lemma bfun_x (g : ℕ → ℕ) (k : ℕ) : bfun g (2 * G g k) = 2 * G g (k + 1) + 1 := by
  have h : ∃ j, 2 * G g k = 2 * G g j := ⟨k, rfl⟩
  have hc : h.choose = k := G_inj g (by have := h.choose_spec; omega)
  simp only [bfun, dif_pos h, hc]

lemma bfun_y (g : ℕ → ℕ) (k : ℕ) : bfun g (2 * G g (k + 1) + 1) = 2 * G g k := by
  have h0 : ¬ ∃ j, 2 * G g (k + 1) + 1 = 2 * G g j := by rintro ⟨j, hj⟩; omega
  have h : ∃ j, 2 * G g (k + 1) + 1 = 2 * G g (j + 1) + 1 := ⟨k, rfl⟩
  have hc : h.choose = k := by
    have := G_inj g (show G g (h.choose + 1) = G g (k + 1) by have := h.choose_spec; omega)
    omega
  simp only [bfun, dif_neg h0, dif_pos h, hc]

lemma bfun_inv (g : ℕ → ℕ) : Function.Involutive (bfun g) := by
  intro n
  by_cases h : ∃ k, n = 2 * G g k
  · obtain ⟨k, rfl⟩ := h
    rw [bfun_x, bfun_y]
  · by_cases h' : ∃ k, n = 2 * G g (k + 1) + 1
    · obtain ⟨k, rfl⟩ := h'
      rw [bfun_y, bfun_x]
    · have e : bfun g n = n := by simp only [bfun, dif_neg h, dif_neg h']
      rw [e, e]

end OMAaux

open OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_503550.main := by
  unfold frakB frakO
  apply le_csInf
  · refine ⟨_, Set.univ, rfl, fun b => ⟨b, trivial, Set.univ, Set.infinite_univ, fun n => ?_⟩⟩
    unfold pattern
    rw [Set.image_univ, Equiv.range_eq_univ, Set.univ_inter,
      Nat.nth_of_forall (fun _ _ => Set.mem_univ _), ← Finset.coe_range, Set.ncard_coe_finset,
      Finset.card_range]
  · rintro κ ⟨A, rfl, hA⟩
    refine le_trans (csInf_le' ?_) (Cardinal.mk_image_le
      (f := fun (α : Equiv.Perm ℕ) (k : ℕ) => (F α)^[k] k) (s := A))
    refine ⟨_, rfl, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨α, hαA, U, hU, hb⟩ := hA (bfun_inv g).toPerm
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hg _ ⟨α, hαA, rfl⟩)
    have hφ : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hU
    have hbx : ∀ k, pattern α U (2 * G g k) = 2 * G g (k + 1) + 1 := fun k =>
      (hb _).symm.trans (bfun_x g k)
    have hby : ∀ k, pattern α U (2 * G g (k + 1) + 1) = 2 * G g k := fun k =>
      (hb _).symm.trans (bfun_y g k)
    have hstep : ∀ k, α (Nat.nth (· ∈ U) (2 * G g (k + 1))) ≤
        F α (α (Nat.nth (· ∈ U) (2 * G g k))) := by
      intro k
      have h1 : α (Nat.nth (· ∈ U) (2 * G g (k + 1) + 1)) < α (Nat.nth (· ∈ U) (2 * G g k)) :=
        pat_lt (by rw [hbx, hby]; have := G_lt g k; omega)
      have h2 := Finset.le_sup (f := α.symm) (Finset.mem_range.mpr (Nat.lt_add_one_of_lt h1))
      rw [Equiv.symm_apply_apply] at h2
      have h3 := hφ (show 2 * G g (k + 1) < 2 * G g (k + 1) + 1 by omega)
      exact Finset.le_sup (f := α) (Finset.mem_range.mpr (by omega))
    have hV : ∀ k, α (Nat.nth (· ∈ U) (2 * G g k)) ≤
        (F α)^[k] (α (Nat.nth (· ∈ U) (2 * G g 0))) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep k).trans (F_mono α ih)
    have hy : ∀ k, 2 * G g (k + 1) + 1 ≤ α (Nat.nth (· ∈ U) (2 * G g k)) := fun k =>
      (hbx k) ▸ pat_le α U _
    set V0 := α (Nat.nth (· ∈ U) (2 * G g 0)) with hV0
    have e1 := hK (max K V0) (le_max_left _ _)
    have e2 := hV (max K V0)
    have e3 : (F α)^[max K V0] V0 ≤ (F α)^[max K V0] (max K V0) :=
      (F_mono α).iterate _ (le_max_right _ _)
    have e4 := hy (max K V0)
    have e5 := g_lt_G g (max K V0)
    have e6 := G_lt g (max K V0)
    simp only at e1
    omega
