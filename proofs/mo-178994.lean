import OMAStatements.S_mo_178994
import Mathlib

namespace OMA.Aux178994

open OMA.S_mo_178994

theorem lin_comb {n d : ℕ} (X : Fin n → Point d) (u z : Point d) (w : Fin n → ℝ)
    (hz : ∀ j, ∑ i, w i * X i j = z j) :
    linear u z = ∑ i, w i * linear u (X i) := by
  unfold linear
  simp_rw [← hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem key {n d : ℕ} (X : Fin n → Point d) (u : Point d) (b : ℝ)
    (hb : ∀ i, linear u (X i) ≤ b) (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (z : Point d) (hz : ∀ j, ∑ i, w i * X i j = z j)
    (hzb : linear u z = b) : ∀ i, 0 < w i → linear u (X i) = b := by
  intro i hi
  have h1 : ∑ k, w k * (b - linear u (X k)) = 0 := by
    have : ∑ k, w k * (b - linear u (X k)) = (∑ k, w k) * b - ∑ k, w k * linear u (X k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [this, hw1, ← lin_comb X u z w hz, hzb]
    ring
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hw0 k)
    (sub_nonneg.mpr (hb k)))).mp h1 i (Finset.mem_univ i)
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (ne_of_gt hi)
  · linarith

theorem bound {n d : ℕ} (X : Fin n → Point d) (u : Point d) (b : ℝ)
    (hb : ∀ i, linear u (X i) ≤ b) : ∀ z ∈ hull X, linear u z ≤ b := by
  rintro z ⟨w, hw0, hw1, hz⟩
  rw [lin_comb X u z w hz]
  calc ∑ i, w i * linear u (X i) ≤ ∑ i, w i * b :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw0 i))
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

theorem X_mem_hull {n d : ℕ} (X : Fin n → Point d) (i : Fin n) : X i ∈ hull X := by
  refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  · simp
  · intro j
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp

def phi {n d : ℕ} (X : Fin n → Point d) (F : Set (Point d)) : Set (Fin n) := {i | X i ∈ F}

theorem phi_mem {n d : ℕ} (X : Fin n → Point d) (F : Set (Point d)) (hF : F ∈ faces X) :
    phi X F ∈ patterns X := by
  obtain ⟨u, b, hb, rfl⟩ := hF
  refine ⟨u, b, fun i => hb (X i) (X_mem_hull X i), fun i => ?_⟩
  simp only [phi, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨X_mem_hull X i, h⟩⟩

theorem phi_le_iff {n d : ℕ} (X : Fin n → Point d) (F G : Set (Point d))
    (hF : F ∈ faces X) (hG : G ∈ faces X) : phi X F ⊆ phi X G ↔ F ⊆ G := by
  constructor
  · intro h z hz
    obtain ⟨u, b, hb, rfl⟩ := hF
    obtain ⟨u', b', hb', rfl⟩ := hG
    obtain ⟨hzh, hzb⟩ := hz
    obtain ⟨w, hw0, hw1, hzw⟩ := hzh
    have hX : ∀ i, linear u (X i) ≤ b := fun i => hb (X i) (X_mem_hull X i)
    have hk := key X u b hX w hw0 hw1 z hzw hzb
    refine ⟨⟨w, hw0, hw1, hzw⟩, ?_⟩
    rw [lin_comb X u' z w hzw]
    calc ∑ i, w i * linear u' (X i) = ∑ i, w i * b' := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rcases (hw0 i).lt_or_eq with hpos | hzero
          · have hi : i ∈ phi X {z ∈ hull X | linear u z = b} :=
              ⟨X_mem_hull X i, hk i hpos⟩
            have := (h hi).2
            rw [this]
          · rw [← hzero]; ring
      _ = b' := by rw [← Finset.sum_mul, hw1, one_mul]
  · intro h i hi
    exact h hi

theorem phi_surj {n d : ℕ} (X : Fin n → Point d) (T : Set (Fin n)) (hT : T ∈ patterns X) :
    ∃ F ∈ faces X, phi X F = T := by
  obtain ⟨u, b, hb, hT⟩ := hT
  refine ⟨{z ∈ hull X | linear u z = b}, ⟨u, b, bound X u b hb, rfl⟩, ?_⟩
  ext i
  simp only [phi, Set.mem_ofPred_eq]
  rw [hT i]
  exact ⟨fun h => h.2, fun h => ⟨X_mem_hull X i, h⟩⟩

def emb {n d : ℕ} (X : Fin n → Point d) : (↥(faces X)) ↪o (↥(patterns X)) :=
  OrderEmbedding.ofMapLEIff (fun F => ⟨phi X F.1, phi_mem X F.1 F.2⟩)
    (fun F G => phi_le_iff X F.1 G.1 F.2 G.2)

theorem emb_surj {n d : ℕ} (X : Fin n → Point d) : Function.Surjective (emb X) := by
  rintro ⟨T, hT⟩
  obtain ⟨F, hF, hFT⟩ := phi_surj X T hT
  exact ⟨⟨F, hF⟩, Subtype.ext hFT⟩

noncomputable def iso {n d : ℕ} (X : Fin n → Point d) : (↥(faces X)) ≃o (↥(patterns X)) :=
  RelIso.ofSurjective (emb X) (emb_surj X)

end OMA.Aux178994

open OMA.S_mo_178994 OMA.Aux178994 in
theorem OMA.solution : type_of% @OMA.S_mo_178994.main := by
  intro P _ n d
  constructor
  · rintro ⟨X, hinj, hface, ⟨e⟩⟩
    refine ⟨X, fun i => ?_, ⟨e.trans (iso X)⟩⟩
    have h := phi_mem X {X i} (hface i)
    have : phi X {X i} = {i} := by
      ext j
      simp only [phi, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => hinj h, fun h => by rw [h]⟩
    rwa [this] at h
  · rintro ⟨X, hpat, ⟨e⟩⟩
    have hinj : Function.Injective X := by
      intro i j hij
      obtain ⟨u, b, _, hT⟩ := hpat i
      have hi : linear u (X i) = b := (hT i).mp rfl
      rw [hij] at hi
      exact ((hT j).mpr hi).symm
    refine ⟨X, hinj, fun i => ?_, ⟨e.trans (iso X).symm⟩⟩
    obtain ⟨u, b, hb, hT⟩ := hpat i
    refine ⟨u, b, bound X u b hb, ?_⟩
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨X_mem_hull X i, (hT i).mp rfl⟩
    · rintro ⟨⟨w, hw0, hw1, hzw⟩, hzb⟩
      have hk := key X u b hb w hw0 hw1 z hzw hzb
      have hw : ∀ j, j ≠ i → w j = 0 := by
        intro j hj
        rcases (hw0 j).lt_or_eq with hpos | hzero
        · exact absurd ((hT j).mpr (hk j hpos)) hj
        · exact hzero.symm
      have hwi : w i = 1 := by
        rw [← hw1, Finset.sum_eq_single i (fun j _ hj => hw j hj) (by simp)]
      funext j
      rw [← hzw j, Finset.sum_eq_single i (fun k _ hk => by rw [hw k hk, zero_mul])
        (by simp), hwi, one_mul]
