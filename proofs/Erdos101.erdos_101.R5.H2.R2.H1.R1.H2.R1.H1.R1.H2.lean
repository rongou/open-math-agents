import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos101.erdos_101.R5.H2.R2.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R5.H2.R2.H1.R1.H2.R1.H1.R1
-- Credit: @MatEE404
-- H2 := if a fraction a of the r-tuples (r = dim E) of functionals v s, s in S, fail to be jointly
-- injective on E, then a fraction (a/(r+1))^2 of the (r+1)-tuples fail too.
-- Proof: for a non-injective r-tuple u some entry u k vanishes on the common kernel of the other
-- r - 1 entries (otherwise vectors x_k killed by the others but not by u k make the evaluation map
-- surjective, hence injective by dimension). So a |S|^r <= r Z, where Z = sum over (r-1)-tuples p
-- of |B p|, B p = entries vanishing on ker p. Every (s, s', p) with s, s' in B p is a bad
-- (r+1)-tuple (ker p is nonzero by dimension), and Cauchy-Schwarz gives sum |B p|^2 >= Z^2/|S|^(r-1).

open EuclideanGeometry

namespace OMA.E2CS

open scoped Classical

lemma arith (a s Bn Bn2 Z Q : ℝ) (m : ℕ) (ha : 0 < a) (hs0 : 0 ≤ s) (hQ0 : 0 ≤ Q)
    (h : a * s ^ (m + 1) ≤ Bn) (h1' : Bn ≤ ((m : ℝ) + 1) * Z) (h3 : Z ^ 2 ≤ s ^ m * Q)
    (h2' : Q ≤ Bn2) : (a / (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 * s ^ (m + 1 + 1) ≤ Bn2 := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]
      have : (0 : ℝ) ≤ Bn2 := hQ0.trans h2'
      simpa using this
    · have e1 : a * s ^ (m + 1) ≤ ((m : ℝ) + 1) * Z := h.trans h1'
      have e2 : (a * s ^ (m + 1)) ^ 2 ≤ (((m : ℝ) + 1) * Z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) e1 2
      have e3 : a ^ 2 * s ^ (m + 2) * s ^ m ≤ ((m : ℝ) + 1) ^ 2 * Q * s ^ m := by
        have : (a * s ^ (m + 1)) ^ 2 = a ^ 2 * s ^ (m + 2) * s ^ m := by ring
        have h4 : (((m : ℝ) + 1) * Z) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (s ^ m * Q) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith
      have e4 : a ^ 2 * s ^ (m + 2) ≤ ((m : ℝ) + 1) ^ 2 * Q :=
        le_of_mul_le_mul_right e3 (by positivity)
      have e5 : ((m : ℝ) + 1) ^ 2 * Q ≤ ((m : ℝ) + 2) ^ 2 * Bn2 := by
        have : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
        calc ((m : ℝ) + 1) ^ 2 * Q ≤ ((m : ℝ) + 2) ^ 2 * Q := mul_le_mul_of_nonneg_right this hQ0
          _ ≤ ((m : ℝ) + 2) ^ 2 * Bn2 := mul_le_mul_of_nonneg_left h2' (by positivity)
      have hm : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hm, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : s ^ (m + 1 + 1) = s ^ (m + 2) := rfl
      rw [this]
      linarith


lemma not_inj_iff {E : Type} [AddCommGroup E] [Module ℝ E] {A : Type} {k : ℕ} (S : Finset A)
    (v : A → E →ₗ[ℝ] ℝ) (u : Fin k → ↥S) :
    ¬ Function.Injective (fun x : E => fun j => v (u j).val x) ↔
      ∃ x : E, x ≠ 0 ∧ ∀ j, v (u j).val x = 0 := by
  have h : (fun x : E => fun j => v (u j).val x) = ⇑(LinearMap.pi (fun j => v (u j).val)) := by
    funext x j; simp
  rw [h, injective_iff_map_eq_zero]
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨x, hx0, hx⟩ := hn
    exact ⟨x, hx, fun j => by simpa using congrFun hx0 j⟩
  · rintro ⟨x, hx, h0⟩ hinj
    exact hx (hinj x (funext fun j => by simp [h0 j]))

lemma dep_exists {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {A : Type}
    (S : Finset A) (v : A → E →ₗ[ℝ] ℝ) (m : ℕ) (hE : Module.finrank ℝ E = m + 1)
    (u : Fin (m + 1) → ↥S) (hbad : ∃ x : E, x ≠ 0 ∧ ∀ j, v (u j).val x = 0) :
    ∃ k : Fin (m + 1), ∀ x : E, (∀ i, v (u (k.succAbove i)).val x = 0) → v (u k).val x = 0 := by
  by_contra hk
  push_neg at hk
  choose X hX0 hX1 using hk
  let Φ : E →ₗ[ℝ] (Fin (m + 1) → ℝ) := LinearMap.pi (fun j => v (u j).val)
  have hoff : ∀ j k : Fin (m + 1), j ≠ k → v (u j).val (X k) = 0 := by
    intro j k hjk
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
    exact hX0 k i
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ k, (y k / v (u k).val (X k)) • X k, ?_⟩
    funext j
    simp only [Φ, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · field_simp [hX1 j]
    · intro k _ hkj
      rw [hoff j k (Ne.symm hkj), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hE, Module.finrank_fin_fun ℝ])).mpr hsurj
  obtain ⟨x, hx0, hx⟩ := hbad
  exact hx0 (hinj (by funext j; simp [Φ, hx j]))

lemma key (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Type) (S : Finset A) (v : A → E →ₗ[ℝ] ℝ) (a : ℝ) (ha : 0 < a) (n : ℕ)
    (hn : Module.finrank ℝ E = n)
    (h : a * (S.card : ℝ) ^ n ≤
      ((Finset.univ.filter (fun u : Fin n → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card : ℝ)) :
    (a / ((n : ℝ) + 1)) ^ 2 * (S.card : ℝ) ^ (n + 1) ≤
      ((Finset.univ.filter (fun u : Fin (n + 1) → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card : ℝ) := by
  cases n with
  | zero =>
    exfalso
    have hempty : (Finset.univ.filter (fun u : Fin 0 → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))) = ∅ := by
      apply Finset.filter_false_of_mem
      intro u _ hu
      obtain ⟨x, hx0, -⟩ := (not_inj_iff S v u).mp hu
      have := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mpr ⟨x, hx0⟩
      omega
    rw [hempty] at h
    simp at h
    linarith
  | succ m =>
    let Bp : (Fin m → ↥S) → ↥S → Prop := fun p t =>
      ∀ x : E, (∀ i, v (p i).val x = 0) → v t.val x = 0
    let Bs : (Fin m → ↥S) → Finset ↥S := fun p => Finset.univ.filter (Bp p)
    let Z : ℕ := ∑ p, (Bs p).card
    let Q : ℕ := ∑ p, (Bs p).card ^ 2
    have h1 : (Finset.univ.filter (fun u : Fin (m + 1) → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card ≤ (m + 1) * Z := by
      let dep : (Fin (m + 1) → ↥S) → Fin (m + 1) → Prop := fun u k =>
        ∀ x : E, (∀ i, v (u (k.succAbove i)).val x = 0) → v (u k).val x = 0
      have hsub : (Finset.univ.filter (fun u : Fin (m + 1) → ↥S =>
          ¬ Function.Injective (fun x : E => fun j => v (u j).val x))) ⊆
          Finset.univ.biUnion (fun k => Finset.univ.filter (fun u => dep u k)) := by
        intro u hu
        obtain ⟨k, hk⟩ := dep_exists S v m hn u ((not_inj_iff S v u).mp (Finset.mem_filter.mp hu).2)
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      have hk : ∀ k : Fin (m + 1), (Finset.univ.filter (fun u => dep u k)).card ≤ Z := by
        intro k
        have hle : (Finset.univ.filter (fun u => dep u k)).card ≤
            ((Finset.univ : Finset (Fin m → ↥S)).sigma Bs).card := by
          apply Finset.card_le_card_of_injOn
            (fun u => (⟨fun i => u (k.succAbove i), u k⟩ : Σ _ : Fin m → ↥S, ↥S))
          · intro u hu
            have hu' := (Finset.mem_filter.mp hu).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩⟩
          · intro u _ u' _ huu
            simp only [Sigma.mk.injEq] at huu
            obtain ⟨e1, e2⟩ := huu
            funext j
            rcases eq_or_ne j k with rfl | hj
            · exact eq_of_heq e2
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
              exact congrFun e1 i
        rw [Finset.card_sigma] at hle
        exact hle
      calc _ ≤ (Finset.univ.biUnion (fun k => Finset.univ.filter (fun u => dep u k))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k : Fin (m + 1), (Finset.univ.filter (fun u => dep u k)).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin (m + 1), Z := Finset.sum_le_sum (fun k _ => hk k)
        _ = (m + 1) * Z := by simp
    have h2 : Q ≤ (Finset.univ.filter (fun u : Fin (m + 1 + 1) → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card := by
      have hle : ((Finset.univ : Finset (Fin m → ↥S)).sigma (fun p => Bs p ×ˢ Bs p)).card ≤
          (Finset.univ.filter (fun u : Fin (m + 1 + 1) → ↥S =>
            ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card := by
        apply Finset.card_le_card_of_injOn
          (fun t => (Fin.cons t.2.1 (Fin.cons t.2.2 t.1 : Fin (m + 1) → ↥S) : Fin (m + 1 + 1) → ↥S))
        · intro t ht
          obtain ⟨-, ht2⟩ := Finset.mem_sigma.mp ht
          obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp ht2
          have hs1' := (Finset.mem_filter.mp hs1).2
          have hs2' := (Finset.mem_filter.mp hs2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [not_inj_iff]
          obtain ⟨x, hx0, hx⟩ : ∃ x : E, x ≠ 0 ∧ ∀ i, v (t.1 i).val x = 0 := by
            rw [← not_inj_iff]
            intro hinj
            have hinj' : Function.Injective (LinearMap.pi (fun i => v (t.1 i).val)) := by
              intro x y hxy
              apply hinj
              funext i
              simpa using congrFun hxy i
            have := LinearMap.finrank_le_finrank_of_injective hinj'
            rw [hn, Module.finrank_fin_fun ℝ] at this
            omega
          refine ⟨x, hx0, ?_⟩
          intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.cons_zero]
            exact hs1' x hx
          · simp only [Fin.cons_succ]
            refine Fin.cases ?_ (fun i => ?_) j'
            · simp only [Fin.cons_zero]
              exact hs2' x hx
            · simp only [Fin.cons_succ]
              exact hx i
        · intro t _ t' _ htt
          obtain ⟨e1, e2⟩ := Fin.cons_inj.mp htt
          obtain ⟨e3, e4⟩ := Fin.cons_inj.mp e2
          rcases t with ⟨p, s1, s2⟩
          rcases t' with ⟨p', s1', s2'⟩
          simp only at e1 e3 e4
          subst e1 e3 e4
          rfl
      rw [Finset.card_sigma] at hle
      simpa [Q, Finset.card_product, sq] using hle
    have h3 : ((Z : ℕ) : ℝ) ^ 2 ≤ (S.card : ℝ) ^ m * (Q : ℝ) := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → ↥S)))
        (f := fun p => ((Bs p).card : ℝ))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at this
      have hZ : ((Z : ℕ) : ℝ) = ∑ p, ((Bs p).card : ℝ) := by simp only [Z, Nat.cast_sum]
      have hQ : ((Q : ℕ) : ℝ) = ∑ p, ((Bs p).card : ℝ) ^ 2 := by
        simp only [Q, Nat.cast_sum, Nat.cast_pow]
      rw [hZ, hQ]
      exact_mod_cast this
    have h1' := (Nat.cast_le (α := ℝ)).mpr h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1'
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    have key2 := arith a (S.card : ℝ) _ _ _ _ m ha (Nat.cast_nonneg _) (Nat.cast_nonneg _) h h1' h3 h2'
    exact key2

end OMA.E2CS

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro E _ _ _ A S v a ha
  exact OMA.E2CS.key E A S v a ha _ rfl
