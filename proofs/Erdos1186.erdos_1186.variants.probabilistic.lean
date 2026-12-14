import FormalConjectures.ErdosProblems.«1186»

open Finset Filter

private def extC (n : ℕ) (g : Fin (n + 1) → Bool) (x : ℕ) : Bool :=
  if h : x < n + 1 then g ⟨x, h⟩ else true

private def aps (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + m * p.2 ≤ n

private lemma mono_card (n k a d : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (h : a + (k - 1) * d ≤ n) :
    (univ.filter fun g : Fin (n + 1) → Bool => ∀ i < k, extC n g (a + i * d) = extC n g a).card * 2 ^ k ≤
      2 * 2 ^ (n + 1) := by
  classical
  have hlt (i : Fin k) : a + i.1 * d < n + 1 := by
    have := Nat.mul_le_mul_right d (show i.1 ≤ k - 1 by omega); omega
  have ha : a < n + 1 := by omega
  set S : Finset (Fin (n + 1)) := univ.image fun i : Fin k => ⟨a + i.1 * d, hlt i⟩
  have hSc : S.card = k := by
    rw [card_image_of_injective _ fun i j e => Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by simp only [Fin.mk.injEq] at e; omega)),
      card_univ, Fintype.card_fin]
  let Φ : (Fin (n + 1) → Bool) → Bool × ((Sᶜ : Finset (Fin (n + 1))) → Bool) := fun g => (g ⟨a, ha⟩, fun j => g j.1)
  have hinj : Set.InjOn Φ ((univ.filter fun g : Fin (n + 1) → Bool =>
      ∀ i < k, extC n g (a + i * d) = extC n g a : Finset _) : Set _) := fun g hg g' hg' hΦ => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
    obtain ⟨h0, hr⟩ := Prod.mk.inj hΦ
    funext x
    by_cases hx : x ∈ S
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      have e1 := hg i i.2; have e2 := hg' i i.2
      simp only [extC, dif_pos (hlt i), dif_pos ha] at e1 e2; rw [e1, e2, h0]
    · exact congrFun hr ⟨x, mem_compl.2 hx⟩
  have hc := card_le_card_of_injOn (t := univ) Φ (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, card_compl, Fintype.card_fin, hSc] at hc
  have hkn : k ≤ n + 1 := by simpa [hSc] using card_le_univ S
  calc _ ≤ (2 * 2 ^ (n + 1 - k)) * 2 ^ k := Nat.mul_le_mul_right _ hc
    _ = 2 * 2 ^ (n + 1) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]

private lemma aps_card (m n : ℕ) (hm : 1 ≤ m) : (aps m n).card * m * 2 ≤ n * n := by
  let L := (Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => p.1 < p.2
  have hle : (aps m n ×ˢ range m).card ≤ L.card := card_le_card_of_injOn
    (fun x : (ℕ × ℕ) × ℕ => (x.1.1, x.1.1 + m * x.1.2 - x.2))
    (by rintro ⟨⟨a, d⟩, j⟩ hx; simp only [coe_product, Set.mem_prod, mem_coe, aps, mem_filter, mem_product, mem_Icc, mem_range, L] at hx ⊢
        have := Nat.le_mul_of_pos_right m hx.1.1.2.1; omega)
    (by rintro ⟨⟨a, d⟩, j⟩ hx ⟨⟨a', d'⟩, j'⟩ hx' hF
        simp only [coe_product, Set.mem_prod, mem_coe, aps, mem_filter, mem_product, mem_Icc, mem_range] at hx hx'
        dsimp only at hF; obtain ⟨rfl, hy⟩ := Prod.mk.inj hF
        have := Nat.le_mul_of_pos_right m hx.1.1.2.1; have := Nat.le_mul_of_pos_right m hx'.1.1.2.1
        have hd : d = d' := by
          rcases lt_trichotomy d d' with h | h | h
          · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega
          · exact h
          · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega
        subst hd; congr 1; omega)
  rw [card_product, card_range] at hle
  have hL : L.card * 2 ≤ n * n := by
    rw [card_product_filter_lt, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  exact (Nat.mul_le_mul_right 2 hle).trans hL

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.probabilistic := by
  classical
  intro k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) < ((k : ℝ) - 1) * 2 ^ k := by positivity
  have hbd (n : ℕ) : (Erdos1186.minMonoCount k n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]; positivity
    have hsum (g : Fin (n + 1) → Bool) : Erdos1186.monoCount k n (extC n g) =
        ∑ p ∈ aps (k - 1) n, if (∀ i < k, extC n g (p.1 + i * p.2) = extC n g p.1) then 1 else 0 := by
      unfold Erdos1186.monoCount aps; rw [← filter_filter, card_filter]
    have htot : (∑ g : Fin (n + 1) → Bool, Erdos1186.monoCount k n (extC n g)) * 2 ^ k ≤
        (aps (k - 1) n).card * (2 * 2 ^ (n + 1)) := by
      simp only [hsum]; rw [sum_comm, sum_mul]
      calc _ ≤ ∑ _p ∈ aps (k - 1) n, 2 * 2 ^ (n + 1) := sum_le_sum fun p hp => by
            simp only [aps, mem_filter, mem_product, mem_Icc] at hp
            rw [← card_filter]; exact mono_card n k p.1 p.2 hp.1.2.1 (by omega) hp.2
        _ = _ := by rw [sum_const, smul_eq_mul]
    have hmin : 2 ^ (n + 1) * Erdos1186.minMonoCount k n ≤ ∑ g : Fin (n + 1) → Bool, Erdos1186.monoCount k n (extC n g) := by
      simpa using sum_le_sum fun g (_ : g ∈ univ) => Erdos1186.minMonoCount_le k n (extC n g)
    have h1 : 2 ^ (n + 1) * (Erdos1186.minMonoCount k n * 2 ^ k) ≤ 2 ^ (n + 1) * ((aps (k - 1) n).card * 2) :=
      calc _ = (2 ^ (n + 1) * Erdos1186.minMonoCount k n) * 2 ^ k := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ hmin).trans htot
        _ = _ := by ring
    have hmb : Erdos1186.minMonoCount k n * 2 ^ k * (k - 1) ≤ n * n :=
      (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left h1 (by positivity))).trans
        (by rw [mul_right_comm]; exact aps_card (k - 1) n (by omega))
    have hR : (Erdos1186.minMonoCount k n : ℝ) * 2 ^ k * ((k : ℝ) - 1) ≤ (n : ℝ) * n := by
      have h' : ((Erdos1186.minMonoCount k n * 2 ^ k * (k - 1) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hmb
      simpa [Nat.cast_sub (by omega : 1 ≤ k)] using h'
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith
  exact liminf_le_of_le ⟨0, eventually_map.2 (.of_forall fun _ => by positivity)⟩ fun b hb =>
    let ⟨n, hn⟩ := hb.exists; hn.trans (hbd n)
