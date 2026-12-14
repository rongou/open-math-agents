import FormalConjectures.ErdosProblems.«1087»

namespace OMA.E1087L
open Finset
open scoped EuclideanGeometry Classical

private def C (K : ℕ) : Finset (ℕ × ℕ) := (Icc 1 K ×ˢ Icc 1 K).filter fun zy => zy.2 ≤ zy.1 ∧ Nat.Coprime zy.1 zy.2
private def D (K : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) := (C K).sigma fun zy => Icc 1 (K / zy.1) ×ˢ Icc 1 (K / zy.1)

private lemma D_card (K : ℕ) : (K : ℝ) ^ 2 / 8 * Real.log K ≤ ((D K).card : ℝ) := by
  let Pr := (Icc 1 K ×ˢ Icc 1 K).filter fun zy => zy.2 ≤ zy.1
  have hPr : ∑ zy ∈ Pr, ((zy.1 : ℝ) ^ 2)⁻¹ = ∑ z ∈ Icc 1 K, ((z : ℝ))⁻¹ := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun z hz => ?_
    rw [← sum_filter]; dsimp only; rw [sum_const, nsmul_eq_mul, show (Icc 1 K).filter (· ≤ z) = Icc 1 z by ext y; simp at hz ⊢; omega,
      Nat.card_Icc, Nat.add_sub_cancel]
    have hz0 : (z : ℝ) ≠ 0 := by have := (mem_Icc.1 hz).1; positivity
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have hPrC : ∑ zy ∈ Pr, ((zy.1 : ℝ) ^ 2)⁻¹ ≤ 2 * ∑ zy ∈ C K, ((zy.1 : ℝ) ^ 2)⁻¹ := by
    let ψ (zy : ℕ × ℕ) : ℕ × (ℕ × ℕ) := (Nat.gcd zy.1 zy.2, (zy.1 / Nat.gcd zy.1 zy.2, zy.2 / Nat.gcd zy.1 zy.2))
    let h (t : ℕ × (ℕ × ℕ)) : ℝ := ((t.1 : ℝ) ^ 2)⁻¹ * ((t.2.1 : ℝ) ^ 2)⁻¹
    have hinj : ∀ a ∈ Pr, ∀ b ∈ Pr, ψ a = ψ b → a = b := by
      rintro ⟨z, y⟩ - ⟨z', y'⟩ - he; simp only [ψ, Prod.mk.injEq] at he; obtain ⟨hg, h1, h2⟩ := he
      have e1 := Nat.div_mul_cancel (Nat.gcd_dvd_left z y); have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_right z y)
      rw [h1, hg, Nat.div_mul_cancel (Nat.gcd_dvd_left z' y')] at e1
      rw [h2, hg, Nat.div_mul_cancel (Nat.gcd_dvd_right z' y')] at e2; rw [← e1, ← e2]
    have hmaps : ∀ a ∈ Pr, ψ a ∈ Icc 1 K ×ˢ C K := by
      rintro ⟨z, y⟩ ha; simp only [Pr, mem_filter, mem_product, mem_Icc] at ha; obtain ⟨⟨⟨hz1, hzK⟩, hy1, hyK⟩, hyz⟩ := ha
      have gp := Nat.gcd_pos_of_pos_left y hz1; have gz := Nat.gcd_le_left y hz1; have gy := Nat.gcd_le_right z hy1
      simp only [ψ, C, mem_product, mem_filter, mem_Icc]
      exact ⟨⟨gp, gz.trans hzK⟩, ⟨⟨Nat.div_pos gz gp, (Nat.div_le_self _ _).trans hzK⟩,
        Nat.div_pos gy gp, (Nat.div_le_self _ _).trans hyK⟩, Nat.div_le_div_right hyz, Nat.coprime_div_gcd_div_gcd gp⟩
    have hw : ∀ a ∈ Pr, ((a.1 : ℝ) ^ 2)⁻¹ = h (ψ a) := by
      rintro ⟨z, y⟩ -; simp only [h, ψ]
      conv_lhs => rw [(Nat.mul_div_cancel' (Nat.gcd_dvd_left z y)).symm]
      push_cast; rw [mul_pow, mul_inv]
    have hisq : ∑ g ∈ Icc 1 K, ((g : ℝ) ^ 2)⁻¹ ≤ 2 := by
      rw [show Icc 1 K = Ioo 0 (K + 1) by ext; simp; omega]; simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (K + 1)
    calc ∑ zy ∈ Pr, ((zy.1 : ℝ) ^ 2)⁻¹ = ∑ zy ∈ Pr, h (ψ zy) := sum_congr rfl hw
      _ = ∑ t ∈ Pr.image ψ, h t := (sum_image hinj).symm
      _ ≤ ∑ t ∈ Icc 1 K ×ˢ C K, h t := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmaps) fun _ _ _ => by positivity
      _ = (∑ g ∈ Icc 1 K, ((g : ℝ) ^ 2)⁻¹) * ∑ zy ∈ C K, ((zy.1 : ℝ) ^ 2)⁻¹ := by
          rw [sum_product, sum_mul]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
      _ ≤ 2 * ∑ zy ∈ C K, ((zy.1 : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hisq (sum_nonneg fun _ _ => by positivity)
  have hharm : Real.log K ≤ ∑ z ∈ Icc 1 K, ((z : ℝ))⁻¹ := by
    have h := log_add_one_le_harmonic K; rw [harmonic_eq_sum_Icc] at h; push_cast at h
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact (Real.log_le_log (by exact_mod_cast hK) (by linarith)).trans h
  have hc : (D K).card = ∑ zy ∈ C K, (K / zy.1) ^ 2 := by
    unfold D; rw [card_sigma]; exact sum_congr rfl fun _ _ => by rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  have h3 : (K : ℝ) ^ 2 / 4 * ∑ zy ∈ C K, ((zy.1 : ℝ) ^ 2)⁻¹ ≤ ((D K).card : ℝ) := by
    rw [hc, mul_sum]; push_cast
    refine sum_le_sum fun zy hzy => ?_
    simp only [C, mem_filter, mem_product, mem_Icc] at hzy; obtain ⟨⟨⟨hz1, hzK⟩, -⟩, -⟩ := hzy
    have hq := Nat.div_pos hzK hz1; have hlt := Nat.lt_div_mul_add (a := K) hz1
    have key' : (K : ℝ) ≤ 2 * ((K / zy.1 : ℕ) : ℝ) * zy.1 := by exact_mod_cast (show K ≤ 2 * (K / zy.1) * zy.1 by nlinarith)
    have hz' : (0 : ℝ) < zy.1 := by exact_mod_cast hz1
    rw [show (K : ℝ) ^ 2 / 4 * ((zy.1 : ℝ) ^ 2)⁻¹ = (K : ℝ) ^ 2 / (4 * (zy.1 : ℝ) ^ 2) by field_simp, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 2 / 8 by positivity]

private noncomputable def ι (a : ℤ × ℤ) : ℝ² := !₂[(a.1 : ℝ), (a.2 : ℝ)]
private lemma ι_inj : Function.Injective ι := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; simp [ι] at h0 h1; rw [h0, h1]

private def v1 (s : Σ _ : ℕ × ℕ, ℕ × ℕ) : ℤ × ℤ := ((s.1.1 : ℤ) * s.2.2 + (s.2.1 : ℤ) * s.1.2, (s.1.2 : ℤ) * s.2.2 - (s.2.1 : ℤ) * s.1.1)
private def v2 (s : Σ _ : ℕ × ℕ, ℕ × ℕ) : ℤ × ℤ := ((s.1.1 : ℤ) * s.2.2 - (s.2.1 : ℤ) * s.1.2, (s.1.2 : ℤ) * s.2.2 + (s.2.1 : ℤ) * s.1.1)
private noncomputable def G (K : ℕ) : Finset ℝ² := (Ico (0 : ℤ) (8 * K) ×ˢ Ico (0 : ℤ) (8 * K)).image ι
private def T (K : ℕ) := (Ico (2 * K : ℤ) (4 * K) ×ˢ Ico (2 * K : ℤ) (4 * K)) ×ˢ D K ×ˢ (Ico (6 * K : ℤ) (8 * K) ×ˢ Ico (6 * K : ℤ) (8 * K))
private noncomputable def Φ (t : (ℤ × ℤ) × (Σ _ : ℕ × ℕ, ℕ × ℕ) × (ℤ × ℤ)) := (ι t.1, ι (t.1 + v1 t.2.1), ι (t.1 + v2 t.2.1), ι t.2.2)
private noncomputable def F (t : (ℤ × ℤ) × (Σ _ : ℕ × ℕ, ℕ × ℕ) × (ℤ × ℤ)) : Finset ℝ² := {(Φ t).1, (Φ t).2.1, (Φ t).2.2.1, (Φ t).2.2.2}

private lemma memD {K : ℕ} {s : Σ _ : ℕ × ℕ, ℕ × ℕ} (hs : s ∈ D K) :
    1 ≤ s.1.2 ∧ s.1.2 ≤ s.1.1 ∧ Nat.Coprime s.1.1 s.1.2 ∧ 1 ≤ s.2.1 ∧ 1 ≤ s.2.2 ∧
    s.2.1 * s.1.1 ≤ K ∧ s.2.2 * s.1.1 ≤ K ∧ s.2.1 * s.1.2 ≤ K ∧ s.1.2 * s.2.2 ≤ K := by
  obtain ⟨⟨z, y⟩, ⟨x, w⟩⟩ := s; simp only [D, C, mem_sigma, mem_filter, mem_product, mem_Icc] at hs
  obtain ⟨⟨⟨⟨hz1, _⟩, hy1, _⟩, hyz, hcop⟩, ⟨hx1, hxK⟩, hw1, hwK⟩ := hs
  have e1 := (Nat.mul_le_mul_right z hxK).trans (Nat.div_mul_le_self K z)
  have e2 := (Nat.mul_le_mul_right z hwK).trans (Nat.div_mul_le_self K z)
  exact ⟨hy1, hyz, hcop, hx1, hw1, e1, e2, (Nat.mul_le_mul_left x hyz).trans e1, ((Nat.mul_le_mul_right w hyz).trans_eq (mul_comm _ _)).trans e2⟩

private lemma G_card (K : ℕ) : (G K).card ≤ 64 * K ^ 2 :=
  card_image_le.trans (by simp only [card_product, Int.card_Ico, show (8 * (K : ℤ) - 0).toNat = 8 * K by omega]; nlinarith)

private lemma main_bd (K : ℕ) : (K : ℝ) ^ 6 * Real.log K ≤ 128 * (Erdos1087.degenerateCount (G K) : ℝ) := by
  have F_mem {t} (ht : t ∈ T K) : F t ∈ ((G K).powersetCard 4).filter Erdos1087.HasRepeatedDistance := by
    obtain ⟨⟨p1, p2⟩, ⟨⟨z, y⟩, ⟨x, w⟩⟩, ⟨q1, q2⟩⟩ := t
    simp only [T, mem_product, mem_Ico] at ht; obtain ⟨⟨⟨hp1, hp1'⟩, hp2, hp2'⟩, hs, ⟨hq1, hq1'⟩, hq2, hq2'⟩ := ht
    obtain ⟨hy1, hyz, -, hx1, hw1, e1, e2, e3, e4⟩ := memD hs; dsimp only at *
    have i1 : (1 : ℤ) ≤ y := by exact_mod_cast hy1
    have i2 : (y : ℤ) ≤ z := by exact_mod_cast hyz
    have i3 : (1 : ℤ) ≤ x := by exact_mod_cast hx1
    have i4 : (1 : ℤ) ≤ w := by exact_mod_cast hw1
    have j1 : (x : ℤ) * z ≤ K := by exact_mod_cast e1
    have j2 : (z : ℤ) * w ≤ K := by rw [mul_comm]; exact_mod_cast e2
    have j3 : (x : ℤ) * y ≤ K := by exact_mod_cast e3
    have j4 : (y : ℤ) * w ≤ K := by exact_mod_cast e4
    have k1 : (1 : ℤ) ≤ x * z := by nlinarith
    have k2 : (1 : ℤ) ≤ z * w := by nlinarith
    have k3 : (1 : ℤ) ≤ x * y := by nlinarith
    have k4 : (1 : ℤ) ≤ y * w := by nlinarith
    let a := ι (p1, p2); let b := ι ((p1, p2) + v1 ⟨(z, y), (x, w)⟩); let c := ι ((p1, p2) + v2 ⟨(z, y), (x, w)⟩); let d := ι (q1, q2)
    have hne : ∀ u v : ℤ × ℤ, u ≠ v → ι u ≠ ι v := fun _ _ h => ι_inj.ne h
    have hab : a ≠ b := hne _ _ fun h => by have := congrArg Prod.fst h; simp [v1] at this; linarith
    have hac : a ≠ c := hne _ _ fun h => by have := congrArg Prod.snd h; simp [v2] at this; linarith
    have had : a ≠ d := hne _ _ fun h => by have := congrArg Prod.fst h; simp at this; omega
    have hbc : b ≠ c := hne _ _ fun h => by have := congrArg Prod.fst h; simp [v1, v2] at this; linarith
    have hbd : b ≠ d := hne _ _ fun h => by have := congrArg Prod.fst h; simp [v1] at this; linarith
    have hcd : c ≠ d := hne _ _ fun h => by have := congrArg Prod.fst h; simp [v2] at this; linarith
    have h4 : ({a, b, c, d} : Finset ℝ²).card = 4 := by rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd] <;> simp [*]
    have hd : dist a b = dist a c := by
      have di (u v : ℤ × ℤ) : dist (ι u) (ι v) = Real.sqrt ((((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 : ℤ)) : ℝ) := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [ι, Real.dist_eq, sq_abs]
      rw [di, di]; congr 2; simp only [v1, v2, Prod.mk_add_mk]; ring
    have hrep : Erdos1087.HasRepeatedDistance {a, b, c, d} := by
      unfold Erdos1087.HasRepeatedDistance distinctDistances distanceSet; rw [h4, show Nat.choose 4 2 = 6 by rfl]
      have hsub : ({a, b, c, d} : Finset ℝ²).offDiag.image (fun pair => dist pair.1 pair.2) ⊆ {dist a b, dist a d, dist b c, dist b d, dist c d} := by
        intro r hr; simp only [mem_image, mem_offDiag, mem_insert, mem_singleton] at hr ⊢
        obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩ := hr
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> simp_all [dist_comm]
      have := card_le_card hsub
      have : ({dist a b, dist a d, dist b c, dist b d, dist c d} : Finset ℝ).card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))))
      omega
    have box (u : ℤ × ℤ) (h1 : 0 ≤ u.1) (h2 : u.1 < 8 * K) (h3 : 0 ≤ u.2) (h4 : u.2 < 8 * K) : ι u ∈ G K :=
      mem_image_of_mem _ (by simp only [mem_product, mem_Ico]; omega)
    simp only [mem_filter, mem_powersetCard, F, Φ, insert_subset_iff, singleton_subset_iff]
    refine ⟨⟨⟨box _ ?_ ?_ ?_ ?_, box _ ?_ ?_ ?_ ?_, box _ ?_ ?_ ?_ ?_, box _ ?_ ?_ ?_ ?_⟩, h4⟩, hrep⟩ <;>
      simp only [v1, v2, Prod.fst_add, Prod.snd_add] <;> linarith
  have hΦ : Set.InjOn Φ (T K) := by
    rintro ⟨p, ⟨⟨z, y⟩, ⟨x, w⟩⟩, q⟩ ht ⟨p', ⟨⟨z', y'⟩, ⟨x', w'⟩⟩, q'⟩ ht' he
    simp only [Φ, Prod.mk.injEq] at he; obtain ⟨h1, h2, h3, h4⟩ := he
    have hp := ι_inj h1; have hq := ι_inj h4; subst hp hq
    have h2' := add_left_cancel (ι_inj h2); have h3' := add_left_cancel (ι_inj h3)
    simp only [v1, v2, Prod.mk.injEq] at h2' h3'; simp only [T, mem_coe, mem_product] at ht ht'
    obtain ⟨hy1, hyz, hcop, hx1, -, -, -, -, -⟩ := memD ht.2.1; obtain ⟨-, -, hcop', -, -, -, -, -, -⟩ := memD ht'.2.1
    dsimp only at *
    have a1 : x * y = x' * y' := by exact_mod_cast (by linarith : (x : ℤ) * y = x' * y')
    have a2 : z * w = z' * w' := by exact_mod_cast (by linarith : (z : ℤ) * w = z' * w')
    have a3 : x * z = x' * z' := by exact_mod_cast (by linarith : (x : ℤ) * z = x' * z')
    have hx : x = x' := by
      have g1 : Nat.gcd (x * y) (x * z) = x := by rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
      have g2 : Nat.gcd (x' * y') (x' * z') = x' := by rw [Nat.gcd_mul_left, hcop'.symm.gcd_eq_one, mul_one]
      rw [← g1, ← g2, a1, a3]
    subst hx; have hy := Nat.eq_of_mul_eq_mul_left hx1 a1; have hz := Nat.eq_of_mul_eq_mul_left hx1 a3; subst hy hz
    have hw := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le hy1 hyz) a2; subst hw; rfl
  have hTle : (T K).card ≤ 256 * Erdos1087.degenerateCount (G K) := by
    refine (card_le_mul_card_image (T K) (f := F) 256 fun S hS => ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card fun S hS => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hS; exact F_mem ht))
    obtain ⟨t0, -, rfl⟩ := mem_image.1 hS; have hc : (F t0).card ≤ 4 := card_le_four
    calc #{a ∈ T K | F a = F t0} ≤ (F t0 ×ˢ F t0 ×ˢ F t0 ×ˢ F t0).card :=
          card_le_card_of_injOn Φ (fun t ht => by rw [mem_coe, mem_filter] at ht; rw [mem_coe, ← ht.2]; simp [F, mem_product])
            (hΦ.mono fun t ht => (mem_filter.1 (mem_coe.1 ht)).1)
      _ ≤ 256 := by
          rw [card_product, card_product, card_product]
          exact (Nat.mul_le_mul hc (Nat.mul_le_mul hc (Nat.mul_le_mul hc hc))).trans (by norm_num)
  have hTc : (T K).card = 16 * K ^ 4 * (D K).card := by
    simp only [T, card_product, Int.card_Ico, show (4 * (K : ℤ) - 2 * K).toNat = 2 * K by omega,
      show (8 * (K : ℤ) - 6 * K).toNat = 2 * K by omega]; ring
  rw [hTc] at hTle
  have h1' : 16 * (K : ℝ) ^ 4 * (D K).card ≤ 256 * (Erdos1087.degenerateCount (G K) : ℝ) := by exact_mod_cast hTle
  nlinarith [mul_le_mul_of_nonneg_left (D_card K) (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ) ^ 4)]

end OMA.E1087L

open OMA.E1087L in
open scoped EuclideanGeometry Classical in
theorem OMA.solution : type_of% @Erdos1087.erdos_1087.variants.lower := by
  show (fun n : ℕ => (n : ℝ) ^ 3 * Real.log n) =O[Filter.atTop] fun n : ℕ => (Erdos1087.f n : ℝ)
  refine Asymptotics.isBigO_iff.2 ⟨2 ^ 33, Filter.eventually_atTop.2 ⟨65536, fun n hn => ?_⟩⟩
  have hn1 : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set K := Nat.sqrt (n / 64)
  have hK1 := Nat.sqrt_le' (n / 64); have hK2 := Nat.lt_succ_sqrt' (n / 64)
  have hK3 : 32 ≤ K := Nat.le_sqrt'.2 (by omega)
  have hn64 := Nat.lt_div_mul_add (a := n) (by norm_num : 0 < 64)
  have hGn : (G K).card ≤ n := by have := G_card K; have := Nat.div_mul_le_self n 64; nlinarith
  obtain ⟨Q, hGQ, hQ⟩ := Infinite.exists_superset_card_eq (G K) n hGn
  have hdc : (Erdos1087.degenerateCount (G K) : ℝ) ≤ Erdos1087.f n := by
    have h1 : Erdos1087.degenerateCount (G K) ≤ Erdos1087.degenerateCount Q :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powersetCard_mono hGQ))
    have h2 := Erdos1087.degenerateCount_le_f Q; rw [hQ] at h2; exact_mod_cast h1.trans h2
  have hk : (32 : ℝ) ≤ K := by exact_mod_cast hK3
  have hk2 : (n : ℝ) ≤ 256 * (K : ℝ) ^ 2 := by exact_mod_cast (show n ≤ 256 * K ^ 2 by nlinarith)
  have hlog : Real.log n ≤ 4 * Real.log K := by
    have l1 := Real.log_le_log (by linarith) hk2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l1
    have l2 : 2 * Real.log 256 ≤ Real.log n := by rw [← Real.log_rpow (by norm_num)]; exact Real.log_le_log (by positivity) (by norm_num; linarith)
    push_cast at l1; linarith
  have hpow : (n : ℝ) ^ 3 ≤ 256 ^ 3 * (K : ℝ) ^ 6 := (pow_le_pow_left₀ (by positivity) hk2 3).trans_eq (by ring)
  calc (n : ℝ) ^ 3 * Real.log n ≤ (256 ^ 3 * (K : ℝ) ^ 6) * (4 * Real.log K) := mul_le_mul hpow hlog hlogn (by positivity)
    _ = 256 ^ 3 * 4 * ((K : ℝ) ^ 6 * Real.log K) := by ring
    _ ≤ 256 ^ 3 * 4 * (128 * (Erdos1087.degenerateCount (G K) : ℝ)) := mul_le_mul_of_nonneg_left (main_bd K) (by norm_num)
    _ ≤ 2 ^ 33 * (Erdos1087.f n : ℝ) := by nlinarith
