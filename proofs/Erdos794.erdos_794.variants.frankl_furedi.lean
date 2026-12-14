import FormalConjectures.ErdosProblems.«794»

/-!
Frankl-Furedi construction: vertices are base-6 numbers; a triple is an edge if, at the first
digit where its vertices are not all equal, the digits form one of 10 fixed triples of {0..5}.
Four vertices then span at most 2 edges (finite check `fin_chk`); counting via nested
residue classes and a geometric sum gives density 2/7 - eps.
This is a shortening of the incumbent proof: the construction, the digit lemmas (dig, deq, dne),
the decide-checked design DS/D10/fin_chk, the edge-count lower bound (F, Bk, hFc, disjointness,
geometric-sum estimates) are all reused from the incumbent. Changes: P uses card at most 1 (so the
image-card lemma needs no nonemptiness), the four-triple filter is bounded by split_ifs instead of
an insertion lemma, and the injectivity/uniformity arguments are compressed.
-/

open Finset Filter

namespace O794
private def DS : Finset (ℕ × ℕ × ℕ) :=
  {(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),(1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)}
private def D10 : Finset (Finset ℕ) := DS.image fun t => {t.1, t.2.1, t.2.2}
private def P (s : Finset ℕ) : Prop := s ∈ D10 ∨ #s ≤ 1
private instance : DecidablePred P := fun _ => by unfold P; infer_instance
private lemma fin_chk : ∀ w x y z : Fin 6, ¬(w = x ∧ x = y ∧ y = z) →
    (if P {w.1, x.1, y.1} then 1 else 0) + (if P {w.1, x.1, z.1} then 1 else 0) +
      (if P {w.1, y.1, z.1} then 1 else 0) + (if P {x.1, y.1, z.1} then 1 else 0) ≤ 2 := by decide
end O794

open O794

theorem OMA.solution : type_of% @Erdos794.erdos_794.variants.frankl_furedi := by
  classical
  let dig (j x : ℕ) := x / 6 ^ j % 6
  have dlt (j x : ℕ) : dig j x < 6 := Nat.mod_lt _ (by decide)
  have deq {i j x y : ℕ} (hij : i < j) (h : x % 6 ^ j = y % 6 ^ j) : dig i x = dig i y := by
    have k (u : ℕ) : dig i u = u % 6 ^ j / 6 ^ i % 6 := by
      rw [show 6 ^ j = 6 ^ i * 6 ^ (j - i) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 6 (by omega))]
    rw [k x, k y, h]
  have dne {x y : ℕ} (hxy : x ≠ y) : ∃ i, dig i x ≠ dig i y := by
    by_contra! hc
    have hmod (k : ℕ) : x % 6 ^ k = y % 6 ^ k := by
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih => rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih, show x / 6 ^ k % 6 = _ from hc k]
    have h1 : x < 6 ^ (x + y + 1) := (by omega : x < x + y + 1).trans (Nat.lt_pow_self (by decide))
    have h2 : y < 6 ^ (x + y + 1) := (by omega : y < x + y + 1).trans (Nat.lt_pow_self (by decide))
    have := hmod (x + y + 1); rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; exact hxy this
  have hDSc : #DS = 10 := by decide
  have hDSp : ∀ t ∈ DS, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 6 := by decide
  have hD10i : ∀ t ∈ DS, ∀ t' ∈ DS, ({t.1, t.2.1, t.2.2} : Finset ℕ) = {t'.1, t'.2.1, t'.2.2} → t = t' := by decide
  have hD10c : ∀ s ∈ D10, #s = 3 := by decide
  have hc3 : ∀ s ∈ DS, #({s.1, s.2.1, s.2.2} : Finset ℕ) = 3 := by decide
  have him1 {n : ℕ} {e : Finset (Fin n)} (f : Fin n → ℕ) (h : ∀ u ∈ e, ∀ v ∈ e, f u = f v) : #(e.image f) ≤ 1 :=
    card_le_one.2 (forall_mem_image.2 fun u hu => forall_mem_image.2 fun v hv => h u hu v hv)
  let H (n : ℕ) : Finset (Finset (Fin n)) := (powersetCard 3 (univ : Finset (Fin n))).filter fun e =>
    ∃ j, (∀ i < j, ∀ u ∈ e, ∀ v ∈ e, dig i u.1 = dig i v.1) ∧ e.image (fun u => dig j u.1) ∈ D10
  have hHu (n : ℕ) : ∀ e ∈ H n, #e = 3 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  intro ε hε
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 36 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop ⌈12 / ε⌉₊] with n hn
  refine ⟨H n, hHu n, ?_, ?_⟩
  · rintro ⟨S, hS, hk⟩
    obtain ⟨a, t, hat, rfl, ht⟩ := card_eq_succ.1 hS
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.1 ht
    simp only [mem_insert, mem_singleton, not_or] at hat; obtain ⟨hab, hac, had⟩ := hat
    set S : Finset (Fin n) := insert a {b, c, d} with hSd
    have hQ : ∃ i, ∃ u ∈ S, ∃ v ∈ S, dig i u.1 ≠ dig i v.1 :=
      let ⟨i, hi⟩ := dne (Fin.val_injective.ne hab); ⟨i, a, by simp [hSd], b, by simp [hSd], hi⟩
    set j0 := Nat.find hQ with hj0
    have hspec := Nat.find_spec hQ; rw [← hj0] at hspec
    let d0 (u : Fin n) := dig j0 u.1
    have hcl {e : Finset (Fin n)} (he : e ∈ H n) (heS : e ⊆ S) : P (e.image d0) := by
      obtain ⟨-, j, hag, him⟩ := mem_filter.mp he
      rcases lt_trichotomy j j0 with hlt | rfl | hgt
      · have hm := Nat.find_min hQ (hj0 ▸ hlt); push_neg at hm
        have := him1 (fun u => dig j u.1) fun u hu v hv => hm u (heS hu) v (heS hv)
        have := hD10c _ him; omega
      · exact Or.inl him
      · exact Or.inr (him1 d0 fun u hu v hv => hag j0 hgt u hu v hv)
    have hsub : (H n).filter (· ⊆ S) ⊆ ({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset (Fin n))).filter fun e => P (e.image d0) := by
      intro e he; obtain ⟨heH, heS⟩ := mem_filter.mp he; have he3 := hHu n e heH
      refine mem_filter.mpr ⟨?_, hcl heH heS⟩
      have hSc : #S = 4 := by rw [hSd, card_insert_of_notMem (by simp [hab, hac, had]), card_eq_three.2 ⟨b, c, d, hbc, hbd, hcd, rfl⟩]
      obtain ⟨m, hmS, hme⟩ := exists_mem_notMem_of_card_lt_card (by omega : #e < #S)
      have heq : e = S.erase m := eq_of_subset_of_card_le (fun u hu => mem_erase.2 ⟨fun h => hme (h ▸ hu), heS hu⟩)
        (by rw [card_erase_of_mem hmS, hSc, he3])
      rw [heq]; simp only [hSd, mem_insert, mem_singleton] at hmS
      rcases hmS with rfl | rfl | rfl | rfl <;>
        simp [hSd, erase_insert_eq_erase, erase_insert_of_ne, erase_eq_of_notMem, hab, hac, had, hbc, hbd, hcd]
    have h4 : #((({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset (Fin n)))).filter fun e => P (e.image d0)) ≤ 2 := by
      have hfc := fin_chk ⟨d0 a, dlt _ _⟩ ⟨d0 b, dlt _ _⟩ ⟨d0 c, dlt _ _⟩ ⟨d0 d, dlt _ _⟩ fun h => by
        simp only [Fin.mk.injEq] at h; obtain ⟨u, hu, v, hv, huv⟩ := hspec
        simp only [hSd, mem_insert, mem_singleton] at hu hv
        apply huv; change d0 u = d0 v
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
      simp only [filter_insert, filter_singleton, image_insert, image_singleton] at *
      split_ifs at hfc ⊢ <;> first | omega | simp [card_le_two]
    have := (card_le_card hsub).trans h4; omega
  · let F (j c p : ℕ) : Finset (Fin n) := univ.filter fun x => x.1 % 6 ^ j = c ∧ dig j x.1 = p
    have hFc (j c p : ℕ) (hc : c < 6 ^ j) (hp : p < 6) : n / 6 ^ (j + 1) ≤ #(F j c p) := by
      have hpos : 0 < 6 ^ j := by positivity
      have hval (k : ℕ) (hk : k < n / 6 ^ (j + 1)) : c + p * 6 ^ j + k * 6 ^ (j + 1) < n := by
        have := (Nat.le_div_iff_mul_le (by positivity)).1 hk; have : c + p * 6 ^ j < 6 ^ (j + 1) := by rw [pow_succ]; nlinarith
        nlinarith
      rcases Nat.eq_zero_or_pos (n / 6 ^ (j + 1)) with h0 | h0; · simp [h0]
      let g (k : ℕ) : Fin n := if h : k < n / 6 ^ (j + 1) then ⟨_, hval k h⟩ else ⟨0, by have := hval 0 h0; omega⟩
      have hform (k : ℕ) : c + p * 6 ^ j + k * 6 ^ (j + 1) = c + 6 ^ j * (p + 6 * k) := by rw [pow_succ]; ring
      simpa using card_le_card_of_injOn (s := range (n / 6 ^ (j + 1))) (t := F j c p) g
        (fun k hk => by
          rw [coe_range, Set.mem_Iio] at hk
          simp only [F, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, g, dif_pos hk, hform]
          exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc],
            by dsimp only [dig]; rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]⟩)
        (fun k hk k' hk' hkk => by
          rw [coe_range, Set.mem_Iio] at hk hk'; simp only [g, dif_pos hk, dif_pos hk', Fin.mk.injEq] at hkk
          exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 6 ^ (j + 1)) (by omega))
    let Bk (j c : ℕ) (t : ℕ × ℕ × ℕ) := (F j c t.1 ×ˢ F j c t.2.1 ×ˢ F j c t.2.2).image fun xyz => ({xyz.1, xyz.2.1, xyz.2.2} : Finset (Fin n))
    have hBi {j c : ℕ} {t : ℕ × ℕ × ℕ} {e : Finset (Fin n)} (he : e ∈ Bk j c t) :
        (∀ u ∈ e, u.1 % 6 ^ j = c) ∧ e.image (fun u => dig j u.1) = {t.1, t.2.1, t.2.2} ∧ e.Nonempty := by
      obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := mem_image.1 he
      simp only [mem_product, F, mem_filter, mem_univ, true_and] at hxyz
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := hxyz
      exact ⟨fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption,
        by simp [image_insert, *], ⟨x, by simp⟩⟩
    let I : Finset (Σ _ : ℕ, ℕ × (ℕ × ℕ × ℕ)) := (range D).sigma fun j => range (6 ^ j) ×ˢ DS
    let B (i : Σ _ : ℕ, ℕ × (ℕ × ℕ × ℕ)) := Bk i.1 i.2.1 i.2.2
    have hdisj : (I : Set _).PairwiseDisjoint B := by
      rintro ⟨j, c, t⟩ hi ⟨j', c', t'⟩ hi' hne
      simp only [I, coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio, coe_product, Set.mem_prod, mem_coe] at hi hi'
      rw [Function.onFun, disjoint_left]; intro e he he'
      obtain ⟨r1, i1, ⟨u0, hu0⟩⟩ := hBi he; obtain ⟨r2, i2, -⟩ := hBi he'
      have hjj : j = j' := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · have := him1 (fun u => dig j u.1) fun u hu v hv => deq hlt ((r2 u hu).trans (r2 v hv).symm)
          rw [i1, hc3 t hi.2.2] at this; omega
        · have := him1 (fun u => dig j' u.1) fun u hu v hv => deq hlt ((r1 u hu).trans (r1 v hv).symm)
          rw [i2, hc3 t' hi'.2.2] at this; omega
      subst hjj
      have hc' : c = c' := (r1 u0 hu0).symm.trans (r2 u0 hu0)
      have ht' : t = t' := hD10i t hi.2.2 t' hi'.2.2 (i1.symm.trans i2)
      exact hne (by rw [hc', ht'])
    have hsubH : I.biUnion B ⊆ H n := fun e he => by
      obtain ⟨⟨j, c, t⟩, hi, he⟩ := mem_biUnion.1 he
      simp only [I, mem_sigma, mem_range, mem_product] at hi
      obtain ⟨hres, himg, -⟩ := hBi he
      obtain ⟨⟨x, y, z⟩, -, rfl⟩ := mem_image.1 he
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_le_three.antisymm (by rw [← hc3 t hi.2.2, ← himg]; exact card_image_le)⟩,
        j, fun i hi u hu v hv => deq hi ((hres u hu).trans (hres v hv).symm), himg ▸ mem_image.2 ⟨t, hi.2.2, rfl⟩⟩
    have hc : ∑ j ∈ range D, 6 ^ j * 10 * (n / 6 ^ (j + 1)) ^ 3 ≤ #(H n) := by
      refine le_trans ?_ (card_le_card hsubH); rw [card_biUnion hdisj, sum_sigma]
      refine sum_le_sum fun j _ => ?_
      calc 6 ^ j * 10 * (n / 6 ^ (j + 1)) ^ 3 = ∑ _ ∈ range (6 ^ j) ×ˢ DS, (n / 6 ^ (j + 1)) ^ 3 := by
            rw [sum_const, card_product, card_range, hDSc, smul_eq_mul]
        _ ≤ ∑ p ∈ range (6 ^ j) ×ˢ DS, #(B ⟨j, p⟩) := sum_le_sum fun ⟨c, t⟩ hp => by
            rw [mem_product, mem_range] at hp; have hd := hDSp t hp.2
            have hbc : #(Bk j c t) = #(F j c t.1) * #(F j c t.2.1) * #(F j c t.2.2) := by
              rw [card_image_of_injOn, card_product, card_product, mul_assoc]
              rintro ⟨x, y, z⟩ hxyz ⟨x', y', z'⟩ hxyz' heq
              simp only [coe_product, Set.mem_prod, F, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hxyz hxyz'
              obtain ⟨⟨-, _⟩, ⟨-, _⟩, ⟨-, _⟩⟩ := hxyz; obtain ⟨⟨-, _⟩, ⟨-, _⟩, ⟨-, _⟩⟩ := hxyz'
              simp only [Finset.ext_iff, mem_insert, mem_singleton] at heq
              obtain h | h | h := (heq x').2 (.inl rfl) <;> obtain h' | h' | h' := (heq y').2 (.inr (.inl rfl)) <;>
                obtain h'' | h'' | h'' := (heq z').2 (.inr (.inr rfl)) <;> subst h h' h'' <;> first | rfl | omega
            show _ ≤ #(Bk j c t); rw [hbc, pow_succ, pow_two]
            exact Nat.mul_le_mul (Nat.mul_le_mul (hFc j c t.1 hp.1 (by omega)) (hFc j c t.2.1 hp.1 (by omega))) (hFc j c t.2.2 hp.1 hd.2.2)
    have hεn : 12 ≤ ε * n := by have : 12 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn); rw [div_le_iff₀ hε] at this; linarith
    have hcR : ∑ j ∈ range D, (6 : ℝ) ^ j * 10 * (((n / 6 ^ (j + 1) : ℕ) : ℝ)) ^ 3 ≤ ((H n).card : ℝ) := by exact_mod_cast hc
    have hsum : 10 * (n : ℝ) ^ 3 / 216 * ∑ j ∈ range D, ((1 : ℝ) / 36) ^ j - 30 * (n : ℝ) ^ 2 / 36 * ∑ j ∈ range D, ((1 : ℝ) / 6) ^ j ≤
        ∑ j ∈ range D, (6 : ℝ) ^ j * 10 * (((n / 6 ^ (j + 1) : ℕ) : ℝ)) ^ 3 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      have hteq : (6 : ℝ) ^ j * 10 * (((n : ℝ) / ((6 ^ (j + 1) : ℕ) : ℝ)) ^ 3 - 3 * ((n : ℝ) / ((6 ^ (j + 1) : ℕ) : ℝ)) ^ 2) =
          10 * (n : ℝ) ^ 3 / 216 * (1 / 36) ^ j - 30 * (n : ℝ) ^ 2 / 36 * (1 / 6) ^ j := by
        rw [show ((1 : ℝ) / 36) ^ j = 1 / ((6 : ℝ) ^ j) ^ 2 by rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num, one_div_pow]
        push_cast; rw [pow_succ]; field_simp; ring
      rw [← hteq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set a : ℝ := (n : ℝ) / ((6 ^ (j + 1) : ℕ) : ℝ); set m : ℝ := ((n / 6 ^ (j + 1) : ℕ) : ℝ)
      have hlt : a < m + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (n : ℝ) < ((n / 6 ^ (j + 1) * 6 ^ (j + 1) + 6 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_div_mul_add (a := n) (by positivity : 0 < 6 ^ (j + 1))
        push_cast at this ⊢; linarith
      rcases le_or_gt 1 a with h1 | h1
      · have := pow_le_pow_left₀ (by linarith : 0 ≤ a - 1) (by linarith : a - 1 ≤ m) 3; nlinarith
      · have : a ^ 3 - 3 * a ^ 2 ≤ 0 := by nlinarith [show 0 ≤ a by positivity]
        nlinarith [pow_nonneg (Nat.cast_nonneg (n / 6 ^ (j + 1)) : 0 ≤ m) 3]
    have g36 : ∑ j ∈ range D, ((1 : ℝ) / 36) ^ j = (1 - (1 / 36) ^ D) * (36 / 35) := by rw [geom_sum_eq (by norm_num)]; field_simp; ring
    have g6 : ∑ j ∈ range D, ((1 : ℝ) / 6) ^ j ≤ 6 / 5 := by
      rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]; linarith [show (0 : ℝ) ≤ (1 / 6) ^ D by positivity]
    rw [g36] at hsum
    have hHlow : (n : ℝ) ^ 3 / 21 * (1 - (1 / 36) ^ D) - (n : ℝ) ^ 2 ≤ ((H n).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left g6 (show 0 ≤ 30 * (n : ℝ) ^ 2 / 36 by positivity); nlinarith
    have hch : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by have := Nat.choose_le_pow_div (α := ℝ) 3 n; norm_num [Nat.factorial] at this; exact this
    rcases le_or_gt (2 / 7) ε with hbig | hsmall
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · have := mul_le_mul_of_nonneg_left hch (by linarith : 0 ≤ 2 / 7 - ε)
      have := mul_le_mul_of_nonneg_left hD.le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      have := mul_le_mul_of_nonneg_left hεn (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      nlinarith
