import FormalConjectures.ErdosProblems.«560»

/-!
Erdős Problem 560, upper bound (EFRS78b, Nešetřil–Rödl).
The host graph is `K_{2h,b}`. Pigeonhole on triples (right vertex, colour, injection from `Fin n`
into its neighbours in that colour), sorted by (colour, injection), gives a monochromatic `K_{n,n}`;
Mathlib's Jensen inequality for `descFactorial` over the two colours bounds the number of triples.

Reused from the incumbent proof: the host graph `K_{2h,b}` transported to `Fin` and its edge count by
`encard_edgeSet_completeBipartiteGraph`; the double count of stars with both colours, balanced degrees
being the worst case; the reduction to `(n-1)(2h)_n < b (h)_n` and `4hb < 3n^3 2^n`;
`h = n^2/4 + n` with `b = p/d + 1`; the kernel check for `n < 39`; for `n ≥ 39` the induction on `k`
bounding `(2h)_k / (h)_k` by `2^k` times an exponential through `add_one_le_exp`, the numerical
bound `exp_one_lt_d9`, and the final comparison by `nlinarith`.
New: Jensen in place of the convexity lemma, injections and one two-coloured pigeonhole in place of
subsets and one argument per colour, the exponent `k^2/n^2`, and one choice of `b` for all `n`.
-/
open Finset SimpleGraph Nat Real

theorem OMA.solution : type_of% @Erdos560.erdos_560.variants.upper_bound := by
  classical
  intro n hn
  obtain ⟨h, b, hh, hp, hb⟩ : ∃ h b, n ≤ h ∧ (n - 1) * (2 * h).descFactorial n <
      h.descFactorial n * b ∧ 4 * h * b < 3 * n ^ 3 * 2 ^ n := by
    have hd := descFactorial_pos.2 (by omega : n ≤ n ^ 2 / 4 + n)
    refine ⟨n ^ 2 / 4 + n, _, by omega, Nat.lt_mul_div_succ _ hd, ?_⟩
    by_cases hs : n < 39
    · clear hd; interval_cases n <;> decide +kernel
    generalize hh : n ^ 2 / 4 + n = h at *
    have hm : 4 * h ≤ n ^ 2 + 4 * n := by omega
    obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, n ^ 2 * x = 1 ∧ 0 < x :=
      ⟨_, mul_inv_cancel₀ (by positivity), by positivity⟩
    have hb k (hk : k ≤ n) : (2 * h).descFactorial k ≤
        2 ^ k * h.descFactorial k * exp (k ^ 2 * x) := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨r, rfl⟩ := le.dest (by omega : k ≤ h)
        have hq : n ^ 2 ≤ 4 * r := by omega
        rify at hq
        push_cast [descFactorial_succ, show 2 * (k + r) - k = k + 2 * r by omega,
          Nat.add_sub_cancel_left]
        grw [ih (by omega), show (k + 1 : ℝ) ^ 2 * x = k ^ 2 * x + (2 * k + 1) * x by ring, exp_add,
          ← add_one_le_exp ((2 * k + 1) * x), show (k + 2 * r : ℝ) ≤ 2 * r * ((2 * k + 1) * x + 1) by
          nlinarith [mul_le_mul_of_nonneg_right hq x0.le]]
        apply le_of_eq
        ring
    refine lt_of_mul_lt_mul_right ?_ hd.le
    grw [mul_assoc, Nat.add_one_mul (_ / _), Nat.div_mul_le_self]
    nth_grw 1 [descFactorial_le n (by omega : h ≤ 2 * h), ← Nat.add_one_mul, Nat.sub_add_cancel hn]
    rify at hm hs hd ⊢
    grw [hb n le_rfl, hx, exp_one_lt_d9.le]
    nlinarith [mul_lt_mul_of_pos_right (by nlinarith : 4 * h * 2.7182818286 < 3 * (n : ℝ) ^ 2)
      (by positivity : 0 < (n : ℝ) * 2 ^ n * h.descFactorial n)]
  let e := (completeBipartiteGraph (Fin (2 * h)) (Fin b)).overFinIso rfl
  refine lt_of_le_of_lt (b := ((2 * h * b : ℕ) : ℝ)) (cast_le.2 (Nat.sInf_le ⟨_, _, (Set.ncard_congr' e.mapEdgeSet).symm.trans
    (by simp [Set.ncard, encard_edgeSet_completeBipartiteGraph]), fun R _ => ?_⟩))
    (by rify at *; linarith)
  let f v u := R.Adj (e (.inl u)) (e (.inr v))
  obtain ⟨⟨c, g⟩, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := n - 1)
    (fun x : Σ i : Fin b × Prop, Fin n ↪ {u // f i.1 u = i.2} => (x.1.2, x.2.trans (.subtype _))) (by
      simp only [Fintype.card_sigma, Fintype.sum_prod_type, Fintype.card_embedding_eq, Fintype.card_fin]
      refine (card_nsmul_le_sum _ _ (2 * h.descFactorial n) fun v _ => ?_).trans_lt' (by simp; linarith)
      have J := descPochhammer_eval_le_sum_descFactorial (by omega : n ≠ 0) (t := univ) (fun c => Fintype.card {u // f v u = c}) (fun _ => 1 / 2) (by simp) (by simp)
      rw [← mul_sum, ← mul_sum, ← cast_sum, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv _), Fintype.card_fin, show 1 / 2 * ((2 * h : ℕ) : ℝ) = h by simp, descPochhammer_eval_eq_descFactorial] at J
      rify at hh ⊢
      linarith [J (by linarith)])
  obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin n).trans_le (le_of_pred_lt hy))
  have k j := (mem_filter.1 (ht ⟨j, rfl⟩)).2
  have hk i j : R.Adj (e (.inl (g i))) (e (.inr (t j).1.1)) = c := by
    cases k j
    exact ((t j).2 i).2
  have I j l (hl : (t j).1.1 = (t l).1.1) : j = l :=
    t.injective (match t j, t l, hl, (k j).trans (k l).symm with
    | ⟨⟨v, c⟩, a⟩, ⟨⟨_, i⟩, d⟩, rfl, h => by
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      congr
      simpa [DFunLike.ext_iff, Subtype.ext_iff] using h)
  refine (em c).imp ?_ ?_ <;> refine fun hc => ⟨⟨⟨e ∘ Sum.map g fun j => (t j).1.1, ?_⟩,
    e.injective.comp (g.injective.sumMap I)⟩⟩ <;> rintro (i | i) (j | j) <;>
    simp [hk, hc, e.map_adj_iff, R.adj_comm (e (.inr _)) (e (.inl _))]
