import FormalConjectures.ErdosProblems.«302»
open Finset

-- Problem: Erdős Problem 302 — ii
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/302.lean:76 (declaration Erdos302.erdos_302.parts.ii)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Cambie's construction, for `N = 8 * m`: the odd numbers below `2 * m` together with
`4 * m + 1, ..., 8 * m` form a set of `5 * m` elements with no solution of `b * c = a * (c + b)`.

* if `4 * m < a`, then `b, c ≤ 8 * m` give `b * c ≤ 4 * m * (c + b) < a * (c + b)`;
* if `a` is odd and one of `b`, `c` is odd, the two sides have different parities (mod 2);
* if `a < 2 * m` and `4 * m < b, c`, then `2 * (b * c) ≥ (4 * m + 1) * (c + b) > 2 * a * (c + b)`.

Hence `5 * m ≤ f (8 * m)`, so `f N / N ≥ 5 / 8` along `N = 8 * m` and the ratio cannot tend
to `1 / 2`.
-/

theorem OMA.solution : type_of% @Erdos302.erdos_302.parts.ii := by
  intro f hf ht
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 (5 / 8) (by norm_num))
  set m := n + 1
  have k : ∀ a ∈ (range m).image (2 * · + 1) ∪ .Icc (4 * m + 1) (8 * m),
      0 < a ∧ a ≤ 8 * m ∧ (a % 2 = 1 ∧ a < 2 * m ∨ 4 * m < a) := by
    simp only [mem_union, mem_image, mem_range, mem_Icc]
    rintro a (⟨x, hx, rfl⟩ | h) <;> omega
  have := (hf (8 * m)).2 ⟨_, fun a h => mem_Icc.2 ⟨(k a h).1, (k a h).2.1⟩,
    fun a ha b hb c hc _ _ _ h => ?_, rfl⟩
  · rw [card_union_of_disjoint (disjoint_left.2 fun a h h' => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 h; simp at hx h'; omega),
      card_image_of_injective _ (fun x y h => by simpa using h), card_range,
      Nat.card_Icc] at this
    have h1 := hn (8 * m) (by omega)
    rw [div_lt_iff₀ (by positivity)] at h1
    have : (5 * m : ℝ) ≤ f (8 * m) := by exact_mod_cast (by omega : 5 * m ≤ f (8 * m))
    push_cast at h1
    linarith
  obtain ⟨hb0, hb8, hb⟩ := k b hb
  obtain ⟨hc0, hc8, hc⟩ := k c hc
  obtain ⟨ha0, -, ha⟩ := k a ha
  field_simp at h
  have h : b * c = a * (c + b) := by exact_mod_cast (by linarith : (b * c : ℚ) = a * (c + b))
  have := congrArg (· % 2) h
  simp [Nat.mul_mod, Nat.add_mod] at this
  rcases ha with ⟨ha, ha'⟩ | ha <;> rcases hb with ⟨hb, -⟩ | hb <;> rcases hc with ⟨hc, -⟩ | hc <;>
    simp_all <;> first | omega | nlinarith
