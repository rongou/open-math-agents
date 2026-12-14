import OMAStatements.S_mo_459343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459343.main := by
  intro a b c ha hb hc hab k
  obtain ⟨x0, y0, hx0, hy0, hxy⟩ : ∃ x0 y0 : ℕ, 0 < x0 ∧ 0 < y0 ∧ (a:ℤ) * x0 - b * y0 = c := by
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
    rw [Nat.Coprime.gcd_eq_one hab] at h1
    set s := Nat.gcdA a b
    set t := Nat.gcdB a b
    have hT : (0:ℤ) ≤ |(c:ℤ)*s| + |(c:ℤ)*t| := by positivity
    have ha' : (1:ℤ) ≤ a := by exact_mod_cast ha
    have hb' : (1:ℤ) ≤ b := by exact_mod_cast hb
    have e1 : (c:ℤ)*s + b*(|(c:ℤ)*s| + |(c:ℤ)*t| + 1) ≥ 1 := by
      nlinarith [neg_abs_le ((c:ℤ)*s), abs_nonneg ((c:ℤ)*t)]
    have e2 : -((c:ℤ)*t) + a*(|(c:ℤ)*s| + |(c:ℤ)*t| + 1) ≥ 1 := by
      nlinarith [neg_abs_le (-((c:ℤ)*t)), abs_neg ((c:ℤ)*t), abs_nonneg ((c:ℤ)*s)]
    refine ⟨((c:ℤ)*s + b*(|(c:ℤ)*s| + |(c:ℤ)*t| + 1)).toNat,
      (-((c:ℤ)*t) + a*(|(c:ℤ)*s| + |(c:ℤ)*t| + 1)).toNat, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      push_cast at h1
      linear_combination (-(c:ℤ)) * h1
  set N := ∏ j ∈ Finset.range k, (x0 + j*b) * (y0 + j*a) with hN
  have hNpos : 0 < N := Finset.prod_pos (fun j _ => Nat.mul_pos (by omega) (by omega))
  refine ⟨N, hNpos, ?_⟩
  let f : ℕ → ℕ × ℕ := fun j => (x0 + j*b, y0 + j*a)
  have finj : Function.Injective f := by
    intro i j hij
    simp only [f, Prod.mk.injEq] at hij
    have := hij.1
    have : i * b = j * b := by omega
    exact Nat.eq_of_mul_eq_mul_right hb this
  calc k = ((Finset.range k).image f).card := by
        rw [Finset.card_image_of_injective _ finj, Finset.card_range]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      simp only [f, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      refine ⟨⟨⟨?_, hNpos.ne'⟩, ⟨?_, hNpos.ne'⟩⟩, ?_⟩
      · exact (Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj))
      · exact (Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj))
      · push_cast
        linear_combination hxy
