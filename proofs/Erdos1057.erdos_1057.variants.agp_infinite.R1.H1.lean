import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

-- Credit: @FransDevelopment
/-!
Shorter proof of the van Emde Boas–Kruyswijk–Meshulam bound.
The original solver is marcusbuffett. A single induction chooses a value and
recurses on the uncovered characters. With t indices left, either there are
at most t characters, or t ≥ e and the exponential budget suffices.
-/

namespace Mesh1057
open Finset Real
open scoped Classical

private theorem cover {α β : Type*} [Fintype α] [DecidableEq β] (f : ℕ → α → β)
    (R : Finset β) (hR : R.Nonempty) {e : ℕ} (he : 0 < e)
    (hc : R.card ≤ e) (hf : ∀ i x, f i x ∈ R) (hn : e ≤ Fintype.card α)
    (T : Finset ℕ) (hT : (e:ℝ)*(1+log ((Fintype.card α:ℝ)/e)) ≤ T.card) :
    ∃ w : ℕ → β, (∀ i, w i ∈ R) ∧ ∀ x, ∃ i ∈ T, f i x = w i := by
  have hr : (0:ℝ) < e := by exact_mod_cast he
  have aux (U : Finset ℕ) (S : Finset α)
      (h : S.card ≤ U.card ∨ e ≤ U.card ∧
        (S.card:ℝ) ≤ e * exp ((U.card:ℝ)/e - 1)) :
      ∃ w : ℕ → β, (∀ i, w i ∈ R) ∧ ∀ x ∈ S, ∃ i ∈ U, f i x = w i := by
    induction U using Finset.induction_on generalizing S with
    | empty =>
      rw [card_empty] at h
      obtain ⟨b,hb⟩ := hR
      have : S = ∅ := card_eq_zero.mp (by omega)
      exact ⟨fun _ => b, fun _ => hb, by simp [this]⟩
    | @insert i U hi ih =>
      rw [card_insert_of_notMem hi] at h
      let F := fun b => S.filter fun x => f i x = b
      obtain ⟨b,hb,hm⟩ := exists_max_image R (fun y => (F y).card) hR
      have hfib : S.card ≤ e * (F b).card := calc
        _ = ∑ y ∈ R, (F y).card := by
          symm
          exact (sum_card_fiberwise_eq_card_filter S R (f i)).trans (by
            rw [filter_eq_self.mpr (fun x _ => hf i x)])
        _ ≤ ∑ _y ∈ R, (F b).card := sum_le_sum hm
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (F b).card hc
      obtain ⟨w,hw,hs⟩ := ih (S \ F b) (by
        rw [card_sdiff_of_subset (filter_subset _ _)]
        have lin (hl : S.card ≤ U.card + 1) : S.card - (F b).card ≤ U.card := by
          by_cases hz : (F b).card = 0
          · rw [hz, mul_zero] at hfib
            omega
          omega
        rcases h with h | ⟨hu,h⟩
        · exact Or.inl (lin h)
        rcases hu.eq_or_lt with heq | hu
        · rw [← heq, div_self hr.ne', sub_self, exp_zero, mul_one] at h
          exact Or.inl (lin (heq ▸ (show S.card ≤ e by exact_mod_cast h)))
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.cast_sub (show (F b).card ≤ S.card from card_filter_le _ _)]
        have hdiv : (S.card:ℝ)/e ≤ (F b).card :=
          (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact_mod_cast hfib)
        calc
          _ ≤ (S.card:ℝ)*exp (-1/e) := by
            have := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/(e:ℝ))) (Nat.cast_nonneg (α := ℝ) S.card)
            rw [mul_add, mul_one, ← mul_div_assoc, mul_neg_one, neg_div] at this
            linarith
          _ ≤ _ := (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by
            rw [mul_assoc, ← exp_add, Nat.cast_add_one]
            congr 2
            ring))
      refine ⟨Function.update w i b, fun j => ?_, fun x hx => ?_⟩
      · by_cases hj : j = i <;> simp [Function.update,hj,hb,hw]
      by_cases h : f i x = b
      · exact ⟨i, mem_insert_self .., by simpa using h⟩
      obtain ⟨j,hj,heq⟩ := hs x (mem_sdiff.mpr ⟨hx,by simp [F,h]⟩)
      exact ⟨j,mem_insert_of_mem hj,by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),heq]⟩
  have hn' : (e:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  have hl := log_nonneg ((one_le_div hr).mpr hn')
  have ht : (e:ℝ) ≤ T.card := by nlinarith
  have hl' := (log_le_iff_le_exp (div_pos (hr.trans_le hn') hr)).mp
    (show log ((Fintype.card α:ℝ)/e) ≤ (T.card:ℝ)/e - 1 by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith)
  simpa only [mem_univ, forall_true_left] using aux T univ
    (Or.inr ⟨by exact_mod_cast ht, by rw [card_univ, mul_comm]; exact (div_le_iff₀ hr).mp hl'⟩)

-- Character expansion adapted from marcusbuffett's original proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e56d127a8aa1cde512fb53182b3ee706ef405acf/proofs/Erdos1057.erdos_1057.variants.agp_infinite.R1.H1.lean
abbrev Dual (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ
def charHom {G : Type*} [CommGroup G] (ψ : Dual G) : G →* ℂ where
  toFun t := ψ (Additive.ofMul t)
  map_one' := ψ.map_zero_eq_one
  map_mul' x y := ψ.map_add_eq_mul _ _

private theorem davenport (G : Type) [CommGroup G] [Finite G] (T : Finset ℕ) (g : ℕ → G)
    (hT : (Monoid.exponent G:ℝ)*(1+log ((Nat.card G:ℝ)/(Monoid.exponent G:ℝ))) ≤ T.card) :
    ∃ I⊆T, I.Nonempty ∧ ∏ i∈I,g i=1 := by
  classical
  letI := Fintype.ofFinite G
  let e := Monoid.exponent G
  have hd : e ∣ Fintype.card G := Group.exponent_dvd_card
  have he : 0 < e := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  let R := Polynomial.nthRootsFinset e (1:ℂ)
  have hR : R.Nonempty := ⟨1,(Polynomial.mem_nthRootsFinset he _).mpr (one_pow _)⟩
  have hcard : R.card≤e := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e 1)
  let f (i : ℕ) (ψ : Dual G) := charHom ψ (g i)
  have hf (i : ℕ) (ψ : Dual G) : f i ψ∈R := by
    apply (Polynomial.mem_nthRootsFinset he _).mpr
    change (charHom ψ (g i)) ^ Monoid.exponent G = 1
    rw [←map_pow,Monoid.pow_exponent_eq_one,map_one]
  have hdim : Fintype.card (Dual G) = Nat.card G := by
    rw [Nat.card_eq_fintype_card,AddChar.card_eq]
    exact Fintype.card_congr Additive.ofMul.symm
  have hle : e ≤ Fintype.card (Dual G) := by
    rw [hdim,Nat.card_eq_fintype_card]; exact Nat.le_of_dvd Fintype.card_pos hd
  obtain ⟨w,hw,hcover⟩ := cover f R hR he hcard hf hle T (by rwa [hdim])
  have hnz (i : ℕ) : w i≠0 := by
    have eq := (Polynomial.mem_nthRootsFinset he _).mp (hw i)
    rintro hz
    simp [hz,zero_pow he.ne'] at eq
  let b (i : ℕ) := -(w i)⁻¹
  have kill (ψ : Dual G) : ∏ i∈T,(1+b i*f i ψ)=0 := by
    obtain ⟨i,hi,equal⟩ := hcover ψ
    exact prod_eq_zero hi (by simp [b,equal,hnz i])
  by_contra! hfree
  have orth (I : Finset ℕ) (hI : I∈T.powerset) :
      (∑ ψ : Dual G, ∏ i∈I,(b i*f i ψ)) = if I=∅ then (Fintype.card G:ℂ) else 0 := by
    by_cases hi : I=∅
    · simp [hi,hdim,Nat.card_eq_fintype_card]
    · have hg := hfree I (mem_powerset.mp hI) (nonempty_iff_ne_empty.mpr hi)
      have H (ψ : Dual G) : (∏ i∈I,f i ψ) = ψ (Additive.ofMul (∏ i∈I,g i)) :=
        (map_prod (charHom ψ) g I).symm
      simp_rw [prod_mul_distrib,H]
      rw [←mul_sum,AddChar.sum_apply_eq_ite]
      have h0 : Additive.ofMul (∏ i∈I,g i)≠0 := hg
      rw [if_neg h0,if_neg hi,mul_zero]
  have hall : (∑ ψ : Dual G, ∏ i∈T,(1+b i*f i ψ)) = (Fintype.card G:ℂ) := by
    simp_rw [prod_one_add]
    rw [sum_comm,sum_congr rfl orth]
    simp
  simp only [kill,sum_const_zero] at hall
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hall.symm
end Mesh1057


theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H1 := Mesh1057.davenport
