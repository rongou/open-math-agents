import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1
import Mathlib.Combinatorics.Pigeonhole

/-! Transfer density to a word cube by averaging translated digit sums. -/

namespace Erdos142DigitTransfer

open Erdos142 Filter Finset

/-- From reduction R1 of Erdős 142 lower R1.H2 (credit @NicholasWierenga). -/
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- From reduction R1 of Erdős 142 lower R1.H2 (credit @NicholasWierenga). -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

end Erdos142DigitTransfer

open Erdos142DigitTransfer Erdos142 Filter Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1.H2 := by
  classical
  intro k hk ε hε n
  filter_upwards [eventually_ge_atTop (n * k)] with j hj
  intro hd
  let N : ℕ := 2 ^ j
  have hN : n * k ≤ N := hj.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  obtain ⟨B, hB, hf, hc⟩ := extremizer (k := k) (by omega) N
  let digits (w : Fin n → Fin k) := ∑ i, (w i).val
  have bound (w : Fin n → Fin k) : digits w ≤ N := by
    apply le_trans _ hN
    calc
      digits w ≤ ∑ _ : Fin n, k := Finset.sum_le_sum fun i _ => (w i).isLt.le
      _ = _ := by simp
  let P := (univ : Finset (Fin n → Fin k)) ×ˢ B
  let f (p : (Fin n → Fin k) × ℕ) := p.2 + (N - digits p.1)
  have maps : ∀ p ∈ P, f p ∈ Icc 1 (2*N) := by
    intro p hp
    have hb := mem_Icc.mp (hB (mem_product.mp hp).2)
    simp only [f, mem_Icc]
    omega
  have hnpos : 0 < N := by dsimp [N]; positivity
  have hb : ε * (N : ℝ) ≤ B.card := by
    rw [hc]
    simpa [N] using (le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ j)).mp hd
  obtain ⟨t, _, ht⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => (1:ℝ)) maps (nonempty_Icc.mpr (by omega))
    (b := ε / 2 * (k:ℝ)^n) (by
      simp [P, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (k:ℝ)^n)])
  let F := P.filter fun p => f p = t
  let A := F.image Prod.fst
  have spec {w : Fin n → Fin k} (hw : w ∈ A) :
      ∃ x ∈ B, x + (N - digits w) = t := by
    obtain ⟨⟨v,x⟩, hp, rfl⟩ := mem_image.mp hw
    exact ⟨x, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  refine ⟨A, ?_, ?_⟩
  · have inj : Set.InjOn Prod.fst (F : Set ((Fin n → Fin k) × ℕ)) := by
      rintro ⟨u,x⟩ hx ⟨v,y⟩ hy (e : u = v)
      subst v
      have ex : x + (N - digits u) = t := (mem_filter.mp hx).2
      have ey : y + (N - digits u) = t := (mem_filter.mp hy).2
      congr 1
      omega
    rw [show A.card = F.card from card_image_of_injOn inj]
    simpa [F] using ht
  · intro S w hS
    by_contra! hall
    let line (a : Fin k) := fun i => if i ∈ S then a else w i
    have dl (a : Fin k) : digits (line a) = S.card * a.val + ∑ i ∈ Sᶜ, (w i).val := by
      unfold digits
      rw [← sum_add_sum_compl S]
      have hs : (∑ i ∈ S, ((line a) i).val) = ∑ _i ∈ S, a.val :=
        sum_congr rfl fun i hi => by simp [line, hi]
      have hh : (∑ i ∈ Sᶜ, ((line a) i).val) = ∑ i ∈ Sᶜ, (w i).val :=
        sum_congr rfl fun i hi => by simp [line, Finset.mem_compl.mp hi]
      rw [hs, hh]
      simp
    let z : Fin k := ⟨0, by omega⟩
    obtain ⟨b, _, eb⟩ := spec (hall z)
    apply no_positive_step (by omega : 1 < k) hf
    refine ⟨b, S.card, card_pos.mpr hS, ?_⟩
    intro i hi
    let a : Fin k := ⟨i,hi⟩
    obtain ⟨x,hx,ex⟩ := spec (hall a)
    change b + (N - digits (line z)) = t at eb
    change x + (N - digits (line a)) = t at ex
    have ba := bound (line a)
    have bz := bound (line z)
    rw [dl] at ba bz eb ex
    simp [z] at bz eb
    simp [a, Nat.mul_comm S.card] at ba ex
    have eqx : b + i * S.card = x := by omega
    exact eqx ▸ hx
