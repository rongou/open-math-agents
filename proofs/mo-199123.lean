import OMAStatements.S_mo_199123

open Finset Filter SimpleGraph Asymptotics

namespace OMA.Mo199123

open OMA.S_mo_199123

section Counting

variable {α : Type*} [DecidableEq α]

def badSets (P : Finset α → Prop) [DecidablePred P] (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter P

lemma splitBound (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) {U p : Finset α} (hp : ¬ P p) :
    (badSets P U).card ≤ (2 ^ p.card - 1) * (badSets P (U \ p)).card := by
  have h := Finset.card_le_card_of_injOn (s := badSets P U)
    (t := (p.powerset.erase p) ×ˢ (badSets P (U \ p))) (fun S => (S ∩ p, S \ p))
    (by
      intro S hS
      change S ∈ badSets P U at hS
      change (S ∩ p, S \ p) ∈ (p.powerset.erase p) ×ˢ (badSets P (U \ p))
      rw [badSets, mem_filter, mem_powerset] at hS
      rw [mem_product, mem_erase, mem_powerset, badSets, mem_filter, mem_powerset]
      refine ⟨⟨?_, inter_subset_right⟩, ?_, hP sdiff_subset hS.2⟩
      · intro he
        apply hp
        apply hP _ hS.2
        rw [← he]
        exact inter_subset_left
      · intro x hx
        rcases Finset.mem_sdiff.mp (show x ∈ S \ p from hx) with ⟨hxS, hxp⟩
        exact Finset.mem_sdiff.mpr ⟨hS.1 hxS, hxp⟩)
    (by
      intro S _ T _ hST
      have h₁ := congrArg Prod.fst hST
      have h₂ := congrArg Prod.snd hST
      change S ∩ p = T ∩ p at h₁
      change S \ p = T \ p at h₂
      ext x
      by_cases hx : x ∈ p
      · simpa [hx] using Finset.ext_iff.mp h₁ x
      · simpa [hx] using Finset.ext_iff.mp h₂ x)
  rwa [card_product, card_erase_of_mem (mem_powerset.mpr (Subset.rfl)), card_powerset] at h

variable [Fintype α]

lemma avoidBound (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) (m : ℕ)
    (hfind : ∀ U : Finset α, (univ \ U).card ≤ m → ∃ p ⊆ U, p.card ≤ 2 ∧ ¬ P p)
    (r : ℕ) (U : Finset α) (hU : (univ \ U).card + 2 * r ≤ m) :
    ((badSets P U).card : ℝ) ≤ (3 / 4 : ℝ)^r * 2^U.card := by
  induction r generalizing U with
  | zero =>
    simp only [pow_zero, one_mul]
    exact_mod_cast (show (badSets P U).card ≤ 2 ^ U.card by
      rw [← card_powerset]; exact card_filter_le _ _)
  | succ r ih =>
    obtain ⟨p, hpU, hp2, hp⟩ := hfind U (by omega)
    have hc₁ := card_sdiff_add_card_eq_card (subset_univ U)
    have hc₂ := card_sdiff_add_card_eq_card (subset_univ (U \ p))
    have hc₃ := card_sdiff_add_card_eq_card hpU
    have hi := ih (U \ p) (by omega)
    have hs : ((badSets P U).card : ℝ) ≤ ((2 ^ p.card - 1 : ℕ) : ℝ) * (badSets P (U \ p)).card := by
      exact_mod_cast splitBound P hP hp (U := U)
    have hcoef : ((2 ^ p.card - 1 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * 2 ^ p.card := by
      interval_cases (p.card) <;> norm_num
    calc
      _ ≤ ((3 / 4 : ℝ) * 2 ^ p.card) * ((3 / 4 : ℝ)^r * 2^(U \ p).card) :=
        hs.trans (mul_le_mul hcoef hi (by positivity) (by positivity))
      _ = (3 / 4 : ℝ)^(r + 1) * 2^U.card := by
        rw [← hc₃, pow_add, pow_succ]
        ring

lemma halfBound (m : ℕ) (hα : Fintype.card α = 2 * m + 1) :
    2 ^ Fintype.card α ≤ 2 * (((univ : Finset α).powerset.filter (fun S => S.card ≤ m)).card) := by
  let A := (univ : Finset α).powerset
  have hle : (A.filter (fun S => ¬ S.card ≤ m)).card ≤ (A.filter (fun S => S.card ≤ m)).card := by
    apply card_le_card_of_injOn (fun S : Finset α => (univ : Finset α) \ S)
    · intro S hS
      change S ∈ A.filter _ at hS
      change univ \ S ∈ A.filter _
      rw [mem_filter] at hS ⊢
      refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
      have h := card_sdiff_add_card_eq_card (subset_univ S)
      rw [card_univ, hα] at h
      omega
    · intro S _ T _ h
      change (univ : Finset α) \ S = univ \ T at h
      ext x
      have hx := Finset.ext_iff.mp h x
      have hnx : x ∉ S ↔ x ∉ T := by simpa using hx
      exact not_iff_not.mp hnx
  have h := card_filter_add_card_filter_not (s := A) (fun S => S.card ≤ m)
  have hA : A.card = 2 ^ Fintype.card α := by simp [A]
  change 2 ^ Fintype.card α ≤ 2 * (A.filter _).card
  omega

end Counting

lemma colMono {N k : ℕ} (c : Sym2 (Fin N) → Fin k) {I J : Finset (Fin k)} (h : I ⊆ J) :
    colourGraph c I ≤ colourGraph c J := by
  intro u v ha
  rcases (fromRel_adj (fun x y => c s(x, y) ∈ I) u v).mp ha with ⟨hne, hI⟩
  exact (fromRel_adj (fun x y => c s(x, y) ∈ J) u v).mpr
    ⟨hne, hI.imp (fun hi => h hi) (fun hi => h hi)⟩

lemma colAdj {N k : ℕ} (c : Sym2 (Fin N) → Fin k) {I : Finset (Fin k)} {u v : Fin N}
    (h : u ≠ v) (hc : c s(u, v) ∈ I) : (colourGraph c I).Adj u v :=
  (fromRel_adj (fun x y => c s(x, y) ∈ I) u v).mpr ⟨h, Or.inl hc⟩

lemma tinyPath {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (u v : Fin N) (U : Finset (Fin k))
    (hD : ¬ (colourGraph c (univ \ U)).Connected) :
    ∃ p ⊆ U, p.card ≤ 2 ∧ (colourGraph c p).Reachable u v := by
  classical
  have hcol {x y : Fin N} (hxy : x ≠ y)
      (hnot : ¬ (colourGraph c (univ \ U)).Reachable x y) : c s(x, y) ∈ U := by
    by_contra hn
    exact hnot ((colAdj c hxy (mem_sdiff.mpr ⟨mem_univ _, hn⟩)).reachable)
  by_cases huv : (colourGraph c (univ \ U)).Reachable u v
  · have hw : ∃ w, ¬ (colourGraph c (univ \ U)).Reachable u w := by
      by_contra! hh
      exact hD { preconnected := fun x y => (hh x).symm.trans (hh y), nonempty := ⟨u⟩ }
    obtain ⟨w, huw⟩ := hw
    have hvw : ¬ (colourGraph c (univ \ U)).Reachable v w := fun h => huw (huv.trans h)
    have hu : u ≠ w := by rintro rfl; exact huw (.refl _)
    have hv : v ≠ w := by rintro rfl; exact hvw (.refl _)
    refine ⟨{c s(u, w), c s(v, w)}, ?_, ?_, ?_⟩
    · simp [insert_subset_iff, hcol hu huw, hcol hv hvw]
    · exact card_insert_le _ _ |>.trans (by simp)
    · exact (colAdj c hu (by simp)).reachable.trans ((colAdj c hv (by simp)).reachable.symm)
  · have h : u ≠ v := by rintro rfl; exact huv (.refl _)
    exact ⟨{c s(u, v)}, by simpa using hcol h huv, by simp, (colAdj c h (by simp)).reachable⟩

lemma finiteColor (m N : ℕ) (hN : 0 < N)
    (hnum : (N : ℝ) * (3 / 4 : ℝ)^(m / 2) < 1 / 2)
    (c : Sym2 (Fin N) → Fin (2 * m + 1)) :
    ∃ I, I.card = m ∧ (colourGraph c I).Connected := by
  classical
  by_contra h
  let α := Fin (2 * m + 1)
  let U : Finset α := univ
  have hU : U.card = 2 * m + 1 := by simp [U, α]
  have hdisc (D : Finset α) (hD : D.card ≤ m) : ¬ (colourGraph c D).Connected := by
    intro hc
    obtain ⟨J, hDJ, _, hJ⟩ := exists_subsuperset_card_eq (subset_univ D) hD (show m ≤ U.card by omega)
    exact h ⟨J, hJ, hc.mono (colMono c hDJ)⟩
  let u : Fin N := ⟨0, hN⟩
  let P (v : Fin N) (S : Finset α) : Prop := ¬ (colourGraph c S).Reachable u v
  let B (v : Fin N) := badSets (P v) U
  have hbound (v : Fin N) : ((B v).card : ℝ) ≤ (3 / 4 : ℝ)^(m / 2) * 2^U.card := by
    refine avoidBound (P v) ?_ m ?_ (m / 2) U ?_
    · intro S T hs hp hr
      exact hp (hr.mono (colMono c hs))
    · intro W hW
      obtain ⟨p, hp, h₂, hr⟩ := tinyPath c u v W (hdisc _ hW)
      exact ⟨p, hp, h₂, fun hnp => hnp hr⟩
    · have hu : (univ \ U).card = 0 := by simp [U]
      omega
  let A := U.powerset.filter (fun S => S.card ≤ m)
  have hsub : A ⊆ (univ : Finset (Fin N)).biUnion B := by
    intro S hS
    have hs := (mem_filter.mp hS).2
    have hv : ∃ v, P v S := by
      by_contra hh
      have hr (v : Fin N) : (colourGraph c S).Reachable u v := by
        by_contra hn
        exact hh ⟨v, hn⟩
      exact hdisc S hs { preconnected := fun x y => (hr x).symm.trans (hr y), nonempty := ⟨u⟩ }
    obtain ⟨v, hv⟩ := hv
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨(mem_filter.mp hS).1, hv⟩⟩
  have hle : A.card ≤ ∑ v : Fin N, (B v).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hsum : (A.card : ℝ) ≤ ∑ v : Fin N, ((B v).card : ℝ) := by exact_mod_cast hle
  have hupper : (A.card : ℝ) ≤ (N : ℝ) * ((3 / 4 : ℝ)^(m / 2) * 2^U.card) := by
    apply hsum.trans
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (Fin N))) (fun v _ => hbound v))
  have hlower : (2 : ℝ)^U.card ≤ 2 * A.card := by
    have hh := halfBound (α := α) m (by simp [α])
    have hcard : Fintype.card α = U.card := by simp [U]
    rw [hcard] at hh
    exact_mod_cast hh
  have hlt : (N : ℝ) * (3 / 4 : ℝ)^(m / 2) * 2^U.card < 1 / 2 * 2^U.card := by
    exact mul_lt_mul_of_pos_right hnum (by positivity)
  rw [← mul_assoc] at hupper
  linarith

lemma rateBound (m N : ℕ) (hm : 24 ≤ m) (hN : 0 < N)
    (hlog : Real.log (N : ℝ) / (m : ℝ) < 1 / 24) :
    (N : ℝ) * (3 / 4 : ℝ)^(m / 2) < 1 / 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNexp : (N : ℝ) < Real.exp ((m : ℝ) / 24) := by
    rw [← Real.exp_log hNpos, Real.exp_lt_exp]
    linarith [(div_lt_iff₀ hmpos).mp hlog]
  have hexp : ∀ r : ℕ, (3 / 4 : ℝ)^r ≤ Real.exp (-(r : ℝ) / 4) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.cast_succ, show -((r : ℝ) + 1) / 4 = -(r : ℝ) / 4 + (-1 / 4) by ring, Real.exp_add]
      have hb : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        have hh := Real.one_sub_le_exp_neg (1 / 4 : ℝ)
        rw [show -(1 / 4 : ℝ) = -1 / 4 by ring] at hh
        linarith
      exact mul_le_mul ih hb (by positivity) (by positivity)
  have hr : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 3 * (m / 2) by omega)
  have hm' : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (N : ℝ) * Real.exp (-((m / 2 : ℕ) : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (hexp _) hNpos.le
    _ < Real.exp ((m : ℝ) / 24) * Real.exp (-((m / 2 : ℕ) : ℝ) / 4) :=
      mul_lt_mul_of_pos_right hNexp (Real.exp_pos _)
    _ ≤ Real.exp (-1) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hh

end OMA.Mo199123

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  intro n hn ht
  have hlog := ht.def (show (0 : ℝ) < 1 / 48 by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (24 : ℕ)] with m hm hlarge
  intro c
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : Real.log (n m : ℝ) / (m : ℝ) < 1 / 24 := by
    apply (div_lt_iff₀ hpos).2
    simp only [Real.norm_eq_abs, abs_of_nonneg hpos.le] at hm
    linarith [le_abs_self (Real.log (n m : ℝ))]
  exact OMA.Mo199123.finiteColor m (n m) (hn m) (OMA.Mo199123.rateBound m (n m) hlarge (hn m) hh) c