import OMAReductions.R_oeis_a361103_R1_H1_R1

-- Credit: @pRizz
-- Mathematical source: Nathan Myles Nichols, arXiv:2609.18054v5, Sections 5–8.

/-! The combinatorial part of the prime exchange at the A360519 greedy seed. -/

namespace OMA.R_oeis_a361103_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a361103

private theorem support_dvd {x y : ℕ} (hy : y ≠ 0) (h : x ∣ y) : Ker x ⊆ Ker y := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact hpp.mem_primeFactors ((Nat.dvd_of_mem_primeFactors hp).trans h) hy

private theorem support_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Ker (x * y) = Ker x ∪ Ker y := by
  exact Nat.primeFactors_mul hx hy

private theorem support_prime {p : ℕ} (hp : p.Prime) : Ker p = {p} :=
  hp.primeFactors

/-- At a full source whose predecessor is free or full, retain an outside
prime supplying overlap or novelty, respectively. -/
theorem protected_outside_factor {r : ℕ → ℕ} (hr : IsA360519 r) (S : Finset ℕ)
    {i : ℕ} (hi : 2 ≤ i)
    (hprev : S ∩ Ker (r (i-1)) = ∅ ∨ S ⊆ Ker (r (i-1))) :
    ∃ h ∈ Ker (r i), h ∉ S ∧
      ((S ∩ Ker (r (i-1)) = ∅ ∧ h ∈ Ker (r (i-1))) ∨
        (S ⊆ Ker (r (i-1)) ∧ h ∉ Ker (r (i-1)))) := by
  have hg := (hr.2.2 i hi).1
  rcases hprev with hfree | hfullPrev
  · obtain ⟨h, hh⟩ := hg.1
    obtain ⟨hf, hb⟩ := mem_inter.mp hh
    refine ⟨h, hf, ?_, Or.inl ⟨hfree, hb⟩⟩
    intro hS
    have he := mem_inter.mpr ⟨hS, hb⟩
    rw [hfree] at he
    exact notMem_empty _ he
  · obtain ⟨h, hf, hb⟩ := hg.2.2.1
    exact ⟨h, hf, fun hS => hb (hfullPrev hS), Or.inr ⟨hfullPrev, hb⟩⟩

/-- A smaller number with the exchanged support must already be selected.
This version keeps the local incidences explicit and does not require a
prime counting estimate. -/
theorem historical_proper_exchange {r : ℕ → ℕ} (hr : IsA360519 r) (S : Finset ℕ)
    {i d t ell h : ℕ} (hi : 2 ≤ i) (hS : 2 ≤ S.card)
    (hfull : S ⊆ Ker (r i)) (hD : d ∣ r i) (hd : d ≠ 0)
    (ht : t.Prime) (htS : t ∈ S) (hl : ell.Prime) (hlS : ell ∉ S)
    (hlMask : ell ∉ Ker (r (i-2)))
    (hdS : S ∩ Ker d = ∅) (hh : h ∈ Ker d)
    (hprotected : (S ∩ Ker (r (i-1)) = ∅ ∧ h ∈ Ker (r (i-1))) ∨
      (S ⊆ Ker (r (i-1)) ∧ h ∉ Ker (r (i-1))))
    (hsmall : t*d*ell < r i) :
    ∃ j < i, r j = t*d*ell ∧ (S ∩ Ker (r j)).Nonempty ∧ ¬ S ⊆ Ker (r j) := by
  have hg := (hr.2.2 i hi).1
  let w := t*d*ell
  have hK : Ker w = ({t} ∪ Ker d) ∪ {ell} := by
    unfold w
    rw [support_mul (mul_ne_zero ht.ne_zero hd) hl.ne_zero,
      support_mul ht.ne_zero hd, support_prime ht, support_prime hl]
  have hhit : (S ∩ Ker w).Nonempty := ⟨t, mem_inter.mpr ⟨htS, by simp [hK]⟩⟩
  have hproper : ¬ S ⊆ Ker w := by
    intro hsub
    have hint : S ⊆ {t} := by
      intro x hx
      have hxw := hsub hx
      rw [hK] at hxw
      rcases mem_union.mp hxw with hleft | hright
      · rcases mem_union.mp hleft with hsingle | hdiv
        · exact hsingle
        · have he := mem_inter.mpr ⟨hx,hdiv⟩
          rw [hdS] at he
          exact (notMem_empty _ he).elim
      · have he : x = ell := mem_singleton.mp hright
        exact (hlS (he ▸ hx)).elim
    have hle := card_le_card hint
    simp at hle
    omega
  have hfpos : r i ≠ 0 := (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hsmall))
  have hdIn : Ker d ⊆ Ker (r i) := support_dvd hfpos hD
  have havoid : Ker w ∩ Ker (r (i-2)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxw,hxm⟩ := mem_inter.mp hx
    rw [hK] at hxw
    rcases mem_union.mp hxw with hleft | hright
    · have hf : x ∈ Ker (r i) := by
        rcases mem_union.mp hleft with hsingle | hdiv
        · simpa only [mem_singleton.mp hsingle] using hfull htS
        · exact hdIn hdiv
      have he := mem_inter.mpr ⟨hf,hxm⟩
      rw [hg.2.1] at he
      exact notMem_empty _ he
    · exact hlMask ((mem_singleton.mp hright) ▸ hxm)
  have hlocal : (Ker w ∩ Ker (r (i-1))).Nonempty ∧
      ∃ z ∈ Ker w, z ∉ Ker (r (i-1)) := by
    have htW : t ∈ Ker w := by simp [hK]
    have hhW : h ∈ Ker w := by simp [hK, hh]
    rcases hprotected with ⟨hfree, hp⟩ | ⟨hprev, hp⟩
    · refine ⟨⟨h, mem_inter.mpr ⟨hhW,hp⟩⟩, t, htW, ?_⟩
      intro hx
      have he := mem_inter.mpr ⟨htS,hx⟩
      rw [hfree] at he
      exact notMem_empty _ he
    · exact ⟨⟨t, mem_inter.mpr ⟨htW,hprev htS⟩⟩, h, hhW, hp⟩
  have hseen : w ∈ (range i).image r := by
    by_contra! hnew
    exact (hr.2.2 i hi).2 w hsmall ⟨hlocal.1, havoid, hlocal.2, hnew⟩
  obtain ⟨j, hj, he⟩ := mem_image.mp hseen
  exact ⟨j, mem_range.mp hj, he, he.symm ▸ hhit, he.symm ▸ hproper⟩

/-- Replacing one new large prime by another preserves the number of large
prime factors when both are absent from the unchanged part. -/
theorem large_count_preserved {Y f w c d t removed inserted : ℕ}
    (hcsmall : ∀ a ∈ Ker c, a ≤ Y) (htsmall : t ≤ Y)
    (hR : Y < removed) (hI : Y < inserted)
    (hRd : removed ∉ Ker d) (hId : inserted ∉ Ker d)
    (hf : Ker f = (Ker c ∪ Ker d) ∪ {removed})
    (hw : Ker w = ({t} ∪ Ker d) ∪ {inserted}) :
    ((Ker f).filter (fun a => Y < a)).card =
      ((Ker w).filter (fun a => Y < a)).card := by
  have hcf : (Ker c).filter (fun a => Y < a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := mem_filter.mp hx
    exact (not_lt_of_ge (hcsmall x hh.1)) hh.2
  rw [hf, hw]
  classical
  simp only [filter_union, hcf, empty_union, filter_singleton, hR, hI, not_lt_of_ge htsmall,
    if_true, if_false]
  rw [union_singleton, union_singleton, card_insert_of_notMem, card_insert_of_notMem]
  · exact fun h => hId (mem_filter.mp h).1
  · exact fun h => hRd (mem_filter.mp h).1

/-- At a fixed destination, the target prime and the inserted prime determine
the outside cofactor. The full target part and removed prime finish reconstruction. -/
theorem reconstruct_source {w t ell c removed d₁ d₂ : ℕ} (ht : 0 < t) (hl : 0 < ell)
    (h₁ : w = t*d₁*ell) (h₂ : w = t*d₂*ell) :
    c*d₁*removed = c*d₂*removed := by
  have he := h₁.symm.trans h₂
  have : t*d₁ = t*d₂ := Nat.eq_of_mul_eq_mul_right hl he
  have hd := Nat.eq_of_mul_eq_mul_left ht this
  rw [hd]

/-- Equating outgoing and incoming fiber weights gives the finite
comparison for an arbitrary edge set, including parallel edges. -/
theorem weighted_comparison {E A B : Type*} [DecidableEq A] [DecidableEq B]
    (edges : Finset E) (sources : Finset A) (targets : Finset B)
    (src : E → A) (dst : E → B) (weight : E → ℝ) (lower upper : ℝ)
    (hs : ∀ e ∈ edges, src e ∈ sources) (ht : ∀ e ∈ edges, dst e ∈ targets)
    (hout : ∀ x ∈ sources, lower ≤ ∑ e ∈ edges.filter (fun e => src e = x), weight e)
    (hin : ∀ y ∈ targets, (∑ e ∈ edges.filter (fun e => dst e = y), weight e) ≤ upper) :
    lower * (sources.card : ℝ) ≤ upper * (targets.card : ℝ) := by
  have houtTotal := sum_le_sum hout
  have hinTotal := sum_le_sum hin
  rw [sum_fiberwise_of_maps_to hs] at houtTotal
  rw [sum_fiberwise_of_maps_to ht] at hinTotal
  simpa [mul_comm] using houtTotal.trans hinTotal

/-- The two smallest possible target primes give a uniform rational margin.
The chosen rounded constants also leave room for one percent of lost sources. -/
theorem rational_margin {p q : ℝ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (101/100 : ℝ) * ((3/10) / ((p-1)*(q-1))) <
      ((37/200) * (1/p + 1/q)) * (99/100) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp' : (1/2:ℝ) ≤ 1 - 1/p := by
    have h := (div_le_iff₀ hp0).mpr (show (1:ℝ) ≤ (1/2)*p by linarith)
    linarith
  have hq' : (2/3:ℝ) ≤ 1 - 1/q := by
    have h := (div_le_iff₀ hq0).mpr (show (1:ℝ) ≤ (1/3)*q by linarith)
    linarith
  have hmin : (5/3:ℝ) ≤ (1-1/p)*(q-1)+(1-1/q)*(p-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ q-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ p-1 by linarith)]
  have hrew : (1-1/p)*(q-1)+(1-1/q)*(p-1) =
      (1/p+1/q)*((p-1)*(q-1)) := by
    field_simp [hp0.ne', hq0.ne']
  have hprod : 0 < (p-1)*(q-1) := mul_pos (by linarith) (by linarith)
  rw [hrew] at hmin
  have he : (101/100 : ℝ) * ((3/10) / ((p-1)*(q-1))) =
      (303/1000 : ℝ) / ((p-1)*(q-1)) := by ring
  rw [he, div_lt_iff₀ hprod]
  nlinarith


private theorem sequence_injective {r : ℕ → ℕ} (hr : IsA360519 r) :
    Function.Injective r := by
  have aux : ∀ i j, i < j → r i ≠ r j := by
    intro i j hij he
    by_cases hj : 2 ≤ j
    · exact (hr.2.2 j hj).1.2.2.2 (mem_image.mpr ⟨i, mem_range.mpr hij, he⟩)
    · have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      simp [hi, hj', hr.1, hr.2.1] at he
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (aux i j h he).elim
  · exact h
  · exact (aux j i h he.symm).elim

private theorem sequence_eventually_large {r : ℕ → ℕ} (hr : IsA360519 r) (B : ℕ) :
    ∃ N, ∀ n > N, B < r n := by
  classical
  let inv := Function.invFun r
  have hInv : Function.LeftInverse inv r := Function.leftInverse_invFun (sequence_injective hr)
  refine ⟨(range (B+1)).sup inv, fun n hn => ?_⟩
  by_contra! h
  have hle := Finset.le_sup (s := range (B+1)) (f := inv) (mem_range.mpr (by omega : r n < B+1))
  rw [hInv n] at hle
  omega

private theorem sequence_pos {r : ℕ → ℕ} (hr : IsA360519 r) (i : ℕ) : 0 < r i := by
  by_cases h : 2 ≤ i
  · obtain ⟨p, hp⟩ := (hr.2.2 i h).1.1
    exact (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).2.2.bot_lt
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [hr.1]
    · simp [hr.2.1]

/-- Almost every full value at a large record has the arithmetic conditions
for prime exchanges, with either a free or full predecessor. -/
def H1 : Prop :=
  ∀ (r : ℕ → ℕ), IsA360519 r → ∀ {p q : ℕ}, p.Prime → q.Prime → p < q →
    let S : Finset ℕ := {p, q}
    (∀ i, r i ≠ p * q) →
    (∀ B, ∃ i > B, S ∩ Ker (r i) = ∅) →
    ∀ (C : ℕ) (c : ℝ), 0 < c → ∃ B : ℕ, ∀ n > B,
      (S ∩ Ker (r n)).Nonempty → (¬ S ⊆ Ker (r n)) →
      (∀ i < n, (S ∩ Ker (r i)).Nonempty → (¬ S ⊆ Ker (r i)) → r i < r n) →
      (∀ i ≤ n, r i ≤ r n ^ C) →
      c * (r n : ℝ) ≤
        (((range (n + 1)).filter (fun i => S ⊆ Ker (r i))).card : ℝ) *
          max 1 (Real.log (Real.log (r n : ℝ))) →
      let X := p * r n
      let Y := max q ⌊(Real.log (X : ℝ)) ^ (3 : ℕ)⌋₊
      let K := ⌊(max 1 (Real.log (Real.log (X : ℝ)))) ^ (4 : ℕ)⌋₊
      ∃ G : Finset ℕ,
        (99 / 100 : ℝ) * (((range (n + 1)).filter
          (fun i => S ⊆ Ker (r i))).card : ℝ) ≤ (G.card : ℝ) ∧
        ∀ i ∈ G, i ≤ n ∧ 2 ≤ i ∧ S ⊆ Ker (r i) ∧
          (S ∩ Ker (r (i - 1)) = ∅ ∨ S ⊆ Ker (r (i - 1))) ∧
          r i ≤ X ∧
          (∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧
            p ^ a * q ^ b ≤ K ∧ r i = p ^ a * q ^ b * d ∧ S ∩ Ker d = ∅) ∧
          4 ≤ ((Ker (r i)).filter (fun s => Y < s)).card ∧
          ∀ s ∈ Ker (r i), Y < s → ¬ s ^ 2 ∣ r i

/-- Pure arithmetic expansion of the prime exchange, for any finite list of
distinct good source values and bounded exclusion masks. There is no greedy
sequence in this hypothesis. -/
def H2 : Prop :=
  ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → ∀ C : ℕ,
    ∃ B : ℕ, ∀ X > B,
      let S : Finset ℕ := {p, q}
      let Y := max q ⌊(Real.log (X : ℝ)) ^ (3 : ℕ)⌋₊
      let K := ⌊(max 1 (Real.log (Real.log (X : ℝ)))) ^ (4 : ℕ)⌋₊
      ∀ (G D : Finset ℕ) (value mask keep : ℕ → ℕ),
        Set.InjOn value (G : Set ℕ) →
        (∀ i ∈ G, value i ≤ X ∧ 0 < mask i ∧ mask i ≤ X ^ C ∧
          keep i ∈ Ker (value i) ∧ keep i ∉ S ∧
          (∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧
            p ^ a * q ^ b ≤ K ∧ value i = p ^ a * q ^ b * d ∧ S ∩ Ker d = ∅) ∧
          4 ≤ ((Ker (value i)).filter (fun s => Y < s)).card ∧
          ∀ s ∈ Ker (value i), Y < s → ¬ s ^ 2 ∣ value i) →
        (∀ i ∈ G, ∀ a b d s t ell : ℕ,
          0 < a → 0 < b → 0 < d → p ^ a * q ^ b ≤ K →
          value i = p ^ a * q ^ b * d * s →
          S ∩ Ker d = ∅ → keep i ∈ Ker d →
          s.Prime → Y < s → s ∉ Ker d →
          t ∈ S → ell.Prime → Y < ell → ell ∉ Ker (mask i) → ell ∉ Ker d →
          3 * (p ^ a * q ^ b * s) < 4 * (t * ell) →
          t * ell < p ^ a * q ^ b * s → t * d * ell ∈ D) →
        (37 / 36 : ℝ) * (G.card : ℝ) ≤ (D.card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a361103_R1_H1_R1.H2 := by
  classical
  intro hgood harithmetic r hr p q hp hq hpq S hmiss hfree C c hc
  obtain ⟨B₁, hB₁⟩ := hgood r hr hp hq hpq hmiss hfree C c hc
  obtain ⟨B₂, hB₂⟩ := harithmetic hp hq hpq C
  obtain ⟨B₃, hB₃⟩ := sequence_eventually_large hr B₂
  refine ⟨1/100, by norm_num, max B₁ B₃, ?_⟩
  intro n hn hhit hproper hrecord hheight hcount
  let X := p * r n
  let Y := max q ⌊(Real.log (X : ℝ)) ^ (3 : ℕ)⌋₊
  let K := ⌊(max 1 (Real.log (Real.log (X : ℝ)))) ^ (4 : ℕ)⌋₊
  let F := (range (n+1)).filter (fun i => S ⊆ Ker (r i))
  let P := (range (n+1)).filter
    (fun i => (S ∩ Ker (r i)).Nonempty ∧ ¬ S ⊆ Ker (r i))
  let D := P.image r
  have hn₁ := (le_max_left B₁ B₃).trans_lt hn
  have hn₃ := (le_max_right B₁ B₃).trans_lt hn
  have hX : B₂ < X := (hB₃ n hn₃).trans_le (Nat.le_mul_of_pos_left _ hp.pos)
  obtain ⟨G, hG, hspec⟩ := hB₁ n hn₁ hhit hproper hrecord hheight hcount
  have hprot (i : ℕ) (hi : i ∈ G) :=
    protected_outside_factor hr S (hspec i hi).2.1 (hspec i hi).2.2.2.1
  let keep (i : ℕ) := if hi : i ∈ G then Classical.choose (hprot i hi) else 0
  have hkeep (i : ℕ) (hi : i ∈ G) :
      keep i ∈ Ker (r i) ∧ keep i ∉ S ∧
        ((S ∩ Ker (r (i-1)) = ∅ ∧ keep i ∈ Ker (r (i-1))) ∨
          (S ⊆ Ker (r (i-1)) ∧ keep i ∉ Ker (r (i-1)))) := by
    simpa only [keep, dif_pos hi] using Classical.choose_spec (hprot i hi)
  have hh (i : ℕ) (hi : i ∈ G) : r (i-2) ≤ X^C := by
    have hle : i-2 ≤ n := (Nat.sub_le _ _).trans (hspec i hi).1
    exact (hheight _ hle).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hp.pos) _)
  have hdata : ∀ i ∈ G, r i ≤ X ∧ 0 < r (i-2) ∧ r (i-2) ≤ X^C ∧
      keep i ∈ Ker (r i) ∧ keep i ∉ S ∧
      (∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧
        p ^ a * q ^ b ≤ K ∧ r i = p ^ a * q ^ b * d ∧ S ∩ Ker d = ∅) ∧
      4 ≤ ((Ker (r i)).filter (fun s => Y < s)).card ∧
      ∀ s ∈ Ker (r i), Y < s → ¬ s ^ 2 ∣ r i := by
    intro i hi
    obtain ⟨_, _, _, _, hmax, hpart, hlarge, hsq⟩ := hspec i hi
    have hk := hkeep i hi
    exact ⟨hmax, sequence_pos hr _, hh i hi, hk.1, hk.2.1, hpart, hlarge, hsq⟩
  have he : (37 / 36 : ℝ) * (G.card : ℝ) ≤ (D.card : ℝ) := by
    apply hB₂ X hX G D r (fun i => r (i-2)) keep (sequence_injective hr).injOn hdata
    intro i hi a b d s t ell _ _ hd _ hfactor hdisj hk _ _ _ htS hell hellY hellMask _ _ hlt
    have hellS : ell ∉ S := by
      intro hx
      have hle : ell ≤ q := by
        rcases (show ell=p ∨ ell=q by simpa [S] using hx) with rfl | rfl
        · exact hpq.le
        · rfl
      exact (not_le_of_gt hellY) (hle.trans (le_max_left _ _))
    have ht : t.Prime := by
      rcases (show t=p ∨ t=q by simpa [S] using htS) with rfl | rfl
      · exact hp
      · exact hq
    have hdiv : d ∣ r i := by
      rw [hfactor]
      exact (dvd_mul_left d (p^a * q^b)).trans (dvd_mul_right _ _)
    have hsmall : t*d*ell < r i := by
      rw [hfactor]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_lt_mul_of_pos_right hlt hd
    have hcard : 2 ≤ S.card := by simp [S, hpq.ne]
    obtain ⟨j, hj, hw, hhit', hproper'⟩ := historical_proper_exchange hr S
      (hspec i hi).2.1 hcard (hspec i hi).2.2.1 hdiv hd.ne' ht htS hell hellS
      hellMask hdisj hk (hkeep i hi).2.2 hsmall
    apply mem_image.mpr
    refine ⟨j, ?_, hw⟩
    exact mem_filter.mpr ⟨mem_range.mpr (hj.trans (Nat.lt_succ_of_le (hspec i hi).1)),
      hhit', hproper'⟩
  have hD : (D.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (Finset.card_image_le (s := P) (f := r))
  change (99 / 100 : ℝ) * (F.card : ℝ) ≤ (G.card : ℝ) at hG
  change (1 + 1/100 : ℝ) * (F.card : ℝ) ≤ (P.card : ℝ)
  have hF : 0 ≤ (F.card : ℝ) := by positivity
  linarith

end OMA.R_oeis_a361103_R1_H1_R1_H2_R1
