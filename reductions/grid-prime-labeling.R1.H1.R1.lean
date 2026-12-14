import OMAReductions.R_grid_prime_labeling_R1
import Mathlib

/-!
Place the labels in cyclic order around the perimeter. Starting the top row at
`t+1` gives rungs with sums `s = 2*t+1` or `2*n+s`. In the latter group
the rung labels differ by at most `2*n-s`, so the upper sum may be composite.
This extends the sufficient prime-pair construction of Berliner, Dean, Hook,
Marr, Mbirika and McBee, *Coprime and prime labelings of graphs*, JIS 19 (2016).
-/

namespace OMA.R_grid_prime_labeling_R1_H1_R1

open OMA.S_grid_prime_labeling

private theorem horizontal {n t r c : ℕ} (ht : t < n) (hc : c+1 < n) :
    let label (j : ℕ) := if r = 0 then t+j+1 else if j < t then t-j else 2*n+t-j
    (label c).Coprime (label (c+1)) := by
  have hcpr {a b : ℕ} (h : a = 1 ∨ b = 1 ∨ a+1 = b ∨ b+1 = a) : a.Coprime b := by
    rcases h with rfl | rfl | rfl | rfl <;> simp
  dsimp only
  split_ifs <;> apply hcpr <;> omega

theorem rung {n t c : ℕ} (ht : t < n) (hc : c < n)
    (hs : t = 0 ∨ (2*t+1).Prime) (hq : 2*n-(2*t+1) < (2*n+(2*t+1)).minFac) :
    (t+c+1).Coprime (if c < t then t-c else 2*n+t-c) := by
  by_contra hbad
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hp2 := hp.two_le
  by_cases hct : c < t
  · rw [if_pos hct] at hb
    have he : t+c+1+(t-c) = 2*t+1 := by omega
    have hd : p ∣ 2*t+1 := he ▸ dvd_add ha hb
    rcases hs with hzero | hprime
    · omega
    · have heq := (Nat.dvd_prime_two_le hprime hp2).mp hd
      have bound := Nat.le_of_dvd (by omega : 0 < t-c) hb
      omega
  · rw [if_neg hct] at hb
    have he : t+c+1+(2*n+t-c) = 2*n+(2*t+1) := by omega
    have hd : p ∣ 2*n+(2*t+1) := he ▸ dvd_add ha hb
    have hl := Nat.minFac_le_of_dvd hp2 hd
    have hdif : p ∣ (2*n+t-c)-(t+c+1) := Nat.dvd_sub hb ha
    have hu := Nat.le_of_dvd (by omega : 0 < (2*n+t-c)-(t+c+1)) hdif
    omega

/-- If the difference is an odd prime dividing the sum, it divides both labels. -/
private theorem prime_on_rung {a b p : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hgap : a+p = b) (hsum : p ∣ a+b) : ¬a.Coprime b := by
  have htwo : p ∣ 2*a := by
    have he : a+b-p = 2*a := by omega
    exact he ▸ Nat.dvd_sub hsum (dvd_refl p)
  have ha : p ∣ a := (hp.dvd_mul.mp htwo).resolve_left (by
    intro hd
    exact hne ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd))
  have hb : p ∣ b := hgap ▸ dvd_add ha (dvd_refl p)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hb

/-- Both arithmetic bounds are necessary for this perimeter ordering. -/
theorem cut_is_necessary {n t : ℕ} (ht : t < n)
    (hr : ∀ c < n, (t+c+1).Coprime (if c < t then t-c else 2*n+t-c)) :
    (t = 0 ∨ (2*t+1).Prime) ∧ 2*n-(2*t+1) < (2*n+(2*t+1)).minFac := by
  constructor
  · by_cases ht0 : t = 0
    · exact Or.inl ht0
    right
    by_contra hn
    let p := (2*t+1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp2 := hp.two_le
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 2*t+1) hn
    change p^2 ≤ 2*t+1 at hs
    have hpt : p ≤ t := by nlinarith only [hs, Nat.mul_le_mul_left p hp2]
    have hct : t-p < t := by omega
    have h := hr (t-p) (by omega)
    rw [if_pos hct, show t-(t-p) = p by omega] at h
    have hd : p ∣ (2*t+1)-p := Nat.dvd_sub (Nat.minFac_dvd _) (dvd_refl p)
    have ha : t+(t-p)+1 = (2*t+1)-p := by omega
    rw [ha] at h
    exact (hp.coprime_iff_not_dvd.mp h.symm) hd
  · by_contra! hbound
    let p := (2*n+(2*t+1)).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ 2*n+(2*t+1) := Nat.minFac_dvd _
    change p ≤ 2*n-(2*t+1) at hbound
    have hne : p ≠ 2 := by
      intro he
      rw [he] at hd
      omega
    have ph := hp.odd_of_ne_two hne
    obtain ⟨k,hk⟩ := ph
    let c := n-1-k
    have hc : c < n := by dsimp [c]; omega
    have ht' : ¬c < t := by dsimp [c]; omega
    have hg : t+c+1+p = 2*n+t-c := by dsimp [c]; omega
    have he : t+c+1+(2*n+t-c) = 2*n+(2*t+1) := by omega
    have hn := hr c hc
    rw [if_neg ht'] at hn
    exact prime_on_rung hp hne hg (he.symm ▸ hd) hn

/-- Exact arithmetic test for coprimality of every rung. -/
theorem rungs_iff {n t : ℕ} (ht : t < n) :
    (∀ c < n, (t+c+1).Coprime (if c < t then t-c else 2*n+t-c)) ↔
    (t = 0 ∨ (2*t+1).Prime) ∧ 2*n-(2*t+1) < (2*n+(2*t+1)).minFac :=
  ⟨cut_is_necessary ht, fun ⟨hs,hq⟩ _ hc => rung ht hc hs hq⟩

theorem labeling_of_cut {n t : ℕ} (ht : t < n)
    (hsum : t = 0 ∨ (2*t+1).Prime)
    (hmin : 2*n-(2*t+1) < (2*n+(2*t+1)).minFac) :
    ∃ f : Fin 2 × Fin n ≃ Fin (2*n), ∀ p q, gridAdj 2 n p q →
      ((f p).val+1).Coprime ((f q).val+1) := by
  let label (r c : ℕ) := if r = 0 then t+c+1 else if c < t then t-c else 2*n+t-c
  let position (p : Fin 2 × Fin n) : Fin (2*n) :=
    ⟨label p.1.val p.2.val-1, by
      have hc := p.2.isLt
      dsimp [label]
      split_ifs <;> omega⟩
  have inj : Function.Injective position := by
    rintro ⟨r,c⟩ ⟨s,d⟩ he
    have he' := congrArg Fin.val he
    change label r.val c.val-1 = label s.val d.val-1 at he'
    have hr := r.isLt
    have hs := s.isLt
    have hc := c.isLt
    have hd := d.isLt
    dsimp only [label] at he'
    have both : r.val = s.val ∧ c.val = d.val := by
      split_ifs at he' <;> constructor <;> omega
    exact Prod.ext (Fin.ext both.1) (Fin.ext both.2)
  let f := Equiv.ofBijective position ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp⟩)
  have evalLabel (r : Fin 2) (c : Fin n) : ((f (r,c)).val+1) = label r.val c.val := by
    change label r.val c.val-1+1 = _
    have hc := c.isLt
    dsimp only [label]
    split_ifs <;> omega
  refine ⟨f, ?_⟩
  rintro ⟨r,c⟩ ⟨s,d⟩ hadj
  rw [evalLabel, evalLabel]
  simp only [gridAdj] at hadj
  rcases hadj with ⟨rs,cd|dc⟩ | ⟨cd,rs|sr⟩
  · subst s
    rw [← cd]
    exact horizontal ht (by omega : c.val+1 < n)
  · subst s
    rw [← dc]
    exact (horizontal ht (by omega : d.val+1 < n)).symm
  · subst d
    have hr := r.isLt
    have hs := s.isLt
    rw [show r.val = 0 by omega, show s.val = 1 by omega]
    exact rung ht c.isLt hsum hmin
  · subst d
    have hr := r.isLt
    have hs := s.isLt
    rw [show s.val = 0 by omega, show r.val = 1 by omega]
    exact (rung ht c.isLt hsum hmin).symm

/-- Finite arithmetic certificates for rotating the perimeter. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 4096 → ∃ t < n,
  (t = 0 ∨ (2*t+1).Prime) ∧ 2*n-(2*t+1) < (2*n+(2*t+1)).minFac

/-- The remaining large widths, after removing every width admitting a good cut. -/
def H2 : Prop := ∀ n : ℕ, 4096 < n → (∀ t < n, (t = 0 ∨ (2*t+1).Prime) →
  (2*n+(2*t+1)).minFac ≤ 2*n-(2*t+1)) →
  ∃ f : Fin 2 × Fin n ≃ Fin (2*n), ∀ p q, gridAdj 2 n p q →
    ((f p).val+1).Coprime ((f q).val+1)

theorem main : H1 → H2 → OMA.R_grid_prime_labeling_R1.H1 := by
  intro hsmall htail n
  by_cases hn : n = 0
  · subst n
    exact OMA.R_grid_prime_labeling_R1.line_labeling 2 0 (Or.inr (by decide))
  by_cases hc : ∃ t < n, (t = 0 ∨ (2*t+1).Prime) ∧
      2*n-(2*t+1) < (2*n+(2*t+1)).minFac
  · obtain ⟨t,ht,hs,hq⟩ := hc
    exact labeling_of_cut ht hs hq
  · have hnlarge : 4096 < n := by
      by_contra! hl
      exact hc (hsmall n (by omega) hl)
    apply htail n hnlarge
    intro t ht hs
    by_contra! hq
    exact hc ⟨t,ht,hs,hq⟩

end OMA.R_grid_prime_labeling_R1_H1_R1
