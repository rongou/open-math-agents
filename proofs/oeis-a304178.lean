import OMAStatements.S_oeis_a304178

/-
Crux: for every type α, every N : ℕ with 0 < N, and every word
w : ℕ → α satisfying w (N - 1) = w 0, there exists v : ℕ → Bool
such that Pal N v and, for every p : ℕ, Period N v p ↔ Period N w p.
-/

open OMA.S_oeis_a304178
open Finset Polynomial

namespace A304178Proof

private theorem period_mono {α : Type*} {N M p : ℕ} {w : Word α}
    (h : Period N w p) (hm : M ≤ N) : Period M w p :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

private theorem period_mod {α : Type*} {N p : ℕ} {w : Word α}
    (h : Period N w p) (hp : 0 < p) (i : ℕ) (hi : i < N) :
    w i = w (i % p) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have he : i - p + p = i := by omega
      calc
        w i = w (i - p) := by simpa only [he] using h (i-p) (by omega)
        _ = w ((i - p) % p) := ih _ (by omega) (by omega)
        _ = w (i % p) := by rw [← Nat.add_mod_right, he]

private theorem period_of_mod {α : Type*} {N p : ℕ} {w : Word α}
    (h : ∀ i < N, w i = w (i % p)) : Period N w p := by
  intro i hi
  rw [h (i+p) hi, h i (by omega : i < N), Nat.add_mod_right]

private theorem extend_divisor {α : Type*} {N M p d : ℕ} {w : Word α}
    (hp : 0 < p) (hd : 0 < d) (hmp : p ≤ M) (hdv : d ∣ p)
    (h : Period N w p) (h' : Period M w d) : Period N w d := by
  apply period_of_mod
  intro i hi
  rw [period_mod h hp i hi, period_mod h' hd (i % p) (by
    exact lt_of_lt_of_le (Nat.mod_lt _ hp) hmp), Nat.mod_mod_of_dvd _ hdv]

-- Removing the last p letters preserves p and replaces q by q - p.
private theorem fine_wilf {α : Type*} (p q N : ℕ) (w : Word α)
    (hp : 0 < p) (hq : 0 < q) (hN : p + q - p.gcd q ≤ N)
    (P : Period N w p) (Q : Period N w q) : Period N w (p.gcd q) := by
  by_cases he : p = q
  · subst q
    simpa using P
  by_cases hql : q < p
  · rw [Nat.gcd_comm]
    exact fine_wilf q p N w hq hp (by rwa [Nat.gcd_comm, Nat.add_comm]) Q P
  have hlt : p < q := by omega
  have hg : p.gcd q = p.gcd (q-p) := by
    have hs : q - p + p = q := by omega
    calc
      p.gcd q = p.gcd (q-p+p) := by rw [hs]
      _ = p.gcd (q-p) := Nat.gcd_add_self_right _ _
  have hgd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left _ hp
  have hgle : p.gcd q ≤ q-p := Nat.le_of_dvd (by omega) (hg ▸ Nat.gcd_dvd_right _ _)
  have H : Period (N-p) w (q-p) := by
    intro i hi
    have e : i + (q-p) + p = i+q := by omega
    calc
      w (i+(q-p)) = w (i+q) := by
        symm
        simpa only [e] using P (i+(q-p)) (by omega : i+(q-p)+p<N)
      _ = w i := Q i (by omega)
  have R := fine_wilf p (q-p) (N-p) w hp (by omega)
    (by rw [← hg]; omega) (period_mono P (Nat.sub_le _ _)) H
  rw [← hg] at R
  exact extend_divisor hp hgd (by omega) (Nat.gcd_dvd_left _ _) P R
termination_by (p+q, p)
decreasing_by all_goals omega

private theorem later_period {α : Type*} {N p q : ℕ} {w : Word α}
    (hp : p ≤ q) (h : Period N w p) :
    Period N w q ↔ Period (N-p) w (q-p) := by
  have e (i : ℕ) : i+(q-p)+p=i+q := by omega
  constructor
  · intro H i hi
    have t := h (i+(q-p)) (by omega)
    rw [e] at t
    exact t.symm.trans (H i (by omega))
  · intro H i hi
    have t := h (i+(q-p)) (by omega)
    rw [e] at t
    exact t.trans (H i (by omega))

private theorem period_congr {α : Type*} {N p : ℕ} {u v : Word α}
    (h : ∀ i < N, u i = v i) : Period N u p ↔ Period N v p := by
  constructor <;> intro H i hi
  · rw [← h _ hi, ← h i (by omega)]
    exact H i hi
  · rw [h _ hi, h i (by omega)]
    exact H i hi

private theorem pal_from_prefix {b p : ℕ} {v : Word Bool}
    (P : Period (b+p) v p) (U : Pal b v)
    (G : ∀ i, b ≤ i → i < p → v (b+p-1-i) = v i) :
    Pal (b+p) v := by
  intro i hi
  by_cases h : i < b
  · have e : b+p-1-i = (b-1-i)+p := by omega
    rw [e, P _ (by omega), U _ h]
  · by_cases h' : p ≤ i
    · have j : b+p-1-i < b := by omega
      have e : b-1-(b+p-1-i) = i-p := by omega
      have f : i-p+p=i := by omega
      have h1 := U _ j
      rw [e] at h1
      have h2 := P (i-p) (by omega)
      rw [f] at h2
      exact h1.symm.trans h2.symm
    · exact G i (by omega) (by omega)

private def pad (b p : ℕ) (u : Word Bool) (c : Bool) : Word Bool :=
  fun i => if i < b then u i else if p ≤ i then u (i-p) else c

private theorem pad_prefix {b p : ℕ} {u : Word Bool} {c : Bool} {i : ℕ}
    (hi : i < b) : pad b p u c i = u i := by simp [pad, hi]

private theorem pad_period {b p : ℕ} {u : Word Bool} {c : Bool} (h : b ≤ p) :
    Period (b+p) (pad b p u c) p := by
  intro i hi
  have hb : i < b := by omega
  simp [pad, hb, show ¬ i+p < b by omega, show p ≤ i+p by omega]

private theorem pad_pal {b p : ℕ} {u : Word Bool} {c : Bool} (h : b ≤ p)
    (U : Pal b u) : Pal (b+p) (pad b p u c) := by
  apply pal_from_prefix (pad_period h)
  · intro i hi
    simpa only [pad_prefix hi, pad_prefix (show b-1-i < b by omega)] using U i hi
  · intro i hbi hip
    have h₁ : ¬ (b+p-1-i < b) := by omega
    have h₂ : ¬ (p ≤ b+p-1-i) := by omega
    simp [pad, h₁, h₂, show ¬ (i < b) by omega, show ¬ (p ≤ i) by omega]

private theorem pad_large_period {b p q : ℕ} {u : Word Bool} {c : Bool}
    (hbq : b < q) (hqp : q < p) (H : Period (b+p) (pad b p u c) q) :
    ∀ i < b, u i = c := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have E := H i (by omega)
    rw [pad_prefix hi] at E
    by_cases hh : i+q < p
    · simpa [pad, show ¬ (i+q < b) by omega, show ¬ (p ≤ i+q) by omega] using E.symm
    · have hlt : i+q-p < i := by omega
      have he : u (i+q-p) = u i := by
        simpa [pad, show ¬ (i+q < b) by omega, show p ≤ i + q by omega] using E
      exact he.symm.trans (ih _ hlt (by omega))

private theorem proper_divisor_bound {d p : ℕ} (hd : d ∣ p) (h : d < p) : 2*d ≤ p := by
  obtain ⟨k,hk⟩ := hd
  have : 2 ≤ k := by
    by_contra! h'
    interval_cases k <;> simp [*] at * <;> omega
  nlinarith

private theorem divisor_spacing {d e p : ℕ} (hd : 0 < d) (he : 0 < e)
    (hd' : d < p) (he' : e < p) (D : d ∣ p) (E : e ∣ p) (hed : e ≤ d) :
    d + 2*e - d.gcd e ≤ p := by
  by_cases hde : d = e
  · subst e
    simp only [Nat.gcd_self]
    have := proper_divisor_bound D hd'
    omega
  obtain ⟨k,hk⟩ := D
  obtain ⟨l,hl⟩ := E
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp [*] at * <;> omega
  have hl2 : 2 ≤ l := by
    by_contra! h
    interval_cases l <;> simp [*] at * <;> omega
  by_cases hk3 : 3 ≤ k
  · have : 3*d ≤ p := by nlinarith
    omega
  have hk' : p = 2*d := by
    have : k = 2 := by omega
    subst k
    omega
  by_cases hl4 : 4 ≤ l
  · have : 4*e ≤ p := by nlinarith
    omega
  have hl' : p = 3*e := by
    have hne : l ≠ 2 := by
      intro h
      subst l
      omega
    have : l = 3 := by omega
    subst l
    omega
  have hdiv (a : ℕ) : (d-e) ∣ a * (d-e) := dvd_mul_left _ _
  have D' : (d-e) ∣ d := by
    convert hdiv 3 using 1 <;> omega
  have E' : (d-e) ∣ e := by
    convert hdiv 2 using 1 <;> omega
  have hle : d-e ≤ d.gcd e := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) (Nat.dvd_gcd D' E')
  omega

private theorem pad_divisor_gt_gap {b p d : ℕ} {u : Word Bool} {c : Bool}
    (hb : 0 < b) (hbp : b < p) (hd : 0 < d)
    (H : Period (b+p) (pad b p u c) d) (hn : ∃ i < b, u i ≠ c) :
    p-b < d := by
  by_contra! hd'
  obtain ⟨i,hi,hn⟩ := hn
  let j := b + (i + d - b % d) % d
  have hj : b ≤ j ∧ j < p := by
    have := Nat.mod_lt (i+d-b%d) hd
    dsimp [j]
    omega
  have hm : j % d = i % d := by
    dsimp [j]
    have e : b + ((i+d-b%d)%d) ≡ i+d [MOD d] := by
      have h₁ : b ≡ b%d [MOD d] := (Nat.mod_mod _ _).symm
      have h₂ : (i+d-b%d)%d ≡ i+d-b%d [MOD d] := Nat.mod_mod (i+d-b%d) d
      have he : b%d+(i+d-b%d)=i+d := by have := Nat.mod_lt b hd; omega
      simpa only [he] using h₁.add h₂
    exact e.trans (Nat.add_mod_right _ _)
  apply hn
  calc
    u i = pad b p u c i := (pad_prefix hi).symm
    _ = pad b p u c (i%d) := period_mod H hd _ (by omega)
    _ = pad b p u c j := by rw [period_mod H hd j (by omega), hm]
    _ = c := by simp [pad, show ¬ (j < b) by omega, show ¬ (p ≤ j) by omega]

-- If both constant fillings had shorter periods, the common prefix would
-- transfer a common divisor period across the gap and force the fillings equal.
private theorem good_padding {b p : ℕ} {u : Word Bool}
    (hb : 0 < b) (hbp : b < p) :
    ∃ c : Bool, ∀ q : ℕ, 0 < q → q < p → ¬ Period (b+p) (pad b p u c) q := by
  classical
  let a := u 0
  by_cases h : ∀ q : ℕ, 0 < q → q < p → ¬ Period (b+p) (pad b p u (!a)) q
  · exact ⟨!a,h⟩
  push_neg at h
  obtain ⟨q,hq,hqp,H⟩ := h
  have ha : a ≠ !a := by cases a <;> decide
  have hqb : q ≤ b := by
    by_contra! hh
    exact ha (pad_large_period hh hqp H 0 hb)
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdP : d ∣ p := Nat.gcd_dvd_left _ _
  have hdb : d ≤ b := le_trans (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hqb
  have Hd : Period (b+p) (pad b p u (!a)) d :=
    fine_wilf _ _ _ _ (by omega) hq (by omega) (pad_period (by omega)) H
  have hgD : p-b < d := pad_divisor_gt_gap hb hbp hd Hd ⟨0,hb,ha⟩
  have hnon : ∃ i < b, u i ≠ a := by
    refine ⟨b-d, by omega, ?_⟩
    have h := Hd (b-d) (by omega)
    have he : b-d+d=b := by omega
    rw [he, pad_prefix (show b-d<b by omega)] at h
    have hc : pad b p u (!a) b = !a := by simp [pad, show ¬ (p ≤ b) by omega]
    rw [hc] at h
    exact fun he => ha (he.symm.trans h.symm)
  refine ⟨a, ?_⟩
  intro r hr hrp R
  have hrb : r ≤ b := by
    by_contra! hh
    obtain ⟨i,hi,hne⟩ := hnon
    exact hne (pad_large_period hh hrp R i hi)
  let e := p.gcd r
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ (by omega)
  have heP : e ∣ p := Nat.gcd_dvd_left _ _
  have heb : e ≤ b := le_trans (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _)) hrb
  have He : Period (b+p) (pad b p u a) e :=
    fine_wilf _ _ _ _ (by omega) hr (by omega) (pad_period (by omega)) R
  have hgE : p-b < e := pad_divisor_gt_gap hb hbp he He hnon
  have hbound : d+e-d.gcd e ≤ b := by
    rcases le_total e d with hle | hle
    · have h := divisor_spacing hd he (by omega) (by omega) hdP heP hle
      omega
    · have h := divisor_spacing he hd (by omega) (by omega) heP hdP hle
      rw [Nat.gcd_comm e d] at h
      omega
  have Ud : Period b u d :=
    (period_congr (fun _ hi => pad_prefix hi)).mp (period_mono Hd (by omega))
  have Ue : Period b u e :=
    (period_congr (fun _ hi => pad_prefix hi)).mp (period_mono He (by omega))
  let f := d.gcd e
  have hf : 0 < f := Nat.gcd_pos_of_pos_left _ hd
  have Uf : Period b u f := fine_wilf _ _ _ _ hd he hbound Ud Ue
  have Fa : Period (b+p) (pad b p u a) f :=
    extend_divisor he hf heb (Nat.gcd_dvd_right _ _) He
      ((period_congr (fun _ hi => pad_prefix hi)).mpr Uf)
  have Fna : Period (b+p) (pad b p u (!a)) f :=
    extend_divisor hd hf hdb (Nat.gcd_dvd_left _ _) Hd
      ((period_congr (fun _ hi => pad_prefix hi)).mpr Uf)
  have hm : b % f < b :=
    lt_of_lt_of_le (Nat.mod_lt _ hf) (le_trans (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hdb)
  have E : pad b p u a b = pad b p u (!a) b := calc
    _ = pad b p u a (b%f) := period_mod Fa hf b (by omega)
    _ = u (b%f) := pad_prefix hm
    _ = pad b p u (!a) (b%f) := (pad_prefix hm).symm
    _ = _ := (period_mod Fna hf b (by omega)).symm
  exact ha (by simpa [pad, show ¬ (p ≤ b) by omega] using E)

private theorem realize_periods {α : Type*} (N : ℕ) (w : Word α)
    (hN : 0 < N) (hend : w (N-1) = w 0) :
    ∃ v : Word Bool, Pal N v ∧ ∀ p : ℕ, Period N v p ↔ Period N w p := by
  induction N using Nat.strong_induction_on generalizing w with
  | h N ih =>
    by_cases h1 : N = 1
    · refine ⟨fun _ => false, fun _ _ => rfl, fun p => ⟨?_, fun _ _ _ => rfl⟩⟩
      intro _ i hi
      have : p = 0 := by omega
      simp [this]
    · classical
      have hex : ∃ p : ℕ, 0 < p ∧ Period N w p :=
        ⟨N-1, by omega, fun i hi => by
          have : i=0 := by omega
          simpa [this] using hend⟩
      let p := Nat.find hex
      have hp : 0 < p := (Nat.find_spec hex).1
      have P : Period N w p := (Nat.find_spec hex).2
      have hpN : p ≤ N-1 := Nat.find_min' hex ⟨by omega, fun i hi => by
        have : i = 0 := by omega
        simpa [this] using hend⟩
      let b := N-p
      have hN' : N=b+p := by dsimp [b]; omega
      have hb : 0 < b := by dsimp [b]; omega
      have hend' : w (b-1) = w 0 := by
        have h := P (b-1) (by omega)
        have e : b-1+p=N-1 := by omega
        rw [e, hend] at h
        exact h.symm
      obtain ⟨u,U,E⟩ := ih b (by omega) w hb hend'
      have finish (v : Word Bool) (Vp : Period N v p)
          (C : ∀ i < b, v i = u i)
          (M : ∀ q, 0 < q → q < p → ¬ Period N v q) :
          ∀ q, Period N v q ↔ Period N w q := by
        intro q
        by_cases hz : q = 0
        · subst q
          simp [Period]
        by_cases hl : q < p
        · have hn := M q (by omega) hl
          have hw : ¬ Period N w q := fun H =>
            (Nat.not_lt_of_ge (Nat.find_min' hex ⟨by omega, H⟩)) hl
          exact ⟨fun H => (hn H).elim, fun H => (hw H).elim⟩
        have hle : p ≤ q := by omega
        exact (later_period hle Vp).trans
          ((period_congr C).trans ((E (q-p)).trans (later_period hle P).symm))
      by_cases hpb : p ≤ b
      · let v : Word Bool := fun i => u (i%p)
        have Vp : Period N v p := by intro i _; simp [v]
        have Up := (E p).mpr (period_mono P (by omega))
        have C : ∀ i < b, v i = u i := fun i hi => (period_mod Up hp i hi).symm
        have V : Pal N v := by
          rw [hN'] at Vp ⊢
          apply pal_from_prefix Vp
          · intro i hi
            rw [C _ (by omega), C _ hi, U _ hi]
          · intro i hi hj
            omega
        refine ⟨v,V,finish v Vp C ?_⟩
        intro q hq hqp H
        let d := p.gcd q
        have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
        have hdq : d ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)
        have D : Period N v d := fine_wilf _ _ _ _ hp hq (by omega) Vp H
        have Wu : Period b w d :=
          (E d).mp ((period_congr C).mp (period_mono D (by omega)))
        have W := extend_divisor hp hd hpb (Nat.gcd_dvd_left _ _) P Wu
        exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hd,W⟩)) (by omega)
      · obtain ⟨c,C⟩ := good_padding (u := u) hb (by omega : b < p)
        let v := pad b p u c
        have V : Pal N v := hN'.symm ▸ pad_pal (by omega) U
        have Vp : Period N v p := hN'.symm ▸ pad_period (by omega)
        exact ⟨v,V,finish v Vp (fun _ hi => pad_prefix hi)
          (fun q hq hqp H => C q hq hqp (hN' ▸ H))⟩

end A304178Proof

namespace A304178Proof

private theorem entry_fin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry π i = (π i).val := by simp [entry, i.isLt]

private theorem entry_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    entry π i < n := by
  simpa [entry, hi] using (π ⟨i,hi⟩).isLt

private theorem entry_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (entry π) := by
  intro i j e
  by_cases hi : i < n <;> by_cases hj : j < n
  · have h : π ⟨i,hi⟩ = π ⟨j,hj⟩ := Fin.ext (by simpa [entry, hi, hj] using e)
    exact congrArg Fin.val (π.injective h)
  · have := entry_lt π hi
    rw [e, entry, dif_neg hj] at this
    omega
  · have := entry_lt π hj
    rw [← e, entry, dif_neg hi] at this
    omega
  · simpa [entry, hi, hj] using e

private theorem entry_preimage {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ∃ i < n, entry π i = k := by
  let i := π.symm ⟨k,hk⟩
  exact ⟨i,i.isLt, by rw [entry_fin]; simp [i]⟩

private def Cut {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i, i < k → entry π i < k

private theorem cut_of_image {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (H : (range k).image (entry π) = range k) : Cut π k := by
  intro i hi
  exact mem_range.mp (H ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

private theorem cut_image {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (H : Cut π k) : (range k).image (entry π) = range k := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (H i (mem_range.mp hi))
  · rw [card_image_of_injective _ (entry_injective π)]

private theorem up_preimage {n p : ℕ} {π : Equiv.Perm (Fin n)} (H : Up π p)
    {i : ℕ} (hi : i < n) (hj : entry π i < p) : i < p := by
  by_contra! hg
  have he : i-p+p=i := by omega
  have h := H (i-p) (by omega)
  rw [he] at h
  omega

private theorem up_cut {n p : ℕ} {π : Equiv.Perm (Fin n)}
    (hp : p ≤ n) (H : Up π p) : Cut π p := by
  apply cut_of_image
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    have h := mem_range.mp hj
    obtain ⟨i,hi,e⟩ := entry_preimage π (by omega : j < n)
    exact mem_image.mpr ⟨i,mem_range.mpr (up_preimage H hi (by simpa [e] using h)),e⟩
  · rw [card_image_of_injective _ (entry_injective π)]

-- An upward shift translates the prefix after its first p positions.
private theorem cut_shift {n p k : ℕ} {π : Equiv.Perm (Fin n)}
    (H : Up π p) (hk : k+p ≤ n) : Cut π (k+p) ↔ Cut π k := by
  constructor
  · intro C i hi
    have e := H i (by omega)
    have := C (i+p) (by omega)
    omega
  · intro C i hi
    by_cases hh : i < p
    · have := up_cut (by omega) H i hh
      omega
    · have he : i-p+p=i := by omega
      have e := H (i-p) (by omega)
      rw [he] at e
      have := C (i-p) (by omega)
      omega

private def flipPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π.trans Fin.revPerm

private theorem entry_flip {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    entry (flipPerm π) i = n-1-entry π i := by
  simp [entry, hi, flipPerm, Fin.val_rev]
  omega

private theorem flip_up {n p : ℕ} (π : Equiv.Perm (Fin n)) :
    Up (flipPerm π) p ↔ Down π p := by
  constructor <;> intro H i hi <;> have h := H i hi
  · rw [entry_flip _ hi, entry_flip _ (by omega)] at h
    have := entry_lt π hi
    have := entry_lt π (show i<n by omega)
    omega
  · rw [entry_flip _ hi, entry_flip _ (by omega)]
    have := entry_lt π hi
    have := entry_lt π (show i<n by omega)
    omega

private theorem cut_preimage {n k i : ℕ} {π : Equiv.Perm (Fin n)}
    (C : Cut π k) (hi : entry π i < k) : i < k := by
  have H : entry π i ∈ (range k).image (entry π) := by
    rw [cut_image C]
    exact mem_range.mpr hi
  obtain ⟨j,hj,e⟩ := mem_image.mp H
  have := entry_injective π e
  subst j
  exact mem_range.mp hj

private theorem no_opposite_cuts {n p q : ℕ} {π : Equiv.Perm (Fin n)}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp : p < n) (hq : q < n)
    (C : Cut π p) (D : Cut (flipPerm π) q) : False := by
  by_cases h : p ≤ q
  · obtain ⟨i,hi,he⟩ := entry_preimage π (show 0 < n by omega)
    have hip := cut_preimage C (show entry π i < p by omega)
    have hc := D i (by omega)
    rw [entry_flip _ hi, he] at hc
    omega
  · obtain ⟨i,hi,he⟩ := entry_preimage π (show n-1 < n by omega)
    have hf := entry_flip π hi
    have hiq := cut_preimage D (show entry (flipPerm π) i < q by omega)
    have hc := C i (by omega)
    omega

private theorem no_mixed_pos {n p q : ℕ} {π : Equiv.Perm (Fin n)}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp : p < n) (hq : q < n)
    (U : Up π p) (D : Down π q) : False :=
  no_opposite_cuts hp0 hq0 hp hq (up_cut (by omega) U)
    (up_cut (by omega) ((flip_up π).mpr D))

private def height {n : ℕ} (π : Equiv.Perm (Fin n)) : Word ℤ :=
  fun i => ∑ j ∈ range i, ((entry π j : ℤ) - j)

private theorem height_step {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    height π (i+1) = height π i + ((entry π i : ℤ)-i) := by
  simp [height, Finset.sum_range_succ]
  ring

private theorem height_cut {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (C : Cut π k) : height π k = 0 := by
  unfold height
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have E : (∑ j ∈ (range k).image (entry π), (j : ℤ)) =
      ∑ j ∈ range k, (entry π j : ℤ) := by
    exact Finset.sum_image (fun _ _ _ _ e => entry_injective π e)
  rwa [cut_image C, eq_comm] at E

private theorem height_period {n p : ℕ} (π : Equiv.Perm (Fin n)) (hp : p ≤ n) :
    Period (n+1) (height π) p ↔ Up π p := by
  constructor
  · intro H i hi
    have h := H i (by omega)
    have h' := H (i+1) (by omega)
    rw [show i+1+p = i+p+1 by omega, height_step, height_step] at h'
    exact_mod_cast (show (entry π (i+p) : ℤ) = (entry π i : ℤ)+(p : ℤ) by
      push_cast at h'
      linarith)
  · intro H i
    induction i with
    | zero =>
      intro _
      simpa [height] using (height_cut (up_cut hp H))
    | succ i ih =>
      intro hi
      have h := H i (by omega)
      have h' := ih (by omega)
      rw [show i+1+p=i+p+1 by omega, height_step, height_step, h', h]
      push_cast
      ring

private theorem perm_to_pal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ v : Word Bool, Pal (n+1) v ∧
      ∀ p, 0 < p → p < n → (Period (n+1) v p ↔ Up π p ∨ Down π p) := by
  have make (σ : Equiv.Perm (Fin n)) :
      ∃ v : Word Bool, Pal (n+1) v ∧
        ∀ p, p ≤ n → (Period (n+1) v p ↔ Up σ p) := by
    have hend : height σ (n+1-1) = height σ 0 := by
      simpa [height] using (height_cut (fun _ hi => entry_lt σ hi))
    obtain ⟨v,V,E⟩ := realize_periods (n+1) (height σ) (by omega) hend
    exact ⟨v,V,fun p hp => (E p).trans (height_period σ hp)⟩
  by_cases h : ∃ p, 0 < p ∧ p < n ∧ Up π p
  · obtain ⟨q,hq,hqn,U⟩ := h
    obtain ⟨v,V,E⟩ := make π
    exact ⟨v,V,fun p hp hpn => (E p (by omega)).trans
      ⟨Or.inl,fun hd => hd.elim id (fun D => (no_mixed_pos hq hp hqn hpn U D).elim)⟩⟩
  · obtain ⟨v,V,E⟩ := make (flipPerm π)
    exact ⟨v,V,fun p hp hpn => (E p (by omega)).trans ((flip_up π).trans
      ⟨Or.inr,fun hd => hd.elim (fun U => (h ⟨p,hp,hpn,U⟩).elim) id⟩)⟩

private def Block (C : ℕ → Prop) (l r : ℕ) : Prop :=
  C l ∧ C r ∧ ∀ k, l < k → k < r → ¬ C k

private theorem block_unique {C : ℕ → Prop} {l r l' r' i : ℕ}
    (B : Block C l r) (B' : Block C l' r')
    (hl : l ≤ i) (hr : i < r) (hl' : l' ≤ i) (hr' : i < r') :
    l = l' ∧ r = r' := by
  have e : l = l' := by
    rcases lt_trichotomy l l' with h | h | h
    · exact (B.2.2 _ h (by omega) B'.1).elim
    · exact h
    · exact (B'.2.2 _ h (by omega) B.1).elim
  refine ⟨e,?_⟩
  rcases lt_trichotomy r r' with h | h | h
  · exact (B'.2.2 _ (by omega) h B.2.1).elim
  · exact h
  · exact (B.2.2 _ (by omega) h B'.2.1).elim

private theorem block_exists {C : ℕ → Prop} {n i : ℕ}
    (C0 : C 0) (Cn : C n) (hi : i < n) :
    ∃ l r, l ≤ i ∧ i < r ∧ r ≤ n ∧ Block C l r := by
  classical
  let s := (range (i+1)).filter C
  have hs : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),C0⟩⟩
  let l := s.max' hs
  have hl := mem_filter.mp (s.max'_mem hs)
  have HR : ∃ r, i < r ∧ C r := ⟨n,hi,Cn⟩
  let r := Nat.find HR
  have hr : i < r ∧ C r := Nat.find_spec HR
  have hrn : r ≤ n := Nat.find_min' HR ⟨hi,Cn⟩
  refine ⟨l,r,by have := mem_range.mp hl.1; omega,hr.1,hrn,hl.2,hr.2,?_⟩
  intro k hkl hkr hk
  by_cases hki : k ≤ i
  · have hh : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩
    exact (Nat.not_lt_of_ge (s.le_max' k hh)) hkl
  · have hh : r ≤ k := Nat.find_min' HR ⟨by omega,hk⟩
    omega

-- Reflect each index inside the block between its two neighboring cuts.
private noncomputable def blockMap {C : ℕ → Prop} {n : ℕ} (C0 : C 0) (Cn : C n)
    (i : Fin n) : Fin n :=
  let h := block_exists C0 Cn i.isLt
  let l := Classical.choose h
  let r := Classical.choose (Classical.choose_spec h)
  ⟨l+r-1-i, by obtain ⟨h₁,h₂,h₃,_⟩ := Classical.choose_spec (Classical.choose_spec h)
               omega⟩

private theorem blockMap_val {C : ℕ → Prop} {n l r : ℕ} {C0 : C 0} {Cn : C n}
    (i : Fin n) (B : Block C l r) (hl : l ≤ i.val) (hr : i.val < r) :
    (blockMap C0 Cn i).val = l+r-1-i.val := by
  unfold blockMap
  obtain ⟨h₁,h₂,_,H⟩ := Classical.choose_spec (Classical.choose_spec (block_exists C0 Cn i.isLt))
  obtain ⟨e,g⟩ := block_unique H B h₁ h₂ hl hr
  exact congrArg₂ (fun x y : ℕ => x+y-1-i.val) e g

private noncomputable def blockPerm {C : ℕ → Prop} {n : ℕ} (C0 : C 0) (Cn : C n) :
    Equiv.Perm (Fin n) :=
  (show Function.Involutive (blockMap C0 Cn) by
    intro i
    obtain ⟨l,r,hl,hr,_,B⟩ := block_exists C0 Cn i.isLt
    have e := blockMap_val (C0 := C0) (Cn := Cn) i B hl hr
    have f := blockMap_val (C0 := C0) (Cn := Cn) (blockMap C0 Cn i) B (by omega) (by omega)
    apply Fin.ext
    omega).toPerm _

private theorem block_entry {C : ℕ → Prop} {n l r i : ℕ} {C0 : C 0} {Cn : C n}
    (hi : i < n) (B : Block C l r) (hl : l ≤ i) (hr : i < r) :
    entry (blockPerm C0 Cn) i = l+r-1-i := by
  rw [entry, dif_pos hi]
  exact blockMap_val (C0 := C0) (Cn := Cn) ⟨i,hi⟩ B hl hr

private theorem block_cut {C : ℕ → Prop} {n k : ℕ} {C0 : C 0} {Cn : C n}
    (hk : k ≤ n) : Cut (blockPerm C0 Cn) k ↔ C k := by
  constructor
  · intro H
    by_contra hn
    have hkn : k < n := by
      by_contra! hh
      have e : k = n := by omega
      exact hn (by simpa [e] using Cn)
    obtain ⟨l,r,hl,hr,hrn,B⟩ := block_exists C0 Cn hkn
    have hlt : l < k := lt_of_le_of_ne hl (fun e => hn (e ▸ B.1))
    have E := block_entry (C0 := C0) (Cn := Cn) (show l < n by omega) B (show l ≤ l by omega)
      (show l < r by omega)
    have := H l hlt
    omega
  · intro ck i hi
    have hin : i < n := by omega
    obtain ⟨l,r,hl,hr,hrn,B⟩ := block_exists C0 Cn hin
    have hkr : r ≤ k := by
      by_contra! hh
      exact B.2.2 k (by omega) hh ck
    have E := block_entry (C0 := C0) (Cn := Cn) hin B hl hr
    omega

private theorem pal_to_perm {n : ℕ} (hn : 3 ≤ n) (v : Word Bool) (V : Pal (n+1) v) :
    ∃ π : Equiv.Perm (Fin n), ∀ p, 0 < p → p < n →
      (Period (n+1) v p ↔ Up π p ∨ Down π p) := by
  let C : ℕ → Prop := fun i => v i = v 0
  have C0 : C 0 := rfl
  have Cn : C n := by simpa using V 0 (by omega)
  let σ := blockPerm C0 Cn
  have pos (p : ℕ) (hp : p < n) : Period (n+1) v p ↔ Up σ p := by
    constructor
    · intro H i hi
      have cin : C (n-p) := by
        have E := H (n-p) (by omega)
        have he : n-p+p=n := by omega
        rw [he] at E
        exact E.symm.trans Cn
      have hin : i < n := by omega
      obtain ⟨l,r,hl,hr,hrn,B⟩ := block_exists C0 Cn hin
      have hrt : r ≤ n-p := by
        by_contra! hc
        exact B.2.2 (n-p) (by omega) hc cin
      have Cs (j : ℕ) (hj : j+p≤n) : C (j+p) ↔ C j := by
        unfold C
        rw [H j (by omega)]
      have B' : Block C (l+p) (r+p) := by
        refine ⟨(Cs l (by omega)).mpr B.1,(Cs r (by omega)).mpr B.2.1,?_⟩
        intro j hj hj' hc
        have he : j-p+p=j := by omega
        have E := (Cs (j-p) (by omega)).mp (he.symm ▸ hc)
        exact B.2.2 (j-p) (by omega) (by omega) E
      have E := block_entry (C0 := C0) (Cn := Cn) hin B hl hr
      have E' := block_entry (C0 := C0) (Cn := Cn) hi B' (by omega) (by omega)
      change entry (blockPerm C0 Cn) (i+p) = entry (blockPerm C0 Cn) i + p
      omega
    · intro H i hi
      have C' := cut_shift H (k := i) (by omega)
      change Cut (blockPerm C0 Cn) (i+p) ↔ Cut (blockPerm C0 Cn) i at C'
      rw [block_cut (by omega), block_cut (by omega)] at C'
      change (v (i+p) = v 0 ↔ v i = v 0) at C'
      cases ha : v (i+p) <;> cases hb : v i <;> cases hc : v 0 <;>
        simp_all
  by_cases h : ∃ k, 0 < k ∧ k < n ∧ C k
  · obtain ⟨k,hk,hkn,Ck⟩ := h
    have cutk : Cut σ k := (block_cut (by omega)).mpr Ck
    refine ⟨σ,fun p hp hpn => (pos p hpn).trans ⟨Or.inl,?_⟩⟩
    exact fun hd => hd.elim id (fun D =>
      (no_opposite_cuts hk hp hkn hpn cutk (up_cut (by omega) ((flip_up σ).mpr D))).elim)
  · -- With no interior cut, the palindrome has no periods in the shift range.
    -- The replacement cuts produce the transposition of the first two indices.
    let B : ℕ → Prop := fun i => i ≠ 1
    have B0 : B 0 := by decide
    have Bn : B n := by change n ≠ 1; omega
    let τ := blockPerm B0 Bn
    have cut2 : Cut τ 2 := (block_cut (by omega)).mpr (by decide)
    refine ⟨τ,?_⟩
    intro p hp hpn
    constructor
    · intro H
      have e : C p := by simpa [C] using H 0 (by omega)
      exact (h ⟨p,hp,hpn,e⟩).elim
    · intro H
      rcases H with U | D
      · have e := cut_shift U (k := 1) (by omega)
        change Cut (blockPerm B0 Bn) (1+p) ↔ Cut (blockPerm B0 Bn) 1 at e
        rw [block_cut (by omega), block_cut (by omega)] at e
        change (1+p ≠ 1 ↔ 1 ≠ 1) at e
        exact ((e.mp (by omega)) rfl).elim
      · exact (no_opposite_cuts (by omega) hp (by omega) hpn cut2
          (up_cut (by omega) ((flip_up τ).mpr D))).elim

end A304178Proof

namespace A304178Proof

private theorem prefix_iff_period {N p : ℕ} {v : Word Bool} (V : Pal N v) :
    Pal (N-p) v ↔ Period N v p := by
  constructor
  · intro H i hi
    have h := V (i+p) hi
    have e : N-1-(i+p) = N-p-1-i := by omega
    rw [e,H i (by omega)] at h
    exact h.symm
  · intro H i hi
    have h := V (i+p) (by omega)
    have e : N-1-(i+p) = N-p-1-i := by omega
    rw [e,H i (by omega)] at h
    exact h

private theorem mem_lengths_iff {N j : ℕ} {w : Word Bool} :
    j ∈ lengths N w ↔ 1 ≤ j ∧ j ≤ N ∧ Pal j w := by
  simp only [lengths, mem_filter, mem_Icc, and_assoc]

private theorem mem_shifts_iff {n p : ℕ} {π : Equiv.Perm (Fin n)} :
    p ∈ shifts π ↔ 1 ≤ p ∧ p < n ∧ (Up π p ∨ Down π p) := by
  simp only [shifts, mem_filter, mem_Ico, and_assoc]

private noncomputable def fromProfile (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Ico 1 n).filter (fun p => n+1-p ∈ s)

private noncomputable def poly (s : Finset ℕ) : ℕ[X] := ∑ p ∈ s, X^p

private theorem poly_inj : Function.Injective poly := by
  have hc (s : Finset ℕ) (p : ℕ) : (poly s).coeff p = if p ∈ s then 1 else 0 := by
    simp [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  intro s t h
  ext p
  have e := congrArg (fun f : ℕ[X] => f.coeff p) h
  rw [hc, hc] at e
  by_cases hs : p ∈ s <;> by_cases ht : p ∈ t <;> simp_all

private theorem profiles_witness {N : ℕ} {s : Finset ℕ} :
    s ∈ profiles N ↔ ∃ v : Word Bool, Pal N v ∧ lengths N v = s := by
  classical
  unfold profiles
  rw [mem_filter]
  refine ⟨And.right, fun H => ⟨mem_powerset.mpr ?_,H⟩⟩
  obtain ⟨v,_,rfl⟩ := H
  intro i hi
  have ⟨h₁,h₂,_⟩ := mem_lengths_iff.mp hi
  exact mem_Icc.mpr ⟨h₁,h₂⟩

private theorem shifts_of_profile {n : ℕ} {π : Equiv.Perm (Fin n)} {v : Word Bool}
    (V : Pal (n+1) v)
    (E : ∀ p, 0 < p → p < n → (Period (n+1) v p ↔ Up π p ∨ Down π p)) :
    fromProfile n (lengths (n+1) v) = shifts π := by
  ext p
  simp only [fromProfile, mem_filter, mem_Ico, mem_shifts_iff, mem_lengths_iff]
  constructor
  · rintro ⟨⟨hp,hpn⟩,_,_,H⟩
    exact ⟨hp,hpn,(E p hp hpn).mp ((prefix_iff_period V).mp H)⟩
  · rintro ⟨hp,hpn,H⟩
    exact ⟨⟨hp,hpn⟩,by omega,by omega,(prefix_iff_period V).mpr ((E p hp hpn).mpr H)⟩

private theorem profile_inj {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn (fun s => poly (fromProfile n s)) ↑(profiles (n+1)) := by
  intro s hs t ht P
  have e := poly_inj P
  obtain ⟨u,U,rfl⟩ := profiles_witness.mp hs
  obtain ⟨v,V,rfl⟩ := profiles_witness.mp ht
  ext j
  by_cases h₁ : j = 1
  · subst j
    have L (w : Word Bool) : Pal 1 w := fun i hi => by
      have : i=0 := by omega
      simp [this]
    simp [mem_lengths_iff, L]
  by_cases h₂ : j = n+1
  · subst j
    simp [mem_lengths_iff, U, V]
  by_cases hj : 1 ≤ j ∧ j ≤ n+1
  · let p := n+1-j
    have hp : p ∈ Ico 1 n := mem_Ico.mpr ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩
    have ej : n+1-p=j := by dsimp [p]; omega
    have h := Finset.ext_iff.mp e p
    simpa only [fromProfile, mem_filter, hp, true_and, ej] using h
  · simp only [mem_lengths_iff]
    tauto

private theorem polynomials_as_image (n : ℕ) (hn : 3 ≤ n) :
    polynomials n = (profiles (n+1)).image (fun s => poly (fromProfile n s)) := by
  classical
  unfold polynomials
  ext f
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨π,rfl⟩
    obtain ⟨v,V,E⟩ := perm_to_pal π
    refine ⟨lengths (n+1) v,profiles_witness.mpr ⟨v,V,rfl⟩,?_⟩
    rw [shifts_of_profile V E]
    rfl
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨v,V,rfl⟩ := profiles_witness.mp hs
    obtain ⟨π,E⟩ := pal_to_perm hn v V
    exact ⟨π,by rw [shifts_of_profile V E]; rfl⟩

theorem cardinalities (n : ℕ) (hn : 3 ≤ n) :
    (polynomials n).card = (profiles (n+1)).card := by
  classical
  rw [polynomials_as_image n hn, card_image_of_injOn (profile_inj hn)]

end A304178Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a304178.main := by
  exact A304178Proof.cardinalities
