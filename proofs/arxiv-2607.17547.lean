import OMAStatements.S_arxiv_2607_17547
import Mathlib

namespace OMA.P_arxiv_2607_17547

open OMA.S_arxiv_2607_17547

/-! ## Section 1: Theorems 5.1 (Group Cayley tables) & 5.2 (Diagonally cyclic squares) -/

theorem group_no_dominant :
    ∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G →
      ∀ T : G → G, Function.Bijective T → Function.Bijective (fun x : G => x * T x) →
        ∃ T' : G → G, Function.Bijective T' ∧ Function.Bijective (fun x : G => x * T' x) ∧
          ∀ x : G, T x ≠ T' x := by
  intro G _ _ hcard T hT hST
  have hex : ∃ g : G, g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card G ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  rcases hex with ⟨g, hg⟩
  refine ⟨fun x => T x * g, ?_, ?_, ?_⟩
  · exact (Equiv.mulRight g).bijective.comp hT
  · have heq : (fun x : G => x * (T x * g)) = (fun y : G => y * g) ∘ (fun x : G => x * T x) := by
      funext x; simp [mul_assoc]
    rw [heq]
    exact (Equiv.mulRight g).bijective.comp hST
  · intro x hx
    have h1 : T x * 1 = T x * g := by rw [mul_one]; exact hx
    exact hg (mul_left_cancel h1).symm

lemma nam {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have hn : 0 < n := by omega
  have h1 : (a + c) % n = (a + c % n) % n := by rw [Nat.add_mod_mod]
  have h2 : (b + c) % n = (b + c % n) % n := by rw [Nat.add_mod_mod]
  rw [h1, h2] at h
  have hc : c % n < n := Nat.mod_lt c hn
  have hsub : ∀ x : ℕ, n ≤ x → x < 2 * n → x % n = x - n := fun x hx1 hx2 => by
    calc x % n = ((x - n) + n) % n := by congr 1; omega
      _ = (x - n) % n := Nat.add_mod_right _ _
      _ = x - n := Nat.mod_eq_of_lt (by omega)
  by_cases ha' : a + c % n < n <;> by_cases hb' : b + c % n < n
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_of_lt ha', hsub (b + c % n) (by omega) (by omega)] at h; omega
  · rw [hsub (a + c % n) (by omega) (by omega), Nat.mod_eq_of_lt hb'] at h; omega
  · rw [hsub (a + c % n) (by omega) (by omega), hsub (b + c % n) (by omega) (by omega)] at h; omega

lemma nsam {n r d : ℕ} (hr : r < n) (hd : d < n) :
    ((r + d) % n + n - r) % n = d := by
  by_cases hlt : r + d < n
  · rw [Nat.mod_eq_of_lt hlt, show r + d + n - r = d + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [show r + d = (r + d - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r + d - n < n),
      show r + d - n + n - r = d by omega, Nat.mod_eq_of_lt hd]

theorem diagcyc_no_dominant :
    ∀ (n : ℕ) (hn : 1 < n) (L : Fin n → Fin n → Fin n),
      IsLatinSquare n L → IsDiagonallyCyclic n (Nat.lt_trans Nat.zero_lt_one hn) L →
        ∀ T : Fin n → Fin n, ¬ IsDominantTransversal n L T := by
  intro n hn L _hL hDC T ⟨⟨hTbij, hSTbij⟩, hdom⟩
  have hn0 : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  let next : Fin n → Fin n := fun x => ⟨(x.val + 1) % n, Nat.mod_lt _ hn0⟩
  let prev : Fin n → Fin n := fun x => ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn0⟩
  have hnp : ∀ x : Fin n, next (prev x) = x := by
    intro ⟨x, hx⟩; apply Fin.ext; dsimp only [next, prev]
    by_cases hx0 : x = 0
    · subst hx0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    · have h1 : (x + n - 1) % n = x - 1 := by
        rw [show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hx]
  have hpn : ∀ x : Fin n, prev (next x) = x := by
    intro ⟨x, hx⟩; apply Fin.ext; dsimp only [next, prev]
    by_cases hxl : x + 1 = n
    · rw [hxl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : x + 1 < n)]
      rw [show x + 1 + n - 1 = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hnext_bij : Function.Bijective next :=
    Function.bijective_iff_has_inverse.mpr ⟨prev, hpn, hnp⟩
  have hprev_bij : Function.Bijective prev :=
    Function.bijective_iff_has_inverse.mpr ⟨next, hnp, hpn⟩
  have hshift : ∀ (k : ℕ) (r c : Fin n),
      L ⟨(r.val + k) % n, Nat.mod_lt _ hn0⟩ ⟨(c.val + k) % n, Nat.mod_lt _ hn0⟩ =
        ⟨((L r c).val + k) % n, Nat.mod_lt _ hn0⟩ := by
    intro k
    induction k with
    | zero =>
      intro ⟨r, hr⟩ ⟨c, hc⟩
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc,
        Nat.mod_eq_of_lt (L ⟨r, hr⟩ ⟨c, hc⟩).isLt]
    | succ m ih =>
      intro r c
      have hstep : ∀ x : ℕ, (x + (m + 1)) % n = ((x + m) % n + 1) % n := by
        intro x; rw [← add_assoc, ← Nat.mod_add_mod]
      have hr : (⟨(r.val + (m + 1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
          next ⟨(r.val + m) % n, Nat.mod_lt _ hn0⟩ := Fin.ext (hstep r.val)
      have hc : (⟨(c.val + (m + 1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
          next ⟨(c.val + m) % n, Nat.mod_lt _ hn0⟩ := Fin.ext (hstep c.val)
      rw [hr, hc, hDC]
      apply Fin.ext; dsimp only
      have hv := congrArg Fin.val (ih r c)
      rw [hv]; exact (hstep (L r c).val).symm
  have hD_trans : ∀ d : Fin n, IsTransversal n L (fun r => ⟨(r.val + d.val) % n, Nat.mod_lt _ hn0⟩) := by
    intro d
    have hadd_bij : ∀ a : ℕ, Function.Bijective (fun r : Fin n => (⟨(r.val + a) % n, Nat.mod_lt _ hn0⟩ : Fin n)) := by
      intro a
      rw [← Finite.injective_iff_bijective]
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
      exact Fin.ext (nam hr₁ hr₂ (congrArg Fin.val heq))
    refine ⟨hadd_bij d.val, ?_⟩
    have heq_sym : (fun r : Fin n => L r ⟨(r.val + d.val) % n, Nat.mod_lt _ hn0⟩) =
        (fun r : Fin n => ⟨(r.val + (L ⟨0, hn0⟩ d).val) % n, Nat.mod_lt _ hn0⟩) := by
      funext ⟨r, hr⟩
      have h1 := hshift r ⟨0, hn0⟩ d
      have hr' : (⟨(0 + r) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨r, hr⟩ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt hr]
      have hd' : (⟨(d.val + r) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨(r + d.val) % n, Nat.mod_lt _ hn0⟩ := by
        apply Fin.ext; rw [add_comm]
      rw [hr', hd'] at h1
      rw [h1]; apply Fin.ext; dsimp only; rw [add_comm]
    rw [heq_sym]; exact hadd_bij (L ⟨0, hn0⟩ d).val
  let δ : Fin n → Fin n := fun r => ⟨((T r).val + n - r.val) % n, Nat.mod_lt _ hn0⟩
  have hδ_surj : Function.Surjective δ := by
    intro d
    rcases hdom _ (hD_trans d) with ⟨r, hr⟩
    refine ⟨r, Fin.ext ?_⟩
    dsimp only [δ]
    rw [congrArg Fin.val hr]
    exact nsam r.isLt d.isLt
  have hδ_inj : Function.Injective δ := (Finite.surjective_iff_bijective.mp hδ_surj).1
  let T' : Fin n → Fin n := fun r => next (T (prev r))
  have hT'_trans : IsTransversal n L T' := by
    refine ⟨hnext_bij.comp (hTbij.comp hprev_bij), ?_⟩
    have heq_sym : (fun r : Fin n => L r (T' r)) = next ∘ (fun r => L r (T r)) ∘ prev := by
      funext r
      change L r (next (T (prev r))) = next (L (prev r) (T (prev r)))
      have h1 := hDC (prev r) (T (prev r))
      change L (next (prev r)) (next (T (prev r))) = next (L (prev r) (T (prev r))) at h1
      rwa [hnp r] at h1
    rw [heq_sym]
    exact hnext_bij.comp (hSTbij.comp hprev_bij)
  rcases hdom T' hT'_trans with ⟨r, hr⟩
  have hδ_eq : δ r = δ (prev r) := by
    apply Fin.ext; dsimp only [δ, T', next, prev] at hr ⊢
    have hrv : (T r).val = ((T (prev r)).val + 1) % n := congrArg Fin.val hr
    rw [hrv]
    set a := (T (prev r)).val
    have ha : a < n := (T (prev r)).isLt
    have hrlt : r.val < n := r.isLt
    by_cases ha1 : a + 1 < n <;> by_cases hr0 : r.val = 0
    · rw [Nat.mod_eq_of_lt ha1, hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha1,
        show a + n - (n - 1) = a + 1 by omega, Nat.mod_eq_of_lt ha1]
    · have hp : (r.val + n - 1) % n = r.val - 1 := by
        rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt ha1, hp, show a + 1 + n - r.val = a + n - (r.val - 1) by omega]
    · have haeq : a + 1 = n := by omega
      rw [haeq, Nat.mod_self, hr0, Nat.zero_add, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : n - 1 < n), show a + n - (n - 1) = n by omega, Nat.mod_self]
    · have haeq : a + 1 = n := by omega
      have hp : (r.val + n - 1) % n = r.val - 1 := by
        rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [haeq, Nat.mod_self, Nat.zero_add, hp,
        show a + n - (r.val - 1) = (n - r.val) + n by omega, Nat.add_mod_right]
  have hr_eq : r = prev r := hδ_inj hδ_eq
  have hrv : r.val = (r.val + n - 1) % n := congrArg Fin.val hr_eq
  have h1 := r.isLt
  by_cases hr0 : r.val = 0
  · rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hrv; omega
  · have hp : (r.val + n - 1) % n = r.val - 1 := by
      rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp] at hrv; omega

/-! ## Section 2: General Δ-Lemma & Verified Finite Checkers -/

def mkMod (n : ℕ) (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % (n : ℤ)).toNat, by
    have h0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
    have hlt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x (by omega)
    omega⟩

def dI (n : ℕ) (r c s : Fin n) : ℤ :=
  let v := (s.val + 2 * n - r.val - c.val) % n
  if v ≤ n / 2 then (v : ℤ) else (v : ℤ) - (n : ℤ)

lemma dIm (n : ℕ) (_hn : 0 < n) (r c s : Fin n) :
    dI n r c s % (n : ℤ) = ((s.val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) % (n : ℤ) := by
  dsimp only [dI]
  have hr := r.isLt; have hc := c.isLt; have hs := s.isLt
  have hcast : (((s.val + 2 * n - r.val - c.val) % n : ℕ) : ℤ) =
      (((s.val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) + 2 * (n : ℤ)) % (n : ℤ) := by
    have hsub : ((s.val + 2 * n - r.val - c.val : ℕ) : ℤ) =
        ((s.val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) + 2 * (n : ℤ) := by omega
    rw [Int.natCast_emod, hsub]
  have hmod2 : (((s.val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) + 2 * (n : ℤ)) % (n : ℤ) =
      ((s.val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) % (n : ℤ) := by
    rw [mul_comm, Int.add_mul_emod_self_left]
  split_ifs
  · rw [hcast, hmod2, Int.emod_emod]
  · rw [Int.sub_emod_right, hcast, hmod2, Int.emod_emod]

lemma deltaInt_mkMod (n : ℕ) (hn : 10 ≤ n) (r c : Fin n) (d : ℤ)
    (hlo : -3 ≤ d) (hhi : d ≤ 3) :
    dI n r c (mkMod n (by omega) ((r.val : ℤ) + (c.val : ℤ) + d)) = d := by
  have hn0 : 0 < n := by omega
  set v := dI n r c (mkMod n hn0 ((r.val : ℤ) + (c.val : ℤ) + d))
  have hmod : v % (n : ℤ) =
      (((mkMod n hn0 ((r.val : ℤ) + (c.val : ℤ) + d)).val : ℤ) - (r.val : ℤ) - (c.val : ℤ)) % (n : ℤ) :=
    dIm n hn0 r c _
  have hmk : ((mkMod n hn0 ((r.val : ℤ) + (c.val : ℤ) + d)).val : ℤ) =
      ((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) := by
    dsimp only [mkMod]
    have h0 : 0 ≤ ((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) := Int.emod_nonneg _ (by omega)
    omega
  rw [hmk] at hmod
  have hmod_d : (((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) - (r.val : ℤ) - (c.val : ℤ)) % (n : ℤ) =
      d % (n : ℤ) := by
    have h1 : (((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) - ((r.val : ℤ) + (c.val : ℤ))) % (n : ℤ) =
        (((r.val : ℤ) + (c.val : ℤ) + d) - ((r.val : ℤ) + (c.val : ℤ))) % (n : ℤ) := by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have h2 : ((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) - (r.val : ℤ) - (c.val : ℤ) =
        ((r.val : ℤ) + (c.val : ℤ) + d) % (n : ℤ) - ((r.val : ℤ) + (c.val : ℤ)) := by ring
    rw [h2, h1]; ring_nf
  rw [hmod_d] at hmod
  have hrange : -((n : ℤ) / 2) ≤ v ∧ v ≤ (n : ℤ) / 2 := by
    dsimp only [v, dI]
    have hlt : ((mkMod n hn0 ((r.val : ℤ) + (c.val : ℤ) + d)).val + 2 * n - r.val - c.val) % n < n :=
      Nat.mod_lt _ hn0
    split_ifs <;> omega
  have hdvd : (n : ℤ) ∣ (v - d) := Int.dvd_iff_emod_eq_zero.mpr (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hlo_vd : -(n : ℤ) < v - d := by omega
  have hhi_vd : v - d < (n : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

lemma sum_fin_val_int (n m : ℕ) (hnm : n = 2 * m) :
    (∑ r : Fin n, (r.val : ℤ)) = (m : ℤ) * (2 * (m : ℤ) - 1) := by
  subst hnm
  have hnat : 2 * ∑ r : Fin (2 * m), r.val = 2 * m * (2 * m - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    have h := Finset.sum_range_id_mul_two (2 * m)
    omega
  have hcast : ((2 * ∑ r : Fin (2 * m), r.val : ℕ) : ℤ) = ((2 * m * (2 * m - 1) : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hsub : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    rw [hsub] at hcast; linarith

lemma delta_sum_even (n m : ℕ) (hnm : n = 2 * m) (hm : 0 < m)
    (L : Fin n → Fin n → Fin n)
    (T : Fin n → Fin n) (hT : IsTransversal n L T) :
    (∑ r : Fin n, dI n r (T r) (L r (T r))) % (n : ℤ) = (m : ℤ) := by
  have hn0 : 0 < n := by omega
  have hsum_mod : ∀ (s : Finset (Fin n)) (f g : Fin n → ℤ),
      (∀ r ∈ s, f r % (n : ℤ) = g r % (n : ℤ)) →
      (∑ r ∈ s, f r) % (n : ℤ) = (∑ r ∈ s, g r) % (n : ℤ) := by
    intro s f g hfg
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
        hfg a (Finset.mem_insert_self a s),
        ih (fun r hr => hfg r (Finset.mem_insert_of_mem hr)),
        ← Int.add_emod]
  rw [hsum_mod Finset.univ _ (fun r => ((L r (T r)).val : ℤ) - (r.val : ℤ) - ((T r).val : ℤ))
    (fun r _ => dIm n hn0 r (T r) (L r (T r)))]
  have h1 : ∑ r : Fin n, (((L r (T r)).val : ℤ) - (r.val : ℤ) - ((T r).val : ℤ)) =
      (∑ r : Fin n, ((L r (T r)).val : ℤ)) -
      (∑ r : Fin n, (r.val : ℤ)) -
      (∑ r : Fin n, ((T r).val : ℤ)) := by
    simp only [Finset.sum_sub_distrib]
  rw [h1]
  have hS : ∑ r : Fin n, ((L r (T r)).val : ℤ) = ∑ r : Fin n, (r.val : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ hT.2) (fun x : Fin n => (x.val : ℤ))
  have hC : ∑ r : Fin n, ((T r).val : ℤ) = ∑ r : Fin n, (r.val : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ hT.1) (fun x : Fin n => (x.val : ℤ))
  rw [hS, hC, sub_self, zero_sub, sum_fin_val_int n m hnm]
  have heq : -((m : ℤ) * (2 * (m : ℤ) - 1)) = (m : ℤ) + (-((m : ℤ))) * (n : ℤ) := by
    rw [hnm]; push_cast; ring
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

lemma pinned_of_delta_bounds (n m : ℕ) (hnm : n = 2 * m) (hm : 0 < m)
    (L : Fin n → Fin n → Fin n)
    (minR maxR : Fin n → ℤ)
    (hlo : ∀ r c, minR r ≤ dI n r c (L r c))
    (hhi : ∀ r c, dI n r c (L r c) ≤ maxR r)
    (hsum_max : ∑ r : Fin n, maxR r = (m : ℤ))
    (hsum_min : -(m : ℤ) < ∑ r : Fin n, minR r)
    (r₀ c₀ : Fin n)
    (huniq : ∀ c : Fin n, dI n r₀ c (L r₀ c) = maxR r₀ → c = c₀) :
    ∀ T : Fin n → Fin n, IsTransversal n L T → T r₀ = c₀ := by
  intro T hT
  have hmod := delta_sum_even n m hnm hm L T hT
  set S := ∑ r : Fin n, dI n r (T r) (L r (T r))
  have hSle : S ≤ (m : ℤ) := by
    rw [← hsum_max]; exact Finset.sum_le_sum (fun r _ => hhi r (T r))
  have hSgt : -(m : ℤ) < S := lt_of_lt_of_le hsum_min (Finset.sum_le_sum (fun r _ => hlo r (T r)))
  have hnmZ : (n : ℤ) = 2 * (m : ℤ) := by omega
  have hdiv := Int.emod_add_mul_ediv S (n : ℤ)
  rw [hmod] at hdiv
  have hq0 : S / (n : ℤ) = 0 := by nlinarith
  have hSeq : S = (m : ℤ) := by nlinarith
  have hall_max : ∀ r : Fin n, dI n r (T r) (L r (T r)) = maxR r := by
    intro r
    by_contra hne
    have hlt : dI n r (T r) (L r (T r)) < maxR r := lt_of_le_of_ne (hhi r (T r)) hne
    have hsum_lt : S < ∑ x : Fin n, maxR x :=
      Finset.sum_lt_sum (fun x _ => hhi x (T x)) ⟨r, Finset.mem_univ r, hlt⟩
    rw [hsum_max] at hsum_lt; omega
  exact huniq (T r₀) (hall_max r₀)

lemma pinned_of_delta_bounds_tight (n m : ℕ) (hnm : n = 2 * m) (hm : 0 < m)
    (L : Fin n → Fin n → Fin n)
    (minR maxR : Fin n → ℤ)
    (hlo : ∀ r c, minR r ≤ dI n r c (L r c))
    (hhi : ∀ r c, dI n r c (L r c) ≤ maxR r)
    (hsum_max : ∑ r : Fin n, maxR r = (m : ℤ))
    (hsum_min : -(m : ℤ) ≤ ∑ r : Fin n, minR r)
    (r₁ r₂ c_bad : Fin n) (hr12 : r₁ ≠ r₂)
    (hmin1 : ∀ c, dI n r₁ c (L r₁ c) = minR r₁ → c = c_bad)
    (hmin2 : ∀ c, dI n r₂ c (L r₂ c) = minR r₂ → c = c_bad)
    (r₀ c₀ : Fin n)
    (huniq : ∀ c : Fin n, dI n r₀ c (L r₀ c) = maxR r₀ → c = c₀) :
    ∀ T : Fin n → Fin n, IsTransversal n L T → T r₀ = c₀ := by
  intro T hT
  have hmod := delta_sum_even n m hnm hm L T hT
  set S := ∑ r : Fin n, dI n r (T r) (L r (T r))
  have hSle : S ≤ (m : ℤ) := by
    rw [← hsum_max]; exact Finset.sum_le_sum (fun r _ => hhi r (T r))
  have hSge : -(m : ℤ) ≤ S := le_trans hsum_min (Finset.sum_le_sum (fun r _ => hlo r (T r)))
  have hS_ne_neg : S ≠ -(m : ℤ) := by
    intro hneg
    have hmin_eq : ∑ r : Fin n, minR r = S := by
      have h1 : ∑ r : Fin n, minR r ≤ S := Finset.sum_le_sum (fun r _ => hlo r (T r))
      omega
    have hall_min : ∀ r : Fin n, dI n r (T r) (L r (T r)) = minR r := by
      intro r
      by_contra hne
      have hlt : minR r < dI n r (T r) (L r (T r)) := lt_of_le_of_ne (hlo r (T r)) (Ne.symm hne)
      have hsum_lt : ∑ x : Fin n, minR x < S :=
        Finset.sum_lt_sum (fun x _ => hlo x (T x)) ⟨r, Finset.mem_univ r, hlt⟩
      omega
    have hc1 : T r₁ = c_bad := hmin1 (T r₁) (hall_min r₁)
    have hc2 : T r₂ = c_bad := hmin2 (T r₂) (hall_min r₂)
    exact hr12 (hT.1.1 (hc1.trans hc2.symm))
  have hSgt : -(m : ℤ) < S := lt_of_le_of_ne hSge hS_ne_neg.symm
  have hnmZ : (n : ℤ) = 2 * (m : ℤ) := by omega
  have hdiv := Int.emod_add_mul_ediv S (n : ℤ)
  rw [hmod] at hdiv
  have hq0 : S / (n : ℤ) = 0 := by nlinarith
  have hSeq : S = (m : ℤ) := by nlinarith
  have hall_max : ∀ r : Fin n, dI n r (T r) (L r (T r)) = maxR r := by
    intro r
    by_contra hne
    have hlt : dI n r (T r) (L r (T r)) < maxR r := lt_of_le_of_ne (hhi r (T r)) hne
    have hsum_lt : S < ∑ x : Fin n, maxR x :=
      Finset.sum_lt_sum (fun x _ => hhi x (T x)) ⟨r, Finset.mem_univ r, hlt⟩
    rw [hsum_max] at hsum_lt; omega
  exact huniq (T r₀) (hall_max r₀)

-- Verified decidable checkers for finite orders (pure kernel decide)
def isInjFin (n : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => !(f i == f j) || (i == j)

lemma bjx {n : ℕ} {f : Fin n → Fin n} (h : isInjFin n f = true) :
    Function.Bijective f := by
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  simp only [isInjFin, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h i (List.mem_finRange i) j (List.mem_finRange j) with hne | heq
  · exact (hne hij).elim
  · exact heq

def checkLatin (n : ℕ) (L : Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun r => isInjFin n (L r)) &&
  (List.finRange n).all (fun c => isInjFin n (fun r => L r c))

lemma ilc {n : ℕ} {L : Fin n → Fin n → Fin n}
    (h : checkLatin n L = true) : IsLatinSquare n L := by
  simp only [checkLatin, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun r => bjx (h.1 r (List.mem_finRange r)),
         fun c => bjx (h.2 c (List.mem_finRange c))⟩

def checkTrans (n : ℕ) (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Bool :=
  isInjFin n T && isInjFin n (fun r => L r (T r))

lemma itc {n : ℕ} {L : Fin n → Fin n → Fin n} {T : Fin n → Fin n}
    (h : checkTrans n L T = true) : IsTransversal n L T := by
  simp only [checkTrans, Bool.and_eq_true] at h
  exact ⟨bjx h.1, bjx h.2⟩

def noDisjAux (n : ℕ) (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) :
    ℕ → ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, _, _, _ => false
  | fuel + 1, r, usedC, usedS =>
    if hr : r < n then
      (List.finRange n).all fun c =>
        if (c == T ⟨r, hr⟩) || usedC.contains c || usedS.contains (L ⟨r, hr⟩ c) then true
        else noDisjAux n L T fuel (r + 1) (c :: usedC) (L ⟨r, hr⟩ c :: usedS)
    else false

lemma noDisjAux_sound (n : ℕ) (L : Fin n → Fin n → Fin n) (T T' : Fin n → Fin n)
    (hT' : IsTransversal n L T') (hdisj : ∀ i : Fin n, T i ≠ T' i) :
    ∀ (fuel r : ℕ) (usedC usedS : List (Fin n)),
      n - r = fuel →
      (∀ i : Fin n, i.val < r → T' i ∈ usedC ∧ L i (T' i) ∈ usedS) →
      (∀ c ∈ usedC, ∃ i : Fin n, i.val < r ∧ T' i = c) →
      (∀ s ∈ usedS, ∃ i : Fin n, i.val < r ∧ L i (T' i) = s) →
      noDisjAux n L T fuel r usedC usedS = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro r usedC usedS _ _ _ _
    rfl
  | succ k ih =>
    intro r usedC usedS hd hsub hC hS
    have hr : r < n := by omega
    simp only [noDisjAux, dif_pos hr, List.all_eq_false]
    refine ⟨T' ⟨r, hr⟩, List.mem_finRange _, ?_⟩
    have hne : (T' ⟨r, hr⟩ == T ⟨r, hr⟩) = false :=
      beq_eq_false_iff_ne.mpr (hdisj ⟨r, hr⟩).symm
    have hnotC : usedC.contains (T' ⟨r, hr⟩) = false := by
      rw [Bool.eq_false_iff]; intro hm
      rcases hC _ (List.contains_iff_mem.mp hm) with ⟨i, hir, hi⟩
      have heq := hT'.1.1 hi
      have : i.val = r := congrArg Fin.val heq
      omega
    have hnotS : usedS.contains (L ⟨r, hr⟩ (T' ⟨r, hr⟩)) = false := by
      rw [Bool.eq_false_iff]; intro hm
      rcases hS _ (List.contains_iff_mem.mp hm) with ⟨i, hir, hi⟩
      have heq := hT'.2.1 hi
      have : i.val = r := congrArg Fin.val heq
      omega
    simp only [hne, hnotC, hnotS, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true]
    refine ih (r + 1) (T' ⟨r, hr⟩ :: usedC) (L ⟨r, hr⟩ (T' ⟨r, hr⟩) :: usedS) (by omega) ?_ ?_ ?_
    · intro i hi
      by_cases hir : i.val = r
      · have hieq : i = ⟨r, hr⟩ := Fin.ext hir
        subst hieq; exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · rcases hsub i (by omega) with ⟨h1, h2⟩
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨⟨r, hr⟩, by dsimp only; omega, rfl⟩
      · rcases hC c hc' with ⟨i, hir, hi⟩; exact ⟨i, by omega, hi⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨⟨r, hr⟩, by dsimp only; omega, rfl⟩
      · rcases hS s hs' with ⟨i, hir, hi⟩; exact ⟨i, by omega, hi⟩

lemma dominant_of_noDisj {n : ℕ} {L : Fin n → Fin n → Fin n} {T : Fin n → Fin n}
    (hT : IsTransversal n L T) (hno : noDisjAux n L T n 0 [] [] = true) :
    IsDominantTransversal n L T := by
  refine ⟨hT, fun T' hT' => ?_⟩
  by_contra hall
  push Not at hall
  have hfalse := noDisjAux_sound n L T T' hT' hall n 0 [] [] (Nat.sub_zero n)
    (fun i hi => (Nat.not_lt_zero _ hi).elim) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => (List.not_mem_nil h).elim)
  rw [hno] at hfalse; exact Bool.noConfusion hfalse

/-! ## Section 3: Small Orders n = 5, 7, 8 -/

def tblLookup (n : ℕ) (hn : 0 < n) (rows : List (List ℕ)) (r c : Fin n) : Fin n :=
  ⟨((rows.getD r.val []).getD c.val 0) % n, Nat.mod_lt _ hn⟩

def L5 : Fin 5 → Fin 5 → Fin 5 :=
  tblLookup 5 (by decide)
    [[0,1,2,3,4],
     [1,0,3,4,2],
     [2,3,4,0,1],
     [3,4,1,2,0],
     [4,2,0,1,3]]

def T5 : Fin 5 → Fin 5 := fun r => ⟨([2,0,3,1,4].getD r.val 0) % 5, Nat.mod_lt _ (by decide)⟩

lemma exists_dom_5 :
    ∃ L : Fin 5 → Fin 5 → Fin 5, IsLatinSquare 5 L ∧ ∃ T : Fin 5 → Fin 5, IsDominantTransversal 5 L T :=
  ⟨L5, ilc (by decide), T5,
   dominant_of_noDisj (itc (by decide)) (by decide)⟩

def L7 : Fin 7 → Fin 7 → Fin 7 :=
  tblLookup 7 (by decide)
    [[1,0,2,6,5,4,3],
     [0,2,1,4,3,6,5],
     [2,1,0,5,6,3,4],
     [6,4,5,3,1,2,0],
     [5,3,6,1,4,0,2],
     [4,6,3,2,0,5,1],
     [3,5,4,0,2,1,6]]

def T7 : Fin 7 → Fin 7 := fun r => r

lemma exists_dom_7 :
    ∃ L : Fin 7 → Fin 7 → Fin 7, IsLatinSquare 7 L ∧ ∃ T : Fin 7 → Fin 7, IsDominantTransversal 7 L T :=
  ⟨L7, ilc (by decide), T7,
   dominant_of_noDisj (itc (by decide)) (by decide)⟩

def L8 : Fin 8 → Fin 8 → Fin 8 :=
  tblLookup 8 (by decide)
    [[3,7,6,0,4,5,2,1],
     [7,2,1,4,5,3,6,0],
     [6,1,4,5,2,7,0,3],
     [0,5,7,6,1,2,3,4],
     [4,3,2,7,0,1,5,6],
     [5,4,3,1,6,0,7,2],
     [2,6,0,3,7,4,1,5],
     [1,0,5,2,3,6,4,7]]

def T8 : Fin 8 → Fin 8 := fun r => ⟨([7,0,4,3,6,2,5,1].getD r.val 0) % 8, Nat.mod_lt _ (by decide)⟩

lemma exists_dom_8 :
    ∃ L : Fin 8 → Fin 8 → Fin 8, IsLatinSquare 8 L ∧ ∃ T : Fin 8 → Fin 8, IsDominantTransversal 8 L T :=
  ⟨L8, ilc (by decide), T8,
   dominant_of_noDisj (itc (by decide)) (by decide)⟩

/-! ## Section 4: Odd Orders n = 4k + 1 (k ≥ 2) via Explicit Block Square M_{4k+1} -/

def Mkn (k r c : ℕ) : ℕ :=
  let m := 2 * k
  if r < m ∧ c < m then
    if r = m - 1 ∧ c = m - 1 then m - 1
    else if r = m - 1 then (2 * c) % (m - 1)
    else if c = m - 1 then (2 * r) % (m - 1)
    else if r = c then m - 1
    else (r + c) % (m - 1)
  else if r < m then m + (r + (c - m)) % (m + 1)
  else if c < m then m + ((r - m) + c) % (m + 1)
  else
    let r1 := r - m
    let c1 := c - m
    if r1 = c1 then m + (r1 + m) % (m + 1)
    else ((c1 + m + 1 - r1) % (m + 1)) - 1

lemma M4k1_nat_lt {k r c : ℕ} (hk : 2 ≤ k) (hr : r < 4 * k + 1) (hc : c < 4 * k + 1) :
    Mkn k r c < 4 * k + 1 := by
  unfold Mkn; dsimp only
  have hm1 : 0 < 2 * k - 1 := by omega
  have hm2 : 0 < 2 * k + 1 := by omega
  split_ifs <;> have := Nat.mod_lt (2 * c) hm1 <;> have := Nat.mod_lt (2 * r) hm1 <;>
    have := Nat.mod_lt (r + c) hm1 <;> have := Nat.mod_lt (r + (c - 2 * k)) hm2 <;>
    have := Nat.mod_lt (r - 2 * k + c) hm2 <;> have := Nat.mod_lt (r - 2 * k + 2 * k) hm2 <;>
    have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2 <;> omega

def M4k1 (k : ℕ) (hk : 2 ≤ k) (r c : Fin (4 * k + 1)) : Fin (4 * k + 1) :=
  ⟨Mkn k r.val c.val, M4k1_nat_lt hk r.isLt c.isLt⟩

lemma mtm {k a b : ℕ} (hk : 2 ≤ k) (ha : a < 2 * k - 1) (hb : b < 2 * k - 1)
    (h : (2 * a) % (2 * k - 1) = (2 * b) % (2 * k - 1)) : a = b := by
  by_cases ha' : 2 * a < 2 * k - 1 <;> by_cases hb' : 2 * b < 2 * k - 1
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega : 2 * b - (2 * k - 1) < 2 * k - 1)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : 2 * a - (2 * k - 1) < 2 * k - 1),
      Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : 2 * a - (2 * k - 1) < 2 * k - 1),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : 2 * b - (2 * k - 1) < 2 * k - 1)] at h; omega

lemma mod_sub_ge_one {m r1 c1 : ℕ} (hr1 : r1 < m) (hc1 : c1 < m) (hne : r1 ≠ c1) :
    1 ≤ (c1 + m - r1) % m := by
  by_cases hlt : c1 < r1
  · rw [Nat.mod_eq_of_lt (by omega : c1 + m - r1 < m)]; omega
  · rw [show c1 + m - r1 = (c1 - r1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : c1 - r1 < m)]; omega

lemma mod_sub_right_inj {m r c₁ c₂ : ℕ} (hr : r < m) (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (h : (c₁ + m - r) % m = (c₂ + m - r) % m) : c₁ = c₂ := by
  have h1 : (c₁ + (m - r)) % m = (c₂ + (m - r)) % m := by
    simpa [Nat.add_sub_assoc (le_of_lt hr)] using h
  exact nam hc₁ hc₂ h1

lemma mod_sub_left_inj {m c r₁ r₂ : ℕ} (hc : c < m) (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (h : (c + m - r₁) % m = (c + m - r₂) % m) : r₁ = r₂ := by
  have h1 : ∀ r < m, (c + m - r) % m = if c < r then c + m - r else c - r := by
    intro r hr; split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show c + m - r = (c - r) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1 r₁ hr₁, h1 r₂ hr₂] at h
  split_ifs at h <;> omega

lemma M4k1_latin {k : ℕ} (hk : 2 ≤ k) : IsLatinSquare (4 * k + 1) (M4k1 k hk) := by
  have hm1 : 0 < 2 * k - 1 := by omega
  have hm2 : 0 < 2 * k + 1 := by omega
  constructor
  · intro ⟨r, hr⟩
    rw [← Finite.injective_iff_bijective]
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    have hv : Mkn k r c₁ = Mkn k r c₂ := congrArg Fin.val heq
    apply Fin.ext; dsimp only
    unfold Mkn at hv; dsimp only at hv
    by_cases hr_m : r < 2 * k
    · by_cases hc1_m : c₁ < 2 * k <;> by_cases hc2_m : c₂ < 2 * k
      · simp only [hr_m, hc1_m, hc2_m, and_self, ↓reduceIte] at hv
        split_ifs at hv
        all_goals
          first
          | exact mtm hk (by omega) (by omega) hv
          | exact nam (n := 2 * k - 1) (a := c₁) (b := c₂) (c := r)
              (by omega) (by omega) (by simpa [add_comm] using hv)
          | (have := nam (n := 2 * k - 1) (a := c₁) (b := r) (c := r)
              (by omega) (by omega) (by rw [show r + r = 2 * r by omega, add_comm c₁ r]; exact hv); omega)
          | (have := nam (n := 2 * k - 1) (a := c₂) (b := r) (c := r)
              (by omega) (by omega) (by rw [show r + r = 2 * r by omega, add_comm c₂ r]; exact hv.symm); omega)
          | (have := Nat.mod_lt (2 * c₁) hm1; have := Nat.mod_lt (2 * c₂) hm1;
             have := Nat.mod_lt (2 * r) hm1; have := Nat.mod_lt (r + c₁) hm1;
             have := Nat.mod_lt (r + c₂) hm1; omega)
      · exfalso
        simp only [hr_m, hc1_m, hc2_m, and_true, and_false, ↓reduceIte] at hv
        split_ifs at hv
        all_goals (have := Nat.mod_lt (2 * c₁) hm1; have := Nat.mod_lt (2 * r) hm1; have := Nat.mod_lt (r + c₁) hm1; omega)
      · exfalso
        simp only [hr_m, hc1_m, hc2_m, and_true, and_false, ↓reduceIte] at hv
        split_ifs at hv
        all_goals (have := Nat.mod_lt (2 * c₂) hm1; have := Nat.mod_lt (2 * r) hm1; have := Nat.mod_lt (r + c₂) hm1; omega)
      · simp only [hr_m, hc1_m, hc2_m, and_false, ↓reduceIte] at hv
        have hmod : (c₁ - 2 * k + r) % (2 * k + 1) = (c₂ - 2 * k + r) % (2 * k + 1) := by
          rw [add_comm (c₁ - 2 * k) r, add_comm (c₂ - 2 * k) r]; omega
        have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
        omega
    · by_cases hc1_m : c₁ < 2 * k <;> by_cases hc2_m : c₂ < 2 * k
      · simp only [hr_m, hc1_m, hc2_m, false_and, ↓reduceIte] at hv
        have hmod : (c₁ + (r - 2 * k)) % (2 * k + 1) = (c₂ + (r - 2 * k)) % (2 * k + 1) := by
          rw [add_comm c₁, add_comm c₂]; omega
        exact nam (n := 2 * k + 1) (by omega) (by omega) hmod
      · simp only [hr_m, hc1_m, hc2_m, false_and, ↓reduceIte] at hv
        split_ifs at hv
        · have hmod : (c₁ + (r - 2 * k)) % (2 * k + 1) = (2 * k + (r - 2 * k)) % (2 * k + 1) := by
            rw [add_comm c₁ (r - 2 * k), add_comm (2 * k) (r - 2 * k)]; omega
          have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
          omega
        · have := Nat.mod_lt (c₂ - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2; omega
      · simp only [hr_m, hc1_m, hc2_m, false_and, ↓reduceIte] at hv
        split_ifs at hv
        · have hmod : (2 * k + (r - 2 * k)) % (2 * k + 1) = (c₂ + (r - 2 * k)) % (2 * k + 1) := by
            rw [add_comm (2 * k) (r - 2 * k), add_comm c₂ (r - 2 * k)]; omega
          have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
          omega
        · have := Nat.mod_lt (c₁ - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2; omega
      · simp only [hr_m, hc1_m, hc2_m, false_and, ↓reduceIte] at hv
        split_ifs at hv
        · omega
        · have := Nat.mod_lt (c₂ - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2; omega
        · have := Nat.mod_lt (c₁ - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2; omega
        · have h1 := mod_sub_ge_one (m := 2 * k + 1) (r1 := r - 2 * k) (c1 := c₁ - 2 * k) (by omega) (by omega) (by omega)
          have h2 := mod_sub_ge_one (m := 2 * k + 1) (r1 := r - 2 * k) (c1 := c₂ - 2 * k) (by omega) (by omega) (by omega)
          have hmod : (c₁ - 2 * k + (2 * k + 1) - (r - 2 * k)) % (2 * k + 1) =
              (c₂ - 2 * k + (2 * k + 1) - (r - 2 * k)) % (2 * k + 1) := by
            rw [add_assoc (c₁ - 2 * k) (2 * k) 1, add_assoc (c₂ - 2 * k) (2 * k) 1] at hv; omega
          have := mod_sub_right_inj (by omega) (by omega) (by omega) hmod
          omega
  · intro ⟨c, hc⟩
    rw [← Finite.injective_iff_bijective]
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    have hv : Mkn k r₁ c = Mkn k r₂ c := congrArg Fin.val heq
    apply Fin.ext; dsimp only
    unfold Mkn at hv; dsimp only at hv
    by_cases hc_m : c < 2 * k
    · by_cases hr1_m : r₁ < 2 * k <;> by_cases hr2_m : r₂ < 2 * k
      · simp only [hc_m, hr1_m, hr2_m, and_self, ↓reduceIte] at hv
        split_ifs at hv
        all_goals
          first
          | exact mtm hk (by omega) (by omega) hv
          | exact nam (n := 2 * k - 1) (by omega) (by omega) hv
          | (have := nam (n := 2 * k - 1) (a := r₁) (b := c) (c := c)
              (by omega) (by omega) (by rw [show c + c = 2 * c by omega]; exact hv); omega)
          | (have := nam (n := 2 * k - 1) (a := r₂) (b := c) (c := c)
              (by omega) (by omega) (by rw [show c + c = 2 * c by omega]; exact hv.symm); omega)
          | (have := Nat.mod_lt (2 * c) hm1; have := Nat.mod_lt (2 * r₁) hm1;
             have := Nat.mod_lt (2 * r₂) hm1; have := Nat.mod_lt (r₁ + c) hm1;
             have := Nat.mod_lt (r₂ + c) hm1; omega)
      · exfalso
        simp only [hc_m, hr1_m, hr2_m, and_self, false_and, ↓reduceIte] at hv
        split_ifs at hv
        all_goals (have := Nat.mod_lt (2 * c) hm1; have := Nat.mod_lt (2 * r₁) hm1; have := Nat.mod_lt (r₁ + c) hm1; omega)
      · exfalso
        simp only [hc_m, hr1_m, hr2_m, and_self, false_and, ↓reduceIte] at hv
        split_ifs at hv
        all_goals (have := Nat.mod_lt (2 * c) hm1; have := Nat.mod_lt (2 * r₂) hm1; have := Nat.mod_lt (r₂ + c) hm1; omega)
      · simp only [hc_m, hr1_m, hr2_m, false_and, ↓reduceIte] at hv
        have hmod : (r₁ - 2 * k + c) % (2 * k + 1) = (r₂ - 2 * k + c) % (2 * k + 1) := by omega
        have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
        omega
    · by_cases hr1_m : r₁ < 2 * k <;> by_cases hr2_m : r₂ < 2 * k
      · simp only [hc_m, hr1_m, hr2_m, and_false, ↓reduceIte] at hv
        have hmod : (r₁ + (c - 2 * k)) % (2 * k + 1) = (r₂ + (c - 2 * k)) % (2 * k + 1) := by omega
        exact nam (n := 2 * k + 1) (by omega) (by omega) hmod
      · simp only [hc_m, hr1_m, hr2_m, and_false, ↓reduceIte] at hv
        split_ifs at hv
        · have hmod : (r₁ + (c - 2 * k)) % (2 * k + 1) = (2 * k + (c - 2 * k)) % (2 * k + 1) := by
            have heq' : r₂ - 2 * k + 2 * k = 2 * k + (c - 2 * k) := by omega
            rw [heq'] at hv; omega
          have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
          omega
        · have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r₂ - 2 * k)) hm2; omega
      · simp only [hc_m, hr1_m, hr2_m, and_false, ↓reduceIte] at hv
        split_ifs at hv
        · have hmod : (2 * k + (c - 2 * k)) % (2 * k + 1) = (r₂ + (c - 2 * k)) % (2 * k + 1) := by
            have heq' : r₁ - 2 * k + 2 * k = 2 * k + (c - 2 * k) := by omega
            rw [heq'] at hv; omega
          have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
          omega
        · have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r₁ - 2 * k)) hm2; omega
      · simp only [hc_m, hr1_m, hr2_m, and_false, ↓reduceIte] at hv
        split_ifs at hv
        · omega
        · have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r₂ - 2 * k)) hm2; omega
        · have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r₁ - 2 * k)) hm2; omega
        · have h1 := mod_sub_ge_one (m := 2 * k + 1) (r1 := r₁ - 2 * k) (c1 := c - 2 * k) (by omega) (by omega) (by omega)
          have h2 := mod_sub_ge_one (m := 2 * k + 1) (r1 := r₂ - 2 * k) (c1 := c - 2 * k) (by omega) (by omega) (by omega)
          have hmod : (c - 2 * k + (2 * k + 1) - (r₁ - 2 * k)) % (2 * k + 1) =
              (c - 2 * k + (2 * k + 1) - (r₂ - 2 * k)) % (2 * k + 1) := by
            rw [add_assoc (c - 2 * k) (2 * k) 1] at hv; omega
          have := mod_sub_left_inj (by omega) (by omega) (by omega) hmod
          omega

def T4k1 (k : ℕ) (hk : 2 ≤ k) (r : Fin (4 * k + 1)) : Fin (4 * k + 1) :=
  ⟨if r.val < 2 * k - 1 then (r.val + 1) % (2 * k - 1) else r.val, by
    have hr := r.isLt
    split_ifs
    · have := Nat.mod_lt (r.val + 1) (by omega : 0 < 2 * k - 1); omega
    · omega⟩

lemma exists_dom_4k1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ L : Fin (4 * k + 1) → Fin (4 * k + 1) → Fin (4 * k + 1),
      IsLatinSquare (4 * k + 1) L ∧
      ∃ T : Fin (4 * k + 1) → Fin (4 * k + 1), IsDominantTransversal (4 * k + 1) L T := by
  refine ⟨M4k1 k hk, M4k1_latin hk, T4k1 k hk, ?_, ?_⟩
  · constructor
    · rw [← Finite.injective_iff_bijective]
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
      have hv := congrArg Fin.val heq
      dsimp only [T4k1] at hv
      apply Fin.ext; dsimp only
      split_ifs at hv
      · exact nam (n := 2 * k - 1) (by omega) (by omega) hv
      · have := Nat.mod_lt (r₁ + 1) (by omega : 0 < 2 * k - 1); omega
      · have := Nat.mod_lt (r₂ + 1) (by omega : 0 < 2 * k - 1); omega
      · exact hv
    · rw [← Finite.injective_iff_bijective]
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
      have hv := congrArg Fin.val heq
      dsimp only [M4k1, T4k1] at hv
      apply Fin.ext; dsimp only
      have hval : ∀ r : ℕ, r < 4 * k + 1 →
          Mkn k r (if r < 2 * k - 1 then (r + 1) % (2 * k - 1) else r) =
            if r < 2 * k - 1 then (2 * r + 1) % (2 * k - 1)
            else if r = 2 * k - 1 then 2 * k - 1
            else 2 * k + (r - 2 * k + 2 * k) % (2 * k + 1) := by
        intro r hr
        unfold Mkn; dsimp only
        by_cases h1 : r < 2 * k - 1
        · have hmod_lt : (r + 1) % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
          have hne_r : r ≠ (r + 1) % (2 * k - 1) := by
            by_cases hlast : r + 1 = 2 * k - 1
            · rw [hlast, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 2 * k - 1)]; omega
          simp only [h1, ↓reduceIte]
          rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hne_r]
          rw [Nat.add_mod_mod, show r + (r + 1) = 2 * r + 1 by omega]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : r = 2 * k - 1
          · subst h2; simp only [↓reduceIte]; rw [if_pos (by omega)]; simp
          · simp only [h2, ↓reduceIte]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hval r₁ hr₁, hval r₂ hr₂] at hv
      have hm1 : 0 < 2 * k - 1 := by omega
      have hm2 : 0 < 2 * k + 1 := by omega
      split_ifs at hv
      · have hmod : (2 * r₁) % (2 * k - 1) = (2 * r₂) % (2 * k - 1) := by
          have h1 : ((2 * r₁) % (2 * k - 1) + 1) % (2 * k - 1) = ((2 * r₂) % (2 * k - 1) + 1) % (2 * k - 1) := by
            rw [Nat.mod_add_mod, Nat.mod_add_mod]
            exact hv
          exact nam (Nat.mod_lt _ hm1) (Nat.mod_lt _ hm1) h1
        exact mtm hk (by omega) (by omega) hmod
      · have := Nat.mod_lt (2 * r₁ + 1) hm1; omega
      · have := Nat.mod_lt (2 * r₁ + 1) hm1; omega
      · have := Nat.mod_lt (2 * r₂ + 1) hm1; omega
      · omega
      · omega
      · have := Nat.mod_lt (2 * r₂ + 1) hm1; omega
      · omega
      · have hmod : (r₁ - 2 * k + 2 * k) % (2 * k + 1) = (r₂ - 2 * k + 2 * k) % (2 * k + 1) := by omega
        have := nam (n := 2 * k + 1) (by omega) (by omega) hmod
        omega
  · intro T' hT'
    let θ : Fin (4 * k + 1) → ZMod 2 := fun x => if x.val < 2 * k then 0 else 1
    let Δ₂ : Fin (4 * k + 1) → Fin (4 * k + 1) → ZMod 2 :=
      fun r c => θ (M4k1 k hk r c) - θ r - θ c
    have hΔ₂_eq : ∀ r c : Fin (4 * k + 1), Δ₂ r c = if 2 * k ≤ r.val ∧ r = c then 1 else 0 := by
      intro ⟨r, hr⟩ ⟨c, hc⟩
      dsimp only [Δ₂, θ, M4k1]
      have hsym_lt : Mkn k r c < 2 * k ↔
          (r < 2 * k ∧ c < 2 * k) ∨ (2 * k ≤ r ∧ 2 * k ≤ c ∧ r ≠ c) := by
        unfold Mkn; dsimp only
        have hm1 : 0 < 2 * k - 1 := by omega
        have hm2 : 0 < 2 * k + 1 := by omega
        split_ifs
        all_goals (have := Nat.mod_lt (2 * c) hm1; have := Nat.mod_lt (2 * r) hm1; have := Nat.mod_lt (r + c) hm1; have := Nat.mod_lt (c - 2 * k + 2 * k + 1 - (r - 2 * k)) hm2; omega)
      by_cases hr_m : r < 2 * k <;> by_cases hc_m : c < 2 * k
      · have hs : Mkn k r c < 2 * k := hsym_lt.mpr (Or.inl ⟨hr_m, hc_m⟩)
        have hnc : ¬ (2 * k ≤ r ∧ (⟨r, hr⟩ : Fin (4 * k + 1)) = ⟨c, hc⟩) := by
          rintro ⟨h1, _⟩; omega
        rw [if_pos hs, if_pos hr_m, if_pos hc_m, if_neg hnc]; decide
      · have hs : ¬ Mkn k r c < 2 * k := by rw [hsym_lt]; omega
        have hnc : ¬ (2 * k ≤ r ∧ (⟨r, hr⟩ : Fin (4 * k + 1)) = ⟨c, hc⟩) := by
          rintro ⟨h1, _⟩; omega
        rw [if_neg hs, if_pos hr_m, if_neg hc_m, if_neg hnc]; decide
      · have hs : ¬ Mkn k r c < 2 * k := by rw [hsym_lt]; omega
        have hnc : ¬ (2 * k ≤ r ∧ (⟨r, hr⟩ : Fin (4 * k + 1)) = ⟨c, hc⟩) := by
          rintro ⟨_, h⟩; have := congrArg Fin.val h; dsimp only at this; omega
        rw [if_neg hs, if_neg hr_m, if_pos hc_m, if_neg hnc]; decide
      · by_cases hrc : r = c
        · have hs : ¬ Mkn k r c < 2 * k := by rw [hsym_lt]; omega
          have hc_yes : 2 * k ≤ r ∧ (⟨r, hr⟩ : Fin (4 * k + 1)) = ⟨c, hc⟩ := ⟨by omega, Fin.ext hrc⟩
          rw [if_neg hs, if_neg hr_m, if_neg hc_m, if_pos hc_yes]; decide
        · have hs : Mkn k r c < 2 * k := hsym_lt.mpr (Or.inr ⟨by omega, by omega, hrc⟩)
          have hnc : ¬ (2 * k ≤ r ∧ (⟨r, hr⟩ : Fin (4 * k + 1)) = ⟨c, hc⟩) := by
            rintro ⟨_, h⟩; exact hrc (congrArg Fin.val h)
          rw [if_pos hs, if_neg hr_m, if_neg hc_m, if_neg hnc]; decide
    have hsum_θ : ∑ r : Fin (4 * k + 1), θ r = 1 := by
      have hcard : (Finset.univ.filter (fun r : Fin (4 * k + 1) => ¬ r.val < 2 * k)).card = 2 * k + 1 := by
        have hbij : (Finset.univ.filter (fun r : Fin (4 * k + 1) => ¬ r.val < 2 * k)).card =
            (Finset.Ico (2 * k) (4 * k + 1)).card := by
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_Ico]; exact ⟨by omega, r.isLt⟩
          · intro _ _ _ _ h; exact Fin.ext h
          · intro a ha; rw [Finset.mem_Ico] at ha
            exact ⟨⟨a, ha.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      calc ∑ r : Fin (4 * k + 1), θ r
          = ∑ r ∈ Finset.univ.filter (fun r : Fin (4 * k + 1) => ¬ r.val < 2 * k), (1 : ZMod 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (4 * k + 1) => ¬ r.val < 2 * k)]
            have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (4 * k + 1) => ¬ ¬ r.val < 2 * k), θ r = 0 :=
              Finset.sum_eq_zero (fun r hr => by simp only [θ, not_not.mp (Finset.mem_filter.mp hr).2, ↓reduceIte])
            rw [hz, add_zero]
            refine Finset.sum_congr rfl (fun r hr => by simp only [θ, (Finset.mem_filter.mp hr).2, ↓reduceIte])
        _ = ((2 * k + 1 : ℕ) : ZMod 2) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        _ = 1 := by
            push_cast
            have h2 : (2 : ZMod 2) = 0 := rfl
            rw [h2, zero_mul, zero_add]
    have hsum_Δ : ∑ r : Fin (4 * k + 1), Δ₂ r (T' r) = 1 := by
      have h1 : ∑ r : Fin (4 * k + 1), Δ₂ r (T' r) =
          (∑ r : Fin (4 * k + 1), θ (M4k1 k hk r (T' r))) -
          (∑ r : Fin (4 * k + 1), θ r) -
          (∑ r : Fin (4 * k + 1), θ (T' r)) := by
        simp only [Δ₂, Finset.sum_sub_distrib]
      rw [h1]
      have hS : ∑ r : Fin (4 * k + 1), θ (M4k1 k hk r (T' r)) = ∑ r : Fin (4 * k + 1), θ r :=
        Equiv.sum_comp (Equiv.ofBijective _ hT'.2) θ
      have hC : ∑ r : Fin (4 * k + 1), θ (T' r) = ∑ r : Fin (4 * k + 1), θ r :=
        Equiv.sum_comp (Equiv.ofBijective _ hT'.1) θ
      rw [hS, hC, sub_self, zero_sub, hsum_θ]; decide
    have hex : ∃ r : Fin (4 * k + 1), Δ₂ r (T' r) ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ r : Fin (4 * k + 1), Δ₂ r (T' r) = 0 := Finset.sum_eq_zero (fun r _ => hall r)
      rw [this] at hsum_Δ; exact (by decide : (0 : ZMod 2) ≠ 1) hsum_Δ
    rcases hex with ⟨r, hr⟩
    rw [hΔ₂_eq] at hr
    have hcond : 2 * k ≤ r.val ∧ r = T' r := by
      by_contra hnc; rw [if_neg hnc] at hr; exact hr rfl
    refine ⟨r, ?_⟩
    apply Fin.ext; dsimp only [T4k1]
    rw [if_neg (by omega)]; exact congrArg Fin.val hcond.2

/-! ## Section 5: Even Orders n ≥ 10 via Families T_{6k}, U_{6k+2}, V_{6k+4} -/

def mDS (n : ℕ) (hn : 0 < n) (d : ℕ → ℕ → ℤ) (r c : Fin n) : Fin n :=
  mkMod n hn ((r.val : ℤ) + (c.val : ℤ) + d r.val c.val)

lemma iac {n : ℕ} (hn : 4 ≤ n) (b : ℕ) (hb : b < n) (d : ℤ)
    (hd1 : -3 ≤ d) (hd2 : d ≤ 3) :
    ((b : ℤ) + d) % (n : ℤ) =
      if (b : ℤ) + d < 0 then (b : ℤ) + d + (n : ℤ)
      else if (n : ℤ) ≤ (b : ℤ) + d then (b : ℤ) + d - (n : ℤ)
      else (b : ℤ) + d := by
  split_ifs
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

lemma mkDeltaSq_latin {n : ℕ} (hn : 4 ≤ n) (d : ℕ → ℕ → ℤ)
    (hrow_inj : ∀ a < n, ∀ b₁ < n, ∀ b₂ < n,
      ((b₁ : ℤ) + d a b₁) % (n : ℤ) = ((b₂ : ℤ) + d a b₂) % (n : ℤ) → b₁ = b₂)
    (hcol_inj : ∀ b < n, ∀ a₁ < n, ∀ a₂ < n,
      ((a₁ : ℤ) + d a₁ b) = ((a₂ : ℤ) + d a₂ b) → a₁ = a₂)
    (hcol_rng : ∀ b < n, ∀ a < n, 0 ≤ (a : ℤ) + d a b ∧ (a : ℤ) + d a b < (n : ℤ)) :
    IsLatinSquare n (mDS n (by omega) d) := by
  constructor
  · intro ⟨r, hr⟩
    rw [← Finite.injective_iff_bijective]
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    have hv : (((r : ℤ) + (c₁ : ℤ) + d r c₁) % (n : ℤ)).toNat =
        (((r : ℤ) + (c₂ : ℤ) + d r c₂) % (n : ℤ)).toNat := congrArg Fin.val heq
    have h01 := Int.emod_nonneg ((r : ℤ) + (c₁ : ℤ) + d r c₁) (by omega : (n : ℤ) ≠ 0)
    have h02 := Int.emod_nonneg ((r : ℤ) + (c₂ : ℤ) + d r c₂) (by omega : (n : ℤ) ≠ 0)
    have hmod : ((r : ℤ) + (c₁ : ℤ) + d r c₁) % (n : ℤ) =
        ((r : ℤ) + (c₂ : ℤ) + d r c₂) % (n : ℤ) := by omega
    have hsub : ((c₁ : ℤ) + d r c₁) % (n : ℤ) = ((c₂ : ℤ) + d r c₂) % (n : ℤ) := by
      have h1 : (((r : ℤ) + (c₁ : ℤ) + d r c₁) - (r : ℤ)) % (n : ℤ) =
          (((r : ℤ) + (c₂ : ℤ) + d r c₂) - (r : ℤ)) % (n : ℤ) := by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]
      have ha1 : (r : ℤ) + (c₁ : ℤ) + d r c₁ - (r : ℤ) = (c₁ : ℤ) + d r c₁ := by ring
      have ha2 : (r : ℤ) + (c₂ : ℤ) + d r c₂ - (r : ℤ) = (c₂ : ℤ) + d r c₂ := by ring
      rw [ha1, ha2] at h1; exact h1
    exact Fin.ext (hrow_inj r hr c₁ hc₁ c₂ hc₂ hsub)
  · intro ⟨c, hc⟩
    rw [← Finite.injective_iff_bijective]
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    have hv : (((r₁ : ℤ) + (c : ℤ) + d r₁ c) % (n : ℤ)).toNat =
        (((r₂ : ℤ) + (c : ℤ) + d r₂ c) % (n : ℤ)).toNat := congrArg Fin.val heq
    have h01 := Int.emod_nonneg ((r₁ : ℤ) + (c : ℤ) + d r₁ c) (by omega : (n : ℤ) ≠ 0)
    have h02 := Int.emod_nonneg ((r₂ : ℤ) + (c : ℤ) + d r₂ c) (by omega : (n : ℤ) ≠ 0)
    have hmod : ((r₁ : ℤ) + (c : ℤ) + d r₁ c) % (n : ℤ) =
        ((r₂ : ℤ) + (c : ℤ) + d r₂ c) % (n : ℤ) := by omega
    have hsub : ((r₁ : ℤ) + d r₁ c) % (n : ℤ) = ((r₂ : ℤ) + d r₂ c) % (n : ℤ) := by
      have h1 : (((r₁ : ℤ) + (c : ℤ) + d r₁ c) - (c : ℤ)) % (n : ℤ) =
          (((r₂ : ℤ) + (c : ℤ) + d r₂ c) - (c : ℤ)) % (n : ℤ) := by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]
      have ha1 : (r₁ : ℤ) + (c : ℤ) + d r₁ c - (c : ℤ) = (r₁ : ℤ) + d r₁ c := by ring
      have ha2 : (r₂ : ℤ) + (c : ℤ) + d r₂ c - (c : ℤ) = (r₂ : ℤ) + d r₂ c := by ring
      rw [ha1, ha2] at h1; exact h1
    have hrng1 := hcol_rng c hc r₁ hr₁
    have hrng2 := hcol_rng c hc r₂ hr₂
    rw [Int.emod_eq_of_lt hrng1.1 hrng1.2, Int.emod_eq_of_lt hrng2.1 hrng2.2] at hsub
    exact Fin.ext (hcol_inj c hc r₁ hr₁ r₂ hr₂ hsub)

-- Reusable row-injectivity lemmas for the standard 3-row block (using iac!)
lemma block3_row0_inj {n b0 : ℕ} (heven : n % 2 = 0) (hb0e : b0 % 2 = 0)
    (hb0lo : 4 ≤ b0) (hb0hi : b0 + 4 ≤ n) :
    ∀ b₁ < n, ∀ b₂ < n,
      let d := fun b : ℕ =>
        if b % 2 = 0 ∧ b ≠ b0 then (2 : ℤ)
        else if b = b0 ∨ b = b0 + 1 then 1 else 0
      ((b₁ : ℤ) + d b₁) % (n : ℤ) = ((b₂ : ℤ) + d b₂) % (n : ℤ) → b₁ = b₂ := by
  intro b₁ hb₁ b₂ hb₂ d heq
  have hd : ∀ b, -3 ≤ d b ∧ d b ≤ 3 := fun b => by dsimp only [d]; split_ifs <;> omega
  rw [iac (by omega) b₁ hb₁ (d b₁) (hd b₁).1 (hd b₁).2,
      iac (by omega) b₂ hb₂ (d b₂) (hd b₂).1 (hd b₂).2] at heq
  dsimp only [d] at heq
  split_ifs at heq <;> omega

lemma block3_row1_inj {n b0 : ℕ} (hn : 4 ≤ n) (hb0hi : b0 + 2 ≤ n) :
    ∀ b₁ < n, ∀ b₂ < n,
      let d := fun b : ℕ =>
        if b = b0 then (1 : ℤ) else if b = b0 + 1 then -1 else 0
      ((b₁ : ℤ) + d b₁) % (n : ℤ) = ((b₂ : ℤ) + d b₂) % (n : ℤ) → b₁ = b₂ := by
  intro b₁ hb₁ b₂ hb₂ d heq
  have hd : ∀ b, -3 ≤ d b ∧ d b ≤ 3 := fun b => by dsimp only [d]; split_ifs <;> omega
  rw [iac hn b₁ hb₁ (d b₁) (hd b₁).1 (hd b₁).2,
      iac hn b₂ hb₂ (d b₂) (hd b₂).1 (hd b₂).2] at heq
  dsimp only [d] at heq
  split_ifs at heq <;> omega

lemma block3_row2_inj {n : ℕ} (heven : n % 2 = 0) (hn : 4 ≤ n) :
    ∀ b₁ < n, ∀ b₂ < n,
      let d := fun b : ℕ => if b % 2 = 0 then (-2 : ℤ) else 0
      ((b₁ : ℤ) + d b₁) % (n : ℤ) = ((b₂ : ℤ) + d b₂) % (n : ℤ) → b₁ = b₂ := by
  intro b₁ hb₁ b₂ hb₂ d heq
  have hd : ∀ b, -3 ≤ d b ∧ d b ≤ 3 := fun b => by dsimp only [d]; split_ifs <;> omega
  rw [iac hn b₁ hb₁ (d b₁) (hd b₁).1 (hd b₁).2,
      iac hn b₂ hb₂ (d b₂) (hd b₂).1 (hd b₂).2] at heq
  dsimp only [d] at heq
  split_ifs at heq <;> omega

-- Reusable linear-time row-injectivity helper via an explicit left-inverse on [0, n)
lemma rij {n : ℕ} (d : ℕ → ℤ) (inv : ℤ → ℕ)
    (hinv : ∀ b < n, inv (((b : ℤ) + d b) % (n : ℤ)) = b) :
    ∀ b₁ < n, ∀ b₂ < n, ((b₁ : ℤ) + d b₁) % (n : ℤ) = ((b₂ : ℤ) + d b₂) % (n : ℤ) → b₁ = b₂ := by
  intro b₁ hb₁ b₂ hb₂ heq
  have := congrArg inv heq
  rwa [hinv b₁ hb₁, hinv b₂ hb₂] at this


lemma ite_lt_of {P : Prop} [Decidable P] {t e m : ℕ}
    (he : ¬ P → e < m) (ht : P → t < m) : (if P then t else e) < m := by
  by_cases h : P <;> simp [h, ht, he]

lemma ieo {α β : Type} {P : Prop} [Decidable P] {t e : α} (f : α → β) {y : β}
    (he : ¬ P → f e = y) (ht : P → f t = y) : f (if P then t else e) = y := by
  by_cases h : P <;> simp [h, ht, he]

lemma iep {α : Type} {P : Prop} [Decidable P] {t e y : α}
    (h : P) (ht : t = y) : (if P then t else e) = y := by simp [h, ht]

lemma ien {α : Type} {P : Prop} [Decidable P] {t e y : α}
    (h : ¬ P) (he : e = y) : (if P then t else e) = y := by simp [h, he]

lemma ier {α : Type} {P : Prop} [Decidable P] {x t e : α}
    (he : ¬ P → x = e) (ht : P → x = t) : x = (if P then t else e) := by
  by_cases h : P <;> simp [h, ht, he]

lemma ite_le_of {P : Prop} [Decidable P] {t e a : ℤ}
    (he : ¬ P → a ≤ e) (ht : P → a ≤ t) : a ≤ (if P then t else e) := by
  by_cases h : P <;> simp [h, ht, he]

lemma ite_ge_of {P : Prop} [Decidable P] {t e a : ℤ}
    (he : ¬ P → e ≤ a) (ht : P → t ≤ a) : (if P then t else e) ≤ a := by
  by_cases h : P <;> simp [h, ht, he]

lemma ite_le_pos {P : Prop} [Decidable P] {t e a : ℤ}
    (h : P) (ht : t ≤ a) : (if P then t else e) ≤ a := by simp [h, ht]

lemma ite_le_neg {P : Prop} [Decidable P] {t e a : ℤ}
    (h : ¬ P) (he : e ≤ a) : (if P then t else e) ≤ a := by simp [h, he]

lemma ite_ge_pos {P : Prop} [Decidable P] {t e a : ℤ}
    (h : P) (ht : a ≤ t) : a ≤ (if P then t else e) := by simp [h, ht]

lemma ite_ge_neg {P : Prop} [Decidable P] {t e a : ℤ}
    (h : ¬ P) (he : a ≤ e) : a ≤ (if P then t else e) := by simp [h, he]

lemma ite_add_eq_pos {P : Prop} [Decidable P] {a t e y : ℤ}
    (h : P) (ht : a + t = y) : a + (if P then t else e) = y := by simp [h, ht]

lemma ite_add_eq_neg {P : Prop} [Decidable P] {a t e y : ℤ}
    (h : ¬ P) (he : a + e = y) : a + (if P then t else e) = y := by simp [h, he]

lemma icr {P : Prop} [Decidable P] {x : ℤ} {t e : ℕ}
    (he : ¬ P → x = (e : ℤ)) (ht : P → x = (t : ℤ)) : x = ((if P then t else e : ℕ) : ℤ) := by
  by_cases h : P <;> simp [h, ht, he]

lemma mnp {P : Prop} [Decidable P] {n : ℤ} {a t e : ℕ} (d : ℕ → ℤ) {y : ℤ}
    (h : P) (ht : ((a : ℤ) + (t : ℤ) + d t) % n = y) :
    ((a : ℤ) + ((if P then t else e : ℕ) : ℤ) + d (if P then t else e)) % n = y := by
  simp [h, ht]

lemma mnn {P : Prop} [Decidable P] {n : ℤ} {a t e : ℕ} (d : ℕ → ℤ) {y : ℤ}
    (h : ¬ P) (he : ((a : ℤ) + (e : ℤ) + d e) % n = y) :
    ((a : ℤ) + ((if P then t else e : ℕ) : ℤ) + d (if P then t else e)) % n = y := by
  simp [h, he]

lemma mIp {P : Prop} [Decidable P] {n x t e y : ℤ}
    (h : P) (ht : (x + t) % n = y) : (x + (if P then t else e)) % n = y := by
  simp [h, ht]

lemma mIn {P : Prop} [Decidable P] {n x t e y : ℤ}
    (h : ¬ P) (he : (x + e) % n = y) : (x + (if P then t else e)) % n = y := by
  simp [h, he]


lemma m0p {P : Prop} [Decidable P] {n : ℤ} {a t e : ℕ} {y : ℤ}
    (h : P) (ht : ((a : ℤ) + (t : ℤ)) % n = y) :
    ((a : ℤ) + ((if P then t else e : ℕ) : ℤ)) % n = y := by
  simp [h, ht]

lemma m0n {P : Prop} [Decidable P] {n : ℤ} {a t e : ℕ} {y : ℤ}
    (h : ¬ P) (he : ((a : ℤ) + (e : ℤ)) % n = y) :
    ((a : ℤ) + ((if P then t else e : ℕ) : ℤ)) % n = y := by
  simp [h, he]

lemma ite_imp_of {α : Type} {P : Prop} [Decidable P] {t e y : α} {Q : Prop}
    (he : ¬ P → e = y → Q) (ht : P → t = y → Q) : (if P then t else e) = y → Q := by
  by_cases h : P
  · simp [h]; exact ht h
  · simp [h]; exact he h

/-! ### Family 1: n = 6k (k ≥ 2) — T_{6k} -/

def dT (k a b : ℕ) : ℤ :=
  let n := 6 * k
  if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) then 2
  else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) then 1
  else if (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) then -1
  else if a = 3 ∧ b = 0 then -2
  else if a = 0 ∧ 1 < b ∧ b % 3 = 1 then 3
  else if a = 3 ∧ 1 < b ∧ b % 3 = 1 then -3
  else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 0 ∧ b % 2 = 0 then -2
  else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 1 ∧ b % 2 = 0 ∧ b ≠ n - 2 * a + 2 then 2
  else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 1 ∧ (b = n - 2 * a + 2 ∨ b = n - 2 * a + 3) then 1
  else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 2 ∧ b = n - 2 * a + 4 then 1
  else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 2 ∧ b = n - 2 * a + 5 then -1
  else 0

def LT (k : ℕ) (hk : 2 ≤ k) : Fin (6 * k) → Fin (6 * k) → Fin (6 * k) :=
  mDS (6 * k) (by omega) (dT k)

def cTn (k a : ℕ) : ℕ :=
  let n := 6 * k
  if a = 0 then 4
  else if a ≤ 3 then a - 1
  else if a ≤ 3 * k - 1 ∧ a % 3 ≠ 0 then n - 2 * a + 4
  else if a ≤ 3 * k - 1 ∧ a % 3 = 0 then n - 2 * a + 7
  else if a = 3 * k then 3
  else if a = 3 * k + 1 then 7
  else if a = 3 * k + 2 then 5
  else if a % 3 = 0 then 2 * n - 2 * a + 3
  else if a % 3 = 1 then 2 * n - 2 * a + 6
  else 2 * n - 2 * a + 9

def iCT (k c : ℕ) : ℕ :=
  let n := 6 * k
  if c = 4 then 0
  else if c ≤ 2 then c + 1
  else if c = 3 then 3 * k
  else if c = 5 then 3 * k + 2
  else if c = 7 then 3 * k + 1
  else if c % 6 = 0 ∨ c % 6 = 2 then (n + 4 - c) / 2
  else if c % 6 = 1 then (n + 7 - c) / 2
  else if c % 6 = 3 then (2 * n + 3 - c) / 2
  else if c % 6 = 4 then (2 * n + 6 - c) / 2
  else (2 * n + 9 - c) / 2

def sTn (k a : ℕ) : ℕ :=
  let n := 6 * k
  if a = 0 then 7
  else if a ≤ 3 then a + 2
  else if a = 4 then 2
  else if a = 5 then 0
  else if a = 6 then 1
  else if a ≤ 3 * k - 3 ∧ a % 3 = 1 then n - a + 6
  else if a ≤ 3 * k - 3 ∧ a % 3 = 2 then n - a + 5
  else if a ≤ 3 * k - 3 ∧ a % 3 = 0 then n - a + 7
  else if a = 3 * k - 2 then 3 * k + 6
  else if a = 3 * k - 1 then 3 * k + 5
  else if a = 3 * k then 3 * k + 3
  else if a = 3 * k + 1 then 3 * k + 8
  else if a = 3 * k + 2 then 3 * k + 7
  else if a % 3 = 0 then n - a + 3
  else if a % 3 = 1 then n - a + 6
  else n - a + 9

def iST (k s : ℕ) : ℕ :=
  let n := 6 * k
  if s = 0 then 5
  else if s = 1 then 6
  else if s = 2 then 4
  else if s ≤ 5 then s - 2
  else if s = 6 then n - 3
  else if s = 7 then 0
  else if s ≤ 3 * k + 2 ∧ s % 3 = 0 then n + 3 - s
  else if s ≤ 3 * k + 2 ∧ s % 3 = 2 then n + 6 - s
  else if s ≤ 3 * k + 2 ∧ s % 3 = 1 then n + 9 - s
  else if s = 3 * k + 3 then 3 * k
  else if s = 3 * k + 4 then 3 * k + 5
  else if s = 3 * k + 5 then 3 * k - 1
  else if s = 3 * k + 6 then 3 * k - 2
  else if s = 3 * k + 7 then 3 * k + 2
  else if s = 3 * k + 8 then 3 * k + 1
  else if s % 3 = 2 then n + 6 - s
  else if s % 3 = 0 then n + 5 - s
  else n + 7 - s

def colT (k : ℕ) (hk : 2 ≤ k) (a : Fin (6 * k)) : Fin (6 * k) :=
  ⟨cTn k a.val, by
    have ha := a.isLt; unfold cTn; dsimp only
    (repeat (refine ite_lt_of (fun _ => ?_) (fun _ => ?_))); all_goals omega⟩

lemma dTb (k a b : ℕ) : -3 ≤ dT k a b ∧ dT k a b ≤ 3 := by
  unfold dT; dsimp only; repeat (first | omega | split)

lemma dT_hi {k a b : ℕ} (hk : 2 ≤ k) (ha : 3 * k - 3 < a) : dT k a b = 0 := by
  unfold dT; dsimp only
  (repeat (first | (apply iep; omega) | (apply ien; omega)))
  rfl

lemma LT_row_inj {k : ℕ} (hk : 2 ≤ k) :
    ∀ a < 6 * k, ∀ b₁ < 6 * k, ∀ b₂ < 6 * k,
      ((b₁ : ℤ) + dT k a b₁) % ((6 * k : ℕ) : ℤ) = ((b₂ : ℤ) + dT k a b₂) % ((6 * k : ℕ) : ℤ) → b₁ = b₂ := by
  intro a ha b₁ hb₁ b₂ hb₂ heq
  have hstep0 : ∀ b, dT k 0 b = if b = 2 then 2 else if b = 1 then 1 else if 1 < b ∧ b % 3 = 1 then 3 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep1 : ∀ b, dT k 1 b = if b = 0 then 2 else if b = 1 ∨ b = 2 then -1 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep2 : ∀ b, dT k 2 b = if b = 1 then 1 else if b = 2 then -1 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep3 : ∀ b, dT k 3 b = if b = 1 then -1 else if b = 0 then -2 else if 1 < b ∧ b % 3 = 1 then -3 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  by_cases ha0 : a = 0
  · subst ha0
    let inv0 : ℤ → ℕ := fun y =>
      if y = 2 then 1 else if y = 4 then 2 else if y = 1 then 6 * k - 2
      else if 7 ≤ y ∧ y % 3 = 1 then (y - 3).toNat else y.toNat
    refine rij (n := 6 * k) (dT k 0) inv0 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
    have hmod : ((b : ℤ) + dT k 0 b) % ((6 * k : ℕ) : ℤ) =
        if b = 2 then 4 else if b = 1 then 2
        else if b = 6 * k - 2 then 1
        else if 1 < b ∧ b % 3 = 1 then (b : ℤ) + 3 else (b : ℤ) := by
      rw [iac (by omega) b hb (dT k 0 b) (dTb k 0 b).1 (dTb k 0 b).2, hstep0 b]
      split_ifs <;> omega
    rw [hmod]
    repeat (refine ieo inv0 (fun _ => ?_) (fun _ => ?_))
    all_goals (dsimp only [inv0]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [iac (by omega) b₁ hb₁ _ (dTb k 1 b₁).1 (dTb k 1 b₁).2,
          iac (by omega) b₂ hb₂ _ (dTb k 1 b₂).1 (dTb k 1 b₂).2,
          hstep1 b₁, hstep1 b₂] at heq
      split_ifs at heq <;> omega
    · by_cases ha2 : a = 2
      · subst ha2
        rw [iac (by omega) b₁ hb₁ _ (dTb k 2 b₁).1 (dTb k 2 b₁).2,
            iac (by omega) b₂ hb₂ _ (dTb k 2 b₂).1 (dTb k 2 b₂).2,
            hstep2 b₁, hstep2 b₂] at heq
        split_ifs at heq <;> omega
      · by_cases ha3 : a = 3
        · subst ha3
          let inv3 : ℤ → ℕ := fun y =>
            if y = 6 * k - 2 then 0 else if y = 0 then 1
            else if 1 ≤ y ∧ y ≤ 6 * k - 5 ∧ y % 3 = 1 then (y + 3).toNat else y.toNat
          refine rij (n := 6 * k) (dT k 3) inv3 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
          have hmod : ((b : ℤ) + dT k 3 b) % ((6 * k : ℕ) : ℤ) =
              if b = 1 then 0 else if b = 0 then ((6 * k : ℕ) : ℤ) - 2
              else if 1 < b ∧ b % 3 = 1 then (b : ℤ) - 3 else (b : ℤ) := by
            rw [iac (by omega) b hb (dT k 3 b) (dTb k 3 b).1 (dTb k 3 b).2, hstep3 b]
            split_ifs <;> omega
          rw [hmod]
          repeat (refine ieo inv3 (fun _ => ?_) (fun _ => ?_))
          all_goals (dsimp only [inv3]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
        · by_cases hamid : 4 ≤ a ∧ a ≤ 3 * k - 3
          · by_cases hmod0 : a % 3 = 0
            · have hstep : ∀ b, dT k a b = if b % 2 = 0 then -2 else 0 := fun b => by
                repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
              rw [hstep b₁, hstep b₂] at heq
              exact block3_row2_inj (n := 6 * k) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
            · by_cases hmod1 : a % 3 = 1
              · have hstep : ∀ b, dT k a b =
                    if b % 2 = 0 ∧ b ≠ 6 * k - 2 * a + 2 then 2
                    else if b = 6 * k - 2 * a + 2 ∨ b = 6 * k - 2 * a + 3 then 1 else 0 := fun b => by
                  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                  all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
                rw [hstep b₁, hstep b₂] at heq
                exact block3_row0_inj (n := 6 * k) (b0 := 6 * k - 2 * a + 2)
                  (by omega) (by omega) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
              · have hstep : ∀ b, dT k a b =
                    if b = 6 * k - 2 * a + 4 then 1
                    else if b = 6 * k - 2 * a + 5 then -1 else 0 := fun b => by
                  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                  all_goals (unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
                rw [hstep b₁, hstep b₂] at heq
                exact block3_row1_inj (n := 6 * k) (b0 := 6 * k - 2 * a + 4)
                  (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
          · rw [dT_hi hk (by omega), dT_hi hk (by omega), add_zero, add_zero,
              Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heq; omega

lemma LT_col_blk3 {k b r0 a : ℕ} (hr0 : r0 % 3 = 1) (ha1 : 4 ≤ a) (ha2 : a ≤ 3 * k - 3)
    (har : a = r0 ∨ a = r0 + 1 ∨ a = r0 + 2) :
    (a : ℤ) + dT k a b =
      if a = r0 then
        if b % 2 = 0 ∧ b ≠ 6 * k - 2 * r0 + 2 then (r0 : ℤ) + 2
        else if b = 6 * k - 2 * r0 + 2 ∨ b = 6 * k - 2 * r0 + 3 then (r0 : ℤ) + 1
        else (r0 : ℤ)
      else if a = r0 + 1 then
        if b = 6 * k - 2 * r0 + 2 then (r0 : ℤ) + 2
        else if b = 6 * k - 2 * r0 + 3 then (r0 : ℤ)
        else (r0 : ℤ) + 1
      else
        if b % 2 = 0 then (r0 : ℤ) else (r0 : ℤ) + 2 := by
  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold dT; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)

lemma LT_col_inj {k : ℕ} (hk : 2 ≤ k) :
    ∀ b < 6 * k, ∀ a₁ < 6 * k, ∀ a₂ < 6 * k,
      ((a₁ : ℤ) + dT k a₁ b) = ((a₂ : ℤ) + dT k a₂ b) → a₁ = a₂ := by
  intro b hb a₁ ha₁ a₂ ha₂ heq
  have hblk : ∀ a, a < 6 * k →
      (a ≤ 3 → (a : ℤ) + dT k a b ≤ 3) ∧
      (4 ≤ a ∧ a ≤ 3 * k - 3 →
        (((a - 1) / 3 * 3 + 1 : ℕ) : ℤ) ≤ (a : ℤ) + dT k a b ∧
        (a : ℤ) + dT k a b ≤ (((a - 1) / 3 * 3 + 3 : ℕ) : ℤ)) ∧
      (3 * k - 3 < a → dT k a b = 0) := by
    intro a ha
    refine ⟨?_, ?_, fun hgt => dT_hi hk hgt⟩
    · intro hle
      have hbd : (a = 0 → dT k a b ≤ 3) ∧ (a = 1 → dT k a b ≤ 2) ∧ (a = 2 → dT k a b ≤ 1) ∧ (a = 3 → dT k a b ≤ 0) := by
        unfold dT; dsimp only; repeat (first | omega | split)
      omega
    · intro hmid
      have hbd : (a % 3 = 1 → 0 ≤ dT k a b ∧ dT k a b ≤ 2) ∧
          (a % 3 = 2 → -1 ≤ dT k a b ∧ dT k a b ≤ 1) ∧
          (a % 3 = 0 → -2 ≤ dT k a b ∧ dT k a b ≤ 0) := by
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · unfold dT; dsimp only; repeat (first | omega | split)
        · unfold dT; dsimp only; repeat (first | omega | split)
        · unfold dT; dsimp only; repeat (first | omega | split)
      omega
  have h1 := hblk a₁ ha₁; have h2 := hblk a₂ ha₂
  by_cases hle1 : a₁ ≤ 3
  · have hle2 : a₂ ≤ 3 := by omega
    have hhead : ∀ (a : ℕ), a ≤ 3 → (a : ℤ) + dT k a b =
        if a = 0 then (if b = 2 then 2 else if b = 1 then 1 else if 1 < b ∧ b % 3 = 1 then 3 else 0)
        else if a = 1 then (if b = 0 then 3 else if b = 1 ∨ b = 2 then 0 else 1)
        else if a = 2 then (if b = 1 then 3 else if b = 2 then 1 else 2)
        else (if b = 1 then 2 else if b = 0 then 1 else if 1 < b ∧ b % 3 = 1 then 0 else 3) := by
      intro a ha
      repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals (unfold dT; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)
    rw [hhead a₁ hle1, hhead a₂ hle2] at heq
    interval_cases a₁ <;> interval_cases a₂
    all_goals (try rfl)
    all_goals (simp at heq; split_ifs at heq <;> omega)
  · by_cases hmid1 : a₁ ≤ 3 * k - 3
    · have hmid2 : 4 ≤ a₂ ∧ a₂ ≤ 3 * k - 3 := by omega
      have hq : (a₁ - 1) / 3 = (a₂ - 1) / 3 := by omega
      set r0 := (a₁ - 1) / 3 * 3 + 1
      have ha1r : a₁ = r0 ∨ a₁ = r0 + 1 ∨ a₁ = r0 + 2 := by omega
      have ha2r : a₂ = r0 ∨ a₂ = r0 + 1 ∨ a₂ = r0 + 2 := by omega
      rw [LT_col_blk3 (by omega) (by omega) hmid1 ha1r, LT_col_blk3 (by omega) hmid2.1 hmid2.2 ha2r] at heq
      rcases ha1r with h1e | h1e | h1e <;> rcases ha2r with h2e | h2e | h2e
      all_goals omega
    · have hgt2 : 3 * k - 3 < a₂ := by omega
      rw [h1.2.2 (by omega), h2.2.2 hgt2] at heq; omega

lemma LT_col_rng {k : ℕ} (hk : 2 ≤ k) :
    ∀ b < 6 * k, ∀ a < 6 * k, 0 ≤ (a : ℤ) + dT k a b ∧ (a : ℤ) + dT k a b < ((6 * k : ℕ) : ℤ) := by
  intro b hb a ha; unfold dT; dsimp only; repeat (first | omega | split)

lemma LT_latin {k : ℕ} (hk : 2 ≤ k) : IsLatinSquare (6 * k) (LT k hk) :=
  mkDeltaSq_latin (by omega) (dT k) (LT_row_inj hk) (LT_col_inj hk) (LT_col_rng hk)

lemma colT_linv {k : ℕ} (hk3 : 3 ≤ k) : ∀ a < 6 * k, iCT k (cTn k a) = a := by
  intro a ha
  unfold cTn; dsimp only
  repeat (refine ieo (iCT k) (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold iCT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma symT_linv {k : ℕ} (hk3 : 3 ≤ k) : ∀ a < 6 * k, iST k (sTn k a) = a := by
  intro a ha
  by_cases ha1 : a = 3 * k + 5
  · subst ha1
    unfold sTn; dsimp only
    repeat (refine ieo (iST k) (fun _ => ?_) (fun _ => ?_))
    all_goals (first | omega | (unfold iST; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega))
  · by_cases ha2 : a = 6 * k - 3
    · subst ha2
      unfold sTn; dsimp only
      repeat (refine ieo (iST k) (fun _ => ?_) (fun _ => ?_))
      all_goals (first | omega | (unfold iST; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega))
    · unfold sTn; dsimp only
      repeat (refine ieo (iST k) (fun _ => ?_) (fun _ => ?_))
      all_goals (unfold iST; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma symT_eq_lo1a {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha : a ≤ 3) :
    (((a : ℤ) + (cTn k a : ℤ) + dT k a (cTn k a)) % ((6 * k : ℕ) : ℤ)) = (sTn k a : ℤ) := by
  interval_cases a
  · have hc : cTn k 0 = 4 := rfl
    have hs : sTn k 0 = 7 := rfl
    have hd : dT k 0 4 = 3 := by unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
    rw [hc, hs, hd, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have hc : cTn k 1 = 0 := rfl
    have hs : sTn k 1 = 3 := rfl
    have hd : dT k 1 0 = 2 := rfl
    rw [hc, hs, hd, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have hc : cTn k 2 = 1 := rfl
    have hs : sTn k 2 = 4 := rfl
    have hd : dT k 2 1 = 1 := by unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
    rw [hc, hs, hd, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have hc : cTn k 3 = 2 := rfl
    have hs : sTn k 3 = 5 := rfl
    have hd : dT k 3 2 = 0 := by unfold dT; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
    rw [hc, hs, hd, Int.emod_eq_of_lt (by omega) (by omega)]; omega

lemma symT_eq_lo1b {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha1 : 4 ≤ a) (ha2 : a ≤ 6) :
    (((a : ℤ) + (cTn k a : ℤ) + dT k a (cTn k a)) % ((6 * k : ℕ) : ℤ)) = (sTn k a : ℤ) := by
  unfold sTn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cTn; dsimp only;
       (repeat (first | (apply mnp (dT k a); omega) | (apply mnn (dT k a); omega)));
       unfold dT; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega)

lemma symT_eq_lo2 {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha1 : 6 < a) (ha2 : a ≤ 3 * k - 3) :
    (((a : ℤ) + (cTn k a : ℤ) + dT k a (cTn k a)) % ((6 * k : ℕ) : ℤ)) = (sTn k a : ℤ) := by
  unfold sTn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cTn; dsimp only;
       (repeat (first | (apply mnp (dT k a); omega) | (apply mnn (dT k a); omega)));
       unfold dT; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)

lemma symT_eq_hi {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha1 : 3 * k - 3 < a) (ha2 : a < 6 * k) :
    (((a : ℤ) + (cTn k a : ℤ) + dT k a (cTn k a)) % ((6 * k : ℕ) : ℤ)) = (sTn k a : ℤ) := by
  rw [dT_hi (by omega) ha1, add_zero]
  unfold sTn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cTn; dsimp only;
       (repeat (first | (apply m0p; omega) | (apply m0n; omega)));
       first
       | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
       | (rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega))

lemma colT_trans {k : ℕ} (hk : 2 ≤ k) : IsTransversal (6 * k) (LT k hk) (colT k hk) := by
  by_cases hk2 : k = 2
  · subst hk2
    exact itc (by decide : checkTrans (6 * 2) (LT 2 (Nat.le_refl 2)) (colT 2 (Nat.le_refl 2)) = true)
  · have hk3 : 3 ≤ k := by omega
    constructor
    · rw [← Finite.injective_iff_bijective]
      intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
      have hv := congrArg Fin.val heq
      dsimp only [colT] at hv
      have := congrArg (iCT k) hv
      rw [colT_linv hk3 a₁ ha₁, colT_linv hk3 a₂ ha₂] at this
      exact Fin.ext this
    · rw [← Finite.injective_iff_bijective]
      have hsym_eq : ∀ a : Fin (6 * k), (LT k hk a (colT k hk a)).val = sTn k a.val := by
        intro ⟨a, ha⟩
        dsimp only [LT, mDS, mkMod, colT]
        have heq_z : (((a : ℤ) + (cTn k a : ℤ) + dT k a (cTn k a)) % ((6 * k : ℕ) : ℤ)) =
            (sTn k a : ℤ) := by
          by_cases h1a : a ≤ 3
          · exact symT_eq_lo1a hk3 a h1a
          · by_cases h1b : a ≤ 6
            · exact symT_eq_lo1b hk3 a (by omega) h1b
            · by_cases h2 : a ≤ 3 * k - 3
              · exact symT_eq_lo2 hk3 a (by omega) h2
              · exact symT_eq_hi hk3 a (by omega) ha
        rw [heq_z]; exact Int.toNat_natCast _
      intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
      have hv := congrArg Fin.val heq
      rw [hsym_eq ⟨a₁, ha₁⟩, hsym_eq ⟨a₂, ha₂⟩] at hv
      have := congrArg (iST k) hv
      rw [symT_linv hk3 a₁ ha₁, symT_linv hk3 a₂ ha₂] at this
      exact Fin.ext this
lemma exists_dom_6k {k : ℕ} (hk : 2 ≤ k) :
    ∃ L : Fin (6 * k) → Fin (6 * k) → Fin (6 * k),
      IsLatinSquare (6 * k) L ∧
      ∃ T : Fin (6 * k) → Fin (6 * k), IsDominantTransversal (6 * k) L T := by
  refine ⟨LT k hk, LT_latin hk, colT k hk, colT_trans hk, fun T' hT' => ?_⟩
  let r₀ : Fin (6 * k) := ⟨1, by omega⟩
  let c₀ : Fin (6 * k) := ⟨0, by omega⟩
  let minR : Fin (6 * k) → ℤ := fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then -1
    else if r.val = 2 then -1
    else if r.val = 3 then -3
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k - 3 ∧ r.val % 3 = 0 then -2
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k - 3 ∧ r.val % 3 = 2 then -1
    else 0
  let maxR : Fin (6 * k) → ℤ := fun r =>
    if r.val = 0 then 3
    else if r.val = 1 then 2
    else if r.val = 2 then 1
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k - 3 ∧ r.val % 3 = 1 then 2
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k - 3 ∧ r.val % 3 = 2 then 1
    else 0
  have hdelta : ∀ r c : Fin (6 * k), dI (6 * k) r c (LT k hk r c) = dT k r.val c.val := fun r c =>
    deltaInt_mkMod (6 * k) (by omega) r c (dT k r.val c.val) (dTb k r.val c.val).1 (dTb k r.val c.val).2
  have hsum_range_3 : ∀ m : ℕ, ∀ f : ℕ → ℤ,
      (∀ i < m, f (3 * i + 4) + f (3 * i + 5) + f (3 * i + 6) = f 4 + f 5 + f 6) →
      ∑ j ∈ Finset.range (3 * m), f (j + 4) = (m : ℤ) * (f 4 + f 5 + f 6) := by
    intro m f hper
    induction m with
    | zero => simp
    | succ s ih =>
      rw [show 3 * (s + 1) = 3 * s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (fun i hi => hper i (by omega))]
      have hp := hper s (by omega)
      have h2 : 3 * s + 1 + 4 = 3 * s + 5 := by omega
      have h3 : 3 * s + 2 + 4 = 3 * s + 6 := by omega
      rw [h2, h3]; push_cast; linear_combination hp
  have hsum_fn : ∀ (g : ℕ → ℤ), (∀ a, 3 * k - 3 < a → g a = 0) →
      (∀ a, 4 ≤ a → a ≤ 3 * k - 3 → g a = if a % 3 = 1 then g 4 else if a % 3 = 2 then g 5 else g 6) →
      ∑ r : Fin (6 * k), g r.val =
        g 0 + g 1 + g 2 + g 3 + ((k - 2 : ℕ) : ℤ) * (g 4 + g 5 + g 6) := by
    intro g htail hper
    rw [Fin.sum_univ_eq_sum_range g]
    have hsplit1 : 6 * k = (3 * k - 2) + (3 * k + 2) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (3 * k + 2), g (3 * k - 2 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => htail _ (by omega))
    rw [hzero, add_zero]
    have hsplit2 : 3 * k - 2 = 4 + 3 * (k - 2) := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hhead : ∑ x ∈ Finset.range 4, g x = g 0 + g 1 + g 2 + g 3 := by
      simp [Finset.sum_range_succ]
    rw [hhead]
    have hmid : ∑ x ∈ Finset.range (3 * (k - 2)), g (4 + x) =
        ((k - 2 : ℕ) : ℤ) * (g 4 + g 5 + g 6) := by
      have heq : ∑ x ∈ Finset.range (3 * (k - 2)), g (4 + x) =
          ∑ x ∈ Finset.range (3 * (k - 2)), g (x + 4) :=
        Finset.sum_congr rfl (fun x _ => by rw [add_comm])
      rw [heq]
      refine hsum_range_3 (k - 2) g (fun i hi => ?_)
      rw [hper (3 * i + 4) (by omega) (by omega), hper (3 * i + 5) (by omega) (by omega),
        hper (3 * i + 6) (by omega) (by omega)]
      simp [show (3 * i + 4) % 3 = 1 by omega, show (3 * i + 5) % 3 = 2 by omega,
        show (3 * i + 6) % 3 = 0 by omega]
    rw [hmid]
  have hsum_max : ∑ r : Fin (6 * k), maxR r = ((3 * k : ℕ) : ℤ) := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 3 else if a = 1 then 2 else if a = 2 then 1
      else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 1 then 2
      else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 2 then 1 else 0
    change ∑ r : Fin (6 * k), gm r.val = _
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hg4 : gm 4 = 2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg5 : gm 5 = 1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 3 := rfl
      have hg1 : gm 1 = 2 := rfl
      have hg2 : gm 2 = 1 := rfl
      have hg3 : gm 3 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg4, hg5, hg6]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]; omega
  have hsum_min : -((3 * k : ℕ) : ℤ) < ∑ r : Fin (6 * k), minR r := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 0 else if a = 1 then -1 else if a = 2 then -1 else if a = 3 then -3
      else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 0 then -2
      else if 4 ≤ a ∧ a ≤ 3 * k - 3 ∧ a % 3 = 2 then -1 else 0
    change -((3 * k : ℕ) : ℤ) < ∑ r : Fin (6 * k), gm r.val
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hg4 : gm 4 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg5 : gm 5 = -1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = -2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 0 := rfl
      have hg1 : gm 1 = -1 := rfl
      have hg2 : gm 2 = -1 := rfl
      have hg3 : gm 3 = -3 := rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg4, hg5, hg6]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]; omega
  have hT'pin : T' r₀ = c₀ := pinned_of_delta_bounds (6 * k) (3 * k) (by omega) (by omega)
    (LT k hk) minR maxR
    (fun r c => by
      rw [hdelta]; unfold dT; dsimp only
      repeat (refine ite_le_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [minR]; (repeat (first | (apply ite_le_pos; omega) | (apply ite_le_neg; omega) | (refine ite_ge_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    (fun r c => by
      rw [hdelta]; unfold dT; dsimp only
      repeat (refine ite_ge_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [maxR]; (repeat (first | (apply ite_ge_pos; omega) | (apply ite_ge_neg; omega) | (refine ite_le_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    hsum_max hsum_min r₀ c₀
    (fun c hc => by
      rw [hdelta] at hc; apply Fin.ext
      have hmr : maxR r₀ = 2 := rfl
      rw [hmr] at hc; dsimp only [r₀, c₀] at hc ⊢
      revert hc; unfold dT; dsimp only
      (repeat (refine ite_imp_of (fun _ => ?_) (fun _ => ?_))); all_goals (intro hc; omega))
    T' hT'
  refine ⟨r₀, ?_⟩
  rw [hT'pin]; apply Fin.ext; rfl
/-! ### Family 2: n = 6k + 2 (k ≥ 2) — U_{6k+2} -/

def dU (k a b : ℕ) : ℤ :=
  let n := 6 * k + 2
  if (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) then 1
  else if (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 3) ∨ (a = 4 ∧ b = 4) then -1
  else if (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 3) then 2
  else if a = 2 ∧ b ≠ 4 ∧ b % 2 = 0 then 2
  else if (a = 0 ∧ 3 < b ∧ b % 3 = 0) ∨ (a = 0 ∧ b = 1) then 3
  else if (a = 3 ∧ 3 < b ∧ b % 3 = 0) ∨ (a = 3 ∧ b = 1) then -3
  else if (a = 4 ∧ b ≠ 4 ∧ b % 2 = 0) ∨ (a = 3 ∧ b = 3) then -2
  else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 2 ∧ b % 2 = 0 ∧ b ≠ n - 2 * a + 4 then 2
  else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 2 ∧ (b = n - 2 * a + 4 ∨ b = n - 2 * a + 5) then 1
  else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 0 ∧ b = n - 2 * a + 6 then 1
  else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 0 ∧ b = n - 2 * a + 7 then -1
  else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 1 ∧ b % 2 = 0 then -2
  else 0

def LU (k : ℕ) (hk : 2 ≤ k) : Fin (6 * k + 2) → Fin (6 * k + 2) → Fin (6 * k + 2) :=
  mDS (6 * k + 2) (by omega) (dU k)

def cUn (k a : ℕ) : ℕ :=
  let n := 6 * k + 2
  if a = 0 then 1
  else if a = 1 then 3
  else if a = 2 then 8
  else if a = 3 then 4
  else if a = 4 then 5
  else if 5 ≤ a ∧ a < 3 * k ∧ a % 3 ≠ 1 then n - 2 * a + 6
  else if 5 ≤ a ∧ a < 3 * k ∧ a % 3 = 1 then n - 2 * a + 9
  else if a = 3 * k then 11
  else if a = 3 * k + 1 then 6
  else if a = 3 * k + 2 then 6 * k + 1
  else if a = 3 * k + 3 then 7
  else if a = 3 * k + 4 then 0
  else if a = 3 * k + 6 then 2
  else if a = 6 * k - 1 then 9
  else if a % 3 = 0 then 2 * n - 2 * a + 13
  else if a % 3 = 1 then 2 * n - 2 * a + 10
  else 2 * n - 2 * a + 1

def iCU (k c : ℕ) : ℕ :=
  let n := 6 * k + 2
  if c = 0 then 3 * k + 4
  else if c = 1 then 0
  else if c = 2 then 3 * k + 6
  else if c = 3 then 1
  else if c = 4 then 3
  else if c = 5 then 4
  else if c = 6 then 3 * k + 1
  else if c = 7 then 3 * k + 3
  else if c = 8 then 2
  else if c = 9 then 6 * k - 1
  else if c = 11 then 3 * k
  else if c = 6 * k + 1 then 3 * k + 2
  else if c % 6 = 2 ∨ c % 6 = 4 then (n + 6 - c) / 2
  else if c % 6 = 3 then (n + 9 - c) / 2
  else if c % 6 = 5 then (2 * n + 13 - c) / 2
  else if c % 6 = 0 then (2 * n + 10 - c) / 2
  else (2 * n + 1 - c) / 2

def sUn (k a : ℕ) : ℕ :=
  let n := 6 * k + 2
  if a = 0 then 4
  else if a = 1 then 5
  else if a = 2 then 12
  else if a = 3 then 8
  else if a = 4 then 9
  else if a = 5 then 3
  else if a = 6 then 1
  else if a = 7 then 2
  else if a = 8 then 0
  else if a ≤ 3 * k - 2 ∧ a % 3 = 2 then n - a + 8
  else if a ≤ 3 * k - 2 ∧ a % 3 = 0 then n - a + 7
  else if a ≤ 3 * k - 2 ∧ a % 3 = 1 then n - a + 9
  else if a = 3 * k - 1 then 3 * k + 9
  else if a = 3 * k then 3 * k + 11
  else if a = 3 * k + 1 then 3 * k + 7
  else if a = 3 * k + 2 then 3 * k + 1
  else if a = 3 * k + 3 then 3 * k + 10
  else if a = 3 * k + 4 then 3 * k + 4
  else if a = 3 * k + 6 then 3 * k + 8
  else if a = 6 * k - 1 then 6
  else if a % 3 = 0 then n - a + 13
  else if a % 3 = 1 then n - a + 10
  else n - a + 1

def iSU (k s : ℕ) : ℕ :=
  let n := 6 * k + 2
  if s = 0 then 8
  else if s = 1 then 6
  else if s = 2 then 7
  else if s = 3 then 5
  else if s = 4 then 0
  else if s = 5 then 1
  else if s = 6 then 6 * k - 1
  else if s = 8 then 3
  else if s = 9 then 4
  else if s = 12 then 2
  else if s = 3 * k + 1 then 3 * k + 2
  else if s = 3 * k + 4 then 3 * k + 4
  else if s = 3 * k + 7 then 3 * k + 1
  else if s = 3 * k + 8 then 3 * k + 6
  else if s = 3 * k + 9 then 3 * k - 1
  else if s = 3 * k + 10 then 3 * k + 3
  else if s = 3 * k + 11 then 3 * k
  else if s ≤ 3 * k + 6 ∧ s % 3 = 0 then n + 13 - s
  else if s ≤ 3 * k + 6 ∧ s % 3 = 2 then n + 10 - s
  else if s ≤ 3 * k + 6 ∧ s % 3 = 1 then n + 1 - s
  else if s % 3 = 2 then n + 8 - s
  else if s % 3 = 0 then n + 7 - s
  else n + 9 - s

def colU (k : ℕ) (hk : 2 ≤ k) (a : Fin (6 * k + 2)) : Fin (6 * k + 2) :=
  ⟨cUn k a.val, by
    have ha := a.isLt; unfold cUn; dsimp only
    (repeat (refine ite_lt_of (fun _ => ?_) (fun _ => ?_))); all_goals omega⟩

lemma dUb (k a b : ℕ) : -3 ≤ dU k a b ∧ dU k a b ≤ 3 := by
  unfold dU; dsimp only; repeat (first | omega | split)

lemma dU_hi {k a b : ℕ} (hk : 2 ≤ k) (ha : 3 * k - 2 < a) : dU k a b = 0 := by
  unfold dU; dsimp only
  (repeat (first | (apply iep; omega) | (apply ien; omega)))
  rfl

lemma LU_row_inj_02 {k : ℕ} (hk : 2 ≤ k) :
    ∀ a ≤ 2, ∀ b₁ < 6 * k + 2, ∀ b₂ < 6 * k + 2,
      ((b₁ : ℤ) + dU k a b₁) % ((6 * k + 2 : ℕ) : ℤ) = ((b₂ : ℤ) + dU k a b₂) % ((6 * k + 2 : ℕ) : ℤ) → b₁ = b₂ := by
  intro a ha b₁ hb₁ b₂ hb₂ heq
  have hstep0 : ∀ b, dU k 0 b = if b = 4 then 2 else if (3 < b ∧ b % 3 = 0) ∨ b = 1 then 3 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep1 : ∀ b, dU k 1 b = if b = 3 then 1 else if b = 4 then -1 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep2 : ∀ b, dU k 2 b = if b = 5 then 1 else if b = 4 then -1 else if b = 3 then 2 else if b ≠ 4 ∧ b % 2 = 0 then 2 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  by_cases ha0 : a = 0
  · subst ha0
    let inv0 : ℤ → ℕ := fun y =>
      if y = 4 then 1 else if y = 6 then 4 else if y = 1 then 6 * k
      else if 9 ≤ y ∧ y % 3 = 0 then (y - 3).toNat else y.toNat
    refine rij (n := 6 * k + 2) (dU k 0) inv0 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
    have hmod : ((b : ℤ) + dU k 0 b) % ((6 * k + 2 : ℕ) : ℤ) =
        if b = 4 then 6 else if b = 1 then 4 else if b = 6 * k then 1
        else if 3 < b ∧ b % 3 = 0 then (b : ℤ) + 3 else (b : ℤ) := by
      rw [iac (by omega) b hb (dU k 0 b) (dUb k 0 b).1 (dUb k 0 b).2, hstep0 b]
      split_ifs <;> omega
    rw [hmod]
    repeat (refine ieo inv0 (fun _ => ?_) (fun _ => ?_))
    all_goals (dsimp only [inv0]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [iac (by omega) b₁ hb₁ _ (dUb k 1 b₁).1 (dUb k 1 b₁).2,
          iac (by omega) b₂ hb₂ _ (dUb k 1 b₂).1 (dUb k 1 b₂).2,
          hstep1 b₁, hstep1 b₂] at heq
      split_ifs at heq <;> omega
    · have ha2 : a = 2 := by omega
      subst ha2
      let inv2 : ℤ → ℕ := fun y =>
        if y = 5 then 3 else if y = 3 then 4 else if y = 6 then 5
        else if y = 0 then 6 * k else if y % 2 = 0 then (y - 2).toNat else y.toNat
      refine rij (n := 6 * k + 2) (dU k 2) inv2 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
      have hmod : ((b : ℤ) + dU k 2 b) % ((6 * k + 2 : ℕ) : ℤ) =
          if b = 5 then 6 else if b = 4 then 3 else if b = 3 then 5
          else if b = 6 * k then 0
          else if b % 2 = 0 then (b : ℤ) + 2 else (b : ℤ) := by
        rw [iac (by omega) b hb (dU k 2 b) (dUb k 2 b).1 (dUb k 2 b).2, hstep2 b]
        split_ifs <;> omega
      rw [hmod]
      repeat (refine ieo inv2 (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [inv2]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma LU_row_inj {k : ℕ} (hk : 2 ≤ k) :
    ∀ a < 6 * k + 2, ∀ b₁ < 6 * k + 2, ∀ b₂ < 6 * k + 2,
      ((b₁ : ℤ) + dU k a b₁) % ((6 * k + 2 : ℕ) : ℤ) = ((b₂ : ℤ) + dU k a b₂) % ((6 * k + 2 : ℕ) : ℤ) → b₁ = b₂ := by
  intro a ha b₁ hb₁ b₂ hb₂ heq
  by_cases ha02 : a ≤ 2
  · exact LU_row_inj_02 hk a ha02 b₁ hb₁ b₂ hb₂ heq
  · have hstep3 : ∀ b, dU k 3 b = if b = 4 then 1 else if b = 5 then -1 else if (3 < b ∧ b % 3 = 0) ∨ b = 1 then -3 else if b = 3 then -2 else 0 := by
      intro b
      repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
    have hstep4 : ∀ b, dU k 4 b = if b = 3 ∨ b = 4 then -1 else if b ≠ 4 ∧ b % 2 = 0 then -2 else 0 := by
      intro b
      repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
    by_cases ha3 : a = 3
    · subst ha3
      let inv3 : ℤ → ℕ := fun y =>
        if y = 6 * k then 1 else if y = 1 then 3 else if y = 5 then 4 else if y = 4 then 5
        else if 3 ≤ y ∧ y ≤ 6 * k - 3 ∧ y % 3 = 0 then (y + 3).toNat else y.toNat
      refine rij (n := 6 * k + 2) (dU k 3) inv3 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
      have hmod : ((b : ℤ) + dU k 3 b) % ((6 * k + 2 : ℕ) : ℤ) =
          if b = 4 then 5 else if b = 5 then 4 else if b = 1 then ((6 * k : ℕ) : ℤ)
          else if b = 3 then 1
          else if 3 < b ∧ b % 3 = 0 then (b : ℤ) - 3 else (b : ℤ) := by
        rw [iac (by omega) b hb (dU k 3 b) (dUb k 3 b).1 (dUb k 3 b).2, hstep3 b]
        split_ifs <;> omega
      rw [hmod]
      repeat (refine ieo inv3 (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [inv3]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
    · by_cases ha4 : a = 4
      · subst ha4
        let inv4 : ℤ → ℕ := fun y =>
          if y = 2 then 3 else if y = 3 then 4 else if y = 6 * k then 0
          else if y % 2 = 0 then (y + 2).toNat else y.toNat
        refine rij (n := 6 * k + 2) (dU k 4) inv4 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
        have hmod : ((b : ℤ) + dU k 4 b) % ((6 * k + 2 : ℕ) : ℤ) =
            if b = 3 then 2 else if b = 4 then 3 else if b = 0 then ((6 * k : ℕ) : ℤ)
            else if b % 2 = 0 then (b : ℤ) - 2 else (b : ℤ) := by
          rw [iac (by omega) b hb (dU k 4 b) (dUb k 4 b).1 (dUb k 4 b).2, hstep4 b]
          split_ifs <;> omega
        rw [hmod]
        repeat (refine ieo inv4 (fun _ => ?_) (fun _ => ?_))
        all_goals (dsimp only [inv4]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
      · by_cases hamid : 5 ≤ a ∧ a ≤ 3 * k - 2
        · by_cases hmod1 : a % 3 = 1
          · have hstep : ∀ b, dU k a b = if b % 2 = 0 then -2 else 0 := fun b => by
              repeat (refine ier (fun _ => ?_) (fun _ => ?_))
              all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
            rw [hstep b₁, hstep b₂] at heq
            exact block3_row2_inj (n := 6 * k + 2) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
          · by_cases hmod2 : a % 3 = 2
            · have hstep : ∀ b, dU k a b =
                  if b % 2 = 0 ∧ b ≠ 6 * k + 2 - 2 * a + 4 then 2
                  else if b = 6 * k + 2 - 2 * a + 4 ∨ b = 6 * k + 2 - 2 * a + 5 then 1 else 0 := fun b => by
                repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
              rw [hstep b₁, hstep b₂] at heq
              exact block3_row0_inj (n := 6 * k + 2) (b0 := 6 * k + 2 - 2 * a + 4)
                (by omega) (by omega) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
            · have hstep : ∀ b, dU k a b =
                  if b = 6 * k + 2 - 2 * a + 6 then 1
                  else if b = 6 * k + 2 - 2 * a + 7 then -1 else 0 := fun b => by
                repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                all_goals (unfold dU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
              rw [hstep b₁, hstep b₂] at heq
              exact block3_row1_inj (n := 6 * k + 2) (b0 := 6 * k + 2 - 2 * a + 6)
                (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
        · rw [dU_hi hk (by omega), dU_hi hk (by omega), add_zero, add_zero,
            Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heq; omega

lemma LU_col_blk3 {k b r0 a : ℕ} (hr0 : r0 % 3 = 2) (ha1 : 5 ≤ a) (ha2 : a ≤ 3 * k - 2)
    (har : a = r0 ∨ a = r0 + 1 ∨ a = r0 + 2) :
    (a : ℤ) + dU k a b =
      if a = r0 then
        if b % 2 = 0 ∧ b ≠ 6 * k + 2 - 2 * r0 + 4 then (r0 : ℤ) + 2
        else if b = 6 * k + 2 - 2 * r0 + 4 ∨ b = 6 * k + 2 - 2 * r0 + 5 then (r0 : ℤ) + 1
        else (r0 : ℤ)
      else if a = r0 + 1 then
        if b = 6 * k + 2 - 2 * r0 + 4 then (r0 : ℤ) + 2
        else if b = 6 * k + 2 - 2 * r0 + 5 then (r0 : ℤ)
        else (r0 : ℤ) + 1
      else
        if b % 2 = 0 then (r0 : ℤ) else (r0 : ℤ) + 2 := by
  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold dU; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)

lemma LU_col_head {k b a₁ a₂ : ℕ} (hle1 : a₁ ≤ 4) (hle2 : a₂ ≤ 4)
    (heq : (a₁ : ℤ) + dU k a₁ b = (a₂ : ℤ) + dU k a₂ b) : a₁ = a₂ := by
  have hhead : ∀ (a : ℕ), a ≤ 4 → (a : ℤ) + dU k a b =
      if a = 0 then (if b = 4 then 2 else if (3 < b ∧ b % 3 = 0) ∨ b = 1 then 3 else 0)
      else if a = 1 then (if b = 3 then 2 else if b = 4 then 0 else 1)
      else if a = 2 then (if b = 5 then 3 else if b = 4 then 1 else if b = 3 then 4 else if b ≠ 4 ∧ b % 2 = 0 then 4 else 2)
      else if a = 3 then (if b = 4 then 4 else if b = 5 then 2 else if (3 < b ∧ b % 3 = 0) ∨ b = 1 then 0 else if b = 3 then 1 else 3)
      else (if b = 3 ∨ b = 4 then 3 else if b ≠ 4 ∧ b % 2 = 0 then 2 else 4) := by
    intro a ha
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dU; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)
  rw [hhead a₁ hle1, hhead a₂ hle2] at heq
  interval_cases a₁ <;> interval_cases a₂
  all_goals (try rfl)
  all_goals (simp at heq; split_ifs at heq <;> omega)

lemma LU_col_inj {k : ℕ} (hk : 2 ≤ k) :
    ∀ b < 6 * k + 2, ∀ a₁ < 6 * k + 2, ∀ a₂ < 6 * k + 2,
      ((a₁ : ℤ) + dU k a₁ b) = ((a₂ : ℤ) + dU k a₂ b) → a₁ = a₂ := by
  intro b hb a₁ ha₁ a₂ ha₂ heq
  have hblk : ∀ a, a < 6 * k + 2 →
      (a ≤ 4 → (a : ℤ) + dU k a b ≤ 4) ∧
      (5 ≤ a ∧ a ≤ 3 * k - 2 →
        (((a - 2) / 3 * 3 + 2 : ℕ) : ℤ) ≤ (a : ℤ) + dU k a b ∧
        (a : ℤ) + dU k a b ≤ (((a - 2) / 3 * 3 + 4 : ℕ) : ℤ)) ∧
      (3 * k - 2 < a → dU k a b = 0) := by
    intro a ha
    refine ⟨?_, ?_, fun hgt => dU_hi hk hgt⟩
    · intro hle
      have hbd : (a = 0 → dU k a b ≤ 4) ∧ (a = 1 → dU k a b ≤ 3) ∧ (a = 2 → dU k a b ≤ 2) ∧ (a = 3 → dU k a b ≤ 1) ∧ (a = 4 → dU k a b ≤ 0) := by
        unfold dU; dsimp only; repeat (first | omega | split)
      omega
    · intro hmid
      have hbd : (a % 3 = 2 → 0 ≤ dU k a b ∧ dU k a b ≤ 2) ∧
          (a % 3 = 0 → -1 ≤ dU k a b ∧ dU k a b ≤ 1) ∧
          (a % 3 = 1 → -2 ≤ dU k a b ∧ dU k a b ≤ 0) := by
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · unfold dU; dsimp only; repeat (first | omega | split)
        · unfold dU; dsimp only; repeat (first | omega | split)
        · unfold dU; dsimp only; repeat (first | omega | split)
      omega
  have h1 := hblk a₁ ha₁; have h2 := hblk a₂ ha₂
  by_cases hle1 : a₁ ≤ 4
  · exact LU_col_head hle1 (by omega) heq
  · by_cases hmid1 : a₁ ≤ 3 * k - 2
    · have hmid2 : 5 ≤ a₂ ∧ a₂ ≤ 3 * k - 2 := by omega
      have hq : (a₁ - 2) / 3 = (a₂ - 2) / 3 := by omega
      set r0 := (a₁ - 2) / 3 * 3 + 2
      have ha1r : a₁ = r0 ∨ a₁ = r0 + 1 ∨ a₁ = r0 + 2 := by omega
      have ha2r : a₂ = r0 ∨ a₂ = r0 + 1 ∨ a₂ = r0 + 2 := by omega
      rw [LU_col_blk3 (by omega) (by omega) hmid1 ha1r, LU_col_blk3 (by omega) hmid2.1 hmid2.2 ha2r] at heq
      rcases ha1r with h1e | h1e | h1e <;> rcases ha2r with h2e | h2e | h2e
      all_goals omega
    · have hgt2 : 3 * k - 2 < a₂ := by omega
      rw [h1.2.2 (by omega), h2.2.2 hgt2] at heq; omega

lemma LU_col_rng {k : ℕ} (hk : 2 ≤ k) :
    ∀ b < 6 * k + 2, ∀ a < 6 * k + 2, 0 ≤ (a : ℤ) + dU k a b ∧ (a : ℤ) + dU k a b < ((6 * k + 2 : ℕ) : ℤ) := by
  intro b hb a ha; unfold dU; dsimp only; repeat (first | omega | split)

lemma LU_latin {k : ℕ} (hk : 2 ≤ k) : IsLatinSquare (6 * k + 2) (LU k hk) :=
  mkDeltaSq_latin (by omega) (dU k) (LU_row_inj hk) (LU_col_inj hk) (LU_col_rng hk)

lemma colU_linv {k : ℕ} (hk4 : 4 ≤ k) : ∀ a < 6 * k + 2, iCU k (cUn k a) = a := by
  intro a ha
  unfold cUn; dsimp only
  repeat (refine ieo (iCU k) (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold iCU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma symU_linv_lo {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha : a ≤ 3 * k + 6) :
    iSU k (sUn k a) = a := by
  unfold sUn; dsimp only
  repeat (refine ieo (iSU k) (fun _ => ?_) (fun _ => ?_))
  all_goals (first | omega | (unfold iSU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega))

lemma symU_linv_hi {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha1 : 3 * k + 6 < a) (ha2 : a < 6 * k + 2) :
    iSU k (sUn k a) = a := by
  unfold sUn; dsimp only
  repeat (refine ieo (iSU k) (fun _ => ?_) (fun _ => ?_))
  all_goals (first | omega | (unfold iSU; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega))

lemma symU_linv {k : ℕ} (hk4 : 4 ≤ k) : ∀ a < 6 * k + 2, iSU k (sUn k a) = a := by
  intro a ha
  by_cases hle : a ≤ 3 * k + 6
  · exact symU_linv_lo hk4 a hle
  · exact symU_linv_hi hk4 a (by omega) ha

lemma symU_eq_lo1 {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha : a ≤ 8) :
    (((a : ℤ) + (cUn k a : ℤ) + dU k a (cUn k a)) % ((6 * k + 2 : ℕ) : ℤ)) = (sUn k a : ℤ) := by
  unfold sUn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cUn; dsimp only;
       (repeat (first | (apply mnp (dU k a); omega) | (apply mnn (dU k a); omega)));
       unfold dU; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       first
       | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
       | (rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega))

lemma symU_eq_lo2 {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha1 : 8 < a) (ha2 : a ≤ 3 * k - 2) :
    (((a : ℤ) + (cUn k a : ℤ) + dU k a (cUn k a)) % ((6 * k + 2 : ℕ) : ℤ)) = (sUn k a : ℤ) := by
  unfold sUn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cUn; dsimp only;
       (repeat (first | (apply mnp (dU k a); omega) | (apply mnn (dU k a); omega)));
       unfold dU; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)

lemma symU_eq_hi1 {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha1 : 3 * k - 2 < a) (ha2 : a ≤ 3 * k + 6) :
    (((a : ℤ) + (cUn k a : ℤ) + dU k a (cUn k a)) % ((6 * k + 2 : ℕ) : ℤ)) = (sUn k a : ℤ) := by
  rw [dU_hi (by omega) ha1, add_zero]
  unfold sUn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cUn; dsimp only;
       (repeat (first | (apply m0p; omega) | (apply m0n; omega)));
       first
       | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
       | (rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega))

lemma symU_eq_hi2 {k : ℕ} (hk4 : 4 ≤ k) (a : ℕ) (ha1 : 3 * k + 6 < a) (ha2 : a < 6 * k + 2) :
    (((a : ℤ) + (cUn k a : ℤ) + dU k a (cUn k a)) % ((6 * k + 2 : ℕ) : ℤ)) = (sUn k a : ℤ) := by
  rw [dU_hi (by omega) (by omega), add_zero]
  unfold sUn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cUn; dsimp only;
       (repeat (first | (apply m0p; omega) | (apply m0n; omega)));
       rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega)

lemma colU_trans {k : ℕ} (hk : 2 ≤ k) : IsTransversal (6 * k + 2) (LU k hk) (colU k hk) := by
  by_cases hk2 : k = 2
  · subst hk2
    exact itc (by decide : checkTrans (6 * 2 + 2) (LU 2 (Nat.le_refl 2)) (colU 2 (Nat.le_refl 2)) = true)
  · by_cases hk3 : k = 3
    · subst hk3
      exact itc (by decide : checkTrans (6 * 3 + 2) (LU 3 (Nat.le_succ 2)) (colU 3 (Nat.le_succ 2)) = true)
    · have hk4 : 4 ≤ k := by omega
      constructor
      · rw [← Finite.injective_iff_bijective]
        intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
        have hv := congrArg Fin.val heq
        dsimp only [colU] at hv
        have := congrArg (iCU k) hv
        rw [colU_linv hk4 a₁ ha₁, colU_linv hk4 a₂ ha₂] at this
        exact Fin.ext this
      · rw [← Finite.injective_iff_bijective]
        have hsym_eq : ∀ a : Fin (6 * k + 2), (LU k hk a (colU k hk a)).val = sUn k a.val := by
          intro ⟨a, ha⟩
          dsimp only [LU, mDS, mkMod, colU]
          have heq_z : (((a : ℤ) + (cUn k a : ℤ) + dU k a (cUn k a)) % ((6 * k + 2 : ℕ) : ℤ)) =
              (sUn k a : ℤ) := by
            by_cases h1 : a ≤ 8
            · exact symU_eq_lo1 hk4 a h1
            · by_cases h2 : a ≤ 3 * k - 2
              · exact symU_eq_lo2 hk4 a (by omega) h2
              · by_cases h3 : a ≤ 3 * k + 6
                · exact symU_eq_hi1 hk4 a (by omega) h3
                · exact symU_eq_hi2 hk4 a (by omega) ha
          rw [heq_z]; exact Int.toNat_natCast _
        intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
        have hv := congrArg Fin.val heq
        rw [hsym_eq ⟨a₁, ha₁⟩, hsym_eq ⟨a₂, ha₂⟩] at hv
        have := congrArg (iSU k) hv
        rw [symU_linv hk4 a₁ ha₁, symU_linv hk4 a₂ ha₂] at this
        exact Fin.ext this
lemma exists_dom_6k2 {k : ℕ} (hk : 2 ≤ k) :
    ∃ L : Fin (6 * k + 2) → Fin (6 * k + 2) → Fin (6 * k + 2),
      IsLatinSquare (6 * k + 2) L ∧
      ∃ T : Fin (6 * k + 2) → Fin (6 * k + 2), IsDominantTransversal (6 * k + 2) L T := by
  refine ⟨LU k hk, LU_latin hk, colU k hk, colU_trans hk, fun T' hT' => ?_⟩
  let r₀ : Fin (6 * k + 2) := ⟨1, by omega⟩
  let c₀ : Fin (6 * k + 2) := ⟨3, by omega⟩
  let minR : Fin (6 * k + 2) → ℤ := fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then -1
    else if r.val = 2 then -1
    else if r.val = 3 then -3
    else if r.val = 4 then -2
    else if 5 ≤ r.val ∧ r.val ≤ 3 * k - 2 ∧ r.val % 3 = 0 then -1
    else if 5 ≤ r.val ∧ r.val ≤ 3 * k - 2 ∧ r.val % 3 = 1 then -2
    else 0
  let maxR : Fin (6 * k + 2) → ℤ := fun r =>
    if r.val = 0 then 3
    else if r.val = 1 then 1
    else if r.val = 2 then 2
    else if r.val = 3 then 1
    else if 5 ≤ r.val ∧ r.val ≤ 3 * k - 2 ∧ r.val % 3 = 2 then 2
    else if 5 ≤ r.val ∧ r.val ≤ 3 * k - 2 ∧ r.val % 3 = 0 then 1
    else 0
  have hdelta : ∀ r c : Fin (6 * k + 2), dI (6 * k + 2) r c (LU k hk r c) = dU k r.val c.val := fun r c =>
    deltaInt_mkMod (6 * k + 2) (by omega) r c (dU k r.val c.val) (dUb k r.val c.val).1 (dUb k r.val c.val).2
  have hsum_range_3 : ∀ m : ℕ, ∀ f : ℕ → ℤ,
      (∀ i < m, f (3 * i + 5) + f (3 * i + 6) + f (3 * i + 7) = f 5 + f 6 + f 7) →
      ∑ j ∈ Finset.range (3 * m), f (j + 5) = (m : ℤ) * (f 5 + f 6 + f 7) := by
    intro m f hper
    induction m with
    | zero => simp
    | succ s ih =>
      rw [show 3 * (s + 1) = 3 * s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (fun i hi => hper i (by omega))]
      have hp := hper s (by omega)
      have h2 : 3 * s + 1 + 5 = 3 * s + 6 := by omega
      have h3 : 3 * s + 2 + 5 = 3 * s + 7 := by omega
      rw [h2, h3]; push_cast; linear_combination hp
  have hsum_fn : ∀ (g : ℕ → ℤ), (∀ a, 3 * k - 2 < a → g a = 0) →
      (∀ a, 5 ≤ a → a ≤ 3 * k - 2 → g a = if a % 3 = 2 then g 5 else if a % 3 = 0 then g 6 else g 7) →
      ∑ r : Fin (6 * k + 2), g r.val =
        g 0 + g 1 + g 2 + g 3 + g 4 + ((k - 2 : ℕ) : ℤ) * (g 5 + g 6 + g 7) := by
    intro g htail hper
    rw [Fin.sum_univ_eq_sum_range g]
    have hsplit1 : 6 * k + 2 = (3 * k - 1) + (3 * k + 3) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (3 * k + 3), g (3 * k - 1 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => htail _ (by omega))
    rw [hzero, add_zero]
    have hsplit2 : 3 * k - 1 = 5 + 3 * (k - 2) := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hhead : ∑ x ∈ Finset.range 5, g x = g 0 + g 1 + g 2 + g 3 + g 4 := by
      simp [Finset.sum_range_succ]
    rw [hhead]
    have hmid : ∑ x ∈ Finset.range (3 * (k - 2)), g (5 + x) =
        ((k - 2 : ℕ) : ℤ) * (g 5 + g 6 + g 7) := by
      have heq : ∑ x ∈ Finset.range (3 * (k - 2)), g (5 + x) =
          ∑ x ∈ Finset.range (3 * (k - 2)), g (x + 5) :=
        Finset.sum_congr rfl (fun x _ => by rw [add_comm])
      rw [heq]
      refine hsum_range_3 (k - 2) g (fun i hi => ?_)
      rw [hper (3 * i + 5) (by omega) (by omega), hper (3 * i + 6) (by omega) (by omega),
        hper (3 * i + 7) (by omega) (by omega)]
      simp [show (3 * i + 5) % 3 = 2 by omega, show (3 * i + 6) % 3 = 0 by omega,
        show (3 * i + 7) % 3 = 1 by omega]
    rw [hmid]
  have hsum_max : ∑ r : Fin (6 * k + 2), maxR r = ((3 * k + 1 : ℕ) : ℤ) := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 3 else if a = 1 then 1 else if a = 2 then 2 else if a = 3 then 1
      else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 2 then 2
      else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 0 then 1 else 0
    change ∑ r : Fin (6 * k + 2), gm r.val = _
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hg5 : gm 5 = 2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = 1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg7 : gm 7 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 3 := rfl
      have hg1 : gm 1 = 1 := rfl
      have hg2 : gm 2 = 2 := rfl
      have hg3 : gm 3 = 1 := rfl
      have hg4 : gm 4 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg5, hg6, hg7]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]; omega
  have hsum_min : -((3 * k + 1 : ℕ) : ℤ) ≤ ∑ r : Fin (6 * k + 2), minR r := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 0 else if a = 1 then -1 else if a = 2 then -1 else if a = 3 then -3
      else if a = 4 then -2
      else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 0 then -1
      else if 5 ≤ a ∧ a ≤ 3 * k - 2 ∧ a % 3 = 1 then -2 else 0
    change -((3 * k + 1 : ℕ) : ℤ) ≤ ∑ r : Fin (6 * k + 2), gm r.val
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hg5 : gm 5 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = -1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg7 : gm 7 = -2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 0 := rfl
      have hg1 : gm 1 = -1 := rfl
      have hg2 : gm 2 = -1 := rfl
      have hg3 : gm 3 = -3 := rfl
      have hg4 : gm 4 = -2 := rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg5, hg6, hg7]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]; omega
  have hT'pin : T' r₀ = c₀ := pinned_of_delta_bounds_tight (6 * k + 2) (3 * k + 1) (by omega) (by omega)
    (LU k hk) minR maxR
    (fun r c => by
      rw [hdelta]; unfold dU; dsimp only
      repeat (refine ite_le_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [minR]; (repeat (first | (apply ite_le_pos; omega) | (apply ite_le_neg; omega) | (refine ite_ge_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    (fun r c => by
      rw [hdelta]; unfold dU; dsimp only
      repeat (refine ite_ge_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [maxR]; (repeat (first | (apply ite_ge_pos; omega) | (apply ite_ge_neg; omega) | (refine ite_le_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    hsum_max hsum_min ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (fun c hc => by
      rw [hdelta] at hc; apply Fin.ext
      have hmr : minR ⟨1, by omega⟩ = -1 := rfl
      rw [hmr] at hc; dsimp only at hc ⊢
      revert hc; unfold dU; dsimp only
      (repeat (refine ite_imp_of (fun _ => ?_) (fun _ => ?_))); all_goals (intro hc; omega))
    (fun c hc => by
      rw [hdelta] at hc; apply Fin.ext
      have hmr : minR ⟨2, by omega⟩ = -1 := rfl
      rw [hmr] at hc; dsimp only at hc ⊢
      revert hc; unfold dU; dsimp only
      (repeat (refine ite_imp_of (fun _ => ?_) (fun _ => ?_))); all_goals (intro hc; omega))
    r₀ c₀
    (fun c hc => by
      rw [hdelta] at hc; apply Fin.ext
      have hmr : maxR r₀ = 1 := rfl
      rw [hmr] at hc; dsimp only [r₀, c₀] at hc ⊢
      revert hc; unfold dU; dsimp only
      (repeat (refine ite_imp_of (fun _ => ?_) (fun _ => ?_))); all_goals (intro hc; omega))
    T' hT'
  refine ⟨r₀, ?_⟩
  rw [hT'pin]; apply Fin.ext; rfl
/-! ### Family 3: n = 6k + 4 (k ≥ 1) — V_{6k+4} -/

def dV (k a b : ℕ) : ℤ :=
  let n := 6 * k + 4
  if (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then -1
  else if (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then -2
  else if a = 0 ∧ b = 1 then 1
  else if a = 1 ∧ b = 0 then 2
  else if a = 0 ∧ b % 3 = 2 then 3
  else if a = 3 ∧ 2 < b ∧ b % 3 = 2 then -3
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 0 ∧ b % 2 = 0 then -2
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 1 ∧ b % 2 = 0 ∧ b ≠ n - 2 * a + 2 then 2
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 1 ∧ (b = n - 2 * a + 2 ∨ b = n - 2 * a + 3) then 1
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 2 ∧ b = n - 2 * a + 4 then 1
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 2 ∧ b = n - 2 * a + 5 then -1
  else 0

def LV (k : ℕ) (hk : 1 ≤ k) : Fin (6 * k + 4) → Fin (6 * k + 4) → Fin (6 * k + 4) :=
  mDS (6 * k + 4) (by omega) (dV k)

def cVn (k a : ℕ) : ℕ :=
  let n := 6 * k + 4
  if a = 0 then 2
  else if a = 1 then 0
  else if a = 2 then 6
  else if a = 3 then 1
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 ≠ 0 then n - 2 * a + 4
  else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 0 then n - 2 * a + 7
  else if a = 3 * k + 1 then 7
  else if a = 3 * k + 2 then 5
  else if a = 3 * k + 3 then 3
  else if a = 3 * k + 4 then 6 * k + 3
  else if a = 3 * k + 5 then 4
  else if a % 3 = 0 then 2 * n - 2 * a + 6
  else if a % 3 = 1 then 2 * n - 2 * a + 3
  else 2 * n - 2 * a + 9

def iCV (k c : ℕ) : ℕ :=
  let n := 6 * k + 4
  if c = 0 then 1
  else if c = 1 then 3
  else if c = 2 then 0
  else if c = 3 then 3 * k + 3
  else if c = 4 then 3 * k + 5
  else if c = 5 then 3 * k + 2
  else if c = 6 then 2
  else if c = 7 then 3 * k + 1
  else if c = 6 * k + 3 then 3 * k + 4
  else if c % 6 = 0 ∨ c % 6 = 4 then (n + 4 - c) / 2
  else if c % 6 = 5 then (n + 7 - c) / 2
  else if c % 6 = 2 then (2 * n + 6 - c) / 2
  else if c % 6 = 3 then (2 * n + 3 - c) / 2
  else (2 * n + 9 - c) / 2

def sVn (k a : ℕ) : ℕ :=
  let n := 6 * k + 4
  if a = 0 then 5
  else if a = 1 then 3
  else if a = 2 then 8
  else if a = 3 then 4
  else if a = 4 then 2
  else if a = 5 then 0
  else if a = 6 then 1
  else if a ≤ 3 * k ∧ a % 3 = 1 then n - a + 6
  else if a ≤ 3 * k ∧ a % 3 = 2 then n - a + 5
  else if a ≤ 3 * k ∧ a % 3 = 0 then n - a + 7
  else if a = 3 * k + 1 then 3 * k + 8
  else if a = 3 * k + 2 then 3 * k + 7
  else if a = 3 * k + 3 then 3 * k + 6
  else if a = 3 * k + 4 then 3 * k + 3
  else if a = 3 * k + 5 then 3 * k + 9
  else if a % 3 = 0 then n - a + 6
  else if a % 3 = 1 then n - a + 3
  else n - a + 9

def iSV (k s : ℕ) : ℕ :=
  let n := 6 * k + 4
  if s = 0 then 5
  else if s = 1 then 6
  else if s = 2 then 4
  else if s = 3 then 1
  else if s = 4 then 3
  else if s = 5 then 0
  else if s = 8 then 2
  else if s = 3 * k + 3 then 3 * k + 4
  else if s = 3 * k + 6 then 3 * k + 3
  else if s = 3 * k + 7 then 3 * k + 2
  else if s = 3 * k + 8 then 3 * k + 1
  else if s = 3 * k + 9 then 3 * k + 5
  else if s ≤ 3 * k + 5 ∧ s % 3 = 1 then n + 6 - s
  else if s ≤ 3 * k + 5 ∧ s % 3 = 0 then n + 3 - s
  else if s ≤ 3 * k + 5 ∧ s % 3 = 2 then n + 9 - s
  else if s % 3 = 0 then n + 6 - s
  else if s % 3 = 1 then n + 5 - s
  else n + 7 - s

def colV (k : ℕ) (hk : 1 ≤ k) (a : Fin (6 * k + 4)) : Fin (6 * k + 4) :=
  ⟨cVn k a.val, by
    have ha := a.isLt; unfold cVn; dsimp only
    (repeat (refine ite_lt_of (fun _ => ?_) (fun _ => ?_))); all_goals omega⟩

lemma dVb (k a b : ℕ) : -3 ≤ dV k a b ∧ dV k a b ≤ 3 := by
  unfold dV; dsimp only; repeat (first | omega | split)

lemma dV_hi {k a b : ℕ} (hk : 1 ≤ k) (ha : 3 * k < a) : dV k a b = 0 := by
  unfold dV; dsimp only
  (repeat (first | (apply iep; omega) | (apply ien; omega)))
  rfl

lemma LV_row_inj {k : ℕ} (hk : 1 ≤ k) :
    ∀ a < 6 * k + 4, ∀ b₁ < 6 * k + 4, ∀ b₂ < 6 * k + 4,
      ((b₁ : ℤ) + dV k a b₁) % ((6 * k + 4 : ℕ) : ℤ) = ((b₂ : ℤ) + dV k a b₂) % ((6 * k + 4 : ℕ) : ℤ) → b₁ = b₂ := by
  intro a ha b₁ hb₁ b₂ hb₂ heq
  have hstep0 : ∀ b, dV k 0 b = if b = 1 then 1 else if b % 3 = 2 then 3 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep1 : ∀ b, dV k 1 b = if b = 1 ∨ b = 2 then -1 else if b = 0 then 2 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  have hstep3 : ∀ b, dV k 3 b = if b = 0 ∨ b = 2 then -2 else if 2 < b ∧ b % 3 = 2 then -3 else 0 := by
    intro b
    repeat (refine ier (fun _ => ?_) (fun _ => ?_))
    all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
  by_cases ha0 : a = 0
  · subst ha0
    let inv0 : ℤ → ℕ := fun y =>
      if y = 2 then 1 else if y = 1 then 6 * k + 2
      else if 5 ≤ y ∧ y % 3 = 2 then (y - 3).toNat else y.toNat
    refine rij (n := 6 * k + 4) (dV k 0) inv0 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
    have hmod : ((b : ℤ) + dV k 0 b) % ((6 * k + 4 : ℕ) : ℤ) =
        if b = 1 then 2 else if b = 6 * k + 2 then 1
        else if b % 3 = 2 then (b : ℤ) + 3 else (b : ℤ) := by
      rw [iac (by omega) b hb (dV k 0 b) (dVb k 0 b).1 (dVb k 0 b).2, hstep0 b]
      split_ifs <;> omega
    rw [hmod]
    repeat (refine ieo inv0 (fun _ => ?_) (fun _ => ?_))
    all_goals (dsimp only [inv0]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [iac (by omega) b₁ hb₁ _ (dVb k 1 b₁).1 (dVb k 1 b₁).2,
          iac (by omega) b₂ hb₂ _ (dVb k 1 b₂).1 (dVb k 1 b₂).2,
          hstep1 b₁, hstep1 b₂] at heq
      split_ifs at heq <;> omega
    · by_cases ha2 : a = 2
      · subst ha2
        have h0 : ∀ b, dV k 2 b = 0 := fun b => by
          unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
        rw [h0 b₁, h0 b₂, add_zero, add_zero, Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at heq; omega
      · by_cases ha3 : a = 3
        · subst ha3
          let inv3 : ℤ → ℕ := fun y =>
            if y = 6 * k + 2 then 0 else if y = 0 then 2
            else if 2 ≤ y ∧ y ≤ 6 * k - 1 ∧ y % 3 = 2 then (y + 3).toNat else y.toNat
          refine rij (n := 6 * k + 4) (dV k 3) inv3 (fun b hb => ?_) b₁ hb₁ b₂ hb₂ heq
          have hmod : ((b : ℤ) + dV k 3 b) % ((6 * k + 4 : ℕ) : ℤ) =
              if b = 0 then ((6 * k + 2 : ℕ) : ℤ) else if b = 2 then 0
              else if 2 < b ∧ b % 3 = 2 then (b : ℤ) - 3 else (b : ℤ) := by
            rw [iac (by omega) b hb (dV k 3 b) (dVb k 3 b).1 (dVb k 3 b).2, hstep3 b]
            split_ifs <;> omega
          rw [hmod]
          repeat (refine ieo inv3 (fun _ => ?_) (fun _ => ?_))
          all_goals (dsimp only [inv3]; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)
        · by_cases hamid : 4 ≤ a ∧ a ≤ 3 * k
          · by_cases hmod0 : a % 3 = 0
            · have hstep : ∀ b, dV k a b = if b % 2 = 0 then -2 else 0 := fun b => by
                repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
              rw [hstep b₁, hstep b₂] at heq
              exact block3_row2_inj (n := 6 * k + 4) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
            · by_cases hmod1 : a % 3 = 1
              · have hstep : ∀ b, dV k a b =
                    if b % 2 = 0 ∧ b ≠ 6 * k + 4 - 2 * a + 2 then 2
                    else if b = 6 * k + 4 - 2 * a + 2 ∨ b = 6 * k + 4 - 2 * a + 3 then 1 else 0 := fun b => by
                  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                  all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
                rw [hstep b₁, hstep b₂] at heq
                exact block3_row0_inj (n := 6 * k + 4) (b0 := 6 * k + 4 - 2 * a + 2)
                  (by omega) (by omega) (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
              · have hstep : ∀ b, dV k a b =
                    if b = 6 * k + 4 - 2 * a + 4 then 1
                    else if b = 6 * k + 4 - 2 * a + 5 then -1 else 0 := fun b => by
                  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
                  all_goals (unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
                rw [hstep b₁, hstep b₂] at heq
                exact block3_row1_inj (n := 6 * k + 4) (b0 := 6 * k + 4 - 2 * a + 4)
                  (by omega) (by omega) b₁ hb₁ b₂ hb₂ heq
          · have h0 : ∀ b, dV k a b = 0 := fun b => by
              unfold dV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
            rw [h0 b₁, h0 b₂, add_zero, add_zero, Int.emod_eq_of_lt (by omega) (by omega),
              Int.emod_eq_of_lt (by omega) (by omega)] at heq; omega

lemma LV_col_blk3 {k b r0 a : ℕ} (hr0 : r0 % 3 = 1) (ha1 : 4 ≤ a) (ha2 : a ≤ 3 * k)
    (har : a = r0 ∨ a = r0 + 1 ∨ a = r0 + 2) :
    (a : ℤ) + dV k a b =
      if a = r0 then
        if b % 2 = 0 ∧ b ≠ 6 * k + 4 - 2 * r0 + 2 then (r0 : ℤ) + 2
        else if b = 6 * k + 4 - 2 * r0 + 2 ∨ b = 6 * k + 4 - 2 * r0 + 3 then (r0 : ℤ) + 1
        else (r0 : ℤ)
      else if a = r0 + 1 then
        if b = 6 * k + 4 - 2 * r0 + 2 then (r0 : ℤ) + 2
        else if b = 6 * k + 4 - 2 * r0 + 3 then (r0 : ℤ)
        else (r0 : ℤ) + 1
      else
        if b % 2 = 0 then (r0 : ℤ) else (r0 : ℤ) + 2 := by
  repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold dV; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)

lemma LV_col_inj {k : ℕ} (hk : 1 ≤ k) :
    ∀ b < 6 * k + 4, ∀ a₁ < 6 * k + 4, ∀ a₂ < 6 * k + 4,
      ((a₁ : ℤ) + dV k a₁ b) = ((a₂ : ℤ) + dV k a₂ b) → a₁ = a₂ := by
  intro b hb a₁ ha₁ a₂ ha₂ heq
  have hblk : ∀ a, a < 6 * k + 4 →
      (a ≤ 3 → (a : ℤ) + dV k a b ≤ 3) ∧
      (4 ≤ a ∧ a ≤ 3 * k →
        (((a - 1) / 3 * 3 + 1 : ℕ) : ℤ) ≤ (a : ℤ) + dV k a b ∧
        (a : ℤ) + dV k a b ≤ (((a - 1) / 3 * 3 + 3 : ℕ) : ℤ)) ∧
      (3 * k < a → dV k a b = 0) := by
    intro a ha
    refine ⟨?_, ?_, fun hgt => dV_hi hk hgt⟩
    · intro hle
      have hbd : (a = 0 → dV k a b ≤ 3) ∧ (a = 1 → dV k a b ≤ 2) ∧ (a = 2 → dV k a b ≤ 1) ∧ (a = 3 → dV k a b ≤ 0) := by
        unfold dV; dsimp only; repeat (first | omega | split)
      omega
    · intro hmid
      have hbd : (a % 3 = 1 → 0 ≤ dV k a b ∧ dV k a b ≤ 2) ∧
          (a % 3 = 2 → -1 ≤ dV k a b ∧ dV k a b ≤ 1) ∧
          (a % 3 = 0 → -2 ≤ dV k a b ∧ dV k a b ≤ 0) := by
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · unfold dV; dsimp only; repeat (first | omega | split)
        · unfold dV; dsimp only; repeat (first | omega | split)
        · unfold dV; dsimp only; repeat (first | omega | split)
      omega
  have h1 := hblk a₁ ha₁; have h2 := hblk a₂ ha₂
  by_cases hle1 : a₁ ≤ 3
  · have hle2 : a₂ ≤ 3 := by omega
    have hhead : ∀ (a : ℕ), a ≤ 3 → (a : ℤ) + dV k a b =
        if a = 0 then (if b = 1 then 1 else if b % 3 = 2 then 3 else 0)
        else if a = 1 then (if b = 1 ∨ b = 2 then 0 else if b = 0 then 3 else 1)
        else if a = 2 then 2
        else (if b = 0 ∨ b = 2 then 1 else if 2 < b ∧ b % 3 = 2 then 0 else 3) := by
      intro a ha
      repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals repeat (refine ier (fun _ => ?_) (fun _ => ?_))
      all_goals (unfold dV; dsimp only; (repeat (first | (apply ite_add_eq_pos; omega) | (apply ite_add_eq_neg; omega))); omega)
    rw [hhead a₁ hle1, hhead a₂ hle2] at heq
    interval_cases a₁ <;> interval_cases a₂
    all_goals (try rfl)
    all_goals (simp at heq; split_ifs at heq <;> omega)
  · by_cases hmid1 : a₁ ≤ 3 * k
    · have hmid2 : 4 ≤ a₂ ∧ a₂ ≤ 3 * k := by omega
      have hq : (a₁ - 1) / 3 = (a₂ - 1) / 3 := by omega
      set r0 := (a₁ - 1) / 3 * 3 + 1
      have ha1r : a₁ = r0 ∨ a₁ = r0 + 1 ∨ a₁ = r0 + 2 := by omega
      have ha2r : a₂ = r0 ∨ a₂ = r0 + 1 ∨ a₂ = r0 + 2 := by omega
      rw [LV_col_blk3 (by omega) (by omega) hmid1 ha1r, LV_col_blk3 (by omega) hmid2.1 hmid2.2 ha2r] at heq
      rcases ha1r with h1e | h1e | h1e <;> rcases ha2r with h2e | h2e | h2e
      all_goals omega
    · have hgt2 : 3 * k < a₂ := by omega
      rw [h1.2.2 (by omega), h2.2.2 hgt2] at heq; omega

lemma LV_col_rng {k : ℕ} (_hk : 1 ≤ k) :
    ∀ b < 6 * k + 4, ∀ a < 6 * k + 4, 0 ≤ (a : ℤ) + dV k a b ∧ (a : ℤ) + dV k a b < ((6 * k + 4 : ℕ) : ℤ) := by
  intro b hb a ha; unfold dV; dsimp only; repeat (first | omega | split)

lemma LV_latin {k : ℕ} (hk : 1 ≤ k) : IsLatinSquare (6 * k + 4) (LV k hk) :=
  mkDeltaSq_latin (by omega) (dV k) (LV_row_inj hk) (LV_col_inj hk) (LV_col_rng hk)

lemma colV_linv {k : ℕ} (hk3 : 3 ≤ k) : ∀ a < 6 * k + 4, iCV k (cVn k a) = a := by
  intro a ha
  unfold cVn; dsimp only
  repeat (refine ieo (iCV k) (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold iCV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma symV_linv {k : ℕ} (hk3 : 3 ≤ k) : ∀ a < 6 * k + 4, iSV k (sVn k a) = a := by
  intro a ha
  unfold sVn; dsimp only
  repeat (refine ieo (iSV k) (fun _ => ?_) (fun _ => ?_))
  all_goals (unfold iSV; dsimp only; (repeat (first | (apply iep; omega) | (apply ien; omega))); omega)

lemma symV_eq_lo1 {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha : a ≤ 6) :
    (((a : ℤ) + (cVn k a : ℤ) + dV k a (cVn k a)) % ((6 * k + 4 : ℕ) : ℤ)) = (sVn k a : ℤ) := by
  unfold sVn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cVn; dsimp only;
       (repeat (first | (apply mnp (dV k a); omega) | (apply mnn (dV k a); omega)));
       unfold dV; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       first
       | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
       | (rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega))

lemma symV_eq_lo2 {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha1 : 6 < a) (ha2 : a ≤ 3 * k) :
    (((a : ℤ) + (cVn k a : ℤ) + dV k a (cVn k a)) % ((6 * k + 4 : ℕ) : ℤ)) = (sVn k a : ℤ) := by
  unfold sVn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cVn; dsimp only;
       (repeat (first | (apply mnp (dV k a); omega) | (apply mnn (dV k a); omega)));
       unfold dV; dsimp only;
       (repeat (first | (apply mIp; omega) | (apply mIn; omega)));
       rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)

lemma symV_eq_hi {k : ℕ} (hk3 : 3 ≤ k) (a : ℕ) (ha1 : 3 * k < a) (ha2 : a < 6 * k + 4) :
    (((a : ℤ) + (cVn k a : ℤ) + dV k a (cVn k a)) % ((6 * k + 4 : ℕ) : ℤ)) = (sVn k a : ℤ) := by
  rw [dV_hi (by omega) ha1, add_zero]
  unfold sVn; dsimp only
  repeat (refine icr (fun _ => ?_) (fun _ => ?_))
  all_goals
    first
    | omega
    | (unfold cVn; dsimp only;
       (repeat (first | (apply m0p; omega) | (apply m0n; omega)));
       first
       | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
       | (rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega))

lemma colV_trans {k : ℕ} (hk : 1 ≤ k) : IsTransversal (6 * k + 4) (LV k hk) (colV k hk) := by
  by_cases hk1 : k = 1
  · subst hk1
    exact itc (by decide : checkTrans (6 * 1 + 4) (LV 1 (Nat.le_refl 1)) (colV 1 (Nat.le_refl 1)) = true)
  · by_cases hk2 : k = 2
    · subst hk2
      exact itc (by decide : checkTrans (6 * 2 + 4) (LV 2 (Nat.le_succ 1)) (colV 2 (Nat.le_succ 1)) = true)
    · have hk3 : 3 ≤ k := by omega
      constructor
      · rw [← Finite.injective_iff_bijective]
        intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
        have hv := congrArg Fin.val heq
        dsimp only [colV] at hv
        have := congrArg (iCV k) hv
        rw [colV_linv hk3 a₁ ha₁, colV_linv hk3 a₂ ha₂] at this
        exact Fin.ext this
      · rw [← Finite.injective_iff_bijective]
        have hsym_eq : ∀ a : Fin (6 * k + 4), (LV k hk a (colV k hk a)).val = sVn k a.val := by
          intro ⟨a, ha⟩
          dsimp only [LV, mDS, mkMod, colV]
          have heq_z : (((a : ℤ) + (cVn k a : ℤ) + dV k a (cVn k a)) % ((6 * k + 4 : ℕ) : ℤ)) =
              (sVn k a : ℤ) := by
            by_cases h1 : a ≤ 6
            · exact symV_eq_lo1 hk3 a h1
            · by_cases h2 : a ≤ 3 * k
              · exact symV_eq_lo2 hk3 a (by omega) h2
              · exact symV_eq_hi hk3 a (by omega) ha
          rw [heq_z]; exact Int.toNat_natCast _
        intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
        have hv := congrArg Fin.val heq
        rw [hsym_eq ⟨a₁, ha₁⟩, hsym_eq ⟨a₂, ha₂⟩] at hv
        have := congrArg (iSV k) hv
        rw [symV_linv hk3 a₁ ha₁, symV_linv hk3 a₂ ha₂] at this
        exact Fin.ext this
lemma exists_dom_6k4 {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : Fin (6 * k + 4) → Fin (6 * k + 4) → Fin (6 * k + 4),
      IsLatinSquare (6 * k + 4) L ∧
      ∃ T : Fin (6 * k + 4) → Fin (6 * k + 4), IsDominantTransversal (6 * k + 4) L T := by
  refine ⟨LV k hk, LV_latin hk, colV k hk, colV_trans hk, fun T' hT' => ?_⟩
  let r₀ : Fin (6 * k + 4) := ⟨1, by omega⟩
  let c₀ : Fin (6 * k + 4) := ⟨0, by omega⟩
  let minR : Fin (6 * k + 4) → ℤ := fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then -1
    else if r.val = 2 then 0
    else if r.val = 3 then -3
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k ∧ r.val % 3 = 0 then -2
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k ∧ r.val % 3 = 2 then -1
    else 0
  let maxR : Fin (6 * k + 4) → ℤ := fun r =>
    if r.val = 0 then 3
    else if r.val = 1 then 2
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k ∧ r.val % 3 = 1 then 2
    else if 4 ≤ r.val ∧ r.val ≤ 3 * k ∧ r.val % 3 = 2 then 1
    else 0
  have hdelta : ∀ r c : Fin (6 * k + 4), dI (6 * k + 4) r c (LV k hk r c) = dV k r.val c.val := fun r c =>
    deltaInt_mkMod (6 * k + 4) (by omega) r c (dV k r.val c.val) (dVb k r.val c.val).1 (dVb k r.val c.val).2
  have hsum_range_3 : ∀ m : ℕ, ∀ f : ℕ → ℤ,
      (∀ i < m, f (3 * i + 4) + f (3 * i + 5) + f (3 * i + 6) = f 4 + f 5 + f 6) →
      ∑ j ∈ Finset.range (3 * m), f (j + 4) = (m : ℤ) * (f 4 + f 5 + f 6) := by
    intro m f hper
    induction m with
    | zero => simp
    | succ s ih =>
      rw [show 3 * (s + 1) = 3 * s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (fun i hi => hper i (by omega))]
      have hp := hper s (by omega)
      have h2 : 3 * s + 1 + 4 = 3 * s + 5 := by omega
      have h3 : 3 * s + 2 + 4 = 3 * s + 6 := by omega
      rw [h2, h3]; push_cast; linear_combination hp
  have hsum_fn : ∀ (g : ℕ → ℤ), (∀ a, 3 * k < a → g a = 0) →
      (∀ a, 4 ≤ a → a ≤ 3 * k → g a = if a % 3 = 1 then g 4 else if a % 3 = 2 then g 5 else g 6) →
      ∑ r : Fin (6 * k + 4), g r.val =
        g 0 + g 1 + g 2 + g 3 + ((k - 1 : ℕ) : ℤ) * (g 4 + g 5 + g 6) := by
    intro g htail hper
    rw [Fin.sum_univ_eq_sum_range g]
    have hsplit1 : 6 * k + 4 = (3 * k + 1) + (3 * k + 3) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (3 * k + 3), g (3 * k + 1 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => htail _ (by omega))
    rw [hzero, add_zero]
    have hsplit2 : 3 * k + 1 = 4 + 3 * (k - 1) := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hhead : ∑ x ∈ Finset.range 4, g x = g 0 + g 1 + g 2 + g 3 := by
      simp [Finset.sum_range_succ]
    rw [hhead]
    have hmid : ∑ x ∈ Finset.range (3 * (k - 1)), g (4 + x) =
        ((k - 1 : ℕ) : ℤ) * (g 4 + g 5 + g 6) := by
      have heq : ∑ x ∈ Finset.range (3 * (k - 1)), g (4 + x) =
          ∑ x ∈ Finset.range (3 * (k - 1)), g (x + 4) :=
        Finset.sum_congr rfl (fun x _ => by rw [add_comm])
      rw [heq]
      refine hsum_range_3 (k - 1) g (fun i hi => ?_)
      rw [hper (3 * i + 4) (by omega) (by omega), hper (3 * i + 5) (by omega) (by omega),
        hper (3 * i + 6) (by omega) (by omega)]
      simp [show (3 * i + 4) % 3 = 1 by omega, show (3 * i + 5) % 3 = 2 by omega,
        show (3 * i + 6) % 3 = 0 by omega]
    rw [hmid]
  have hsum_max : ∑ r : Fin (6 * k + 4), maxR r = ((3 * k + 2 : ℕ) : ℤ) := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 3 else if a = 1 then 2
      else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 1 then 2
      else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 2 then 1 else 0
    change ∑ r : Fin (6 * k + 4), gm r.val = _
    by_cases hk1 : k = 1
    · subst hk1; decide
    · have hg4 : gm 4 = 2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg5 : gm 5 = 1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 3 := rfl
      have hg1 : gm 1 = 2 := rfl
      have hg2 : gm 2 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg3 : gm 3 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg4, hg5, hg6]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]; omega
  have hsum_min : -((3 * k + 2 : ℕ) : ℤ) < ∑ r : Fin (6 * k + 4), minR r := by
    let gm : ℕ → ℤ := fun a =>
      if a = 0 then 0 else if a = 1 then -1 else if a = 2 then 0 else if a = 3 then -3
      else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 0 then -2
      else if 4 ≤ a ∧ a ≤ 3 * k ∧ a % 3 = 2 then -1 else 0
    change -((3 * k + 2 : ℕ) : ℤ) < ∑ r : Fin (6 * k + 4), gm r.val
    by_cases hk1 : k = 1
    · subst hk1; decide
    · have hg4 : gm 4 = 0 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg5 : gm 5 = -1 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg6 : gm 6 = -2 := by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl
      have hg0 : gm 0 = 0 := rfl
      have hg1 : gm 1 = -1 := rfl
      have hg2 : gm 2 = 0 := rfl
      have hg3 : gm 3 = -3 := rfl
      rw [hsum_fn gm
        (fun a ha => by dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl)
        (fun a h1 h2 => by
          rw [hg4, hg5, hg6]
          (repeat (refine ier (fun _ => ?_) (fun _ => ?_))); all_goals (dsimp only [gm]; (repeat (first | (apply iep; omega) | (apply ien; omega))); rfl))]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]; omega
  have hT'pin : T' r₀ = c₀ := pinned_of_delta_bounds (6 * k + 4) (3 * k + 2) (by omega) (by omega)
    (LV k hk) minR maxR
    (fun r c => by
      rw [hdelta]; unfold dV; dsimp only
      repeat (refine ite_le_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [minR]; (repeat (first | (apply ite_le_pos; omega) | (apply ite_le_neg; omega) | (refine ite_ge_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    (fun r c => by
      rw [hdelta]; unfold dV; dsimp only
      repeat (refine ite_ge_of (fun _ => ?_) (fun _ => ?_))
      all_goals (dsimp only [maxR]; (repeat (first | (apply ite_ge_pos; omega) | (apply ite_ge_neg; omega) | (refine ite_le_of (fun _ => ?_) (fun _ => ?_)))); all_goals omega))
    hsum_max hsum_min r₀ c₀
    (fun c hc => by
      rw [hdelta] at hc; apply Fin.ext
      have hmr : maxR r₀ = 2 := rfl
      rw [hmr] at hc; dsimp only [r₀, c₀] at hc ⊢
      revert hc; unfold dV; dsimp only
      (repeat (refine ite_imp_of (fun _ => ?_) (fun _ => ?_))); all_goals (intro hc; omega))
    T' hT'
  refine ⟨r₀, ?_⟩
  rw [hT'pin]; apply Fin.ext; rfl
/-! ## Section 6: Main Theorem Proof -/

theorem main_proof :
    (∀ n : ℕ, (n = 5 ∨ n = 7 ∨ (8 ≤ n ∧ n % 4 ≠ 3)) →
      ∃ L : Fin n → Fin n → Fin n, IsLatinSquare n L ∧
        ∃ T : Fin n → Fin n, IsDominantTransversal n L T) ∧
    (∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G →
      ∀ T : G → G, Function.Bijective T → Function.Bijective (fun x : G => x * T x) →
        ∃ T' : G → G, Function.Bijective T' ∧ Function.Bijective (fun x : G => x * T' x) ∧
          ∀ x : G, T x ≠ T' x) ∧
    (∀ (n : ℕ) (hn : 1 < n) (L : Fin n → Fin n → Fin n),
      IsLatinSquare n L → IsDiagonallyCyclic n (Nat.lt_trans Nat.zero_lt_one hn) L →
        ∀ T : Fin n → Fin n, ¬ IsDominantTransversal n L T) := by
  refine ⟨?_, group_no_dominant, diagcyc_no_dominant⟩
  intro n hn
  rcases hn with rfl | rfl | ⟨h8, hmod4⟩
  · exact exists_dom_5
  · exact exists_dom_7
  · by_cases hn8 : n = 8
    · subst hn8; exact exists_dom_8
    · by_cases hodd : n % 2 = 1
      · have heq : n = 4 * (n / 4) + 1 := by omega
        rw [heq]; exact exists_dom_4k1 (by omega)
      · have hmod6 : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
        rcases hmod6 with h0 | h2 | h4
        · have heq : n = 6 * (n / 6) := by omega
          rw [heq]; exact exists_dom_6k (by omega)
        · have heq : n = 6 * (n / 6) + 2 := by omega
          rw [heq]; exact exists_dom_6k2 (by omega)
        · have heq : n = 6 * (n / 6) + 4 := by omega
          rw [heq]; exact exists_dom_6k4 (by omega)

end OMA.P_arxiv_2607_17547

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17547.main :=
  OMA.P_arxiv_2607_17547.main_proof
