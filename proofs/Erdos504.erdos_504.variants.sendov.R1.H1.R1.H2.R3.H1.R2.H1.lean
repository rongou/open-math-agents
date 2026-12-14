import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2
import Mathlib

/-
Base case n = 4, K = 7 (L(7) = 10) for the weighted inequality on D(K) configurations:
every D(7) configuration on P with 2 <= P.card satisfies sum_{v in P} 2^r(v) <= 10.
Strategy:
1. Bound r(v) <= 2 for every v in P and expand each v into a module of 2^r(v) points
   using an independent subset of available line classes at v, yielding a D(7)
   configuration of size sum_{v in P} 2^r(v).
2. Show x < y iff d' x y < 7 is a strict total order on any D(7) configuration,
   producing an ordered (TB)+(NZ)+(WAR)+(WAL) labeling on Fin m with M = 7.
3. Apply the word14 classification on bstar from R1.H1.R1 to prove m <= 10.
-/

open private OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_period
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_antipodal
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_left
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_right
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_no_island
  from OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1

namespace Erdos504BaseCaseK7

section CapacityExpansion

private abbrev cd7 (i j : ℕ) : ℕ :=
  min ((i + 7 - j) % 7) ((j + 7 - i) % 7)

private def avail7 {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (v : Fin N) :
    Finset ℕ :=
  (Finset.range 7).filter (fun i => ∀ w ∈ P, w ≠ v → 2 ≤ cd7 i (d v w % 7))

private def indepSet7 (A : Finset ℕ) : Finset (Finset ℕ) :=
  A.powerset.filter (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd7 i j)

private def r7 {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (v : Fin N) : ℕ :=
  (indepSet7 (avail7 d P v)).sup Finset.card

private abbrev validTri7 (dxy dyz dzx : ℕ) : Prop :=
  let a := (dyz + 14 - dxy) % 14
  let b := (dzx + 14 - dyz) % 14
  let c := (dxy + 14 - dzx) % 14
  (2 ≤ a ∧ a ≤ 7 ∧ 2 ≤ b ∧ b ≤ 7 ∧ 2 ≤ c ∧ c ≤ 7) ∨
  (7 ≤ a ∧ a + 2 ≤ 14 ∧ 7 ≤ b ∧ b + 2 ≤ 14 ∧ 7 ≤ c ∧ c + 2 ≤ 14)

private lemma no_indep3_avoiding :
    ∀ u a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
      2 ≤ cd7 a.val u.val → 2 ≤ cd7 b.val u.val → 2 ≤ cd7 c.val u.val →
      2 ≤ cd7 a.val b.val → 2 ≤ cd7 b.val c.val → 2 ≤ cd7 a.val c.val → False := by
  decide

private lemma r7_le_two {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N))
    (hP : 2 ≤ P.card) {v : Fin N} (hv : v ∈ P) : r7 d P v ≤ 2 := by
  have hex : ∃ w ∈ P, w ≠ v := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    by_cases hva : a = v
    · exact ⟨b, hb, fun h => hab (hva.trans h.symm)⟩
    · exact ⟨a, ha, hva⟩
  obtain ⟨w, hwP, hwv⟩ := hex
  have hne : (indepSet7 (avail7 d P v)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨X, hXm, hXeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [r7, hXeq]
  by_contra! hgt
  obtain ⟨a, haX, b, hbX, c, hcX, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < X.card)
  have hmem := Finset.mem_filter.mp hXm
  have hsub := Finset.mem_powerset.mp hmem.1
  have haA := Finset.mem_filter.mp (hsub haX)
  have hbA := Finset.mem_filter.mp (hsub hbX)
  have hcA := Finset.mem_filter.mp (hsub hcX)
  let fa : Fin 7 := ⟨a, Finset.mem_range.mp haA.1⟩
  let fb : Fin 7 := ⟨b, Finset.mem_range.mp hbA.1⟩
  let fc : Fin 7 := ⟨c, Finset.mem_range.mp hcA.1⟩
  let fu : Fin 7 := ⟨d v w % 7, Nat.mod_lt _ (by decide)⟩
  exact no_indep3_avoiding fu fa fb fc
    (fun h => hab (congrArg Fin.val h))
    (fun h => hbc (congrArg Fin.val h))
    (fun h => hac (congrArg Fin.val h))
    (haA.2 w hwP hwv) (hbA.2 w hwP hwv) (hcA.2 w hwP hwv)
    (hmem.2 a haX b hbX hab) (hmem.2 b hbX c hcX hbc) (hmem.2 a haX c hcX hac)

private def gadget4 (c₀ c₁ : ℕ) (i j : Fin 4) : ℕ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then c₀
  else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 2) then c₀ + 7
  else if i.val < 2 then c₁
  else c₁ + 7

private lemma gadget4_lt :
    ∀ c₀ c₁ : Fin 7, ∀ i j : Fin 4, gadget4 c₀.val c₁.val i j < 14 := by
  decide

private lemma gadget4_opp :
    ∀ c₀ c₁ : Fin 7, ∀ i j : Fin 4, i ≠ j →
      gadget4 c₀.val c₁.val j i + 7 = gadget4 c₀.val c₁.val i j ∨
      gadget4 c₀.val c₁.val i j + 7 = gadget4 c₀.val c₁.val j i := by
  decide

private lemma gadget4_mod :
    ∀ c₀ c₁ : Fin 7, ∀ i j : Fin 4, i ≠ j →
      gadget4 c₀.val c₁.val i j % 7 = c₀.val ∨ gadget4 c₀.val c₁.val i j % 7 = c₁.val := by
  decide

private lemma gadget4_tri :
    ∀ c₀ c₁ : Fin 7, 2 ≤ cd7 c₀.val c₁.val → ∀ i j k : Fin 4,
      i ≠ j → j ≠ k → i ≠ k →
      validTri7 (gadget4 c₀.val c₁.val i j) (gadget4 c₀.val c₁.val j k)
        (gadget4 c₀.val c₁.val k i) := by
  decide

private lemma exists_internal_d {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N))
    (hP : 2 ≤ P.card) {v : Fin N} (hv : v ∈ P) :
    ∃ f : Fin (2 ^ r7 d P v) → Fin (2 ^ r7 d P v) → ℕ,
      (∀ i j, f i j < 14) ∧
      (∀ i j, i ≠ j → f j i + 7 = f i j ∨ f i j + 7 = f j i) ∧
      (∀ i j, i ≠ j → f i j % 7 ∈ avail7 d P v) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → validTri7 (f i j) (f j k) (f k i)) := by
  have hne : (indepSet7 (avail7 d P v)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨X, hXm, hXeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hr : r7 d P v = X.card := hXeq
  have hle : r7 d P v ≤ 2 := r7_le_two d P hP hv
  have hmem := Finset.mem_filter.mp hXm
  have hsub := Finset.mem_powerset.mp hmem.1
  rcases (by omega : r7 d P v = 0 ∨ r7 d P v = 1 ∨ r7 d P v = 2)
      with h0 | h1 | h2
  · rw [h0, pow_zero]
    exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_lt_succ 13, fun i j h => (h (Subsingleton.elim i j)).elim,
      fun i j h => (h (Subsingleton.elim i j)).elim,
      fun i j _ h => (h (Subsingleton.elim i j)).elim⟩
  · rw [h1, pow_one]
    have hX1 : X.card = 1 := by omega
    obtain ⟨c₀, rfl⟩ := Finset.card_eq_one.mp hX1
    have hc₀ : c₀ ∈ avail7 d P v := hsub (Finset.mem_singleton_self c₀)
    have hc₀_lt : c₀ < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hc₀).1
    refine ⟨fun i j => if i = j then 0 else if i.val = 0 then c₀ else c₀ + 7,
      ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only
      split_ifs <;> omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [Nat.mod_eq_of_lt hc₀_lt] using hc₀
      · simpa [Nat.add_mod_right, Nat.mod_eq_of_lt hc₀_lt] using hc₀
      · exact (hij rfl).elim
    · intro i j k hij hjk hik
      fin_cases i <;> fin_cases j <;> fin_cases k <;> omega
  · rw [h2, show (2 ^ 2 : ℕ) = 4 by decide]
    have hX2 : X.card = 2 := by omega
    obtain ⟨c₀, c₁, hcne, rfl⟩ := Finset.card_eq_two.mp hX2
    have hc₀ : c₀ ∈ avail7 d P v := hsub (Finset.mem_insert_self c₀ _)
    have hc₁ : c₁ ∈ avail7 d P v := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁))
    have hc₀_lt : c₀ < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hc₀).1
    have hc₁_lt : c₁ < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
    have hcd : 2 ≤ cd7 c₀ c₁ :=
      hmem.2 c₀ (Finset.mem_insert_self c₀ _) c₁
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)) hcne
    refine ⟨gadget4 c₀ c₁, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact gadget4_lt ⟨c₀, hc₀_lt⟩ ⟨c₁, hc₁_lt⟩ i j
    · intro i j hij
      exact gadget4_opp ⟨c₀, hc₀_lt⟩ ⟨c₁, hc₁_lt⟩ i j hij
    · intro i j hij
      rcases gadget4_mod ⟨c₀, hc₀_lt⟩ ⟨c₁, hc₁_lt⟩ i j hij with hm | hm
      · simpa [hm] using hc₀
      · simpa [hm] using hc₁
    · intro i j k hij hjk hik
      exact gadget4_tri ⟨c₀, hc₀_lt⟩ ⟨c₁, hc₁_lt⟩ hcd i j k hij hjk hik

private lemma validTri7_rot :
    ∀ x y z : Fin 14, validTri7 x.val y.val z.val → validTri7 y.val z.val x.val := by
  decide

private lemma validTri7_two_same :
    ∀ u_int u_ext u_ext_opp : Fin 14,
      (u_ext_opp.val + 7 = u_ext.val ∨ u_ext.val + 7 = u_ext_opp.val) →
      2 ≤ cd7 (u_int.val % 7) (u_ext.val % 7) →
      validTri7 u_int.val u_ext.val u_ext_opp.val := by
  decide

end CapacityExpansion

section OrderToTB

private lemma no_three_cycle_lt7 :
    ∀ x y z : Fin 7, ¬ validTri7 x.val y.val z.val := by
  decide

private lemma tri_to_TB_NZ :
    ∀ u v w : Fin 7, validTri7 u.val w.val (v.val + 7) →
      ((u ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ u)) ∧ (u.val + 2 ≤ w.val ∨ w.val + 2 ≤ u.val) := by
  decide

private lemma tri_to_WAR :
    ∀ w : Fin 14, ¬ validTri7 0 w.val 13 := by
  decide

private lemma tri_to_WAL :
    ∀ w : Fin 14, ¬ validTri7 w.val 6 7 := by
  decide

private lemma bound_of_d_config {M : Type} [Fintype M] [DecidableEq M]
    (d : M → M → ℕ)
    (hlt : ∀ x y : M, d x y < 14)
    (hopp : ∀ x y : M, x ≠ y → d y x + 7 = d x y ∨ d x y + 7 = d y x)
    (htri : ∀ x y z : M, x ≠ y → y ≠ z → x ≠ z → validTri7 (d x y) (d y z) (d z x))
    (h_tb : ∀ {m : ℕ} (a : Fin m → Fin m → Fin 7),
      (∀ i j k : Fin m, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin m, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin m, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6)) →
      (∀ i₁ i₂ j : Fin m, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) →
      m ≤ 10) :
    Fintype.card M ≤ 10 := by
  classical
  let leM : M → M → Prop := fun x y => x = y ∨ (x ≠ y ∧ d x y < 7)
  have htrich : ∀ x y : M, x ≠ y → (d x y < 7 ∧ ¬ d y x < 7) ∨ (d y x < 7 ∧ ¬ d x y < 7) := by
    intro x y hxy
    have hx := hlt x y
    have hy := hlt y x
    rcases hopp x y hxy with h | h <;> omega
  have htotal : ∀ x y : M, leM x y ∨ leM y x := by
    intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    · rcases htrich x y hxy with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Or.inr ⟨hxy, h1⟩)
      · exact Or.inr (Or.inr ⟨Ne.symm hxy, h2⟩)
  have hantisymm : ∀ x y : M, leM x y → leM y x → x = y := by
    intro x y h1 h2
    by_contra hxy
    rcases h1 with rfl | ⟨_, h1⟩
    · exact hxy rfl
    rcases h2 with rfl | ⟨_, h2⟩
    · exact hxy rfl
    rcases htrich x y hxy with ⟨_, hno⟩ | ⟨_, hno⟩
    · exact hno h2
    · exact hno h1
  have htrans : ∀ x y z : M, leM x y → leM y z → leM x z := by
    intro x y z h1 h2
    rcases h1 with rfl | ⟨hxy_ne, hxy⟩
    · exact h2
    rcases h2 with rfl | ⟨hyz_ne, hyz⟩
    · exact Or.inr ⟨hxy_ne, hxy⟩
    by_cases hxz : x = z
    · subst hxz
      exact Or.inl rfl
    rcases htrich x z hxz with ⟨hOK, _⟩ | ⟨hzx, _⟩
    · exact Or.inr ⟨hxz, hOK⟩
    · exfalso
      exact no_three_cycle_lt7 ⟨d x y, hxy⟩ ⟨d y z, hyz⟩ ⟨d z x, hzx⟩
        (htri x y z hxy_ne hyz_ne hxz)
  have : IsTotal M leM := ⟨htotal⟩
  have : IsTrans M leM := ⟨htrans⟩
  have : IsAntisymm M leM := ⟨hantisymm⟩
  let l : List M := (Finset.univ : Finset M).sort leM
  have hlen : l.length = Fintype.card M := by
    rw [Finset.length_sort leM, Finset.card_univ]
  have hnodup : l.Nodup := (Finset.univ : Finset M).sort_nodup leM
  have hsorted : l.Pairwise leM := (Finset.univ : Finset M).pairwise_sort leM
  let m := Fintype.card M
  let p : Fin m → M := fun i => l[i.val]'(by omega)
  have hp_inj : Function.Injective p := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hp_lt : ∀ {i j : Fin m}, i < j → d (p i) (p j) < 7 := by
    intro i j hij
    have hle : leM (p i) (p j) := List.pairwise_iff_getElem.mp hsorted i.val j.val
      (by omega) (by omega) hij
    rcases hle with heq | ⟨_, hlt7⟩
    · exfalso
      have := hp_inj heq
      omega
    · exact hlt7
  have hp_opp : ∀ {i j : Fin m}, i < j → d (p j) (p i) = d (p i) (p j) + 7 := by
    intro i j hij
    have hij_ne : p i ≠ p j := fun heq => by have := hp_inj heq; omega
    have h1 := hp_lt hij
    have h2 := hlt (p j) (p i)
    rcases hopp (p i) (p j) hij_ne with h | h <;> omega
  let a : Fin m → Fin m → Fin 7 := fun i j => ⟨d (p i) (p j) % 7, Nat.mod_lt _ (by decide)⟩
  have ha_val : ∀ {i j : Fin m}, i < j → (a i j : ℕ) = d (p i) (p j) := by
    intro i j hij
    exact Nat.mod_eq_of_lt (hp_lt hij)
  have ha_lt : ∀ {i j : Fin m}, i < j → d (p i) (p j) = (a i j : ℕ) :=
    fun hij => (ha_val hij).symm
  refine h_tb a ?_ ?_ ?_ ?_
  · intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have htr := htri (p i) (p j) (p k) (fun e => by have := hp_inj e; omega)
      (fun e => by have := hp_inj e; omega) (fun e => by have := hp_inj e; omega)
    rw [hp_opp hik, ha_lt hij, ha_lt hjk, ha_lt hik] at htr
    exact (tri_to_TB_NZ (a i j) (a i k) (a j k) htr).1
  · intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have htr := htri (p i) (p j) (p k) (fun e => by have := hp_inj e; omega)
      (fun e => by have := hp_inj e; omega) (fun e => by have := hp_inj e; omega)
    rw [hp_opp hik, ha_lt hij, ha_lt hjk, ha_lt hik] at htr
    exact (tri_to_TB_NZ (a i j) (a i k) (a j k) htr).2
  · intro j k₁ k₂ hjk₁ hjk₂ ⟨h0, h6⟩
    have hk₁₂ : k₁ ≠ k₂ := by
      rintro rfl
      omega
    have htr := htri (p j) (p k₁) (p k₂) (fun e => by have := hp_inj e; omega)
      (fun e => by have := hp_inj e; omega) (fun e => by have := hp_inj e; omega)
    rw [ha_lt hjk₁, hp_opp hjk₂, ha_lt hjk₂, h0, h6] at htr
    exact tri_to_WAR ⟨d (p k₁) (p k₂), hlt (p k₁) (p k₂)⟩ htr
  · intro i₁ i₂ j hi₁j hi₂j ⟨h0, h6⟩
    have hi₁₂ : i₁ ≠ i₂ := by
      rintro rfl
      omega
    have htr := htri (p i₁) (p i₂) (p j) (fun e => by have := hp_inj e; omega)
      (fun e => by have := hp_inj e; omega) (fun e => by have := hp_inj e; omega)
    rw [ha_lt hi₂j, hp_opp hi₁j, ha_lt hi₁j, h0, h6] at htr
    exact tri_to_WAL ⟨d (p i₁) (p i₂), hlt (p i₁) (p i₂)⟩ htr

end OrderToTB

section Word14Bound

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
  (bstar bstar_period bstar_antipodal bstar_left bstar_right bstar_no_island)

private def word14_one (u t : Fin 14) : Bool :=
  decide ((t.val + 14 - u.val) % 14 < 7)

private def word14_three (u t : Fin 14) : Bool :=
  let r := (t.val + 14 - u.val) % 14
  decide (r = 3 ∨ r = 4 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 12 ∨ r = 13)

private def word14_bad (u v : Fin 14) : Prop :=
  ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
   (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
   (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13)

private lemma word14_bad_symm : ∀ u v : Fin 14, word14_bad u v → word14_bad v u := by
  unfold word14_bad
  decide

private def extend14 (b : Fin 7 → Bool) (t : Fin 14) : Bool :=
  if h : t.val < 7 then b ⟨t.val, h⟩ else !(b ⟨t.val - 7, by omega⟩)

private lemma bool14_classify :
    ∀ b : Fin 7 → Bool,
      (∀ t : Fin 14, extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
        extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
          extend14 b ⟨(t.val + 2) % 14, by omega⟩) →
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_one u t) ∨
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_three u t) := by
  set_option maxRecDepth 10000 in decide

private lemma pair14_one_gap :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_one u ⟨r.val, by omega⟩ = true →
      word14_one u ⟨r.val + 1, by omega⟩ = true →
      word14_one v ⟨r.val, by omega⟩ = false →
      word14_one v ⟨r.val + 1, by omega⟩ = false →
      u.val / 2 ≠ v.val / 2 := by
  decide

private lemma pair14_three_forbidden :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_bad u v →
      ¬(word14_three u ⟨r.val, by omega⟩ = true ∧
        word14_three u ⟨r.val + 1, by omega⟩ = true ∧
        word14_three v ⟨r.val, by omega⟩ = false ∧
        word14_three v ⟨r.val + 1, by omega⟩ = false) := by
  unfold word14_bad
  decide

private def word14_offset (t : Fin 4) : Fin 14 :=
  match t.val with
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | _ => 9

private def word14_center (u : Fin 14) (t : Fin 4) : Fin 14 :=
  ⟨(u.val + 14 - (word14_offset t).val) % 14, Nat.mod_lt _ (by omega)⟩

private lemma word14_center_eq_bad :
    ∀ u v : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center v s →
      u = v ∨
        ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
         (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
         (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13) := by
  decide

private lemma word14_center_same_u :
    ∀ u : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center u s → t = s := by
  decide

private lemma word14_three_set_bound :
    ∀ S : Finset (Fin 14),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ word14_bad u v) →
      S.card ≤ 3 := by
  intro S hAvoid
  let U := {u : Fin 14 // u ∈ S}
  let f : U × Fin 4 → Fin 14 := fun x => word14_center x.1.1 x.2
  have hinj : Function.Injective f := by
    intro x y hxy
    have hcase := word14_center_eq_bad x.1.1 y.1.1 x.2 y.2 hxy
    rcases hcase with huv | hbad
    · have hsub : x.1 = y.1 := Subtype.ext huv
      have hts : x.2 = y.2 := word14_center_same_u x.1.1 x.2 y.2 (by simpa [f, hsub] using hxy)
      exact Prod.ext hsub hts
    · have hne : x.1.1 ≠ y.1.1 := by
        intro heq
        have hv : x.1.1.val = y.1.1.val := congrArg Fin.val heq
        simp [hv] at hbad
      have hav := hAvoid x.1.1 x.1.2 y.1.1 y.1.2 hne
      exact (hav hbad).elim
  have hcard := Fintype.card_le_of_injective f hinj
  have hcard' : 4 * S.card ≤ 14 := by
    simpa [f, U, Fintype.card_prod, Nat.mul_comm] using hcard
  omega

private theorem tb_bound_n4 {N : ℕ} (a : Fin N → Fin N → Fin 7)
    (_hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    N ≤ 10 := by
  let hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := by
    simpa using hWAR
  let hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := by
    simpa using hWAL
  have hM0 : 0 < 7 := by norm_num
  have hM2 : 2 ≤ 7 := by norm_num
  have hcode : ∀ j : Fin N, ∃ c : Bool × Fin 14, ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if c.1 then word14_three c.2 t else word14_one c.2 t) := by
    intro j
    let b : Fin 7 → Bool := fun r => bstar 7 N a j r.val
    have hB : ∀ t : Fin 14, extend14 b t = bstar 7 N a j t.val := by
      intro t
      by_cases ht : t.val < 7
      · simp [extend14, ht, b]
      · have hanti := bstar_antipodal 7 N a hNZ hWAR' hWAL' hM0 j (t.val - 7)
        have harg : t.val - 7 + 7 = t.val := by omega
        simp only [extend14, dif_neg ht, b]
        rw [harg] at hanti
        exact hanti.symm
    have hnoIsland : ∀ t : Fin 14,
        extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
          extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
            extend14 b ⟨(t.val + 2) % 14, by omega⟩ := by
      intro t hflip
      have hflip' : bstar 7 N a j t.val ≠ bstar 7 N a j ((t.val + 1) % 14) := by
        simpa only [hB t, hB ⟨(t.val + 1) % 14, by omega⟩] using hflip
      have hmod1 : bstar 7 N a j ((t.val + 1) % 14) = bstar 7 N a j (t.val + 1) := by
        by_cases ht13 : t.val = 13
        · have hmod : (t.val + 1) % 14 = 0 := by omega
          rw [hmod, show t.val + 1 = 14 by omega]
          simpa using (bstar_period 7 N a j 0).symm
        · have hlt : t.val + 1 < 14 := by omega
          simp [Nat.mod_eq_of_lt hlt]
      have hmod2 : bstar 7 N a j ((t.val + 2) % 14) = bstar 7 N a j (t.val + 2) := by
        by_cases hlt : t.val + 2 < 14
        · simp [Nat.mod_eq_of_lt hlt]
        · have hsub : (t.val + 2) % 14 = t.val + 2 - 14 := by omega
          rw [hsub]
          have hper := bstar_period 7 N a j (t.val + 2 - 14)
          rw [show t.val + 2 - 14 + 14 = t.val + 2 by omega] at hper
          exact hper.symm
      rw [hB ⟨(t.val + 1) % 14, by omega⟩, hB ⟨(t.val + 2) % 14, by omega⟩]
      rw [hmod1] at hflip' ⊢
      rw [hmod2]
      exact bstar_no_island 7 N a hNZ hWAR' hWAL' hM2 j t.val hflip'
    rcases bool14_classify b hnoIsland with hOne | hThree
    · rcases hOne with ⟨u, hu⟩
      refine ⟨(false, u), ?_⟩
      intro t
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hB t]
      exact hu t
    · rcases hThree with ⟨u, hu⟩
      refine ⟨(true, u), ?_⟩
      intro t
      simp only [↓reduceIte]
      rw [← hB t]
      exact hu t
  let code : Fin N → Bool × Fin 14 := fun j => Classical.choose (hcode j)
  have code_spec (j : Fin N) : ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if (code j).1 then word14_three (code j).2 t else word14_one (code j).2 t) :=
    Classical.choose_spec (hcode j)
  have hpair (i j : Fin N) (hij : i < j) :
      bstar 7 N a i (a i j).val = true ∧
      bstar 7 N a i ((a i j).val + 1) = true ∧
      bstar 7 N a j (a i j).val = false ∧
      bstar 7 N a j ((a i j).val + 1) = false := by
    have hL := bstar_left 7 N a hNZ hWAL' hM0 hij
    have hR := bstar_right 7 N a hNZ hWAR' hM0 hij
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = false)
  let S₃ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = true)
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ S₁ ∪ S₃ := by
    intro j _
    simp only [S₁, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (code j).1 <;> simp
  have hcount : N ≤ S₁.card + S₃.card := by
    have hu := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hu
    have hu' := Finset.card_union_le S₁ S₃
    omega
  have hS₁ : S₁.card ≤ 7 := by
    let f : Fin N → Fin 7 := fun j => ⟨(code j).2.val / 2, by omega⟩
    have hinj : Set.InjOn f S₁ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = false := by simpa [S₁] using hi
      have hjTag : (code j).1 = false := by simpa [S₁] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_one (code i).2 t := by
        intro t
        simpa [hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_one (code j).2 t := by
        intro t
        simpa [hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have hg := pair14_one_gap (code i).2 (code j).2 (a i j)
          (by rw [← hiWord]; exact hp.1)
          (by rw [← hiWord]; exact hp.2.1)
          (by rw [← hjWord]; exact hp.2.2.1)
          (by rw [← hjWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame)
      · have hp := hpair j i hgt
        have hg := pair14_one_gap (code j).2 (code i).2 (a j i)
          (by rw [← hjWord]; exact hp.1)
          (by rw [← hjWord]; exact hp.2.1)
          (by rw [← hiWord]; exact hp.2.2.1)
          (by rw [← hiWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame).symm
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  have hS₃ : S₃.card ≤ 3 := by
    let idx : Fin N → Fin 14 := fun j => (code j).2
    have hinj : Set.InjOn idx S₃ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have h11 : word14_three (idx i) ⟨(a i j).val, by omega⟩ = true := by
          rw [← hiWord]
          exact hp.1
        have h00 : word14_three (idx j) ⟨(a i j).val, by omega⟩ = false := by
          rw [← hjWord]
          exact hp.2.2.1
        rw [hsame] at h11
        rw [h00] at h11
        cases h11
      · have hp := hpair j i hgt
        have h11 : word14_three (idx j) ⟨(a j i).val, by omega⟩ = true := by
          rw [← hjWord]
          exact hp.1
        have h00 : word14_three (idx i) ⟨(a j i).val, by omega⟩ = false := by
          rw [← hiWord]
          exact hp.2.2.1
        rw [hsame.symm] at h11
        rw [h00] at h11
        cases h11
    let R : Finset (Fin 14) := S₃.image idx
    have hRcard : R.card = S₃.card := Finset.card_image_iff.mpr hinj
    have hAvoid : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ word14_bad u v := by
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := by
        intro heq
        apply huv
        simp [heq]
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp := hpair i j hlt
        have hnot : ¬ word14_bad (idx i) (idx j) := by
          intro hbad
          exact pair14_three_forbidden (idx i) (idx j) (a i j) hbad
            ⟨by rw [← hiWord]; exact hp.1,
             by rw [← hiWord]; exact hp.2.1,
             by rw [← hjWord]; exact hp.2.2.1,
             by rw [← hjWord]; exact hp.2.2.2⟩
        simpa [idx] using hnot
      · have hp := hpair j i hgt
        have hnot : ¬ word14_bad (idx j) (idx i) := by
          intro hbad
          exact pair14_three_forbidden (idx j) (idx i) (a j i) hbad
            ⟨by rw [← hjWord]; exact hp.1,
             by rw [← hjWord]; exact hp.2.1,
             by rw [← hiWord]; exact hp.2.2.1,
             by rw [← hiWord]; exact hp.2.2.2⟩
        intro hbad
        exact hnot (word14_bad_symm _ _ hbad)
    have hRbound := word14_three_set_bound R hAvoid
    rw [hRcard] at hRbound
    exact hRbound
  omega

end Word14Bound

end Erdos504BaseCaseK7

open Erdos504BaseCaseK7 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H1 := by
  classical
  intro N d P hP hlt hopp htri
  let M := Σ v : P, Fin (2 ^ r7 d P v.1)
  have hcardM : Fintype.card M =
      ∑ v ∈ P, 2 ^ r7 d P v := by
    simp only [M, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
    exact Finset.sum_attach P (fun v => 2 ^ r7 d P v)
  let dint (v : P) := Classical.choose (exists_internal_d d P hP v.2)
  have hdint_spec (v : P) := Classical.choose_spec (exists_internal_d d P hP v.2)
  let d' : M → M → ℕ := fun x y =>
    if h : x.1 = y.1 then
      dint x.1 x.2 (cast (by rw [h]) y.2)
    else
      d x.1.1 y.1.1
  have hd'_lt : ∀ x y : M, d' x y < 14 := by
    intro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩
    dsimp [d']
    split_ifs with h
    · exact (hdint_spec v₁).1 k₁ _
    · exact hlt v₁.1 v₁.2 v₂.1 v₂.2
  have hd'_opp : ∀ x y : M, x ≠ y → d' y x + 7 = d' x y ∨ d' x y + 7 = d' y x := by
    intro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ hne
    dsimp [d']
    by_cases h : v₁ = v₂
    · subst h
      simp only [↓reduceDIte, cast_eq]
      have hk : k₁ ≠ k₂ := fun e => hne (by subst e; rfl)
      exact (hdint_spec v₁).2.1 k₁ k₂ hk
    · have hv : v₁.1 ≠ v₂.1 := fun e => h (Subtype.ext e)
      simp only [dif_neg h, dif_neg (Ne.symm h)]
      exact hopp v₁.1 v₁.2 v₂.1 v₂.2 hv
  have hd'_tri_two_same :
      ∀ (v w : P) (hvw : v ≠ w) (k₁ k₂ : Fin (2 ^ r7 d P v.1)) (_ : k₁ ≠ k₂)
        (k₃ : Fin (2 ^ r7 d P w.1)),
        validTri7 (d' ⟨v, k₁⟩ ⟨v, k₂⟩) (d' ⟨v, k₂⟩ ⟨w, k₃⟩) (d' ⟨w, k₃⟩ ⟨v, k₁⟩) := by
    intro v w hvw k₁ k₂ hk k₃
    simp only [d', ↓reduceDIte, cast_eq, dif_neg hvw, dif_neg (Ne.symm hvw)]
    have hin := (hdint_spec v).2.2.1 k₁ k₂ hk
    have hcd := (Finset.mem_filter.mp hin).2 w.1 w.2 (fun e => hvw (Subtype.ext e).symm)
    exact validTri7_two_same
      ⟨dint v k₁ k₂, (hdint_spec v).1 k₁ k₂⟩
      ⟨d v.1 w.1, hlt v.1 v.2 w.1 w.2⟩
      ⟨d w.1 v.1, hlt w.1 w.2 v.1 v.2⟩
      (hopp v.1 v.2 w.1 w.2 (fun e => hvw (Subtype.ext e)))
      (by simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hin).1)] using hcd)
  have hd'_tri : ∀ x y z : M, x ≠ y → y ≠ z → x ≠ z → validTri7 (d' x y) (d' y z) (d' z x) := by
    intro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ ⟨v₃, k₃⟩ hxy hyz hxz
    by_cases h12 : v₁ = v₂ <;> by_cases h23 : v₂ = v₃ <;> by_cases h13 : v₁ = v₃
    · subst h12; subst h23
      have hk12 : k₁ ≠ k₂ := fun e => hxy (by subst e; rfl)
      have hk23 : k₂ ≠ k₃ := fun e => hyz (by subst e; rfl)
      have hk13 : k₁ ≠ k₃ := fun e => hxz (by subst e; rfl)
      simpa [d'] using (hdint_spec v₁).2.2.2 k₁ k₂ k₃ hk12 hk23 hk13
    · exact (h13 (h12.trans h23)).elim
    · exact (h23 (h12.symm.trans h13)).elim
    · subst h12
      have hk : k₁ ≠ k₂ := fun e => hxy (by subst e; rfl)
      exact hd'_tri_two_same v₁ v₃ h13 k₁ k₂ hk k₃
    · exact (h12 (h13.trans h23.symm)).elim
    · subst h23
      have hk : k₂ ≠ k₃ := fun e => hyz (by subst e; rfl)
      have hbase := hd'_tri_two_same v₂ v₁ (Ne.symm h12) k₂ k₃ hk k₁
      exact validTri7_rot
        ⟨d' ⟨v₂, k₃⟩ ⟨v₁, k₁⟩, hd'_lt _ _⟩
        ⟨d' ⟨v₁, k₁⟩ ⟨v₂, k₂⟩, hd'_lt _ _⟩
        ⟨d' ⟨v₂, k₂⟩ ⟨v₂, k₃⟩, hd'_lt _ _⟩
        (validTri7_rot
          ⟨d' ⟨v₂, k₂⟩ ⟨v₂, k₃⟩, hd'_lt _ _⟩
          ⟨d' ⟨v₂, k₃⟩ ⟨v₁, k₁⟩, hd'_lt _ _⟩
          ⟨d' ⟨v₁, k₁⟩ ⟨v₂, k₂⟩, hd'_lt _ _⟩
          hbase)
    · subst h13
      have hk : k₃ ≠ k₁ := fun e => hxz (by subst e; rfl)
      exact validTri7_rot
        ⟨d' ⟨v₁, k₃⟩ ⟨v₁, k₁⟩, hd'_lt _ _⟩
        ⟨d' ⟨v₁, k₁⟩ ⟨v₂, k₂⟩, hd'_lt _ _⟩
        ⟨d' ⟨v₂, k₂⟩ ⟨v₁, k₃⟩, hd'_lt _ _⟩
        (hd'_tri_two_same v₁ v₂ h12 k₃ k₁ hk k₂)
    · simp only [d', dif_neg h12, dif_neg h23, dif_neg (Ne.symm h13)]
      exact htri v₁.1 v₁.2 v₂.1 v₂.2 v₃.1 v₃.2
        (fun e => h12 (Subtype.ext e))
        (fun e => h23 (Subtype.ext e))
        (fun e => h13 (Subtype.ext e))
  have hle := bound_of_d_config d' hd'_lt hd'_opp hd'_tri
    (fun a hTB hNZ hWAR hWAL => tb_bound_n4 a hTB hNZ hWAR hWAL)
  rw [hcardM] at hle
  exact hle
