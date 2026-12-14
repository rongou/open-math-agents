import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R2.H2.lean

private lemma progression_card
    (a d k : ℕ) (hd : 0 < d) :
    ENat.card {x : ℕ | ∃ i : ℕ, i < k ∧ x = a + i * d} = k := by
  let f : ℕ → ℕ := fun i ↦ a + i * d
  have hf : Function.Injective f := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    dsimp [f]
    nlinarith
  have F5 : {x : ℕ | ∃ i : ℕ, i < k ∧ x = a + i * d} =
      f '' {i : ℕ | i < k} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [F5]
  simp only [ENat.card_coe_set_eq, hf.encard_image, Set.Nat.encard_range]
private lemma progression_isAP
    (a d k : ℕ) (hd : 0 < d) :
    Set.IsAPOfLength
      {x : ℕ | ∃ i : ℕ, i < k ∧ x = a + i * d} (k : ℕ∞) := by
  refine ⟨a, d, progression_card a d k hd, ?_⟩
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by exact_mod_cast hi, by simp⟩
private lemma progression_not_free {A : Set ℕ} {k a d : ℕ}
    (hk : 1 < k) (hd : 0 < d)
    (jO : ∀ i < k, a + i * d ∈ A) :
    ¬A.IsAPOfLengthFree k := by
  intro BJ
  let t : Set ℕ := {x | ∃ i : ℕ, i < k ∧ x = a + i * d}
  have ht : t ⊆ A := by
    intro x hx
    rcases hx with ⟨i, hi, rfl⟩
    exact jO i hi
  have Hd : t.IsAPOfLength k := progression_isAP a d k hd
  have hle := BJ t ht Hd
  have F6 : ¬(k : ℕ∞) ≤ 1 := by exact_mod_cast (not_le.mpr hk)
  exact F6 hle

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1.H2 := by
  classical
  intro k N hk B hB hfree
  let m := k - 1
  have hkm : k = m + 1 := by dsimp [m]; omega
  let shear : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    ⟨fun p => (p.1 + m * p.2, p.2), by
      rintro ⟨a,u⟩ ⟨b,v⟩ h
      change (a + m*u,u) = (b + m*v,v) at h
      obtain ⟨he, rfl⟩ := Prod.mk.inj h
      simp_all⟩
  let G := (B.product (Finset.Icc 1 N)).map shear
  refine ⟨G, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨b,y⟩, hby, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hb,hy⟩ := Finset.mem_product.mp hby
    obtain ⟨hb1,hbN⟩ := Finset.mem_Icc.mp (hB hb)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hy⟩
    · change 1 ≤ b + m*y
      omega
    · change b + m*y ≤ k*N
      rw [hkm, Nat.add_mul, one_mul]
      have hmul : m*y ≤ m*N := Nat.mul_le_mul_left m (Finset.mem_Icc.mp hy).2
      omega
  · simp [G, Nat.mul_comm]
  · intro x y d hd hbase harm
    have recover : ∀ u v, (u,v) ∈ G → ∃ b ∈ B, b + m*v = u := by
      intro u v hp
      obtain ⟨⟨b,w⟩, hbw, he⟩ := Finset.mem_map.mp hp
      change (b + m*w,w) = (u,v) at he
      cases he
      exact ⟨b, (Finset.mem_product.mp hbw).1, rfl⟩
    obtain ⟨b,hb,eb⟩ := recover x y hbase
    obtain ⟨a,_,ea⟩ := recover x (y+d) (by simpa using harm 0 (by omega))
    apply progression_not_free (a := a) (d := d) (by omega) hd _ hfree
    intro i hi
    by_cases him : i < m
    · obtain ⟨c,hc,ec⟩ := recover _ _ (harm i him)
      have : a + i*d = c := by omega
      simpa [this] using hc
    · have eim : i = m := by omega
      rw [Nat.mul_add] at ea
      have : a + i*d = b := by rw [eim]; omega
      simpa [this] using hb
