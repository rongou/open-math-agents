import OMAStatements.S_mo_294657
import Mathlib

-- Problem: mo-294657
-- Upstream: https://mathoverflow.net/questions/294657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_294657

open OMA.S_mo_294657

theorem embedQuotient {H V : Type} [AddCommGroup H] [AddCommGroup V]
    (S : AddSubgroup H) (f : H →+ V) (hf : ∀ h, h ∈ S ↔ f h = 0) :
    ∃ g : H ⧸ S →+ V, Function.Injective g := by
  have heq : S = f.ker := by
    ext h
    exact hf h
  have hle : S ≤ f.ker := heq.le
  exact ⟨QuotientAddGroup.lift S f hle, (QuotientAddGroup.injective_lift_iff S f hle).2 heq⟩

theorem complexTorsionFree {V : Type} [AddCommGroup V] [Module ℂ V]
    (n : ℕ) (hn : 0 < n) (v : V) (hv : n • v = 0) : v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hv
  exact (smul_eq_zero.1 hv).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem embeddedTorsionFree {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℂ V]
    (f : H →+ V) (hf : Function.Injective f) (n : ℕ) (hn : 0 < n) (h : H)
    (hh : n • h = 0) : h = 0 := by
  apply hf
  rw [map_zero]
  apply complexTorsionFree n hn
  rw [← map_nsmul, hh, map_zero]

theorem obstruction {A H : Type} [AddCommGroup A] [AddCommGroup H] (c : A →+ H)
    (hc : ∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range)
    (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V) :
    ¬ Function.Injective φ := by
  rintro hinj
  obtain ⟨h, n, hn, hh, hnot⟩ := hc
  let q := QuotientAddGroup.mk' c.range
  have hz : n • q h = 0 := by rw [← map_nsmul, hh, map_zero]
  have hz' : q h = 0 := embeddedTorsionFree φ hinj n hn (q h) hz
  exact hnot ((QuotientAddGroup.eq_zero_iff h).1 hz')

theorem witness : ∃ h : ℤ × (ℤ ⧸ mulTwoHom.range),
    (2 : ℕ) • h = 0 ∧ h ∉ torsionWitnessMap.range := by
  let q := QuotientAddGroup.mk' mulTwoHom.range
  have h1 : q 1 ≠ 0 := by
    intro he
    have hh : (1 : ℤ) ∈ mulTwoHom.range := (QuotientAddGroup.eq_zero_iff 1).1 he
    obtain ⟨k, hk⟩ := hh
    change 2 * k = 1 at hk
    omega
  refine ⟨(0, q 1), ?_, ?_⟩
  · have h2 : q 2 = 0 := (QuotientAddGroup.eq_zero_iff 2).2 ⟨1, by rfl⟩
    have hq : (2 : ℕ) • q 1 = 0 := by
      rw [← map_nsmul]
      change q 2 = 0
      exact h2
    exact Prod.ext (nsmul_zero _ ) hq
  · rintro ⟨k, hk⟩
    exact h1 (congrArg Prod.snd hk).symm

theorem realHodgeIff {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    (hsym : ∀ p, dim (oppIndex p) = dim p)
    (v : HodgeSpace r dim) (hv : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projDeligne v = 0 := by
  constructor
  · intro h
    funext p
    exact h _ (by exact Nat.ne_of_lt p.isLt)
  · intro h p hp
    have low : ∀ (q : Fin (2 * r + 1)), q.val < r → v q = 0 := by
      intro q hq
      exact congrFun h ⟨q.val, hq⟩
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact low p hlt
    · have hopp : (oppIndex p).val < r := by
        change 2 * r - p.val < r
        have hp' := p.isLt
        omega
      have hz := low (oppIndex p) hopp
      funext j
      have hj := hv p j
      rw [hz] at hj
      have hj' : starRingEnd ℂ (v p j) = 0 := hj.symm
      exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).1 hj'

theorem oneHodge (dim : Fin (2 * 1 + 1) → ℕ)
    (hsym : ∀ p : Fin (2 * 1 + 1), dim (oppIndex p) = dim p)
    (v : HodgeSpace 1 dim) (hv : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projH02r v = 0 := by
  rw [realHodgeIff hsym v hv]
  constructor
  · intro h
    exact congrFun h (0 : Fin 1)
  · intro h
    funext p
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    exact h

theorem higherExample (r : ℕ) (hr : 2 ≤ r) :
    ∃ (dim : Fin (2 * r + 1) → ℕ)
      (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
      (v : HodgeSpace r dim),
      dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 ∧
      IsRealHodgeClass hsym v ∧
      projH02r v = 0 ∧
      ¬ IsHodgeRRClass v ∧
      projDeligne v ≠ 0 := by
  let dim : Fin (2 * r + 1) → ℕ := fun p => if 0 < p.val ∧ p.val < 2 * r then 1 else 0
  have hs : ∀ p, dim (oppIndex p) = dim p := by
    intro p
    have hp := p.isLt
    simp only [dim, oppIndex]
    split_ifs <;> omega
  let v : HodgeSpace r dim := fun _ _ => 1
  have hd : dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 := by simp [dim]
  have hv : IsRealHodgeClass hs v := by
    intro p j
    simp [v]
  have hn : ¬ IsHodgeRRClass v := by
    intro hh
    let p : Fin (2 * r + 1) := ⟨1, by omega⟩
    have hp : p.val ≠ r := by change 1 ≠ r; omega
    have hd' : dim p = 1 := by
      have hh' : 1 < 2 * r := by omega
      simp [dim, p, hh']
    let j : Fin (dim p) := ⟨0, by rw [hd']; decide⟩
    have hcontra : (1 : ℂ) = 0 := congrFun (hh p hp) j
    exact one_ne_zero hcontra
  refine ⟨dim, hs, v, hd, hv, ?_, hn, ?_⟩
  · funext j
    exact Fin.elim0 (Fin.cast hd j)
  · exact mt (realHodgeIff hs v hv).2 hn

theorem deligneMain (r : ℕ) (dim : Fin (2 * r + 1) → ℕ)
    (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
    (H : Type) [AddCommGroup H] (iota : H →+ HodgeSpace r dim)
    (hi : ∀ h : H, IsRealHodgeClass hsym (iota h)) :
    (∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0) ∧
    (∃ φ : (H ⧸ hodgeSubgroup iota) →+
        ((p : Fin r) →
          (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
            (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)),
      Function.Injective φ) := by
  have hker : ∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0 :=
    fun h => realHodgeIff hsym (iota h) (hi h)
  refine ⟨hker, ?_⟩
  let f : H →+ ((p : Fin r) →
          (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
            (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)) :=
    { toFun := fun h => projDeligne (iota h)
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  exact embedQuotient (hodgeSubgroup iota) f hker

end OMA.Aux_mo_294657

theorem OMA.solution : type_of% @OMA.S_mo_294657.main := by
  open OMA.S_mo_294657 OMA.Aux_mo_294657 in
  refine ⟨?_, ⟨?_, witness, ?_⟩, ⟨oneHodge, higherExample⟩, deligneMain⟩
  · intro A H V _ _ _ _ c α he
    obtain ⟨φ, hφ⟩ := embedQuotient c.range α he
    refine ⟨⟨φ, hφ⟩, embeddedTorsionFree φ hφ, ?_⟩
    intro n hn h hh
    apply (he h).2
    apply complexTorsionFree n hn
    rw [← map_nsmul, hh, map_zero]
  · exact fun A H _ _ c => obstruction c
  · apply obstruction torsionWitnessMap
    obtain ⟨h, hh, hn⟩ := witness
    exact ⟨h, 2, by decide, hh, hn⟩
