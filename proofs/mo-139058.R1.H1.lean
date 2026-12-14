import OMAReductions.R_mo_139058_R1

/-! MO 139058, yberman's prime-pair map. First proof of this step: PR #34168.
The Bézout criterion below uses the formulation of the merged reduction R2.
The first image depends only on the gap and the residue. Certify two further
images at once: for every gap dividing 24, every reduced residue reaches a
fixed point or a two-cycle on its first image. Input primality is unnecessary
when the two entries are relatively prime. -/

namespace PrimePair
open OMA.S_mo_139058

private theorem mem_progression {p q s : ℕ} (hpq : p ≤ q) :
    (s : ℤ) ∈ A p q ↔ s * p ≡ 1 [MOD q - p] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_sub hpq]
  push_cast
  constructor
  · rintro ⟨m, n, h, hs⟩
    refine ⟨n, ?_⟩
    rw [hs]
    linear_combination -h
  · rintro ⟨n, hn⟩
    exact ⟨s - n, n, by linear_combination -hn, by ring⟩


private abbrev hits (d r n : ℕ) := n.Prime ∧ n*r ≡ 1 [MOD d]

private def imagePair (d r : ℕ) : ℕ × ℕ :=
  let xs := (List.range 132).filter fun n => decide (hits d r n)
  (xs[0]?.getD 0, xs[1]?.getD 0)

private abbrev valid (d r : ℕ) (x : ℕ × ℕ) :=
  hits d r x.1 ∧ hits d r x.2 ∧ x.1 < x.2 ∧
    ∀ i : Fin x.2, hits d r i → i.val = x.1

private theorem realize {p q r : ℕ} (hpq : p ≤ q) (hr : p ≡ r [MOD q-p])
    {x : ℕ × ℕ} (h : valid (q-p) r x) : f (p,q) = x := by
  have mem (n : ℕ) : n.Prime ∧ (n : ℤ) ∈ A p q ↔ hits (q-p) r n := by
    rw [mem_progression hpq]
    exact and_congr_right fun _ => ⟨(hr.mul_left n).symm.trans, (hr.mul_left n).trans⟩
  obtain ⟨ha,hb,hab,only⟩ := h
  have least : first p q = x.1 := by
    apply IsLeast.csInf_eq
    refine ⟨(mem _).mpr ha, fun i hi => ?_⟩
    by_contra! lt
    exact lt.ne (only ⟨i,by omega⟩ ((mem _).mp hi))
  refine Prod.ext least ?_
  change second p q = x.2
  unfold second
  rw [least]
  apply IsLeast.csInf_eq
  refine ⟨⟨hb.1,((mem _).mpr hb).2,hab⟩, fun i hi => ?_⟩
  by_contra! lt
  exact hi.2.2.ne' (only ⟨i,lt⟩ ((mem _).mp ⟨hi.1,hi.2.1⟩))

set_option maxRecDepth 10000 in
private theorem table : ∀ d : Fin 25, (d.val ∣ 24) → ∀ r : Fin d.val,
    d.val.Coprime r.val →
    let x := imagePair d r
    let y := imagePair (x.2-x.1) x.1
    valid d r x ∧ valid (x.2-x.1) x.1 y ∧ valid (y.2-y.1) y.1 x := by
  decide +kernel

theorem cycle {p q : ℕ} (lt : p < q) (cop : p.Coprime q) (div : q-p ∣ 24) :
    f (p,q) = f (f (f (p,q))) := by
  let d := q-p
  have hd : 0 < d := by dsimp [d]; omega
  have hc : d.Coprime (p%d) := by
    change d.gcd (p%d) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact ((Nat.coprime_sub_self_right lt.le).mpr cop).symm
  obtain ⟨hx,hy,hz⟩ := table ⟨d,by have := Nat.le_of_dvd (by decide : 0 < 24) div; omega⟩
    div ⟨p%d,Nat.mod_lt _ hd⟩ hc
  rw [realize lt.le (Nat.mod_modEq _ _).symm hx,
      realize hx.2.2.1.le Nat.ModEq.rfl hy, realize hy.2.2.1.le Nat.ModEq.rfl hz]

private theorem swap (p q : ℕ) : f (p,q) = f (q,p) := by
  have comm : A p q = A q p := by
    ext s
    constructor <;> rintro ⟨m,n,h,rfl⟩ <;> exact ⟨n,m,by linarith,by ring⟩
  simp only [f, first, second, comm]

end PrimePair

theorem OMA.solution : OMA.R_mo_139058_R1.H1 := by
  intro p q hp hq gap
  refine ⟨1,3,by decide,?_⟩
  change OMA.S_mo_139058.f (p,q) = OMA.S_mo_139058.f (OMA.S_mo_139058.f (OMA.S_mo_139058.f (p,q)))
  have cop := (Nat.coprime_primes hp hq).mpr (show p ≠ q by omega)
  rcases lt_or_gt_of_ne (show p ≠ q by omega) with lt | lt
  · apply PrimePair.cycle lt cop
    have h : q-p = 1 ∨ q-p = 2 ∨ q-p = 4 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  · rw [PrimePair.swap p q]
    apply PrimePair.cycle lt cop.symm
    have h : p-q = 1 ∨ p-q = 2 ∨ p-q = 4 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
