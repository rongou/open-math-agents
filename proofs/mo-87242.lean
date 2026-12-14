import OMAStatements.S_mo_87242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87242.main := by
  intro R S _ _ _ p _ hp hn hloc
  let M := p.primeCompl.map (algebraMap R S)
  let T := Localization M
  let f := algebraMap S T
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M T x).mp hx
    obtain ⟨r, hr, e⟩ := s.property
    let I : Ideal R := (Submodule.span S {x}).annihilator.comap (algebraMap R S)
    by_contra hx'
    have hI : I ≠ ⊤ := by
      intro h
      have hh : (1:R) ∈ I := h.symm ▸ Submodule.mem_top
      change algebraMap R S 1 ∈ (Submodule.span S {x}).annihilator at hh
      apply hx'
      simpa using (Submodule.mem_annihilator.mp hh x (Submodule.subset_span (Set.mem_singleton x)))
    obtain ⟨q,hq,hIq⟩ := Ideal.exists_le_maximal I hI
    let N := q.primeCompl.map (algebraMap R S)
    let U := Localization N
    let g := algebraMap S U
    haveI := hloc q
    have hgr : g s ≠ 0 := by
      intro hz
      obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff N U s).mp hz
      obtain ⟨b,hb,eb⟩ := v.property
      have hb' : b ∈ p.primeCompl := fun h => hb (hp q hq.isPrime h)
      have hu := IsLocalization.map_units T (⟨_, ⟨b,hb',eb⟩⟩ : M)
      have hw := IsLocalization.map_units T s
      exact (hu.mul hw).ne_zero (by rw [← map_mul, hv, map_zero])
    have hgx : g x = 0 := (mul_eq_zero.mp (show g s * g x = 0 by rw [← map_mul, hs, map_zero])).resolve_left hgr
    obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff N U x).mp hgx
    obtain ⟨b,hb,eb⟩ := v.property
    apply hb
    apply hIq
    change algebraMap R S b ∈ (Submodule.span S {x}).annihilator
    rw [Submodule.mem_annihilator]
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [eb]; simp only [smul_eq_mul] at *; linear_combination c * hv
  obtain ⟨q,hq,-⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  let N := q.primeCompl.map (algebraMap R S)
  let U := Localization N
  haveI := hloc q
  let g := algebraMap S U
  apply Function.Injective.isDomain g
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff N U x).mp hx
  obtain ⟨b,hb,eb⟩ := v.property
  apply hinj
  rw [map_zero]
  apply (IsLocalization.map_eq_zero_iff M T x).mpr
  exact ⟨⟨v, ⟨b, fun h => hb (hp q hq.isPrime h), eb⟩⟩, hv⟩
