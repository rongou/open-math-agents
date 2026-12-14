import OMAStatements.S_mo_267977

open OMA.S_mo_267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _ k hk
  have hproper (P : Set H) (hp : PrimeIdeal H P) : P ⊆ OMA.S_mo_267977.nonunits H := by
    intro x hx hu
    have h1 : (1 : H) ∈ P := by
      rw [← hu.mul_val_inv]
      exact hp.2.1 x hx _
    apply hp.1
    apply Set.eq_univ_of_forall
    intro y
    simpa using hp.2.1 1 h1 y
  have hcontains (P : Set H) (hp : PrimeIdeal H P)
      (hs : nonunitsPower H k ⊆ P) : OMA.S_mo_267977.nonunits H ⊆ P := by
    intro x hx
    have hpow : x ^ k ∈ P := by
      apply hs
      exact ⟨fun _ => x, fun _ => hx, by rw [List.ofFn_const, List.prod_replicate]⟩
    have aux (m : ℕ) : x ^ (m + 1) ∈ P → x ∈ P := by
      induction m with
      | zero => simpa
      | succ m ih =>
        intro hm
        rw [pow_succ] at hm
        exact (hp.2.2 _ _ hm).elim ih id
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hm] at hpow
    exact aux m hpow
  unfold mu
  apply csSup_le'
  intro n hn
  by_contra h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨P, hz, hc⟩ := hn
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hi : Fin.castSucc i = 0 := by apply Fin.ext; rfl
  have hij : Fin.castSucc j = Fin.succ i := by apply Fin.ext; rfl
  have hs := (hc i).2
  rw [hi, hz] at hs
  have hmid := hcontains _ (hc i).1 hs.1
  have hlast := hproper _ (hc j).1
  have ht := (hc j).2
  rw [hij] at ht
  exact ht.2 (hlast.trans hmid)
