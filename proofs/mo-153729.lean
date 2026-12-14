import OMAStatements.S_mo_153729
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

private lemma finrank_exact_aux.{u, v} (k : Type u) [Field k] :
    ∀ (n : ℕ)
      (V : Fin (n + 1) → Type v)
      [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, FiniteDimensional k (V j)]
      (M : Type v) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      (d : ∀ j : Fin n, V j.succ →ₗ[k] V j.castSucc)
      (ε : V 0 →ₗ[k] M),
      Function.Surjective ε →
      (∀ h0 : n = 0, Function.Injective ε) →
      (∀ (j : Fin n), j.1 + 1 = n → Function.Injective (d j)) →
      (∀ (hpos : 0 < n), LinearMap.ker ε = LinearMap.range (d ⟨0, hpos⟩)) →
      (∀ (j : Fin n) (hj : j.1 + 1 < n),
        LinearMap.ker (d j) = LinearMap.range (d ⟨j.1 + 1, hj⟩)) →
      (Module.finrank k M : ℤ) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * (Module.finrank k (V j) : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ M _ _ _ d ε hsurj hinj0 _ _ _
    have hbij : Function.Bijective ε := ⟨hinj0 rfl, hsurj⟩
    have hdim : Module.finrank k (V 0) = Module.finrank k M :=
      (LinearEquiv.ofBijective ε hbij).finrank_eq
    simp [hdim]
  | succ n ih =>
    intro V _ _ _ M _ _ _ d ε hsurj _ hinj_top hex0 hex
    have hrn := LinearMap.finrank_range_add_finrank_ker ε
    have hrange : LinearMap.range ε = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrn
    let K := LinearMap.ker ε
    have hK_eq : K = LinearMap.range (d 0) := hex0 (Nat.succ_pos n)
    let ε' : V (Fin.succ 0) →ₗ[k] K :=
      { toFun := fun x => ⟨d 0 x, hK_eq.symm ▸ ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (d 0) x y)
        map_smul' := fun c x => Subtype.ext (map_smul (d 0) c x) }
    have hε'_surj : Function.Surjective ε' := by
      rintro ⟨y, hy⟩
      rw [hK_eq] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
    have hε'_ker : LinearMap.ker ε' = LinearMap.ker (d 0) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      exact Subtype.ext_iff
    have hih := ih (fun j : Fin (n + 1) => V j.succ) K
      (fun j : Fin n => d j.succ) ε' hε'_surj
      (fun hn0 => by
        subst hn0
        rw [← LinearMap.ker_eq_bot, hε'_ker, LinearMap.ker_eq_bot]
        exact hinj_top 0 rfl)
      (fun j hj => hinj_top j.succ (by simp [hj]))
      (fun hpos => by
        rw [hε'_ker]
        exact hex 0 (by simp; omega))
      (fun j hj => hex j.succ (by simp; omega))
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    have hsum_neg :
        (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.1 + 1) * (Module.finrank k (V i.succ) : ℤ)) =
          -(∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * (Module.finrank k (V i.succ) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      ring
    rw [hsum_neg, ← hih]
    have hrnZ : (Module.finrank k M : ℤ) + (Module.finrank k K : ℤ) =
        (Module.finrank k (V 0) : ℤ) := by
      exact_mod_cast hrn
    omega

theorem OMA.solution : type_of% @OMA.S_mo_153729.main := by
  constructor
  · intro R _ ι A B C _ _ _ _ _ _ f g
    classical
    refine ⟨?_, ?_, ?_⟩
    · intro hf x y hxy
      ext i
      apply hf
      have hi := congr_arg (fun z : ι →₀ B => z i) hxy
      simpa using hi
    · intro hg z
      let x : ι →₀ B :=
        { support := z.support
          toFun := fun i => if z i = 0 then 0 else (hg (z i)).choose
          mem_support_toFun := fun i => by
            constructor
            · intro hi h0
              rw [if_neg (Finsupp.mem_support_iff.mp hi)] at h0
              have hspec := (hg (z i)).choose_spec
              rw [h0, map_zero] at hspec
              exact Finsupp.mem_support_iff.mp hi hspec.symm
            · intro hne
              by_contra hnot
              rw [Finsupp.notMem_support_iff] at hnot
              exact hne (if_pos hnot) }
      refine ⟨x, ?_⟩
      ext i
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, x, Finsupp.coe_mk]
      split_ifs with h0
      · rw [map_zero, h0]
      · exact (hg (z i)).choose_spec
    · intro hex
      ext b
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hb
        have hmem : ∀ i : ι, b i ∈ LinearMap.range f := by
          intro i
          rw [← hex, LinearMap.mem_ker]
          have hi := congr_arg (fun z : ι →₀ C => z i) hb
          simpa using hi
        let a : ι →₀ A :=
          { support := b.support
            toFun := fun i => if b i = 0 then 0 else (hmem i).choose
            mem_support_toFun := fun i => by
              constructor
              · intro hi h0
                rw [if_neg (Finsupp.mem_support_iff.mp hi)] at h0
                have hspec := (hmem i).choose_spec
                rw [h0, map_zero] at hspec
                exact Finsupp.mem_support_iff.mp hi hspec.symm
              · intro hne
                by_contra hnot
                rw [Finsupp.notMem_support_iff] at hnot
                exact hne (if_pos hnot) }
        refine ⟨a, ?_⟩
        ext i
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, a, Finsupp.coe_mk]
        split_ifs with h0
        · rw [map_zero, h0]
        · exact (hmem i).choose_spec
      · rintro ⟨a, rfl⟩
        ext i
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_zero,
          Pi.zero_apply]
        have hmem : f (a i) ∈ LinearMap.ker g := by
          rw [hex]
          exact ⟨a i, rfl⟩
        exact LinearMap.mem_ker.mp hmem
  · intro k _ n V _ _ _ M _ _ _ d ε hsurj hinj0 hinj_top hex0 hex
    cases n with
    | zero =>
      have hbij : Function.Bijective ε := ⟨hinj0 rfl, hsurj⟩
      have hdim : Module.finrank k (V 0) = Module.finrank k M :=
        (LinearEquiv.ofBijective ε hbij).finrank_eq
      simp [hdim]
    | succ n =>
      have hrn := LinearMap.finrank_range_add_finrank_ker ε
      have hrange : LinearMap.range ε = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top] at hrn
      let K := LinearMap.ker ε
      have hK_eq : K = LinearMap.range (d 0) := hex0 (Nat.succ_pos n)
      let ε' : V (Fin.succ 0) →ₗ[k] K :=
        { toFun := fun x => ⟨d 0 x, hK_eq.symm ▸ ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add (d 0) x y)
          map_smul' := fun c x => Subtype.ext (map_smul (d 0) c x) }
      have hε'_surj : Function.Surjective ε' := by
        rintro ⟨y, hy⟩
        rw [hK_eq] at hy
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, Subtype.ext hx⟩
      have hε'_ker : LinearMap.ker ε' = LinearMap.ker (d 0) := by
        ext x
        rw [LinearMap.mem_ker, LinearMap.mem_ker]
        exact Subtype.ext_iff
      have hih := finrank_exact_aux k n (fun j : Fin (n + 1) => V j.succ) K
        (fun j : Fin n => d j.succ) ε' hε'_surj
        (fun hn0 => by
          subst hn0
          rw [← LinearMap.ker_eq_bot, hε'_ker, LinearMap.ker_eq_bot]
          exact hinj_top 0 rfl)
        (fun j hj => hinj_top j.succ (by simp [hj]))
        (fun hpos => by
          rw [hε'_ker]
          exact hex 0 (by simp; omega))
        (fun j hj => hex j.succ (by simp; omega))
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
      have hsum_neg :
          (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.1 + 1) * (Module.finrank k (V i.succ) : ℤ)) =
            -(∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * (Module.finrank k (V i.succ) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        ring
      rw [hsum_neg, ← hih]
      have hrnZ : (Module.finrank k M : ℤ) + (Module.finrank k K : ℤ) =
          (Module.finrank k (V 0) : ℤ) := by
        exact_mod_cast hrn
      omega
