import OMAStatements.S_mo_358242
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.BilinearForm.Properties

open OMA.S_mo_358242

namespace OMA.P_mo_358242

lemma eigen_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (a b : K) (v : V) (hv : v ≠ 0)
    (he : T v = b • v)
    (hn : ∃ r : ℕ, ((T - a • (1 : Module.End K V)) ^ r) v = 0) : b = a := by
  have h : (T - a • (1 : Module.End K V)) v = (b - a) • v := by
    simp [he, sub_smul]
  have hp (r : ℕ) : ((T - a • (1 : Module.End K V)) ^ r) v = (b - a)^r • v := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, pow_succ, smul_smul, mul_comm]
  obtain ⟨r, hr⟩ := hn
  rw [hp] at hr
  rcases smul_eq_zero.mp hr with hz | hz
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  · exact (hv hz).elim

lemma F_coord (u : ℕ →₀ ℚ) : vermaF u 1 = u 0 := by
  have h : (Finsupp.lapply 1).comp vermaF = Finsupp.lapply 0 := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    cases k with
    | zero => simp [vermaF]
    | succ k => simp [vermaF, Finsupp.single_eq_of_ne]
  exact congrFun (congrArg DFunLike.coe h) u

end OMA.P_mo_358242

open OMA.P_mo_358242

theorem OMA.solution : type_of% @OMA.S_mo_358242.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K g V _ _ _ _ _ _ _ _ h hs hf Ω
    let T : Module.End K V := Ω.toLinearMap
    have hw : ∀ μ : h → K, ∀ v ∈ weightSpace h V μ, Ω v ∈ weightSpace h V μ := by
      intro μ v hv x
      change ⁅(x : g), Ω v⁆ = μ x • Ω v
      rw [← Ω.map_lie, hv x, map_smul]
    have hlocal : ∀ v : V, ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W := by
      intro v
      have hv : v ∈ ⨆ μ, weightSpace h V μ := by rw [hs]; trivial
      refine Submodule.iSup_induction (weightSpace h V) (motive := fun v => ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W) hv ?_ ?_ ?_
      · intro μ x hx; exact ⟨_, hf μ, hx, hw μ⟩
      · exact ⟨⊥, inferInstance, by simp, by simp⟩
      · intro x y hx hy
        obtain ⟨U, hu, hx, hU⟩ := hx
        obtain ⟨W, hw', hy, hW⟩ := hy
        refine ⟨U ⊔ W, inferInstance, Submodule.add_mem_sup hx hy, ?_⟩
        intro z hz
        obtain ⟨u, hu', w, hw'', rfl⟩ := Submodule.mem_sup.mp hz
        rw [map_add]
        exact Submodule.add_mem_sup (hU u hu') (hW w hw'')
    have he (a : K) : (genEigenspaceSubmodule Ω a).toSubmodule = T.maxGenEigenspace a := by
      ext v
      exact (Module.End.mem_maxGenEigenspace T a v).symm
    have hi : iSupIndep (genEigenspaceSubmodule Ω) := by
      apply LieSubmodule.iSupIndep_toSubmodule.mp
      simpa only [he] using T.independent_genEigenspace ⊤
    have ht : (⨆ a, genEigenspaceSubmodule Ω a) = ⊤ := by
      apply LieSubmodule.iSup_toSubmodule_eq_top.mp
      simp only [he]
      apply top_unique
      intro v _
      obtain ⟨W, hW, hv, hstable⟩ := hlocal v
      let S : Module.End K W := T.restrict hstable
      have hmap : (⨆ a, (S.maxGenEigenspace a).map W.subtype) = W := by
        rw [← Submodule.map_iSup, S.iSup_maxGenEigenspace_eq_top, Submodule.map_subtype_top]
      have hle : W ≤ ⨆ a, T.maxGenEigenspace a := by
        rw [← hmap]
        apply iSup_mono
        intro a
        rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict T W ⊤ a hstable]
        exact Submodule.map_comap_le W.subtype (T.maxGenEigenspace a)
      exact hle hv
    refine ⟨hw, hlocal, ⟨hi, ht⟩, ?_⟩
    intro hn hind
    let G := genEigenspaceSubmodule Ω
    have hnG : ∃ a, G a ≠ ⊥ := by
      by_contra! hh
      have hh' : (⨆ a, G a) = ⊥ := by simp [hh]
      have hb : (⊤ : LieSubmodule K g V) = ⊥ := ht.symm.trans hh'
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      apply hv
      have hm : v ∈ (⊤ : LieSubmodule K g V) := by simp
      rwa [hb, LieSubmodule.mem_bot] at hm
    obtain ⟨a, ha⟩ := hnG
    let W := ⨆ (b : K) (_ : b ≠ a), G b
    have hc : IsCompl (G a) W := by
      refine ⟨hi a, ?_⟩
      rw [codisjoint_iff]
      apply le_antisymm le_top
      rw [← ht]
      apply iSup_le
      intro b
      by_cases hb : b = a
      · subst b; exact le_sup_left
      · have hbW : G b ≤ W := le_iSup_of_le b (le_iSup (fun _ : b ≠ a => G b) hb)
        exact hbW.trans le_sup_right
    have hW := (hind _ _ hc).resolve_left ha
    have htop : G a = ⊤ := by
      have hh := hc.sup_eq_top
      rwa [hW, sup_bot_eq] at hh
    refine ⟨a, ?_, ?_⟩
    · intro v
      have hv : v ∈ G a := by rw [htop]; simp
      exact hv
    · intro b hb
      have hbtop : G b = ⊤ := by
        apply top_unique
        intro v _
        exact hb v
      by_contra hne
      have hd := hi.pairwiseDisjoint hne
      change Disjoint (G b) (G a) at hd
      rw [hbtop, htop, disjoint_self] at hd
      exact ha (htop.trans hd)
  · intro K E V _ _ _ _ _ B hB lam mu rho
    have h : B (lam + rho) (lam + rho) - B (mu + rho) (mu + rho) =
        2 * B (lam + rho) (lam - mu) - B (lam - mu) (lam - mu) := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right]
      have h₁ : B mu lam = B lam mu := hB.eq mu lam
      have h₂ : B rho lam = B lam rho := hB.eq rho lam
      have h₃ : B rho mu = B mu rho := hB.eq rho mu
      rw [h₁, h₂, h₃]
      ring
    have he : B (lam + rho) (lam + rho) = B (mu + rho) (mu + rho) ↔
        2 * B (lam + rho) (lam - mu) = B (lam - mu) (lam - mu) := by
      rw [← sub_eq_zero, h, sub_eq_zero]
    refine ⟨h, he, ?_⟩
    intro T a v₁ v₂ hn hv₁ hv₂ h₁ h₂
    apply he.mp
    exact sub_left_inj.mp ((eigen_eq T a _ v₁ hv₁ h₁ (hn v₁)).trans
      (eigen_eq T a _ v₂ hv₂ h₂ (hn v₂)).symm)
  · dsimp only
    have hf (u : ℕ →₀ ℚ) : ⁅sl2F, u⁆ = vermaF u := by
      change sl2Act sl2F u = _
      simp [sl2Act, sl2F]
    have hp : Finsupp.single 1 (1 : ℚ) ∈ vermaProperSub := by
      change Finsupp.single 1 (1 : ℚ) 0 = 0
      simp
    have hq : Finsupp.single 0 (1 : ℚ) ∉ vermaProperSub := by
      change Finsupp.single 0 (1 : ℚ) 0 ≠ 0
      simp
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (change sl2Act _ _ = _; simp [sl2Act, sl2E, sl2H, sl2F, vermaE, vermaH, vermaF])
      | skip
    · intro h
      rw [h, LieSubmodule.mem_bot] at hp
      simpa using hp
    · intro h
      apply hq
      rw [h]
      simp
    · rintro ⟨W, hW⟩
      have hm : Finsupp.single 0 (1 : ℚ) ∈ vermaProperSub ⊔ W := by rw [hW.sup_eq_top]; simp
      obtain ⟨u, hu, w, hw, he⟩ := (LieSubmodule.mem_sup _ _ _).mp hm
      have hu0 : u 0 = 0 := hu
      have hw0 : w 0 = 1 := by
        simpa [hu0] using congrArg (fun x : ℕ →₀ ℚ => x 0) he
      have hwF : ⁅sl2F, w⁆ ∈ W := W.lie_mem hw
      have hpF : ⁅sl2F, w⁆ ∈ vermaProperSub := by
        rw [hf]
        change vermaF w 0 = 0
        have h : (Finsupp.lapply 0).comp vermaF = 0 := by
          apply Finsupp.lhom_ext'
          intro k
          apply LinearMap.ext_ring
          simp [vermaF, Finsupp.single_eq_of_ne]
        exact congrFun (congrArg DFunLike.coe h) w
      have hz : ⁅sl2F, w⁆ = 0 := by
        have hh : ⁅sl2F, w⁆ ∈ vermaProperSub ⊓ W := ⟨hpF, hwF⟩
        rwa [hW.inf_eq_bot, LieSubmodule.mem_bot] at hh
      rw [hf] at hz
      have := F_coord w
      simp [hz, hw0] at this
    · let C : Module.End ℚ (ℕ →₀ ℚ) := (1/2 : ℚ) • (vermaH.comp vermaH) + vermaH + (2 : ℚ) • (vermaF.comp vermaE)
      have hc : C = 0 := by
        apply Finsupp.lhom_ext'
        intro k
        apply LinearMap.ext_ring
        cases k with
        | zero => simp [C, vermaH, vermaF, vermaE]
        | succ k =>
          simp only [C, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            Finsupp.lsingle_apply, vermaH, vermaE, vermaF, Finsupp.linearCombination_single,
            one_smul, map_smul, smul_smul, LinearMap.zero_apply]
          rw [← add_smul, ← add_smul]
          convert zero_smul ℚ (Finsupp.single (k + 1) (1 : ℚ)) using 1
          push_cast
          ring
      intro u
      exact congrFun (congrArg DFunLike.coe hc) u
