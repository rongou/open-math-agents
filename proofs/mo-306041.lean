import OMAStatements.S_mo_306041
import Mathlib
open OMA.S_mo_306041
private theorem eva {F : Type*} [Field F] {n} (x : L F) (p q : V F n) : ev x (p+q) = ev x p + ev x q := by simp [ev, add_smul, Finset.sum_add_distrib]
private theorem evs {F : Type*} [Field F] {n} (x : L F) (r : F) (p : V F n) : ev x (r • p) = r • ev x p := by simp [ev, Finset.smul_sum, smul_smul]
theorem OMA.solution : type_of% @OMA.S_mo_306041.main := by
  classical
  intro F _ a b c d _ A B n x y
  constructor
  · rintro ⟨p,q,h,k,e,f⟩ m
    refine ⟨p,q,h,k,?_⟩
    rw [(eq_div_iff h).mp e, (eq_div_iff k).mp f]
    simp
  · intro H
    let S (m : ℕ) : Submodule F (V F n × V F n) := {
      carrier := {z | ∀ j : ℤ, j.natAbs ≤ m → (ev x z.1 - A * ev x z.2).coeff j = 0 ∧ (ev y z.1 - B * ev y z.2).coeff j = 0}
      zero_mem' := by simp [ev]
      add_mem' := by
        intro v w hv hw j hj
        obtain ⟨h1,h2⟩ := hv j hj
        obtain ⟨k1,k2⟩ := hw j hj
        simp only [Prod.fst_add, Prod.snd_add, eva, mul_add, add_sub_add_comm, HahnSeries.coeff_add,h1,h2,k1,k2,add_zero,and_self]
      smul_mem' := by
        intro r v hv j hj
        obtain ⟨h1,h2⟩ := hv j hj
        have aux (aa bb z : L F) : r • aa - z * (r • bb) = r • (aa-z*bb) := by
          simp only [← HahnSeries.single_zero_mul_eq_smul]
          ring
        simp only [Prod.smul_fst, Prod.smul_snd, evs, aux, HahnSeries.coeff_smul,h1,h2,smul_zero,and_self] }
    let chain : ℕ →o (Submodule F (V F n × V F n))ᵒᵈ := ⟨S, fun _ _ h _ hz j hj => hz j (hj.trans h)⟩
    obtain ⟨m,hm⟩ := IsArtinian.monotone_stabilizes chain
    obtain ⟨p,q,h,k,hpq⟩ := H m
    have allj (j : ℤ) : (ev x p - A * ev x q).coeff j = 0 ∧ (ev y p - B * ev y q).coeff j = 0 := by
      have he : S m = S (max m j.natAbs) := hm _ (le_max_left ..)
      have hz : (p,q) ∈ S m := hpq
      rw [he] at hz
      exact hz j (le_max_right ..)
    refine ⟨p,q,h,k,(eq_div_iff h).2 ?_,(eq_div_iff k).2 ?_⟩
    · apply Eq.symm
      apply sub_eq_zero.mp
      exact HahnSeries.ext (funext fun j => (allj j).1)
    · apply Eq.symm
      apply sub_eq_zero.mp
      exact HahnSeries.ext (funext fun j => (allj j).2)
