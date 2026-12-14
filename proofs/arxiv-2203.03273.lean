import OMAStatements.S_arxiv_2203_03273
import Mathlib

open OMA.S_arxiv_2203_03273

private lemma cover {G : Type} [Group G] (A B : Subgroup G) (h : ∀ g, g ∈ A ∨ g ∈ B) : A = ⊤ ∨ B = ⊤ := by
  classical
  by_cases ha : ∀ g : G, g ∈ A
  · exact Or.inl (top_unique fun g _ => ha g)
  push_neg at ha
  obtain ⟨a,ha⟩ := ha
  have hab := (h a).resolve_left ha
  right
  apply top_unique
  intro b _
  by_contra hb
  have hba := (h b).resolve_right hb
  rcases h (a*b) with hh|hh
  · exact ha ((A.mul_mem_cancel_right hba).mp hh)
  · exact hb ((B.mul_mem_cancel_left hab).mp hh)

private lemma primary {G : Type} [Group G] [Finite G] (A B : Subgroup G) (h : ∀ g ∈ A, IsPrimePow (orderOf g) → g ∈ B) (n : ℕ) : ∀ g ∈ A, orderOf g = n → g ∈ B := by
  induction n using Nat.recOnPrimePow with
  | zero => intro g _ hg; exact (orderOf_pos g).ne' hg |>.elim
  | one => intro g _ hg; rw [orderOf_eq_one_iff.mp hg]; exact B.one_mem
  | prime_pow_mul a p k hp hd hk ih =>
    intro g hg ho
    have ha : 0 < a := by by_contra h_c; push_neg at h_c; simp_all
    have ht : 0 < p^k := pow_pos hp.pos _
    have o₁ : orderOf (g^(p^k)) = a := by rw [orderOf_pow_of_dvd ht.ne' (ho ▸ dvd_mul_right _ _), ho, Nat.mul_div_cancel_left _ ht]
    have o₂ : orderOf (g^a) = p^k := by rw [orderOf_pow_of_dvd ha.ne' (ho ▸ dvd_mul_left _ _), ho, Nat.mul_comm, Nat.mul_div_cancel_left _ ha]
    have m := ih _ (A.pow_mem hg _) o₁
    have l := h _ (A.pow_mem hg _) ⟨p,k,hp.prime,hk,o₂.symm⟩
    have e := Nat.gcd_eq_gcd_ab (p^k) a
    rw [((hp.coprime_iff_not_dvd.mpr hd).pow_left k).gcd_eq_one] at e
    have z := B.mul_mem (B.zpow_mem m ((p^k).gcdA a)) (B.zpow_mem l ((p^k).gcdB a))
    rw [← zpow_natCast, ← zpow_natCast (a := g) a, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e] at z
    simpa using z

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  classical
  intro G X _ _ _
  refine ⟨cover _ _ (fun g => ?_), ?_, le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono fun g h => h.1)⟩
  · by_cases h : ∃ x : X, g • x = x
    · exact Or.inr (Subgroup.subset_closure h)
    · exact Or.inl (Subgroup.subset_closure (show g ∈ E G X from fun x hx => h ⟨x,hx⟩))
  · rintro g x ⟨f,hf,he⟩
    have hh : f⁻¹*g ∈ F G X := ⟨x, by rw [mul_smul, he, inv_smul_smul]⟩
    simpa using (Subgroup.closure (F G X)).mul_mem hf (Subgroup.subset_closure hh)
  · rintro g ⟨x,hx⟩
    apply primary (MulAction.stabilizer G x) _ _ _ g hx rfl
    intro b hb hp
    apply Subgroup.subset_closure
    exact ⟨⟨x,hb⟩,hp⟩
