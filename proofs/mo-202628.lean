import OMAStatements.S_mo_202628
open OMA.S_mo_202628
namespace OMA.S_mo_202628
variable {H K L : Type} [Group H] [Group K] [Group L]
theorem C (f : K →* H) (g : L →* K) (x : B H) : res g (res f x) = res (f.comp g) x :=
  DFunLike.congr_fun (show (res g).comp (res f) = _ by ext; rfl) x
theorem J (x : B H) : res (MonoidHom.id H) x = x :=
  DFunLike.congr_fun (show res (MonoidHom.id H) = .id _ by ext; rfl) x
variable (G : Type) [Group G]
def D (n : ℕ) : P G (n+1) →* P G n where
  toFun x i := x i.succ
  map_one' := rfl
  map_mul' _ _ := rfl
theorem F (n : ℕ) (x : B (P G n)) : res (ins G (0 : Fin (n+2))) (res (D G n) x) = x := by
  rw [C, show (D G n).comp (ins G 0) = .id _ by ext; simp [D, ins], J]
theorem S (n : ℕ) (i : Fin (n+1)) (x : B (P G (n+1))) : res (ins G i.succ.castSucc) (res (D G (n+1)) x) = res (D G n) (res (ins G i.castSucc) x) := by
  rw [C, C, show (D G (n+1)).comp (ins G i.succ.castSucc) = (ins G i.castSucc).comp (D G n) by
    ext a j; simp [D, ins]; nth_rw 1 [← Fin.cons_self_tail a]; rw [Fin.insertNth_succ_cons, Fin.cons_succ]; rfl]
end OMA.S_mo_202628

theorem OMA.solution : type_of% @OMA.S_mo_202628.main := by
  intro G _ _
  refine ⟨fun x => ⟨_, by simpa [d] using F G 0 x⟩, fun n x hx => ⟨res (D G (n+1)) x, ?_⟩⟩
  unfold d
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.castSucc_zero, F, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, S, Finset.sum_neg_distrib]
  have h := congrArg (res (D G n)) hx
  simp only [d, map_sum, map_zsmul, map_zero] at h
  rw [h, neg_zero, add_zero]
