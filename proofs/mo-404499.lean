import OMAStatements.S_mo_404499
import Mathlib

namespace OMA.W2651
open OMA.S_mo_404499

theorem g3_t3a {M : Type} [Monoid M] (s1 s2 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) : ∀ z, s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z))))) = s1 * (s2 * (s1 * (s1 * (s2 * (s1 * z))))) := by
  intro z
  calc s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z))))) = s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z))))) := rfl
    _ = s1 * (s2 * (s1 * (s1 * (s2 * (s1 * z))))) := congrArg (fun y => s1 * (s2 * (s1 * y))) ((r12 (z)).symm)
theorem g3_t3b {M : Type} [Monoid M] (s1 s2 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) : ∀ z, s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s1 * z)))))) = s1 * (s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z)))))) := by
  intro z
  calc s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s1 * z)))))) = s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s1 * z)))))) := rfl
    _ = s1 * (s2 * (s1 * (s2 * (s2 * (s1 * (s2 * z)))))) := congrArg (fun y => s1 * (s2 * (s1 * (s2 * y)))) (r12 (z))
    _ = s1 * (s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z)))))) := congrArg (fun y => s1 * y) ((r12 (s2 * (s1 * (s2 * z)))).symm)
theorem g3_t3c {M : Type} [Monoid M] (s1 s2 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) : ∀ z, s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s2 * z)))))) = s2 * (s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z)))))) := by
  intro z
  calc s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s2 * z)))))) = s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s2 * z)))))) := rfl
    _ = s2 * (s1 * (s2 * (s2 * (s1 * (s2 * (s2 * z)))))) := r12 (s2 * (s1 * (s2 * (s2 * z))))
    _ = s2 * (s1 * (s2 * (s1 * (s2 * (s1 * (s2 * z)))))) := congrArg (fun y => s2 * (s1 * (s2 * y))) ((r12 (s2 * z)).symm)
theorem g4_d1 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * z)))))) = s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * z)))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * z)))))) := rfl
    _ = s1 * (s2 * (s3 * (s2 * (s1 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * (s3 * y))) (r12 (s1 * z))
    _ = s1 * (s3 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * y) (r23 (s1 * (s2 * (s1 * z))))
    _ = s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := r13 (s2 * (s3 * (s1 * (s2 * (s1 * z)))))
theorem g4_d2 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * z)))))) = s2 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * z)))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * z)))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * y)))) ((r12 (z)).symm)
    _ = s1 * (s2 * (s1 * (s3 * (s1 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * y)) ((r13 (s1 * (s2 * (s1 * z)))).symm)
    _ = s2 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := r12 (s3 * (s1 * (s2 * (s1 * z))))
theorem g4_d3 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * z)))))) = s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * z)))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * z)))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * y))))) (r13 (z))
    _ = s1 * (s2 * (s1 * (s3 * (s2 * (s3 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * y)) ((r13 (s2 * (s3 * (s1 * z)))).symm)
    _ = s1 * (s2 * (s1 * (s2 * (s3 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * (s2 * (s1 * y))) ((r23 (s1 * z)).symm)
    _ = s1 * (s1 * (s2 * (s1 * (s3 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * y) ((r12 (s3 * (s2 * (s1 * z)))).symm)
    _ = s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z)))))) := congrArg (fun y => s1 * (s1 * (s2 * y))) (r13 (s2 * (s1 * z)))
theorem g4_a4 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z))))))))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * (s2 * (s3 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * y)))))))) ((r13 (s2 * (s3 * z))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * (s3 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * y))))))))) ((r23 (z)).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s3 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * y))))))) ((r12 (s3 * (s2 * z))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * y))))))))) (r13 (s2 * z))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * y))))) ((r13 (s1 * (s2 * (s3 * (s1 * (s2 * z)))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s3 * (s2 * (s3 * (s1 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * y)))))) ((r13 (s2 * (s3 * (s1 * (s2 * z))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s2 * (s1 * (s2 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * y))))))) ((r23 (s1 * (s2 * z))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * y))))))))) ((r12 (z)).symm)
theorem g4_b3 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * z))))))))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z))))))))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * z))))))))))) = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * z))))))))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s3 * (s1 * (s2 * (s3 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s1 * (s2 * y)))))) ((r13 (s1 * (s2 * (s3 * (s1 * z))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s1 * (s3 * (s2 * (s3 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * y))))))) ((r13 (s2 * (s3 * (s1 * z)))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s2 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s1 * y)))))))) ((r23 (s1 * z)).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * (s1 * (s2 * (s3 * (s2 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * y)))) (r12 (s1 * (s2 * (s3 * (s2 * (s1 * z))))))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s1 * (s3 * (s2 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * y)))))) ((r12 (s3 * (s2 * (s1 * z)))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * z))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s1 * (s2 * y)))))))) (r13 (s2 * (s1 * z)))
theorem g4_as1 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * z))) = s2 * (s1 * (s2 * (s3 * z))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * z))) = s1 * (s2 * (s3 * (s1 * z))) := rfl
    _ = s1 * (s2 * (s1 * (s3 * z))) := congrArg (fun y => s1 * (s2 * y)) ((r13 (z)).symm)
    _ = s2 * (s1 * (s2 * (s3 * z))) := r12 (s3 * z)
theorem g4_as2 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s2 * z))) = s3 * (s1 * (s2 * (s3 * z))) := by
  intro z
  calc s1 * (s2 * (s3 * (s2 * z))) = s1 * (s2 * (s3 * (s2 * z))) := rfl
    _ = s1 * (s3 * (s2 * (s3 * z))) := congrArg (fun y => s1 * y) (r23 (z))
    _ = s3 * (s1 * (s2 * (s3 * z))) := r13 (s2 * (s3 * z))
theorem g4_aas1 {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))) = s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * z)))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * y))))) ((r13 (z)).symm)
    _ = s1 * (s2 * (s3 * (s2 * (s1 * (s2 * (s3 * z)))))) := congrArg (fun y => s1 * (s2 * (s3 * y))) (r12 (s3 * z))
    _ = s1 * (s3 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))) := congrArg (fun y => s1 * y) (r23 (s1 * (s2 * (s3 * z))))
    _ = s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))) := r13 (s2 * (s3 * (s1 * (s2 * (s3 * z)))))
theorem g4_hc {M : Type} [Monoid M] (s1 s2 s3 : M) (r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z))) (r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z))) (r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z)) : ∀ z, s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))))))))))))) = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := by
  intro z
  calc s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))))))))))))) = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * z)))))))))))))))) := rfl
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * y))))))))))))))) ((r13 (z)).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s2 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * y))))))))))))) (r12 (s3 * z))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s3 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * y))))))))))) (r23 (s1 * (s2 * (s3 * z))))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * y)))))))))) (r13 (s2 * (s3 * (s1 * (s2 * (s3 * z))))))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * y))))))))) (r13 (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s3 * (s2 * (s3 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * y))))) ((r13 (s2 * (s3 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s2 * (s1 * (s2 * (s3 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s2 * (s1 * y)))))) ((r23 (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s1 * (s3 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * y)))) ((r12 (s3 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))).symm)
    _ = s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z)))))))))))))))) := congrArg (fun y => s1 * (s2 * (s3 * (s1 * (s1 * (s2 * y)))))) (r13 (s2 * (s3 * (s1 * (s1 * (s2 * (s3 * (s1 * (s2 * (s3 * z))))))))))
theorem go_c13 {M : Type} [Monoid M] (a b : M) (ra : ∀ z : M, a * (a * (a * (a * z))) = z) (rb : ∀ z : M, b * (b * (b * z)) = z) (rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z))))) : ∀ z, a * (a * (a * (b * (a * (b * (a * (a * z))))))) = a * (b * (a * (a * (a * (a * (a * (b * z))))))) := by
  intro z
  calc a * (a * (a * (b * (a * (b * (a * (a * z))))))) = a * (a * (a * (b * (a * (b * (a * (a * z))))))) := rfl
    _ = a * (a * (a * (a * (a * (b * (a * (b * z))))))) := congrArg (fun y => a * (a * (a * y))) ((rc (z)).symm)
    _ = a * (b * (a * (b * z))) := ra (a * (b * (a * (b * z))))
    _ = a * (b * (a * (a * (a * (a * (a * (b * z))))))) := congrArg (fun y => a * (b * y)) ((ra (a * (b * z))).symm)
theorem go_br12 {M : Type} [Monoid M] (a b : M) (ra : ∀ z : M, a * (a * (a * (a * z))) = z) (rb : ∀ z : M, b * (b * (b * z)) = z) (rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z))))) : ∀ z, a * (a * (a * (b * (b * (a * (a * (a * (a * (a * (a * (b * z))))))))))) = b * (a * (a * (a * (a * (a * (a * (b * (b * (a * (a * (a * z))))))))))) := by
  intro z
  calc a * (a * (a * (b * (b * (a * (a * (a * (a * (a * (a * (b * z))))))))))) = a * (a * (a * (b * (b * (a * (a * (a * (a * (a * (a * (b * z))))))))))) := rfl
    _ = a * (a * (a * (b * (b * (a * (a * (b * z))))))) := congrArg (fun y => a * (a * (a * (b * (b * y))))) (ra (a * (a * (b * z))))
    _ = a * (a * (a * (b * (b * (a * (a * (b * (a * (a * (a * (a * z))))))))))) := congrArg (fun y => a * (a * (a * (b * (b * (a * (a * (b * y)))))))) ((ra (z)).symm)
    _ = a * (a * (a * (b * (b * (a * (a * (b * (a * (b * (b * (b * (a * (a * (a * z)))))))))))))) := congrArg (fun y => a * (a * (a * (b * (b * (a * (a * (b * (a * y))))))))) ((rb (a * (a * (a * z)))).symm)
    _ = a * (a * (a * (b * (b * (b * (a * (b * (a * (a * (b * (b * (a * (a * (a * z)))))))))))))) := congrArg (fun y => a * (a * (a * (b * (b * y))))) (rc (b * (b * (a * (a * (a * z))))))
    _ = a * (a * (a * (a * (b * (a * (a * (b * (b * (a * (a * (a * z))))))))))) := congrArg (fun y => a * (a * (a * y))) (rb (a * (b * (a * (a * (b * (b * (a * (a * (a * z))))))))))
    _ = b * (a * (a * (b * (b * (a * (a * (a * z))))))) := ra (b * (a * (a * (b * (b * (a * (a * (a * z))))))))
    _ = b * (a * (a * (a * (a * (a * (a * (b * (b * (a * (a * (a * z))))))))))) := congrArg (fun y => b * y) ((ra (a * (a * (b * (b * (a * (a * (a * z)))))))).symm)
theorem go_br23 {M : Type} [Monoid M] (a b : M) (ra : ∀ z : M, a * (a * (a * (a * z))) = z) (rb : ∀ z : M, b * (b * (b * z)) = z) (rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z))))) : ∀ z, b * (a * (a * (a * (a * (b * (a * (a * (b * (a * (a * (a * z))))))))))) = a * (b * (a * (a * (b * (a * (a * (a * (a * (b * (a * (a * z))))))))))) := by
  intro z
  calc b * (a * (a * (a * (a * (b * (a * (a * (b * (a * (a * (a * z))))))))))) = b * (a * (a * (a * (a * (b * (a * (a * (b * (a * (a * (a * z))))))))))) := rfl
    _ = b * (b * (a * (a * (b * (a * (a * (a * z))))))) := congrArg (fun y => b * y) (ra (b * (a * (a * (b * (a * (a * (a * z))))))))
    _ = b * (b * (a * (a * (b * (a * (b * (b * (b * (a * (a * z)))))))))) := congrArg (fun y => b * (b * (a * (a * (b * (a * y)))))) ((rb (a * (a * z))).symm)
    _ = b * (b * (b * (a * (b * (a * (a * (b * (b * (a * (a * z)))))))))) := congrArg (fun y => b * (b * y)) (rc (b * (b * (a * (a * z)))))
    _ = a * (b * (a * (a * (b * (b * (a * (a * z))))))) := rb (a * (b * (a * (a * (b * (b * (a * (a * z))))))))
    _ = a * (b * (a * (a * (b * (a * (a * (a * (a * (b * (a * (a * z))))))))))) := congrArg (fun y => a * (b * (a * (a * (b * y))))) ((ra (b * (a * (a * z)))).symm)
theorem go_rta {M : Type} [Monoid M] (a b : M) (ra : ∀ z : M, a * (a * (a * (a * z))) = z) (rb : ∀ z : M, b * (b * (b * z)) = z) (rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z))))) : ∀ z, a * (a * (a * (b * (b * (a * (a * (a * (a * (b * (a * (a * z))))))))))) = a * z := by
  intro z
  calc a * (a * (a * (b * (b * (a * (a * (a * (a * (b * (a * (a * z))))))))))) = a * (a * (a * (b * (b * (a * (a * (a * (a * (b * (a * (a * z))))))))))) := rfl
    _ = a * (a * (a * (b * (b * (b * (a * (a * z))))))) := congrArg (fun y => a * (a * (a * (b * (b * y))))) (ra (b * (a * (a * z))))
    _ = a * (a * (a * (a * (a * z)))) := congrArg (fun y => a * (a * (a * y))) (rb (a * (a * z)))
    _ = a * z := ra (a * z)
theorem go_rtb {M : Type} [Monoid M] (a b : M) (ra : ∀ z : M, a * (a * (a * (a * z))) = z) (rb : ∀ z : M, b * (b * (b * z)) = z) (rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z))))) : ∀ z, a * (a * (a * (a * (b * z)))) = b * z := by
  intro z
  calc a * (a * (a * (a * (b * z)))) = a * (a * (a * (a * (b * z)))) := rfl
    _ = b * z := ra (b * z)

theorem B3facts {M : Type} [Monoid M] (s1 s2 : M) (h : s1 * s2 * s1 = s2 * s1 * s2) :
    (s1 * s2) ^ 3 = (s1 * s2 * s1) ^ 2 ∧ (s1 * s2) ^ 3 * s1 = s1 * (s1 * s2) ^ 3 ∧
    (s1 * s2) ^ 3 * s2 = s2 * (s1 * s2) ^ 3 := by
  have r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z)) := fun z => by
    simp only [← mul_assoc, h]
  refine ⟨?_, ?_, ?_⟩
  · have := g3_t3a s1 s2 r12 1
    simpa [pow_succ, mul_assoc] using this
  · have := g3_t3b s1 s2 r12 1
    simpa [pow_succ, mul_assoc] using this
  · have := g3_t3c s1 s2 r12 1
    simpa [pow_succ, mul_assoc] using this

theorem B3round {M : Type} [Monoid M] (s1 s2 : M) (h : s1 * s2 * s1 = s2 * s1 * s2)
    (ht : (s1 * s2) ^ 3 = 1) :
    s1 * s2 * (s1 * s2) * (s1 * s2 * s1) = s1 ∧ s1 * s2 * s1 * (s1 * s2) * (s1 * s2) = s2 := by
  obtain ⟨f1, -, -⟩ := B3facts s1 s2 h
  constructor
  · have e : s1 * s2 * (s1 * s2) * (s1 * s2 * s1) = (s1 * s2) ^ 3 * s1 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e, ht, one_mul]
  · have e : s1 * s2 * s1 * (s1 * s2) * (s1 * s2) = (s1 * s2 * s1) ^ 2 * s2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e, ← f1, ht, one_mul]

theorem O3facts {M : Type} [Monoid M] (a b : M) (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) :
    (b * b * a) * (a * b * b) * (b * b * a) = (a * b * b) * (b * b * a) * (a * b * b) ∧
    ((b * b * a) * (a * b * b)) ^ 3 = 1 ∧
    (b * b * a) * (a * b * b) * (b * b * a) = a ∧ (b * b * a) * (a * b * b) = b := by
  have ha0 : a * a = 1 := by rw [← pow_two, ha]
  have hb0 : b * (b * b) = 1 := by rw [← hb]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have ha' : ∀ z : M, a * (a * z) = z := fun z => by rw [← mul_assoc, ha0, one_mul]
  have hb' : ∀ z : M, b * (b * (b * z)) = z := fun z => by
    have := congrArg (· * z) hb
    simpa [pow_succ, mul_assoc] using this
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pow_succ, mul_assoc, ha', hb', ha0, hb0]

theorem B4facts {M : Type} [Monoid M] (s1 s2 s3 : M) (h12 : s1 * s2 * s1 = s2 * s1 * s2)
    (h23 : s2 * s3 * s2 = s3 * s2 * s3) (h13 : s1 * s3 = s3 * s1) :
    (s1 * s2 * s3 * s1 * s2 * s1) * s1 = s3 * (s1 * s2 * s3 * s1 * s2 * s1) ∧
    (s1 * s2 * s3 * s1 * s2 * s1) * s2 = s2 * (s1 * s2 * s3 * s1 * s2 * s1) ∧
    (s1 * s2 * s3 * s1 * s2 * s1) * s3 = s1 * (s1 * s2 * s3 * s1 * s2 * s1) ∧
    (s1 * s2 * s3) ^ 4 = (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) ∧
    (s1 * s2 * s3 * s1) ^ 3 = (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) ∧
    (s1 * s2 * s3) ^ 2 * ((s1 * s2 * s3 * s1) * (s1 * s2 * s3) * (s1 * s2 * s3 * s1)) =
      (s1 * s2 * s3 * s1) * (s1 * s2 * s3) * (s1 * s2 * s3 * s1) * (s1 * s2 * s3) ^ 2 ∧
    (s1 * s2 * s3) * s1 = s2 * (s1 * s2 * s3) ∧
    (s1 * s2 * s3) * s2 = s3 * (s1 * s2 * s3) ∧
    (s1 * s2 * s3) * (s1 * s2 * s3) * s1 = s3 * ((s1 * s2 * s3) * (s1 * s2 * s3)) := by
  have r12 : ∀ z : M, s1 * (s2 * (s1 * z)) = s2 * (s1 * (s2 * z)) := fun z => by
    simp only [← mul_assoc, h12]
  have r23 : ∀ z : M, s2 * (s3 * (s2 * z)) = s3 * (s2 * (s3 * z)) := fun z => by
    simp only [← mul_assoc, h23]
  have r13 : ∀ z : M, s1 * (s3 * z) = s3 * (s1 * z) := fun z => by
    simp only [← mul_assoc, h13]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := g4_d1 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_d2 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_d3 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_a4 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_b3 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_hc s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_as1 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_as2 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this
  · have := g4_aas1 s1 s2 s3 r12 r23 r13 1
    simpa [pow_succ, mul_assoc] using this

theorem Dcomm {M : Type} [Monoid M] (D x y : M) (h1 : D * x = y * D) (h2 : D * y = x * D) :
    D * D * x = x * (D * D) := by
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

theorem B4round {M : Type} [Monoid M] (a s1 s2 s3 : M) (ha4 : a ^ 4 = 1)
    (h1 : a * s1 = s2 * a) (h2 : a * a * s1 = s3 * (a * a)) :
    a * a * a * (a * s1) = s1 ∧ a * s1 * a * a * a = s2 ∧ a * (a * s1) * a * a = s3 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : a * a * a * (a * s1) = a ^ 4 * s1 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e, ha4, one_mul]
  · rw [h1]
    have e : s2 * a * a * a * a = s2 * a ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e, ha4, mul_one]
  · have e : a * (a * s1) * a * a = a * a * s1 * (a * a) := by simp only [mul_assoc]
    rw [e, h2]
    have e2 : s3 * (a * a) * (a * a) = s3 * a ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e2, ha4, mul_one]

theorem O4facts {M : Type} [Monoid M] (a b : M) (ha : a ^ 4 = 1) (hb : b ^ 3 = 1)
    (hc : a ^ 2 * (b * a * b) = b * a * b * a ^ 2) :
    (a * a * a * b) * (b * a * a * a) * (a * a * a * b) =
      (b * a * a * a) * (a * a * a * b) * (b * a * a * a) ∧
    (b * a * a * a) * (a * b * a * a) * (b * a * a * a) =
      (a * b * a * a) * (b * a * a * a) * (a * b * a * a) ∧
    (a * a * a * b) * (a * b * a * a) = (a * b * a * a) * (a * a * a * b) ∧
    (a * a * a * b) * (b * a * a * a) * (a * b * a * a) = a ∧
    (a * a * a * b) * (b * a * a * a) * (a * b * a * a) * (a * a * a * b) = b := by
  have ra : ∀ z : M, a * (a * (a * (a * z))) = z := fun z => by
    have := congrArg (· * z) ha
    simpa [pow_succ, mul_assoc] using this
  have rb : ∀ z : M, b * (b * (b * z)) = z := fun z => by
    have := congrArg (· * z) hb
    simpa [pow_succ, mul_assoc] using this
  have rc : ∀ z : M, a * (a * (b * (a * (b * z)))) = b * (a * (b * (a * (a * z)))) := fun z => by
    have := congrArg (· * z) hc
    simpa [pow_succ, mul_assoc] using this
  have e4 : (a * a * a * b) * (b * a * a * a) * (a * b * a * a) = a := by
    have := go_rta a b ra rb rc 1
    simpa [pow_succ, mul_assoc] using this
  refine ⟨?_, ?_, ?_, e4, ?_⟩
  · have := go_br12 a b ra rb rc 1
    simpa [pow_succ, mul_assoc] using this
  · have := go_br23 a b ra rb rc 1
    simpa [pow_succ, mul_assoc] using this
  · have := go_c13 a b ra rb rc 1
    simpa [pow_succ, mul_assoc] using this
  · rw [e4]
    have := go_rtb a b ra rb rc 1
    simpa [pow_succ, mul_assoc] using this

instance mon (G : GroupData) : Monoid G.Carrier where
  mul := G.mul
  one := G.one
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one

theorem gp (G : GroupData) (x : G.Carrier) (n : Nat) : gPow G x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

theorem gm (G : GroupData) (x y : G.Carrier) : G.mul x y = x * y := rfl

theorem b3ext {G : GroupData} (r r' : B3CentralRep G) (h1 : r.s1 = r'.s1) (h2 : r.s2 = r'.s2) :
    r = r' := by
  rcases r with ⟨⟨x, y, h⟩, t⟩
  rcases r' with ⟨⟨x', y', h'⟩, t'⟩
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem o3ext {G : GroupData} (r r' : Orb3Rep G) (h1 : r.a = r'.a) (h2 : r.b = r'.b) :
    r = r' := by
  rcases r with ⟨x, y, h, t⟩
  rcases r' with ⟨x', y', h', t'⟩
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem b4ext {G : GroupData} (r r' : B4CentralRep G) (h1 : r.s1 = r'.s1) (h2 : r.s2 = r'.s2)
    (h3 : r.s3 = r'.s3) : r = r' := by
  rcases r with ⟨⟨x, y, w, h, hh, hhh⟩, t⟩
  rcases r' with ⟨⟨x', y', w', h', hh', hhh'⟩, t'⟩
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

theorem o4ext {G : GroupData} (r r' : Orb4Rep G) (h1 : r.a = r'.a) (h2 : r.b = r'.b) :
    r = r' := by
  rcases r with ⟨x, y, h, t, u⟩
  rcases r' with ⟨x', y', h', t', u'⟩
  simp only at h1 h2
  subst h1; subst h2; rfl

def toOrb3 (G : GroupData) (r : B3CentralRep G) : Orb3Rep G where
  a := r.s1 * r.s2 * r.s1
  b := r.s1 * r.s2
  ha2 := by
    have ht : (r.s1 * r.s2) ^ 3 = 1 := by rw [← gp]; exact r.twist_one
    rw [gp, ← (B3facts r.s1 r.s2 r.braid12).1]; exact ht
  hb3 := r.twist_one

def ofOrb3 (G : GroupData) (o : Orb3Rep G) : B3CentralRep G where
  s1 := o.b * o.b * o.a
  s2 := o.a * o.b * o.b
  braid12 := (O3facts o.a o.b (by rw [← gp]; exact o.ha2) (by rw [← gp]; exact o.hb3)).1
  twist_one := by
    rw [gp]
    exact (O3facts o.a o.b (by rw [← gp]; exact o.ha2) (by rw [← gp]; exact o.hb3)).2.1

def toOrb4 (G : GroupData) (r : B4CentralRep G) : Orb4Rep G where
  a := r.s1 * r.s2 * r.s3
  b := r.s1 * r.s2 * r.s3 * r.s1
  ha4 := by
    rw [gp, (B4facts r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13).2.2.2.1]; exact r.twist_one
  hb3 := by
    rw [gp, (B4facts r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13).2.2.2.2.1]; exact r.twist_one
  hcomm := by
    rw [gp]
    exact (B4facts r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13).2.2.2.2.2.1

theorem o4h {G : GroupData} (o : Orb4Rep G) :
    o.a ^ 4 = 1 ∧ o.b ^ 3 = 1 ∧ o.a ^ 2 * (o.b * o.a * o.b) = o.b * o.a * o.b * o.a ^ 2 := by
  refine ⟨by rw [← gp]; exact o.ha4, by rw [← gp]; exact o.hb3, ?_⟩
  have := o.hcomm
  rw [gp] at this
  exact this

def ofOrb4 (G : GroupData) (o : Orb4Rep G) : B4CentralRep G where
  s1 := o.a * o.a * o.a * o.b
  s2 := o.b * o.a * o.a * o.a
  s3 := o.a * o.b * o.a * o.a
  braid12 := (O4facts o.a o.b (o4h o).1 (o4h o).2.1 (o4h o).2.2).1
  braid23 := (O4facts o.a o.b (o4h o).1 (o4h o).2.1 (o4h o).2.2).2.1
  comm13 := (O4facts o.a o.b (o4h o).1 (o4h o).2.1 (o4h o).2.2).2.2.1
  twist_one := by
    obtain ⟨k1, k2, k3, k4, -⟩ := O4facts o.a o.b (o4h o).1 (o4h o).2.1 (o4h o).2.2
    have f := (B4facts _ _ _ k1 k2 k3).2.2.2.1
    have g : ((o.a * o.a * o.a * o.b) * (o.b * o.a * o.a * o.a) * (o.a * o.b * o.a * o.a)) ^ 4 = 1 := by
      rw [k4]; exact (o4h o).1
    exact f.symm.trans g

def t01 : Perm4 where
  toFun := ![1, 0, 2, 3]
  invFun := ![1, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

def t12 : Perm4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv := by decide
  right_inv := by decide

def t23 : Perm4 where
  toFun := ![0, 1, 3, 2]
  invFun := ![0, 1, 3, 2]
  left_inv := by decide
  right_inv := by decide

theorem p4ext (p q : Perm4) (h1 : ∀ x, p.toFun x = q.toFun x) (h2 : ∀ x, p.invFun x = q.invFun x) :
    p = q := by
  rcases p with ⟨f, g, a, b⟩
  rcases q with ⟨f', g', a', b'⟩
  have e1 : f = f' := funext h1
  have e2 : g = g' := funext h2
  subst e1; subst e2; rfl

def r4 : B4CentralRep sym4Group where
  s1 := t01
  s2 := t12
  s3 := t23
  braid12 := by apply p4ext <;> decide
  braid23 := by apply p4ext <;> decide
  comm13 := by apply p4ext <;> decide
  twist_one := by apply p4ext <;> decide

theorem part1 (n p : Nat) (hn : 3 ≤ n) (hp : 2 ≤ p) :
      (n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4) ∧
      (n = 3 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∧
      (n = 4 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
      (n = 5 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
      (6 ≤ n → (n * p < 2 * (n + p) ↔ p = 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    constructor <;> intro h <;> nlinarith
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro h6
    constructor
    · intro h
      by_contra hne
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      nlinarith [Nat.zero_le (m * q)]
    · rintro rfl; omega

end OMA.W2651

open OMA.S_mo_404499 OMA.W2651 in
theorem OMA.solution : type_of% @OMA.S_mo_404499.main := by
  refine ⟨part1, ?_, ?_, ⟨r4, ?_, ?_, ?_⟩⟩
  · intro G
    refine ⟨?_, toOrb3 G, ofOrb3 G, ?_, ?_⟩
    · intro r
      simp only [b3FullTwist, gp, gm]
      exact B3facts r.s1 r.s2 r.braid12
    · intro r
      have ht : (r.s1 * r.s2) ^ 3 = 1 := by rw [← gp]; exact r.twist_one
      obtain ⟨e1, e2⟩ := B3round r.s1 r.s2 r.braid12 ht
      exact b3ext _ _ e1 e2
    · intro o
      obtain ⟨-, -, e1, e2⟩ :=
        O3facts o.a o.b (by rw [← gp]; exact o.ha2) (by rw [← gp]; exact o.hb3)
      exact o3ext _ _ e1 e2
  · intro G
    refine ⟨?_, toOrb4 G, ofOrb4 G, ?_, ?_⟩
    · intro r
      obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := B4facts r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
      simp only [b4HalfTwist, b4FullTwist, gp, gm]
      exact ⟨f1, f2, f3, Dcomm _ _ _ f1 f3, Dcomm _ _ _ f2 f2, Dcomm _ _ _ f3 f1, f4, f5, f6⟩
    · intro r
      obtain ⟨-, -, -, f4, -, -, f7, -, f9⟩ :=
        B4facts r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
      have ha4 : (r.s1 * r.s2 * r.s3) ^ 4 = 1 := f4.trans r.twist_one
      obtain ⟨e1, e2, e3⟩ := B4round _ _ _ _ ha4 f7 f9
      exact b4ext _ _ e1 e2 e3
    · intro o
      obtain ⟨-, -, -, e1, e2⟩ := O4facts o.a o.b (o4h o).1 (o4h o).2.1 (o4h o).2.2
      exact o4ext _ _ e1 e2
  · apply p4ext <;> decide
  · intro h
    have := congrArg (fun p => p.toFun 0) h
    revert this
    decide
  · intro h
    have := congrArg (fun p => p.toFun 0) h
    revert this
    decide
