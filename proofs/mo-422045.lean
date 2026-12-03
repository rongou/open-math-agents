import OMAStatements.S_mo_422045
import Mathlib
open OMA.S_mo_422045
private def mid {S i j s} (l r : Ctx) (p : Net S i j s) : Net S (l ++ i ++ r) (l ++ j ++ r) s := by
 simpa using Net.par (Net.par (Net.wires l) p) (Net.wires r)
theorem OMA.solution : type_of% @OMA.S_mo_422045.main := by
 intro S i o p
 induction p with
 | ax f => exact ⟨Net.base f⟩
 | left g l a b p ih =>
   obtain ⟨P⟩ := ih
   exact ⟨Net.seq (mid g l (Net.split a b)) P⟩
 | right l r m n a b p q ih jh =>
   obtain ⟨P⟩ := ih
   obtain ⟨Q⟩ := jh
   have u := mid (S := S) l ([b] ++ n) (Net.swap ([a] ++ r) m)
   have v := mid (S := S) (l ++ m ++ [a]) n (Net.swap r [b])
   have w := mid (S := S) (l ++ m) (r ++ n) (Net.join a b)
   simp only [List.append_assoc, List.cons_append, List.nil_append] at u v w
   have h := Net.par P Q
   simp only [List.append_assoc, List.cons_append, List.nil_append] at h
   have k := Net.seq (Net.seq (Net.seq h u) v) w
   exact ⟨by simpa [events, List.append_assoc] using k⟩
