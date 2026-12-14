import OMAStatements.S_mo_353784
open OMA.S_mo_353784
-- Helper facts: piece (-1) (-1) is zero, piece 0 0 consists of multiples of single 0; the fiber map is z times the coefficient at 0.
lemma N (p : piece (-1) (-1)) : p = 0 := by ext m; by_contra h; linarith [(p.2 m h).1]
lemma Z (p : piece 0 0) : p.1 = .single 0 (p.1 0) := Finsupp.support_subset_singleton.1 fun ⟨⟨a, b⟩, c, d⟩ h => by
  have := p.2 _ (by simpa using h); simp at this ⊢; omega
lemma M (c : ℂ) : Finsupp.single 0 c ∈ piece 0 0 := fun m h => by simp [Finsupp.single_apply_ne_zero.1 h]
lemma F {r} (s : Maps r) x y z : fiber s x y z = (z * s.1.1 0, 0) := by rw [fiber, Z s.1]; simp [value, N]; rfl
theorem OMA.solution : type_of% @OMA.S_mo_353784.main := fun r hr =>
  ⟨⟨⟨⟨(·.1.1 0), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c => (⟨_, M c⟩, 0), fun s => by ext <;> simp [N, ← Z], fun c => by simp⟩,
   fun s => by simp [Function.Injective, F, exists_pair_ne]; exact and_iff_right ⟨1, 1, by simp⟩,
   ⟨(⟨_, M 1⟩, 0), fun x y a b e => by simp_all [F]⟩,
   fun x y h => by simpa [F] using congrArg (·.2 ⟨2, hr⟩) (h (0, 1)).choose_spec⟩
