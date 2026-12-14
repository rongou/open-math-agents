import OMAStatements.S_mo_368016
import Mathlib
-- Credit: @pankajarm
namespace OMA.X368016

open OMA.S_mo_368016

section
variable {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]

theorem normOp_succ' (s : V →ₗ[E] V) (n : ℕ) : normOp s (n + 1) = normOp s n + s ^ n := rfl

theorem sub_one_mul_normOp (s : V →ₗ[E] V) (n : ℕ) : (s - 1) * normOp s n = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih => rw [normOp_succ', mul_add, ih, pow_succ', sub_mul, one_mul]; abel

theorem normOp_mul_sub_one (s : V →ₗ[E] V) (n : ℕ) : normOp s n * (s - 1) = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih => rw [normOp_succ', add_mul, ih, pow_succ, mul_sub, mul_one]; abel

def auxT (s : V →ₗ[E] V) : ℕ → (V →ₗ[E] V)
  | 0 => 0
  | n + 1 => auxT s n + normOp s n

theorem normOp_sub_nsmul (s : V →ₗ[E] V) (n : ℕ) (v : V) :
    normOp s n v - n • v = (s - 1) (auxT s n v) := by
  induction n with
  | zero => simp [normOp, auxT]
  | succ n ih =>
    have h := congrArg (fun f : V →ₗ[E] V => f v) (sub_one_mul_normOp s n)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at h
    rw [normOp_succ', auxT, LinearMap.add_apply, LinearMap.add_apply, map_add, ← ih,
      LinearMap.sub_apply, Module.End.one_apply] at *
    rw [h, succ_nsmul]; abel

theorem pow_fix (s : V →ₗ[E] V) (n : ℕ) (v : V) (hv : s v = v) : (s ^ n) v = v := by
  induction n with
  | zero => simp
  | succ k ihk => rw [pow_succ, Module.End.mul_apply, hv, ihk]

theorem normOp_fix (s : V →ₗ[E] V) (n : ℕ) (v : V) (hv : s v = v) :
    normOp s n v = n • v := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    have hp : (s ^ n) v = v := pow_fix s n v hv
    rw [normOp_succ', LinearMap.add_apply, ih, hp, succ_nsmul]

theorem mem_ker_sub_one {s : V →ₗ[E] V} {v : V} : v ∈ LinearMap.ker (s - 1) ↔ s v = v := by
  simp [sub_eq_zero]
end

section
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

theorem nsmul_eq_cast (n : ℕ) (v : V) : n • v = (n : E) • v := (Nat.cast_smul_eq_nsmul E n v).symm

theorem ker_le_range_normOp (s : V →ₗ[E] V) (m : ℕ) (hm : (m : E) ≠ 0) :
    LinearMap.ker (s - 1) ≤ LinearMap.range (normOp s m) := by
  intro v hv
  rw [mem_ker_sub_one] at hv
  refine ⟨(m : E)⁻¹ • v, ?_⟩
  rw [map_smul, normOp_fix s m v hv, nsmul_eq_cast (E := E), smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem ker_normOp_le (s : V →ₗ[E] V) (m : ℕ) (hm : (m : E) ≠ 0) :
    LinearMap.ker (normOp s m) ≤ LinearMap.range (s - 1) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have h := normOp_sub_nsmul s m v
  rw [hv, zero_sub, nsmul_eq_cast (E := E)] at h
  refine ⟨-((m : E)⁻¹ • auxT s m v), ?_⟩
  rw [map_neg, map_smul, ← h, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem decomp (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) (hm : (m : E) ≠ 0) (v : V) :
    (m : E)⁻¹ • normOp s m v ∈ LinearMap.ker (s - 1) ∧
      v - (m : E)⁻¹ • normOp s m v ∈ LinearMap.range (s - 1) := by
  constructor
  · rw [LinearMap.mem_ker, map_smul]
    have h := congrArg (fun f : V →ₗ[E] V => f v) (sub_one_mul_normOp s m)
    simp only [Module.End.mul_apply, hs, sub_self, LinearMap.zero_apply] at h
    rw [h, smul_zero]
  · have h := normOp_sub_nsmul s m v
    rw [nsmul_eq_cast (E := E)] at h
    refine ⟨-((m : E)⁻¹ • auxT s m v), ?_⟩
    rw [map_neg, map_smul, ← h, smul_sub, smul_smul, inv_mul_cancel₀ hm, one_smul]
    abel

theorem part1 (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) (hm : (m : E) ≠ 0) :
      IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) ∧
      Function.Bijective (tameH0ToH1 s) ∧
      (∀ (F : V →ₗ[E] V) (q : ℕ),
        s.comp F = F.comp (s ^ q) →
        (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) ∧
        ∀ v ∈ LinearMap.ker (s - 1),
          F v ∈ LinearMap.ker (s - 1) ∧
          (F.comp (normOp s q)) v = (q : E) • F v) := by
  have hdisj : ∀ v, v ∈ LinearMap.ker (s - 1) → v ∈ LinearMap.range (s - 1) → v = 0 := by
    intro v hk hr
    obtain ⟨w, rfl⟩ := hr
    have h1 := congrArg (fun f : V →ₗ[E] V => f w) (normOp_mul_sub_one s m)
    simp only [Module.End.mul_apply, hs, sub_self, LinearMap.zero_apply] at h1
    rw [mem_ker_sub_one] at hk
    rw [normOp_fix s m _ hk, nsmul_eq_cast (E := E)] at h1
    exact (smul_eq_zero.mp h1).resolve_left hm
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]; exact hdisj
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      obtain ⟨h1, h2⟩ := decomp s m hs hm v
      have : v = (m : E)⁻¹ • normOp s m v + (v - (m : E)⁻¹ • normOp s m v) := by abel
      rw [this]; exact Submodule.add_mem_sup h1 h2
  · constructor
    · intro a b hab
      have : (a : V) - b ∈ LinearMap.range (s - 1) := by
        rw [← Submodule.Quotient.eq]; exact hab
      have h := hdisj _ (Submodule.sub_mem _ a.2 b.2) this
      exact Subtype.ext (sub_eq_zero.mp h)
    · intro x
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨h1, h2⟩ := decomp s m hs hm v
      refine ⟨⟨_, h1⟩, ?_⟩
      show Submodule.mkQ _ _ = Submodule.mkQ _ v
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      rw [← neg_mem_iff, neg_sub]; exact h2
  · intro F q hF
    refine ⟨?_, ?_⟩
    · have hF' : s * F = F * s ^ q := hF
      show (s - 1) * F = F * normOp s q * (s - 1)
      rw [mul_assoc, normOp_mul_sub_one, mul_sub, mul_one, ← hF', sub_mul, one_mul]
    · intro v hv
      rw [mem_ker_sub_one] at hv
      have hp : (s ^ q) v = v := pow_fix s q v hv
      refine ⟨?_, ?_⟩
      · rw [mem_ker_sub_one]
        have := congrArg (fun f : V →ₗ[E] V => f v) hF
        simp only [LinearMap.comp_apply] at this
        rw [this, hp]
      · rw [LinearMap.comp_apply, normOp_fix s q v hv, nsmul_eq_cast (E := E), map_smul]

theorem part2 (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) :
      (∀ k : ℕ, (cyclicDiff s m (k + 1)).comp (cyclicDiff s m k) = 0) ∧
      ((m : E) ≠ 0 →
        ∀ k : ℕ, 1 ≤ k →
          LinearMap.ker (cyclicDiff s m k) = LinearMap.range (cyclicDiff s m (k - 1))) := by
  refine ⟨?_, ?_⟩
  · intro k
    unfold cyclicDiff
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h']
      show normOp s m * (s - 1) = 0
      rw [normOp_mul_sub_one, hs, sub_self]
    · have h' : (k + 1) % 2 = 0 := by omega
      have h'' : k % 2 ≠ 0 := by omega
      rw [if_neg h'', if_pos h']
      show (s - 1) * normOp s m = 0
      rw [sub_one_mul_normOp, hs, sub_self]
  · intro hm k hk
    unfold cyclicDiff
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k - 1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h']
      apply le_antisymm (ker_le_range_normOp s m hm)
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, sub_one_mul_normOp, hs, sub_self,
        LinearMap.zero_apply]
    · have h' : (k - 1) % 2 = 0 := by omega
      have h'' : k % 2 ≠ 0 := by omega
      rw [if_neg h'', if_pos h']
      apply le_antisymm (ker_normOp_le s m hm)
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, normOp_mul_sub_one, hs, sub_self,
        LinearMap.zero_apply]

theorem part3 [Nontrivial V] (m : ℕ) (hm : (m : E) = 0) :
      (∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        LinearMap.range (cyclicDiff (1 : V →ₗ[E] V) m (k - 1)) <
          LinearMap.ker (cyclicDiff (1 : V →ₗ[E] V) m k)) := by
  have h0 : ∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
    intro k
    unfold cyclicDiff
    split_ifs
    · exact sub_self _
    · ext v
      rw [normOp_fix (1 : V →ₗ[E] V) m v rfl, nsmul_eq_cast (E := E), hm, zero_smul]
      rfl
  refine ⟨h0, ?_⟩
  intro k _
  rw [h0, h0, LinearMap.range_zero, LinearMap.ker_zero]
  exact bot_lt_top
end

end OMA.X368016

theorem OMA.solution : type_of% @OMA.S_mo_368016.main :=
  ⟨fun s m hs hm => OMA.X368016.part1 s m hs hm,
   fun s m hs => OMA.X368016.part2 s m hs,
   fun m hm => OMA.X368016.part3 m hm⟩
