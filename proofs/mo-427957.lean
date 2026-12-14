import OMAStatements.S_mo_427957
import Mathlib

/-!
# Proof of OMA.S_mo_427957

We construct the Hall translation plane `H(9)` of order 9 over the Dickson right nearfield
`Q = 𝔽₃ × 𝔽₃` (91 points, 91 lines), prove it is a finite `Configuration.ProjectivePlane`,
prove it is non-Desarguesian (`failsDesargues`), and separate its line at infinity `lInf`
from every other line through `(0, 0)` using the first-order Little Desargues property
`LittleDesargues l`.

Specifically:
1. `LittleDesargues l` is preserved by any plane automorphism `(e, f)` (i.e., `LittleDesargues l ↔ LittleDesargues (f l)`).
2. `LittleDesargues H9L.lInf` holds because `H(9)` admits the full group of affine translations
   `(x, y) ↦ (x + dx, y + dy)` fixing `lInf` pointwise and preserving all directions.
3. For every line `l` through the affine point `q₀ = H9P.aff (0, 0) (0, 0)` (there are 10 such
   lines), we exhibit an explicit Little Desargues counterexample verified by `decide`.
   The first counterexample also directly witnesses `failsDesargues`.
4. Hence no automorphism maps `H9P.inf` (which lies on `lInf`) to `q₀` (which lies on no
   Little-Desargues line). Choosing non-collinear `n`-tuples (`n ∈ {1, 2, 3}`) starting with
   `H9P.inf` and `q₀` respectively disproves transitivity for all `1 ≤ n ≤ 3`.
-/

namespace OMA.P_mo_427957

abbrev Q : Type := Fin 3 × Fin 3

private def fmul (a b : Q) : Q :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def frob (a : Q) : Q :=
  (a.1, -a.2)

/-- Right nearfield multiplication of the Hall quasifield of order 9:
`x ∘ m = x * m` if `m` is `0` or a square in `𝔽₉*` (i.e. `m.1 = 0 ∨ m.2 = 0`),
and `x ∘ m = frob(x) * m` otherwise. -/
private def qmul (x m : Q) : Q :=
  if m.1 = 0 ∨ m.2 = 0 then fmul x m else fmul (frob x) m

private lemma qmul_add (x y m : Q) : qmul (x + y) m = qmul x m + qmul y m := by
  decide +revert

private lemma qmul_sub (x y m : Q) : qmul (x - y) m = qmul x m - qmul y m := by
  decide +revert

private lemma qmul_zero_left (m : Q) : qmul (0, 0) m = (0, 0) := by
  decide +revert

private lemma qmul_eq_cancel : ∀ m₁ m₂ x : Q, m₁ ≠ m₂ → qmul x m₁ = qmul x m₂ → x = 0 := by
  decide

private lemma qmul_right_inj : ∀ x m₁ m₂ : Q, x ≠ 0 → qmul x m₁ = qmul x m₂ → m₁ = m₂ := by
  decide

private lemma qmul_sub_bij (m₁ m₂ : Q) (hm : m₁ ≠ m₂) :
    Function.Bijective (fun x : Q => qmul x m₁ - qmul x m₂) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x₁ x₂ h
  have h0 : qmul (x₁ - x₂) m₁ = qmul (x₁ - x₂) m₂ := by
    rw [qmul_sub, qmul_sub]
    have h' : qmul x₁ m₁ - qmul x₁ m₂ = qmul x₂ m₁ - qmul x₂ m₂ := h
    calc qmul x₁ m₁ - qmul x₂ m₁
        = (qmul x₁ m₁ - qmul x₁ m₂) - (qmul x₂ m₁ - qmul x₂ m₂) + (qmul x₁ m₂ - qmul x₂ m₂) := by
          abel
      _ = qmul x₁ m₂ - qmul x₂ m₂ := by rw [h', sub_self, zero_add]
  exact sub_eq_zero.mp (qmul_eq_cancel m₁ m₂ (x₁ - x₂) hm h0)

private lemma qmul_right_bij (x : Q) (hx : x ≠ 0) :
    Function.Bijective (fun m : Q => qmul x m) :=
  (Finite.injective_iff_bijective).mp (fun m₁ m₂ h => qmul_right_inj x m₁ m₂ hx h)

/-- Points of the Hall plane `H(9)`. -/
inductive H9P : Type
  | aff (x y : Q)
  | slope (m : Q)
  | inf
  deriving DecidableEq

/-- Lines of the Hall plane `H(9)`. -/
inductive H9L : Type
  | nv (m b : Q)
  | vert (c : Q)
  | lInf
  deriving DecidableEq

private instance : Finite H9P := by
  refine Finite.of_surjective
    (fun s : (Q × Q) ⊕ Q ⊕ Unit =>
      match s with
      | .inl (x, y) => H9P.aff x y
      | .inr (.inl m) => H9P.slope m
      | .inr (.inr ()) => H9P.inf) ?_
  rintro (⟨x, y⟩ | m | _)
  · exact ⟨.inl (x, y), rfl⟩
  · exact ⟨.inr (.inl m), rfl⟩
  · exact ⟨.inr (.inr ()), rfl⟩

private instance : Finite H9L := by
  refine Finite.of_surjective
    (fun s : (Q × Q) ⊕ Q ⊕ Unit =>
      match s with
      | .inl (m, b) => H9L.nv m b
      | .inr (.inl c) => H9L.vert c
      | .inr (.inr ()) => H9L.lInf) ?_
  rintro (⟨m, b⟩ | c | _)
  · exact ⟨.inl (m, b), rfl⟩
  · exact ⟨.inr (.inl c), rfl⟩
  · exact ⟨.inr (.inr ()), rfl⟩

private def H9Mem : H9P → H9L → Prop
  | .aff x y, .nv m b => y = qmul x m + b
  | .aff x _, .vert c => x = c
  | .slope m, .nv m' _ => m = m'
  | .slope _, .lInf => True
  | .inf, .vert _ => True
  | .inf, .lInf => True
  | _, _ => False

private instance (p : H9P) (l : H9L) : Decidable (H9Mem p l) := by
  cases p <;> cases l <;> dsimp [H9Mem] <;> infer_instance

private instance : Membership H9P H9L := ⟨fun l p => H9Mem p l⟩

private instance (p : H9P) (l : H9L) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (H9Mem p l))

private instance : Configuration.Nondegenerate H9P H9L where
  exists_point l := by
    cases l with
    | nv m b => exact ⟨H9P.inf, by simp [Membership.mem, H9Mem]⟩
    | vert c => exact ⟨H9P.slope (0, 0), by simp [Membership.mem, H9Mem]⟩
    | lInf => exact ⟨H9P.aff (0, 0) (0, 0), by simp [Membership.mem, H9Mem]⟩
  exists_line p := by
    cases p with
    | aff x y => exact ⟨H9L.lInf, by simp [Membership.mem, H9Mem]⟩
    | slope m => exact ⟨H9L.vert (0, 0), by simp [Membership.mem, H9Mem]⟩
    | inf => exact ⟨H9L.nv (0, 0) (0, 0), by simp [Membership.mem, H9Mem]⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h11 h21 h12 h22 := by
    cases l₁ <;> cases l₂ <;> cases p₁ <;> cases p₂ <;>
      simp only [Membership.mem, H9Mem] at h11 h21 h12 h22
    all_goals try exact False.elim h11
    all_goals try exact False.elim h21
    all_goals try exact False.elim h12
    all_goals try exact False.elim h22
    all_goals try (subst_vars; exact Or.inl rfl)
    all_goals try (subst_vars; exact Or.inr rfl)
    · -- nv.nv.aff.aff
      rename_i m₁ b₁ m₂ b₂ x₁ y₁ x₂ y₂
      by_cases hm : m₁ = m₂
      · subst hm
        have hb : b₁ = b₂ := add_left_cancel (h11.symm.trans h12)
        subst hb
        exact Or.inr rfl
      · have hdiff : qmul x₁ m₁ - qmul x₁ m₂ = qmul x₂ m₁ - qmul x₂ m₂ := by
          have h1 : qmul x₁ m₁ - qmul x₁ m₂ = b₂ - b₁ := by
            have : qmul x₁ m₁ + b₁ = qmul x₁ m₂ + b₂ := h11.symm.trans h12
            calc qmul x₁ m₁ - qmul x₁ m₂
                = (qmul x₁ m₁ + b₁) - (qmul x₁ m₂ + b₂) + (b₂ - b₁) := by abel
              _ = b₂ - b₁ := by rw [this, sub_self, zero_add]
          have h2 : qmul x₂ m₁ - qmul x₂ m₂ = b₂ - b₁ := by
            have : qmul x₂ m₁ + b₁ = qmul x₂ m₂ + b₂ := h21.symm.trans h22
            calc qmul x₂ m₁ - qmul x₂ m₂
                = (qmul x₂ m₁ + b₁) - (qmul x₂ m₂ + b₂) + (b₂ - b₁) := by abel
              _ = b₂ - b₁ := by rw [this, sub_self, zero_add]
          exact h1.trans h2.symm
        have hx : x₁ = x₂ := (qmul_sub_bij m₁ m₂ hm).1 hdiff
        subst hx
        have hy : y₁ = y₂ := h11.trans h21.symm
        subst hy
        exact Or.inl rfl
    · -- nv.nv.aff.slope
      rename_i m₁ b₁ m₂ b₂ x y m
      have hm : m₁ = m₂ := h21.symm.trans h22
      subst hm
      have hb : b₁ = b₂ := add_left_cancel (h11.symm.trans h12)
      subst hb
      exact Or.inr rfl
    · -- nv.nv.slope.aff
      rename_i m₁ b₁ m₂ b₂ m x y
      have hm : m₁ = m₂ := h11.symm.trans h12
      subst hm
      have hb : b₁ = b₂ := add_left_cancel (h21.symm.trans h22)
      subst hb
      exact Or.inr rfl

private noncomputable instance : Configuration.HasPoints H9P H9L where
  mkPoint {l₁ l₂} hl :=
    match l₁, l₂ with
    | .nv m₁ b₁, .nv m₂ b₂ =>
      if hm : m₁ = m₂ then H9P.slope m₁
      else
        let x := ((qmul_sub_bij m₁ m₂ hm).2 (b₂ - b₁)).choose
        H9P.aff x (qmul x m₁ + b₁)
    | .nv m b, .vert c => H9P.aff c (qmul c m + b)
    | .nv m _, .lInf => H9P.slope m
    | .vert c, .nv m b => H9P.aff c (qmul c m + b)
    | .vert _, .vert _ => H9P.inf
    | .vert _, .lInf => H9P.inf
    | .lInf, .nv m _ => H9P.slope m
    | .lInf, .vert _ => H9P.inf
    | .lInf, .lInf => H9P.inf
  mkPoint_ax {l₁ l₂} hl := by
    cases l₁ <;> cases l₂ <;> dsimp only [Membership.mem, H9Mem]
    all_goals try exact ⟨rfl, rfl⟩
    all_goals try exact ⟨rfl, trivial⟩
    all_goals try exact ⟨trivial, rfl⟩
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact (hl rfl).elim
    rename_i m₁ b₁ m₂ b₂
    split_ifs with hm
    · exact ⟨rfl, hm⟩
    · set x := ((qmul_sub_bij m₁ m₂ hm).2 (b₂ - b₁)).choose
      have hx : qmul x m₁ - qmul x m₂ = b₂ - b₁ :=
        ((qmul_sub_bij m₁ m₂ hm).2 (b₂ - b₁)).choose_spec
      refine ⟨rfl, ?_⟩
      calc qmul x m₁ + b₁
          = (qmul x m₁ - qmul x m₂) + qmul x m₂ + b₁ := by abel
        _ = (b₂ - b₁) + qmul x m₂ + b₁ := by rw [hx]
        _ = qmul x m₂ + b₂ := by abel

private noncomputable instance : Configuration.HasLines H9P H9L where
  mkLine {p₁ p₂} hp :=
    match p₁, p₂ with
    | .aff x₁ y₁, .aff x₂ y₂ =>
      if hx : x₁ = x₂ then H9L.vert x₁
      else
        let m := ((qmul_right_bij (x₁ - x₂) (sub_ne_zero.mpr hx)).2 (y₁ - y₂)).choose
        H9L.nv m (y₁ - qmul x₁ m)
    | .aff x y, .slope m => H9L.nv m (y - qmul x m)
    | .aff x _, .inf => H9L.vert x
    | .slope m, .aff x y => H9L.nv m (y - qmul x m)
    | .slope _, .slope _ => H9L.lInf
    | .slope _, .inf => H9L.lInf
    | .inf, .aff x _ => H9L.vert x
    | .inf, .slope _ => H9L.lInf
    | .inf, .inf => H9L.lInf
  mkLine_ax {p₁ p₂} hp := by
    cases p₁ <;> cases p₂ <;> dsimp only [Membership.mem, H9Mem]
    all_goals try exact ⟨by abel, rfl⟩
    all_goals try exact ⟨rfl, by abel⟩
    all_goals try exact ⟨rfl, trivial⟩
    all_goals try exact ⟨trivial, rfl⟩
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact (hp rfl).elim
    rename_i x₁ y₁ x₂ y₂
    split_ifs with hx
    · exact ⟨rfl, hx.symm⟩
    · set m := ((qmul_right_bij (x₁ - x₂) (sub_ne_zero.mpr hx)).2 (y₁ - y₂)).choose
      have hm : qmul (x₁ - x₂) m = y₁ - y₂ :=
        ((qmul_right_bij (x₁ - x₂) (sub_ne_zero.mpr hx)).2 (y₁ - y₂)).choose_spec
      refine ⟨by abel, ?_⟩
      rw [qmul_sub] at hm
      calc y₂ = y₁ - (y₁ - y₂) := by abel
        _ = y₁ - (qmul x₁ m - qmul x₂ m) := by rw [hm]
        _ = qmul x₂ m + (y₁ - qmul x₁ m) := by abel

private noncomputable instance : Configuration.ProjectivePlane H9P H9L where
  exists_config :=
    ⟨H9P.aff (0, 0) (0, 0), H9P.inf, H9P.slope (1, 0),
     H9L.nv (0, 0) (0, 0), H9L.lInf, H9L.vert (1, 0),
     by decide⟩

/-! ### Little Desargues property and invariance under automorphisms -/

private def LittleDesargues {P L : Type} [Membership P L] (l : L) : Prop :=
  ∀ (a b : Fin 3 ↪ P) (s t c : Fin 3 ↪ L) (o : P) (d : Fin 3 ↪ P),
    o ∈ l → d 1 ∈ l → d 2 ∈ l → (∀ i, c i ≠ l) →
    (∀ i j, a i ∈ s j ↔ i ≠ j) →
    (∀ i j, b i ∈ t j ↔ i ≠ j) →
    (∀ i, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ o ∈ c i ∧
      a i ∈ c i ∧ b i ∈ c i ∧ s i ≠ t i ∧
      d i ∈ s i ∧ d i ∈ t i) →
    d 0 ∈ l

private lemma littleDesargues_of_iso {P L : Type} [Membership P L]
    (e : Equiv.Perm P) (f : Equiv.Perm L) (hiso : ∀ p l, p ∈ l ↔ e p ∈ f l)
    (l : L) (hld : LittleDesargues l) : LittleDesargues (f l) := by
  intro a b s t c o d ho hd1 hd2 hcl ha hb hc
  have hiso' : ∀ p l', e.symm p ∈ f.symm l' ↔ p ∈ l' := fun p l' => by
    have := hiso (e.symm p) (f.symm l')
    simpa using this
  have hres := hld
    (a.trans e.symm.toEmbedding) (b.trans e.symm.toEmbedding)
    (s.trans f.symm.toEmbedding) (t.trans f.symm.toEmbedding)
    (c.trans f.symm.toEmbedding) (e.symm o) (d.trans e.symm.toEmbedding)
    ((hiso (e.symm o) l).mpr (by simpa using ho))
    (by simpa [Function.Embedding.trans_apply] using (hiso (e.symm (d 1)) l).mpr (by simpa using hd1))
    (by simpa [Function.Embedding.trans_apply] using (hiso (e.symm (d 2)) l).mpr (by simpa using hd2))
    (fun i h => hcl i (by simpa using congrArg f h))
    (fun i j => by simpa [hiso'] using ha i j)
    (fun i j => by simpa [hiso'] using hb i j)
    (fun i => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc i
      exact ⟨fun h => h1 (e.symm.injective h),
             fun h => h2 (e.symm.injective h),
             fun h => h3 (e.symm.injective h),
             (hiso' _ _).mpr h4, (hiso' _ _).mpr h5, (hiso' _ _).mpr h6,
             fun h => h7 (f.symm.injective h),
             (hiso' _ _).mpr h8, (hiso' _ _).mpr h9⟩)
  simpa using (hiso (e.symm (d 0)) l).mp (by simpa using hres)

/-! ### Translations of `H(9)` and `LittleDesargues H9L.lInf` -/

private def transP (dx dy : Q) : H9P → H9P
  | .aff x y => .aff (x + dx) (y + dy)
  | .slope m => .slope m
  | .inf => .inf

private def transL (dx dy : Q) : H9L → H9L
  | .nv m b => .nv m (b + dy - qmul dx m)
  | .vert c => .vert (c + dx)
  | .lInf => .lInf

private lemma trans_mem (dx dy : Q) (p : H9P) (l : H9L) :
    transP dx dy p ∈ transL dx dy l ↔ p ∈ l := by
  cases p <;> cases l <;> simp only [transP, transL, Membership.mem, H9Mem]
  · rename_i x y m b
    rw [qmul_add]
    constructor <;> intro h
    · calc y = y + dy - dy := by abel
        _ = (qmul x m + qmul dx m + (b + dy - qmul dx m)) - dy := by rw [h]
        _ = qmul x m + b := by abel
    · rw [h]; abel
  · exact add_right_cancel_iff

private lemma littleDesargues_lInf : LittleDesargues H9L.lInf := by
  intro a b s t c o d ho hd1 hd2 hcl ha hb hc
  -- Every a_i and b_i is not on lInf (hence affine), since o ∈ c_i, o ∈ lInf, c_i ≠ lInf, a_i ≠ o
  have hnotInf : ∀ p : H9P, ∀ i : Fin 3, p ≠ o → p ∈ c i → p ∉ H9L.lInf := by
    intro p i hpo hpci hpInf
    rcases Configuration.Nondegenerate.eq_or_eq hpci (hc i).2.2.2.1 hpInf ho with h | h
    · exact hpo h
    · exact hcl i h
  have ha_aff : ∀ i : Fin 3, ∃ x y, a i = H9P.aff x y := by
    intro i
    have hni := hnotInf (a i) i (hc i).1.symm (hc i).2.2.2.2.1
    cases h : a i with
    | aff x y => exact ⟨x, y, rfl⟩
    | slope m => rw [h] at hni; exact (hni trivial).elim
    | inf => rw [h] at hni; exact (hni trivial).elim
  have hb_aff : ∀ i : Fin 3, ∃ x y, b i = H9P.aff x y := by
    intro i
    have hni := hnotInf (b i) i (hc i).2.1.symm (hc i).2.2.2.2.2.1
    cases h : b i with
    | aff x y => exact ⟨x, y, rfl⟩
    | slope m => rw [h] at hni; exact (hni trivial).elim
    | inf => rw [h] at hni; exact (hni trivial).elim
  obtain ⟨xa0, ya0, ha0⟩ := ha_aff 0
  obtain ⟨xb0, yb0, hb0⟩ := hb_aff 0
  let dx := xb0 - xa0
  let dy := yb0 - ya0
  have hτ_a0 : transP dx dy (a 0) = b 0 := by
    rw [ha0, hb0]; simp [transP, dx, dy]
  -- τ fixes every point on lInf
  have hτ_inf : ∀ p : H9P, p ∈ H9L.lInf → transP dx dy p = p := by
    intro p hp
    cases p with
    | aff _ _ => exact False.elim hp
    | slope _ => rfl
    | inf => rfl
  -- τ fixes every line through o
  have hτ_dir : ∀ l : H9L, o ∈ l → transL dx dy l = l := by
    cases ho_eq : o with
    | aff _ _ => rw [ho_eq] at ho; exact False.elim ho
    | inf =>
      have hc0_o := (hc 0).2.2.2.1; rw [ho_eq] at hc0_o
      have hc0_a := (hc 0).2.2.2.2.1; rw [ha0] at hc0_a
      have hc0_b := (hc 0).2.2.2.2.2.1; rw [hb0] at hc0_b
      cases hc0_eq : c 0 with
      | nv _ _ => rw [hc0_eq] at hc0_o; exact False.elim hc0_o
      | lInf => exact (hcl 0 hc0_eq).elim
      | vert k =>
        rw [hc0_eq] at hc0_a hc0_b
        have hdx0 : dx = 0 := sub_eq_zero.mpr (hc0_b.trans hc0_a.symm)
        intro l hl
        cases l with
        | nv _ _ => exact False.elim hl
        | vert k' => simp [transL, hdx0]
        | lInf => rfl
    | slope m =>
      have hc0_o := (hc 0).2.2.2.1; rw [ho_eq] at hc0_o
      have hc0_a := (hc 0).2.2.2.2.1; rw [ha0] at hc0_a
      have hc0_b := (hc 0).2.2.2.2.2.1; rw [hb0] at hc0_b
      cases hc0_eq : c 0 with
      | vert _ => rw [hc0_eq] at hc0_o; exact False.elim hc0_o
      | lInf => exact (hcl 0 hc0_eq).elim
      | nv m' b' =>
        rw [hc0_eq] at hc0_o hc0_a hc0_b
        have hm' : m = m' := hc0_o
        subst hm'
        have hdy_eq : dy = qmul dx m := by
          dsimp [dy, dx]
          rw [hc0_b, hc0_a, qmul_sub]
          abel
        intro l hl
        cases l with
        | vert _ => exact False.elim hl
        | lInf => rfl
        | nv m'' b'' =>
          have hm'' : m = m'' := hl
          subst hm''
          simp [transL, hdy_eq]
  -- Helper: τ (s k) = t k for k ∈ {1, 2}
  have hτ_st : ∀ k : Fin 3, k ≠ 0 → d k ∈ H9L.lInf → transL dx dy (s k) = t k := by
    intro k hk hdk
    have ha0_sk : a 0 ∈ s k := (ha 0 k).mpr hk.symm
    have hb0_tk : b 0 ∈ t k := (hb 0 k).mpr hk.symm
    have hb0_τsk : b 0 ∈ transL dx dy (s k) := by
      rw [← hτ_a0]; exact (trans_mem dx dy (a 0) (s k)).mpr ha0_sk
    have hdk_τsk : d k ∈ transL dx dy (s k) := by
      rw [← hτ_inf (d k) hdk]; exact (trans_mem dx dy (d k) (s k)).mpr (hc k).2.2.2.2.2.2.2.1
    have hdk_tk : d k ∈ t k := (hc k).2.2.2.2.2.2.2.2
    have hne_b0_dk : b 0 ≠ d k := fun heq =>
      hnotInf (b 0) 0 (hc 0).2.1.symm (hc 0).2.2.2.2.2.1 (heq ▸ hdk)
    exact (Configuration.Nondegenerate.eq_or_eq hb0_τsk hdk_τsk hb0_tk hdk_tk).resolve_left hne_b0_dk
  have hτ_s2 : transL dx dy (s 2) = t 2 := hτ_st 2 (by decide) hd2
  have hτ_s1 : transL dx dy (s 1) = t 1 := hτ_st 1 (by decide) hd1
  -- Therefore τ (a 1) = b 1 and τ (a 2) = b 2
  have hτ_a1 : transP dx dy (a 1) = b 1 := by
    have h1 : transP dx dy (a 1) ∈ t 2 := by
      rw [← hτ_s2]; exact (trans_mem dx dy (a 1) (s 2)).mpr ((ha 1 2).mpr (by decide))
    have h2 : transP dx dy (a 1) ∈ c 1 := by
      rw [← hτ_dir (c 1) (hc 1).2.2.2.1]
      exact (trans_mem dx dy (a 1) (c 1)).mpr (hc 1).2.2.2.2.1
    have hb1_t2 : b 1 ∈ t 2 := (hb 1 2).mpr (by decide)
    have hb1_c1 : b 1 ∈ c 1 := (hc 1).2.2.2.2.2.1
    have hne : t 2 ≠ c 1 := by
      intro heq
      have hb0_c1 : b 0 ∈ c 1 := heq ▸ (hb 0 2).mpr (by decide)
      rcases Configuration.Nondegenerate.eq_or_eq (hc 0).2.2.2.2.2.1 (hc 0).2.2.2.1
        hb0_c1 (hc 1).2.2.2.1 with h | h
      · exact (hc 0).2.1 h.symm
      · exact (by decide : (0 : Fin 3) ≠ 1) (c.injective h)
    exact (Configuration.Nondegenerate.eq_or_eq h1 hb1_t2 h2 hb1_c1).resolve_right hne
  have hτ_a2 : transP dx dy (a 2) = b 2 := by
    have h1 : transP dx dy (a 2) ∈ t 1 := by
      rw [← hτ_s1]; exact (trans_mem dx dy (a 2) (s 1)).mpr ((ha 2 1).mpr (by decide))
    have h2 : transP dx dy (a 2) ∈ c 2 := by
      rw [← hτ_dir (c 2) (hc 2).2.2.2.1]
      exact (trans_mem dx dy (a 2) (c 2)).mpr (hc 2).2.2.2.2.1
    have hb2_t1 : b 2 ∈ t 1 := (hb 2 1).mpr (by decide)
    have hb2_c2 : b 2 ∈ c 2 := (hc 2).2.2.2.2.2.1
    have hne : t 1 ≠ c 2 := by
      intro heq
      have hb0_c2 : b 0 ∈ c 2 := heq ▸ (hb 0 1).mpr (by decide)
      rcases Configuration.Nondegenerate.eq_or_eq (hc 0).2.2.2.2.2.1 (hc 0).2.2.2.1
        hb0_c2 (hc 2).2.2.2.1 with h | h
      · exact (hc 0).2.1 h.symm
      · exact (by decide : (0 : Fin 3) ≠ 2) (c.injective h)
    exact (Configuration.Nondegenerate.eq_or_eq h1 hb2_t1 h2 hb2_c2).resolve_right hne
  -- Therefore τ (s 0) = t 0!
  have hτ_s0 : transL dx dy (s 0) = t 0 := by
    have hb1_τs0 : b 1 ∈ transL dx dy (s 0) := by
      rw [← hτ_a1]; exact (trans_mem dx dy (a 1) (s 0)).mpr ((ha 1 0).mpr (by decide))
    have hb2_τs0 : b 2 ∈ transL dx dy (s 0) := by
      rw [← hτ_a2]; exact (trans_mem dx dy (a 2) (s 0)).mpr ((ha 2 0).mpr (by decide))
    have hb1_t0 : b 1 ∈ t 0 := (hb 1 0).mpr (by decide)
    have hb2_t0 : b 2 ∈ t 0 := (hb 2 0).mpr (by decide)
    have hne : b 1 ≠ b 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (b.injective h)
    exact (Configuration.Nondegenerate.eq_or_eq hb1_τs0 hb2_τs0 hb1_t0 hb2_t0).resolve_left hne
  -- Finally, s 0 and t 0 = transL dx dy (s 0) are parallel (same point on lInf), so d 0 ∈ lInf!
  have hs0_ne_t0 : s 0 ≠ t 0 := (hc 0).2.2.2.2.2.2.1
  have hd0_s0 : d 0 ∈ s 0 := (hc 0).2.2.2.2.2.2.2.1
  have hd0_t0 : d 0 ∈ t 0 := (hc 0).2.2.2.2.2.2.2.2
  cases hs0 : s 0 with
  | lInf =>
    have ha1_s0 : a 1 ∈ s 0 := (ha 1 0).mpr (by decide)
    rw [hs0] at ha1_s0
    exact (hnotInf (a 1) 1 (hc 1).1.symm (hc 1).2.2.2.2.1 ha1_s0).elim
  | vert k =>
    have ht0 : t 0 = H9L.vert (k + dx) := by rw [← hτ_s0, hs0]; rfl
    have hinf_s0 : H9P.inf ∈ s 0 := by rw [hs0]; trivial
    have hinf_t0 : H9P.inf ∈ t 0 := by rw [ht0]; trivial
    have hd0_eq : d 0 = H9P.inf :=
      (Configuration.Nondegenerate.eq_or_eq hd0_s0 hinf_s0 hd0_t0 hinf_t0).resolve_right hs0_ne_t0
    rw [hd0_eq]; trivial
  | nv m b' =>
    have ht0 : t 0 = H9L.nv m (b' + dy - qmul dx m) := by rw [← hτ_s0, hs0]; rfl
    have hsl_s0 : H9P.slope m ∈ s 0 := by rw [hs0]; rfl
    have hsl_t0 : H9P.slope m ∈ t 0 := by rw [ht0]; rfl
    have hd0_eq : d 0 = H9P.slope m :=
      (Configuration.Nondegenerate.eq_or_eq hd0_s0 hsl_s0 hd0_t0 hsl_t0).resolve_right hs0_ne_t0
    rw [hd0_eq]; trivial

/-! ### Explicit counterexamples on all 10 lines through `H9P.aff (0, 0) (0, 0)` -/

private def ceData (l : H9L) :
    H9P × (Fin 3 → H9P) × (Fin 3 → H9P) × (Fin 3 → H9L) × (Fin 3 → H9L) × (Fin 3 → H9L) × (Fin 3 → H9P) :=
  match l with
  | H9L.nv (0, 0) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1), H9P.aff (1, 1) (1, 1)],
     ![H9P.aff (1, 1) (2, 1), H9P.aff (1, 0) (0, 2), H9P.aff (1, 0) (1, 0)],
     ![H9L.nv (0, 0) (1, 1), H9L.nv (1, 1) (2, 1), H9L.vert (2, 1)],
     ![H9L.vert (1, 0), H9L.nv (2, 1) (2, 2), H9L.nv (1, 2) (2, 0)],
     ![H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0), H9L.nv (1, 0) (0, 0)],
     ![H9P.aff (1, 0) (1, 1), H9P.aff (0, 1) (0, 0), H9P.aff (2, 1) (0, 0)])
  | H9L.nv (0, 1) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (1, 1), H9P.aff (1, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (0, 2) (2, 0), H9P.aff (0, 2) (0, 2)],
     ![H9L.nv (0, 0) (1, 1), H9L.vert (1, 1), H9L.nv (1, 1) (1, 0)],
     ![H9L.vert (0, 2), H9L.nv (0, 2) (1, 2), H9L.nv (2, 0) (2, 2)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 2) (0, 0), H9L.nv (1, 0) (0, 0)],
     ![H9P.aff (0, 2) (1, 1), H9P.aff (1, 1) (2, 1), H9P.aff (2, 0) (0, 2)])
  | H9L.nv (0, 2) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (2, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (0, 2) (1, 0), H9P.aff (1, 1) (1, 1)],
     ![H9L.vert (2, 1), H9L.nv (2, 1) (0, 1), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (2, 2) (0, 1), H9L.nv (2, 0) (2, 2), H9L.nv (1, 0) (1, 1)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (1, 0) (0, 0)],
     ![H9P.aff (2, 1) (0, 0), H9P.aff (0, 2) (2, 0), H9P.aff (2, 0) (0, 1)])
  | H9L.nv (1, 0) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (1, 1) (2, 1), H9P.aff (0, 1) (1, 0)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (1, 1) (0, 1), H9L.nv (2, 1) (0, 2), H9L.nv (0, 2) (1, 2)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (0, 2), H9P.aff (1, 2) (1, 2), H9P.aff (0, 2) (0, 2)])
  | H9L.nv (1, 1) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (2, 2) (1, 2), H9P.aff (1, 2) (2, 2)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (2, 0) (0, 1), H9L.nv (1, 1) (2, 0), H9L.vert (2, 2)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (1, 0), H9P.slope (1, 1), H9P.aff (2, 2) (1, 0)])
  | H9L.nv (1, 2) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (2, 0) (0, 2), H9P.slope (0, 2)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (0, 2) (0, 1), H9L.nv (0, 2) (1, 2), H9L.nv (2, 0) (2, 2)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (1, 2), H9P.aff (0, 1) (2, 2), H9P.aff (1, 0) (1, 2)])
  | H9L.nv (2, 0) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (0, 1) (2, 0), H9P.aff (1, 1) (1, 2)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (2, 2) (0, 2), H9L.nv (0, 1) (2, 1), H9L.nv (1, 2) (0, 1)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (0, 1), H9P.aff (0, 2) (0, 1), H9P.aff (1, 2) (2, 1)])
  | H9L.nv (2, 1) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.slope (0, 1), H9P.aff (2, 0) (0, 1)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (0, 1) (0, 2), H9L.nv (1, 0) (1, 1), H9L.nv (0, 1) (2, 1)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (2, 1), H9P.aff (1, 0) (2, 1), H9P.aff (0, 1) (1, 1)])
  | H9L.nv (2, 2) (0, 0) =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (2, 1) (1, 1)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (1, 2) (1, 1), H9P.aff (2, 2) (2, 1)],
     ![H9L.vert (2, 1), H9L.nv (1, 1) (1, 0), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (1, 0) (0, 2), H9L.vert (2, 2), H9L.nv (2, 2) (1, 0)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (2, 1) (2, 0), H9P.aff (2, 2) (2, 0), H9P.slope (2, 2)])
  | _ =>
    (H9P.aff (0, 0) (0, 0),
     ![H9P.aff (1, 1) (0, 0), H9P.aff (2, 1) (2, 2), H9P.aff (1, 1) (1, 2)],
     ![H9P.aff (2, 2) (0, 0), H9P.aff (1, 0) (0, 1), H9P.aff (2, 2) (2, 1)],
     ![H9L.nv (1, 0) (0, 1), H9L.vert (1, 1), H9L.nv (2, 2) (2, 0)],
     ![H9L.nv (1, 2) (2, 2), H9L.vert (2, 2), H9L.nv (1, 1) (2, 0)],
     ![H9L.nv (0, 0) (0, 0), H9L.nv (0, 1) (0, 0), H9L.nv (0, 2) (0, 0)],
     ![H9P.aff (0, 2) (0, 0), H9P.inf, H9P.aff (0, 0) (2, 0)])

private abbrev isCE (l : H9L) : Prop :=
  let (o, a, b, s, t, c, d) := ceData l
  (∀ i j : Fin 3, a i = a j → i = j) ∧
  (∀ i j : Fin 3, b i = b j → i = j) ∧
  (∀ i j : Fin 3, s i = s j → i = j) ∧
  (∀ i j : Fin 3, t i = t j → i = j) ∧
  (∀ i j : Fin 3, c i = c j → i = j) ∧
  (∀ i j : Fin 3, d i = d j → i = j) ∧
  o ∈ l ∧ d 1 ∈ l ∧ d 2 ∈ l ∧ d 0 ∉ l ∧ (∀ i : Fin 3, c i ≠ l) ∧
  (∀ i j : Fin 3, a i ∈ s j ↔ i ≠ j) ∧
  (∀ i j : Fin 3, b i ∈ t j ↔ i ≠ j) ∧
  (∀ i : Fin 3, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ o ∈ c i ∧
    a i ∈ c i ∧ b i ∈ c i ∧ s i ≠ t i ∧ d i ∈ s i ∧ d i ∈ t i)

private lemma isCE_nv : ∀ m : Q, isCE (H9L.nv m (0, 0)) := by
  decide

private lemma isCE_vert0 : isCE (H9L.vert (0, 0)) := by
  decide

private lemma not_littleDesargues_of_isCE {l : H9L} (h : isCE l) : ¬ LittleDesargues l := by
  intro hld
  rcases h with ⟨haI, hbI, hsI, htI, hcI, hdI, ho, hd1, hd2, hd0, hcl, ha, hb, hc⟩
  exact hd0 (hld
    ⟨(ceData l).2.1, fun _ _ e => haI _ _ e⟩
    ⟨(ceData l).2.2.1, fun _ _ e => hbI _ _ e⟩
    ⟨(ceData l).2.2.2.1, fun _ _ e => hsI _ _ e⟩
    ⟨(ceData l).2.2.2.2.1, fun _ _ e => htI _ _ e⟩
    ⟨(ceData l).2.2.2.2.2.1, fun _ _ e => hcI _ _ e⟩
    (ceData l).1
    ⟨(ceData l).2.2.2.2.2.2, fun _ _ e => hdI _ _ e⟩
    ho hd1 hd2 hcl ha hb hc)

private lemma not_littleDesargues_through_zero (l : H9L)
    (hl : H9P.aff (0, 0) (0, 0) ∈ l) : ¬ LittleDesargues l := by
  cases l with
  | lInf => exact False.elim hl
  | vert c =>
    have hc : (0, 0) = c := hl
    subst hc
    exact not_littleDesargues_of_isCE isCE_vert0
  | nv m b =>
    have hb : (0, 0) = qmul (0, 0) m + b := hl
    rw [qmul_zero_left] at hb
    have hb' : b = (0, 0) := by
      rcases b with ⟨b1, b2⟩
      simp only [Prod.mk_add_mk, zero_add] at hb
      exact hb.symm
    subst hb'
    exact not_littleDesargues_of_isCE (isCE_nv m)

private lemma h9_failsDesargues :
    OMA.S_mo_427957.failsDesargues (fun (p : H9P) (l : H9L) => p ∈ l) := by
  have h := isCE_nv (0, 0)
  rcases h with ⟨haI, hbI, hsI, htI, hcI, hdI, _, hd1, hd2, hd0, _, ha, hb, hc⟩
  refine ⟨⟨_, fun _ _ e => haI _ _ e⟩, ⟨_, fun _ _ e => hbI _ _ e⟩,
    ⟨_, fun _ _ e => hsI _ _ e⟩, ⟨_, fun _ _ e => htI _ _ e⟩,
    ⟨_, fun _ _ e => hcI _ _ e⟩, _, ⟨_, fun _ _ e => hdI _ _ e⟩,
    ha, hb, hc, ?_⟩
  rintro ⟨l, hl⟩
  have h12 : (ceData (H9L.nv (0, 0) (0, 0))).2.2.2.2.2.2 1 ≠
      (ceData (H9L.nv (0, 0) (0, 0))).2.2.2.2.2.2 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (hdI _ _ e)
  have hleq : l = H9L.nv (0, 0) (0, 0) :=
    (Configuration.Nondegenerate.eq_or_eq (hl 1) (hl 2) hd1 hd2).resolve_left h12
  exact hd0 (hleq ▸ hl 0)

/-! ### Non-collinear tuples of sizes 1, 2, 3 -/

private def ptsA : Fin 3 → H9P :=
  ![H9P.inf, H9P.aff (0, 0) (0, 0), H9P.aff (1, 0) (0, 0)]

private def ptsB : Fin 3 → H9P :=
  ![H9P.aff (0, 0) (0, 0), H9P.aff (1, 0) (0, 0), H9P.aff (0, 0) (1, 0)]

private lemma ptsA_inj : Function.Injective ptsA := by decide
private lemma ptsB_inj : Function.Injective ptsB := by decide

private lemma ptsA_no3 :
    ∀ l : H9L, ¬ (ptsA 0 ∈ l ∧ ptsA 1 ∈ l ∧ ptsA 2 ∈ l) := by
  intro l ⟨h0, h1, h2⟩
  cases l with
  | nv _ _ => exact False.elim h0
  | lInf => exact False.elim h1
  | vert c =>
    have hc1 : (0, 0) = c := h1
    have hc2 : (1, 0) = c := h2
    have : ((0, 0) : Q) = (1, 0) := hc1.trans hc2.symm
    exact (by decide : ((0, 0) : Q) ≠ (1, 0)) this

private lemma ptsB_no3 :
    ∀ l : H9L, ¬ (ptsB 0 ∈ l ∧ ptsB 1 ∈ l ∧ ptsB 2 ∈ l) := by
  intro l ⟨h0, h1, h2⟩
  cases l with
  | lInf => exact False.elim h0
  | vert c =>
    have hc0 : (0, 0) = c := h0
    have hc1 : (1, 0) = c := h1
    exact (by decide : ((0, 0) : Q) ≠ (1, 0)) (hc0.trans hc1.symm)
  | nv m b =>
    have hb0 : (0, 0) = qmul (0, 0) m + b := h0
    have hb2 : (1, 0) = qmul (0, 0) m + b := h2
    exact (by decide : ((0, 0) : Q) ≠ (1, 0)) (hb0.trans hb2.symm)

end OMA.P_mo_427957

open OMA.P_mo_427957 in
theorem OMA.solution : type_of% @OMA.S_mo_427957.main := by
  intro n hn1 hn3 htrans
  let embA : Fin n ↪ H9P :=
    ⟨fun i => ptsA ⟨i.1, lt_of_lt_of_le i.2 hn3⟩, fun i j h => by
      have := ptsA_inj h
      exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  let embB : Fin n ↪ H9P :=
    ⟨fun i => ptsB ⟨i.1, lt_of_lt_of_le i.2 hn3⟩, fun i j h => by
      have := ptsB_inj h
      exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  have hno3 : ∀ (pts : Fin 3 → H9P) (h3 : ∀ l : H9L, ¬ (pts 0 ∈ l ∧ pts 1 ∈ l ∧ pts 2 ∈ l))
      (emb : Fin n ↪ H9P) (hemb : ∀ i : Fin n, emb i = pts ⟨i.1, lt_of_lt_of_le i.2 hn3⟩),
      OMA.S_mo_427957.noThreeCollinear (fun (p : H9P) (l : H9L) => p ∈ l) emb := by
    intro pts h3 emb hemb l i j k hij hjk hik hi hj hk
    have hvals : ({i.1, j.1, k.1} : Finset ℕ) = {0, 1, 2} := by
      have hi3 : i.1 < 3 := lt_of_lt_of_le i.2 hn3
      have hj3 : j.1 < 3 := lt_of_lt_of_le j.2 hn3
      have hk3 : k.1 < 3 := lt_of_lt_of_le k.2 hn3
      have hij' : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
      have hjk' : j.1 ≠ k.1 := fun e => hjk (Fin.ext e)
      have hik' : i.1 ≠ k.1 := fun e => hik (Fin.ext e)
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hmem : ∀ r : Fin 3, pts r ∈ l := by
      intro r
      have hr : r.1 ∈ ({i.1, j.1, k.1} : Finset ℕ) := by
        rw [hvals]; fin_cases r <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h
      · have : (⟨i.1, lt_of_lt_of_le i.2 hn3⟩ : Fin 3) = r := Fin.ext h.symm
        rw [← this, ← hemb i]; exact hi
      · have : (⟨j.1, lt_of_lt_of_le j.2 hn3⟩ : Fin 3) = r := Fin.ext h.symm
        rw [← this, ← hemb j]; exact hj
      · have : (⟨k.1, lt_of_lt_of_le k.2 hn3⟩ : Fin 3) = r := Fin.ext h.symm
        rw [← this, ← hemb k]; exact hk
    exact h3 l ⟨hmem 0, hmem 1, hmem 2⟩
  obtain ⟨e, f, hiso, hmap⟩ := htrans H9P H9L h9_failsDesargues embA embB
    (hno3 ptsA ptsA_no3 embA (fun _ => rfl))
    (hno3 ptsB ptsB_no3 embB (fun _ => rfl))
  have h0 : e H9P.inf = H9P.aff (0, 0) (0, 0) := hmap ⟨0, hn1⟩
  have hmem_fl : H9P.aff (0, 0) (0, 0) ∈ f H9L.lInf := by
    rw [← h0]
    exact (hiso H9P.inf H9L.lInf).mp trivial
  exact not_littleDesargues_through_zero (f H9L.lInf) hmem_fl
    (littleDesargues_of_iso e f hiso H9L.lInf littleDesargues_lInf)
