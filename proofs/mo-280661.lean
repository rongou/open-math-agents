import OMAStatements.S_mo_280661
import Mathlib

open OMA.S_mo_280661

namespace OMA.P_mo_280661

lemma signcases (n : Int) : koszulSign n = 1 ∨ koszulSign n = -1 := by
  unfold koszulSign
  split <;> simp

lemma sign_sq (n : Int) : koszulSign n * koszulSign n = 1 := by
  rcases signcases n with h | h <;> simp [h]

lemma sign_add (a b : Int) : koszulSign (a+b) = koszulSign a * koszulSign b := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold koszulSign
  rw [Int.add_emod]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [ha,hb]

lemma sign_next (a : Int) : koszulSign (a+1) = -koszulSign a := by
  rw [sign_add]
  change koszulSign a * (-1) = _
  ring

lemma sign_skew (a b : Int) :
    koszulSign a * (-koszulSign ((a+1)*(b+1))) =
      koszulSign (a*b) * koszulSign b := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold koszulSign
  rw [Int.mul_emod (a+1), Int.mul_emod a b, Int.add_emod a, Int.add_emod b]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [ha,hb]

lemma smul_inj (G : GradedMod) (s : Int) (hs : s*s = 1) (u v : G.M) :
    G.smul s u = G.smul s v ↔ u = v := by
  constructor
  · intro h
    have hh := congrArg (G.smul s) h
    simpa only [G.smul_assoc, hs, G.one_smul] using hh
  · intro h
    rw [h]

lemma algebra_part (G : GradedMod) (op : GradedOp G) :
      (IsShiftedSkew op ↔ IsDecalageSym op) ∧
      (IsShiftedJacobi op ↔ IsDecalageJacobi op) ∧
      (IsShiftedLeibniz op ↔ IsDecalageLeibniz op) ∧
      (IsShiftedSkew op → ∀ x y : G.M, G.deg x = 0 → G.deg y = 0 → op.br x y = op.br y x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsShiftedSkew IsDecalageSym
    simp only [decalageBracket]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    rw [← smul_inj G (koszulSign (G.deg x)) (sign_sq _) , G.smul_assoc, G.smul_assoc, sign_skew]
  · unfold IsShiftedJacobi IsDecalageJacobi
    apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    apply forall_congr'
    intro z
    simp only [decalageBracket, op.br_smul_right, op.br_smul_left, G.deg_smul, op.deg_br, G.smul_assoc]
    rw [← smul_inj G (koszulSign (G.deg x) * koszulSign (G.deg y)) (by
      calc
        _ = (koszulSign (G.deg x) * koszulSign (G.deg x)) *
            (koszulSign (G.deg y) * koszulSign (G.deg y)) := by ring
        _ = 1 := by rw [sign_sq, sign_sq]; norm_num)]
    rw [G.smul_add, G.smul_assoc]
    have h1 : koszulSign (G.deg x + 1) * (koszulSign (G.deg x + G.deg y + 1) * koszulSign (G.deg x)) =
      koszulSign (G.deg x) * koszulSign (G.deg y) := by
      rw [sign_next, sign_next, sign_add]
      rcases signcases (G.deg x) with h|h <;> simp [h]
    rw [h1]
    congr 3 <;> ring
  · unfold IsShiftedLeibniz IsDecalageLeibniz
    apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    simp only [decalageBracket, op.d_smul, ← G.neg_one_smul, G.smul_assoc, op.deg_d, sign_sq]
    rw [← smul_inj G (koszulSign (G.deg x+1)) (sign_sq _), G.smul_add, G.smul_assoc, sign_sq, G.one_smul]
    rw [sign_next]
    congr 2 <;> ring
  · intro h x y hx hy
    simpa [hx,hy,koszulSign,G.one_smul] using h x y

lemma split_diff (d : Int) (f : LaurentPoly) (hf : IsLaurent f)
    (hgap : ∀ k : Int, d < k → k < 0 → f k = 0) :
    ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 d p₁ ∧ cechDiff p₀ p₁ = f := by
  obtain ⟨N,hN⟩ := hf
  refine ⟨fun k => if 0 ≤ k then -f k else 0, fun k => if k < 0 then f k else 0,
    ⟨⟨N,?_⟩,?_⟩, ⟨⟨N,?_⟩,?_⟩, ?_⟩
  · intro k hk
    simp [hN k hk]
  · intro k hk
    simp [show ¬ 0 ≤ k by omega]
  · intro k hk
    simp [hN k hk]
  · intro k hk
    by_cases hh : k < 0
    · simp [hh,hgap k hk hh]
    · simp [hh]
  · funext k
    unfold cechDiff
    by_cases hk : k < 0
    · simp [hk, show ¬ 0 ≤ k by omega]
    · simp [hk, show 0 ≤ k by omega]

lemma sum_zero (n : Nat) (f : Int → Int) (h : ∀ i : Int, 0 ≤ i → i < (n : Int) → f i = 0) :
    intSum 0 n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intSum, ih (fun i hi hi' => h i hi (by omega))]
    simp [h (n : Int) (by omega) (by omega)]

lemma bracket_part (p q : Cech0P1) :
    IsLaurent (cechBracketP1 p q) ∧ cechBracketP1 p q = cechBracketP1 q p := by
  obtain ⟨P,hP⟩ := p.p1_supp.1
  obtain ⟨Q,hQ⟩ := q.p1_supp.1
  refine ⟨⟨P+Q+p.deg0+q.deg0+2, ?_⟩, ?_⟩
  · intro k hk
    unfold cechBracketP1 mul01
    have hp : intSum 0 (p.deg0+1) (fun i => p.p0 i * q.p1 (k+1-i)) = 0 := by
      apply sum_zero
      intro i hi hi'
      rw [hQ _ (by omega), mul_zero]
    have hq : intSum 0 (q.deg0+1) (fun i => q.p0 i * p.p1 (k+1-i)) = 0 := by
      apply sum_zero
      intro i hi hi'
      rw [hP _ (by omega), mul_zero]
    simp [hp,hq]
  · funext k
    unfold cechBracketP1
    rw [add_comm]

end OMA.P_mo_280661

open OMA.P_mo_280661

theorem OMA.solution : type_of% @OMA.S_mo_280661.main := by
  refine ⟨algebra_part, ?_, ?_, ?_, ?_, bracket_part, ?_⟩
  · intro p q
    constructor
    · rintro ⟨hp,hq,h⟩
      have he : p = q := by
        funext k
        have hh := congrFun h k
        change q k - p k = 0 at hh
        omega
      refine ⟨he, fun k hk => ?_⟩
      rcases hk with hk|hk
      · exact hp.2 k hk
      · rw [he]
        exact hq.2 k hk
    · rintro ⟨rfl,h⟩
      have hf : IsLaurent p := ⟨2, fun k hk => h k (by omega)⟩
      exact ⟨⟨hf,fun k hk => h k (Or.inl hk)⟩,⟨hf,fun k hk => h k (Or.inr hk)⟩,by funext k; simp [cechDiff]⟩
  · intro f hf
    exact split_diff 2 f hf (by intro k h₁ h₂; omega)
  · intro f hf
    constructor
    · rintro ⟨p,q,hp,hq,h⟩
      have hh := congrFun h (-1)
      change q (-1) - p (-1) = f (-1) at hh
      rw [hp.2 _ (by omega),hq.2 _ (by omega)] at hh
      omega
    · intro h
      apply split_diff (-2) f hf
      intro k h₁ h₂
      have hk : k = -1 := by omega
      simpa [hk] using h
  · refine ⟨⟨1,fun k hk => ?_⟩,?_⟩
    · have hn : k ≠ -1 := by omega
      simp [atiyahP1,hn]
    · rintro ⟨p,q,hp,hq,h⟩
      have hh := congrFun h (-1)
      change q (-1) - p (-1) = atiyahP1 (-1) at hh
      rw [hp.2 _ (by omega),hq.2 _ (by omega)] at hh
      norm_num [atiyahP1] at hh
  · refine ⟨?_, ?_, split_diff 2 _ (bracket_part cartanP1 cartanP1).1 (by omega)⟩
    · funext k
      simp [cechDiff,cartanP1]
    · decide
