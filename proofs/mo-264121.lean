import OMAStatements.S_mo_264121
import Mathlib

-- Problem: mo-264121
-- Upstream: https://mathoverflow.net/questions/264121
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H264121
open OMA.S_mo_264121

theorem onz {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial k).exists_pair_ne
  apply hxy
  rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero]

theorem invm {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel₀ ha

theorem canc {k : Type} [Field k] {a : k} (ha : a ≠ 0) (b : k) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, invm ha, one_mul]

theorem mz {k : Type} [Field k] {a b : k} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; rw [← canc ha b, h, mul_zero]

theorem mne {k : Type} [Field k] {a : k} (ha : a ≠ 0) (b : k) : a * b = 0 ↔ b = 0 := by
  constructor
  · intro h; exact (mz h).resolve_left ha
  · intro h; rw [h, mul_zero]

theorem mnz {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; exact hb ((mne ha b).mp h)

theorem invne {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h; apply (onz (k := k)); rw [← mul_inv_cancel₀ ha, h, mul_zero]

theorem negz {k : Type} [Field k] {x : k} (h : -x = 0) : x = 0 := by
  rw [← neg_neg x, h, neg_zero]

theorem invmul {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have h1 : a * b * (a * b)⁻¹ = 1 := mul_inv_cancel₀ (mnz ha hb)
  calc (a * b)⁻¹ = b⁻¹ * (a⁻¹ * (a * (b * (a * b)⁻¹))) := by rw [canc ha, canc hb]
    _ = b⁻¹ * (a⁻¹ * 1) := by rw [← mul_assoc a b, h1]
    _ = a⁻¹ * b⁻¹ := by rw [mul_one, mul_comm]

theorem invinv {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  have := canc (invne ha) a
  rw [invm ha, mul_one] at this
  exact this

theorem inv1 {k : Type} [Field k] : (1 : k)⁻¹ = 1 := by
  have := mul_inv_cancel₀ (onz (k := k))
  rw [one_mul] at this
  exact this

theorem divinv{k : Type} [Field k] {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    (y * x⁻¹)⁻¹ = x * y⁻¹ := by
  rw [invmul hy (invne hx), invinv hx, mul_comm]

theorem L1 {k : Type} [Field k] {a d : k} (ht : a + d = 0) (x : k) : a * x + x * d = 0 := by
  rw [mul_comm a x, ← mul_add, ht, mul_zero]

theorem Le {k : Type} [Field k] {a b c d : k} (hd : a * d - b * c = 0) : b * c = a * d := by
  rw [← zero_add (b * c), ← hd, sub_add_cancel]

theorem L2 {k : Type} [Field k] {a b c d : k} (ht : a + d = 0) (hd : a * d - b * c = 0) :
    c * b + d * d = 0 := by
  rw [mul_comm c b, Le hd, ← add_mul, ht, zero_mul]

theorem L3 {k : Type} [Field k] {a b c d : k} (ht : a + d = 0) (hd : a * d - b * c = 0) :
    a * a + b * c = 0 := by
  rw [Le hd, ← mul_add, ht, mul_zero]

theorem p1 (R : Type) [CommRing R] (p : Laurent2 R) :
    (isRegOnX p ∧ isRegOnY p ↔ isPoly2 p) ∧
    (isRegOnX p ∧ isGmInv p ↔ isPolyInXY p) ∧
    (isRegOnY p ∧ isGmInv p ↔ isPolyInXY p) ∧
    (isPoly2 p ∧ isGmInv p ↔ isPolyInXY p) := by
  unfold isRegOnX isRegOnY isPoly2 isGmInv isPolyInXY
  refine ⟨⟨fun ⟨h1, h2⟩ i j h => ?_, fun h => ⟨fun i j hj => h i j (Or.inr hj),
      fun i j hi => h i j (Or.inl hi)⟩⟩, ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n hn⟩,
      fun ⟨h1, h2⟩ => ⟨fun i j hj => ?_, h1⟩⟩, ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n hn⟩,
      fun ⟨h1, h2⟩ => ⟨fun i j hj => ?_, h1⟩⟩, ⟨fun ⟨h1, h2⟩ => ⟨h2, fun n hn => h1 n n (Or.inl hn)⟩,
      fun ⟨h1, h2⟩ => ⟨fun i j hj => ?_, h1⟩⟩⟩
  · rcases h with h | h
    · exact h2 i j h
    · exact h1 i j h
  · by_cases hij : i = j
    · subst hij; exact h2 i hj
    · exact h1 i j hij
  · by_cases hij : i = j
    · subst hij; exact h2 i hj
    · exact h1 i j hij
  · by_cases hij : i = j
    · subst hij; rcases hj with h | h <;> exact h2 i h
    · exact h1 i j hij

theorem gm (k : Type) [Field k] (p : k × k) :
    gmAct (1 : k) p = p ∧
    (∀ α β : k, α ≠ 0 → β ≠ 0 → gmAct α (gmAct β p) = gmAct (α * β) p) ∧
    (∀ α : k, α ≠ 0 → (inPuncturedPlane (gmAct α p) ↔ inPuncturedPlane p)) := by
  refine ⟨?_, fun α β ha hb => ?_, fun α ha => ?_⟩
  · simp [gmAct, inv1]
  · simp only [gmAct, Prod.mk.injEq]
    refine ⟨(mul_assoc _ _ _).symm, ?_⟩
    rw [invmul ha hb, mul_assoc]
  · unfold inPuncturedPlane gmAct
    simp only [ne_eq, mne ha, mne (invne ha)]

def sec {k : Type} [Field k] : DoubledLine k → k × k
  | DoubledLine.origin1 => (1, 0)
  | DoubledLine.origin2 => (0, 1)
  | DoubledLine.nonzero t _ => (t, 1)

theorem sec_punct {k : Type} [Field k] (d : DoubledLine k) : inPuncturedPlane (sec d) := by
  cases d <;> simp [sec, inPuncturedPlane, onz]

theorem q_sec {k : Type} [Field k] [DecidableEq k] (d : DoubledLine k) : qDbl (sec d) = d := by
  cases d with
  | origin1 => simp [sec, qDbl, onz]
  | origin2 => simp [sec, qDbl]
  | nonzero t ht => simp [sec, qDbl, ht]

theorem nzc {k : Type} [Field k] (s t : k) (hs : s ≠ 0) (ht : t ≠ 0) (h : s = t) :
    DoubledLine.nonzero s hs = DoubledLine.nonzero t ht := by
  subst h; rfl

theorem qcongr {k : Type} [Field k] [DecidableEq k] (p r : k × k) (e : p.1 * p.2 = r.1 * r.2)
    (hz : p.1 = 0 ↔ r.1 = 0) : qDbl p = qDbl r := by
  unfold qDbl
  by_cases h : r.1 * r.2 = 0
  · have h' : p.1 * p.2 = 0 := by rw [e]; exact h
    rw [dif_pos h, dif_pos h']
    simp only [ne_eq, hz]
  · have h' : ¬ p.1 * p.2 = 0 := by rw [e]; exact h
    rw [dif_neg h, dif_neg h']
    exact nzc _ _ _ _ e

theorem q_inv {k : Type} [Field k] [DecidableEq k] (α : k) (p : k × k) (ha : α ≠ 0) :
    qDbl (gmAct α p) = qDbl p := by
  apply qcongr
  · show α * p.1 * (α⁻¹ * p.2) = p.1 * p.2
    rw [mul_comm α p.1, mul_assoc, ← mul_assoc α, mul_inv_cancel₀ ha, one_mul]
  · exact mne ha p.1

theorem q_sep {k : Type} [Field k] [DecidableEq k] (p₁ p₂ : k × k) (h1 : inPuncturedPlane p₁)
    (h2 : inPuncturedPlane p₂) : qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂ := by
  constructor
  · obtain ⟨x1, y1⟩ := p₁
    obtain ⟨x2, y2⟩ := p₂
    unfold inPuncturedPlane at h1 h2
    simp only at h1 h2
    intro h
    unfold qDbl at h
    simp only at h
    by_cases e1 : x1 * y1 = 0 <;> by_cases e2 : x2 * y2 = 0
    · rw [dif_pos e1, dif_pos e2] at h
      by_cases a1 : x1 = 0 <;> by_cases a2 : x2 = 0
      · have b1 : y1 ≠ 0 := h1.resolve_left (fun h' => h' a1)
        have b2 : y2 ≠ 0 := h2.resolve_left (fun h' => h' a2)
        refine ⟨y1 * y2⁻¹, mnz b1 (invne b2), ?_⟩
        rw [a1, a2]
        simp only [gmAct, Prod.mk.injEq, mul_zero, true_and]
        rw [divinv b2 b1, mul_assoc, invm b1, mul_one]
      · simp [a1, a2] at h
      · simp [a1, a2] at h
      · have b1 : y1 = 0 := (mz e1).resolve_left a1
        have b2 : y2 = 0 := (mz e2).resolve_left a2
        refine ⟨x2 * x1⁻¹, mnz a2 (invne a1), ?_⟩
        rw [b1, b2]
        simp only [gmAct, Prod.mk.injEq, mul_zero, and_true]
        rw [mul_assoc, invm a1, mul_one]
    · rw [dif_pos e1, dif_neg e2] at h
      split_ifs at h
    · rw [dif_neg e1, dif_pos e2] at h
      split_ifs at h
    · rw [dif_neg e1, dif_neg e2] at h
      simp only [DoubledLine.nonzero.injEq] at h
      have a1 : x1 ≠ 0 := fun h' => e1 (by rw [h', zero_mul])
      have a2 : x2 ≠ 0 := fun h' => e2 (by rw [h', zero_mul])
      refine ⟨x2 * x1⁻¹, mnz a2 (invne a1), ?_⟩
      simp only [gmAct, Prod.mk.injEq]
      constructor
      · rw [mul_assoc, invm a1, mul_one]
      · rw [divinv a1 a2, mul_comm x1, mul_assoc, h, canc a2]
  · rintro ⟨α, ha, rfl⟩
    exact (q_inv α p₁ ha).symm

theorem part2 (k : Type) [Field k] [DecidableEq k] :
      (chart1 (0 : k) ≠ chart2 (0 : k) ∧
        (∀ t : k, t ≠ 0 → chart1 t = chart2 t) ∧
        (∀ t₁ t₂ : k, chart1 t₁ = chart1 t₂ → t₁ = t₂) ∧
        (∀ t₁ t₂ : k, chart2 t₁ = chart2 t₂ → t₁ = t₂)) ∧
      (∀ (α : k) (p : k × k), α ≠ 0 → qDbl (gmAct α p) = qDbl p) ∧
      (∀ p₁ p₂ : k × k, inPuncturedPlane p₁ → inPuncturedPlane p₂ →
        (qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂)) ∧
      (∀ (Y : Type) (f : {p : k × k // inPuncturedPlane p} → Y),
        (∀ (α : k) (hα : α ≠ 0) (u : {p : k × k // inPuncturedPlane p})
           (hu' : inPuncturedPlane (gmAct α u.1)),
          f ⟨gmAct α u.1, hu'⟩ = f u) →
        ∃ g : DoubledLine k → Y,
          (∀ u : {p : k × k // inPuncturedPlane p}, g (qDbl u.1) = f u) ∧
          (∀ g' : DoubledLine k → Y,
            (∀ u : {p : k × k // inPuncturedPlane p}, g' (qDbl u.1) = f u) → g' = g)) ∧
      (¬ ∃ h : k → DoubledLine k,
        ∀ p : k × k, inPuncturedPlane p → h (p.1 * p.2) = qDbl p) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun α p ha => q_inv α p ha, fun p₁ p₂ h1 h2 => q_sep p₁ p₂ h1 h2, ?_, ?_⟩
  · simp [chart1, chart2]
  · intro t ht; simp [chart1, chart2, ht]
  · intro t₁ t₂ h
    unfold chart1 at h
    split_ifs at h with a b b
    · rw [a, b]
    · simp only [DoubledLine.nonzero.injEq] at h; exact h
  · intro t₁ t₂ h
    unfold chart2 at h
    split_ifs at h with a b b
    · rw [a, b]
    · simp only [DoubledLine.nonzero.injEq] at h; exact h
  · intro Y f hf
    have key : ∀ u : {p : k × k // inPuncturedPlane p}, f ⟨sec (qDbl u.1), sec_punct _⟩ = f u := by
      intro u
      obtain ⟨α, ha, hα⟩ := (q_sep (sec (qDbl u.1)) u.1 (sec_punct _) u.2).mp (q_sec _)
      have := hf α ha ⟨sec (qDbl u.1), sec_punct _⟩ (by rw [hα]; exact u.2)
      rw [← this]
      congr 1
      exact Subtype.ext hα
    refine ⟨fun d => f ⟨sec d, sec_punct d⟩, fun u => key u, fun g' hg' => ?_⟩
    funext d
    have := hg' ⟨sec d, sec_punct d⟩
    simp only [q_sec] at this
    exact this
  · rintro ⟨h, hh⟩
    have a := hh (1, 0) (by simp [inPuncturedPlane, onz])
    have b := hh (0, 1) (by simp [inPuncturedPlane, onz])
    simp [qDbl, onz] at a b
    rw [a] at b
    cases b

theorem part3 (G X Q₁ Q₂ : Type) (act : G → X → X)
       (U₁ U₂ : X → Prop) [DecidablePred U₁] [DecidablePred U₂]
       (q₁ : {x : X // U₁ x} → Q₁) (q₂ : {x : X // U₂ x} → Q₂) :
      (∀ g x, U₁ x → U₁ (act g x)) →
      (∀ g x, U₂ x → U₂ (act g x)) →
      (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), q₁ ⟨act g u.1, hu'⟩ = q₁ u) →
      (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), q₂ ⟨act g u.1, hu'⟩ = q₂ u) →
      (∀ (Y : Type) (f : {x : X // U₁ x} → Y),
        (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₁ : Q₁ → Y,
          (∀ u, g₁ (q₁ u) = f u) ∧
          (∀ g₁' : Q₁ → Y, (∀ u, g₁' (q₁ u) = f u) → g₁' = g₁)) →
      (∀ (Y : Type) (f : {x : X // U₂ x} → Y),
        (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₂ : Q₂ → Y,
          (∀ u, g₂ (q₂ u) = f u) ∧
          (∀ g₂' : Q₂ → Y, (∀ u, g₂' (q₂ u) = f u) → g₂' = g₂)) →
      ∃ q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂),
        (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
          q ⟨act g u.1, hu'⟩ = q u) ∧
        (∀ (Y : Type) (f : {x : X // U₁ x ∨ U₂ x} → Y),
          (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
            f ⟨act g u.1, hu'⟩ = f u) →
          ∃ g : Quot (GlueRel q₁ q₂) → Y,
            (∀ u, g (q u) = f u) ∧
            (∀ g' : Quot (GlueRel q₁ q₂) → Y, (∀ u, g' (q u) = f u) → g' = g)) := by
  intro i1 i2 c1 c2 u1 u2
  let q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂) := fun u =>
    if h : U₁ u.1 then Quot.mk _ (Sum.inl (q₁ ⟨u.1, h⟩))
    else Quot.mk _ (Sum.inr (q₂ ⟨u.1, u.2.resolve_left h⟩))
  have hq1 : ∀ (x : X) (h : U₁ x) (h' : U₁ x ∨ U₂ x),
      q ⟨x, h'⟩ = Quot.mk _ (Sum.inl (q₁ ⟨x, h⟩)) := by
    intro x h h'
    simp only [q, dif_pos h]
  have hq2 : ∀ (x : X) (h : U₂ x) (h' : U₁ x ∨ U₂ x),
      q ⟨x, h'⟩ = Quot.mk _ (Sum.inr (q₂ ⟨x, h⟩)) := by
    intro x h h'
    by_cases a : U₁ x
    · rw [hq1 x a h']
      exact Quot.sound (GlueRel.overlap x a h)
    · simp only [q, dif_neg a]
  refine ⟨q, ?_, ?_⟩
  · intro g u hu'
    obtain ⟨x, hx⟩ := u
    by_cases a : U₁ x
    · rw [hq1 x a hx, hq1 _ (i1 g x a) hu']
      rw [c1 g ⟨x, a⟩ (i1 g x a)]
    · have b : U₂ x := hx.resolve_left a
      rw [hq2 x b hx, hq2 _ (i2 g x b) hu']
      rw [c2 g ⟨x, b⟩ (i2 g x b)]
  · intro Y f hf
    obtain ⟨g₁, hg₁, uq₁⟩ := u1 Y (fun u => f ⟨u.1, Or.inl u.2⟩)
      (fun g u hu' => hf g ⟨u.1, Or.inl u.2⟩ (Or.inl hu'))
    obtain ⟨g₂, hg₂, uq₂⟩ := u2 Y (fun u => f ⟨u.1, Or.inr u.2⟩)
      (fun g u hu' => hf g ⟨u.1, Or.inr u.2⟩ (Or.inr hu'))
    let G' : Quot (GlueRel q₁ q₂) → Y := Quot.lift (Sum.elim g₁ g₂) (by
      intro a b r
      cases r with
      | overlap x h1 h2 =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hg₁, hg₂])
    refine ⟨G', ?_, ?_⟩
    · intro u
      obtain ⟨x, hx⟩ := u
      by_cases a : U₁ x
      · rw [hq1 x a hx]
        exact hg₁ ⟨x, a⟩
      · rw [hq2 x (hx.resolve_left a) hx]
        exact hg₂ ⟨x, hx.resolve_left a⟩
    · intro g' hg'
      have e1 : (fun a => g' (Quot.mk _ (Sum.inl a))) = g₁ := uq₁ _ (fun u => by
        show g' (Quot.mk _ (Sum.inl (q₁ u))) = _
        rw [← hq1 u.1 u.2 (Or.inl u.2)]
        exact hg' _)
      have e2 : (fun b => g' (Quot.mk _ (Sum.inr b))) = g₂ := uq₂ _ (fun u => by
        show g' (Quot.mk _ (Sum.inr (q₂ u))) = _
        rw [← hq2 u.1 u.2 (Or.inr u.2)]
        exact hg' _)
      funext z
      induction z using Quot.ind with
      | mk a =>
        cases a with
        | inl a => exact congrFun e1 a
        | inr b => exact congrFun e2 b

theorem jconj {k : Type} [Field k] (M : Mat2 k) (h : inNilpCone M) (hM : M ≠ m2Zero) :
    isGL2Conj M m2Jordan ∧ isGL2Conj m2Jordan M := by
  obtain ⟨a, b, c, d⟩ := M
  unfold inNilpCone m2Tr m2Det at h
  simp only at h
  obtain ⟨ht, hd⟩ := h
  by_cases hb : b = 0
  · subst hb
    have h3 := L3 ht hd
    rw [zero_mul, add_zero] at h3
    have ha : a = 0 := (mz h3).elim id id
    subst ha
    rw [zero_add] at ht
    subst ht
    have hc : c ≠ 0 := by
      intro hc; subst hc; exact hM rfl
    have hdet : m2Det (Mat2.mk 0 1 c 0) ≠ 0 := by
      intro h; apply hc
      simp only [m2Det, mul_zero, one_mul, zero_sub] at h
      exact negz h
    refine ⟨⟨⟨0, 1, c, 0⟩, hdet, ?_⟩, ⟨⟨0, 1, c, 0⟩, hdet, ?_⟩⟩
    · simp [m2Mul, m2Jordan]
    · simp [m2Mul, m2Jordan]
  · refine ⟨⟨⟨b, 0, d, 1⟩, ?_, ?_⟩, ⟨⟨1, 0, a, b⟩, ?_, ?_⟩⟩
    · show b * 1 - 0 * d ≠ 0
      rw [mul_one, zero_mul, sub_eq_add_neg, neg_zero, add_zero]; exact hb
    · show Mat2.mk (a * b + b * d) (a * 0 + b * 1) (c * b + d * d) (c * 0 + d * 1) =
        Mat2.mk (b * 0 + 0 * 0) (b * 1 + 0 * 0) (d * 0 + 1 * 0) (d * 1 + 1 * 0)
      rw [L1 ht b, L2 ht hd]
      simp only [mul_zero, mul_one, add_zero, zero_add]
    · show 1 * b - 0 * a ≠ 0
      rw [one_mul, zero_mul, sub_eq_add_neg, neg_zero, add_zero]; exact hb
    · show Mat2.mk (0 * 1 + 1 * a) (0 * 0 + 1 * b) (0 * 1 + 0 * a) (0 * 0 + 0 * b) =
        Mat2.mk (1 * a + 0 * c) (1 * b + 0 * d) (a * a + b * c) (a * b + b * d)
      rw [L3 ht hd, L1 ht b]
      simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]

end OMA.H264121

theorem OMA.solution : type_of% @OMA.S_mo_264121.main := by
  refine ⟨⟨fun R _ p => OMA.H264121.p1 R p, fun k _ p => OMA.H264121.gm k p⟩,
    fun k _ _ => OMA.H264121.part2 k, OMA.H264121.part3, fun k _ _ => ?_⟩
  have J1 : OMA.S_mo_264121.inNilpCone (OMA.S_mo_264121.m2Jordan (k := k)) := by
    simp [OMA.S_mo_264121.inNilpCone, OMA.S_mo_264121.m2Jordan, OMA.S_mo_264121.m2Tr,
      OMA.S_mo_264121.m2Det]
  have J2 : OMA.S_mo_264121.m2Jordan (k := k) ≠ OMA.S_mo_264121.m2Zero := by
    intro h
    have := congrArg OMA.S_mo_264121.Mat2.b h
    exact OMA.H264121.onz this
  refine ⟨⟨?_, J1, J2⟩, fun M h hM => (OMA.H264121.jconj M h hM).1, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_264121.inNilpCone, OMA.S_mo_264121.m2Zero, OMA.S_mo_264121.m2Tr,
      OMA.S_mo_264121.m2Det]
  · intro S hS hcl ⟨M0, hM0⟩ M h hM
    obtain ⟨a, b⟩ := hS M0 hM0
    have sJ := hcl M0 _ hM0 (OMA.H264121.jconj M0 a b).1
    exact hcl _ M sJ (OMA.H264121.jconj M h hM).2
  · intro p
    obtain ⟨A1, -, -, -⟩ := OMA.H264121.p1 k p.1
    obtain ⟨B1, -, -, -⟩ := OMA.H264121.p1 k p.2
    rw [← A1, ← B1]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩, fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
  · intro Y f hf
    let u0 : {M : OMA.S_mo_264121.Mat2 k // OMA.S_mo_264121.inNilpCone M ∧
      M ≠ OMA.S_mo_264121.m2Zero} := ⟨OMA.S_mo_264121.m2Jordan, J1, J2⟩
    refine ⟨fun _ => f u0, fun u => (hf u u0 (OMA.H264121.jconj u.1 u.2.1 u.2.2).1).symm,
      fun g' hg' => ?_⟩
    funext x
    cases x
    exact hg' u0
