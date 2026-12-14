import OMAStatements.S_mo_269408
import Mathlib
-- Credit: @pankajarm

namespace OMA.Sol_mo_269408
open OMA.S_mo_269408 OMA.S_mo_269408.PG

lemma le_iff (x y : PG) : le x y ↔
    (∀ i, ¬ le y (x.mL i)) ∧ (∀ j, ¬ le (y.mR j) x) := by
  unfold le
  rw [Sym2.GameAdd.recursion_eq]

noncomputable def C0 : PG := mk Unit Unit (fun _ => eight_star) (fun _ => star)
noncomputable def C1 : PG := mk Unit Unit (fun _ => eight_star) (fun _ => zero)
noncomputable def C2 : PG := mk Unit Unit (fun _ => zero) (fun _ => neg (nat 8))
noncomputable def C3 : PG := mk Unit Unit (fun _ => star) (fun _ => neg (nat 8))

theorem L1 : le (add (add zero zero) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L2 : ¬ le (add zero star) (add (add zero zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1

theorem L3 : le (add zero zero) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L4 : ¬ le (add (add zero zero) (neg (neg (nat 1)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L3

theorem L5 : ¬ le (add (nat 1) zero) (add (add zero zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1

theorem L6 : le (add (add zero zero) (neg (neg (nat 1)))) (add (nat 1) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L5
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L7 : ¬ le (add (nat 1) star) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L6

theorem L8 : ¬ le (add (add zero zero) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L3

theorem L9 : le (add (nat 1) zero) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L8
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L10 : ¬ le (add (add zero zero) (neg (neg (nat 2)))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L9

theorem L11 : ¬ le (add (nat 2) zero) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L6

theorem L12 : le (add (add zero zero) (neg (neg (nat 2)))) (add (nat 2) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L11
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L13 : ¬ le (add (nat 2) star) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L12

theorem L14 : ¬ le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L9

theorem L15 : le (add (nat 2) zero) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L14
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L16 : ¬ le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L15

theorem L17 : ¬ le (add (nat 3) zero) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L12

theorem L18 : le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L17
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L19 : ¬ le (add (nat 3) star) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L18

theorem L20 : ¬ le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L15

theorem L21 : le (add (nat 3) zero) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L20
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L22 : ¬ le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L21

theorem L23 : ¬ le (add (nat 4) zero) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L18

theorem L24 : le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L23
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L25 : ¬ le four_star (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L24

theorem L26 : ¬ le (add (add zero zero) (neg B)) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L21

theorem L27 : le (add (add zero zero) (neg (nat 4))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L28 : ¬ le (add (nat 4) zero) (add (add zero zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L27

theorem L29 : le (add (add zero zero) (neg B)) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L25
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L28

theorem L30 : ¬ le (add (nat 5) star) (add (add zero zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L29

theorem L31 : ¬ le (add zero zero) (add (add zero star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L1

theorem L32 : le (add (add zero star) (neg (neg zero))) (add zero star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L2
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L31

theorem L33 : ¬ le (add (nat 1) star) (add (add zero star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L32

theorem L34 : ¬ le (add (add zero star) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L3

theorem L35 : ¬ le (add (nat 1) zero) (add (add zero star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L6

theorem L36 : le (add (add zero star) (neg (neg (nat 1)))) (add (nat 1) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L7
    · exact L33
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L35

theorem L37 : ¬ le (add (nat 2) star) (add (add zero star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L36

theorem L38 : ¬ le (add (add zero star) (neg (neg (nat 2)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L9

theorem L39 : ¬ le (add (nat 2) zero) (add (add zero star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L12

theorem L40 : le (add (add zero star) (neg (neg (nat 2)))) (add (nat 2) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L13
    · exact L37
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L39

theorem L41 : ¬ le (add (nat 3) star) (add (add zero star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L40

theorem L42 : ¬ le (add (add zero star) (neg (neg (nat 3)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L15

theorem L43 : ¬ le (add (nat 3) zero) (add (add zero star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L18

theorem L44 : le (add (add zero star) (neg (neg (nat 3)))) (add (nat 3) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L19
    · exact L41
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L43

theorem L45 : ¬ le four_star (add (add zero star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L44

theorem L46 : ¬ le (add (add zero star) (neg (neg (nat 4)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L21

theorem L47 : ¬ le (add (nat 4) zero) (add (add zero star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L24

theorem L48 : le (add (add zero star) (neg (neg (nat 4)))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L25
    · exact L45
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L47

theorem L49 : ¬ le (add (nat 5) star) (add (add zero star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L48

theorem L50 : le (add (add zero star) (neg B)) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L28
    · exact L47
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L51 : ¬ le (add (nat 5) zero) (add (add zero star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L50

theorem L52 : le (add (add zero star) (neg B)) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L30
    · exact L49
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L51

theorem L53 : ¬ le (add (nat 6) star) (add (add zero star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L52

theorem L54 : le (add zero zero) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L55 : ¬ le (add (add (nat 1) zero) (neg (neg zero))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L54

theorem L56 : le (add (add (nat 1) zero) (neg (neg zero))) (add (nat 1) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L5
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L57 : ¬ le (add (nat 1) star) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L56

theorem L58 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L3

theorem L59 : le (add (nat 1) zero) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L58
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L60 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L59

theorem L61 : ¬ le (add (nat 2) zero) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L56

theorem L62 : le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add (nat 2) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L11
    · exact L61
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L63 : ¬ le (add (nat 2) star) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L62

theorem L64 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L9

theorem L65 : le (add (nat 2) zero) (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L64
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L66 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L65

theorem L67 : ¬ le (add (nat 3) zero) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L62

theorem L68 : le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L17
    · exact L67
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L69 : ¬ le (add (nat 3) star) (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L68

theorem L70 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 3)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L15

theorem L71 : le (add (nat 3) zero) (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L70
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L72 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 3)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L71

theorem L73 : ¬ le (add (nat 4) zero) (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L68

theorem L74 : le (add (add (nat 1) zero) (neg (neg (nat 3)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L23
    · exact L73
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L75 : ¬ le four_star (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L74

theorem L76 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L21

theorem L77 : le (add (nat 4) zero) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L76
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L78 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 4)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L77

theorem L79 : ¬ le (add (nat 5) zero) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L24

theorem L80 : ¬ le (add (nat 5) zero) (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L74

theorem L81 : le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L79
    · exact L80
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L82 : ¬ le (add (nat 5) star) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L81

theorem L83 : ¬ le (add (add (nat 1) zero) (neg B)) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L77

theorem L84 : ¬ le (add (nat 5) zero) (add (add zero zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L27

theorem L85 : le (add (add (nat 1) zero) (neg (nat 4))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L84
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L86 : ¬ le (add (nat 5) zero) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L85

theorem L87 : le (add (add (nat 1) zero) (neg B)) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L30
    · exact L82
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L86

theorem L88 : ¬ le (add (nat 6) star) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L87

theorem L89 : ¬ le (add (add (nat 1) star) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L54

theorem L90 : ¬ le (add (nat 1) zero) (add (add (nat 1) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L56

theorem L91 : le (add (add (nat 1) star) (neg (neg zero))) (add (nat 1) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L33
    · exact L57
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L90

theorem L92 : ¬ le (add (nat 2) star) (add (add (nat 1) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L91

theorem L93 : ¬ le (add (add (nat 1) star) (neg (neg (nat 1)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L59

theorem L94 : ¬ le (add (nat 2) zero) (add (add (nat 1) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L62

theorem L95 : le (add (add (nat 1) star) (neg (neg (nat 1)))) (add (nat 2) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L37
    · exact L63
    · exact L92
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L94

theorem L96 : ¬ le (add (nat 3) star) (add (add (nat 1) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L95

theorem L97 : ¬ le (add (add (nat 1) star) (neg (neg (nat 2)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L65

theorem L98 : ¬ le (add (nat 3) zero) (add (add (nat 1) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L68

theorem L99 : le (add (add (nat 1) star) (neg (neg (nat 2)))) (add (nat 3) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L41
    · exact L69
    · exact L96
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L98

theorem L100 : ¬ le four_star (add (add (nat 1) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L99

theorem L101 : ¬ le (add (add (nat 1) star) (neg (neg (nat 3)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L71

theorem L102 : ¬ le (add (nat 4) zero) (add (add (nat 1) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L74

theorem L103 : le (add (add (nat 1) star) (neg (neg (nat 3)))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L45
    · exact L75
    · exact L100
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L102

theorem L104 : ¬ le (add (nat 5) star) (add (add (nat 1) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L103

theorem L105 : ¬ le (add (add (nat 1) star) (neg (neg (nat 4)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L77

theorem L106 : ¬ le (add (nat 5) zero) (add (add (nat 1) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L81

theorem L107 : le (add (add (nat 1) star) (neg (neg (nat 4)))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L49
    · exact L82
    · exact L104
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L106

theorem L108 : ¬ le (add (nat 6) star) (add (add (nat 1) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L107

theorem L109 : le (add (add (nat 1) star) (neg B)) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L51
    · exact L86
    · exact L106
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L110 : ¬ le (add (nat 6) zero) (add (add (nat 1) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L109

theorem L111 : le (add (add (nat 1) star) (neg B)) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L53
    · exact L88
    · exact L108
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L110

theorem L112 : ¬ le (add (nat 7) star) (add (add (nat 1) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L111

theorem L113 : ¬ le (add (add (nat 2) zero) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L54

theorem L114 : le (add (nat 1) zero) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L113
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L115 : ¬ le (add (add (nat 2) zero) (neg (neg zero))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L114

theorem L116 : le (add (add (nat 2) zero) (neg (neg zero))) (add (nat 2) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L61
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L117 : ¬ le (add (nat 2) star) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L116

theorem L118 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L59

theorem L119 : le (add (nat 2) zero) (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L118
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L120 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L119

theorem L121 : ¬ le (add (nat 3) zero) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L116

theorem L122 : le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L67
    · exact L121
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L123 : ¬ le (add (nat 3) star) (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L122

theorem L124 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 2)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L65

theorem L125 : le (add (nat 3) zero) (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L124
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L126 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 2)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L125

theorem L127 : ¬ le (add (nat 4) zero) (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L122

theorem L128 : le (add (add (nat 2) zero) (neg (neg (nat 2)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L73
    · exact L127
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L129 : ¬ le four_star (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L128

theorem L130 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 3)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L71

theorem L131 : le (add (nat 4) zero) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L130
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L132 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 3)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L131

theorem L133 : ¬ le (add (nat 5) zero) (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L128

theorem L134 : le (add (add (nat 2) zero) (neg (neg (nat 3)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L80
    · exact L133
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L135 : ¬ le (add (nat 5) star) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L134

theorem L136 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L77

theorem L137 : le (add (nat 5) zero) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L136
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L138 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L137

theorem L139 : ¬ le (add (nat 6) zero) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L81

theorem L140 : ¬ le (add (nat 6) zero) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L134

theorem L141 : le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L139
    · exact L140
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L142 : ¬ le (add (nat 6) star) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L141

theorem L143 : ¬ le (add (add (nat 2) zero) (neg B)) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L137

theorem L144 : ¬ le (add (nat 6) zero) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L85

theorem L145 : le (add (add (nat 2) zero) (neg (nat 4))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L144
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L146 : ¬ le (add (nat 6) zero) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L145

theorem L147 : le (add (add (nat 2) zero) (neg B)) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L88
    · exact L142
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L146

theorem L148 : ¬ le (add (nat 7) star) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L147

theorem L149 : ¬ le (add (add (nat 2) star) (neg (neg zero))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L114

theorem L150 : ¬ le (add (nat 2) zero) (add (add (nat 2) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L116

theorem L151 : le (add (add (nat 2) star) (neg (neg zero))) (add (nat 2) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L92
    · exact L117
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L150

theorem L152 : ¬ le (add (nat 3) star) (add (add (nat 2) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L151

theorem L153 : ¬ le (add (add (nat 2) star) (neg (neg (nat 1)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L119

theorem L154 : ¬ le (add (nat 3) zero) (add (add (nat 2) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L122

theorem L155 : le (add (add (nat 2) star) (neg (neg (nat 1)))) (add (nat 3) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L96
    · exact L123
    · exact L152
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L154

theorem L156 : ¬ le four_star (add (add (nat 2) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L155

theorem L157 : ¬ le (add (add (nat 2) star) (neg (neg (nat 2)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L125

theorem L158 : ¬ le (add (nat 4) zero) (add (add (nat 2) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L128

theorem L159 : le (add (add (nat 2) star) (neg (neg (nat 2)))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L100
    · exact L129
    · exact L156
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L158

theorem L160 : ¬ le (add (nat 5) star) (add (add (nat 2) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L159

theorem L161 : ¬ le (add (add (nat 2) star) (neg (neg (nat 3)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L131

theorem L162 : ¬ le (add (nat 5) zero) (add (add (nat 2) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L134

theorem L163 : le (add (add (nat 2) star) (neg (neg (nat 3)))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L104
    · exact L135
    · exact L160
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L162

theorem L164 : ¬ le (add (nat 6) star) (add (add (nat 2) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L163

theorem L165 : ¬ le (add (add (nat 2) star) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L137

theorem L166 : ¬ le (add (nat 6) zero) (add (add (nat 2) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L141

theorem L167 : le (add (add (nat 2) star) (neg (neg (nat 4)))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L108
    · exact L142
    · exact L164
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L166

theorem L168 : ¬ le (add (nat 7) star) (add (add (nat 2) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L167

theorem L169 : le (add (add (nat 2) star) (neg B)) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L110
    · exact L146
    · exact L166
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L170 : ¬ le (add (nat 7) zero) (add (add (nat 2) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L169

theorem L171 : le (add (add (nat 2) star) (neg B)) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L112
    · exact L148
    · exact L168
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L170

theorem L172 : ¬ le eight_star (add (add (nat 2) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L171

theorem L173 : ¬ le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L114

theorem L174 : le (add (nat 2) zero) (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L173
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L175 : ¬ le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L174

theorem L176 : le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L121
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L177 : ¬ le (add (nat 3) star) (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L176

theorem L178 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 1)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L119

theorem L179 : le (add (nat 3) zero) (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L178
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L180 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 1)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L179

theorem L181 : ¬ le (add (nat 4) zero) (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L176

theorem L182 : le (add (add (nat 3) zero) (neg (neg (nat 1)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L127
    · exact L181
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L183 : ¬ le four_star (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L182

theorem L184 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 2)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L125

theorem L185 : le (add (nat 4) zero) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L184
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L186 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 2)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L185

theorem L187 : ¬ le (add (nat 5) zero) (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L182

theorem L188 : le (add (add (nat 3) zero) (neg (neg (nat 2)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L133
    · exact L187
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L189 : ¬ le (add (nat 5) star) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L188

theorem L190 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L131

theorem L191 : le (add (nat 5) zero) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L190
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L192 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L191

theorem L193 : ¬ le (add (nat 6) zero) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L188

theorem L194 : le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L140
    · exact L193
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L195 : ¬ le (add (nat 6) star) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L194

theorem L196 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L137

theorem L197 : le (add (nat 6) zero) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L196
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L198 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L197

theorem L199 : ¬ le (add (nat 7) zero) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L141

theorem L200 : ¬ le (add (nat 7) zero) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L194

theorem L201 : le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L199
    · exact L200
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L202 : ¬ le (add (nat 7) star) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L201

theorem L203 : ¬ le (add (add (nat 3) zero) (neg B)) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L197

theorem L204 : ¬ le (add (nat 7) zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L145

theorem L205 : le (add (add (nat 3) zero) (neg (nat 4))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L204
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L206 : ¬ le (add (nat 7) zero) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L205

theorem L207 : le (add (add (nat 3) zero) (neg B)) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L148
    · exact L202
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L206

theorem L208 : ¬ le eight_star (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L207

theorem L209 : ¬ le (add (add (nat 3) star) (neg (neg zero))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L174

theorem L210 : ¬ le (add (nat 3) zero) (add (add (nat 3) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L176

theorem L211 : le (add (add (nat 3) star) (neg (neg zero))) (add (nat 3) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L152
    · exact L177
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L210

theorem L212 : ¬ le four_star (add (add (nat 3) star) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L211

theorem L213 : ¬ le (add (add (nat 3) star) (neg (neg (nat 1)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L179

theorem L214 : ¬ le (add (nat 4) zero) (add (add (nat 3) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L182

theorem L215 : le (add (add (nat 3) star) (neg (neg (nat 1)))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L156
    · exact L183
    · exact L212
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L214

theorem L216 : ¬ le (add (nat 5) star) (add (add (nat 3) star) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L215

theorem L217 : ¬ le (add (add (nat 3) star) (neg (neg (nat 2)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L185

theorem L218 : ¬ le (add (nat 5) zero) (add (add (nat 3) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L188

theorem L219 : le (add (add (nat 3) star) (neg (neg (nat 2)))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L160
    · exact L189
    · exact L216
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L218

theorem L220 : ¬ le (add (nat 6) star) (add (add (nat 3) star) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L219

theorem L221 : ¬ le (add (add (nat 3) star) (neg (neg (nat 3)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L191

theorem L222 : ¬ le (add (nat 6) zero) (add (add (nat 3) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L194

theorem L223 : le (add (add (nat 3) star) (neg (neg (nat 3)))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L164
    · exact L195
    · exact L220
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L222

theorem L224 : ¬ le (add (nat 7) star) (add (add (nat 3) star) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L223

theorem L225 : ¬ le (add (add (nat 3) star) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L197

theorem L226 : ¬ le (add (nat 7) zero) (add (add (nat 3) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L201

theorem L227 : le (add (add (nat 3) star) (neg (neg (nat 4)))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L168
    · exact L202
    · exact L224
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L226

theorem L228 : ¬ le eight_star (add (add (nat 3) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L227

theorem L229 : le (add (add (nat 3) star) (neg B)) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L170
    · exact L206
    · exact L226
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L230 : ¬ le (add (nat 8) zero) (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L229

theorem L231 : le (add (add (nat 3) star) (neg B)) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L172
    · exact L208
    · exact L228
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L230

theorem L232 : ¬ le C0 (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L231

theorem L233 : ¬ le (add (add (nat 4) zero) (neg (neg zero))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L174

theorem L234 : le (add (nat 3) zero) (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L233
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L235 : ¬ le (add (add (nat 4) zero) (neg (neg zero))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L234

theorem L236 : le (add (add (nat 4) zero) (neg (neg zero))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L181
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L237 : ¬ le four_star (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L236

theorem L238 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 1)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L179

theorem L239 : le (add (nat 4) zero) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L238
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L240 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 1)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L239

theorem L241 : ¬ le (add (nat 5) zero) (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L236

theorem L242 : le (add (add (nat 4) zero) (neg (neg (nat 1)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L187
    · exact L241
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L243 : ¬ le (add (nat 5) star) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L242

theorem L244 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L185

theorem L245 : le (add (nat 5) zero) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L244
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L246 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L245

theorem L247 : ¬ le (add (nat 6) zero) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L242

theorem L248 : le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L193
    · exact L247
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L249 : ¬ le (add (nat 6) star) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L248

theorem L250 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L191

theorem L251 : le (add (nat 6) zero) (add (add (nat 4) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L250
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L252 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L251

theorem L253 : ¬ le (add (nat 7) zero) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L248

theorem L254 : le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L200
    · exact L253
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L255 : ¬ le (add (nat 7) star) (add (add (nat 4) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L254

theorem L256 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L197

theorem L257 : le (add (nat 7) zero) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L256
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L258 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L257

theorem L259 : ¬ le (add (nat 8) zero) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L201

theorem L260 : ¬ le (add (nat 8) zero) (add (add (nat 4) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L254

theorem L261 : le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L259
    · exact L260
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L262 : ¬ le eight_star (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L261

theorem L263 : ¬ le (add (add (nat 4) zero) (neg B)) (add (nat 7) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L257

theorem L264 : ¬ le (add (nat 8) zero) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L205

theorem L265 : le (add (add (nat 4) zero) (neg (nat 4))) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L264
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L266 : ¬ le (add (nat 8) zero) (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L265

theorem L267 : le (add (add (nat 4) zero) (neg B)) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L208
    · exact L262
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L266

theorem L268 : ¬ le C0 (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L267

theorem L269 : ¬ le (add four_star (neg (neg zero))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L234

theorem L270 : ¬ le (add (nat 4) zero) (add four_star (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L236

theorem L271 : le (add four_star (neg (neg zero))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L212
    · exact L237
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L270

theorem L272 : ¬ le (add (nat 5) star) (add four_star (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L271

theorem L273 : ¬ le (add four_star (neg (neg (nat 1)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L239

theorem L274 : ¬ le (add (nat 5) zero) (add four_star (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L242

theorem L275 : le (add four_star (neg (neg (nat 1)))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L216
    · exact L243
    · exact L272
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L274

theorem L276 : ¬ le (add (nat 6) star) (add four_star (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L275

theorem L277 : ¬ le (add four_star (neg (neg (nat 2)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L245

theorem L278 : ¬ le (add (nat 6) zero) (add four_star (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L248

theorem L279 : le (add four_star (neg (neg (nat 2)))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L220
    · exact L249
    · exact L276
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L278

theorem L280 : ¬ le (add (nat 7) star) (add four_star (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L279

theorem L281 : ¬ le (add four_star (neg (neg (nat 3)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L251

theorem L282 : ¬ le (add (nat 7) zero) (add four_star (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L254

theorem L283 : le (add four_star (neg (neg (nat 3)))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L224
    · exact L255
    · exact L280
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L282

theorem L284 : ¬ le eight_star (add four_star (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L283

theorem L285 : ¬ le (add four_star (neg (neg (nat 4)))) (add (nat 7) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L257

theorem L286 : ¬ le (add (nat 8) zero) (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L261

theorem L287 : le (add four_star (neg (neg (nat 4)))) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L228
    · exact L262
    · exact L284
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L286

theorem L288 : ¬ le C0 (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L287

theorem L289 : le (add (add zero zero) (neg (nat 2))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L290 : ¬ le zero (add (add zero zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L289

theorem L291 : le (add (add (nat 1) zero) (neg (nat 3))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L290
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L292 : ¬ le zero (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L291

theorem L293 : le (add (add (nat 2) zero) (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L292
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L294 : ¬ le zero (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L293

theorem L295 : le zero (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L296 : ¬ le (add (add (nat 3) zero) (neg B)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L295

theorem L297 : ¬ le zero (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L293

theorem L298 : le (add (add zero zero) (neg zero)) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L299 : ¬ le zero (add (add zero zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L298

theorem L300 : le (add (add (nat 1) zero) (neg (nat 1))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L299
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L301 : ¬ le zero (add (add (nat 1) zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L300

theorem L302 : le (add (add (nat 2) zero) (neg (nat 2))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L301
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L303 : ¬ le zero (add (add (nat 2) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L302

theorem L304 : le (add (add (nat 3) zero) (neg (nat 3))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L303
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L305 : ¬ le zero (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L304

theorem L306 : le (add (add (nat 3) star) (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L297
    · exact L305
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L307 : ¬ le zero (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L306

theorem L308 : le (add (add (nat 4) zero) (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L305
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L309 : ¬ le zero (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L308

theorem L310 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L295

theorem L311 : le zero (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L310

theorem L312 : ¬ le (add four_star (neg B)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L311

theorem L313 : ¬ le star (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L293

theorem L314 : le (add (add (nat 3) zero) (neg (nat 4))) star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L313
  · rcases j with ⟨⟩
    · exact L305

theorem L315 : ¬ le star (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L314

theorem L316 : le star (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L310
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L317 : ¬ le (add (add (nat 4) zero) (neg B)) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L316

theorem L318 : ¬ le star (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L306

theorem L319 : ¬ le star (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L308

theorem L320 : ¬ le zero (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L308

theorem L321 : le (add four_star (neg (nat 4))) star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L318
    · exact L319
  · rcases j with ⟨⟩
    · exact L320

theorem L322 : ¬ le star (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L321

theorem L323 : le (add four_star (neg B)) C0 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L232
    · exact L268
    · exact L288
  · rcases j with ⟨⟩
    · exact L322

theorem L324 : ¬ le C (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 ((0 : Fin 2)) L323

theorem L325 : le (add A (neg (neg zero))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L270
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L326 : ¬ le (add (nat 5) zero) (add A (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L325

theorem L327 : le (add A (neg (neg zero))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L272
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L326

theorem L328 : ¬ le (add (nat 6) star) (add A (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L327

theorem L329 : le (add A (neg (neg (nat 1)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L274
    · exact L326
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L330 : ¬ le (add (nat 6) zero) (add A (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L329

theorem L331 : le (add A (neg (neg (nat 1)))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L276
    · exact L328
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L330

theorem L332 : ¬ le (add (nat 7) star) (add A (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L331

theorem L333 : le (add A (neg (neg (nat 2)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L278
    · exact L330
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L334 : ¬ le (add (nat 7) zero) (add A (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L333

theorem L335 : le (add A (neg (neg (nat 2)))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L280
    · exact L332
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L334

theorem L336 : ¬ le eight_star (add A (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L335

theorem L337 : le (add A (neg (neg (nat 3)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L282
    · exact L334
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L338 : ¬ le (add (nat 8) zero) (add A (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L337

theorem L339 : le (add A (neg (neg (nat 3)))) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L284
    · exact L336
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L338

theorem L340 : ¬ le C0 (add A (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L339

theorem L341 : ¬ le (add A (neg (neg (nat 4)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L311

theorem L342 : le (add (neg (nat 1)) (neg (neg zero))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L343 : ¬ le zero (add (neg (nat 2)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L342

theorem L344 : le (add (neg (nat 2)) (neg (neg (nat 1)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L343
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L345 : ¬ le zero (add (neg (nat 3)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L344

theorem L346 : le (add (neg (nat 3)) (neg (neg (nat 2)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L345
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L347 : ¬ le zero (add (neg (nat 4)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L346

theorem L348 : le (add (neg (nat 4)) (neg (neg (nat 3)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L347
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L349 : ¬ le star (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L348

theorem L350 : le zero (add (neg zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L351 : ¬ le (add (neg zero) (neg (neg (nat 1)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L350

theorem L352 : le zero (add (neg (nat 1)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L351

theorem L353 : ¬ le (add (neg (nat 1)) (neg (neg (nat 2)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L352

theorem L354 : le zero (add (neg (nat 2)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L353

theorem L355 : ¬ le (add (neg (nat 2)) (neg (neg (nat 3)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L354

theorem L356 : le zero (add (neg (nat 3)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L355

theorem L357 : ¬ le (add (neg (nat 3)) (neg (neg (nat 4)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L356

theorem L358 : le zero (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L357

theorem L359 : ¬ le (add (neg (nat 4)) (neg (neg (nat 4)))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L358

theorem L360 : le star (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L341
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L359

theorem L361 : ¬ le (add A (neg (neg (nat 4)))) C0 := by
  rw [le_iff]
  intro h
  exact h.2 (()) L360

theorem L362 : ¬ le C1 (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L287

theorem L363 : ¬ le C1 (add A (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L339

theorem L364 : le (add (neg zero) (neg (neg zero))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L365 : ¬ le zero (add (neg (nat 1)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L364

theorem L366 : le (add (neg (nat 1)) (neg (neg (nat 1)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L365
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L367 : ¬ le zero (add (neg (nat 2)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L366

theorem L368 : le (add (neg (nat 2)) (neg (neg (nat 2)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L367
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L369 : ¬ le zero (add (neg (nat 3)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L368

theorem L370 : le (add (neg (nat 3)) (neg (neg (nat 3)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L369
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L371 : ¬ le zero (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L370

theorem L372 : le (add (neg (nat 4)) (neg (neg (nat 4)))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L371
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L373 : ¬ le zero (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L372

theorem L374 : le (add A (neg (neg (nat 4)))) C1 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L362
    · exact L363
  · rcases j with ⟨⟩
    · exact L373

theorem L375 : ¬ le C (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 ((1 : Fin 2)) L374

theorem L376 : le (add (add zero zero) (neg (nat 1))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L377 : ¬ le zero (add (add zero zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L376

theorem L378 : le (add (add (nat 1) zero) (neg (nat 2))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L377
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L379 : ¬ le zero (add (add (nat 1) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L378

theorem L380 : le (add (add (nat 2) zero) (neg (nat 3))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L379
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L381 : ¬ le zero (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L380

theorem L382 : le (add (add (nat 3) zero) (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L381
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L383 : ¬ le zero (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L382

theorem L384 : le zero (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L385 : ¬ le (add (add (nat 4) zero) (neg B)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L384

theorem L386 : ¬ le zero (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L382

theorem L387 : le zero (add (add zero zero) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L388 : ¬ le (add (add (nat 1) zero) (neg zero)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L387

theorem L389 : le zero (add (add (nat 1) zero) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L388

theorem L390 : ¬ le (add (add (nat 2) zero) (neg (nat 1))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L389

theorem L391 : le zero (add (add (nat 2) zero) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L390

theorem L392 : ¬ le (add (add (nat 3) zero) (neg (nat 2))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L391

theorem L393 : le zero (add (add (nat 3) zero) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L392

theorem L394 : ¬ le (add (add (nat 4) zero) (neg (nat 3))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L393

theorem L395 : le zero (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L394

theorem L396 : ¬ le (add four_star (neg (nat 4))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L395

theorem L397 : le zero (add four_star (neg B)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L385
    · exact L396

theorem L398 : ¬ le G zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L397

theorem L399 : ¬ le C2 (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L372

theorem L400 : le (neg (nat 8)) (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L401 : ¬ le (add (neg zero) (neg (neg (nat 2)))) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L400

theorem L402 : le (neg (nat 8)) (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L401

theorem L403 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L402

theorem L404 : le (neg (nat 8)) (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L403

theorem L405 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L404

theorem L406 : le (neg (nat 8)) (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L405

theorem L407 : ¬ le (add (neg (nat 3)) (neg B)) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L406

theorem L408 : le (add (neg zero) (neg zero)) (neg zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L409 : ¬ le (neg zero) (add (neg zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L408

theorem L410 : le (add (neg zero) (neg (nat 1))) (neg (nat 1)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L409

theorem L411 : ¬ le (neg (nat 1)) (add (neg zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L410

theorem L412 : le (add (neg zero) (neg (nat 2))) (neg (nat 2)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L411

theorem L413 : ¬ le (neg (nat 2)) (add (neg zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L412

theorem L414 : le (add (neg zero) (neg (nat 3))) (neg (nat 3)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L413

theorem L415 : ¬ le (neg (nat 3)) (add (neg zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L414

theorem L416 : le (add (neg zero) (neg (nat 4))) (neg (nat 4)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L415

theorem L417 : ¬ le (neg (nat 4)) (add (neg (nat 1)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L416

theorem L418 : le (add (neg (nat 1)) (neg (nat 4))) (neg (nat 5)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L417

theorem L419 : ¬ le (neg (nat 5)) (add (neg (nat 2)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L418

theorem L420 : le (add (neg (nat 2)) (neg (nat 4))) (neg (nat 6)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L419

theorem L421 : ¬ le (neg (nat 6)) (add (neg (nat 3)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L420

theorem L422 : le (add (neg (nat 3)) (neg (nat 4))) (neg (nat 7)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L421

theorem L423 : ¬ le (neg (nat 7)) (add (neg (nat 4)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L422

theorem L424 : le (add (neg (nat 4)) (neg (nat 4))) (neg (nat 8)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ⟨⟩
    · exact L423

theorem L425 : ¬ le (neg (nat 8)) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L424

theorem L426 : le (add (neg (nat 4)) (neg B)) C2 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L399
  · rcases j with ⟨⟩
    · exact L425

theorem L427 : ¬ le C2 G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L426

theorem L428 : ¬ le G star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L360

theorem L429 : ¬ le star (add (neg (nat 3)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L346

theorem L430 : ¬ le (add (neg (nat 3)) (neg (neg (nat 3)))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L356

theorem L431 : ¬ le star (add (neg (nat 2)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L344

theorem L432 : ¬ le (add (neg (nat 2)) (neg (neg (nat 2)))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L354

theorem L433 : ¬ le star (add (neg (nat 1)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L342

theorem L434 : ¬ le (add (neg (nat 1)) (neg (neg (nat 1)))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L352

theorem L435 : ¬ le (add (neg zero) (neg (neg zero))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L350

theorem L436 : le C3 (add (neg zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L435
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L437 : ¬ le (add (neg zero) (neg (neg (nat 1)))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L436

theorem L438 : le C3 (add (neg (nat 1)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L434
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L437

theorem L439 : ¬ le (add (neg (nat 1)) (neg (neg (nat 2)))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L438

theorem L440 : le C3 (add (neg (nat 2)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L432
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L439

theorem L441 : ¬ le (add (neg (nat 2)) (neg (neg (nat 3)))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L440

theorem L442 : le C3 (add (neg (nat 3)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L430
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L441

theorem L443 : ¬ le (add (neg (nat 3)) (neg (neg (nat 4)))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L442

theorem L444 : le C3 (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L359
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L443

theorem L445 : ¬ le (add (neg (nat 4)) (neg B)) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L444

theorem L446 : ¬ le C3 (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L321

theorem L447 : ¬ le (neg (nat 8)) (add A (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L424

theorem L448 : le (add A (neg (nat 4))) C3 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L446
  · rcases j with ⟨⟩
    · exact L447

theorem L449 : ¬ le C3 G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L448

theorem L450 : le G C := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L324
    · exact L375
  · revert j
    exact (Fin.forall_fin_two (p := fun (j : Fin 2) => ¬ le (PG.mR C j) G)).2 ⟨L427, L449⟩

theorem L451 : le (add zero zero) (add (add zero zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L452 : ¬ le (add (add zero zero) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L451

theorem L453 : le (add zero star) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L452
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L454 : ¬ le (add (add zero zero) (neg (neg (nat 2)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L453

theorem L455 : le (add (nat 1) zero) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L452
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L456 : ¬ le (add (add zero zero) (neg (neg (nat 2)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L455

theorem L457 : le (add (nat 1) star) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L454
    · exact L456
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L458 : ¬ le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L457

theorem L459 : le (add (nat 2) zero) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L456
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L460 : ¬ le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L459

theorem L461 : le (add (nat 2) star) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L458
    · exact L460
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L462 : ¬ le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L461

theorem L463 : le (add (nat 3) zero) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L460
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L464 : ¬ le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L463

theorem L465 : le (add (nat 3) star) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L462
    · exact L464
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L466 : ¬ le (add (add zero zero) (neg B)) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L465

theorem L467 : le (add (nat 4) zero) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L464
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L468 : ¬ le (add (add zero zero) (neg B)) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L467

theorem L469 : le (add (add zero zero) (neg (nat 4))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L470 : ¬ le (add (nat 4) zero) (add (add zero zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L469

theorem L471 : le (add (add zero zero) (neg (nat 4))) four_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L470

theorem L472 : ¬ le four_star (add (add zero zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L471

theorem L473 : ¬ le (add (add zero star) (neg (neg (nat 4)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L465

theorem L474 : ¬ le (add (add zero star) (neg (neg (nat 4)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L467

theorem L475 : ¬ le (add (add zero zero) (neg (neg zero))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L451

theorem L476 : le (add (add zero zero) (neg (neg zero))) (add (nat 1) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L477 : ¬ le (add (nat 1) star) (add (add zero zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L476

theorem L478 : ¬ le (add (add zero zero) (neg (neg (nat 1)))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L455

theorem L479 : ¬ le (add (nat 2) zero) (add (add zero zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L476

theorem L480 : le (add (add zero zero) (neg (neg (nat 1)))) (add (nat 2) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L479
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L481 : ¬ le (add (nat 2) star) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L480

theorem L482 : ¬ le (add (add zero zero) (neg (neg (nat 2)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L459

theorem L483 : ¬ le (add (nat 3) zero) (add (add zero zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L480

theorem L484 : le (add (add zero zero) (neg (neg (nat 2)))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L483
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L485 : ¬ le (add (nat 3) star) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L484

theorem L486 : ¬ le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L463

theorem L487 : ¬ le (add (nat 4) zero) (add (add zero zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L484

theorem L488 : le (add (add zero zero) (neg (neg (nat 3)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L487
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L489 : ¬ le four_star (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L488

theorem L490 : ¬ le (add (add zero zero) (neg (neg (nat 4)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L467

theorem L491 : le four_star (add (add zero star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L473
    · exact L474
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L490

theorem L492 : ¬ le (add (add zero star) (neg B)) four_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L491

theorem L493 : le (add (add zero zero) (neg (nat 4))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L494 : ¬ le (add (nat 5) zero) (add (add zero zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L493

theorem L495 : ¬ le (add (nat 5) zero) (add (add zero zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L488

theorem L496 : le (add (add zero zero) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L495
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L497 : ¬ le (add (nat 5) zero) (add (add zero star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L496

theorem L498 : le (add (add zero star) (neg B)) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L494
    · exact L497
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L499 : ¬ le (add (nat 5) star) (add (add zero star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L498

theorem L500 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L465

theorem L501 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L467

theorem L502 : le four_star (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L500
    · exact L501
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L503 : ¬ le (add (add (nat 1) zero) (neg B)) four_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L502

theorem L504 : le (add (nat 5) zero) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L501
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L505 : ¬ le (add (add (nat 1) zero) (neg B)) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L504

theorem L506 : ¬ le (add (nat 5) star) (add (add zero zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L471

theorem L507 : le (add (add (nat 1) zero) (neg (nat 4))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L470
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L508 : ¬ le (add (nat 5) zero) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L507

theorem L509 : le (add (add (nat 1) zero) (neg (nat 4))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L506
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L508

theorem L510 : ¬ le (add (nat 5) star) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L509

theorem L511 : ¬ le (add (add (nat 1) star) (neg (neg (nat 4)))) four_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L491

theorem L512 : ¬ le (add (add (nat 1) star) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L504

theorem L513 : ¬ le (add (nat 5) star) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L496

theorem L514 : ¬ le (add (add (nat 1) zero) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L451

theorem L515 : le (add (nat 1) zero) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L514
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L516 : ¬ le (add (add (nat 1) zero) (neg (neg zero))) (add (nat 1) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L515

theorem L517 : le (add (add (nat 1) zero) (neg (neg zero))) (add (nat 2) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L479
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L518 : ¬ le (add (nat 2) star) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L517

theorem L519 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L455

theorem L520 : le (add (nat 2) zero) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L519
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L521 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L520

theorem L522 : ¬ le (add (nat 3) zero) (add (add (nat 1) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L517

theorem L523 : le (add (add (nat 1) zero) (neg (neg (nat 1)))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L483
    · exact L522
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L524 : ¬ le (add (nat 3) star) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L523

theorem L525 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L459

theorem L526 : le (add (nat 3) zero) (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L525
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L527 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L526

theorem L528 : ¬ le (add (nat 4) zero) (add (add (nat 1) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L523

theorem L529 : le (add (add (nat 1) zero) (neg (neg (nat 2)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L487
    · exact L528
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L530 : ¬ le four_star (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L529

theorem L531 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 3)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L463

theorem L532 : le (add (nat 4) zero) (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L531
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L533 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 3)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L532

theorem L534 : ¬ le (add (nat 5) zero) (add (add (nat 1) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L529

theorem L535 : le (add (add (nat 1) zero) (neg (neg (nat 3)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L495
    · exact L534
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L536 : ¬ le (add (nat 5) star) (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L535

theorem L537 : ¬ le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L504

theorem L538 : le (add (nat 5) star) (add (add (nat 1) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L511
    · exact L512
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L537

theorem L539 : ¬ le (add (add (nat 1) star) (neg B)) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L538

theorem L540 : ¬ le (add (nat 6) zero) (add (add zero star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L498

theorem L541 : ¬ le (add (nat 6) zero) (add (add zero zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L493

theorem L542 : le (add (add (nat 1) zero) (neg (nat 4))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L541
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L543 : ¬ le (add (nat 6) zero) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L542

theorem L544 : ¬ le (add (nat 6) zero) (add (add zero zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L496

theorem L545 : ¬ le (add (nat 6) zero) (add (add (nat 1) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L535

theorem L546 : le (add (add (nat 1) zero) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L544
    · exact L545
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L547 : ¬ le (add (nat 6) zero) (add (add (nat 1) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L546

theorem L548 : le (add (add (nat 1) star) (neg B)) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L540
    · exact L543
    · exact L547
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L549 : ¬ le (add (nat 6) star) (add (add (nat 1) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L548

theorem L550 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 4)))) four_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L502

theorem L551 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L504

theorem L552 : le (add (nat 5) star) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L550
    · exact L551
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L553 : ¬ le (add (add (nat 2) zero) (neg B)) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L552

theorem L554 : le (add (nat 6) zero) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L551
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L555 : ¬ le (add (add (nat 2) zero) (neg B)) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L554

theorem L556 : ¬ le (add (nat 6) star) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L509

theorem L557 : le (add (add (nat 2) zero) (neg (nat 4))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L508
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L558 : ¬ le (add (nat 6) zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L557

theorem L559 : le (add (add (nat 2) zero) (neg (nat 4))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L556
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L558

theorem L560 : ¬ le (add (nat 6) star) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L559

theorem L561 : ¬ le (add (add (nat 2) star) (neg (neg (nat 4)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L538

theorem L562 : ¬ le (add (add (nat 2) star) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L554

theorem L563 : ¬ le (add (nat 6) star) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L546

theorem L564 : ¬ le (add (add (nat 2) zero) (neg (neg zero))) (add (nat 1) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L515

theorem L565 : le (add (nat 2) zero) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L564
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L566 : ¬ le (add (add (nat 2) zero) (neg (neg zero))) (add (nat 2) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L565

theorem L567 : le (add (add (nat 2) zero) (neg (neg zero))) (add (nat 3) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L522
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L568 : ¬ le (add (nat 3) star) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L567

theorem L569 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L520

theorem L570 : le (add (nat 3) zero) (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L569
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L571 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L570

theorem L572 : ¬ le (add (nat 4) zero) (add (add (nat 2) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L567

theorem L573 : le (add (add (nat 2) zero) (neg (neg (nat 1)))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L528
    · exact L572
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L574 : ¬ le four_star (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L573

theorem L575 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 2)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L526

theorem L576 : le (add (nat 4) zero) (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L575
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L577 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 2)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L576

theorem L578 : ¬ le (add (nat 5) zero) (add (add (nat 2) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L573

theorem L579 : le (add (add (nat 2) zero) (neg (neg (nat 2)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L534
    · exact L578
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L580 : ¬ le (add (nat 5) star) (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L579

theorem L581 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 3)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L532

theorem L582 : le (add (nat 5) zero) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L581
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L583 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 3)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L582

theorem L584 : ¬ le (add (nat 6) zero) (add (add (nat 2) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L579

theorem L585 : le (add (add (nat 2) zero) (neg (neg (nat 3)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L545
    · exact L584
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L586 : ¬ le (add (nat 6) star) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L585

theorem L587 : ¬ le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L554

theorem L588 : le (add (nat 6) star) (add (add (nat 2) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L561
    · exact L562
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L587

theorem L589 : ¬ le (add (add (nat 2) star) (neg B)) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L588

theorem L590 : ¬ le (add (nat 7) zero) (add (add (nat 1) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L548

theorem L591 : ¬ le (add (nat 7) zero) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L542

theorem L592 : le (add (add (nat 2) zero) (neg (nat 4))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L591
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L593 : ¬ le (add (nat 7) zero) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L592

theorem L594 : ¬ le (add (nat 7) zero) (add (add (nat 1) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L546

theorem L595 : ¬ le (add (nat 7) zero) (add (add (nat 2) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L585

theorem L596 : le (add (add (nat 2) zero) (neg (neg (nat 4)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L594
    · exact L595
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L597 : ¬ le (add (nat 7) zero) (add (add (nat 2) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L596

theorem L598 : le (add (add (nat 2) star) (neg B)) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L590
    · exact L593
    · exact L597
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L599 : ¬ le (add (nat 7) star) (add (add (nat 2) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L598

theorem L600 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L552

theorem L601 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L554

theorem L602 : le (add (nat 6) star) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L600
    · exact L601
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L603 : ¬ le (add (add (nat 3) zero) (neg B)) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L602

theorem L604 : le (add (nat 7) zero) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L601
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L605 : ¬ le (add (add (nat 3) zero) (neg B)) (add (nat 7) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L604

theorem L606 : ¬ le (add (nat 7) star) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L559

theorem L607 : le (add (add (nat 3) zero) (neg (nat 4))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L558
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L608 : ¬ le (add (nat 7) zero) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L607

theorem L609 : le (add (add (nat 3) zero) (neg (nat 4))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L606
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L608

theorem L610 : ¬ le (add (nat 7) star) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L609

theorem L611 : ¬ le (add (add (nat 3) star) (neg (neg (nat 4)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L588

theorem L612 : ¬ le (add (add (nat 3) star) (neg (neg (nat 4)))) (add (nat 7) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L604

theorem L613 : ¬ le (add (nat 7) star) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L596

theorem L614 : ¬ le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 2) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L565

theorem L615 : le (add (nat 3) zero) (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L614
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L616 : ¬ le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 3) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L615

theorem L617 : le (add (add (nat 3) zero) (neg (neg zero))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L572
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L618 : ¬ le four_star (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L617

theorem L619 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 1)))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L570

theorem L620 : le (add (nat 4) zero) (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L619
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L621 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 1)))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L620

theorem L622 : ¬ le (add (nat 5) zero) (add (add (nat 3) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L617

theorem L623 : le (add (add (nat 3) zero) (neg (neg (nat 1)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L578
    · exact L622
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L624 : ¬ le (add (nat 5) star) (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L623

theorem L625 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 2)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L576

theorem L626 : le (add (nat 5) zero) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L625
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L627 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 2)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L626

theorem L628 : ¬ le (add (nat 6) zero) (add (add (nat 3) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L623

theorem L629 : le (add (add (nat 3) zero) (neg (neg (nat 2)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L584
    · exact L628
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L630 : ¬ le (add (nat 6) star) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L629

theorem L631 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L582

theorem L632 : le (add (nat 6) zero) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L631
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L633 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L632

theorem L634 : ¬ le (add (nat 7) zero) (add (add (nat 3) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L629

theorem L635 : le (add (add (nat 3) zero) (neg (neg (nat 3)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L595
    · exact L634
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L636 : ¬ le (add (nat 7) star) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L635

theorem L637 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L604

theorem L638 : le (add (nat 7) star) (add (add (nat 3) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L611
    · exact L612
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L637

theorem L639 : ¬ le (add (add (nat 3) star) (neg B)) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L638

theorem L640 : ¬ le (add (nat 8) zero) (add (add (nat 2) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L598

theorem L641 : ¬ le (add (nat 8) zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L592

theorem L642 : le (add (add (nat 3) zero) (neg (nat 4))) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L641
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L643 : ¬ le (add (nat 8) zero) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L642

theorem L644 : ¬ le (add (nat 8) zero) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L596

theorem L645 : ¬ le (add (nat 8) zero) (add (add (nat 3) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L635

theorem L646 : le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L644
    · exact L645
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L647 : ¬ le (add (nat 8) zero) (add (add (nat 3) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L646

theorem L648 : le (add (add (nat 3) star) (neg B)) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|⟨⟩)
    · exact L640
    · exact L643
    · exact L647
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L649 : ¬ le eight_star (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L648

theorem L650 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L602

theorem L651 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add (nat 7) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L604

theorem L652 : le (add (nat 7) star) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L650
    · exact L651
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L653 : ¬ le (add (add (nat 4) zero) (neg B)) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L652

theorem L654 : le (add (nat 8) zero) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L651
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L655 : ¬ le (add (add (nat 4) zero) (neg B)) (add (nat 8) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L654

theorem L656 : ¬ le eight_star (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L609

theorem L657 : le (add (add (nat 4) zero) (neg (nat 4))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L608
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L658 : ¬ le (add (nat 8) zero) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L657

theorem L659 : le (add (add (nat 4) zero) (neg (nat 4))) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L656
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L658

theorem L660 : ¬ le eight_star (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L659

theorem L661 : ¬ le (add four_star (neg (neg (nat 4)))) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L638

theorem L662 : ¬ le (add four_star (neg (neg (nat 4)))) (add (nat 8) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L654

theorem L663 : ¬ le eight_star (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L646

theorem L664 : ¬ le (add (add (nat 4) zero) (neg (neg zero))) (add (nat 3) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L615

theorem L665 : le (add (nat 4) zero) (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L664
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L666 : ¬ le (add (add (nat 4) zero) (neg (neg zero))) four_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L665

theorem L667 : le (add (add (nat 4) zero) (neg (neg zero))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L622
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L668 : ¬ le (add (nat 5) star) (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L667

theorem L669 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 1)))) (add (nat 4) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L620

theorem L670 : le (add (nat 5) zero) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L669
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L671 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 1)))) (add (nat 5) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L670

theorem L672 : ¬ le (add (nat 6) zero) (add (add (nat 4) zero) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L667

theorem L673 : le (add (add (nat 4) zero) (neg (neg (nat 1)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L628
    · exact L672
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L674 : ¬ le (add (nat 6) star) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L673

theorem L675 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 5) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L626

theorem L676 : le (add (nat 6) zero) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L675
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L677 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 6) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L676

theorem L678 : ¬ le (add (nat 7) zero) (add (add (nat 4) zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L673

theorem L679 : le (add (add (nat 4) zero) (neg (neg (nat 2)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L634
    · exact L678
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L680 : ¬ le (add (nat 7) star) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L679

theorem L681 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 6) zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L632

theorem L682 : le (add (nat 7) zero) (add (add (nat 4) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L681
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L683 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 7) star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L682

theorem L684 : ¬ le (add (nat 8) zero) (add (add (nat 4) zero) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L679

theorem L685 : le (add (add (nat 4) zero) (neg (neg (nat 3)))) (add (nat 8) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L645
    · exact L684
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L686 : ¬ le eight_star (add (add (nat 4) zero) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L685

theorem L687 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) eight_star := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L654

theorem L688 : le eight_star (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L661
    · exact L662
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L687

theorem L689 : ¬ le (add four_star (neg B)) eight_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L688

theorem L690 : le (add (add zero zero) (neg B)) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L513
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L494

theorem L691 : ¬ le (add (nat 6) star) (add (add zero zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L690

theorem L692 : le (add (add (nat 1) zero) (neg B)) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L691
    · exact L563
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L543

theorem L693 : ¬ le (add (nat 7) star) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L692

theorem L694 : le (add (add (nat 2) zero) (neg B)) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L693
    · exact L613
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L593

theorem L695 : ¬ le eight_star (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L694

theorem L696 : le (add (add (nat 3) zero) (neg B)) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L695
    · exact L663
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L643

theorem L697 : ¬ le C0 (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L696

theorem L698 : le C0 (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L687
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L699 : ¬ le (add (add (nat 4) zero) (neg B)) C0 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L698

theorem L700 : le (add (add zero star) (neg (nat 4))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L470
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L701 : ¬ le (add (nat 5) zero) (add (add zero star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L700

theorem L702 : le (add (add zero star) (neg (nat 4))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L506
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L701

theorem L703 : ¬ le (add (nat 6) star) (add (add zero star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L702

theorem L704 : le (add (add (nat 1) star) (neg (nat 4))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L701
    · exact L508
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L705 : ¬ le (add (nat 6) zero) (add (add (nat 1) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L704

theorem L706 : le (add (add (nat 1) star) (neg (nat 4))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L703
    · exact L556
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L705

theorem L707 : ¬ le (add (nat 7) star) (add (add (nat 1) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L706

theorem L708 : le (add (add (nat 2) star) (neg (nat 4))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L705
    · exact L558
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L709 : ¬ le (add (nat 7) zero) (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L708

theorem L710 : le (add (add (nat 2) star) (neg (nat 4))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L707
    · exact L606
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L709

theorem L711 : ¬ le eight_star (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L710

theorem L712 : le (add (add (nat 3) star) (neg (nat 4))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L709
    · exact L608
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L713 : ¬ le (add (nat 8) zero) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L712

theorem L714 : le (add (add (nat 3) star) (neg (nat 4))) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L711
    · exact L656
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L713

theorem L715 : ¬ le C0 (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L714

theorem L716 : ¬ le C0 (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L659

theorem L717 : ¬ le star (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L382

theorem L718 : ¬ le (add (add (nat 4) zero) (neg (nat 4))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L395

theorem L719 : ¬ le zero (add (add (nat 2) star) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L380

theorem L720 : ¬ le (add (add (nat 3) star) (neg (nat 3))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L393

theorem L721 : ¬ le star (add (add (nat 2) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L380

theorem L722 : ¬ le (add (add (nat 3) zero) (neg (nat 3))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L393

theorem L723 : ¬ le zero (add (add (nat 1) star) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L378

theorem L724 : ¬ le (add (add (nat 2) star) (neg (nat 2))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L391

theorem L725 : ¬ le star (add (add (nat 1) zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L378

theorem L726 : ¬ le (add (add (nat 2) zero) (neg (nat 2))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L391

theorem L727 : ¬ le zero (add (add zero star) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L376

theorem L728 : ¬ le (add (add (nat 1) star) (neg (nat 1))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L389

theorem L729 : ¬ le star (add (add zero zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L376

theorem L730 : ¬ le (add (add (nat 1) zero) (neg (nat 1))) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L389

theorem L731 : ¬ le (add (add zero star) (neg zero)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L387

theorem L732 : ¬ le (add (add zero zero) (neg zero)) star := by
  rw [le_iff]
  intro h
  exact h.2 (()) L387

theorem L733 : le star (add (add zero star) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L731
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L732

theorem L734 : ¬ le (add (add (nat 1) star) (neg zero)) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L733

theorem L735 : le star (add (add (nat 1) star) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L728
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L730
    · exact L734

theorem L736 : ¬ le (add (add (nat 2) star) (neg (nat 1))) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L735

theorem L737 : le star (add (add (nat 2) star) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L724
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L726
    · exact L736

theorem L738 : ¬ le (add (add (nat 3) star) (neg (nat 2))) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L737

theorem L739 : le star (add (add (nat 3) star) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L720
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L722
    · exact L738

theorem L740 : ¬ le (add four_star (neg (nat 3))) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L739

theorem L741 : le star (add four_star (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L396
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L718
    · exact L740

theorem L742 : ¬ le (add four_star (neg (nat 4))) C0 := by
  rw [le_iff]
  intro h
  exact h.2 (()) L741

theorem L743 : le C0 (add four_star (neg B)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L689
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L699
    · exact L742

theorem L744 : ¬ le G C0 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L743

theorem L745 : ¬ le C1 (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L696

theorem L746 : le C1 (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L687
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L747 : ¬ le (add (add (nat 4) zero) (neg B)) C1 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L746

theorem L748 : ¬ le C1 (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L714

theorem L749 : ¬ le C1 (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L659

theorem L750 : le (add four_star (neg (nat 4))) C1 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L748
    · exact L749
  · rcases j with ⟨⟩
    · exact L320

theorem L751 : ¬ le C1 (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L750

theorem L752 : ¬ le (add A (neg (neg (nat 4)))) eight_star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L688

theorem L753 : le (add (neg (nat 4)) (neg (neg zero))) (add (nat 4) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L754 : ¬ le (add (nat 5) zero) (add (neg (nat 4)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L753

theorem L755 : le (add (neg (nat 4)) (neg (neg zero))) (add (nat 5) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L754

theorem L756 : ¬ le (add (nat 6) star) (add (neg (nat 4)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L755

theorem L757 : le (add (neg (nat 4)) (neg (neg (nat 1)))) (add (nat 5) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L754
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L758 : ¬ le (add (nat 6) zero) (add (neg (nat 4)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L757

theorem L759 : le (add (neg (nat 4)) (neg (neg (nat 1)))) (add (nat 6) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L756
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L758

theorem L760 : ¬ le (add (nat 7) star) (add (neg (nat 4)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L759

theorem L761 : le (add (neg (nat 4)) (neg (neg (nat 2)))) (add (nat 6) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L758
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L762 : ¬ le (add (nat 7) zero) (add (neg (nat 4)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L761

theorem L763 : le (add (neg (nat 4)) (neg (neg (nat 2)))) (add (nat 7) star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L760
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L762

theorem L764 : ¬ le eight_star (add (neg (nat 4)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L763

theorem L765 : le (add (neg (nat 4)) (neg (neg (nat 3)))) (add (nat 7) zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L762
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L766 : ¬ le (add (nat 8) zero) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L765

theorem L767 : le (add (neg (nat 4)) (neg (neg (nat 3)))) eight_star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L764
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L766

theorem L768 : ¬ le C1 (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L767

theorem L769 : ¬ le (add (neg (nat 4)) (neg (neg (nat 4)))) C1 := by
  rw [le_iff]
  intro h
  exact h.2 (()) L358

theorem L770 : le C1 (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L752
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L769

theorem L771 : ¬ le G C1 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L770

theorem L772 : ¬ le C0 (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L767

theorem L773 : ¬ le star (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L372

theorem L774 : le (add (neg (nat 4)) (neg (neg (nat 4)))) C0 := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L772
  · rcases j with ⟨⟩
    · exact L773

theorem L775 : ¬ le C (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 ((0 : Fin 2)) L774

theorem L776 : ¬ le (add (neg (nat 4)) (neg B)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L358

theorem L777 : le C2 (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L351
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L778 : ¬ le (add (neg zero) (neg (neg (nat 2)))) C2 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L777

theorem L779 : le C2 (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L353
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L778

theorem L780 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) C2 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L779

theorem L781 : le C2 (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L355
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L780

theorem L782 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) C2 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L781

theorem L783 : le C2 (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L357
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L782

theorem L784 : ¬ le (add (neg (nat 3)) (neg B)) C2 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L783

theorem L785 : le (neg zero) (add (neg zero) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L786 : ¬ le (add (neg zero) (neg zero)) (neg (nat 1)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L785

theorem L787 : le (neg (nat 1)) (add (neg zero) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L786

theorem L788 : ¬ le (add (neg zero) (neg (nat 1))) (neg (nat 2)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L787

theorem L789 : le (neg (nat 2)) (add (neg zero) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L788

theorem L790 : ¬ le (add (neg zero) (neg (nat 2))) (neg (nat 3)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L789

theorem L791 : le (neg (nat 3)) (add (neg zero) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L790

theorem L792 : ¬ le (add (neg zero) (neg (nat 3))) (neg (nat 4)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L791

theorem L793 : le (neg (nat 4)) (add (neg zero) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L792

theorem L794 : ¬ le (add (neg zero) (neg (nat 4))) (neg (nat 5)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L793

theorem L795 : le (neg (nat 1)) (add (neg (nat 1)) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L786

theorem L796 : ¬ le (add (neg (nat 1)) (neg zero)) (neg (nat 2)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L795

theorem L797 : le (neg (nat 2)) (add (neg (nat 1)) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L788
    · exact L796

theorem L798 : ¬ le (add (neg (nat 1)) (neg (nat 1))) (neg (nat 3)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L797

theorem L799 : le (neg (nat 3)) (add (neg (nat 1)) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L790
    · exact L798

theorem L800 : ¬ le (add (neg (nat 1)) (neg (nat 2))) (neg (nat 4)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L799

theorem L801 : le (neg (nat 4)) (add (neg (nat 1)) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L792
    · exact L800

theorem L802 : ¬ le (add (neg (nat 1)) (neg (nat 3))) (neg (nat 5)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L801

theorem L803 : le (neg (nat 5)) (add (neg (nat 1)) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L794
    · exact L802

theorem L804 : ¬ le (add (neg (nat 1)) (neg (nat 4))) (neg (nat 6)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L803

theorem L805 : le (neg (nat 2)) (add (neg (nat 2)) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L796

theorem L806 : ¬ le (add (neg (nat 2)) (neg zero)) (neg (nat 3)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L805

theorem L807 : le (neg (nat 3)) (add (neg (nat 2)) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L798
    · exact L806

theorem L808 : ¬ le (add (neg (nat 2)) (neg (nat 1))) (neg (nat 4)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L807

theorem L809 : le (neg (nat 4)) (add (neg (nat 2)) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L800
    · exact L808

theorem L810 : ¬ le (add (neg (nat 2)) (neg (nat 2))) (neg (nat 5)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L809

theorem L811 : le (neg (nat 5)) (add (neg (nat 2)) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L802
    · exact L810

theorem L812 : ¬ le (add (neg (nat 2)) (neg (nat 3))) (neg (nat 6)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L811

theorem L813 : le (neg (nat 6)) (add (neg (nat 2)) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L804
    · exact L812

theorem L814 : ¬ le (add (neg (nat 2)) (neg (nat 4))) (neg (nat 7)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L813

theorem L815 : le (neg (nat 3)) (add (neg (nat 3)) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L806

theorem L816 : ¬ le (add (neg (nat 3)) (neg zero)) (neg (nat 4)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L815

theorem L817 : le (neg (nat 4)) (add (neg (nat 3)) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L808
    · exact L816

theorem L818 : ¬ le (add (neg (nat 3)) (neg (nat 1))) (neg (nat 5)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L817

theorem L819 : le (neg (nat 5)) (add (neg (nat 3)) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L810
    · exact L818

theorem L820 : ¬ le (add (neg (nat 3)) (neg (nat 2))) (neg (nat 6)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L819

theorem L821 : le (neg (nat 6)) (add (neg (nat 3)) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L812
    · exact L820

theorem L822 : ¬ le (add (neg (nat 3)) (neg (nat 3))) (neg (nat 7)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L821

theorem L823 : le (neg (nat 7)) (add (neg (nat 3)) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L814
    · exact L822

theorem L824 : ¬ le (add (neg (nat 3)) (neg (nat 4))) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L823

theorem L825 : le (neg (nat 4)) (add (neg (nat 4)) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L816

theorem L826 : ¬ le (add (neg (nat 4)) (neg zero)) (neg (nat 5)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L825

theorem L827 : le (neg (nat 5)) (add (neg (nat 4)) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L818
    · exact L826

theorem L828 : ¬ le (add (neg (nat 4)) (neg (nat 1))) (neg (nat 6)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L827

theorem L829 : le (neg (nat 6)) (add (neg (nat 4)) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L820
    · exact L828

theorem L830 : ¬ le (add (neg (nat 4)) (neg (nat 2))) (neg (nat 7)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L829

theorem L831 : le (neg (nat 7)) (add (neg (nat 4)) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L822
    · exact L830

theorem L832 : ¬ le (add (neg (nat 4)) (neg (nat 3))) (neg (nat 8)) := by
  rw [le_iff]
  intro h
  exact h.2 (()) L831

theorem L833 : le (neg (nat 8)) (add (neg (nat 4)) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|⟨⟩)
    · exact L824
    · exact L832

theorem L834 : ¬ le (add (neg (nat 4)) (neg (nat 4))) C2 := by
  rw [le_iff]
  intro h
  exact h.2 (()) L833

theorem L835 : le C2 (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L776
  · rcases j with (⟨⟩|⟨⟩)
    · exact L784
    · exact L834

theorem L836 : ¬ le (add (neg (nat 4)) (neg B)) C := by
  rw [le_iff]
  intro h
  exact h.2 ((0 : Fin 2)) L835

theorem L837 : ¬ le C (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 ((1 : Fin 2)) L750

theorem L838 : le (add A (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L320
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L839 : ¬ le C2 (add A (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (()) L838

theorem L840 : ¬ le (add A (neg (nat 4))) star := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L741

theorem L841 : ¬ le (add (neg (nat 4)) (neg (nat 4))) C3 := by
  rw [le_iff]
  intro h
  exact h.2 (()) L833

theorem L842 : le C3 (add (add zero zero) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L732
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L843 : ¬ le (add (add (nat 1) zero) (neg zero)) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L842

theorem L844 : le C3 (add (add (nat 1) zero) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L730
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L843

theorem L845 : ¬ le (add (add (nat 2) zero) (neg (nat 1))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L844

theorem L846 : le C3 (add (add (nat 2) zero) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L726
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L845

theorem L847 : ¬ le (add (add (nat 3) zero) (neg (nat 2))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L846

theorem L848 : le C3 (add (add (nat 3) zero) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L722
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L847

theorem L849 : ¬ le (add (add (nat 4) zero) (neg (nat 3))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L848

theorem L850 : le C3 (add (add (nat 1) star) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L734
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L843

theorem L851 : ¬ le (add (add (nat 2) star) (neg zero)) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L850

theorem L852 : le C3 (add (add (nat 2) star) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L736
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L845
    · exact L851

theorem L853 : ¬ le (add (add (nat 3) star) (neg (nat 1))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L852

theorem L854 : le C3 (add (add (nat 3) star) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L738
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L847
    · exact L853

theorem L855 : ¬ le (add four_star (neg (nat 2))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L854

theorem L856 : le C3 (add four_star (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L740
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L849
    · exact L855

theorem L857 : ¬ le (add A (neg (nat 3))) C3 := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L856

theorem L858 : le C3 (add A (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ⟨⟩
    · exact L840
  · rcases j with (⟨⟩|⟨⟩)
    · exact L841
    · exact L857

theorem L859 : ¬ le (add A (neg (nat 4))) C := by
  rw [le_iff]
  intro h
  exact h.2 ((1 : Fin 2)) L858

theorem L860 : le C G := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · revert i
    exact (Fin.forall_fin_two (p := fun (i : Fin 2) => ¬ le G (PG.mL C i))).2 ⟨L744, L771⟩
  · rcases j with (⟨⟩|⟨⟩)
    · exact L836
    · exact L859

theorem L861 : ¬ le zero G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L838

theorem L862 : le zero (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L863 : ¬ le (add (neg zero) (neg (neg (nat 2)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L862

theorem L864 : le zero (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L863

theorem L865 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L864

theorem L866 : le zero (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L865

theorem L867 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L866

theorem L868 : le zero (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with e1
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L867

theorem L869 : ¬ le (add (neg (nat 3)) (neg B)) zero := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L868

theorem L870 : le (add (neg (nat 4)) (neg (nat 4))) zero := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with e1
    all_goals try exact Empty.elim ‹Empty›

theorem L871 : ¬ le zero (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L870

theorem L872 : le (add (neg (nat 4)) (neg B)) star := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L773
  · rcases j with ⟨⟩
    · exact L871

theorem L873 : ¬ le star G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L872

theorem L874 : le (add (add zero zero) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L875 : ¬ le (add zero zero) (add (add zero zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L874

theorem L876 : le (add (add (nat 1) zero) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L875
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L877 : ¬ le (add zero zero) (add (add (nat 1) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L876

theorem L878 : le (add zero zero) (add (add (nat 2) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L879 : ¬ le (add (add (nat 2) zero) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L878

theorem L880 : ¬ le (add zero zero) (add (add (nat 1) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L876

theorem L881 : le (add (add zero zero) (neg (nat 1))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L882 : ¬ le (add zero zero) (add (add zero zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L881

theorem L883 : le (add (add (nat 1) zero) (neg (nat 2))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L882
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L884 : ¬ le (add zero zero) (add (add (nat 1) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L883

theorem L885 : le (add (add (nat 2) zero) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L884
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L886 : ¬ le (add zero zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L885

theorem L887 : le (add (add (nat 2) star) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L880
    · exact L886
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L888 : ¬ le (add zero zero) (add (add (nat 2) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L887

theorem L889 : le (add (add (nat 3) zero) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L886
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L890 : ¬ le (add zero zero) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L889

theorem L891 : ¬ le (add (add (nat 3) zero) (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L878

theorem L892 : le (add zero zero) (add (add (nat 3) star) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L891

theorem L893 : ¬ le (add (add (nat 3) star) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L892

theorem L894 : ¬ le (add zero up) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L876

theorem L895 : le (add (add zero zero) (neg (nat 2))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L896 : ¬ le (add zero zero) (add (add zero zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L895

theorem L897 : le (add (add (nat 1) zero) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L896
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L898 : ¬ le (add zero zero) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L897

theorem L899 : le (add (add (nat 2) zero) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L898
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L900 : ¬ le (add zero star) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L899

theorem L901 : le (add (add (nat 2) zero) (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L894
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L900

theorem L902 : ¬ le (add zero up) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L901

theorem L903 : le (add zero up) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L891
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L904 : ¬ le (add (add (nat 3) zero) (neg B)) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L903

theorem L905 : ¬ le (add zero up) (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L887

theorem L906 : ¬ le (add zero up) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L889

theorem L907 : ¬ le (add zero zero) (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L899

theorem L908 : le (add (add zero zero) (neg zero)) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L909 : ¬ le (add zero zero) (add (add zero zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L908

theorem L910 : le (add (add (nat 1) zero) (neg (nat 1))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L909
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L911 : ¬ le (add zero zero) (add (add (nat 1) zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L910

theorem L912 : le (add (add (nat 2) zero) (neg (nat 2))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L911
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L913 : ¬ le (add zero zero) (add (add (nat 2) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L912

theorem L914 : le (add (add (nat 3) zero) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L913
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L915 : ¬ le (add zero zero) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L914

theorem L916 : le (add (add (nat 3) star) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L907
    · exact L915
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L917 : ¬ le (add zero star) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L916

theorem L918 : le (add (add (nat 3) star) (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L905
    · exact L906
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L917

theorem L919 : ¬ le (add zero up) (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L918

theorem L920 : le (add zero zero) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L921 : ¬ le (add (add (nat 4) zero) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L920

theorem L922 : le (add (add (nat 4) zero) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L915
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L923 : ¬ le (add zero star) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L922

theorem L924 : le (add (add (nat 4) zero) (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L906
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L923

theorem L925 : ¬ le (add zero up) (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L924

theorem L926 : ¬ le (add four_star (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L892

theorem L927 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L903

theorem L928 : le (add zero up) (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L926
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L927

theorem L929 : ¬ le (add four_star (neg B)) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L928

theorem L930 : ¬ le (add up zero) (add (add (nat 1) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L876

theorem L931 : ¬ le (add star zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L899

theorem L932 : le (add (add (nat 2) zero) (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L930
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L931

theorem L933 : ¬ le (add up zero) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L932

theorem L934 : le (add up zero) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L891
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L935 : ¬ le (add (add (nat 3) zero) (neg B)) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L934

theorem L936 : ¬ le (add up zero) (add (add (nat 2) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L887

theorem L937 : ¬ le (add up zero) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L889

theorem L938 : ¬ le (add star zero) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L916

theorem L939 : le (add (add (nat 3) star) (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L936
    · exact L937
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L938

theorem L940 : ¬ le (add up zero) (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L939

theorem L941 : ¬ le (add star zero) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L922

theorem L942 : le (add (add (nat 4) zero) (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L937
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L941

theorem L943 : ¬ le (add up zero) (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L942

theorem L944 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L934

theorem L945 : le (add up zero) (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L926
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L944

theorem L946 : ¬ le (add four_star (neg B)) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L945

theorem L947 : ¬ le (add up up) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L901

theorem L948 : ¬ le (add zero up) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L899

theorem L949 : ¬ le (add zero star) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L889

theorem L950 : le (add (add (nat 3) zero) (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L948
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L949

theorem L951 : ¬ le (add star up) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L950

theorem L952 : le (add (add (nat 3) zero) (neg (nat 4))) (add zero star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L900
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L915

theorem L953 : ¬ le (add up star) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L952

theorem L954 : le (add (add (nat 3) zero) (neg (nat 4))) (add up up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L947
  · rcases j with (⟨⟩|⟨⟩)
    · exact L951
    · exact L953

theorem L955 : ¬ le (add up up) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L954

theorem L956 : le (add up up) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L927
    · exact L944
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L957 : ¬ le (add (add (nat 4) zero) (neg B)) (add up up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L956

theorem L958 : ¬ le (add up up) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L918

theorem L959 : ¬ le (add up up) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L924

theorem L960 : ¬ le (add zero up) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L916

theorem L961 : ¬ le (add zero up) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L922

theorem L962 : ¬ le (add zero zero) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L889

theorem L963 : le (add zero zero) (add (add zero zero) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L964 : ¬ le (add (add (nat 1) zero) (neg zero)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L963

theorem L965 : le (add zero zero) (add (add (nat 1) zero) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L964

theorem L966 : ¬ le (add (add (nat 2) zero) (neg (nat 1))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L965

theorem L967 : le (add zero zero) (add (add (nat 2) zero) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L966

theorem L968 : ¬ le (add (add (nat 3) zero) (neg (nat 2))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L967

theorem L969 : le (add zero zero) (add (add (nat 3) zero) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L968

theorem L970 : ¬ le (add (add (nat 4) zero) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L969

theorem L971 : le (add zero zero) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L970

theorem L972 : ¬ le (add four_star (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L971

theorem L973 : ¬ le (add (add (nat 4) zero) (neg (nat 4))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L971

theorem L974 : ¬ le (add zero zero) (add (add (nat 2) star) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L885

theorem L975 : ¬ le (add (add (nat 3) star) (neg (nat 3))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L969

theorem L976 : ¬ le (add zero star) (add (add (nat 2) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L885

theorem L977 : ¬ le (add (add (nat 3) zero) (neg (nat 3))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L969

theorem L978 : ¬ le (add zero zero) (add (add (nat 1) star) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L883

theorem L979 : ¬ le (add (add (nat 2) star) (neg (nat 2))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L967

theorem L980 : ¬ le (add zero star) (add (add (nat 1) zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L883

theorem L981 : ¬ le (add (add (nat 2) zero) (neg (nat 2))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L967

theorem L982 : ¬ le (add zero zero) (add (add zero star) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L881

theorem L983 : ¬ le (add (add (nat 1) star) (neg (nat 1))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L965

theorem L984 : ¬ le (add zero star) (add (add zero zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L881

theorem L985 : ¬ le (add (add (nat 1) zero) (neg (nat 1))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L965

theorem L986 : ¬ le (add (add zero star) (neg zero)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inr ())) L963

theorem L987 : ¬ le (add (add zero zero) (neg zero)) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L963

theorem L988 : le (add zero star) (add (add zero star) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L986
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L987

theorem L989 : ¬ le (add (add (nat 1) star) (neg zero)) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L988

theorem L990 : le (add zero star) (add (add (nat 1) star) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L983
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L985
    · exact L989

theorem L991 : ¬ le (add (add (nat 2) star) (neg (nat 1))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L990

theorem L992 : le (add zero star) (add (add (nat 2) star) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L979
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L981
    · exact L991

theorem L993 : ¬ le (add (add (nat 3) star) (neg (nat 2))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L992

theorem L994 : le (add zero star) (add (add (nat 3) star) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L975
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L977
    · exact L993

theorem L995 : ¬ le (add four_star (neg (nat 3))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L994

theorem L996 : le (add zero star) (add four_star (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L972
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L973
    · exact L995

theorem L997 : ¬ le (add four_star (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L996

theorem L998 : ¬ le (add zero zero) (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl (Sum.inr ())) L922

theorem L999 : le (add four_star (neg (nat 4))) (add star zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L938
    · exact L941
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L998

theorem L1000 : ¬ le (add star up) (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L999

theorem L1001 : le (add four_star (neg (nat 4))) (add zero star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L917
    · exact L923
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L998

theorem L1002 : ¬ le (add up star) (add four_star (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1001

theorem L1003 : le (add four_star (neg (nat 4))) (add up up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|⟨⟩)|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L958
    · exact L959
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1000
    · exact L1002

theorem L1004 : ¬ le (add up up) (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1003

theorem L1005 : ¬ le (add A (neg (neg (nat 4)))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L928

theorem L1006 : ¬ le (add A (neg (neg (nat 4)))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L945

theorem L1007 : le (add (neg (nat 2)) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1008 : ¬ le (add zero zero) (add (neg (nat 3)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1007

theorem L1009 : le (add (neg (nat 3)) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1008
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1010 : ¬ le (add zero zero) (add (neg (nat 4)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1009

theorem L1011 : le (add (neg (nat 4)) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1010
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1012 : ¬ le (add zero up) (add (neg (nat 4)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1011

theorem L1013 : le (add (neg (nat 1)) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1014 : ¬ le (add zero zero) (add (neg (nat 2)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1013

theorem L1015 : le (add (neg (nat 2)) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1014
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1016 : ¬ le (add zero zero) (add (neg (nat 3)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1015

theorem L1017 : le (add (neg (nat 3)) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1016
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1018 : ¬ le (add zero zero) (add (neg (nat 4)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1017

theorem L1019 : le (add (neg (nat 4)) (neg (neg (nat 3)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1018
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1020 : ¬ le (add zero star) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1019

theorem L1021 : le (add (neg (nat 4)) (neg (neg (nat 3)))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1012
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1020

theorem L1022 : ¬ le (add up up) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1021

theorem L1023 : ¬ le (add zero up) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1019

theorem L1024 : le (add (neg zero) (neg (neg zero))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1025 : ¬ le (add zero zero) (add (neg (nat 1)) (neg (neg zero))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1024

theorem L1026 : le (add (neg (nat 1)) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1025
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1027 : ¬ le (add zero zero) (add (neg (nat 2)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1026

theorem L1028 : le (add (neg (nat 2)) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1027
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1029 : ¬ le (add zero zero) (add (neg (nat 3)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1028

theorem L1030 : le (add (neg (nat 3)) (neg (neg (nat 3)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1029
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1031 : ¬ le (add zero zero) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1030

theorem L1032 : le (add (neg (nat 4)) (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1031
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1033 : ¬ le (add zero star) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1032

theorem L1034 : le (add (neg (nat 4)) (neg (neg (nat 4)))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1023
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1033

theorem L1035 : ¬ le (add star up) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1034

theorem L1036 : le (add zero zero) (add (neg zero) (neg (neg zero))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1037 : ¬ le (add (neg zero) (neg (neg (nat 1)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1036

theorem L1038 : le (add zero zero) (add (neg (nat 1)) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1037

theorem L1039 : ¬ le (add (neg (nat 1)) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1038

theorem L1040 : le (add zero zero) (add (neg (nat 2)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1039

theorem L1041 : ¬ le (add (neg (nat 2)) (neg (neg (nat 3)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1040

theorem L1042 : le (add zero zero) (add (neg (nat 3)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1041

theorem L1043 : ¬ le (add (neg (nat 3)) (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1042

theorem L1044 : le (add zero zero) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1043

theorem L1045 : ¬ le (add (neg (nat 4)) (neg (neg (nat 4)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1044

theorem L1046 : ¬ le (add up zero) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1019

theorem L1047 : ¬ le (add star zero) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1032

theorem L1048 : le (add (neg (nat 4)) (neg (neg (nat 4)))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1046
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1047

theorem L1049 : ¬ le (add up star) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1048

theorem L1050 : le (add (neg (nat 4)) (neg (neg (nat 4)))) (add up up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1022
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1035
    · exact L1049

theorem L1051 : ¬ le (add up up) (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1050

theorem L1052 : ¬ le (add zero zero) (add (add (nat 2) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L899

theorem L1053 : le (add zero zero) (add (add (nat 3) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L1054 : ¬ le (add (add (nat 3) zero) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1053

theorem L1055 : ¬ le (add zero zero) (add (add (nat 3) star) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L916

theorem L1056 : ¬ le (add zero zero) (add (add (nat 4) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L922

theorem L1057 : ¬ le (add (add (nat 4) zero) (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L1053

theorem L1058 : le (add zero zero) (add four_star (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1057

theorem L1059 : ¬ le (add four_star (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1058

theorem L1060 : ¬ le (add zero up) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L950

theorem L1061 : le (add zero up) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1057
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L1062 : ¬ le (add (add (nat 4) zero) (neg B)) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1061

theorem L1063 : le (add zero up) (add four_star (neg B)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1059
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1062
    · exact L997

theorem L1064 : ¬ le G (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1063

theorem L1065 : le (add (add (nat 3) zero) (neg (nat 4))) (add star zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L931
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L915

theorem L1066 : ¬ le (add star zero) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1065

theorem L1067 : le (add star zero) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1057
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L1068 : ¬ le (add (add (nat 4) zero) (neg B)) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1067

theorem L1069 : ¬ le (add star zero) (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L999

theorem L1070 : ¬ le (add A (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1058

theorem L1071 : ¬ le (add star zero) (add (neg (nat 4)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1019

theorem L1072 : ¬ le (add (neg (nat 4)) (neg (neg (nat 4)))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1044

theorem L1073 : le (add star zero) (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1070
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1072

theorem L1074 : ¬ le G (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1073

theorem L1075 : ¬ le (add (neg (nat 4)) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1044

theorem L1076 : le (add zero up) (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1037
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1077 : ¬ le (add (neg zero) (neg (neg (nat 2)))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1076

theorem L1078 : le (add zero up) (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1039
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1077

theorem L1079 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1078

theorem L1080 : le (add zero up) (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1041
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1079

theorem L1081 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1080

theorem L1082 : le (add zero up) (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1043
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1081

theorem L1083 : ¬ le (add (neg (nat 3)) (neg B)) (add zero up) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1082

theorem L1084 : le (add (neg (nat 4)) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1085 : ¬ le (add zero star) (add (neg (nat 4)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1084

theorem L1086 : le (add (neg (nat 4)) (neg (nat 4))) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1085

theorem L1087 : ¬ le (add zero up) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1086

theorem L1088 : le (add zero zero) (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1089 : ¬ le (add (neg zero) (neg (neg (nat 2)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1088

theorem L1090 : le (add zero zero) (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1089

theorem L1091 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1090

theorem L1092 : le (add zero zero) (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1091

theorem L1093 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1092

theorem L1094 : le (add zero zero) (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1093

theorem L1095 : ¬ le (add (neg (nat 3)) (neg B)) (add zero zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1094

theorem L1096 : ¬ le (add zero zero) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1084

theorem L1097 : le (add (neg (nat 4)) (neg B)) (add zero star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1033
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1096

theorem L1098 : ¬ le (add star star) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1097

theorem L1099 : le (add (neg (nat 4)) (neg B)) (add star up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1035
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1087
    · exact L1098

theorem L1100 : ¬ le (add star up) G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1099

theorem L1101 : ¬ le (add zero star) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L952

theorem L1102 : le (add zero star) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1057
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L1103 : ¬ le (add (add (nat 4) zero) (neg B)) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1102

theorem L1104 : ¬ le (add zero star) (add four_star (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1001

theorem L1105 : le (add zero star) (add A (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1070
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1045

theorem L1106 : ¬ le G (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1105

theorem L1107 : ¬ le (add up zero) (add (add (nat 2) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L899

theorem L1108 : ¬ le (add star zero) (add (add (nat 3) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L889

theorem L1109 : le (add (add (nat 3) zero) (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with ((⟨⟩|e1)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1107
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1108

theorem L1110 : ¬ le (add up zero) (add (add (nat 3) zero) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1109

theorem L1111 : le (add up zero) (add (add (nat 4) zero) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1057
  · rcases j with ((e1|e2)|e3)
    all_goals try exact Empty.elim ‹Empty›

theorem L1112 : ¬ le (add (add (nat 4) zero) (neg B)) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1111

theorem L1113 : ¬ le (add up zero) (add (add (nat 3) star) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L916

theorem L1114 : ¬ le (add up zero) (add (add (nat 4) zero) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L922

theorem L1115 : ¬ le (add (add (nat 4) zero) (neg (nat 4))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L971

theorem L1116 : ¬ le (add star zero) (add (add (nat 2) zero) (neg (nat 3))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L885

theorem L1117 : ¬ le (add (add (nat 3) zero) (neg (nat 3))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L969

theorem L1118 : ¬ le (add star zero) (add (add (nat 1) zero) (neg (nat 2))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L883

theorem L1119 : ¬ le (add (add (nat 2) zero) (neg (nat 2))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L967

theorem L1120 : ¬ le (add star zero) (add (add zero zero) (neg (nat 1))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L881

theorem L1121 : ¬ le (add (add (nat 1) zero) (neg (nat 1))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L965

theorem L1122 : ¬ le (add (add zero zero) (neg zero)) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L963

theorem L1123 : le (add star zero) (add (add zero star) (neg zero)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L986
  · rcases j with ((e1|⟨⟩)|e2)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1122

theorem L1124 : ¬ le (add (add (nat 1) star) (neg zero)) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L1123

theorem L1125 : le (add star zero) (add (add (nat 1) star) (neg (nat 1))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L983
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1121
    · exact L1124

theorem L1126 : ¬ le (add (add (nat 2) star) (neg (nat 1))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L1125

theorem L1127 : le (add star zero) (add (add (nat 2) star) (neg (nat 2))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L979
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1119
    · exact L1126

theorem L1128 : ¬ le (add (add (nat 3) star) (neg (nat 2))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L1127

theorem L1129 : le (add star zero) (add (add (nat 3) star) (neg (nat 3))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L975
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1117
    · exact L1128

theorem L1130 : ¬ le (add four_star (neg (nat 3))) (add star zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl (Sum.inl ())) L1129

theorem L1131 : le (add star zero) (add four_star (neg (nat 4))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L972
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1115
    · exact L1130

theorem L1132 : ¬ le (add four_star (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1131

theorem L1133 : le (add up zero) (add four_star (neg B)) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1059
  · rcases j with ((e1|⟨⟩)|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1112
    · exact L1132

theorem L1134 : ¬ le G (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1133

theorem L1135 : le (add up zero) (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1037
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1136 : ¬ le (add (neg zero) (neg (neg (nat 2)))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1135

theorem L1137 : le (add up zero) (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1039
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1136

theorem L1138 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1137

theorem L1139 : le (add up zero) (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1041
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1138

theorem L1140 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1139

theorem L1141 : le (add up zero) (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1043
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1140

theorem L1142 : ¬ le (add (neg (nat 3)) (neg B)) (add up zero) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1141

theorem L1143 : ¬ le (add star zero) (add (neg (nat 4)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1084

theorem L1144 : le (add (neg (nat 4)) (neg (nat 4))) (add up zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1143

theorem L1145 : ¬ le (add up zero) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1144

theorem L1146 : le (add (neg (nat 4)) (neg B)) (add up star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1049
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1098
    · exact L1145

theorem L1147 : ¬ le (add up star) G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1146

theorem L1148 : le G (add up up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (⟨⟩|⟨⟩)
    · exact L1004
    · exact L1051
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1100
    · exact L1147

theorem L1149 : ¬ le (add up up) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1034

theorem L1150 : ¬ le (add zero up) (add (neg (nat 4)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1032

theorem L1151 : le (add zero star) (add (neg zero) (neg (neg (nat 1)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1037
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1152 : ¬ le (add (neg zero) (neg (neg (nat 2)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1151

theorem L1153 : le (add zero star) (add (neg (nat 1)) (neg (neg (nat 2)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1039
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1152

theorem L1154 : ¬ le (add (neg (nat 1)) (neg (neg (nat 3)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1153

theorem L1155 : le (add zero star) (add (neg (nat 2)) (neg (neg (nat 3)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1041
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1154

theorem L1156 : ¬ le (add (neg (nat 2)) (neg (neg (nat 4)))) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1155

theorem L1157 : le (add zero star) (add (neg (nat 3)) (neg (neg (nat 4)))) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1043
  · rcases j with (⟨⟩|e1)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1156

theorem L1158 : ¬ le (add (neg (nat 3)) (neg B)) (add zero star) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inr ()) L1157

theorem L1159 : le (add (neg (nat 3)) (neg (nat 4))) (add zero zero) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›

theorem L1160 : ¬ le (add zero zero) (add (neg (nat 4)) (neg (nat 4))) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1159

theorem L1161 : le (add (neg (nat 4)) (neg (nat 4))) (add zero star) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|e2)
    all_goals try exact Empty.elim ‹Empty›
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1160

theorem L1162 : ¬ le (add zero star) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inr ()) L1161

theorem L1163 : le (add (neg (nat 4)) (neg B)) (add zero up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1150
  · rcases j with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1162

theorem L1164 : ¬ le (add star up) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1163

theorem L1165 : ¬ le (add up star) (add (neg (nat 4)) (neg B)) := by
  rw [le_iff]
  intro h
  exact h.1 (Sum.inl ()) L1097

theorem L1166 : le (add (neg (nat 4)) (neg B)) (add up up) := by
  rw [le_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases i with (e1|⟨⟩)
    all_goals try exact Empty.elim ‹Empty›
    · exact L1149
  · rcases j with (⟨⟩|⟨⟩)
    · exact L1164
    · exact L1165

theorem L1167 : ¬ le (add up up) G := by
  rw [le_iff]
  intro h
  exact h.2 (Sum.inl ()) L1166

theorem sol : type_of% @OMA.S_mo_269408.main :=
  ⟨⟨L450, L860⟩, L398, L861, L428, L873, L1148, L1167⟩

end OMA.Sol_mo_269408

theorem OMA.solution : type_of% @OMA.S_mo_269408.main := OMA.Sol_mo_269408.sol
