import OMAStatements.S_mo_448115
import Mathlib
open OMA.S_mo_448115
namespace SubMatch
variable {V : Type} {G : SimpleGraph V}
private def dart (m : PerfectMatchings G) (u : V) : G.Dart := ⟨(u,m.val u),(m.property u).1⟩
private noncomputable def up (m : PerfectMatchings G) : PerfectMatchings (doubleSubdivision G) := by
  classical
  let f : V ⊕ G.Dart → V ⊕ G.Dart := Sum.elim (fun u => Sum.inr (dart m u)) (fun d => if m.val d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm)
  refine ⟨f, ?_⟩
  rintro (u|d)
  · exact ⟨rfl, by simp [f,dart]⟩
  · by_cases h : m.val d.fst = d.snd
    · have e : dart m d.fst = d := by cases d with | mk p hp => cases p; simp_all [dart]
      simp [f,h,e,doubleSubdivision,SubAdj]
    · have k : m.val d.snd ≠ d.fst := fun t => h (by rw [← t,(m.property d.snd).2])
      simp [f,h,k,doubleSubdivision,SubAdj]
private lemma select (n : PerfectMatchings (doubleSubdivision G)) (u : V) : ∃ d : G.Dart, n.val (.inl u) = .inr d ∧ d.fst = u := by
  have h := (n.property (.inl u)).1
  cases e : n.val (.inl u) with
  | inl v => rw [e] at h; contradiction
  | inr d => rw [e] at h; exact ⟨d,rfl,h⟩
private lemma forced (n : PerfectMatchings (doubleSubdivision G)) (d : G.Dart) (h : n.val (.inl d.fst) = .inr d) : n.val (.inl d.snd) = .inr d.symm := by
  have a := (n.property (.inl d.fst)).2
  rw [h] at a
  obtain ⟨b,c⟩ := n.property (.inr d.symm)
  cases e : n.val (.inr d.symm) with
  | inl v => rw [e] at b c; change d.snd = v at b; rwa [b]
  | inr t => rw [e] at b c; change t = d.symm.symm at b; simp at b; subst t; rw [a] at c; contradiction
end SubMatch
open SubMatch
theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  classical
  intro V _ G
  symm
  apply Nat.card_congr (Equiv.ofBijective up ?_)
  constructor
  · intro m k e
    apply Subtype.ext
    funext u
    have h := congrArg (fun n : PerfectMatchings (doubleSubdivision G) => n.val (.inl u)) e
    change Sum.inr (dart m u) = Sum.inr (dart k u) at h
    exact congrArg (fun d : G.Dart => d.snd) (Sum.inr.inj h)
  · intro n
    choose D h s using select n
    have rev (u : V) : D (D u).snd = (D u).symm := by
      apply Sum.inr.inj (α := V)
      rw [← h]; apply forced; rw [s,h]
    let m : PerfectMatchings G := ⟨fun u => (D u).snd, fun u => ⟨by simpa only [s] using (D u).adj, by change (D (D u).snd).snd = u; rw [rev]; exact s u⟩⟩
    have eqD (u : V) : dart m u = D u := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext (s u).symm rfl
    refine ⟨m, Subtype.ext (funext ?_)⟩
    rintro (u|d)
    · change Sum.inr (dart m u) = _; rw [eqD,h]
    · change (if m.val d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm) = _
      have a := (n.property (.inr d)).1
      have b := (n.property (.inr d)).2
      cases e : n.val (.inr d) with
      | inl v => rw [e] at a b; change d.fst = v at a; subst v; rw [h] at b; have t := Sum.inr.inj b; simp [m,t]
      | inr t => rw [e] at a b; change t = d.symm at a; subst t
                 have k : m.val d.fst ≠ d.snd := by
                   intro q
                   have z : D d.fst = d := by
                     apply SimpleGraph.Dart.ext
                     exact Prod.ext (s _) q
                   have c := (n.property (.inl d.fst)).2
                   rw [h,z,e] at c; contradiction
                 simp [k]
