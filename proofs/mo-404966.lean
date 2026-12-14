import OMAStatements.S_mo_404966
import Mathlib
open OMA.S_mo_404966
namespace Compression
variable {V : Type*} {E : V → V → Prop} {I : Type}
private def pairP (a b c : V) := ∀ z, E z c ↔ z = a ∨ z = b
private lemma disj {p q : (I → V) → Prop} (h : FO E p) (k : FO E q) : FO E (fun v => p v ∨ q v) := by
 classical
 simpa only [not_and_or, not_not] using (FO.neg (FO.conj (FO.neg h) (FO.neg k)))
private lemma allF {p : (Option I → V) → Prop} (h : FO E p) : FO E (fun v => ∀ z, p (fun i => i.elim z v)) := by
 classical
 simpa only [not_exists, not_not] using FO.neg (FO.ex (FO.neg h))
private lemma pairF (a b c : I) : FO E (fun v => pairP (E := E) (v a) (v b) (v c)) := by
 let h := FO.mem (E := E) (none : Option I) (some c)
 let k := disj (FO.eq (E := E) none (some a)) (FO.eq none (some b))
 have t := allF (FO.conj (disj (FO.neg h) k) (disj (FO.neg k) h))
 classical
 simpa only [pairP, Option.elim, ← imp_iff_not_or, ← iff_iff_implies_and_implies] using t
private def code (a b c : V) := ∃ s t, pairP (E := E) a a s ∧ pairP (E := E) a b t ∧ pairP (E := E) s t c
private lemma codeF (a b c : I) : FO E (fun v => code (E := E) (v a) (v b) (v c)) :=
 FO.ex (FO.ex (FO.conj (pairF (some (some a)) (some (some a)) (some none)) (FO.conj (pairF (some (some a)) (some (some b)) none) (pairF (some none) none (some (some c))))))
private lemma inj {a b d e c : V} (h : code (E := E) a b c) (k : code (E := E) d e c) : a = d ∧ b = e := by
 obtain ⟨s,t,hs,ht,hc⟩ := h
 obtain ⟨u,v,hu,hv,hc'⟩ := k
 unfold pairP at *
 have l : ∀ x, (x = s ∨ x = t) ↔ (x = u ∨ x = v) := fun x => (hc x).symm.trans (hc' x)
 have h1 := l s
 have h2 := l t
 have h3 := l u
 have h4 := l v
 have A := hs a; have B := hs d; have C := hs e; have D := ht b; have F := ht e; have G := ht a
 have H := hu a; have K := hu b; have L := hu d; have M := hv a; have N := hv b; have O := hv e; have P := hv d
 grind only
private lemma step {U : V} (mk : ∀ a b, E a U → E b U → ∃ c, E c U ∧ code (E := E) a b c) {n : ℕ} (ih : Red E U (n+1)) : Red E U (n+2) := by
 intro p hp a ha hw
 obtain ⟨c,hc,hcode⟩ := mk _ _ (ha 0) (ha 1)
 let A : Fin (n+1) → V := Fin.cases c (fun i => a i.succ.succ)
 let J := Option (Option (Option (Fin (n+1))))
 let f : Option (Fin (n+2)) → J := fun j => Option.elim j (some (some none)) (Fin.cases (some none) (Fin.cases none (fun i => some (some (some i.succ)))))
 have H := FO.ex (FO.ex (FO.conj (codeF (E := E) (some none) none (some (some (some (0 : Fin (n+1)))))) (FO.sub f hp)))
 obtain ⟨w,hw⟩ := hw
 have eqv (w x y : V) (hx : x = a 0) (hy : y = a 1) : (fun i : J => i.elim y (fun j => j.elim x (fun k => k.elim w A))) ∘ f = fun i => i.elim w a := by
  subst x; subst y; funext i; cases i with
  | none => rfl
  | some i => refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
 obtain ⟨v,hv,x,y,hxy,hp'⟩ := ih _ H A (Fin.forall_fin_succ.mpr ⟨hc,fun i => ha _⟩) ⟨w,a 0,a 1,hcode,by rwa [eqv _ _ _ rfl rfl]⟩
 obtain ⟨hx,hy⟩ := inj hxy hcode
 aesop
end Compression
open Compression
theorem OMA.solution : type_of% @OMA.S_mo_404966.main := by
 intro V E U ss
 refine ⟨fun h n _ => h n, fun R => ?_⟩
 have pair (a b : V) (ha : E a U) (hb : E b U) : ∃ c, E c U ∧ pairP (E := E) a b c := by
  let A : Fin 2 → V := ![a,b]
  have hA : ∀ i, E (A i) U := by intro i; fin_cases i <;> assumption
  have H := FO.conj (FO.mem (E := E) (some (0 : Fin 2)) none) (FO.mem (some 1) none)
  obtain ⟨d,hd,had,hbd⟩ := R 2 le_rfl _ H A hA ⟨U,ha,hb⟩
  obtain ⟨c,hc,h⟩ := ss 2 _ (disj (FO.eq none (some 0)) (FO.eq none (some 1))) A d hd
  exact ⟨c,hc,fun z => (h z).trans ⟨And.right,fun k => ⟨by rcases k with rfl | rfl <;> assumption,k⟩⟩⟩
 have mk (a b : V) (ha : E a U) (hb : E b U) : ∃ c, E c U ∧ code (E := E) a b c := by
  obtain ⟨s,hs,h⟩ := pair a a ha ha
  obtain ⟨t,ht,k⟩ := pair a b ha hb
  obtain ⟨c,hc,l⟩ := pair s t hs ht
  exact Exists.intro c (And.intro hc (show code (E := E) a b c from ⟨s,t,h,k,l⟩))
 intro n
 induction n with
 | zero => exact R 0 (by decide)
 | succ n ih => cases n with
                | zero => exact R 1 (by decide)
                | succ m => exact step mk ih
