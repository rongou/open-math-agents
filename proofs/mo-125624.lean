import OMAStatements.S_mo_125624
import Mathlib
open OMA.S_mo_125624
private theorem digitBound (m : ℕ) (l : List ℕ) (h : ∀ d ∈ l, d < m) :
    l.foldr (fun d a => d + (m+1)*a) 0 < (m+1)^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    nlinarith [Nat.mul_le_mul_left (m+1) (Nat.succ_le_of_lt ht)]
private def total (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun j a => a + f j) k
private theorem leTotal {j k : ℕ} (f : ℕ → ℕ) (h : j < k) : f j ≤ total f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change f j ≤ total f k + f k
    by_cases e : j = k
    · subst j; omega
    · have hh := ih (by omega); omega
private theorem powerC (m : ℕ → ℕ) (hm : Computable m) : Computable (fun i => (m i + 1)^(m i)) := by
  have mul : Computable₂ Nat.mul := Primrec.nat_mul.to_comp
  have hs : Computable₂ (fun (i : ℕ) (p : ℕ × ℕ) => p.2 * (m i + 1)) := mul.comp (Computable.snd.comp Computable.snd) ((Computable.succ.comp hm).comp Computable.fst)
  apply (Computable.nat_rec hm (Computable.const 1) hs).of_eq
  intro i
  generalize m i = k
  suffices H : ∀ j : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun _ a => a * (k+1)) j = (k+1)^j by exact H k
  intro j; induction j with
  | zero => rfl
  | succ j ih => simp [pow_succ, ih]
private theorem diagC (B : ℕ → ℕ) (out : ℕ → ℕ → ℕ) (hB : Computable B) (ho : Computable₂ out) : Computable (fun i => total (out i) (B i) + 1) := by
  have add : Computable₂ Nat.add := Primrec.nat_add.to_comp
  have hs : Computable₂ (fun (i : ℕ) (p : ℕ × ℕ) => p.2 + out i p.1) := add.comp (Computable.snd.comp Computable.snd) (ho.comp Computable.fst (Computable.fst.comp Computable.snd))
  exact Computable.succ.comp (Computable.nat_rec hB (Computable.const 0) hs)
theorem OMA.solution : type_of% @OMA.S_mo_125624.main := by
  rintro ⟨n,hn,R,r,x,b,start,out,hr,hx,hb,_,ho,hu⟩
  let idx := fun i : ℕ => ((Encodable.decode (α := Nat.Partrec.Code) i).getD .zero, i)
  have hd : Computable idx := by
    apply Computable.pair _ Computable.id
    exact Primrec.option_getD.to_comp.comp Primrec.decode.to_comp (Computable.const _)
  let m := fun i => r (idx i) + (n+1)*x (idx i) + b (idx i)
  have add : Computable₂ Nat.add := Primrec.nat_add.to_comp
  have mul : Computable₂ Nat.mul := Primrec.nat_mul.to_comp
  have hm : Computable m := add.comp (add.comp (hr.comp hd) (mul.comp (Computable.const _) (hx.comp hd))) (hb.comp hd)
  let B := fun i => (m i + 1)^(m i)
  let g := fun i => total (out (idx i)) (B i) + 1
  have hg : Computable g := diagC B _ (powerC m hm) (ho.comp (hd.comp Computable.fst) Computable.snd)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg.partrec)
  let i := Encodable.encode c
  have ei : idx i = (c,i) := by simp [idx,i]
  obtain ⟨w,_,_,hw⟩ := (hu c i (g i)).1 (by rw [hc]; exact Part.mem_some_iff.mpr rfl)
  have h := digitBound (m i) (List.ofFn (fun j => (w.mate j).val)) (by simp only [List.forall_mem_ofFn_iff]; intro j; simpa only [m,ei] using (w.mate j).isLt)
  have hp : pack w.mate < B i := by simpa only [pack,B,List.length_ofFn,m,ei] using h
  have hh := leTotal (out (idx i)) hp
  change out (c,i) (pack w.mate) = total (out (idx i)) (B i) + 1 at hw
  rw [ei] at hh hw
  omega
