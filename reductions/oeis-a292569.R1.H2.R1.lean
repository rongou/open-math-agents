import OMAReductions.R_oeis_a292569_R1

/-! A finite tail test for OEIS A292569.
Instead of enumerating up to 10^12 possible high prefixes, keep only a pivot
in {0,...,8} and a Boolean recording a terminal run of nines. The pivot is the
digit raised by one when the high prefix is incremented (a leading implicit
zero is allowed). The two conditions below are sufficient; neither the large
finite computation nor the original conjecture is asserted here.
Credit: @CheeseKirby. -/
namespace OMA.R_oeis_a292569_R1_H2_R1
open OMA.S_oeis_a292569

private theorem padding (s : ℕ → ℕ → ℕ → Prop)
    (s0 : ∀ r x, s 0 r x = False)
    (ss : ∀ k r x, s (k+1) r x = (x = r % 10 ∨ s k (r/10) x))
    (k r : ℕ) (hr : r < 10^k) {p : ℕ} (hp : p ≠ 0) (x : ℕ) :
    x ∈ Nat.digits 10 (r+10^k*p) ↔ s k r x ∨ x ∈ Nat.digits 10 p := by
  induction k generalizing r with
  | zero =>
    have e : r = 0 := by simpa using hr
    simp [e,s0]
  | succ k ih =>
    have hc : r % 10 < 10 := Nat.mod_lt _ (by decide)
    have hdiv : r/10 < 10^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      simpa [pow_succ] using hr
    have ht : r/10 + 10^k*p ≠ 0 := by positivity
    have er : r = r%10+10*(r/10) := by omega
    have e : r+10^(k+1)*p = r%10+10*(r/10+10^k*p) := by
      rw [pow_succ]
      calc
        r+10^k*10*p = (r%10+10*(r/10))+10^k*10*p := congrArg (· + 10^k*10*p) er
        _ = _ := by ring
    rw [e]
    change x ∈ Nat.digits 10 _ ↔ _
    rw [Nat.digits_add 10 (by decide) _ _ hc (Or.inr ht),List.mem_cons]
    rw [ih _ hdiv]
    simp only [ss]
    tauto

/-- A high prefix and its successor can lose only the pivot or a carried nine. -/
private theorem pivot (p : ℕ) : ∃ d < 9, ∃ tail : Bool,
    (p ≠ 0 → (if tail then 9 else d) ∈ Nat.digits 10 p) ∧ d+1 ∈ Nat.digits 10 (p+1) ∧
    (tail=true → 0 ∈ Nat.digits 10 (p+1)) ∧
    ∀ x ∈ Nat.digits 10 p, x ≠ d → (tail=true → x ≠ 9) → x ∈ Nat.digits 10 (p+1) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h0 : p = 0
    · subst p
      exact ⟨0,by decide,false,by simp,by decide,by simp,by simp [Nat.digits]⟩
    let a := p%10
    let b := p/10
    have ha : a<10 := Nat.mod_lt _ (by decide)
    have e : a+10*b=p := by dsimp [a,b]; omega
    have dp : Nat.digits 10 p = a :: Nat.digits 10 b :=
      e ▸ Nat.digits_add 10 (by decide) a b ha (by omega)
    by_cases h9 : a=9
    · have ds : Nat.digits 10 (p+1) = 0 :: Nat.digits 10 (b+1) := by
        rw [show p+1=0+10*(b+1) by omega]
        exact Nat.digits_add 10 (by decide) _ _ (by decide) (Or.inr (by omega))
      obtain ⟨d,hd,t,_,hnew,_,hkeep⟩ := ih b (by dsimp [b]; omega)
      refine ⟨d,hd,true,?_,?_,?_,?_⟩
      · intro _; simp [dp,h9]
      · rw [ds]; exact List.mem_cons_of_mem _ hnew
      · intro _; rw [ds]; exact List.mem_cons_self
      · intro x hx xd x9
        have xb : x ∈ Nat.digits 10 b := by
          rcases dp ▸ hx with h
          exact (List.mem_cons.mp h).resolve_left (by simpa [h9] using x9 rfl)
        rw [ds]
        exact List.mem_cons_of_mem _ (hkeep x xb xd (fun _ => x9 rfl))
    · have hu : a+1<10 := by omega
      have ds : Nat.digits 10 (p+1) = (a+1) :: Nat.digits 10 b := by
        rw [show p+1=(a+1)+10*b by omega]
        exact Nat.digits_add 10 (by decide) _ _ hu (Or.inl (by omega))
      refine ⟨a,by omega,false,?_,?_,by simp,?_⟩
      · intro _; simp [dp]
      · rw [ds]; exact List.mem_cons_self
      · intro x hx xd _
        rw [ds]; exact List.mem_cons_of_mem _ ((List.mem_cons.mp (dp ▸ hx)).resolve_left xd)

/-- The case with no high prefix: at most 9·9! pandigital ten-digit inputs. -/
def H1 : Prop := ∀ r < 10^10, Pandigital r → ∃ M < 10^10, Pandigital M ∧ Pandigital (r+M)

/-- For every low word there are nine pivot values and two carry-pattern classes.
If the low word contains nine, use one common test per pivot, regardless of tail.
Each test asks for just one ten-digit permutation M. -/
def H2 : Prop :=
  let s : ℕ → ℕ → ℕ → Prop := fun k : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → Prop)
    (fun _ _ => False) (fun _ ih r x => x = r % 10 ∨ ih (r / 10) x) k
  ∀ r < 10^10, ∀ d < 9, ∀ tail : Bool, (tail=false ∨ ¬ s 10 r 9) →
  ∃ M < 10^10, Pandigital M ∧
  ∀ x < 10, if r+M < 10^10 then
    s 10 r x → (s 10 r 9 ∨ x ≠ (if tail then 9 else d)) → s 10 (r+M) x
  else
    (s 10 r x ∨ x=d ∨ (tail=true ∧ x=9)) →
    x ≠ d+1 → (tail=true → x ≠ 0) → s 10 (r+M-10^10) x

theorem main : H1 → H2 → OMA.R_oeis_a292569_R1.H2 := by
  intro short test N _ hN
  classical
  let B : ℕ := 10^10
  let s : ℕ → ℕ → ℕ → Prop := fun k : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → Prop)
    (fun _ _ => False) (fun _ ih r x => x = r % 10 ∨ ih (r / 10) x) k
  have pad := padding s (fun _ _ => rfl) (fun _ _ _ => rfl)
  let p := N/B
  let r := N%B
  have hr : r < B := Nat.mod_lt _ (by decide)
  have e : N = r+B*p := by dsimp [r,p,B]; omega
  by_cases h0 : p=0
  · have en : N = r := by simpa [h0] using e
    exact short N (en ▸ hr) hN
  obtain ⟨d,hd,t,known,gain,zero,keep⟩ := pivot p
  let u : Bool := @ite Bool (s 10 r 9) (Classical.propDecidable _) false t
  have cls : u=false ∨ ¬ s 10 r 9 := by rcases Classical.em (s 10 r 9) with h | h <;> simp [u,h]
  have sub : u=true → t=true := by rcases Classical.em (s 10 r 9) with h | h <;> simp [u,h]
  obtain ⟨M,hM,hPM,w⟩ := test r hr d hd u cls
  refine ⟨M,hM,hPM,?_⟩
  intro x hx
  have orig := (pad 10 r hr h0 x).mp (e ▸ hN x hx)
  have wit := w x hx
  change (if r+M < B then
    s 10 r x → (s 10 r 9 ∨ x ≠ (if u then 9 else d)) → s 10 (r+M) x
    else (s 10 r x ∨ x=d ∨ (u=true ∧ x=9)) → x ≠ d+1 →
      (u=true → x ≠ 0) → s 10 (r+M-B) x) at wit
  by_cases c : r+M < B
  · rw [if_pos c] at wit
    rw [show N+M = (r+M)+10^10*p by dsimp [B] at e; omega]
    apply (pad 10 (r+M) c h0 x).mpr
    by_cases mem : x ∈ Nat.digits 10 p
    · exact Or.inr mem
    · left
      apply wit (orig.resolve_right mem)
      rcases Classical.em (s 10 r 9) with nine | nine
      · exact Or.inl nine
      · right; simp only [u,if_neg nine]; exact fun h => mem (h ▸ known h0)
  · rw [if_neg c] at wit
    have hr' : r+M-B < B := by dsimp [B] at *; omega
    have e' : N+M = (r+M-B)+10^10*(p+1) := by
      rw [Nat.mul_succ]; dsimp [B] at *; omega
    rw [e']
    apply (pad 10 (r+M-B) hr' (by omega : p+1 ≠ 0) x).mpr
    by_cases mem : x ∈ Nat.digits 10 (p+1)
    · exact Or.inr mem
    · left
      apply wit
      · rcases orig with low | high
        · exact Or.inl low
        · by_cases xd : x=d
          · exact Or.inr (Or.inl xd)
          · by_cases rest : t=true ∧ x=9
            · rcases Classical.em (s 10 r 9) with nine | nine
              · exact Or.inl (by simpa [rest.2] using nine)
              · exact Or.inr (Or.inr ⟨by simpa [u,nine] using rest.1,rest.2⟩)
            · exact False.elim (mem (keep x high xd (fun tt xx => rest ⟨tt,xx⟩)))
      · intro xx; apply mem; simpa [xx] using gain
      · intro tt xx; apply mem; simpa [xx] using zero (sub tt)

end OMA.R_oeis_a292569_R1_H2_R1

