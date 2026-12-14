import Mathlib

/-!
# Zalgaller's curve L₃ has diagonal width below one (numeric core)

Source: https://arxiv.org/abs/2610.19585 (Tinko Sebastian Bartels, Dennis Kevin Choy, Ruixiang Wu,
Tongxin Li, *A short open space curve of unit width*, Section 1, the paragraph showing that the
proof of unit width for Zalgaller's curve L₃ is incorrect)

> For the parameters printed in §12, the entire continuous curve L₃ lies in the slab
> 0 ≤ y+z ≤ t+c, w(L₃) ≤ (t+c)/√2 < 0.991103 < 1, where, in his notation,
> t = (a−b)/√(4a²−1) and (a,b,c) = (0.761337, 0.064738, 0.794982).
> Define s(x,y,z) = y+z, then vertex formulas give s(A) = s(D) = 0, s(C) = c+t > 1.4016, [...]
> giving directional width w_{(0,1,1)/√2}(L₃) = (c+t)/√2 ≈ 0.99110214 < 1.

What is stated: the numeric part of this argument. For Zalgaller's printed parameters
a = 0.761337, b = 0.064738, c = 0.794982 and t = (a−b)/√(4a²−1), we have c + t > 1.4016
(the value s(C)), and the directional width (c+t)/√2 satisfies
0.9911021 < (c+t)/√2 < 0.991103 (the paper's bound 0.991103 together with a lower bound
matching its approximation 0.99110214). The geometric claims (that the curve L₃ lies in the slab
and that its width in direction (0,1,1)/√2 equals (c+t)/√2) are not formalized here.

Conventions: all quantities are real numbers; decimal literals are exact rationals in ℝ;
√ is `Real.sqrt`.
-/

namespace OMA.S_arxiv_2610_19585

theorem main :
    let a : ℝ := 0.761337
    let b : ℝ := 0.064738
    let c : ℝ := 0.794982
    let t : ℝ := (a - b) / Real.sqrt (4 * a ^ 2 - 1)
    1.4016 < c + t ∧ 0.9911021 < (c + t) / Real.sqrt 2 ∧ (c + t) / Real.sqrt 2 < 0.991103 := by
  sorry

end OMA.S_arxiv_2610_19585
