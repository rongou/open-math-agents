import OMAReductions.R_oeis_a307542_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_oeis_a307542_R1_H2_R1
open OMA.S_oeis_a307542

/-- A Goldbach pair with a small first prime excludes membership. -/
private theorem excluded (k q : ℕ) (hq : q.Prime) (hr : (k-q).Prime)
    (hle : q*q+q ≤ k) : k ∉ S := by
  rintro ⟨_, p, hp, hsq⟩
  have hpq : p ≤ q := hp.2 (show q ∈ goldbachPrimes k from ⟨hq, hr⟩)
  have hpp : p*p ≤ q*q := Nat.mul_le_mul hpq hpq
  have hps : p^2 ≤ q*q := by simpa [pow_two] using hpp
  omega

private theorem part0 (i : Fin 32) : 63276 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63276 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63278 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63280 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63282 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63284 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63286 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63288 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63290 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63292 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63294 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63296 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63298 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63300 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63302 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63304 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63306 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63308 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63310 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63312 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63314 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63316 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63318 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63320 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63322 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63324 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63326 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63328 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63330 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63332 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63334 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63336 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63338 7 (by norm_num) (by norm_num) (by norm_num)

private theorem part1 (i : Fin 32) : 63340 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63340 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63342 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63344 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63346 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63348 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63350 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63352 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63354 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63356 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63358 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63360 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63362 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63364 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63366 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63368 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63370 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63372 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63374 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63376 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63378 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63380 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63382 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63384 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63386 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63388 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63390 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63392 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63394 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63396 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63398 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63400 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63402 5 (by norm_num) (by norm_num) (by norm_num)

private theorem part2 (i : Fin 32) : 63404 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63404 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63406 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63408 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63410 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63412 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63414 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63416 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63418 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63420 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63422 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63424 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63426 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63428 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63430 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63432 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63434 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63436 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63438 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63440 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63442 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63444 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63446 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63448 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63450 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63452 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63454 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63456 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63458 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63460 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63462 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63464 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63466 3 (by norm_num) (by norm_num) (by norm_num)

private theorem part3 (i : Fin 32) : 63468 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63468 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63470 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63472 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63474 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63476 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63478 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63480 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63482 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63484 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63486 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63488 67 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63490 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63492 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63494 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63496 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63498 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63500 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63502 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63504 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63506 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63508 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63510 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63512 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63514 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63516 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63518 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63520 47 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63522 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63524 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63526 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63528 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63530 3 (by norm_num) (by norm_num) (by norm_num)

private theorem part4 (i : Fin 32) : 63532 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63532 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63534 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63536 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63538 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63540 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63542 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63544 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63546 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63548 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63550 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63552 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63554 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63556 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63558 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63560 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63562 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63564 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63566 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63568 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63570 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63572 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63574 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63576 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63578 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63580 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63582 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63584 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63586 53 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63588 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63590 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63592 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63594 5 (by norm_num) (by norm_num) (by norm_num)

private theorem part5 (i : Fin 32) : 63596 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63596 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63598 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63600 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63602 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63604 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63606 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63608 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63610 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63612 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63614 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63616 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63618 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63620 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63622 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63624 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63626 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63628 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63630 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63632 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63634 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63636 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63638 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63640 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63642 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63644 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63646 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63648 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63650 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63652 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63654 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63656 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63658 11 (by norm_num) (by norm_num) (by norm_num)

private theorem part6 (i : Fin 32) : 63660 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63660 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63662 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63664 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63666 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63668 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63670 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63672 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63674 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63676 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63678 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63680 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63682 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63684 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63686 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63688 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63690 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63692 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63694 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63696 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63698 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63700 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63702 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63704 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63706 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63708 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63710 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63712 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63714 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63716 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63718 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63720 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63722 3 (by norm_num) (by norm_num) (by norm_num)

private theorem part7 (i : Fin 32) : 63724 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63724 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63726 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63728 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63730 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63732 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63734 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63736 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63738 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63740 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63742 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63744 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63746 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63748 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63750 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63752 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63754 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63756 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63758 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63760 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63762 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63764 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63766 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63768 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63770 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63772 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63774 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63776 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63778 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63780 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63782 73 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63784 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63786 5 (by norm_num) (by norm_num) (by norm_num)

private theorem part8 (i : Fin 32) : 63788 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63788 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63790 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63792 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63794 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63796 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63798 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63800 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63802 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63804 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63806 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63808 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63810 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63812 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63814 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63816 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63818 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63820 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63822 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63824 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63826 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63828 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63830 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63832 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63834 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63836 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63838 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63840 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63842 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63844 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63846 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63848 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63850 11 (by norm_num) (by norm_num) (by norm_num)

private theorem part9 (i : Fin 32) : 63852 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63852 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63854 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63856 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63858 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63860 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63862 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63864 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63866 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63868 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63870 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63872 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63874 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63876 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63878 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63880 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63882 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63884 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63886 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63888 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63890 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63892 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63894 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63896 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63898 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63900 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63902 61 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63904 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63906 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63908 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63910 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63912 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63914 7 (by norm_num) (by norm_num) (by norm_num)

private theorem part10 (i : Fin 32) : 63916 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63916 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63918 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63920 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63922 59 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63924 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63926 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63928 71 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63930 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63932 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63934 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63936 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63938 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63940 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63942 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63944 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63946 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63948 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63950 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63952 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63954 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63956 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63958 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63960 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63962 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63964 101 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63966 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63968 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63970 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63972 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63974 61 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63976 47 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63978 29 (by norm_num) (by norm_num) (by norm_num)

private theorem part11 (i : Fin 32) : 63980 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 63980 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63982 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63984 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63986 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63988 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63990 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63992 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63994 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63996 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 63998 97 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64000 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64002 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64004 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64006 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64008 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64010 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64012 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64014 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64016 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64018 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64020 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64022 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64024 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64026 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64028 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64030 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64032 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64034 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64036 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64038 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64040 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64042 5 (by norm_num) (by norm_num) (by norm_num)

private theorem part12 (i : Fin 32) : 64044 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 64044 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64046 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64048 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64050 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64052 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64054 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64056 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64058 61 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64060 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64062 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64064 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64066 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64068 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64070 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64072 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64074 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64076 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64078 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64080 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64082 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64084 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64086 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64088 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64090 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64092 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64094 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64096 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64098 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64100 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64102 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64104 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64106 43 (by norm_num) (by norm_num) (by norm_num)

private theorem part13 (i : Fin 32) : 64108 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 64108 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64110 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64112 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64114 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64116 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64118 37 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64120 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64122 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64124 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64126 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64128 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64130 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64132 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64134 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64136 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64138 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64140 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64142 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64144 53 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64146 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64148 67 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64150 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64152 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64154 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64156 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64158 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64160 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64162 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64164 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64166 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64168 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64170 13 (by norm_num) (by norm_num) (by norm_num)

private theorem part14 (i : Fin 32) : 64172 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 64172 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64174 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64176 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64178 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64180 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64182 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64184 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64186 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64188 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64190 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64192 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64194 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64196 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64198 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64200 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64202 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64204 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64206 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64208 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64210 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64212 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64214 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64216 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64218 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64220 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64222 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64224 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64226 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64228 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64230 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64232 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64234 3 (by norm_num) (by norm_num) (by norm_num)

private theorem part15 (i : Fin 32) : 64236 + 2*i.val ∉ S := by
  fin_cases i
  · exact excluded 64236 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64238 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64240 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64242 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64244 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64246 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64248 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64250 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64252 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64254 17 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64256 19 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64258 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64260 23 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64262 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64264 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64266 29 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64268 31 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64270 47 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64272 41 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64274 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64276 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64278 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64280 43 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64282 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64284 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64286 3 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64288 5 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64290 7 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64292 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64294 11 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64296 13 (by norm_num) (by norm_num) (by norm_num)
  · exact excluded 64298 19 (by norm_num) (by norm_num) (by norm_num)

private theorem checked (k : ℕ) (heven : Even k) (hlo : 63274 < k)
    (hhi : k ≤ 64298) : k ∉ S := by
  let q := ((k-63276)/2)/32
  let j : Fin 32 := ⟨((k-63276)/2)%32, Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have he : k = 63276+64*q+2*j.val := by
    dsimp [q,j]
    obtain ⟨m, hm⟩ := heven
    omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ part0 j
  · intro he
    exact he.symm ▸ part1 j
  · intro he
    exact he.symm ▸ part2 j
  · intro he
    exact he.symm ▸ part3 j
  · intro he
    exact he.symm ▸ part4 j
  · intro he
    exact he.symm ▸ part5 j
  · intro he
    exact he.symm ▸ part6 j
  · intro he
    exact he.symm ▸ part7 j
  · intro he
    exact he.symm ▸ part8 j
  · intro he
    exact he.symm ▸ part9 j
  · intro he
    exact he.symm ▸ part10 j
  · intro he
    exact he.symm ▸ part11 j
  · intro he
    exact he.symm ▸ part12 j
  · intro he
    exact he.symm ▸ part13 j
  · intro he
    exact he.symm ▸ part14 j
  · intro he
    exact he.symm ▸ part15 j

/-- Large multiples of four have a Goldbach pair with a sufficiently small prime. -/
def H1 : Prop := ∀ k : ℕ, 64298 < k → k % 4 = 0 →
  (goldbachPrimes k).Nonempty →
  ∃ q, q.Prime ∧ (k-q).Prime ∧ q*q+q ≤ k

/-- The corresponding bound for large even numbers congruent to two modulo four. -/
def H2 : Prop := ∀ k : ℕ, 64298 < k → k % 4 = 2 →
  (goldbachPrimes k).Nonempty →
  ∃ q, q.Prime ∧ (k-q).Prime ∧ q*q+q ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a307542_R1.H2 := by
  intro h1 h2 k hk
  by_contra hh
  by_cases small : k ≤ 64298
  · exact checked k hk.1 (by omega) small hk
  have hn : (goldbachPrimes k).Nonempty := by
    obtain ⟨_, p, hp, _⟩ := hk
    exact ⟨p, hp.1⟩
  have hm := Nat.even_iff.mp hk.1
  have hq : ∃ q, q.Prime ∧ (k-q).Prime ∧ q*q+q ≤ k := by
    by_cases h0 : k % 4 = 0
    · exact h1 k (by omega) h0 hn
    · exact h2 k (by omega) (by omega) hn
  obtain ⟨q, hq, hr, hle⟩ := hq
  exact excluded k q hq hr hle hk

end OMA.R_oeis_a307542_R1_H2_R1

