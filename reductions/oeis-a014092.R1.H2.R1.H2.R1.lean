import OMAReductions.R_oeis_a014092_R1_H2_R1
import Mathlib

/-!
Every `n` with `550 < n ≤ 750` that is not a sum of two primes is odd.
Even values are witnessed by a Goldbach pair; odd values are `decide`.
The tail stays split at `1500`.
-/

namespace OMA.R_oeis_a014092_R1_H2_R1_H2_R1

open OMA.S_oeis_a014092

private theorem exists_551 (hs : IsNotSumOfTwoPrimes 551) : Odd 551 :=
  by decide
private theorem exists_552 (hs : IsNotSumOfTwoPrimes 552) : Odd 552 :=
  absurd (by norm_num) (hs 5 547 (by norm_num) (by norm_num))
private theorem exists_553 (hs : IsNotSumOfTwoPrimes 553) : Odd 553 :=
  by decide
private theorem exists_554 (hs : IsNotSumOfTwoPrimes 554) : Odd 554 :=
  absurd (by norm_num) (hs 7 547 (by norm_num) (by norm_num))
private theorem exists_555 (hs : IsNotSumOfTwoPrimes 555) : Odd 555 :=
  by decide
private theorem exists_556 (hs : IsNotSumOfTwoPrimes 556) : Odd 556 :=
  absurd (by norm_num) (hs 47 509 (by norm_num) (by norm_num))
private theorem exists_557 (hs : IsNotSumOfTwoPrimes 557) : Odd 557 :=
  by decide
private theorem exists_558 (hs : IsNotSumOfTwoPrimes 558) : Odd 558 :=
  absurd (by norm_num) (hs 11 547 (by norm_num) (by norm_num))
private theorem exists_559 (hs : IsNotSumOfTwoPrimes 559) : Odd 559 :=
  by decide
private theorem exists_560 (hs : IsNotSumOfTwoPrimes 560) : Odd 560 :=
  absurd (by norm_num) (hs 3 557 (by norm_num) (by norm_num))
private theorem exists_561 (hs : IsNotSumOfTwoPrimes 561) : Odd 561 :=
  by decide
private theorem exists_562 (hs : IsNotSumOfTwoPrimes 562) : Odd 562 :=
  absurd (by norm_num) (hs 5 557 (by norm_num) (by norm_num))
private theorem exists_563 (hs : IsNotSumOfTwoPrimes 563) : Odd 563 :=
  by decide
private theorem exists_564 (hs : IsNotSumOfTwoPrimes 564) : Odd 564 :=
  absurd (by norm_num) (hs 7 557 (by norm_num) (by norm_num))
private theorem exists_565 (hs : IsNotSumOfTwoPrimes 565) : Odd 565 :=
  by decide
private theorem exists_566 (hs : IsNotSumOfTwoPrimes 566) : Odd 566 :=
  absurd (by norm_num) (hs 3 563 (by norm_num) (by norm_num))
private theorem exists_567 (hs : IsNotSumOfTwoPrimes 567) : Odd 567 :=
  by decide
private theorem exists_568 (hs : IsNotSumOfTwoPrimes 568) : Odd 568 :=
  absurd (by norm_num) (hs 5 563 (by norm_num) (by norm_num))
private theorem exists_569 (hs : IsNotSumOfTwoPrimes 569) : Odd 569 :=
  by decide
private theorem exists_570 (hs : IsNotSumOfTwoPrimes 570) : Odd 570 :=
  absurd (by norm_num) (hs 7 563 (by norm_num) (by norm_num))
private theorem exists_571 (hs : IsNotSumOfTwoPrimes 571) : Odd 571 :=
  by decide
private theorem exists_572 (hs : IsNotSumOfTwoPrimes 572) : Odd 572 :=
  absurd (by norm_num) (hs 3 569 (by norm_num) (by norm_num))
private theorem exists_573 (hs : IsNotSumOfTwoPrimes 573) : Odd 573 :=
  by decide
private theorem exists_574 (hs : IsNotSumOfTwoPrimes 574) : Odd 574 :=
  absurd (by norm_num) (hs 3 571 (by norm_num) (by norm_num))
private theorem exists_575 (hs : IsNotSumOfTwoPrimes 575) : Odd 575 :=
  by decide
private theorem exists_576 (hs : IsNotSumOfTwoPrimes 576) : Odd 576 :=
  absurd (by norm_num) (hs 5 571 (by norm_num) (by norm_num))
private theorem exists_577 (hs : IsNotSumOfTwoPrimes 577) : Odd 577 :=
  by decide
private theorem exists_578 (hs : IsNotSumOfTwoPrimes 578) : Odd 578 :=
  absurd (by norm_num) (hs 7 571 (by norm_num) (by norm_num))
private theorem exists_579 (hs : IsNotSumOfTwoPrimes 579) : Odd 579 :=
  by decide
private theorem exists_580 (hs : IsNotSumOfTwoPrimes 580) : Odd 580 :=
  absurd (by norm_num) (hs 3 577 (by norm_num) (by norm_num))
private theorem exists_581 (hs : IsNotSumOfTwoPrimes 581) : Odd 581 :=
  by decide
private theorem exists_582 (hs : IsNotSumOfTwoPrimes 582) : Odd 582 :=
  absurd (by norm_num) (hs 5 577 (by norm_num) (by norm_num))
private theorem exists_583 (hs : IsNotSumOfTwoPrimes 583) : Odd 583 :=
  by decide
private theorem exists_584 (hs : IsNotSumOfTwoPrimes 584) : Odd 584 :=
  absurd (by norm_num) (hs 7 577 (by norm_num) (by norm_num))
private theorem exists_585 (hs : IsNotSumOfTwoPrimes 585) : Odd 585 :=
  by decide
private theorem exists_586 (hs : IsNotSumOfTwoPrimes 586) : Odd 586 :=
  absurd (by norm_num) (hs 17 569 (by norm_num) (by norm_num))
private theorem exists_587 (hs : IsNotSumOfTwoPrimes 587) : Odd 587 :=
  by decide
private theorem exists_588 (hs : IsNotSumOfTwoPrimes 588) : Odd 588 :=
  absurd (by norm_num) (hs 11 577 (by norm_num) (by norm_num))
private theorem exists_589 (hs : IsNotSumOfTwoPrimes 589) : Odd 589 :=
  by decide
private theorem exists_590 (hs : IsNotSumOfTwoPrimes 590) : Odd 590 :=
  absurd (by norm_num) (hs 3 587 (by norm_num) (by norm_num))
private theorem exists_591 (hs : IsNotSumOfTwoPrimes 591) : Odd 591 :=
  by decide
private theorem exists_592 (hs : IsNotSumOfTwoPrimes 592) : Odd 592 :=
  absurd (by norm_num) (hs 5 587 (by norm_num) (by norm_num))
private theorem exists_593 (hs : IsNotSumOfTwoPrimes 593) : Odd 593 :=
  by decide
private theorem exists_594 (hs : IsNotSumOfTwoPrimes 594) : Odd 594 :=
  absurd (by norm_num) (hs 7 587 (by norm_num) (by norm_num))
private theorem exists_595 (hs : IsNotSumOfTwoPrimes 595) : Odd 595 :=
  by decide
private theorem exists_596 (hs : IsNotSumOfTwoPrimes 596) : Odd 596 :=
  absurd (by norm_num) (hs 3 593 (by norm_num) (by norm_num))
private theorem exists_597 (hs : IsNotSumOfTwoPrimes 597) : Odd 597 :=
  by decide
private theorem exists_598 (hs : IsNotSumOfTwoPrimes 598) : Odd 598 :=
  absurd (by norm_num) (hs 5 593 (by norm_num) (by norm_num))
private theorem exists_599 (hs : IsNotSumOfTwoPrimes 599) : Odd 599 :=
  by decide
private theorem exists_600 (hs : IsNotSumOfTwoPrimes 600) : Odd 600 :=
  absurd (by norm_num) (hs 7 593 (by norm_num) (by norm_num))
private theorem exists_601 (hs : IsNotSumOfTwoPrimes 601) : Odd 601 :=
  by decide
private theorem exists_602 (hs : IsNotSumOfTwoPrimes 602) : Odd 602 :=
  absurd (by norm_num) (hs 3 599 (by norm_num) (by norm_num))
private theorem exists_603 (hs : IsNotSumOfTwoPrimes 603) : Odd 603 :=
  by decide
private theorem exists_604 (hs : IsNotSumOfTwoPrimes 604) : Odd 604 :=
  absurd (by norm_num) (hs 3 601 (by norm_num) (by norm_num))
private theorem exists_605 (hs : IsNotSumOfTwoPrimes 605) : Odd 605 :=
  by decide
private theorem exists_606 (hs : IsNotSumOfTwoPrimes 606) : Odd 606 :=
  absurd (by norm_num) (hs 5 601 (by norm_num) (by norm_num))
private theorem exists_607 (hs : IsNotSumOfTwoPrimes 607) : Odd 607 :=
  by decide
private theorem exists_608 (hs : IsNotSumOfTwoPrimes 608) : Odd 608 :=
  absurd (by norm_num) (hs 7 601 (by norm_num) (by norm_num))
private theorem exists_609 (hs : IsNotSumOfTwoPrimes 609) : Odd 609 :=
  by decide
private theorem exists_610 (hs : IsNotSumOfTwoPrimes 610) : Odd 610 :=
  absurd (by norm_num) (hs 3 607 (by norm_num) (by norm_num))
private theorem exists_611 (hs : IsNotSumOfTwoPrimes 611) : Odd 611 :=
  by decide
private theorem exists_612 (hs : IsNotSumOfTwoPrimes 612) : Odd 612 :=
  absurd (by norm_num) (hs 5 607 (by norm_num) (by norm_num))
private theorem exists_613 (hs : IsNotSumOfTwoPrimes 613) : Odd 613 :=
  by decide
private theorem exists_614 (hs : IsNotSumOfTwoPrimes 614) : Odd 614 :=
  absurd (by norm_num) (hs 7 607 (by norm_num) (by norm_num))
private theorem exists_615 (hs : IsNotSumOfTwoPrimes 615) : Odd 615 :=
  by decide
private theorem exists_616 (hs : IsNotSumOfTwoPrimes 616) : Odd 616 :=
  absurd (by norm_num) (hs 3 613 (by norm_num) (by norm_num))
private theorem exists_617 (hs : IsNotSumOfTwoPrimes 617) : Odd 617 :=
  by decide
private theorem exists_618 (hs : IsNotSumOfTwoPrimes 618) : Odd 618 :=
  absurd (by norm_num) (hs 5 613 (by norm_num) (by norm_num))
private theorem exists_619 (hs : IsNotSumOfTwoPrimes 619) : Odd 619 :=
  by decide
private theorem exists_620 (hs : IsNotSumOfTwoPrimes 620) : Odd 620 :=
  absurd (by norm_num) (hs 3 617 (by norm_num) (by norm_num))
private theorem exists_621 (hs : IsNotSumOfTwoPrimes 621) : Odd 621 :=
  by decide
private theorem exists_622 (hs : IsNotSumOfTwoPrimes 622) : Odd 622 :=
  absurd (by norm_num) (hs 3 619 (by norm_num) (by norm_num))
private theorem exists_623 (hs : IsNotSumOfTwoPrimes 623) : Odd 623 :=
  by decide
private theorem exists_624 (hs : IsNotSumOfTwoPrimes 624) : Odd 624 :=
  absurd (by norm_num) (hs 5 619 (by norm_num) (by norm_num))
private theorem exists_625 (hs : IsNotSumOfTwoPrimes 625) : Odd 625 :=
  by decide
private theorem exists_626 (hs : IsNotSumOfTwoPrimes 626) : Odd 626 :=
  absurd (by norm_num) (hs 7 619 (by norm_num) (by norm_num))
private theorem exists_627 (hs : IsNotSumOfTwoPrimes 627) : Odd 627 :=
  by decide
private theorem exists_628 (hs : IsNotSumOfTwoPrimes 628) : Odd 628 :=
  absurd (by norm_num) (hs 11 617 (by norm_num) (by norm_num))
private theorem exists_629 (hs : IsNotSumOfTwoPrimes 629) : Odd 629 :=
  by decide
private theorem exists_630 (hs : IsNotSumOfTwoPrimes 630) : Odd 630 :=
  absurd (by norm_num) (hs 11 619 (by norm_num) (by norm_num))
private theorem exists_631 (hs : IsNotSumOfTwoPrimes 631) : Odd 631 :=
  by decide
private theorem exists_632 (hs : IsNotSumOfTwoPrimes 632) : Odd 632 :=
  absurd (by norm_num) (hs 13 619 (by norm_num) (by norm_num))
private theorem exists_633 (hs : IsNotSumOfTwoPrimes 633) : Odd 633 :=
  by decide
private theorem exists_634 (hs : IsNotSumOfTwoPrimes 634) : Odd 634 :=
  absurd (by norm_num) (hs 3 631 (by norm_num) (by norm_num))
private theorem exists_635 (hs : IsNotSumOfTwoPrimes 635) : Odd 635 :=
  by decide
private theorem exists_636 (hs : IsNotSumOfTwoPrimes 636) : Odd 636 :=
  absurd (by norm_num) (hs 5 631 (by norm_num) (by norm_num))
private theorem exists_637 (hs : IsNotSumOfTwoPrimes 637) : Odd 637 :=
  by decide
private theorem exists_638 (hs : IsNotSumOfTwoPrimes 638) : Odd 638 :=
  absurd (by norm_num) (hs 7 631 (by norm_num) (by norm_num))
private theorem exists_639 (hs : IsNotSumOfTwoPrimes 639) : Odd 639 :=
  by decide
private theorem exists_640 (hs : IsNotSumOfTwoPrimes 640) : Odd 640 :=
  absurd (by norm_num) (hs 23 617 (by norm_num) (by norm_num))
private theorem exists_641 (hs : IsNotSumOfTwoPrimes 641) : Odd 641 :=
  by decide
private theorem exists_642 (hs : IsNotSumOfTwoPrimes 642) : Odd 642 :=
  absurd (by norm_num) (hs 11 631 (by norm_num) (by norm_num))
private theorem exists_643 (hs : IsNotSumOfTwoPrimes 643) : Odd 643 :=
  by decide
private theorem exists_644 (hs : IsNotSumOfTwoPrimes 644) : Odd 644 :=
  absurd (by norm_num) (hs 3 641 (by norm_num) (by norm_num))
private theorem exists_645 (hs : IsNotSumOfTwoPrimes 645) : Odd 645 :=
  by decide
private theorem exists_646 (hs : IsNotSumOfTwoPrimes 646) : Odd 646 :=
  absurd (by norm_num) (hs 3 643 (by norm_num) (by norm_num))
private theorem exists_647 (hs : IsNotSumOfTwoPrimes 647) : Odd 647 :=
  by decide
private theorem exists_648 (hs : IsNotSumOfTwoPrimes 648) : Odd 648 :=
  absurd (by norm_num) (hs 5 643 (by norm_num) (by norm_num))
private theorem exists_649 (hs : IsNotSumOfTwoPrimes 649) : Odd 649 :=
  by decide
private theorem exists_650 (hs : IsNotSumOfTwoPrimes 650) : Odd 650 :=
  absurd (by norm_num) (hs 3 647 (by norm_num) (by norm_num))
private theorem exists_651 (hs : IsNotSumOfTwoPrimes 651) : Odd 651 :=
  by decide
private theorem exists_652 (hs : IsNotSumOfTwoPrimes 652) : Odd 652 :=
  absurd (by norm_num) (hs 5 647 (by norm_num) (by norm_num))
private theorem exists_653 (hs : IsNotSumOfTwoPrimes 653) : Odd 653 :=
  by decide
private theorem exists_654 (hs : IsNotSumOfTwoPrimes 654) : Odd 654 :=
  absurd (by norm_num) (hs 7 647 (by norm_num) (by norm_num))
private theorem exists_655 (hs : IsNotSumOfTwoPrimes 655) : Odd 655 :=
  by decide
private theorem exists_656 (hs : IsNotSumOfTwoPrimes 656) : Odd 656 :=
  absurd (by norm_num) (hs 3 653 (by norm_num) (by norm_num))
private theorem exists_657 (hs : IsNotSumOfTwoPrimes 657) : Odd 657 :=
  by decide
private theorem exists_658 (hs : IsNotSumOfTwoPrimes 658) : Odd 658 :=
  absurd (by norm_num) (hs 5 653 (by norm_num) (by norm_num))
private theorem exists_659 (hs : IsNotSumOfTwoPrimes 659) : Odd 659 :=
  by decide
private theorem exists_660 (hs : IsNotSumOfTwoPrimes 660) : Odd 660 :=
  absurd (by norm_num) (hs 7 653 (by norm_num) (by norm_num))
private theorem exists_661 (hs : IsNotSumOfTwoPrimes 661) : Odd 661 :=
  by decide
private theorem exists_662 (hs : IsNotSumOfTwoPrimes 662) : Odd 662 :=
  absurd (by norm_num) (hs 3 659 (by norm_num) (by norm_num))
private theorem exists_663 (hs : IsNotSumOfTwoPrimes 663) : Odd 663 :=
  by decide
private theorem exists_664 (hs : IsNotSumOfTwoPrimes 664) : Odd 664 :=
  absurd (by norm_num) (hs 3 661 (by norm_num) (by norm_num))
private theorem exists_665 (hs : IsNotSumOfTwoPrimes 665) : Odd 665 :=
  by decide
private theorem exists_666 (hs : IsNotSumOfTwoPrimes 666) : Odd 666 :=
  absurd (by norm_num) (hs 5 661 (by norm_num) (by norm_num))
private theorem exists_667 (hs : IsNotSumOfTwoPrimes 667) : Odd 667 :=
  by decide
private theorem exists_668 (hs : IsNotSumOfTwoPrimes 668) : Odd 668 :=
  absurd (by norm_num) (hs 7 661 (by norm_num) (by norm_num))
private theorem exists_669 (hs : IsNotSumOfTwoPrimes 669) : Odd 669 :=
  by decide
private theorem exists_670 (hs : IsNotSumOfTwoPrimes 670) : Odd 670 :=
  absurd (by norm_num) (hs 11 659 (by norm_num) (by norm_num))
private theorem exists_671 (hs : IsNotSumOfTwoPrimes 671) : Odd 671 :=
  by decide
private theorem exists_672 (hs : IsNotSumOfTwoPrimes 672) : Odd 672 :=
  absurd (by norm_num) (hs 11 661 (by norm_num) (by norm_num))
private theorem exists_673 (hs : IsNotSumOfTwoPrimes 673) : Odd 673 :=
  by decide
private theorem exists_674 (hs : IsNotSumOfTwoPrimes 674) : Odd 674 :=
  absurd (by norm_num) (hs 13 661 (by norm_num) (by norm_num))
private theorem exists_675 (hs : IsNotSumOfTwoPrimes 675) : Odd 675 :=
  by decide
private theorem exists_676 (hs : IsNotSumOfTwoPrimes 676) : Odd 676 :=
  absurd (by norm_num) (hs 3 673 (by norm_num) (by norm_num))
private theorem exists_677 (hs : IsNotSumOfTwoPrimes 677) : Odd 677 :=
  by decide
private theorem exists_678 (hs : IsNotSumOfTwoPrimes 678) : Odd 678 :=
  absurd (by norm_num) (hs 5 673 (by norm_num) (by norm_num))
private theorem exists_679 (hs : IsNotSumOfTwoPrimes 679) : Odd 679 :=
  by decide
private theorem exists_680 (hs : IsNotSumOfTwoPrimes 680) : Odd 680 :=
  absurd (by norm_num) (hs 3 677 (by norm_num) (by norm_num))
private theorem exists_681 (hs : IsNotSumOfTwoPrimes 681) : Odd 681 :=
  by decide
private theorem exists_682 (hs : IsNotSumOfTwoPrimes 682) : Odd 682 :=
  absurd (by norm_num) (hs 5 677 (by norm_num) (by norm_num))
private theorem exists_683 (hs : IsNotSumOfTwoPrimes 683) : Odd 683 :=
  by decide
private theorem exists_684 (hs : IsNotSumOfTwoPrimes 684) : Odd 684 :=
  absurd (by norm_num) (hs 7 677 (by norm_num) (by norm_num))
private theorem exists_685 (hs : IsNotSumOfTwoPrimes 685) : Odd 685 :=
  by decide
private theorem exists_686 (hs : IsNotSumOfTwoPrimes 686) : Odd 686 :=
  absurd (by norm_num) (hs 3 683 (by norm_num) (by norm_num))
private theorem exists_687 (hs : IsNotSumOfTwoPrimes 687) : Odd 687 :=
  by decide
private theorem exists_688 (hs : IsNotSumOfTwoPrimes 688) : Odd 688 :=
  absurd (by norm_num) (hs 5 683 (by norm_num) (by norm_num))
private theorem exists_689 (hs : IsNotSumOfTwoPrimes 689) : Odd 689 :=
  by decide
private theorem exists_690 (hs : IsNotSumOfTwoPrimes 690) : Odd 690 :=
  absurd (by norm_num) (hs 7 683 (by norm_num) (by norm_num))
private theorem exists_691 (hs : IsNotSumOfTwoPrimes 691) : Odd 691 :=
  by decide
private theorem exists_692 (hs : IsNotSumOfTwoPrimes 692) : Odd 692 :=
  absurd (by norm_num) (hs 19 673 (by norm_num) (by norm_num))
private theorem exists_693 (hs : IsNotSumOfTwoPrimes 693) : Odd 693 :=
  by decide
private theorem exists_694 (hs : IsNotSumOfTwoPrimes 694) : Odd 694 :=
  absurd (by norm_num) (hs 3 691 (by norm_num) (by norm_num))
private theorem exists_695 (hs : IsNotSumOfTwoPrimes 695) : Odd 695 :=
  by decide
private theorem exists_696 (hs : IsNotSumOfTwoPrimes 696) : Odd 696 :=
  absurd (by norm_num) (hs 5 691 (by norm_num) (by norm_num))
private theorem exists_697 (hs : IsNotSumOfTwoPrimes 697) : Odd 697 :=
  by decide
private theorem exists_698 (hs : IsNotSumOfTwoPrimes 698) : Odd 698 :=
  absurd (by norm_num) (hs 7 691 (by norm_num) (by norm_num))
private theorem exists_699 (hs : IsNotSumOfTwoPrimes 699) : Odd 699 :=
  by decide
private theorem exists_700 (hs : IsNotSumOfTwoPrimes 700) : Odd 700 :=
  absurd (by norm_num) (hs 17 683 (by norm_num) (by norm_num))
private theorem exists_701 (hs : IsNotSumOfTwoPrimes 701) : Odd 701 :=
  by decide
private theorem exists_702 (hs : IsNotSumOfTwoPrimes 702) : Odd 702 :=
  absurd (by norm_num) (hs 11 691 (by norm_num) (by norm_num))
private theorem exists_703 (hs : IsNotSumOfTwoPrimes 703) : Odd 703 :=
  by decide
private theorem exists_704 (hs : IsNotSumOfTwoPrimes 704) : Odd 704 :=
  absurd (by norm_num) (hs 3 701 (by norm_num) (by norm_num))
private theorem exists_705 (hs : IsNotSumOfTwoPrimes 705) : Odd 705 :=
  by decide
private theorem exists_706 (hs : IsNotSumOfTwoPrimes 706) : Odd 706 :=
  absurd (by norm_num) (hs 5 701 (by norm_num) (by norm_num))
private theorem exists_707 (hs : IsNotSumOfTwoPrimes 707) : Odd 707 :=
  by decide
private theorem exists_708 (hs : IsNotSumOfTwoPrimes 708) : Odd 708 :=
  absurd (by norm_num) (hs 7 701 (by norm_num) (by norm_num))
private theorem exists_709 (hs : IsNotSumOfTwoPrimes 709) : Odd 709 :=
  by decide
private theorem exists_710 (hs : IsNotSumOfTwoPrimes 710) : Odd 710 :=
  absurd (by norm_num) (hs 19 691 (by norm_num) (by norm_num))
private theorem exists_711 (hs : IsNotSumOfTwoPrimes 711) : Odd 711 :=
  by decide
private theorem exists_712 (hs : IsNotSumOfTwoPrimes 712) : Odd 712 :=
  absurd (by norm_num) (hs 3 709 (by norm_num) (by norm_num))
private theorem exists_713 (hs : IsNotSumOfTwoPrimes 713) : Odd 713 :=
  by decide
private theorem exists_714 (hs : IsNotSumOfTwoPrimes 714) : Odd 714 :=
  absurd (by norm_num) (hs 5 709 (by norm_num) (by norm_num))
private theorem exists_715 (hs : IsNotSumOfTwoPrimes 715) : Odd 715 :=
  by decide
private theorem exists_716 (hs : IsNotSumOfTwoPrimes 716) : Odd 716 :=
  absurd (by norm_num) (hs 7 709 (by norm_num) (by norm_num))
private theorem exists_717 (hs : IsNotSumOfTwoPrimes 717) : Odd 717 :=
  by decide
private theorem exists_718 (hs : IsNotSumOfTwoPrimes 718) : Odd 718 :=
  absurd (by norm_num) (hs 17 701 (by norm_num) (by norm_num))
private theorem exists_719 (hs : IsNotSumOfTwoPrimes 719) : Odd 719 :=
  by decide
private theorem exists_720 (hs : IsNotSumOfTwoPrimes 720) : Odd 720 :=
  absurd (by norm_num) (hs 11 709 (by norm_num) (by norm_num))
private theorem exists_721 (hs : IsNotSumOfTwoPrimes 721) : Odd 721 :=
  by decide
private theorem exists_722 (hs : IsNotSumOfTwoPrimes 722) : Odd 722 :=
  absurd (by norm_num) (hs 3 719 (by norm_num) (by norm_num))
private theorem exists_723 (hs : IsNotSumOfTwoPrimes 723) : Odd 723 :=
  by decide
private theorem exists_724 (hs : IsNotSumOfTwoPrimes 724) : Odd 724 :=
  absurd (by norm_num) (hs 5 719 (by norm_num) (by norm_num))
private theorem exists_725 (hs : IsNotSumOfTwoPrimes 725) : Odd 725 :=
  by decide
private theorem exists_726 (hs : IsNotSumOfTwoPrimes 726) : Odd 726 :=
  absurd (by norm_num) (hs 7 719 (by norm_num) (by norm_num))
private theorem exists_727 (hs : IsNotSumOfTwoPrimes 727) : Odd 727 :=
  by decide
private theorem exists_728 (hs : IsNotSumOfTwoPrimes 728) : Odd 728 :=
  absurd (by norm_num) (hs 19 709 (by norm_num) (by norm_num))
private theorem exists_729 (hs : IsNotSumOfTwoPrimes 729) : Odd 729 :=
  by decide
private theorem exists_730 (hs : IsNotSumOfTwoPrimes 730) : Odd 730 :=
  absurd (by norm_num) (hs 3 727 (by norm_num) (by norm_num))
private theorem exists_731 (hs : IsNotSumOfTwoPrimes 731) : Odd 731 :=
  by decide
private theorem exists_732 (hs : IsNotSumOfTwoPrimes 732) : Odd 732 :=
  absurd (by norm_num) (hs 5 727 (by norm_num) (by norm_num))
private theorem exists_733 (hs : IsNotSumOfTwoPrimes 733) : Odd 733 :=
  by decide
private theorem exists_734 (hs : IsNotSumOfTwoPrimes 734) : Odd 734 :=
  absurd (by norm_num) (hs 7 727 (by norm_num) (by norm_num))
private theorem exists_735 (hs : IsNotSumOfTwoPrimes 735) : Odd 735 :=
  by decide
private theorem exists_736 (hs : IsNotSumOfTwoPrimes 736) : Odd 736 :=
  absurd (by norm_num) (hs 3 733 (by norm_num) (by norm_num))
private theorem exists_737 (hs : IsNotSumOfTwoPrimes 737) : Odd 737 :=
  by decide
private theorem exists_738 (hs : IsNotSumOfTwoPrimes 738) : Odd 738 :=
  absurd (by norm_num) (hs 5 733 (by norm_num) (by norm_num))
private theorem exists_739 (hs : IsNotSumOfTwoPrimes 739) : Odd 739 :=
  by decide
private theorem exists_740 (hs : IsNotSumOfTwoPrimes 740) : Odd 740 :=
  absurd (by norm_num) (hs 7 733 (by norm_num) (by norm_num))
private theorem exists_741 (hs : IsNotSumOfTwoPrimes 741) : Odd 741 :=
  by decide
private theorem exists_742 (hs : IsNotSumOfTwoPrimes 742) : Odd 742 :=
  absurd (by norm_num) (hs 3 739 (by norm_num) (by norm_num))
private theorem exists_743 (hs : IsNotSumOfTwoPrimes 743) : Odd 743 :=
  by decide
private theorem exists_744 (hs : IsNotSumOfTwoPrimes 744) : Odd 744 :=
  absurd (by norm_num) (hs 5 739 (by norm_num) (by norm_num))
private theorem exists_745 (hs : IsNotSumOfTwoPrimes 745) : Odd 745 :=
  by decide
private theorem exists_746 (hs : IsNotSumOfTwoPrimes 746) : Odd 746 :=
  absurd (by norm_num) (hs 3 743 (by norm_num) (by norm_num))
private theorem exists_747 (hs : IsNotSumOfTwoPrimes 747) : Odd 747 :=
  by decide
private theorem exists_748 (hs : IsNotSumOfTwoPrimes 748) : Odd 748 :=
  absurd (by norm_num) (hs 5 743 (by norm_num) (by norm_num))
private theorem exists_749 (hs : IsNotSumOfTwoPrimes 749) : Odd 749 :=
  by decide
private theorem exists_750 (hs : IsNotSumOfTwoPrimes 750) : Odd 750 :=
  absurd (by norm_num) (hs 7 743 (by norm_num) (by norm_num))
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_551 hs
  · exact exists_552 hs
  · exact exists_553 hs
  · exact exists_554 hs
  · exact exists_555 hs
  · exact exists_556 hs
  · exact exists_557 hs
  · exact exists_558 hs
  · exact exists_559 hs
  · exact exists_560 hs
  · exact exists_561 hs
  · exact exists_562 hs
  · exact exists_563 hs
  · exact exists_564 hs
  · exact exists_565 hs
  · exact exists_566 hs
  · exact exists_567 hs
  · exact exists_568 hs
  · exact exists_569 hs
  · exact exists_570 hs
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_571 hs
  · exact exists_572 hs
  · exact exists_573 hs
  · exact exists_574 hs
  · exact exists_575 hs
  · exact exists_576 hs
  · exact exists_577 hs
  · exact exists_578 hs
  · exact exists_579 hs
  · exact exists_580 hs
  · exact exists_581 hs
  · exact exists_582 hs
  · exact exists_583 hs
  · exact exists_584 hs
  · exact exists_585 hs
  · exact exists_586 hs
  · exact exists_587 hs
  · exact exists_588 hs
  · exact exists_589 hs
  · exact exists_590 hs
private theorem exists_block_591_610 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 610)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_591 hs
  · exact exists_592 hs
  · exact exists_593 hs
  · exact exists_594 hs
  · exact exists_595 hs
  · exact exists_596 hs
  · exact exists_597 hs
  · exact exists_598 hs
  · exact exists_599 hs
  · exact exists_600 hs
  · exact exists_601 hs
  · exact exists_602 hs
  · exact exists_603 hs
  · exact exists_604 hs
  · exact exists_605 hs
  · exact exists_606 hs
  · exact exists_607 hs
  · exact exists_608 hs
  · exact exists_609 hs
  · exact exists_610 hs
private theorem exists_block_611_630 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 630)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_611 hs
  · exact exists_612 hs
  · exact exists_613 hs
  · exact exists_614 hs
  · exact exists_615 hs
  · exact exists_616 hs
  · exact exists_617 hs
  · exact exists_618 hs
  · exact exists_619 hs
  · exact exists_620 hs
  · exact exists_621 hs
  · exact exists_622 hs
  · exact exists_623 hs
  · exact exists_624 hs
  · exact exists_625 hs
  · exact exists_626 hs
  · exact exists_627 hs
  · exact exists_628 hs
  · exact exists_629 hs
  · exact exists_630 hs
private theorem exists_block_631_650 (n : ℕ) (hlo : 631 ≤ n) (hhi : n ≤ 650)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_631 hs
  · exact exists_632 hs
  · exact exists_633 hs
  · exact exists_634 hs
  · exact exists_635 hs
  · exact exists_636 hs
  · exact exists_637 hs
  · exact exists_638 hs
  · exact exists_639 hs
  · exact exists_640 hs
  · exact exists_641 hs
  · exact exists_642 hs
  · exact exists_643 hs
  · exact exists_644 hs
  · exact exists_645 hs
  · exact exists_646 hs
  · exact exists_647 hs
  · exact exists_648 hs
  · exact exists_649 hs
  · exact exists_650 hs
private theorem exists_block_651_670 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 670)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_651 hs
  · exact exists_652 hs
  · exact exists_653 hs
  · exact exists_654 hs
  · exact exists_655 hs
  · exact exists_656 hs
  · exact exists_657 hs
  · exact exists_658 hs
  · exact exists_659 hs
  · exact exists_660 hs
  · exact exists_661 hs
  · exact exists_662 hs
  · exact exists_663 hs
  · exact exists_664 hs
  · exact exists_665 hs
  · exact exists_666 hs
  · exact exists_667 hs
  · exact exists_668 hs
  · exact exists_669 hs
  · exact exists_670 hs
private theorem exists_block_671_690 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 690)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_671 hs
  · exact exists_672 hs
  · exact exists_673 hs
  · exact exists_674 hs
  · exact exists_675 hs
  · exact exists_676 hs
  · exact exists_677 hs
  · exact exists_678 hs
  · exact exists_679 hs
  · exact exists_680 hs
  · exact exists_681 hs
  · exact exists_682 hs
  · exact exists_683 hs
  · exact exists_684 hs
  · exact exists_685 hs
  · exact exists_686 hs
  · exact exists_687 hs
  · exact exists_688 hs
  · exact exists_689 hs
  · exact exists_690 hs
private theorem exists_block_691_710 (n : ℕ) (hlo : 691 ≤ n) (hhi : n ≤ 710)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_691 hs
  · exact exists_692 hs
  · exact exists_693 hs
  · exact exists_694 hs
  · exact exists_695 hs
  · exact exists_696 hs
  · exact exists_697 hs
  · exact exists_698 hs
  · exact exists_699 hs
  · exact exists_700 hs
  · exact exists_701 hs
  · exact exists_702 hs
  · exact exists_703 hs
  · exact exists_704 hs
  · exact exists_705 hs
  · exact exists_706 hs
  · exact exists_707 hs
  · exact exists_708 hs
  · exact exists_709 hs
  · exact exists_710 hs
private theorem exists_block_711_730 (n : ℕ) (hlo : 711 ≤ n) (hhi : n ≤ 730)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_711 hs
  · exact exists_712 hs
  · exact exists_713 hs
  · exact exists_714 hs
  · exact exists_715 hs
  · exact exists_716 hs
  · exact exists_717 hs
  · exact exists_718 hs
  · exact exists_719 hs
  · exact exists_720 hs
  · exact exists_721 hs
  · exact exists_722 hs
  · exact exists_723 hs
  · exact exists_724 hs
  · exact exists_725 hs
  · exact exists_726 hs
  · exact exists_727 hs
  · exact exists_728 hs
  · exact exists_729 hs
  · exact exists_730 hs
private theorem exists_block_731_750 (n : ℕ) (hlo : 731 ≤ n) (hhi : n ≤ 750)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact exists_731 hs
  · exact exists_732 hs
  · exact exists_733 hs
  · exact exists_734 hs
  · exact exists_735 hs
  · exact exists_736 hs
  · exact exists_737 hs
  · exact exists_738 hs
  · exact exists_739 hs
  · exact exists_740 hs
  · exact exists_741 hs
  · exact exists_742 hs
  · exact exists_743 hs
  · exact exists_744 hs
  · exact exists_745 hs
  · exact exists_746 hs
  · exact exists_747 hs
  · exact exists_748 hs
  · exact exists_749 hs
  · exact exists_750 hs
private theorem finite (n : ℕ) (hn : 550 < n) (hN : n ≤ 750) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  rcases Nat.lt_or_ge n 571 with h0 | h0
  · exact exists_block_551_570 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h0) hs
  rcases Nat.lt_or_ge n 591 with h1 | h1
  · exact exists_block_571_590 n h0 (Nat.lt_succ_iff.mp h1) hs
  rcases Nat.lt_or_ge n 611 with h2 | h2
  · exact exists_block_591_610 n h1 (Nat.lt_succ_iff.mp h2) hs
  rcases Nat.lt_or_ge n 631 with h3 | h3
  · exact exists_block_611_630 n h2 (Nat.lt_succ_iff.mp h3) hs
  rcases Nat.lt_or_ge n 651 with h4 | h4
  · exact exists_block_631_650 n h3 (Nat.lt_succ_iff.mp h4) hs
  rcases Nat.lt_or_ge n 671 with h5 | h5
  · exact exists_block_651_670 n h4 (Nat.lt_succ_iff.mp h5) hs
  rcases Nat.lt_or_ge n 691 with h6 | h6
  · exact exists_block_671_690 n h5 (Nat.lt_succ_iff.mp h6) hs
  rcases Nat.lt_or_ge n 711 with h7 | h7
  · exact exists_block_691_710 n h6 (Nat.lt_succ_iff.mp h7) hs
  rcases Nat.lt_or_ge n 731 with h8 | h8
  · exact exists_block_711_730 n h7 (Nat.lt_succ_iff.mp h8) hs
  exact exists_block_731_750 n h8 hN hs

def H1 : Prop :=
  ∀ n : ℕ, 750 < n → n ≤ 1500 → IsNotSumOfTwoPrimes n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 1500 < n → IsNotSumOfTwoPrimes n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1_H2_R1.H2 := by
  intro hmid hrest n hn hs
  by_cases hsmall : n ≤ 750
  · exact finite n hn hsmall hs
  · by_cases hcut : n ≤ 1500
    · exact hmid n (by omega) hcut hs
    · exact hrest n (by omega) hs

end OMA.R_oeis_a014092_R1_H2_R1_H2_R1
