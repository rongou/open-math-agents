import OMAReductions.R_oeis_a064915_R1_H2_R1
import Mathlib

/-
  Every m with 630 < m ≤ 780 and ¬ 3 ∣ m has a prime q with 2m - 9q prime.
  The leftover is every such m > 780.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1

private theorem exists_631 (hd : (¬ 3 ∣ 631)) : ∃ q : ℕ, q.Prime ∧ (2 * 631 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_632 (hd : (¬ 3 ∣ 632)) : ∃ q : ℕ, q.Prime ∧ (2 * 632 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_633 (hd : (¬ 3 ∣ 633)) : ∃ q : ℕ, q.Prime ∧ (2 * 633 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_634 (hd : (¬ 3 ∣ 634)) : ∃ q : ℕ, q.Prime ∧ (2 * 634 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_635 (hd : (¬ 3 ∣ 635)) : ∃ q : ℕ, q.Prime ∧ (2 * 635 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_636 (hd : (¬ 3 ∣ 636)) : ∃ q : ℕ, q.Prime ∧ (2 * 636 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_637 (hd : (¬ 3 ∣ 637)) : ∃ q : ℕ, q.Prime ∧ (2 * 637 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_638 (hd : (¬ 3 ∣ 638)) : ∃ q : ℕ, q.Prime ∧ (2 * 638 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_639 (hd : (¬ 3 ∣ 639)) : ∃ q : ℕ, q.Prime ∧ (2 * 639 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_640 (hd : (¬ 3 ∣ 640)) : ∃ q : ℕ, q.Prime ∧ (2 * 640 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_641 (hd : (¬ 3 ∣ 641)) : ∃ q : ℕ, q.Prime ∧ (2 * 641 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_642 (hd : (¬ 3 ∣ 642)) : ∃ q : ℕ, q.Prime ∧ (2 * 642 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_643 (hd : (¬ 3 ∣ 643)) : ∃ q : ℕ, q.Prime ∧ (2 * 643 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_644 (hd : (¬ 3 ∣ 644)) : ∃ q : ℕ, q.Prime ∧ (2 * 644 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_645 (hd : (¬ 3 ∣ 645)) : ∃ q : ℕ, q.Prime ∧ (2 * 645 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_646 (hd : (¬ 3 ∣ 646)) : ∃ q : ℕ, q.Prime ∧ (2 * 646 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_647 (hd : (¬ 3 ∣ 647)) : ∃ q : ℕ, q.Prime ∧ (2 * 647 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_648 (hd : (¬ 3 ∣ 648)) : ∃ q : ℕ, q.Prime ∧ (2 * 648 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_649 (hd : (¬ 3 ∣ 649)) : ∃ q : ℕ, q.Prime ∧ (2 * 649 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_650 (hd : (¬ 3 ∣ 650)) : ∃ q : ℕ, q.Prime ∧ (2 * 650 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_651 (hd : (¬ 3 ∣ 651)) : ∃ q : ℕ, q.Prime ∧ (2 * 651 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_652 (hd : (¬ 3 ∣ 652)) : ∃ q : ℕ, q.Prime ∧ (2 * 652 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_653 (hd : (¬ 3 ∣ 653)) : ∃ q : ℕ, q.Prime ∧ (2 * 653 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_654 (hd : (¬ 3 ∣ 654)) : ∃ q : ℕ, q.Prime ∧ (2 * 654 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_655 (hd : (¬ 3 ∣ 655)) : ∃ q : ℕ, q.Prime ∧ (2 * 655 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_656 (hd : (¬ 3 ∣ 656)) : ∃ q : ℕ, q.Prime ∧ (2 * 656 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_657 (hd : (¬ 3 ∣ 657)) : ∃ q : ℕ, q.Prime ∧ (2 * 657 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_658 (hd : (¬ 3 ∣ 658)) : ∃ q : ℕ, q.Prime ∧ (2 * 658 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_659 (hd : (¬ 3 ∣ 659)) : ∃ q : ℕ, q.Prime ∧ (2 * 659 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_660 (hd : (¬ 3 ∣ 660)) : ∃ q : ℕ, q.Prime ∧ (2 * 660 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_661 (hd : (¬ 3 ∣ 661)) : ∃ q : ℕ, q.Prime ∧ (2 * 661 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_662 (hd : (¬ 3 ∣ 662)) : ∃ q : ℕ, q.Prime ∧ (2 * 662 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_663 (hd : (¬ 3 ∣ 663)) : ∃ q : ℕ, q.Prime ∧ (2 * 663 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_664 (hd : (¬ 3 ∣ 664)) : ∃ q : ℕ, q.Prime ∧ (2 * 664 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_665 (hd : (¬ 3 ∣ 665)) : ∃ q : ℕ, q.Prime ∧ (2 * 665 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_666 (hd : (¬ 3 ∣ 666)) : ∃ q : ℕ, q.Prime ∧ (2 * 666 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_667 (hd : (¬ 3 ∣ 667)) : ∃ q : ℕ, q.Prime ∧ (2 * 667 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_668 (hd : (¬ 3 ∣ 668)) : ∃ q : ℕ, q.Prime ∧ (2 * 668 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_669 (hd : (¬ 3 ∣ 669)) : ∃ q : ℕ, q.Prime ∧ (2 * 669 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_670 (hd : (¬ 3 ∣ 670)) : ∃ q : ℕ, q.Prime ∧ (2 * 670 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_671 (hd : (¬ 3 ∣ 671)) : ∃ q : ℕ, q.Prime ∧ (2 * 671 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_672 (hd : (¬ 3 ∣ 672)) : ∃ q : ℕ, q.Prime ∧ (2 * 672 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_673 (hd : (¬ 3 ∣ 673)) : ∃ q : ℕ, q.Prime ∧ (2 * 673 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_674 (hd : (¬ 3 ∣ 674)) : ∃ q : ℕ, q.Prime ∧ (2 * 674 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_675 (hd : (¬ 3 ∣ 675)) : ∃ q : ℕ, q.Prime ∧ (2 * 675 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_676 (hd : (¬ 3 ∣ 676)) : ∃ q : ℕ, q.Prime ∧ (2 * 676 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_677 (hd : (¬ 3 ∣ 677)) : ∃ q : ℕ, q.Prime ∧ (2 * 677 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_678 (hd : (¬ 3 ∣ 678)) : ∃ q : ℕ, q.Prime ∧ (2 * 678 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_679 (hd : (¬ 3 ∣ 679)) : ∃ q : ℕ, q.Prime ∧ (2 * 679 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_680 (hd : (¬ 3 ∣ 680)) : ∃ q : ℕ, q.Prime ∧ (2 * 680 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_681 (hd : (¬ 3 ∣ 681)) : ∃ q : ℕ, q.Prime ∧ (2 * 681 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_682 (hd : (¬ 3 ∣ 682)) : ∃ q : ℕ, q.Prime ∧ (2 * 682 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_683 (hd : (¬ 3 ∣ 683)) : ∃ q : ℕ, q.Prime ∧ (2 * 683 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_684 (hd : (¬ 3 ∣ 684)) : ∃ q : ℕ, q.Prime ∧ (2 * 684 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_685 (hd : (¬ 3 ∣ 685)) : ∃ q : ℕ, q.Prime ∧ (2 * 685 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_686 (hd : (¬ 3 ∣ 686)) : ∃ q : ℕ, q.Prime ∧ (2 * 686 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_687 (hd : (¬ 3 ∣ 687)) : ∃ q : ℕ, q.Prime ∧ (2 * 687 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_688 (hd : (¬ 3 ∣ 688)) : ∃ q : ℕ, q.Prime ∧ (2 * 688 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_689 (hd : (¬ 3 ∣ 689)) : ∃ q : ℕ, q.Prime ∧ (2 * 689 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_690 (hd : (¬ 3 ∣ 690)) : ∃ q : ℕ, q.Prime ∧ (2 * 690 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_691 (hd : (¬ 3 ∣ 691)) : ∃ q : ℕ, q.Prime ∧ (2 * 691 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_692 (hd : (¬ 3 ∣ 692)) : ∃ q : ℕ, q.Prime ∧ (2 * 692 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_693 (hd : (¬ 3 ∣ 693)) : ∃ q : ℕ, q.Prime ∧ (2 * 693 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_694 (hd : (¬ 3 ∣ 694)) : ∃ q : ℕ, q.Prime ∧ (2 * 694 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_695 (hd : (¬ 3 ∣ 695)) : ∃ q : ℕ, q.Prime ∧ (2 * 695 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_696 (hd : (¬ 3 ∣ 696)) : ∃ q : ℕ, q.Prime ∧ (2 * 696 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_697 (hd : (¬ 3 ∣ 697)) : ∃ q : ℕ, q.Prime ∧ (2 * 697 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_698 (hd : (¬ 3 ∣ 698)) : ∃ q : ℕ, q.Prime ∧ (2 * 698 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_699 (hd : (¬ 3 ∣ 699)) : ∃ q : ℕ, q.Prime ∧ (2 * 699 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_700 (hd : (¬ 3 ∣ 700)) : ∃ q : ℕ, q.Prime ∧ (2 * 700 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_701 (hd : (¬ 3 ∣ 701)) : ∃ q : ℕ, q.Prime ∧ (2 * 701 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_702 (hd : (¬ 3 ∣ 702)) : ∃ q : ℕ, q.Prime ∧ (2 * 702 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_703 (hd : (¬ 3 ∣ 703)) : ∃ q : ℕ, q.Prime ∧ (2 * 703 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_704 (hd : (¬ 3 ∣ 704)) : ∃ q : ℕ, q.Prime ∧ (2 * 704 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_705 (hd : (¬ 3 ∣ 705)) : ∃ q : ℕ, q.Prime ∧ (2 * 705 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_706 (hd : (¬ 3 ∣ 706)) : ∃ q : ℕ, q.Prime ∧ (2 * 706 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_707 (hd : (¬ 3 ∣ 707)) : ∃ q : ℕ, q.Prime ∧ (2 * 707 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_708 (hd : (¬ 3 ∣ 708)) : ∃ q : ℕ, q.Prime ∧ (2 * 708 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_709 (hd : (¬ 3 ∣ 709)) : ∃ q : ℕ, q.Prime ∧ (2 * 709 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_710 (hd : (¬ 3 ∣ 710)) : ∃ q : ℕ, q.Prime ∧ (2 * 710 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_711 (hd : (¬ 3 ∣ 711)) : ∃ q : ℕ, q.Prime ∧ (2 * 711 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_712 (hd : (¬ 3 ∣ 712)) : ∃ q : ℕ, q.Prime ∧ (2 * 712 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_713 (hd : (¬ 3 ∣ 713)) : ∃ q : ℕ, q.Prime ∧ (2 * 713 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_714 (hd : (¬ 3 ∣ 714)) : ∃ q : ℕ, q.Prime ∧ (2 * 714 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_715 (hd : (¬ 3 ∣ 715)) : ∃ q : ℕ, q.Prime ∧ (2 * 715 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_716 (hd : (¬ 3 ∣ 716)) : ∃ q : ℕ, q.Prime ∧ (2 * 716 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_717 (hd : (¬ 3 ∣ 717)) : ∃ q : ℕ, q.Prime ∧ (2 * 717 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_718 (hd : (¬ 3 ∣ 718)) : ∃ q : ℕ, q.Prime ∧ (2 * 718 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_719 (hd : (¬ 3 ∣ 719)) : ∃ q : ℕ, q.Prime ∧ (2 * 719 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_720 (hd : (¬ 3 ∣ 720)) : ∃ q : ℕ, q.Prime ∧ (2 * 720 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_721 (hd : (¬ 3 ∣ 721)) : ∃ q : ℕ, q.Prime ∧ (2 * 721 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_722 (hd : (¬ 3 ∣ 722)) : ∃ q : ℕ, q.Prime ∧ (2 * 722 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_723 (hd : (¬ 3 ∣ 723)) : ∃ q : ℕ, q.Prime ∧ (2 * 723 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_724 (hd : (¬ 3 ∣ 724)) : ∃ q : ℕ, q.Prime ∧ (2 * 724 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_725 (hd : (¬ 3 ∣ 725)) : ∃ q : ℕ, q.Prime ∧ (2 * 725 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_726 (hd : (¬ 3 ∣ 726)) : ∃ q : ℕ, q.Prime ∧ (2 * 726 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_727 (hd : (¬ 3 ∣ 727)) : ∃ q : ℕ, q.Prime ∧ (2 * 727 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_728 (hd : (¬ 3 ∣ 728)) : ∃ q : ℕ, q.Prime ∧ (2 * 728 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_729 (hd : (¬ 3 ∣ 729)) : ∃ q : ℕ, q.Prime ∧ (2 * 729 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_730 (hd : (¬ 3 ∣ 730)) : ∃ q : ℕ, q.Prime ∧ (2 * 730 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_731 (hd : (¬ 3 ∣ 731)) : ∃ q : ℕ, q.Prime ∧ (2 * 731 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_732 (hd : (¬ 3 ∣ 732)) : ∃ q : ℕ, q.Prime ∧ (2 * 732 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_733 (hd : (¬ 3 ∣ 733)) : ∃ q : ℕ, q.Prime ∧ (2 * 733 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_734 (hd : (¬ 3 ∣ 734)) : ∃ q : ℕ, q.Prime ∧ (2 * 734 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_735 (hd : (¬ 3 ∣ 735)) : ∃ q : ℕ, q.Prime ∧ (2 * 735 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_736 (hd : (¬ 3 ∣ 736)) : ∃ q : ℕ, q.Prime ∧ (2 * 736 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_737 (hd : (¬ 3 ∣ 737)) : ∃ q : ℕ, q.Prime ∧ (2 * 737 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_738 (hd : (¬ 3 ∣ 738)) : ∃ q : ℕ, q.Prime ∧ (2 * 738 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_739 (hd : (¬ 3 ∣ 739)) : ∃ q : ℕ, q.Prime ∧ (2 * 739 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_740 (hd : (¬ 3 ∣ 740)) : ∃ q : ℕ, q.Prime ∧ (2 * 740 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_741 (hd : (¬ 3 ∣ 741)) : ∃ q : ℕ, q.Prime ∧ (2 * 741 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_742 (hd : (¬ 3 ∣ 742)) : ∃ q : ℕ, q.Prime ∧ (2 * 742 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_743 (hd : (¬ 3 ∣ 743)) : ∃ q : ℕ, q.Prime ∧ (2 * 743 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_744 (hd : (¬ 3 ∣ 744)) : ∃ q : ℕ, q.Prime ∧ (2 * 744 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_745 (hd : (¬ 3 ∣ 745)) : ∃ q : ℕ, q.Prime ∧ (2 * 745 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_746 (hd : (¬ 3 ∣ 746)) : ∃ q : ℕ, q.Prime ∧ (2 * 746 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_747 (hd : (¬ 3 ∣ 747)) : ∃ q : ℕ, q.Prime ∧ (2 * 747 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_748 (hd : (¬ 3 ∣ 748)) : ∃ q : ℕ, q.Prime ∧ (2 * 748 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_749 (hd : (¬ 3 ∣ 749)) : ∃ q : ℕ, q.Prime ∧ (2 * 749 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_750 (hd : (¬ 3 ∣ 750)) : ∃ q : ℕ, q.Prime ∧ (2 * 750 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_751 (hd : (¬ 3 ∣ 751)) : ∃ q : ℕ, q.Prime ∧ (2 * 751 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_752 (hd : (¬ 3 ∣ 752)) : ∃ q : ℕ, q.Prime ∧ (2 * 752 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_753 (hd : (¬ 3 ∣ 753)) : ∃ q : ℕ, q.Prime ∧ (2 * 753 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_754 (hd : (¬ 3 ∣ 754)) : ∃ q : ℕ, q.Prime ∧ (2 * 754 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_755 (hd : (¬ 3 ∣ 755)) : ∃ q : ℕ, q.Prime ∧ (2 * 755 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_756 (hd : (¬ 3 ∣ 756)) : ∃ q : ℕ, q.Prime ∧ (2 * 756 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_757 (hd : (¬ 3 ∣ 757)) : ∃ q : ℕ, q.Prime ∧ (2 * 757 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_758 (hd : (¬ 3 ∣ 758)) : ∃ q : ℕ, q.Prime ∧ (2 * 758 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_759 (hd : (¬ 3 ∣ 759)) : ∃ q : ℕ, q.Prime ∧ (2 * 759 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_760 (hd : (¬ 3 ∣ 760)) : ∃ q : ℕ, q.Prime ∧ (2 * 760 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_761 (hd : (¬ 3 ∣ 761)) : ∃ q : ℕ, q.Prime ∧ (2 * 761 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_762 (hd : (¬ 3 ∣ 762)) : ∃ q : ℕ, q.Prime ∧ (2 * 762 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_763 (hd : (¬ 3 ∣ 763)) : ∃ q : ℕ, q.Prime ∧ (2 * 763 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_764 (hd : (¬ 3 ∣ 764)) : ∃ q : ℕ, q.Prime ∧ (2 * 764 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_765 (hd : (¬ 3 ∣ 765)) : ∃ q : ℕ, q.Prime ∧ (2 * 765 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_766 (hd : (¬ 3 ∣ 766)) : ∃ q : ℕ, q.Prime ∧ (2 * 766 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_767 (hd : (¬ 3 ∣ 767)) : ∃ q : ℕ, q.Prime ∧ (2 * 767 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_768 (hd : (¬ 3 ∣ 768)) : ∃ q : ℕ, q.Prime ∧ (2 * 768 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_769 (hd : (¬ 3 ∣ 769)) : ∃ q : ℕ, q.Prime ∧ (2 * 769 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_770 (hd : (¬ 3 ∣ 770)) : ∃ q : ℕ, q.Prime ∧ (2 * 770 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_771 (hd : (¬ 3 ∣ 771)) : ∃ q : ℕ, q.Prime ∧ (2 * 771 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_772 (hd : (¬ 3 ∣ 772)) : ∃ q : ℕ, q.Prime ∧ (2 * 772 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_773 (hd : (¬ 3 ∣ 773)) : ∃ q : ℕ, q.Prime ∧ (2 * 773 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_774 (hd : (¬ 3 ∣ 774)) : ∃ q : ℕ, q.Prime ∧ (2 * 774 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_775 (hd : (¬ 3 ∣ 775)) : ∃ q : ℕ, q.Prime ∧ (2 * 775 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_776 (hd : (¬ 3 ∣ 776)) : ∃ q : ℕ, q.Prime ∧ (2 * 776 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_777 (hd : (¬ 3 ∣ 777)) : ∃ q : ℕ, q.Prime ∧ (2 * 777 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_778 (hd : (¬ 3 ∣ 778)) : ∃ q : ℕ, q.Prime ∧ (2 * 778 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_779 (hd : (¬ 3 ∣ 779)) : ∃ q : ℕ, q.Prime ∧ (2 * 779 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_780 (hd : (¬ 3 ∣ 780)) : ∃ q : ℕ, q.Prime ∧ (2 * 780 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_block_631_650 (m : ℕ) (hlo : 631 ≤ m) (hhi : m ≤ 650) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_631 hd
  · exact exists_632 hd
  · exact exists_633 hd
  · exact exists_634 hd
  · exact exists_635 hd
  · exact exists_636 hd
  · exact exists_637 hd
  · exact exists_638 hd
  · exact exists_639 hd
  · exact exists_640 hd
  · exact exists_641 hd
  · exact exists_642 hd
  · exact exists_643 hd
  · exact exists_644 hd
  · exact exists_645 hd
  · exact exists_646 hd
  · exact exists_647 hd
  · exact exists_648 hd
  · exact exists_649 hd
  · exact exists_650 hd
private theorem exists_block_651_670 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 670) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_651 hd
  · exact exists_652 hd
  · exact exists_653 hd
  · exact exists_654 hd
  · exact exists_655 hd
  · exact exists_656 hd
  · exact exists_657 hd
  · exact exists_658 hd
  · exact exists_659 hd
  · exact exists_660 hd
  · exact exists_661 hd
  · exact exists_662 hd
  · exact exists_663 hd
  · exact exists_664 hd
  · exact exists_665 hd
  · exact exists_666 hd
  · exact exists_667 hd
  · exact exists_668 hd
  · exact exists_669 hd
  · exact exists_670 hd
private theorem exists_block_671_690 (m : ℕ) (hlo : 671 ≤ m) (hhi : m ≤ 690) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_671 hd
  · exact exists_672 hd
  · exact exists_673 hd
  · exact exists_674 hd
  · exact exists_675 hd
  · exact exists_676 hd
  · exact exists_677 hd
  · exact exists_678 hd
  · exact exists_679 hd
  · exact exists_680 hd
  · exact exists_681 hd
  · exact exists_682 hd
  · exact exists_683 hd
  · exact exists_684 hd
  · exact exists_685 hd
  · exact exists_686 hd
  · exact exists_687 hd
  · exact exists_688 hd
  · exact exists_689 hd
  · exact exists_690 hd
private theorem exists_block_691_710 (m : ℕ) (hlo : 691 ≤ m) (hhi : m ≤ 710) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_691 hd
  · exact exists_692 hd
  · exact exists_693 hd
  · exact exists_694 hd
  · exact exists_695 hd
  · exact exists_696 hd
  · exact exists_697 hd
  · exact exists_698 hd
  · exact exists_699 hd
  · exact exists_700 hd
  · exact exists_701 hd
  · exact exists_702 hd
  · exact exists_703 hd
  · exact exists_704 hd
  · exact exists_705 hd
  · exact exists_706 hd
  · exact exists_707 hd
  · exact exists_708 hd
  · exact exists_709 hd
  · exact exists_710 hd
private theorem exists_block_711_730 (m : ℕ) (hlo : 711 ≤ m) (hhi : m ≤ 730) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_711 hd
  · exact exists_712 hd
  · exact exists_713 hd
  · exact exists_714 hd
  · exact exists_715 hd
  · exact exists_716 hd
  · exact exists_717 hd
  · exact exists_718 hd
  · exact exists_719 hd
  · exact exists_720 hd
  · exact exists_721 hd
  · exact exists_722 hd
  · exact exists_723 hd
  · exact exists_724 hd
  · exact exists_725 hd
  · exact exists_726 hd
  · exact exists_727 hd
  · exact exists_728 hd
  · exact exists_729 hd
  · exact exists_730 hd
private theorem exists_block_731_750 (m : ℕ) (hlo : 731 ≤ m) (hhi : m ≤ 750) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_731 hd
  · exact exists_732 hd
  · exact exists_733 hd
  · exact exists_734 hd
  · exact exists_735 hd
  · exact exists_736 hd
  · exact exists_737 hd
  · exact exists_738 hd
  · exact exists_739 hd
  · exact exists_740 hd
  · exact exists_741 hd
  · exact exists_742 hd
  · exact exists_743 hd
  · exact exists_744 hd
  · exact exists_745 hd
  · exact exists_746 hd
  · exact exists_747 hd
  · exact exists_748 hd
  · exact exists_749 hd
  · exact exists_750 hd
private theorem exists_block_751_770 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 770) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_751 hd
  · exact exists_752 hd
  · exact exists_753 hd
  · exact exists_754 hd
  · exact exists_755 hd
  · exact exists_756 hd
  · exact exists_757 hd
  · exact exists_758 hd
  · exact exists_759 hd
  · exact exists_760 hd
  · exact exists_761 hd
  · exact exists_762 hd
  · exact exists_763 hd
  · exact exists_764 hd
  · exact exists_765 hd
  · exact exists_766 hd
  · exact exists_767 hd
  · exact exists_768 hd
  · exact exists_769 hd
  · exact exists_770 hd
private theorem exists_block_771_780 (m : ℕ) (hlo : 771 ≤ m) (hhi : m ≤ 780) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_771 hd
  · exact exists_772 hd
  · exact exists_773 hd
  · exact exists_774 hd
  · exact exists_775 hd
  · exact exists_776 hd
  · exact exists_777 hd
  · exact exists_778 hd
  · exact exists_779 hd
  · exact exists_780 hd

private theorem exists_of_range (m : ℕ) (hn : 630 < m) (hN : m ≤ 780) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 651 with h651 | h651
  · exact exists_block_631_650 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h651) hd
  rcases Nat.lt_or_ge m 671 with h671 | h671
  · exact exists_block_651_670 m h651 (Nat.lt_succ_iff.mp h671) hd
  rcases Nat.lt_or_ge m 691 with h691 | h691
  · exact exists_block_671_690 m h671 (Nat.lt_succ_iff.mp h691) hd
  rcases Nat.lt_or_ge m 711 with h711 | h711
  · exact exists_block_691_710 m h691 (Nat.lt_succ_iff.mp h711) hd
  rcases Nat.lt_or_ge m 731 with h731 | h731
  · exact exists_block_711_730 m h711 (Nat.lt_succ_iff.mp h731) hd
  rcases Nat.lt_or_ge m 751 with h751 | h751
  · exact exists_block_731_750 m h731 (Nat.lt_succ_iff.mp h751) hd
  rcases Nat.lt_or_ge m 771 with h771 | h771
  · exact exists_block_751_770 m h751 (Nat.lt_succ_iff.mp h771) hd
  exact exists_block_771_780 m h771 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 630 < m → m ≤ 780 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop :=
  ∀ m : ℕ, 780 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1.H1 := by
  intro h1 h2 m hm hd
  rcases Nat.lt_or_ge 780 m with h | h
  · exact h2 m h hd
  · exact h1 m hm h hd

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1
