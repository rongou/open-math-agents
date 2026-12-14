import OMAReductions.R_oeis_a159802_R1_H2_R1
import Mathlib

/-
  Every m with 650 < m ≤ 800 has a prime p with 4m^2 + 1 ≤ p < (2m+1)^2 - 2m.
  The leftover is every m > 800.
-/

namespace OMA.R_oeis_a159802_R1_H2_R1_H2_R1

private theorem exists_651 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 651 ^ 2 + 1 ≤ p ∧ p < (2 * 651 + 1) ^ 2 - 2 * 651 :=
  ⟨1695209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 652 ^ 2 + 1 ≤ p ∧ p < (2 * 652 + 1) ^ 2 - 2 * 652 :=
  ⟨1700423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 653 ^ 2 + 1 ≤ p ∧ p < (2 * 653 + 1) ^ 2 - 2 * 653 :=
  ⟨1705637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 654 ^ 2 + 1 ≤ p ∧ p < (2 * 654 + 1) ^ 2 - 2 * 654 :=
  ⟨1710869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 655 ^ 2 + 1 ≤ p ∧ p < (2 * 655 + 1) ^ 2 - 2 * 655 :=
  ⟨1716103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 656 ^ 2 + 1 ≤ p ∧ p < (2 * 656 + 1) ^ 2 - 2 * 656 :=
  ⟨1721347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 657 ^ 2 + 1 ≤ p ∧ p < (2 * 657 + 1) ^ 2 - 2 * 657 :=
  ⟨1726597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 658 ^ 2 + 1 ≤ p ∧ p < (2 * 658 + 1) ^ 2 - 2 * 658 :=
  ⟨1731857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 659 ^ 2 + 1 ≤ p ∧ p < (2 * 659 + 1) ^ 2 - 2 * 659 :=
  ⟨1737161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 660 ^ 2 + 1 ≤ p ∧ p < (2 * 660 + 1) ^ 2 - 2 * 660 :=
  ⟨1742401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 661 ^ 2 + 1 ≤ p ∧ p < (2 * 661 + 1) ^ 2 - 2 * 661 :=
  ⟨1747699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 662 ^ 2 + 1 ≤ p ∧ p < (2 * 662 + 1) ^ 2 - 2 * 662 :=
  ⟨1752977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 663 ^ 2 + 1 ≤ p ∧ p < (2 * 663 + 1) ^ 2 - 2 * 663 :=
  ⟨1758283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 664 ^ 2 + 1 ≤ p ∧ p < (2 * 664 + 1) ^ 2 - 2 * 664 :=
  ⟨1763603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 665 ^ 2 + 1 ≤ p ∧ p < (2 * 665 + 1) ^ 2 - 2 * 665 :=
  ⟨1768903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 666 ^ 2 + 1 ≤ p ∧ p < (2 * 666 + 1) ^ 2 - 2 * 666 :=
  ⟨1774247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 667 ^ 2 + 1 ≤ p ∧ p < (2 * 667 + 1) ^ 2 - 2 * 667 :=
  ⟨1779571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 668 ^ 2 + 1 ≤ p ∧ p < (2 * 668 + 1) ^ 2 - 2 * 668 :=
  ⟨1784903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 669 ^ 2 + 1 ≤ p ∧ p < (2 * 669 + 1) ^ 2 - 2 * 669 :=
  ⟨1790263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 670 ^ 2 + 1 ≤ p ∧ p < (2 * 670 + 1) ^ 2 - 2 * 670 :=
  ⟨1795601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 671 ^ 2 + 1 ≤ p ∧ p < (2 * 671 + 1) ^ 2 - 2 * 671 :=
  ⟨1800973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 672 ^ 2 + 1 ≤ p ∧ p < (2 * 672 + 1) ^ 2 - 2 * 672 :=
  ⟨1806341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 673 ^ 2 + 1 ≤ p ∧ p < (2 * 673 + 1) ^ 2 - 2 * 673 :=
  ⟨1811723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 674 ^ 2 + 1 ≤ p ∧ p < (2 * 674 + 1) ^ 2 - 2 * 674 :=
  ⟨1817131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 675 ^ 2 + 1 ≤ p ∧ p < (2 * 675 + 1) ^ 2 - 2 * 675 :=
  ⟨1822501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 676 ^ 2 + 1 ≤ p ∧ p < (2 * 676 + 1) ^ 2 - 2 * 676 :=
  ⟨1827929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 677 ^ 2 + 1 ≤ p ∧ p < (2 * 677 + 1) ^ 2 - 2 * 677 :=
  ⟨1833317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 678 ^ 2 + 1 ≤ p ∧ p < (2 * 678 + 1) ^ 2 - 2 * 678 :=
  ⟨1838741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 679 ^ 2 + 1 ≤ p ∧ p < (2 * 679 + 1) ^ 2 - 2 * 679 :=
  ⟨1844179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 680 ^ 2 + 1 ≤ p ∧ p < (2 * 680 + 1) ^ 2 - 2 * 680 :=
  ⟨1849609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 681 ^ 2 + 1 ≤ p ∧ p < (2 * 681 + 1) ^ 2 - 2 * 681 :=
  ⟨1855093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 682 ^ 2 + 1 ≤ p ∧ p < (2 * 682 + 1) ^ 2 - 2 * 682 :=
  ⟨1860503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 683 ^ 2 + 1 ≤ p ∧ p < (2 * 683 + 1) ^ 2 - 2 * 683 :=
  ⟨1865957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 684 ^ 2 + 1 ≤ p ∧ p < (2 * 684 + 1) ^ 2 - 2 * 684 :=
  ⟨1871437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 685 ^ 2 + 1 ≤ p ∧ p < (2 * 685 + 1) ^ 2 - 2 * 685 :=
  ⟨1876949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 686 ^ 2 + 1 ≤ p ∧ p < (2 * 686 + 1) ^ 2 - 2 * 686 :=
  ⟨1882403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 687 ^ 2 + 1 ≤ p ∧ p < (2 * 687 + 1) ^ 2 - 2 * 687 :=
  ⟨1887877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 688 ^ 2 + 1 ≤ p ∧ p < (2 * 688 + 1) ^ 2 - 2 * 688 :=
  ⟨1893377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 689 ^ 2 + 1 ≤ p ∧ p < (2 * 689 + 1) ^ 2 - 2 * 689 :=
  ⟨1898887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 690 ^ 2 + 1 ≤ p ∧ p < (2 * 690 + 1) ^ 2 - 2 * 690 :=
  ⟨1904407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 691 ^ 2 + 1 ≤ p ∧ p < (2 * 691 + 1) ^ 2 - 2 * 691 :=
  ⟨1909927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 692 ^ 2 + 1 ≤ p ∧ p < (2 * 692 + 1) ^ 2 - 2 * 692 :=
  ⟨1915469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 693 ^ 2 + 1 ≤ p ∧ p < (2 * 693 + 1) ^ 2 - 2 * 693 :=
  ⟨1921013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 694 ^ 2 + 1 ≤ p ∧ p < (2 * 694 + 1) ^ 2 - 2 * 694 :=
  ⟨1926569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 695 ^ 2 + 1 ≤ p ∧ p < (2 * 695 + 1) ^ 2 - 2 * 695 :=
  ⟨1932107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 696 ^ 2 + 1 ≤ p ∧ p < (2 * 696 + 1) ^ 2 - 2 * 696 :=
  ⟨1937699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 697 ^ 2 + 1 ≤ p ∧ p < (2 * 697 + 1) ^ 2 - 2 * 697 :=
  ⟨1943237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 698 ^ 2 + 1 ≤ p ∧ p < (2 * 698 + 1) ^ 2 - 2 * 698 :=
  ⟨1948847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 699 ^ 2 + 1 ≤ p ∧ p < (2 * 699 + 1) ^ 2 - 2 * 699 :=
  ⟨1954411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 700 ^ 2 + 1 ≤ p ∧ p < (2 * 700 + 1) ^ 2 - 2 * 700 :=
  ⟨1960009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 701 ^ 2 + 1 ≤ p ∧ p < (2 * 701 + 1) ^ 2 - 2 * 701 :=
  ⟨1965619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 702 ^ 2 + 1 ≤ p ∧ p < (2 * 702 + 1) ^ 2 - 2 * 702 :=
  ⟨1971241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 703 ^ 2 + 1 ≤ p ∧ p < (2 * 703 + 1) ^ 2 - 2 * 703 :=
  ⟨1976837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 704 ^ 2 + 1 ≤ p ∧ p < (2 * 704 + 1) ^ 2 - 2 * 704 :=
  ⟨1982467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 705 ^ 2 + 1 ≤ p ∧ p < (2 * 705 + 1) ^ 2 - 2 * 705 :=
  ⟨1988101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 706 ^ 2 + 1 ≤ p ∧ p < (2 * 706 + 1) ^ 2 - 2 * 706 :=
  ⟨1993757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 707 ^ 2 + 1 ≤ p ∧ p < (2 * 707 + 1) ^ 2 - 2 * 707 :=
  ⟨1999423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 708 ^ 2 + 1 ≤ p ∧ p < (2 * 708 + 1) ^ 2 - 2 * 708 :=
  ⟨2005057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 709 ^ 2 + 1 ≤ p ∧ p < (2 * 709 + 1) ^ 2 - 2 * 709 :=
  ⟨2010727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 710 ^ 2 + 1 ≤ p ∧ p < (2 * 710 + 1) ^ 2 - 2 * 710 :=
  ⟨2016401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 711 ^ 2 + 1 ≤ p ∧ p < (2 * 711 + 1) ^ 2 - 2 * 711 :=
  ⟨2022101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 712 ^ 2 + 1 ≤ p ∧ p < (2 * 712 + 1) ^ 2 - 2 * 712 :=
  ⟨2027783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 713 ^ 2 + 1 ≤ p ∧ p < (2 * 713 + 1) ^ 2 - 2 * 713 :=
  ⟨2033497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 714 ^ 2 + 1 ≤ p ∧ p < (2 * 714 + 1) ^ 2 - 2 * 714 :=
  ⟨2039197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 715 ^ 2 + 1 ≤ p ∧ p < (2 * 715 + 1) ^ 2 - 2 * 715 :=
  ⟨2044901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 716 ^ 2 + 1 ≤ p ∧ p < (2 * 716 + 1) ^ 2 - 2 * 716 :=
  ⟨2050639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 717 ^ 2 + 1 ≤ p ∧ p < (2 * 717 + 1) ^ 2 - 2 * 717 :=
  ⟨2056357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 718 ^ 2 + 1 ≤ p ∧ p < (2 * 718 + 1) ^ 2 - 2 * 718 :=
  ⟨2062129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 719 ^ 2 + 1 ≤ p ∧ p < (2 * 719 + 1) ^ 2 - 2 * 719 :=
  ⟨2067851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 720 ^ 2 + 1 ≤ p ∧ p < (2 * 720 + 1) ^ 2 - 2 * 720 :=
  ⟨2073601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 721 ^ 2 + 1 ≤ p ∧ p < (2 * 721 + 1) ^ 2 - 2 * 721 :=
  ⟨2079401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 722 ^ 2 + 1 ≤ p ∧ p < (2 * 722 + 1) ^ 2 - 2 * 722 :=
  ⟨2085143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 723 ^ 2 + 1 ≤ p ∧ p < (2 * 723 + 1) ^ 2 - 2 * 723 :=
  ⟨2090923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 724 ^ 2 + 1 ≤ p ∧ p < (2 * 724 + 1) ^ 2 - 2 * 724 :=
  ⟨2096713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 725 ^ 2 + 1 ≤ p ∧ p < (2 * 725 + 1) ^ 2 - 2 * 725 :=
  ⟨2102519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 726 ^ 2 + 1 ≤ p ∧ p < (2 * 726 + 1) ^ 2 - 2 * 726 :=
  ⟨2108317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 727 ^ 2 + 1 ≤ p ∧ p < (2 * 727 + 1) ^ 2 - 2 * 727 :=
  ⟨2114141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 728 ^ 2 + 1 ≤ p ∧ p < (2 * 728 + 1) ^ 2 - 2 * 728 :=
  ⟨2119937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 729 ^ 2 + 1 ≤ p ∧ p < (2 * 729 + 1) ^ 2 - 2 * 729 :=
  ⟨2125771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 730 ^ 2 + 1 ≤ p ∧ p < (2 * 730 + 1) ^ 2 - 2 * 730 :=
  ⟨2131601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 731 ^ 2 + 1 ≤ p ∧ p < (2 * 731 + 1) ^ 2 - 2 * 731 :=
  ⟨2137451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 732 ^ 2 + 1 ≤ p ∧ p < (2 * 732 + 1) ^ 2 - 2 * 732 :=
  ⟨2143313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 733 ^ 2 + 1 ≤ p ∧ p < (2 * 733 + 1) ^ 2 - 2 * 733 :=
  ⟨2149171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 734 ^ 2 + 1 ≤ p ∧ p < (2 * 734 + 1) ^ 2 - 2 * 734 :=
  ⟨2155057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 735 ^ 2 + 1 ≤ p ∧ p < (2 * 735 + 1) ^ 2 - 2 * 735 :=
  ⟨2160913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 736 ^ 2 + 1 ≤ p ∧ p < (2 * 736 + 1) ^ 2 - 2 * 736 :=
  ⟨2166797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 737 ^ 2 + 1 ≤ p ∧ p < (2 * 737 + 1) ^ 2 - 2 * 737 :=
  ⟨2172679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 738 ^ 2 + 1 ≤ p ∧ p < (2 * 738 + 1) ^ 2 - 2 * 738 :=
  ⟨2178581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 739 ^ 2 + 1 ≤ p ∧ p < (2 * 739 + 1) ^ 2 - 2 * 739 :=
  ⟨2184491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 740 ^ 2 + 1 ≤ p ∧ p < (2 * 740 + 1) ^ 2 - 2 * 740 :=
  ⟨2190403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 741 ^ 2 + 1 ≤ p ∧ p < (2 * 741 + 1) ^ 2 - 2 * 741 :=
  ⟨2196331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 742 ^ 2 + 1 ≤ p ∧ p < (2 * 742 + 1) ^ 2 - 2 * 742 :=
  ⟨2202269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 743 ^ 2 + 1 ≤ p ∧ p < (2 * 743 + 1) ^ 2 - 2 * 743 :=
  ⟨2208203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 744 ^ 2 + 1 ≤ p ∧ p < (2 * 744 + 1) ^ 2 - 2 * 744 :=
  ⟨2214161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 745 ^ 2 + 1 ≤ p ∧ p < (2 * 745 + 1) ^ 2 - 2 * 745 :=
  ⟨2220151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 746 ^ 2 + 1 ≤ p ∧ p < (2 * 746 + 1) ^ 2 - 2 * 746 :=
  ⟨2226089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 747 ^ 2 + 1 ≤ p ∧ p < (2 * 747 + 1) ^ 2 - 2 * 747 :=
  ⟨2232037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 748 ^ 2 + 1 ≤ p ∧ p < (2 * 748 + 1) ^ 2 - 2 * 748 :=
  ⟨2238023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 749 ^ 2 + 1 ≤ p ∧ p < (2 * 749 + 1) ^ 2 - 2 * 749 :=
  ⟨2244091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 750 ^ 2 + 1 ≤ p ∧ p < (2 * 750 + 1) ^ 2 - 2 * 750 :=
  ⟨2250013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 751 ^ 2 + 1 ≤ p ∧ p < (2 * 751 + 1) ^ 2 - 2 * 751 :=
  ⟨2256013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 752 ^ 2 + 1 ≤ p ∧ p < (2 * 752 + 1) ^ 2 - 2 * 752 :=
  ⟨2262017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 753 ^ 2 + 1 ≤ p ∧ p < (2 * 753 + 1) ^ 2 - 2 * 753 :=
  ⟨2268043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 754 ^ 2 + 1 ≤ p ∧ p < (2 * 754 + 1) ^ 2 - 2 * 754 :=
  ⟨2274089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 755 ^ 2 + 1 ≤ p ∧ p < (2 * 755 + 1) ^ 2 - 2 * 755 :=
  ⟨2280107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 756 ^ 2 + 1 ≤ p ∧ p < (2 * 756 + 1) ^ 2 - 2 * 756 :=
  ⟨2286149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 757 ^ 2 + 1 ≤ p ∧ p < (2 * 757 + 1) ^ 2 - 2 * 757 :=
  ⟨2292221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 758 ^ 2 + 1 ≤ p ∧ p < (2 * 758 + 1) ^ 2 - 2 * 758 :=
  ⟨2298293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 759 ^ 2 + 1 ≤ p ∧ p < (2 * 759 + 1) ^ 2 - 2 * 759 :=
  ⟨2304343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 760 ^ 2 + 1 ≤ p ∧ p < (2 * 760 + 1) ^ 2 - 2 * 760 :=
  ⟨2310421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 761 ^ 2 + 1 ≤ p ∧ p < (2 * 761 + 1) ^ 2 - 2 * 761 :=
  ⟨2316487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 762 ^ 2 + 1 ≤ p ∧ p < (2 * 762 + 1) ^ 2 - 2 * 762 :=
  ⟨2322577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 763 ^ 2 + 1 ≤ p ∧ p < (2 * 763 + 1) ^ 2 - 2 * 763 :=
  ⟨2328691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 764 ^ 2 + 1 ≤ p ∧ p < (2 * 764 + 1) ^ 2 - 2 * 764 :=
  ⟨2334793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 765 ^ 2 + 1 ≤ p ∧ p < (2 * 765 + 1) ^ 2 - 2 * 765 :=
  ⟨2340911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 766 ^ 2 + 1 ≤ p ∧ p < (2 * 766 + 1) ^ 2 - 2 * 766 :=
  ⟨2347031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 767 ^ 2 + 1 ≤ p ∧ p < (2 * 767 + 1) ^ 2 - 2 * 767 :=
  ⟨2353159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 768 ^ 2 + 1 ≤ p ∧ p < (2 * 768 + 1) ^ 2 - 2 * 768 :=
  ⟨2359303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 769 ^ 2 + 1 ≤ p ∧ p < (2 * 769 + 1) ^ 2 - 2 * 769 :=
  ⟨2365457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 770 ^ 2 + 1 ≤ p ∧ p < (2 * 770 + 1) ^ 2 - 2 * 770 :=
  ⟨2371609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 771 ^ 2 + 1 ≤ p ∧ p < (2 * 771 + 1) ^ 2 - 2 * 771 :=
  ⟨2377769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 772 ^ 2 + 1 ≤ p ∧ p < (2 * 772 + 1) ^ 2 - 2 * 772 :=
  ⟨2383943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 773 ^ 2 + 1 ≤ p ∧ p < (2 * 773 + 1) ^ 2 - 2 * 773 :=
  ⟨2390117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 774 ^ 2 + 1 ≤ p ∧ p < (2 * 774 + 1) ^ 2 - 2 * 774 :=
  ⟨2396309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 775 ^ 2 + 1 ≤ p ∧ p < (2 * 775 + 1) ^ 2 - 2 * 775 :=
  ⟨2402501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 776 ^ 2 + 1 ≤ p ∧ p < (2 * 776 + 1) ^ 2 - 2 * 776 :=
  ⟨2408723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 777 ^ 2 + 1 ≤ p ∧ p < (2 * 777 + 1) ^ 2 - 2 * 777 :=
  ⟨2414921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 778 ^ 2 + 1 ≤ p ∧ p < (2 * 778 + 1) ^ 2 - 2 * 778 :=
  ⟨2421137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 779 ^ 2 + 1 ≤ p ∧ p < (2 * 779 + 1) ^ 2 - 2 * 779 :=
  ⟨2427371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 780 ^ 2 + 1 ≤ p ∧ p < (2 * 780 + 1) ^ 2 - 2 * 780 :=
  ⟨2433631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 781 ^ 2 + 1 ≤ p ∧ p < (2 * 781 + 1) ^ 2 - 2 * 781 :=
  ⟨2439881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 782 ^ 2 + 1 ≤ p ∧ p < (2 * 782 + 1) ^ 2 - 2 * 782 :=
  ⟨2446097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 783 ^ 2 + 1 ≤ p ∧ p < (2 * 783 + 1) ^ 2 - 2 * 783 :=
  ⟨2452357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 784 ^ 2 + 1 ≤ p ∧ p < (2 * 784 + 1) ^ 2 - 2 * 784 :=
  ⟨2458633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 785 ^ 2 + 1 ≤ p ∧ p < (2 * 785 + 1) ^ 2 - 2 * 785 :=
  ⟨2464901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 786 ^ 2 + 1 ≤ p ∧ p < (2 * 786 + 1) ^ 2 - 2 * 786 :=
  ⟨2471201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 787 ^ 2 + 1 ≤ p ∧ p < (2 * 787 + 1) ^ 2 - 2 * 787 :=
  ⟨2477521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 788 ^ 2 + 1 ≤ p ∧ p < (2 * 788 + 1) ^ 2 - 2 * 788 :=
  ⟨2483777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 789 ^ 2 + 1 ≤ p ∧ p < (2 * 789 + 1) ^ 2 - 2 * 789 :=
  ⟨2490091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 790 ^ 2 + 1 ≤ p ∧ p < (2 * 790 + 1) ^ 2 - 2 * 790 :=
  ⟨2496401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 791 ^ 2 + 1 ≤ p ∧ p < (2 * 791 + 1) ^ 2 - 2 * 791 :=
  ⟨2502733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 792 ^ 2 + 1 ≤ p ∧ p < (2 * 792 + 1) ^ 2 - 2 * 792 :=
  ⟨2509061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 793 ^ 2 + 1 ≤ p ∧ p < (2 * 793 + 1) ^ 2 - 2 * 793 :=
  ⟨2515397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 794 ^ 2 + 1 ≤ p ∧ p < (2 * 794 + 1) ^ 2 - 2 * 794 :=
  ⟨2521747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 795 ^ 2 + 1 ≤ p ∧ p < (2 * 795 + 1) ^ 2 - 2 * 795 :=
  ⟨2528129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 796 ^ 2 + 1 ≤ p ∧ p < (2 * 796 + 1) ^ 2 - 2 * 796 :=
  ⟨2534471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 797 ^ 2 + 1 ≤ p ∧ p < (2 * 797 + 1) ^ 2 - 2 * 797 :=
  ⟨2540849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 798 ^ 2 + 1 ≤ p ∧ p < (2 * 798 + 1) ^ 2 - 2 * 798 :=
  ⟨2547247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 799 ^ 2 + 1 ≤ p ∧ p < (2 * 799 + 1) ^ 2 - 2 * 799 :=
  ⟨2553611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 800 ^ 2 + 1 ≤ p ∧ p < (2 * 800 + 1) ^ 2 - 2 * 800 :=
  ⟨2560021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_651_670 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 670) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
private theorem exists_block_671_690 (m : ℕ) (hlo : 671 ≤ m) (hhi : m ≤ 690) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
private theorem exists_block_691_710 (m : ℕ) (hlo : 691 ≤ m) (hhi : m ≤ 710) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
private theorem exists_block_711_730 (m : ℕ) (hlo : 711 ≤ m) (hhi : m ≤ 730) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
private theorem exists_block_731_750 (m : ℕ) (hlo : 731 ≤ m) (hhi : m ≤ 750) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
private theorem exists_block_751_770 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 770) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
private theorem exists_block_771_790 (m : ℕ) (hlo : 771 ≤ m) (hhi : m ≤ 790) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
private theorem exists_block_791_800 (m : ℕ) (hlo : 791 ≤ m) (hhi : m ≤ 800) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800

private theorem exists_of_range (m : ℕ) (hn : 650 < m) (hN : m ≤ 800) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  rcases Nat.lt_or_ge m 671 with h671 | h671
  · exact exists_block_651_670 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h671)
  rcases Nat.lt_or_ge m 691 with h691 | h691
  · exact exists_block_671_690 m h671 (Nat.lt_succ_iff.mp h691)
  rcases Nat.lt_or_ge m 711 with h711 | h711
  · exact exists_block_691_710 m h691 (Nat.lt_succ_iff.mp h711)
  rcases Nat.lt_or_ge m 731 with h731 | h731
  · exact exists_block_711_730 m h711 (Nat.lt_succ_iff.mp h731)
  rcases Nat.lt_or_ge m 751 with h751 | h751
  · exact exists_block_731_750 m h731 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge m 771 with h771 | h771
  · exact exists_block_751_770 m h751 (Nat.lt_succ_iff.mp h771)
  rcases Nat.lt_or_ge m 791 with h791 | h791
  · exact exists_block_771_790 m h771 (Nat.lt_succ_iff.mp h791)
  exact exists_block_791_800 m h791 hN

def H1 : Prop :=
  ∀ m : ℕ, 650 < m → m ≤ 800 → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

def H2 : Prop :=
  ∀ m : ℕ, 800 < m → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a159802_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 800 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a159802_R1_H2_R1_H2_R1
