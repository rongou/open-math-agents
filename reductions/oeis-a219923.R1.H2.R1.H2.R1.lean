import OMAReductions.R_oeis_a219923_R1_H2_R1
import Mathlib

/-
  Every n with 1773 < n ≤ 1923 is x + y with x - 1, x + 1 and 2xy + 1 prime.
  The leftover is every n > 1923.
-/

namespace OMA.R_oeis_a219923_R1_H2_R1_H2_R1

private theorem exists_1774 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1774 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨198, 1576, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1775 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1776 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1777 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1705, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1778 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1760, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1779 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1780 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1768, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1781 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1782 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1783 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1784 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1785 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1786 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1774, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1787 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1788 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨138, 1650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1789 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1790 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1791 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1792 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1786, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1793 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1775, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1794 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1795 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1796 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1797 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1798 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1799 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1800 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1796, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1801 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1802 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1803 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨180, 1623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1804 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1805 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1806 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1807 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1808 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1809 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1810 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1806, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1811 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1812 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1806, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1813 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1795, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1814 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1815 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1816 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1817 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1818 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1819 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1820 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1712, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1821 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1822 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1823 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1824 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1825 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1826 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1827 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨192, 1635, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1828 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1824, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1829 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1830 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1818, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1831 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1832 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨180, 1652, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1833 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1834 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1828, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1835 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1836 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1832, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1837 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1838 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1839 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1840 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1768, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1841 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1842 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1843 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1844 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1832, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1845 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1846 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1847 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1848 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1849 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1850 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1851 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨420, 1431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1852 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1846, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1853 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1854 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1824, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1855 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1856 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1857 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1858 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨198, 1660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1859 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1860 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1861 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨138, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1862 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1856, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1863 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1755, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1864 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1865 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1866 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1867 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1868 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1869 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1870 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1871 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1872 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1873 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1874 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1875 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1876 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1870, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1877 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1878 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1848, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1879 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1880 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1881 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1882 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1883 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1884 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨102, 1782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1885 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1886 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1887 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1888 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1884, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1889 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1890 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨102, 1788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1891 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1892 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1893 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1894 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1895 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1896 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1892, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1897 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1855, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1898 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1899 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1895, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1900 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨138, 1762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1901 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1895, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1902 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1903 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1904 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1905 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1906 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1902, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1907 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1895, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1908 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1909 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1910 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1911 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1912 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1882, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1913 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1914 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1884, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1915 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1916 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1910, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1917 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1918 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1914, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1919 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1920 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1916, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1921 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1922 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1916, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1923 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1774_1793 (n : ℕ) (hlo : 1774 ≤ n) (hhi : n ≤ 1793) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
private theorem exists_block_1794_1813 (n : ℕ) (hlo : 1794 ≤ n) (hhi : n ≤ 1813) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1794
  · exact exists_1795
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
private theorem exists_block_1814_1833 (n : ℕ) (hlo : 1814 ≤ n) (hhi : n ≤ 1833) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
private theorem exists_block_1834_1853 (n : ℕ) (hlo : 1834 ≤ n) (hhi : n ≤ 1853) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
private theorem exists_block_1854_1873 (n : ℕ) (hlo : 1854 ≤ n) (hhi : n ≤ 1873) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
  · exact exists_1869
  · exact exists_1870
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
private theorem exists_block_1874_1893 (n : ℕ) (hlo : 1874 ≤ n) (hhi : n ≤ 1893) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1874
  · exact exists_1875
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
private theorem exists_block_1894_1913 (n : ℕ) (hlo : 1894 ≤ n) (hhi : n ≤ 1913) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1894
  · exact exists_1895
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
private theorem exists_block_1914_1923 (n : ℕ) (hlo : 1914 ≤ n) (hhi : n ≤ 1923) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923

private theorem exists_of_range (n : ℕ) (hn : 1773 < n) (hN : n ≤ 1923) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1794 with h1794 | h1794
  · exact exists_block_1774_1793 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1794)
  rcases Nat.lt_or_ge n 1814 with h1814 | h1814
  · exact exists_block_1794_1813 n h1794 (Nat.lt_succ_iff.mp h1814)
  rcases Nat.lt_or_ge n 1834 with h1834 | h1834
  · exact exists_block_1814_1833 n h1814 (Nat.lt_succ_iff.mp h1834)
  rcases Nat.lt_or_ge n 1854 with h1854 | h1854
  · exact exists_block_1834_1853 n h1834 (Nat.lt_succ_iff.mp h1854)
  rcases Nat.lt_or_ge n 1874 with h1874 | h1874
  · exact exists_block_1854_1873 n h1854 (Nat.lt_succ_iff.mp h1874)
  rcases Nat.lt_or_ge n 1894 with h1894 | h1894
  · exact exists_block_1874_1893 n h1874 (Nat.lt_succ_iff.mp h1894)
  rcases Nat.lt_or_ge n 1914 with h1914 | h1914
  · exact exists_block_1894_1913 n h1894 (Nat.lt_succ_iff.mp h1914)
  exact exists_block_1914_1923 n h1914 hN

def H1 : Prop :=
  ∀ n : ℕ, 1773 < n → n ≤ 1923 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1923 < n → 623 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219923_R1_H2_R1.H2 := by
  intro h1 h2 n h623 hl
  rcases Nat.lt_or_ge 1923 n with h | h
  · exact h2 n h h623
  · exact h1 n hl h

end OMA.R_oeis_a219923_R1_H2_R1_H2_R1
