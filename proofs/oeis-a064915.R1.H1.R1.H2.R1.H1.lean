import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 ho
  interval_cases n
  · exact ⟨1553, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1543, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1559, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1549, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1553, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1549, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1571, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1553, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1493, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1579, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1321, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1549, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1553, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1579, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1549, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1583, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1597, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1579, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1601, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1583, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1609, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1613, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1579, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1619, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1621, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1627, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1609, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1621, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1567, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1627, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1609, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1637, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1609, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1619, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1543, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1663, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1621, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1667, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1669, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1663, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1657, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1667, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1669, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1663, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1601, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1627, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1693, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1663, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1709, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1607, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1699, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1721, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1723, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1709, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1663, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1733, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1723, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1583, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1741, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1723, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1747, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1609, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1753, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1471, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1741, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1753, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1733, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1759, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1753, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1667, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1777, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1777, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1783, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1741, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1787, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1789, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨1787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
