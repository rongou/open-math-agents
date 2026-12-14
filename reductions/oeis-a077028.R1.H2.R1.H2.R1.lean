import OMAReductions.R_oeis_a077028_R1_H2_R1
import Mathlib

/-
  Every n with 1499 < n ≤ 1649 has k ≤ n with k(n - k) + 1 prime.
  The leftover is every n > 1649.
-/

namespace OMA.R_oeis_a077028_R1_H2_R1_H2_R1

private theorem exists_1500 : ∃ k : ℕ, k ≤ 1500 ∧ Nat.Prime (k * (1500 - k) + 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ k : ℕ, k ≤ 1501 ∧ Nat.Prime (k * (1501 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ k : ℕ, k ≤ 1502 ∧ Nat.Prime (k * (1502 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ k : ℕ, k ≤ 1503 ∧ Nat.Prime (k * (1503 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ k : ℕ, k ≤ 1504 ∧ Nat.Prime (k * (1504 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ k : ℕ, k ≤ 1505 ∧ Nat.Prime (k * (1505 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ k : ℕ, k ≤ 1506 ∧ Nat.Prime (k * (1506 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ k : ℕ, k ≤ 1507 ∧ Nat.Prime (k * (1507 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ k : ℕ, k ≤ 1508 ∧ Nat.Prime (k * (1508 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ k : ℕ, k ≤ 1509 ∧ Nat.Prime (k * (1509 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ k : ℕ, k ≤ 1510 ∧ Nat.Prime (k * (1510 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ k : ℕ, k ≤ 1511 ∧ Nat.Prime (k * (1511 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ k : ℕ, k ≤ 1512 ∧ Nat.Prime (k * (1512 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ k : ℕ, k ≤ 1513 ∧ Nat.Prime (k * (1513 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ k : ℕ, k ≤ 1514 ∧ Nat.Prime (k * (1514 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ k : ℕ, k ≤ 1515 ∧ Nat.Prime (k * (1515 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ k : ℕ, k ≤ 1516 ∧ Nat.Prime (k * (1516 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ k : ℕ, k ≤ 1517 ∧ Nat.Prime (k * (1517 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ k : ℕ, k ≤ 1518 ∧ Nat.Prime (k * (1518 - k) + 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ k : ℕ, k ≤ 1519 ∧ Nat.Prime (k * (1519 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ k : ℕ, k ≤ 1520 ∧ Nat.Prime (k * (1520 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ k : ℕ, k ≤ 1521 ∧ Nat.Prime (k * (1521 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ k : ℕ, k ≤ 1522 ∧ Nat.Prime (k * (1522 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ k : ℕ, k ≤ 1523 ∧ Nat.Prime (k * (1523 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ k : ℕ, k ≤ 1524 ∧ Nat.Prime (k * (1524 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ k : ℕ, k ≤ 1525 ∧ Nat.Prime (k * (1525 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ k : ℕ, k ≤ 1526 ∧ Nat.Prime (k * (1526 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ k : ℕ, k ≤ 1527 ∧ Nat.Prime (k * (1527 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ k : ℕ, k ≤ 1528 ∧ Nat.Prime (k * (1528 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ k : ℕ, k ≤ 1529 ∧ Nat.Prime (k * (1529 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ k : ℕ, k ≤ 1530 ∧ Nat.Prime (k * (1530 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ k : ℕ, k ≤ 1531 ∧ Nat.Prime (k * (1531 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ k : ℕ, k ≤ 1532 ∧ Nat.Prime (k * (1532 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ k : ℕ, k ≤ 1533 ∧ Nat.Prime (k * (1533 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ k : ℕ, k ≤ 1534 ∧ Nat.Prime (k * (1534 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ k : ℕ, k ≤ 1535 ∧ Nat.Prime (k * (1535 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ k : ℕ, k ≤ 1536 ∧ Nat.Prime (k * (1536 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ k : ℕ, k ≤ 1537 ∧ Nat.Prime (k * (1537 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ k : ℕ, k ≤ 1538 ∧ Nat.Prime (k * (1538 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ k : ℕ, k ≤ 1539 ∧ Nat.Prime (k * (1539 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ k : ℕ, k ≤ 1540 ∧ Nat.Prime (k * (1540 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ k : ℕ, k ≤ 1541 ∧ Nat.Prime (k * (1541 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ k : ℕ, k ≤ 1542 ∧ Nat.Prime (k * (1542 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ k : ℕ, k ≤ 1543 ∧ Nat.Prime (k * (1543 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ k : ℕ, k ≤ 1544 ∧ Nat.Prime (k * (1544 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ k : ℕ, k ≤ 1545 ∧ Nat.Prime (k * (1545 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ k : ℕ, k ≤ 1546 ∧ Nat.Prime (k * (1546 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ k : ℕ, k ≤ 1547 ∧ Nat.Prime (k * (1547 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ k : ℕ, k ≤ 1548 ∧ Nat.Prime (k * (1548 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ k : ℕ, k ≤ 1549 ∧ Nat.Prime (k * (1549 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ k : ℕ, k ≤ 1550 ∧ Nat.Prime (k * (1550 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ k : ℕ, k ≤ 1551 ∧ Nat.Prime (k * (1551 - k) + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ k : ℕ, k ≤ 1552 ∧ Nat.Prime (k * (1552 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ k : ℕ, k ≤ 1553 ∧ Nat.Prime (k * (1553 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ k : ℕ, k ≤ 1554 ∧ Nat.Prime (k * (1554 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ k : ℕ, k ≤ 1555 ∧ Nat.Prime (k * (1555 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ k : ℕ, k ≤ 1556 ∧ Nat.Prime (k * (1556 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ k : ℕ, k ≤ 1557 ∧ Nat.Prime (k * (1557 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ k : ℕ, k ≤ 1558 ∧ Nat.Prime (k * (1558 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ k : ℕ, k ≤ 1559 ∧ Nat.Prime (k * (1559 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ k : ℕ, k ≤ 1560 ∧ Nat.Prime (k * (1560 - k) + 1) :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ k : ℕ, k ≤ 1561 ∧ Nat.Prime (k * (1561 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ k : ℕ, k ≤ 1562 ∧ Nat.Prime (k * (1562 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ k : ℕ, k ≤ 1563 ∧ Nat.Prime (k * (1563 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ k : ℕ, k ≤ 1564 ∧ Nat.Prime (k * (1564 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ k : ℕ, k ≤ 1565 ∧ Nat.Prime (k * (1565 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ k : ℕ, k ≤ 1566 ∧ Nat.Prime (k * (1566 - k) + 1) :=
  ⟨54, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ k : ℕ, k ≤ 1567 ∧ Nat.Prime (k * (1567 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ k : ℕ, k ≤ 1568 ∧ Nat.Prime (k * (1568 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ k : ℕ, k ≤ 1569 ∧ Nat.Prime (k * (1569 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ k : ℕ, k ≤ 1570 ∧ Nat.Prime (k * (1570 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ k : ℕ, k ≤ 1571 ∧ Nat.Prime (k * (1571 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ k : ℕ, k ≤ 1572 ∧ Nat.Prime (k * (1572 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ k : ℕ, k ≤ 1573 ∧ Nat.Prime (k * (1573 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ k : ℕ, k ≤ 1574 ∧ Nat.Prime (k * (1574 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ k : ℕ, k ≤ 1575 ∧ Nat.Prime (k * (1575 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ k : ℕ, k ≤ 1576 ∧ Nat.Prime (k * (1576 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ k : ℕ, k ≤ 1577 ∧ Nat.Prime (k * (1577 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ k : ℕ, k ≤ 1578 ∧ Nat.Prime (k * (1578 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ k : ℕ, k ≤ 1579 ∧ Nat.Prime (k * (1579 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ k : ℕ, k ≤ 1580 ∧ Nat.Prime (k * (1580 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ k : ℕ, k ≤ 1581 ∧ Nat.Prime (k * (1581 - k) + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ k : ℕ, k ≤ 1582 ∧ Nat.Prime (k * (1582 - k) + 1) :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ k : ℕ, k ≤ 1583 ∧ Nat.Prime (k * (1583 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ k : ℕ, k ≤ 1584 ∧ Nat.Prime (k * (1584 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ k : ℕ, k ≤ 1585 ∧ Nat.Prime (k * (1585 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ k : ℕ, k ≤ 1586 ∧ Nat.Prime (k * (1586 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ k : ℕ, k ≤ 1587 ∧ Nat.Prime (k * (1587 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ k : ℕ, k ≤ 1588 ∧ Nat.Prime (k * (1588 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ k : ℕ, k ≤ 1589 ∧ Nat.Prime (k * (1589 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ k : ℕ, k ≤ 1590 ∧ Nat.Prime (k * (1590 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ k : ℕ, k ≤ 1591 ∧ Nat.Prime (k * (1591 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ k : ℕ, k ≤ 1592 ∧ Nat.Prime (k * (1592 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ k : ℕ, k ≤ 1593 ∧ Nat.Prime (k * (1593 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ k : ℕ, k ≤ 1594 ∧ Nat.Prime (k * (1594 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ k : ℕ, k ≤ 1595 ∧ Nat.Prime (k * (1595 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ k : ℕ, k ≤ 1596 ∧ Nat.Prime (k * (1596 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ k : ℕ, k ≤ 1597 ∧ Nat.Prime (k * (1597 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ k : ℕ, k ≤ 1598 ∧ Nat.Prime (k * (1598 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ k : ℕ, k ≤ 1599 ∧ Nat.Prime (k * (1599 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ k : ℕ, k ≤ 1600 ∧ Nat.Prime (k * (1600 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ k : ℕ, k ≤ 1601 ∧ Nat.Prime (k * (1601 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ k : ℕ, k ≤ 1602 ∧ Nat.Prime (k * (1602 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ k : ℕ, k ≤ 1603 ∧ Nat.Prime (k * (1603 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ k : ℕ, k ≤ 1604 ∧ Nat.Prime (k * (1604 - k) + 1) :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ k : ℕ, k ≤ 1605 ∧ Nat.Prime (k * (1605 - k) + 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ k : ℕ, k ≤ 1606 ∧ Nat.Prime (k * (1606 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ k : ℕ, k ≤ 1607 ∧ Nat.Prime (k * (1607 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ k : ℕ, k ≤ 1608 ∧ Nat.Prime (k * (1608 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ k : ℕ, k ≤ 1609 ∧ Nat.Prime (k * (1609 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ k : ℕ, k ≤ 1610 ∧ Nat.Prime (k * (1610 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ k : ℕ, k ≤ 1611 ∧ Nat.Prime (k * (1611 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ k : ℕ, k ≤ 1612 ∧ Nat.Prime (k * (1612 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ k : ℕ, k ≤ 1613 ∧ Nat.Prime (k * (1613 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ k : ℕ, k ≤ 1614 ∧ Nat.Prime (k * (1614 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ k : ℕ, k ≤ 1615 ∧ Nat.Prime (k * (1615 - k) + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ k : ℕ, k ≤ 1616 ∧ Nat.Prime (k * (1616 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ k : ℕ, k ≤ 1617 ∧ Nat.Prime (k * (1617 - k) + 1) :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ k : ℕ, k ≤ 1618 ∧ Nat.Prime (k * (1618 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ k : ℕ, k ≤ 1619 ∧ Nat.Prime (k * (1619 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ k : ℕ, k ≤ 1620 ∧ Nat.Prime (k * (1620 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ k : ℕ, k ≤ 1621 ∧ Nat.Prime (k * (1621 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ k : ℕ, k ≤ 1622 ∧ Nat.Prime (k * (1622 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ k : ℕ, k ≤ 1623 ∧ Nat.Prime (k * (1623 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ k : ℕ, k ≤ 1624 ∧ Nat.Prime (k * (1624 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ k : ℕ, k ≤ 1625 ∧ Nat.Prime (k * (1625 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ k : ℕ, k ≤ 1626 ∧ Nat.Prime (k * (1626 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ k : ℕ, k ≤ 1627 ∧ Nat.Prime (k * (1627 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ k : ℕ, k ≤ 1628 ∧ Nat.Prime (k * (1628 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ k : ℕ, k ≤ 1629 ∧ Nat.Prime (k * (1629 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ k : ℕ, k ≤ 1630 ∧ Nat.Prime (k * (1630 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ k : ℕ, k ≤ 1631 ∧ Nat.Prime (k * (1631 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ k : ℕ, k ≤ 1632 ∧ Nat.Prime (k * (1632 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ k : ℕ, k ≤ 1633 ∧ Nat.Prime (k * (1633 - k) + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ k : ℕ, k ≤ 1634 ∧ Nat.Prime (k * (1634 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ k : ℕ, k ≤ 1635 ∧ Nat.Prime (k * (1635 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ k : ℕ, k ≤ 1636 ∧ Nat.Prime (k * (1636 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ k : ℕ, k ≤ 1637 ∧ Nat.Prime (k * (1637 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ k : ℕ, k ≤ 1638 ∧ Nat.Prime (k * (1638 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ k : ℕ, k ≤ 1639 ∧ Nat.Prime (k * (1639 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ k : ℕ, k ≤ 1640 ∧ Nat.Prime (k * (1640 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ k : ℕ, k ≤ 1641 ∧ Nat.Prime (k * (1641 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ k : ℕ, k ≤ 1642 ∧ Nat.Prime (k * (1642 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ k : ℕ, k ≤ 1643 ∧ Nat.Prime (k * (1643 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ k : ℕ, k ≤ 1644 ∧ Nat.Prime (k * (1644 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ k : ℕ, k ≤ 1645 ∧ Nat.Prime (k * (1645 - k) + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ k : ℕ, k ≤ 1646 ∧ Nat.Prime (k * (1646 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ k : ℕ, k ≤ 1647 ∧ Nat.Prime (k * (1647 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ k : ℕ, k ≤ 1648 ∧ Nat.Prime (k * (1648 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ k : ℕ, k ≤ 1649 ∧ Nat.Prime (k * (1649 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_block_1500_1519 (n : ℕ) (hlo : 1500 ≤ n) (hhi : n ≤ 1519) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1500
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
private theorem exists_block_1520_1539 (n : ℕ) (hlo : 1520 ≤ n) (hhi : n ≤ 1539) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1520
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
private theorem exists_block_1540_1559 (n : ℕ) (hlo : 1540 ≤ n) (hhi : n ≤ 1559) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
private theorem exists_block_1560_1579 (n : ℕ) (hlo : 1560 ≤ n) (hhi : n ≤ 1579) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
private theorem exists_block_1580_1599 (n : ℕ) (hlo : 1580 ≤ n) (hhi : n ≤ 1599) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
private theorem exists_block_1600_1619 (n : ℕ) (hlo : 1600 ≤ n) (hhi : n ≤ 1619) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1600
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
private theorem exists_block_1620_1639 (n : ℕ) (hlo : 1620 ≤ n) (hhi : n ≤ 1639) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1620
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
private theorem exists_block_1640_1649 (n : ℕ) (hlo : 1640 ≤ n) (hhi : n ≤ 1649) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649

private theorem exists_of_range (n : ℕ) (hn : 1499 < n) (hN : n ≤ 1649) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  rcases Nat.lt_or_ge n 1520 with h1520 | h1520
  · exact exists_block_1500_1519 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1520)
  rcases Nat.lt_or_ge n 1540 with h1540 | h1540
  · exact exists_block_1520_1539 n h1520 (Nat.lt_succ_iff.mp h1540)
  rcases Nat.lt_or_ge n 1560 with h1560 | h1560
  · exact exists_block_1540_1559 n h1540 (Nat.lt_succ_iff.mp h1560)
  rcases Nat.lt_or_ge n 1580 with h1580 | h1580
  · exact exists_block_1560_1579 n h1560 (Nat.lt_succ_iff.mp h1580)
  rcases Nat.lt_or_ge n 1600 with h1600 | h1600
  · exact exists_block_1580_1599 n h1580 (Nat.lt_succ_iff.mp h1600)
  rcases Nat.lt_or_ge n 1620 with h1620 | h1620
  · exact exists_block_1600_1619 n h1600 (Nat.lt_succ_iff.mp h1620)
  rcases Nat.lt_or_ge n 1640 with h1640 | h1640
  · exact exists_block_1620_1639 n h1620 (Nat.lt_succ_iff.mp h1640)
  exact exists_block_1640_1649 n h1640 hN

def H1 : Prop :=
  ∀ n : ℕ, 1499 < n → n ≤ 1649 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1649 < n → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a077028_R1_H2_R1.H2 := by
  intro h1 h2 n hl a0 a1 a6 a30 a54
  rcases Nat.lt_or_ge 1649 n with h | h
  · exact h2 n h a0 a1 a6 a30 a54
  · exact h1 n hl h

end OMA.R_oeis_a077028_R1_H2_R1_H2_R1
