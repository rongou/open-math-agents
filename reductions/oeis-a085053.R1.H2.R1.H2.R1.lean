import OMAReductions.R_oeis_a085053_R1_H2_R1
import Mathlib

/-
  Every n with 1500 < n ≤ 1650 has 1 ≤ k ≤ n with nk + 1 prime.
  The leftover is every n > 1650.
-/

namespace OMA.R_oeis_a085053_R1_H2_R1_H2_R1

private theorem exists_1501 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1501 ∧ Nat.Prime (1501 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1502 ∧ Nat.Prime (1502 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1503 ∧ Nat.Prime (1503 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1504 ∧ Nat.Prime (1504 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1505 ∧ Nat.Prime (1505 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1506 ∧ Nat.Prime (1506 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1507 ∧ Nat.Prime (1507 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1508 ∧ Nat.Prime (1508 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1509 ∧ Nat.Prime (1509 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1510 ∧ Nat.Prime (1510 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1511 ∧ Nat.Prime (1511 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1512 ∧ Nat.Prime (1512 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1513 ∧ Nat.Prime (1513 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1514 ∧ Nat.Prime (1514 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1515 ∧ Nat.Prime (1515 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1516 ∧ Nat.Prime (1516 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1517 ∧ Nat.Prime (1517 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1518 ∧ Nat.Prime (1518 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1519 ∧ Nat.Prime (1519 * k + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1520 ∧ Nat.Prime (1520 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1521 ∧ Nat.Prime (1521 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1522 ∧ Nat.Prime (1522 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1523 ∧ Nat.Prime (1523 * k + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1524 ∧ Nat.Prime (1524 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1525 ∧ Nat.Prime (1525 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1526 ∧ Nat.Prime (1526 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1527 ∧ Nat.Prime (1527 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1528 ∧ Nat.Prime (1528 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1529 ∧ Nat.Prime (1529 * k + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1530 ∧ Nat.Prime (1530 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1531 ∧ Nat.Prime (1531 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1532 ∧ Nat.Prime (1532 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1533 ∧ Nat.Prime (1533 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1534 ∧ Nat.Prime (1534 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1535 ∧ Nat.Prime (1535 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1536 ∧ Nat.Prime (1536 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1537 ∧ Nat.Prime (1537 * k + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1538 ∧ Nat.Prime (1538 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1539 ∧ Nat.Prime (1539 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1540 ∧ Nat.Prime (1540 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1541 ∧ Nat.Prime (1541 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1542 ∧ Nat.Prime (1542 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1543 ∧ Nat.Prime (1543 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1544 ∧ Nat.Prime (1544 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1545 ∧ Nat.Prime (1545 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1546 ∧ Nat.Prime (1546 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1547 ∧ Nat.Prime (1547 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1548 ∧ Nat.Prime (1548 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1549 ∧ Nat.Prime (1549 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1550 ∧ Nat.Prime (1550 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1551 ∧ Nat.Prime (1551 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1552 ∧ Nat.Prime (1552 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1553 ∧ Nat.Prime (1553 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1554 ∧ Nat.Prime (1554 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1555 ∧ Nat.Prime (1555 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1556 ∧ Nat.Prime (1556 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1557 ∧ Nat.Prime (1557 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1558 ∧ Nat.Prime (1558 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1559 ∧ Nat.Prime (1559 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1560 ∧ Nat.Prime (1560 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1561 ∧ Nat.Prime (1561 * k + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1562 ∧ Nat.Prime (1562 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1563 ∧ Nat.Prime (1563 * k + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1564 ∧ Nat.Prime (1564 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1565 ∧ Nat.Prime (1565 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1566 ∧ Nat.Prime (1566 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1567 ∧ Nat.Prime (1567 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1568 ∧ Nat.Prime (1568 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1569 ∧ Nat.Prime (1569 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1570 ∧ Nat.Prime (1570 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1571 ∧ Nat.Prime (1571 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1572 ∧ Nat.Prime (1572 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1573 ∧ Nat.Prime (1573 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1574 ∧ Nat.Prime (1574 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1575 ∧ Nat.Prime (1575 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1576 ∧ Nat.Prime (1576 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1577 ∧ Nat.Prime (1577 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1578 ∧ Nat.Prime (1578 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1579 ∧ Nat.Prime (1579 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1580 ∧ Nat.Prime (1580 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1581 ∧ Nat.Prime (1581 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1582 ∧ Nat.Prime (1582 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1583 ∧ Nat.Prime (1583 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1584 ∧ Nat.Prime (1584 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1585 ∧ Nat.Prime (1585 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1586 ∧ Nat.Prime (1586 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1587 ∧ Nat.Prime (1587 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1588 ∧ Nat.Prime (1588 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1589 ∧ Nat.Prime (1589 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1590 ∧ Nat.Prime (1590 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1591 ∧ Nat.Prime (1591 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1592 ∧ Nat.Prime (1592 * k + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1593 ∧ Nat.Prime (1593 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1594 ∧ Nat.Prime (1594 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1595 ∧ Nat.Prime (1595 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1596 ∧ Nat.Prime (1596 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1597 ∧ Nat.Prime (1597 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1598 ∧ Nat.Prime (1598 * k + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1599 ∧ Nat.Prime (1599 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1600 ∧ Nat.Prime (1600 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1601 ∧ Nat.Prime (1601 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1602 ∧ Nat.Prime (1602 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1603 ∧ Nat.Prime (1603 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1604 ∧ Nat.Prime (1604 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1605 ∧ Nat.Prime (1605 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1606 ∧ Nat.Prime (1606 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1607 ∧ Nat.Prime (1607 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1608 ∧ Nat.Prime (1608 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1609 ∧ Nat.Prime (1609 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1610 ∧ Nat.Prime (1610 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1611 ∧ Nat.Prime (1611 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1612 ∧ Nat.Prime (1612 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1613 ∧ Nat.Prime (1613 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1614 ∧ Nat.Prime (1614 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1615 ∧ Nat.Prime (1615 * k + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1616 ∧ Nat.Prime (1616 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1617 ∧ Nat.Prime (1617 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1618 ∧ Nat.Prime (1618 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1619 ∧ Nat.Prime (1619 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1620 ∧ Nat.Prime (1620 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1621 ∧ Nat.Prime (1621 * k + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1622 ∧ Nat.Prime (1622 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1623 ∧ Nat.Prime (1623 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1624 ∧ Nat.Prime (1624 * k + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1625 ∧ Nat.Prime (1625 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1626 ∧ Nat.Prime (1626 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1627 ∧ Nat.Prime (1627 * k + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1628 ∧ Nat.Prime (1628 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1629 ∧ Nat.Prime (1629 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1630 ∧ Nat.Prime (1630 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1631 ∧ Nat.Prime (1631 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1632 ∧ Nat.Prime (1632 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1633 ∧ Nat.Prime (1633 * k + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1634 ∧ Nat.Prime (1634 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1635 ∧ Nat.Prime (1635 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1636 ∧ Nat.Prime (1636 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1637 ∧ Nat.Prime (1637 * k + 1) :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1638 ∧ Nat.Prime (1638 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1639 ∧ Nat.Prime (1639 * k + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1640 ∧ Nat.Prime (1640 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1641 ∧ Nat.Prime (1641 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1642 ∧ Nat.Prime (1642 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1643 ∧ Nat.Prime (1643 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1644 ∧ Nat.Prime (1644 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1645 ∧ Nat.Prime (1645 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1646 ∧ Nat.Prime (1646 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1647 ∧ Nat.Prime (1647 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1648 ∧ Nat.Prime (1648 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1649 ∧ Nat.Prime (1649 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1650 ∧ Nat.Prime (1650 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1501_1520 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1520) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1520
private theorem exists_block_1521_1540 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1540) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1540
private theorem exists_block_1541_1560 (n : ℕ) (hlo : 1541 ≤ n) (hhi : n ≤ 1560) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1560
private theorem exists_block_1561_1580 (n : ℕ) (hlo : 1561 ≤ n) (hhi : n ≤ 1580) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1580
private theorem exists_block_1581_1600 (n : ℕ) (hlo : 1581 ≤ n) (hhi : n ≤ 1600) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1600
private theorem exists_block_1601_1620 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1620) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1620
private theorem exists_block_1621_1640 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1640) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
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
  · exact exists_1640
private theorem exists_block_1641_1650 (n : ℕ) (hlo : 1641 ≤ n) (hhi : n ≤ 1650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  interval_cases n
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650

private theorem exists_of_range (n : ℕ) (hn : 1500 < n) (hN : n ≤ 1650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact exists_block_1501_1520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1521)
  rcases Nat.lt_or_ge n 1541 with h1541 | h1541
  · exact exists_block_1521_1540 n h1521 (Nat.lt_succ_iff.mp h1541)
  rcases Nat.lt_or_ge n 1561 with h1561 | h1561
  · exact exists_block_1541_1560 n h1541 (Nat.lt_succ_iff.mp h1561)
  rcases Nat.lt_or_ge n 1581 with h1581 | h1581
  · exact exists_block_1561_1580 n h1561 (Nat.lt_succ_iff.mp h1581)
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact exists_block_1581_1600 n h1581 (Nat.lt_succ_iff.mp h1601)
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact exists_block_1601_1620 n h1601 (Nat.lt_succ_iff.mp h1621)
  rcases Nat.lt_or_ge n 1641 with h1641 | h1641
  · exact exists_block_1621_1640 n h1621 (Nat.lt_succ_iff.mp h1641)
  exact exists_block_1641_1650 n h1641 hN

def H1 : Prop :=
  ∀ n : ℕ, 1500 < n → n ≤ 1650 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1650 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1650 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a085053_R1_H2_R1_H2_R1
