import OMAReductions.R_oeis_a220455_R1_H2_R1
import Mathlib

/-!
Every `n` with `1507 < n ≤ 1657` is `x + y` with `3 * x - 2`, `3 * x + 2`
and `2 * x * y + 1` all prime. The tail stays split at `1900`.
-/

namespace OMA.R_oeis_a220455_R1_H2_R1_H2_R1

private theorem exists_1508 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1508 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1509 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨37, 1472, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1510 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1511 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1508, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1512 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1485, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1513 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨43, 1470, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1514 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1515 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1510, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1516 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1517 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1518 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1515, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1519 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1520 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1521 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1518, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1522 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1515, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1523 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨23, 1500, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1524 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1525 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1526 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨105, 1421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1527 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1528 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1529 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1526, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1530 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1531 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1516, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1532 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1533 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1530, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1534 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1535 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨33, 1502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1536 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1537 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨55, 1482, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1538 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1539 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨23, 1516, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1540 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1541 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1536, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1542 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1535, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1543 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1540, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1544 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1545 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1540, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1546 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨33, 1513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1547 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨77, 1470, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1548 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨33, 1515, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1549 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1550 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1551 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1552 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1553 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1538, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1554 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1555 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1548, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1556 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1557 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1550, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1558 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨55, 1503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1559 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1556, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1560 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1561 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1562 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1563 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1564 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1565 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1566 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨23, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1567 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1568 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1569 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1566, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1570 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1571 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1566, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1572 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1573 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1570, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1574 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1575 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1576 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1577 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1578 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1579 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨55, 1524, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1580 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1581 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1576, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1582 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1575, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1583 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1568, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1584 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1585 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1586 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨23, 1563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1587 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1588 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1585, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1589 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1574, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1590 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1575, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1591 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1564, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1592 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨35, 1557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1593 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1588, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1594 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1595 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1590, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1596 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1597 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨75, 1522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1598 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1599 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1584, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1600 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1601 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1586, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1602 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1603 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1604 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1605 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1602, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1606 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1607 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨65, 1542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1608 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1609 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1582, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1610 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1611 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1608, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1612 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1613 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1610, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1614 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1615 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨43, 1572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1616 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1617 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1610, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1618 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1619 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1620 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨33, 1587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1621 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1608, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1622 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1595, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1623 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1624 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1625 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1626 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1627 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨75, 1552, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1628 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1629 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1630 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1631 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1632 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1633 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1630, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1634 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1635 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1630, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1636 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1637 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1638 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1635, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1639 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1636, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1640 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1641 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1638, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1642 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1615, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1643 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1638, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1644 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1645 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨13, 1632, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1646 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1647 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨5, 1642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1648 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1649 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨23, 1626, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1650 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1651 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1644, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1652 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨27, 1625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1653 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1654 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨3, 1651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1655 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1640, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1656 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨7, 1649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1657 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime :=
  ⟨15, 1642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1508_1527 (n : ℕ) (hlo : 1508 ≤ n) (hhi : n ≤ 1527) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
private theorem exists_block_1528_1547 (n : ℕ) (hlo : 1528 ≤ n) (hhi : n ≤ 1547) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
private theorem exists_block_1548_1567 (n : ℕ) (hlo : 1548 ≤ n) (hhi : n ≤ 1567) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
private theorem exists_block_1568_1587 (n : ℕ) (hlo : 1568 ≤ n) (hhi : n ≤ 1587) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
private theorem exists_block_1588_1607 (n : ℕ) (hlo : 1588 ≤ n) (hhi : n ≤ 1607) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
private theorem exists_block_1608_1627 (n : ℕ) (hlo : 1608 ≤ n) (hhi : n ≤ 1627) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
private theorem exists_block_1628_1647 (n : ℕ) (hlo : 1628 ≤ n) (hhi : n ≤ 1647) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
private theorem exists_block_1648_1657 (n : ℕ) (hlo : 1648 ≤ n) (hhi : n ≤ 1657) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
private theorem finite (n : ℕ) (hn : 1507 < n) (hN : n ≤ 1657) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1528 with h0 | h0
  · exact exists_block_1508_1527 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h0)
  rcases Nat.lt_or_ge n 1548 with h1 | h1
  · exact exists_block_1528_1547 n h0 (Nat.lt_succ_iff.mp h1)
  rcases Nat.lt_or_ge n 1568 with h2 | h2
  · exact exists_block_1548_1567 n h1 (Nat.lt_succ_iff.mp h2)
  rcases Nat.lt_or_ge n 1588 with h3 | h3
  · exact exists_block_1568_1587 n h2 (Nat.lt_succ_iff.mp h3)
  rcases Nat.lt_or_ge n 1608 with h4 | h4
  · exact exists_block_1588_1607 n h3 (Nat.lt_succ_iff.mp h4)
  rcases Nat.lt_or_ge n 1628 with h5 | h5
  · exact exists_block_1608_1627 n h4 (Nat.lt_succ_iff.mp h5)
  rcases Nat.lt_or_ge n 1648 with h6 | h6
  · exact exists_block_1628_1647 n h5 (Nat.lt_succ_iff.mp h6)
  exact exists_block_1648_1657 n h6 hN

def H1 : Prop :=
  ∀ n : ℕ, 1657 < n → n ≤ 1900 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1900 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧
      (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220455_R1_H2_R1.H2 := by
  intro hmid hrest n hn
  by_cases hsmall : n ≤ 1657
  · exact finite n hn hsmall
  · by_cases hcut : n ≤ 1900
    · exact hmid n (by omega) hcut
    · exact hrest n (by omega)

end OMA.R_oeis_a220455_R1_H2_R1_H2_R1
