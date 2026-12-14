import OMAReductions.R_oeis_a154727_R1_H2_R1
import Mathlib

/-!
Every `n` with `1500 < n ≤ 1650` lies strictly between two primes that sum to `2 * n`.
The tail stays split at `1900`.
-/

namespace OMA.R_oeis_a154727_R1_H2_R1_H2_R1

private theorem exists_1501 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1501 ∧ 1501 < q ∧ p + q = 2 * 1501 :=
  ⟨3, 2999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1502 ∧ 1502 < q ∧ p + q = 2 * 1502 :=
  ⟨3, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1503 ∧ 1503 < q ∧ p + q = 2 * 1503 :=
  ⟨5, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1504 ∧ 1504 < q ∧ p + q = 2 * 1504 :=
  ⟨7, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1505 ∧ 1505 < q ∧ p + q = 2 * 1505 :=
  ⟨11, 2999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1506 ∧ 1506 < q ∧ p + q = 2 * 1506 :=
  ⟨11, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1507 ∧ 1507 < q ∧ p + q = 2 * 1507 :=
  ⟨3, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1508 ∧ 1508 < q ∧ p + q = 2 * 1508 :=
  ⟨5, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1509 ∧ 1509 < q ∧ p + q = 2 * 1509 :=
  ⟨7, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1510 ∧ 1510 < q ∧ p + q = 2 * 1510 :=
  ⟨19, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1511 ∧ 1511 < q ∧ p + q = 2 * 1511 :=
  ⟨3, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1512 ∧ 1512 < q ∧ p + q = 2 * 1512 :=
  ⟨5, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1513 ∧ 1513 < q ∧ p + q = 2 * 1513 :=
  ⟨3, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1514 ∧ 1514 < q ∧ p + q = 2 * 1514 :=
  ⟨5, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1515 ∧ 1515 < q ∧ p + q = 2 * 1515 :=
  ⟨7, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1516 ∧ 1516 < q ∧ p + q = 2 * 1516 :=
  ⟨13, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1517 ∧ 1517 < q ∧ p + q = 2 * 1517 :=
  ⟨11, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1518 ∧ 1518 < q ∧ p + q = 2 * 1518 :=
  ⟨13, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1519 ∧ 1519 < q ∧ p + q = 2 * 1519 :=
  ⟨19, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1520 ∧ 1520 < q ∧ p + q = 2 * 1520 :=
  ⟨3, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1521 ∧ 1521 < q ∧ p + q = 2 * 1521 :=
  ⟨5, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1522 ∧ 1522 < q ∧ p + q = 2 * 1522 :=
  ⟨3, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1523 ∧ 1523 < q ∧ p + q = 2 * 1523 :=
  ⟨5, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1524 ∧ 1524 < q ∧ p + q = 2 * 1524 :=
  ⟨7, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1525 ∧ 1525 < q ∧ p + q = 2 * 1525 :=
  ⟨13, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1526 ∧ 1526 < q ∧ p + q = 2 * 1526 :=
  ⟨3, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1527 ∧ 1527 < q ∧ p + q = 2 * 1527 :=
  ⟨5, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1528 ∧ 1528 < q ∧ p + q = 2 * 1528 :=
  ⟨7, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1529 ∧ 1529 < q ∧ p + q = 2 * 1529 :=
  ⟨17, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1530 ∧ 1530 < q ∧ p + q = 2 * 1530 :=
  ⟨11, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1531 ∧ 1531 < q ∧ p + q = 2 * 1531 :=
  ⟨13, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1532 ∧ 1532 < q ∧ p + q = 2 * 1532 :=
  ⟨3, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1533 ∧ 1533 < q ∧ p + q = 2 * 1533 :=
  ⟨5, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1534 ∧ 1534 < q ∧ p + q = 2 * 1534 :=
  ⟨7, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1535 ∧ 1535 < q ∧ p + q = 2 * 1535 :=
  ⟨3, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1536 ∧ 1536 < q ∧ p + q = 2 * 1536 :=
  ⟨5, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1537 ∧ 1537 < q ∧ p + q = 2 * 1537 :=
  ⟨7, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1538 ∧ 1538 < q ∧ p + q = 2 * 1538 :=
  ⟨53, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1539 ∧ 1539 < q ∧ p + q = 2 * 1539 :=
  ⟨11, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1540 ∧ 1540 < q ∧ p + q = 2 * 1540 :=
  ⟨13, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1541 ∧ 1541 < q ∧ p + q = 2 * 1541 :=
  ⟨3, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1542 ∧ 1542 < q ∧ p + q = 2 * 1542 :=
  ⟨5, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1543 ∧ 1543 < q ∧ p + q = 2 * 1543 :=
  ⟨3, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1544 ∧ 1544 < q ∧ p + q = 2 * 1544 :=
  ⟨5, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1545 ∧ 1545 < q ∧ p + q = 2 * 1545 :=
  ⟨7, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1546 ∧ 1546 < q ∧ p + q = 2 * 1546 :=
  ⟨3, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1547 ∧ 1547 < q ∧ p + q = 2 * 1547 :=
  ⟨5, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1548 ∧ 1548 < q ∧ p + q = 2 * 1548 :=
  ⟨7, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1549 ∧ 1549 < q ∧ p + q = 2 * 1549 :=
  ⟨19, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1550 ∧ 1550 < q ∧ p + q = 2 * 1550 :=
  ⟨11, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1551 ∧ 1551 < q ∧ p + q = 2 * 1551 :=
  ⟨13, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1552 ∧ 1552 < q ∧ p + q = 2 * 1552 :=
  ⟨37, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1553 ∧ 1553 < q ∧ p + q = 2 * 1553 :=
  ⟨17, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1554 ∧ 1554 < q ∧ p + q = 2 * 1554 :=
  ⟨19, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1555 ∧ 1555 < q ∧ p + q = 2 * 1555 :=
  ⟨31, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1556 ∧ 1556 < q ∧ p + q = 2 * 1556 :=
  ⟨3, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1557 ∧ 1557 < q ∧ p + q = 2 * 1557 :=
  ⟨5, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1558 ∧ 1558 < q ∧ p + q = 2 * 1558 :=
  ⟨7, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1559 ∧ 1559 < q ∧ p + q = 2 * 1559 :=
  ⟨29, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1560 ∧ 1560 < q ∧ p + q = 2 * 1560 :=
  ⟨11, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1561 ∧ 1561 < q ∧ p + q = 2 * 1561 :=
  ⟨3, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1562 ∧ 1562 < q ∧ p + q = 2 * 1562 :=
  ⟨3, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1563 ∧ 1563 < q ∧ p + q = 2 * 1563 :=
  ⟨5, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1564 ∧ 1564 < q ∧ p + q = 2 * 1564 :=
  ⟨7, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1565 ∧ 1565 < q ∧ p + q = 2 * 1565 :=
  ⟨11, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1566 ∧ 1566 < q ∧ p + q = 2 * 1566 :=
  ⟨11, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1567 ∧ 1567 < q ∧ p + q = 2 * 1567 :=
  ⟨13, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1568 ∧ 1568 < q ∧ p + q = 2 * 1568 :=
  ⟨17, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1569 ∧ 1569 < q ∧ p + q = 2 * 1569 :=
  ⟨17, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1570 ∧ 1570 < q ∧ p + q = 2 * 1570 :=
  ⟨3, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1571 ∧ 1571 < q ∧ p + q = 2 * 1571 :=
  ⟨5, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1572 ∧ 1572 < q ∧ p + q = 2 * 1572 :=
  ⟨7, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1573 ∧ 1573 < q ∧ p + q = 2 * 1573 :=
  ⟨37, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1574 ∧ 1574 < q ∧ p + q = 2 * 1574 :=
  ⟨11, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1575 ∧ 1575 < q ∧ p + q = 2 * 1575 :=
  ⟨13, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1576 ∧ 1576 < q ∧ p + q = 2 * 1576 :=
  ⟨31, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1577 ∧ 1577 < q ∧ p + q = 2 * 1577 :=
  ⟨17, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1578 ∧ 1578 < q ∧ p + q = 2 * 1578 :=
  ⟨19, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1579 ∧ 1579 < q ∧ p + q = 2 * 1579 :=
  ⟨37, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1580 ∧ 1580 < q ∧ p + q = 2 * 1580 :=
  ⟨23, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1581 ∧ 1581 < q ∧ p + q = 2 * 1581 :=
  ⟨41, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1582 ∧ 1582 < q ∧ p + q = 2 * 1582 :=
  ⟨43, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1583 ∧ 1583 < q ∧ p + q = 2 * 1583 :=
  ⟨3, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1584 ∧ 1584 < q ∧ p + q = 2 * 1584 :=
  ⟨5, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1585 ∧ 1585 < q ∧ p + q = 2 * 1585 :=
  ⟨3, 3167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1586 ∧ 1586 < q ∧ p + q = 2 * 1586 :=
  ⟨3, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1587 ∧ 1587 < q ∧ p + q = 2 * 1587 :=
  ⟨5, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1588 ∧ 1588 < q ∧ p + q = 2 * 1588 :=
  ⟨7, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1589 ∧ 1589 < q ∧ p + q = 2 * 1589 :=
  ⟨11, 3167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1590 ∧ 1590 < q ∧ p + q = 2 * 1590 :=
  ⟨11, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1591 ∧ 1591 < q ∧ p + q = 2 * 1591 :=
  ⟨13, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1592 ∧ 1592 < q ∧ p + q = 2 * 1592 :=
  ⟨3, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1593 ∧ 1593 < q ∧ p + q = 2 * 1593 :=
  ⟨5, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1594 ∧ 1594 < q ∧ p + q = 2 * 1594 :=
  ⟨7, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1595 ∧ 1595 < q ∧ p + q = 2 * 1595 :=
  ⟨3, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1596 ∧ 1596 < q ∧ p + q = 2 * 1596 :=
  ⟨5, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1597 ∧ 1597 < q ∧ p + q = 2 * 1597 :=
  ⟨3, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1598 ∧ 1598 < q ∧ p + q = 2 * 1598 :=
  ⟨5, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1599 ∧ 1599 < q ∧ p + q = 2 * 1599 :=
  ⟨7, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1600 ∧ 1600 < q ∧ p + q = 2 * 1600 :=
  ⟨13, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1601 ∧ 1601 < q ∧ p + q = 2 * 1601 :=
  ⟨11, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1602 ∧ 1602 < q ∧ p + q = 2 * 1602 :=
  ⟨13, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1603 ∧ 1603 < q ∧ p + q = 2 * 1603 :=
  ⟨3, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1604 ∧ 1604 < q ∧ p + q = 2 * 1604 :=
  ⟨5, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1605 ∧ 1605 < q ∧ p + q = 2 * 1605 :=
  ⟨7, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1606 ∧ 1606 < q ∧ p + q = 2 * 1606 :=
  ⟨3, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1607 ∧ 1607 < q ∧ p + q = 2 * 1607 :=
  ⟨5, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1608 ∧ 1608 < q ∧ p + q = 2 * 1608 :=
  ⟨7, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1609 ∧ 1609 < q ∧ p + q = 2 * 1609 :=
  ⟨31, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1610 ∧ 1610 < q ∧ p + q = 2 * 1610 :=
  ⟨3, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1611 ∧ 1611 < q ∧ p + q = 2 * 1611 :=
  ⟨5, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1612 ∧ 1612 < q ∧ p + q = 2 * 1612 :=
  ⟨3, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1613 ∧ 1613 < q ∧ p + q = 2 * 1613 :=
  ⟨5, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1614 ∧ 1614 < q ∧ p + q = 2 * 1614 :=
  ⟨7, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1615 ∧ 1615 < q ∧ p + q = 2 * 1615 :=
  ⟨13, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1616 ∧ 1616 < q ∧ p + q = 2 * 1616 :=
  ⟨3, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1617 ∧ 1617 < q ∧ p + q = 2 * 1617 :=
  ⟨5, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1618 ∧ 1618 < q ∧ p + q = 2 * 1618 :=
  ⟨7, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1619 ∧ 1619 < q ∧ p + q = 2 * 1619 :=
  ⟨17, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1620 ∧ 1620 < q ∧ p + q = 2 * 1620 :=
  ⟨11, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1621 ∧ 1621 < q ∧ p + q = 2 * 1621 :=
  ⟨13, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1622 ∧ 1622 < q ∧ p + q = 2 * 1622 :=
  ⟨23, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1623 ∧ 1623 < q ∧ p + q = 2 * 1623 :=
  ⟨17, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1624 ∧ 1624 < q ∧ p + q = 2 * 1624 :=
  ⟨19, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1625 ∧ 1625 < q ∧ p + q = 2 * 1625 :=
  ⟨29, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1626 ∧ 1626 < q ∧ p + q = 2 * 1626 :=
  ⟨23, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1627 ∧ 1627 < q ∧ p + q = 2 * 1627 :=
  ⟨3, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1628 ∧ 1628 < q ∧ p + q = 2 * 1628 :=
  ⟨3, 3253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1629 ∧ 1629 < q ∧ p + q = 2 * 1629 :=
  ⟨5, 3253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1630 ∧ 1630 < q ∧ p + q = 2 * 1630 :=
  ⟨3, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1631 ∧ 1631 < q ∧ p + q = 2 * 1631 :=
  ⟨3, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1632 ∧ 1632 < q ∧ p + q = 2 * 1632 :=
  ⟨5, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1633 ∧ 1633 < q ∧ p + q = 2 * 1633 :=
  ⟨7, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1634 ∧ 1634 < q ∧ p + q = 2 * 1634 :=
  ⟨11, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1635 ∧ 1635 < q ∧ p + q = 2 * 1635 :=
  ⟨11, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1636 ∧ 1636 < q ∧ p + q = 2 * 1636 :=
  ⟨13, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1637 ∧ 1637 < q ∧ p + q = 2 * 1637 :=
  ⟨3, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1638 ∧ 1638 < q ∧ p + q = 2 * 1638 :=
  ⟨5, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1639 ∧ 1639 < q ∧ p + q = 2 * 1639 :=
  ⟨7, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1640 ∧ 1640 < q ∧ p + q = 2 * 1640 :=
  ⟨23, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1641 ∧ 1641 < q ∧ p + q = 2 * 1641 :=
  ⟨11, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1642 ∧ 1642 < q ∧ p + q = 2 * 1642 :=
  ⟨13, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1643 ∧ 1643 < q ∧ p + q = 2 * 1643 :=
  ⟨29, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1644 ∧ 1644 < q ∧ p + q = 2 * 1644 :=
  ⟨17, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1645 ∧ 1645 < q ∧ p + q = 2 * 1645 :=
  ⟨19, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1646 ∧ 1646 < q ∧ p + q = 2 * 1646 :=
  ⟨41, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1647 ∧ 1647 < q ∧ p + q = 2 * 1647 :=
  ⟨23, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1648 ∧ 1648 < q ∧ p + q = 2 * 1648 :=
  ⟨37, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1649 ∧ 1649 < q ∧ p + q = 2 * 1649 :=
  ⟨41, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1650 ∧ 1650 < q ∧ p + q = 2 * 1650 :=
  ⟨29, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1501_1520 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1520) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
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
private theorem finite (n : ℕ) (hn : 1500 < n) (hN : n ≤ 1650) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1521 with h0 | h0
  · exact exists_block_1501_1520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h0)
  rcases Nat.lt_or_ge n 1541 with h1 | h1
  · exact exists_block_1521_1540 n h0 (Nat.lt_succ_iff.mp h1)
  rcases Nat.lt_or_ge n 1561 with h2 | h2
  · exact exists_block_1541_1560 n h1 (Nat.lt_succ_iff.mp h2)
  rcases Nat.lt_or_ge n 1581 with h3 | h3
  · exact exists_block_1561_1580 n h2 (Nat.lt_succ_iff.mp h3)
  rcases Nat.lt_or_ge n 1601 with h4 | h4
  · exact exists_block_1581_1600 n h3 (Nat.lt_succ_iff.mp h4)
  rcases Nat.lt_or_ge n 1621 with h5 | h5
  · exact exists_block_1601_1620 n h4 (Nat.lt_succ_iff.mp h5)
  rcases Nat.lt_or_ge n 1641 with h6 | h6
  · exact exists_block_1621_1640 n h5 (Nat.lt_succ_iff.mp h6)
  exact exists_block_1641_1650 n h6 hN

def H1 : Prop :=
  ∀ n : ℕ, 1650 < n → n ≤ 1900 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1900 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a154727_R1_H2_R1.H2 := by
  intro hmid hrest n hn
  by_cases hsmall : n ≤ 1650
  · exact finite n hn hsmall
  · by_cases hcut : n ≤ 1900
    · exact hmid n (by omega) hcut
    · exact hrest n (by omega)

end OMA.R_oeis_a154727_R1_H2_R1_H2_R1
