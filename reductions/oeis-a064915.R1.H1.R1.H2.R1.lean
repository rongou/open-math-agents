import OMAReductions.R_oeis_a064915_R1_H1_R1
import Mathlib

/-!
Every odd `n` with `1410 < n ≤ 1560` is `p + 4 * q` for primes `p` and `q`.
The tail stays split at `1800`.
-/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1

private theorem exists_1411 (ho : 1411 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1411 = p + q * 2 ^ 2 :=
  ⟨1399, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (ho : 1412 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1412 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1413 (ho : 1413 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1413 = p + q * 2 ^ 2 :=
  ⟨1361, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (ho : 1414 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1414 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1415 (ho : 1415 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1415 = p + q * 2 ^ 2 :=
  ⟨1291, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (ho : 1416 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1416 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1417 (ho : 1417 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1417 = p + q * 2 ^ 2 :=
  ⟨1409, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (ho : 1418 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1418 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1419 (ho : 1419 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1419 = p + q * 2 ^ 2 :=
  ⟨1399, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (ho : 1420 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1420 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1421 (ho : 1421 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1421 = p + q * 2 ^ 2 :=
  ⟨1409, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (ho : 1422 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1422 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1423 (ho : 1423 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1423 = p + q * 2 ^ 2 :=
  ⟨1307, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (ho : 1424 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1424 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1425 (ho : 1425 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1425 = p + q * 2 ^ 2 :=
  ⟨1381, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (ho : 1426 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1426 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1427 (ho : 1427 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1427 = p + q * 2 ^ 2 :=
  ⟨1399, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (ho : 1428 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1428 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1429 (ho : 1429 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1429 = p + q * 2 ^ 2 :=
  ⟨1409, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (ho : 1430 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1430 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1431 (ho : 1431 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1431 = p + q * 2 ^ 2 :=
  ⟨1423, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (ho : 1432 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1432 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1433 (ho : 1433 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1433 = p + q * 2 ^ 2 :=
  ⟨1381, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (ho : 1434 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1434 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1435 (ho : 1435 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1435 = p + q * 2 ^ 2 :=
  ⟨1427, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (ho : 1436 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1436 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1437 (ho : 1437 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1437 = p + q * 2 ^ 2 :=
  ⟨1429, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (ho : 1438 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1438 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1439 (ho : 1439 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1439 = p + q * 2 ^ 2 :=
  ⟨1427, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (ho : 1440 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1440 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1441 (ho : 1441 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1441 = p + q * 2 ^ 2 :=
  ⟨1433, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (ho : 1442 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1442 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1443 (ho : 1443 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1443 = p + q * 2 ^ 2 :=
  ⟨1423, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (ho : 1444 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1444 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1445 (ho : 1445 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1445 = p + q * 2 ^ 2 :=
  ⟨1433, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (ho : 1446 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1446 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1447 (ho : 1447 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1447 = p + q * 2 ^ 2 :=
  ⟨1439, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (ho : 1448 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1448 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1449 (ho : 1449 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1449 = p + q * 2 ^ 2 :=
  ⟨1429, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (ho : 1450 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1450 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1451 (ho : 1451 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1451 = p + q * 2 ^ 2 :=
  ⟨1439, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (ho : 1452 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1452 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1453 (ho : 1453 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1453 = p + q * 2 ^ 2 :=
  ⟨1433, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (ho : 1454 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1454 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1455 (ho : 1455 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1455 = p + q * 2 ^ 2 :=
  ⟨1447, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (ho : 1456 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1456 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1457 (ho : 1457 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1457 = p + q * 2 ^ 2 :=
  ⟨1429, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (ho : 1458 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1458 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1459 (ho : 1459 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1459 = p + q * 2 ^ 2 :=
  ⟨1451, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (ho : 1460 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1460 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1461 (ho : 1461 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1461 = p + q * 2 ^ 2 :=
  ⟨1453, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (ho : 1462 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1462 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1463 (ho : 1463 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1463 = p + q * 2 ^ 2 :=
  ⟨1451, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (ho : 1464 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1464 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1465 (ho : 1465 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1465 = p + q * 2 ^ 2 :=
  ⟨1453, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (ho : 1466 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1466 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1467 (ho : 1467 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1467 = p + q * 2 ^ 2 :=
  ⟨1459, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (ho : 1468 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1468 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1469 (ho : 1469 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1469 = p + q * 2 ^ 2 :=
  ⟨1321, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (ho : 1470 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1470 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1471 (ho : 1471 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1471 = p + q * 2 ^ 2 :=
  ⟨1459, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (ho : 1472 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1472 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1473 (ho : 1473 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1473 = p + q * 2 ^ 2 :=
  ⟨1453, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (ho : 1474 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1474 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1475 (ho : 1475 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1475 = p + q * 2 ^ 2 :=
  ⟨1447, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (ho : 1476 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1476 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1477 (ho : 1477 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1477 = p + q * 2 ^ 2 :=
  ⟨1433, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (ho : 1478 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1478 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1479 (ho : 1479 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1479 = p + q * 2 ^ 2 :=
  ⟨1471, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (ho : 1480 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1480 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1481 (ho : 1481 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1481 = p + q * 2 ^ 2 :=
  ⟨1453, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (ho : 1482 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1482 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1483 (ho : 1483 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1483 = p + q * 2 ^ 2 :=
  ⟨1471, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (ho : 1484 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1484 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1485 (ho : 1485 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1485 = p + q * 2 ^ 2 :=
  ⟨1433, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (ho : 1486 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1486 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1487 (ho : 1487 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1487 = p + q * 2 ^ 2 :=
  ⟨1459, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (ho : 1488 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1488 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1489 (ho : 1489 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1489 = p + q * 2 ^ 2 :=
  ⟨1481, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (ho : 1490 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1490 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1491 (ho : 1491 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1491 = p + q * 2 ^ 2 :=
  ⟨1483, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (ho : 1492 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1492 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1493 (ho : 1493 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1493 = p + q * 2 ^ 2 :=
  ⟨1481, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (ho : 1494 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1494 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1495 (ho : 1495 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1495 = p + q * 2 ^ 2 :=
  ⟨1487, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (ho : 1496 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1496 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1497 (ho : 1497 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1497 = p + q * 2 ^ 2 :=
  ⟨1489, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (ho : 1498 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1498 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1499 (ho : 1499 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1499 = p + q * 2 ^ 2 :=
  ⟨1487, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (ho : 1500 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1500 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1501 (ho : 1501 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1501 = p + q * 2 ^ 2 :=
  ⟨1493, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (ho : 1502 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1502 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1503 (ho : 1503 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1503 = p + q * 2 ^ 2 :=
  ⟨1483, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (ho : 1504 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1504 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1505 (ho : 1505 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1505 = p + q * 2 ^ 2 :=
  ⟨1493, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (ho : 1506 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1506 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1507 (ho : 1507 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1507 = p + q * 2 ^ 2 :=
  ⟨1499, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (ho : 1508 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1508 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1509 (ho : 1509 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1509 = p + q * 2 ^ 2 :=
  ⟨1489, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (ho : 1510 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1510 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1511 (ho : 1511 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1511 = p + q * 2 ^ 2 :=
  ⟨1499, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (ho : 1512 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1512 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1513 (ho : 1513 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1513 = p + q * 2 ^ 2 :=
  ⟨1493, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (ho : 1514 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1514 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1515 (ho : 1515 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1515 = p + q * 2 ^ 2 :=
  ⟨1487, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (ho : 1516 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1516 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1517 (ho : 1517 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1517 = p + q * 2 ^ 2 :=
  ⟨1489, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (ho : 1518 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1518 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1519 (ho : 1519 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1519 = p + q * 2 ^ 2 :=
  ⟨1511, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (ho : 1520 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1520 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1521 (ho : 1521 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1521 = p + q * 2 ^ 2 :=
  ⟨1493, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (ho : 1522 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1522 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1523 (ho : 1523 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1523 = p + q * 2 ^ 2 :=
  ⟨1511, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (ho : 1524 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1524 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1525 (ho : 1525 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1525 = p + q * 2 ^ 2 :=
  ⟨1481, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (ho : 1526 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1526 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1527 (ho : 1527 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1527 = p + q * 2 ^ 2 :=
  ⟨1499, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (ho : 1528 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1528 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1529 (ho : 1529 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1529 = p + q * 2 ^ 2 :=
  ⟨1453, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (ho : 1530 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1530 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1531 (ho : 1531 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1531 = p + q * 2 ^ 2 :=
  ⟨1523, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (ho : 1532 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1532 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1533 (ho : 1533 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1533 = p + q * 2 ^ 2 :=
  ⟨1489, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (ho : 1534 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1534 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1535 (ho : 1535 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1535 = p + q * 2 ^ 2 :=
  ⟨1523, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (ho : 1536 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1536 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1537 (ho : 1537 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1537 = p + q * 2 ^ 2 :=
  ⟨1493, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (ho : 1538 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1538 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1539 (ho : 1539 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1539 = p + q * 2 ^ 2 :=
  ⟨1531, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (ho : 1540 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1540 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1541 (ho : 1541 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1541 = p + q * 2 ^ 2 :=
  ⟨1489, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (ho : 1542 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1542 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1543 (ho : 1543 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1543 = p + q * 2 ^ 2 :=
  ⟨1531, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (ho : 1544 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1544 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1545 (ho : 1545 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1545 = p + q * 2 ^ 2 :=
  ⟨1493, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (ho : 1546 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1546 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1547 (ho : 1547 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1547 = p + q * 2 ^ 2 :=
  ⟨1471, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (ho : 1548 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1548 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1549 (ho : 1549 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1549 = p + q * 2 ^ 2 :=
  ⟨1481, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (ho : 1550 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1550 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1551 (ho : 1551 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1551 = p + q * 2 ^ 2 :=
  ⟨1543, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (ho : 1552 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1552 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1553 (ho : 1553 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1553 = p + q * 2 ^ 2 :=
  ⟨1429, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (ho : 1554 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1554 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1555 (ho : 1555 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1555 = p + q * 2 ^ 2 :=
  ⟨1543, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (ho : 1556 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1556 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1557 (ho : 1557 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1557 = p + q * 2 ^ 2 :=
  ⟨1549, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (ho : 1558 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1558 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1559 (ho : 1559 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1559 = p + q * 2 ^ 2 :=
  ⟨1531, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (ho : 1560 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1560 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_block_1411_1430 (n : ℕ) (hlo : 1411 ≤ n) (hhi : n ≤ 1430) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1411 ho
  · exact exists_1412 ho
  · exact exists_1413 ho
  · exact exists_1414 ho
  · exact exists_1415 ho
  · exact exists_1416 ho
  · exact exists_1417 ho
  · exact exists_1418 ho
  · exact exists_1419 ho
  · exact exists_1420 ho
  · exact exists_1421 ho
  · exact exists_1422 ho
  · exact exists_1423 ho
  · exact exists_1424 ho
  · exact exists_1425 ho
  · exact exists_1426 ho
  · exact exists_1427 ho
  · exact exists_1428 ho
  · exact exists_1429 ho
  · exact exists_1430 ho
private theorem exists_block_1431_1450 (n : ℕ) (hlo : 1431 ≤ n) (hhi : n ≤ 1450) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1431 ho
  · exact exists_1432 ho
  · exact exists_1433 ho
  · exact exists_1434 ho
  · exact exists_1435 ho
  · exact exists_1436 ho
  · exact exists_1437 ho
  · exact exists_1438 ho
  · exact exists_1439 ho
  · exact exists_1440 ho
  · exact exists_1441 ho
  · exact exists_1442 ho
  · exact exists_1443 ho
  · exact exists_1444 ho
  · exact exists_1445 ho
  · exact exists_1446 ho
  · exact exists_1447 ho
  · exact exists_1448 ho
  · exact exists_1449 ho
  · exact exists_1450 ho
private theorem exists_block_1451_1470 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1470) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1451 ho
  · exact exists_1452 ho
  · exact exists_1453 ho
  · exact exists_1454 ho
  · exact exists_1455 ho
  · exact exists_1456 ho
  · exact exists_1457 ho
  · exact exists_1458 ho
  · exact exists_1459 ho
  · exact exists_1460 ho
  · exact exists_1461 ho
  · exact exists_1462 ho
  · exact exists_1463 ho
  · exact exists_1464 ho
  · exact exists_1465 ho
  · exact exists_1466 ho
  · exact exists_1467 ho
  · exact exists_1468 ho
  · exact exists_1469 ho
  · exact exists_1470 ho
private theorem exists_block_1471_1490 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1490) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1471 ho
  · exact exists_1472 ho
  · exact exists_1473 ho
  · exact exists_1474 ho
  · exact exists_1475 ho
  · exact exists_1476 ho
  · exact exists_1477 ho
  · exact exists_1478 ho
  · exact exists_1479 ho
  · exact exists_1480 ho
  · exact exists_1481 ho
  · exact exists_1482 ho
  · exact exists_1483 ho
  · exact exists_1484 ho
  · exact exists_1485 ho
  · exact exists_1486 ho
  · exact exists_1487 ho
  · exact exists_1488 ho
  · exact exists_1489 ho
  · exact exists_1490 ho
private theorem exists_block_1491_1510 (n : ℕ) (hlo : 1491 ≤ n) (hhi : n ≤ 1510) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1491 ho
  · exact exists_1492 ho
  · exact exists_1493 ho
  · exact exists_1494 ho
  · exact exists_1495 ho
  · exact exists_1496 ho
  · exact exists_1497 ho
  · exact exists_1498 ho
  · exact exists_1499 ho
  · exact exists_1500 ho
  · exact exists_1501 ho
  · exact exists_1502 ho
  · exact exists_1503 ho
  · exact exists_1504 ho
  · exact exists_1505 ho
  · exact exists_1506 ho
  · exact exists_1507 ho
  · exact exists_1508 ho
  · exact exists_1509 ho
  · exact exists_1510 ho
private theorem exists_block_1511_1530 (n : ℕ) (hlo : 1511 ≤ n) (hhi : n ≤ 1530) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1511 ho
  · exact exists_1512 ho
  · exact exists_1513 ho
  · exact exists_1514 ho
  · exact exists_1515 ho
  · exact exists_1516 ho
  · exact exists_1517 ho
  · exact exists_1518 ho
  · exact exists_1519 ho
  · exact exists_1520 ho
  · exact exists_1521 ho
  · exact exists_1522 ho
  · exact exists_1523 ho
  · exact exists_1524 ho
  · exact exists_1525 ho
  · exact exists_1526 ho
  · exact exists_1527 ho
  · exact exists_1528 ho
  · exact exists_1529 ho
  · exact exists_1530 ho
private theorem exists_block_1531_1550 (n : ℕ) (hlo : 1531 ≤ n) (hhi : n ≤ 1550) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1531 ho
  · exact exists_1532 ho
  · exact exists_1533 ho
  · exact exists_1534 ho
  · exact exists_1535 ho
  · exact exists_1536 ho
  · exact exists_1537 ho
  · exact exists_1538 ho
  · exact exists_1539 ho
  · exact exists_1540 ho
  · exact exists_1541 ho
  · exact exists_1542 ho
  · exact exists_1543 ho
  · exact exists_1544 ho
  · exact exists_1545 ho
  · exact exists_1546 ho
  · exact exists_1547 ho
  · exact exists_1548 ho
  · exact exists_1549 ho
  · exact exists_1550 ho
private theorem exists_block_1551_1560 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1560) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1551 ho
  · exact exists_1552 ho
  · exact exists_1553 ho
  · exact exists_1554 ho
  · exact exists_1555 ho
  · exact exists_1556 ho
  · exact exists_1557 ho
  · exact exists_1558 ho
  · exact exists_1559 ho
  · exact exists_1560 ho
private theorem finite (n : ℕ) (hn : 1410 < n) (hN : n ≤ 1560) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 1431 with h0 | h0
  · exact exists_block_1411_1430 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h0) ho
  rcases Nat.lt_or_ge n 1451 with h1 | h1
  · exact exists_block_1431_1450 n h0 (Nat.lt_succ_iff.mp h1) ho
  rcases Nat.lt_or_ge n 1471 with h2 | h2
  · exact exists_block_1451_1470 n h1 (Nat.lt_succ_iff.mp h2) ho
  rcases Nat.lt_or_ge n 1491 with h3 | h3
  · exact exists_block_1471_1490 n h2 (Nat.lt_succ_iff.mp h3) ho
  rcases Nat.lt_or_ge n 1511 with h4 | h4
  · exact exists_block_1491_1510 n h3 (Nat.lt_succ_iff.mp h4) ho
  rcases Nat.lt_or_ge n 1531 with h5 | h5
  · exact exists_block_1511_1530 n h4 (Nat.lt_succ_iff.mp h5) ho
  rcases Nat.lt_or_ge n 1551 with h6 | h6
  · exact exists_block_1531_1550 n h5 (Nat.lt_succ_iff.mp h6) ho
  exact exists_block_1551_1560 n h6 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1560 < n → n ≤ 1800 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1800 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1.H2 := by
  intro hmid hrest n hn ho
  by_cases hsmall : n ≤ 1560
  · exact finite n hn hsmall ho
  · by_cases hcut : n ≤ 1800
    · exact hmid n (by omega) hcut ho
    · exact hrest n (by omega) ho

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1
