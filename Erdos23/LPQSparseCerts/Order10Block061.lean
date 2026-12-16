module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3916,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1464_valid : lpqSparseCertificateCheck lpqOrder10Cert1464 = true := by
  decide +kernel

def lpqOrder10Cert1465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3918,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1465_valid : lpqSparseCertificateCheck lpqOrder10Cert1465 = true := by
  decide +kernel

def lpqOrder10Cert1466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3919,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1466_valid : lpqSparseCertificateCheck lpqOrder10Cert1466 = true := by
  decide +kernel

def lpqOrder10Cert1467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3921,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 2), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1467_valid : lpqSparseCertificateCheck lpqOrder10Cert1467 = true := by
  decide +kernel

def lpqOrder10Cert1468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3922,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (7, 9), (8, 9)],
  demands := [(2, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1468_valid : lpqSparseCertificateCheck lpqOrder10Cert1468 = true := by
  decide +kernel

def lpqOrder10Cert1469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3923,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1469_valid : lpqSparseCertificateCheck lpqOrder10Cert1469 = true := by
  decide +kernel

def lpqOrder10Cert1470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3927,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1470_valid : lpqSparseCertificateCheck lpqOrder10Cert1470 = true := by
  decide +kernel

def lpqOrder10Cert1471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3928,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1471_valid : lpqSparseCertificateCheck lpqOrder10Cert1471 = true := by
  decide +kernel

def lpqOrder10Cert1472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3929,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1472_valid : lpqSparseCertificateCheck lpqOrder10Cert1472 = true := by
  decide +kernel

def lpqOrder10Cert1473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3930,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1473_valid : lpqSparseCertificateCheck lpqOrder10Cert1473 = true := by
  decide +kernel

def lpqOrder10Cert1474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3934,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1474_valid : lpqSparseCertificateCheck lpqOrder10Cert1474 = true := by
  decide +kernel

def lpqOrder10Cert1475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1475_valid : lpqSparseCertificateCheck lpqOrder10Cert1475 = true := by
  decide +kernel

def lpqOrder10Cert1476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3936,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1476_valid : lpqSparseCertificateCheck lpqOrder10Cert1476 = true := by
  decide +kernel

def lpqOrder10Cert1477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1477_valid : lpqSparseCertificateCheck lpqOrder10Cert1477 = true := by
  decide +kernel

def lpqOrder10Cert1478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3939,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1478_valid : lpqSparseCertificateCheck lpqOrder10Cert1478 = true := by
  decide +kernel

def lpqOrder10Cert1479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3940,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1479_valid : lpqSparseCertificateCheck lpqOrder10Cert1479 = true := by
  decide +kernel

def lpqOrder10Cert1480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3941,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1480_valid : lpqSparseCertificateCheck lpqOrder10Cert1480 = true := by
  decide +kernel

def lpqOrder10Cert1481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3942,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1481_valid : lpqSparseCertificateCheck lpqOrder10Cert1481 = true := by
  decide +kernel

def lpqOrder10Cert1482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3943,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1482_valid : lpqSparseCertificateCheck lpqOrder10Cert1482 = true := by
  decide +kernel

def lpqOrder10Cert1483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3944,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1483_valid : lpqSparseCertificateCheck lpqOrder10Cert1483 = true := by
  decide +kernel

def lpqOrder10Cert1484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3945,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8)],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 49],
  dualCuts := [(412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1484_valid : lpqSparseCertificateCheck lpqOrder10Cert1484 = true := by
  decide +kernel

def lpqOrder10Cert1485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3946,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1485_valid : lpqSparseCertificateCheck lpqOrder10Cert1485 = true := by
  decide +kernel

def lpqOrder10Cert1486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3949,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (2, 6), (3, 6), (4, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1486_valid : lpqSparseCertificateCheck lpqOrder10Cert1486 = true := by
  decide +kernel

def lpqOrder10Cert1487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3950,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1487_valid : lpqSparseCertificateCheck lpqOrder10Cert1487 = true := by
  decide +kernel

end Erdos23
