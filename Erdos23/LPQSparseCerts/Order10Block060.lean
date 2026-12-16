module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3861,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1440_valid : lpqSparseCertificateCheck lpqOrder10Cert1440 = true := by
  decide +kernel

def lpqOrder10Cert1441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3862,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1441_valid : lpqSparseCertificateCheck lpqOrder10Cert1441 = true := by
  decide +kernel

def lpqOrder10Cert1442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3870,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1442_valid : lpqSparseCertificateCheck lpqOrder10Cert1442 = true := by
  decide +kernel

def lpqOrder10Cert1443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3877,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1443_valid : lpqSparseCertificateCheck lpqOrder10Cert1443 = true := by
  decide +kernel

def lpqOrder10Cert1444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3878,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1444_valid : lpqSparseCertificateCheck lpqOrder10Cert1444 = true := by
  decide +kernel

def lpqOrder10Cert1445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3879,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1445_valid : lpqSparseCertificateCheck lpqOrder10Cert1445 = true := by
  decide +kernel

def lpqOrder10Cert1446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3880,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1446_valid : lpqSparseCertificateCheck lpqOrder10Cert1446 = true := by
  decide +kernel

def lpqOrder10Cert1447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3881,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1447_valid : lpqSparseCertificateCheck lpqOrder10Cert1447 = true := by
  decide +kernel

def lpqOrder10Cert1448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3882,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1448_valid : lpqSparseCertificateCheck lpqOrder10Cert1448 = true := by
  decide +kernel

def lpqOrder10Cert1449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3883,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 3), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1449_valid : lpqSparseCertificateCheck lpqOrder10Cert1449 = true := by
  decide +kernel

def lpqOrder10Cert1450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3884,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1450_valid : lpqSparseCertificateCheck lpqOrder10Cert1450 = true := by
  decide +kernel

def lpqOrder10Cert1451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3885,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1451_valid : lpqSparseCertificateCheck lpqOrder10Cert1451 = true := by
  decide +kernel

def lpqOrder10Cert1452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1452_valid : lpqSparseCertificateCheck lpqOrder10Cert1452 = true := by
  decide +kernel

def lpqOrder10Cert1453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3887,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1453_valid : lpqSparseCertificateCheck lpqOrder10Cert1453 = true := by
  decide +kernel

def lpqOrder10Cert1454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3888,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1454_valid : lpqSparseCertificateCheck lpqOrder10Cert1454 = true := by
  decide +kernel

def lpqOrder10Cert1455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3895,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1455_valid : lpqSparseCertificateCheck lpqOrder10Cert1455 = true := by
  decide +kernel

def lpqOrder10Cert1456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3900,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1456_valid : lpqSparseCertificateCheck lpqOrder10Cert1456 = true := by
  decide +kernel

def lpqOrder10Cert1457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3901,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(3, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1457_valid : lpqSparseCertificateCheck lpqOrder10Cert1457 = true := by
  decide +kernel

def lpqOrder10Cert1458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3902,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1458_valid : lpqSparseCertificateCheck lpqOrder10Cert1458 = true := by
  decide +kernel

def lpqOrder10Cert1459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3903,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1459_valid : lpqSparseCertificateCheck lpqOrder10Cert1459 = true := by
  decide +kernel

def lpqOrder10Cert1460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3911,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1460_valid : lpqSparseCertificateCheck lpqOrder10Cert1460 = true := by
  decide +kernel

def lpqOrder10Cert1461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3912,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1461_valid : lpqSparseCertificateCheck lpqOrder10Cert1461 = true := by
  decide +kernel

def lpqOrder10Cert1462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3913,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1462_valid : lpqSparseCertificateCheck lpqOrder10Cert1462 = true := by
  decide +kernel

def lpqOrder10Cert1463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3915,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1463_valid : lpqSparseCertificateCheck lpqOrder10Cert1463 = true := by
  decide +kernel

end Erdos23
