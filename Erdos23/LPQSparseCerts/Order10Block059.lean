module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3824,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1416_valid : lpqSparseCertificateCheck lpqOrder10Cert1416 = true := by
  decide +kernel

def lpqOrder10Cert1417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3827,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1417_valid : lpqSparseCertificateCheck lpqOrder10Cert1417 = true := by
  decide +kernel

def lpqOrder10Cert1418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3828,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1418_valid : lpqSparseCertificateCheck lpqOrder10Cert1418 = true := by
  decide +kernel

def lpqOrder10Cert1419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3829,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1419_valid : lpqSparseCertificateCheck lpqOrder10Cert1419 = true := by
  decide +kernel

def lpqOrder10Cert1420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3830,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1420_valid : lpqSparseCertificateCheck lpqOrder10Cert1420 = true := by
  decide +kernel

def lpqOrder10Cert1421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3831,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1421_valid : lpqSparseCertificateCheck lpqOrder10Cert1421 = true := by
  decide +kernel

def lpqOrder10Cert1422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3833,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1422_valid : lpqSparseCertificateCheck lpqOrder10Cert1422 = true := by
  decide +kernel

def lpqOrder10Cert1423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3834,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1423_valid : lpqSparseCertificateCheck lpqOrder10Cert1423 = true := by
  decide +kernel

def lpqOrder10Cert1424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3835,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1424_valid : lpqSparseCertificateCheck lpqOrder10Cert1424 = true := by
  decide +kernel

def lpqOrder10Cert1425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3836,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1425_valid : lpqSparseCertificateCheck lpqOrder10Cert1425 = true := by
  decide +kernel

def lpqOrder10Cert1426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3837,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1426_valid : lpqSparseCertificateCheck lpqOrder10Cert1426 = true := by
  decide +kernel

def lpqOrder10Cert1427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3839,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1427_valid : lpqSparseCertificateCheck lpqOrder10Cert1427 = true := by
  decide +kernel

def lpqOrder10Cert1428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3840,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1428_valid : lpqSparseCertificateCheck lpqOrder10Cert1428 = true := by
  decide +kernel

def lpqOrder10Cert1429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3841,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1429_valid : lpqSparseCertificateCheck lpqOrder10Cert1429 = true := by
  decide +kernel

def lpqOrder10Cert1430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3842,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1430_valid : lpqSparseCertificateCheck lpqOrder10Cert1430 = true := by
  decide +kernel

def lpqOrder10Cert1431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3843,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1431_valid : lpqSparseCertificateCheck lpqOrder10Cert1431 = true := by
  decide +kernel

def lpqOrder10Cert1432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3853,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 9), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(282, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1432_valid : lpqSparseCertificateCheck lpqOrder10Cert1432 = true := by
  decide +kernel

def lpqOrder10Cert1433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3854,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1433_valid : lpqSparseCertificateCheck lpqOrder10Cert1433 = true := by
  decide +kernel

def lpqOrder10Cert1434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3855,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1434_valid : lpqSparseCertificateCheck lpqOrder10Cert1434 = true := by
  decide +kernel

def lpqOrder10Cert1435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3856,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1435_valid : lpqSparseCertificateCheck lpqOrder10Cert1435 = true := by
  decide +kernel

def lpqOrder10Cert1436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1436_valid : lpqSparseCertificateCheck lpqOrder10Cert1436 = true := by
  decide +kernel

def lpqOrder10Cert1437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1437_valid : lpqSparseCertificateCheck lpqOrder10Cert1437 = true := by
  decide +kernel

def lpqOrder10Cert1438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3859,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1438_valid : lpqSparseCertificateCheck lpqOrder10Cert1438 = true := by
  decide +kernel

def lpqOrder10Cert1439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3860,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1439_valid : lpqSparseCertificateCheck lpqOrder10Cert1439 = true := by
  decide +kernel

end Erdos23
