module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3687,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1344_valid : lpqSparseCertificateCheck lpqOrder10Cert1344 = true := by
  decide +kernel

def lpqOrder10Cert1345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3688,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1345_valid : lpqSparseCertificateCheck lpqOrder10Cert1345 = true := by
  decide +kernel

def lpqOrder10Cert1346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1346_valid : lpqSparseCertificateCheck lpqOrder10Cert1346 = true := by
  decide +kernel

def lpqOrder10Cert1347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3690,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1347_valid : lpqSparseCertificateCheck lpqOrder10Cert1347 = true := by
  decide +kernel

def lpqOrder10Cert1348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3691,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1348_valid : lpqSparseCertificateCheck lpqOrder10Cert1348 = true := by
  decide +kernel

def lpqOrder10Cert1349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3692,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1349_valid : lpqSparseCertificateCheck lpqOrder10Cert1349 = true := by
  decide +kernel

def lpqOrder10Cert1350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1350_valid : lpqSparseCertificateCheck lpqOrder10Cert1350 = true := by
  decide +kernel

def lpqOrder10Cert1351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3698,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1351_valid : lpqSparseCertificateCheck lpqOrder10Cert1351 = true := by
  decide +kernel

def lpqOrder10Cert1352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3699,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1352_valid : lpqSparseCertificateCheck lpqOrder10Cert1352 = true := by
  decide +kernel

def lpqOrder10Cert1353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3700,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1353_valid : lpqSparseCertificateCheck lpqOrder10Cert1353 = true := by
  decide +kernel

def lpqOrder10Cert1354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3701,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1354_valid : lpqSparseCertificateCheck lpqOrder10Cert1354 = true := by
  decide +kernel

def lpqOrder10Cert1355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3702,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1355_valid : lpqSparseCertificateCheck lpqOrder10Cert1355 = true := by
  decide +kernel

def lpqOrder10Cert1356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3703,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1356_valid : lpqSparseCertificateCheck lpqOrder10Cert1356 = true := by
  decide +kernel

def lpqOrder10Cert1357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3704,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1357_valid : lpqSparseCertificateCheck lpqOrder10Cert1357 = true := by
  decide +kernel

def lpqOrder10Cert1358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3705,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1358_valid : lpqSparseCertificateCheck lpqOrder10Cert1358 = true := by
  decide +kernel

def lpqOrder10Cert1359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3712,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1359_valid : lpqSparseCertificateCheck lpqOrder10Cert1359 = true := by
  decide +kernel

def lpqOrder10Cert1360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3713,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1360_valid : lpqSparseCertificateCheck lpqOrder10Cert1360 = true := by
  decide +kernel

def lpqOrder10Cert1361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3714,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1361_valid : lpqSparseCertificateCheck lpqOrder10Cert1361 = true := by
  decide +kernel

def lpqOrder10Cert1362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3715,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1362_valid : lpqSparseCertificateCheck lpqOrder10Cert1362 = true := by
  decide +kernel

def lpqOrder10Cert1363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3716,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1363_valid : lpqSparseCertificateCheck lpqOrder10Cert1363 = true := by
  decide +kernel

def lpqOrder10Cert1364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3717,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1364_valid : lpqSparseCertificateCheck lpqOrder10Cert1364 = true := by
  decide +kernel

def lpqOrder10Cert1365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3718,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1365_valid : lpqSparseCertificateCheck lpqOrder10Cert1365 = true := by
  decide +kernel

def lpqOrder10Cert1366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3719,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1366_valid : lpqSparseCertificateCheck lpqOrder10Cert1366 = true := by
  decide +kernel

def lpqOrder10Cert1367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3723,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1367_valid : lpqSparseCertificateCheck lpqOrder10Cert1367 = true := by
  decide +kernel

end Erdos23
