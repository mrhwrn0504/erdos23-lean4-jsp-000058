module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3650,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1320_valid : lpqSparseCertificateCheck lpqOrder10Cert1320 = true := by
  decide +kernel

def lpqOrder10Cert1321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3651,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1321_valid : lpqSparseCertificateCheck lpqOrder10Cert1321 = true := by
  decide +kernel

def lpqOrder10Cert1322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3652,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1322_valid : lpqSparseCertificateCheck lpqOrder10Cert1322 = true := by
  decide +kernel

def lpqOrder10Cert1323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3653,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1323_valid : lpqSparseCertificateCheck lpqOrder10Cert1323 = true := by
  decide +kernel

def lpqOrder10Cert1324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1324_valid : lpqSparseCertificateCheck lpqOrder10Cert1324 = true := by
  decide +kernel

def lpqOrder10Cert1325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3655,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1325_valid : lpqSparseCertificateCheck lpqOrder10Cert1325 = true := by
  decide +kernel

def lpqOrder10Cert1326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3656,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1326_valid : lpqSparseCertificateCheck lpqOrder10Cert1326 = true := by
  decide +kernel

def lpqOrder10Cert1327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3657,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1327_valid : lpqSparseCertificateCheck lpqOrder10Cert1327 = true := by
  decide +kernel

def lpqOrder10Cert1328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3664,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1328_valid : lpqSparseCertificateCheck lpqOrder10Cert1328 = true := by
  decide +kernel

def lpqOrder10Cert1329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1329_valid : lpqSparseCertificateCheck lpqOrder10Cert1329 = true := by
  decide +kernel

def lpqOrder10Cert1330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3666,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1330_valid : lpqSparseCertificateCheck lpqOrder10Cert1330 = true := by
  decide +kernel

def lpqOrder10Cert1331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3667,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1331_valid : lpqSparseCertificateCheck lpqOrder10Cert1331 = true := by
  decide +kernel

def lpqOrder10Cert1332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3668,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (478, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1332_valid : lpqSparseCertificateCheck lpqOrder10Cert1332 = true := by
  decide +kernel

def lpqOrder10Cert1333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3669,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1333_valid : lpqSparseCertificateCheck lpqOrder10Cert1333 = true := by
  decide +kernel

def lpqOrder10Cert1334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3670,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1334_valid : lpqSparseCertificateCheck lpqOrder10Cert1334 = true := by
  decide +kernel

def lpqOrder10Cert1335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3671,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1335_valid : lpqSparseCertificateCheck lpqOrder10Cert1335 = true := by
  decide +kernel

def lpqOrder10Cert1336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3677,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1336_valid : lpqSparseCertificateCheck lpqOrder10Cert1336 = true := by
  decide +kernel

def lpqOrder10Cert1337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3678,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1337_valid : lpqSparseCertificateCheck lpqOrder10Cert1337 = true := by
  decide +kernel

def lpqOrder10Cert1338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3679,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1338_valid : lpqSparseCertificateCheck lpqOrder10Cert1338 = true := by
  decide +kernel

def lpqOrder10Cert1339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3680,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1339_valid : lpqSparseCertificateCheck lpqOrder10Cert1339 = true := by
  decide +kernel

def lpqOrder10Cert1340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3681,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1340_valid : lpqSparseCertificateCheck lpqOrder10Cert1340 = true := by
  decide +kernel

def lpqOrder10Cert1341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3682,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1341_valid : lpqSparseCertificateCheck lpqOrder10Cert1341 = true := by
  decide +kernel

def lpqOrder10Cert1342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3685,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1342_valid : lpqSparseCertificateCheck lpqOrder10Cert1342 = true := by
  decide +kernel

def lpqOrder10Cert1343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3686,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1343_valid : lpqSparseCertificateCheck lpqOrder10Cert1343 = true := by
  decide +kernel

end Erdos23
