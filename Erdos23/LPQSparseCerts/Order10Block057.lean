module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1368_valid : lpqSparseCertificateCheck lpqOrder10Cert1368 = true := by
  decide +kernel

def lpqOrder10Cert1369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3725,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1369_valid : lpqSparseCertificateCheck lpqOrder10Cert1369 = true := by
  decide +kernel

def lpqOrder10Cert1370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3726,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1370_valid : lpqSparseCertificateCheck lpqOrder10Cert1370 = true := by
  decide +kernel

def lpqOrder10Cert1371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3727,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1371_valid : lpqSparseCertificateCheck lpqOrder10Cert1371 = true := by
  decide +kernel

def lpqOrder10Cert1372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3728,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1372_valid : lpqSparseCertificateCheck lpqOrder10Cert1372 = true := by
  decide +kernel

def lpqOrder10Cert1373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3729,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1373_valid : lpqSparseCertificateCheck lpqOrder10Cert1373 = true := by
  decide +kernel

def lpqOrder10Cert1374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3730,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1374_valid : lpqSparseCertificateCheck lpqOrder10Cert1374 = true := by
  decide +kernel

def lpqOrder10Cert1375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3731,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1375_valid : lpqSparseCertificateCheck lpqOrder10Cert1375 = true := by
  decide +kernel

def lpqOrder10Cert1376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3732,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1376_valid : lpqSparseCertificateCheck lpqOrder10Cert1376 = true := by
  decide +kernel

def lpqOrder10Cert1377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3738,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1377_valid : lpqSparseCertificateCheck lpqOrder10Cert1377 = true := by
  decide +kernel

def lpqOrder10Cert1378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3739,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1378_valid : lpqSparseCertificateCheck lpqOrder10Cert1378 = true := by
  decide +kernel

def lpqOrder10Cert1379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1379_valid : lpqSparseCertificateCheck lpqOrder10Cert1379 = true := by
  decide +kernel

def lpqOrder10Cert1380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3741,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(443, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1380_valid : lpqSparseCertificateCheck lpqOrder10Cert1380 = true := by
  decide +kernel

def lpqOrder10Cert1381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3742,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1381_valid : lpqSparseCertificateCheck lpqOrder10Cert1381 = true := by
  decide +kernel

def lpqOrder10Cert1382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3743,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1382_valid : lpqSparseCertificateCheck lpqOrder10Cert1382 = true := by
  decide +kernel

def lpqOrder10Cert1383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3744,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1383_valid : lpqSparseCertificateCheck lpqOrder10Cert1383 = true := by
  decide +kernel

def lpqOrder10Cert1384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3745,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1384_valid : lpqSparseCertificateCheck lpqOrder10Cert1384 = true := by
  decide +kernel

def lpqOrder10Cert1385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3746,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1385_valid : lpqSparseCertificateCheck lpqOrder10Cert1385 = true := by
  decide +kernel

def lpqOrder10Cert1386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3747,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1386_valid : lpqSparseCertificateCheck lpqOrder10Cert1386 = true := by
  decide +kernel

def lpqOrder10Cert1387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3748,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1387_valid : lpqSparseCertificateCheck lpqOrder10Cert1387 = true := by
  decide +kernel

def lpqOrder10Cert1388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3751,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1388_valid : lpqSparseCertificateCheck lpqOrder10Cert1388 = true := by
  decide +kernel

def lpqOrder10Cert1389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1389_valid : lpqSparseCertificateCheck lpqOrder10Cert1389 = true := by
  decide +kernel

def lpqOrder10Cert1390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3753,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1390_valid : lpqSparseCertificateCheck lpqOrder10Cert1390 = true := by
  decide +kernel

def lpqOrder10Cert1391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3754,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1391_valid : lpqSparseCertificateCheck lpqOrder10Cert1391 = true := by
  decide +kernel

end Erdos23
