module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0336 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 922,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0336_valid : lpqSparseCertificateCheck lpqK7Order9Cert0336 = true := by
  decide +kernel

def lpqK7Order9Cert0337 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 934,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4), (1, 2), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0337_valid : lpqSparseCertificateCheck lpqK7Order9Cert0337 = true := by
  decide +kernel

def lpqK7Order9Cert0338 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 935,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (7, 8)],
  demands := [(0, 3), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0338_valid : lpqSparseCertificateCheck lpqK7Order9Cert0338 = true := by
  decide +kernel

def lpqK7Order9Cert0339 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 936,
  edges := [(0, 6), (1, 5), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 5), (1, 3), (1, 6), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0339_valid : lpqSparseCertificateCheck lpqK7Order9Cert0339 = true := by
  decide +kernel

def lpqK7Order9Cert0340 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 937,
  edges := [(0, 6), (1, 5), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0340_valid : lpqSparseCertificateCheck lpqK7Order9Cert0340 = true := by
  decide +kernel

def lpqK7Order9Cert0341 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 942,
  edges := [(0, 6), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0341_valid : lpqSparseCertificateCheck lpqK7Order9Cert0341 = true := by
  decide +kernel

def lpqK7Order9Cert0342 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 945,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0342_valid : lpqSparseCertificateCheck lpqK7Order9Cert0342 = true := by
  decide +kernel

def lpqK7Order9Cert0343 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 947,
  edges := [(0, 3), (1, 2), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0343_valid : lpqSparseCertificateCheck lpqK7Order9Cert0343 = true := by
  decide +kernel

def lpqK7Order9Cert0344 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 948,
  edges := [(0, 3), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0344_valid : lpqSparseCertificateCheck lpqK7Order9Cert0344 = true := by
  decide +kernel

def lpqK7Order9Cert0345 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 950,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0345_valid : lpqSparseCertificateCheck lpqK7Order9Cert0345 = true := by
  decide +kernel

def lpqK7Order9Cert0346 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 953,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  demands := [(0, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0346_valid : lpqSparseCertificateCheck lpqK7Order9Cert0346 = true := by
  decide +kernel

def lpqK7Order9Cert0347 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 954,
  edges := [(0, 7), (1, 6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (6, 8)],
  demands := [(0, 3), (0, 6), (1, 7)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0347_valid : lpqSparseCertificateCheck lpqK7Order9Cert0347 = true := by
  decide +kernel

def lpqK7Order9Cert0348 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 955,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 7), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0348_valid : lpqSparseCertificateCheck lpqK7Order9Cert0348 = true := by
  decide +kernel

def lpqK7Order9Cert0349 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 956,
  edges := [(0, 3), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 1), (0, 4), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0349_valid : lpqSparseCertificateCheck lpqK7Order9Cert0349 = true := by
  decide +kernel

def lpqK7Order9Cert0350 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 957,
  edges := [(0, 5), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0350_valid : lpqSparseCertificateCheck lpqK7Order9Cert0350 = true := by
  decide +kernel

def lpqK7Order9Cert0351 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 965,
  edges := [(0, 5), (1, 4), (2, 3), (2, 7), (2, 8), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 4), (1, 3), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(254, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0351_valid : lpqSparseCertificateCheck lpqK7Order9Cert0351 = true := by
  decide +kernel

def lpqK7Order9Cert0352 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 966,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  demands := [(0, 1), (0, 2), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0352_valid : lpqSparseCertificateCheck lpqK7Order9Cert0352 = true := by
  decide +kernel

def lpqK7Order9Cert0353 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 967,
  edges := [(0, 4), (1, 7), (1, 8), (2, 6), (2, 8), (3, 6), (3, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 6), (0, 7), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0353_valid : lpqSparseCertificateCheck lpqK7Order9Cert0353 = true := by
  decide +kernel

def lpqK7Order9Cert0354 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 969,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0354_valid : lpqSparseCertificateCheck lpqK7Order9Cert0354 = true := by
  decide +kernel

def lpqK7Order9Cert0355 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 970,
  edges := [(0, 6), (1, 5), (2, 3), (2, 7), (2, 8), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0355_valid : lpqSparseCertificateCheck lpqK7Order9Cert0355 = true := by
  decide +kernel

def lpqK7Order9Cert0356 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 971,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0356_valid : lpqSparseCertificateCheck lpqK7Order9Cert0356 = true := by
  decide +kernel

def lpqK7Order9Cert0357 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 972,
  edges := [(0, 6), (1, 7), (1, 8), (2, 5), (2, 8), (3, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0357_valid : lpqSparseCertificateCheck lpqK7Order9Cert0357 = true := by
  decide +kernel

def lpqK7Order9Cert0358 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 973,
  edges := [(0, 5), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0358_valid : lpqSparseCertificateCheck lpqK7Order9Cert0358 = true := by
  decide +kernel

def lpqK7Order9Cert0359 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 978,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0359_valid : lpqSparseCertificateCheck lpqK7Order9Cert0359 = true := by
  decide +kernel

end Erdos23
