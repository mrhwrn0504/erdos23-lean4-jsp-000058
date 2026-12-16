module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9897,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3360_valid : lpqSparseCertificateCheck lpqOrder10Cert3360 = true := by
  decide +kernel

def lpqOrder10Cert3361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9898,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3361_valid : lpqSparseCertificateCheck lpqOrder10Cert3361 = true := by
  decide +kernel

def lpqOrder10Cert3362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9899,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3362_valid : lpqSparseCertificateCheck lpqOrder10Cert3362 = true := by
  decide +kernel

def lpqOrder10Cert3363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9903,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3363_valid : lpqSparseCertificateCheck lpqOrder10Cert3363 = true := by
  decide +kernel

def lpqOrder10Cert3364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9904,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3364_valid : lpqSparseCertificateCheck lpqOrder10Cert3364 = true := by
  decide +kernel

def lpqOrder10Cert3365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9917,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3365_valid : lpqSparseCertificateCheck lpqOrder10Cert3365 = true := by
  decide +kernel

def lpqOrder10Cert3366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9918,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3366_valid : lpqSparseCertificateCheck lpqOrder10Cert3366 = true := by
  decide +kernel

def lpqOrder10Cert3367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9919,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3367_valid : lpqSparseCertificateCheck lpqOrder10Cert3367 = true := by
  decide +kernel

def lpqOrder10Cert3368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9920,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3368_valid : lpqSparseCertificateCheck lpqOrder10Cert3368 = true := by
  decide +kernel

def lpqOrder10Cert3369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9924,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3369_valid : lpqSparseCertificateCheck lpqOrder10Cert3369 = true := by
  decide +kernel

def lpqOrder10Cert3370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9925,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3370_valid : lpqSparseCertificateCheck lpqOrder10Cert3370 = true := by
  decide +kernel

def lpqOrder10Cert3371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9926,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3371_valid : lpqSparseCertificateCheck lpqOrder10Cert3371 = true := by
  decide +kernel

def lpqOrder10Cert3372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9927,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3372_valid : lpqSparseCertificateCheck lpqOrder10Cert3372 = true := by
  decide +kernel

def lpqOrder10Cert3373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9948,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3373_valid : lpqSparseCertificateCheck lpqOrder10Cert3373 = true := by
  decide +kernel

def lpqOrder10Cert3374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9949,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3374_valid : lpqSparseCertificateCheck lpqOrder10Cert3374 = true := by
  decide +kernel

def lpqOrder10Cert3375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9950,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3375_valid : lpqSparseCertificateCheck lpqOrder10Cert3375 = true := by
  decide +kernel

def lpqOrder10Cert3376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9951,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3376_valid : lpqSparseCertificateCheck lpqOrder10Cert3376 = true := by
  decide +kernel

def lpqOrder10Cert3377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9952,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3377_valid : lpqSparseCertificateCheck lpqOrder10Cert3377 = true := by
  decide +kernel

def lpqOrder10Cert3378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9953,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3378_valid : lpqSparseCertificateCheck lpqOrder10Cert3378 = true := by
  decide +kernel

def lpqOrder10Cert3379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9954,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3379_valid : lpqSparseCertificateCheck lpqOrder10Cert3379 = true := by
  decide +kernel

def lpqOrder10Cert3380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9955,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3380_valid : lpqSparseCertificateCheck lpqOrder10Cert3380 = true := by
  decide +kernel

def lpqOrder10Cert3381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9956,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3381_valid : lpqSparseCertificateCheck lpqOrder10Cert3381 = true := by
  decide +kernel

def lpqOrder10Cert3382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9957,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3382_valid : lpqSparseCertificateCheck lpqOrder10Cert3382 = true := by
  decide +kernel

def lpqOrder10Cert3383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9969,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3383_valid : lpqSparseCertificateCheck lpqOrder10Cert3383 = true := by
  decide +kernel

end Erdos23
