module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9793,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3336_valid : lpqSparseCertificateCheck lpqOrder10Cert3336 = true := by
  decide +kernel

def lpqOrder10Cert3337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9794,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3337_valid : lpqSparseCertificateCheck lpqOrder10Cert3337 = true := by
  decide +kernel

def lpqOrder10Cert3338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9795,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3338_valid : lpqSparseCertificateCheck lpqOrder10Cert3338 = true := by
  decide +kernel

def lpqOrder10Cert3339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9796,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3339_valid : lpqSparseCertificateCheck lpqOrder10Cert3339 = true := by
  decide +kernel

def lpqOrder10Cert3340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9798,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3340_valid : lpqSparseCertificateCheck lpqOrder10Cert3340 = true := by
  decide +kernel

def lpqOrder10Cert3341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9799,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3341_valid : lpqSparseCertificateCheck lpqOrder10Cert3341 = true := by
  decide +kernel

def lpqOrder10Cert3342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9800,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3342_valid : lpqSparseCertificateCheck lpqOrder10Cert3342 = true := by
  decide +kernel

def lpqOrder10Cert3343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9801,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3343_valid : lpqSparseCertificateCheck lpqOrder10Cert3343 = true := by
  decide +kernel

def lpqOrder10Cert3344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9802,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3344_valid : lpqSparseCertificateCheck lpqOrder10Cert3344 = true := by
  decide +kernel

def lpqOrder10Cert3345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9803,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3345_valid : lpqSparseCertificateCheck lpqOrder10Cert3345 = true := by
  decide +kernel

def lpqOrder10Cert3346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9804,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3346_valid : lpqSparseCertificateCheck lpqOrder10Cert3346 = true := by
  decide +kernel

def lpqOrder10Cert3347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9810,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3347_valid : lpqSparseCertificateCheck lpqOrder10Cert3347 = true := by
  decide +kernel

def lpqOrder10Cert3348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9811,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3348_valid : lpqSparseCertificateCheck lpqOrder10Cert3348 = true := by
  decide +kernel

def lpqOrder10Cert3349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9814,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3349_valid : lpqSparseCertificateCheck lpqOrder10Cert3349 = true := by
  decide +kernel

def lpqOrder10Cert3350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9815,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3350_valid : lpqSparseCertificateCheck lpqOrder10Cert3350 = true := by
  decide +kernel

def lpqOrder10Cert3351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9818,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3351_valid : lpqSparseCertificateCheck lpqOrder10Cert3351 = true := by
  decide +kernel

def lpqOrder10Cert3352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9828,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3352_valid : lpqSparseCertificateCheck lpqOrder10Cert3352 = true := by
  decide +kernel

def lpqOrder10Cert3353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9829,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3353_valid : lpqSparseCertificateCheck lpqOrder10Cert3353 = true := by
  decide +kernel

def lpqOrder10Cert3354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9830,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3354_valid : lpqSparseCertificateCheck lpqOrder10Cert3354 = true := by
  decide +kernel

def lpqOrder10Cert3355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9831,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3355_valid : lpqSparseCertificateCheck lpqOrder10Cert3355 = true := by
  decide +kernel

def lpqOrder10Cert3356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9836,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3356_valid : lpqSparseCertificateCheck lpqOrder10Cert3356 = true := by
  decide +kernel

def lpqOrder10Cert3357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9837,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3357_valid : lpqSparseCertificateCheck lpqOrder10Cert3357 = true := by
  decide +kernel

def lpqOrder10Cert3358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9895,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3358_valid : lpqSparseCertificateCheck lpqOrder10Cert3358 = true := by
  decide +kernel

def lpqOrder10Cert3359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9896,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3359_valid : lpqSparseCertificateCheck lpqOrder10Cert3359 = true := by
  decide +kernel

end Erdos23
