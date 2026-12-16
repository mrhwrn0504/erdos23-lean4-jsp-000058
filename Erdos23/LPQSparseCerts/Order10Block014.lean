module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 906,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0336_valid : lpqSparseCertificateCheck lpqOrder10Cert0336 = true := by
  decide +kernel

def lpqOrder10Cert0337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 907,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0337_valid : lpqSparseCertificateCheck lpqOrder10Cert0337 = true := by
  decide +kernel

def lpqOrder10Cert0338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 911,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (6, 9)],
  demands := [(4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0338_valid : lpqSparseCertificateCheck lpqOrder10Cert0338 = true := by
  decide +kernel

def lpqOrder10Cert0339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 912,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  demands := [(4, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0339_valid : lpqSparseCertificateCheck lpqOrder10Cert0339 = true := by
  decide +kernel

def lpqOrder10Cert0340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 913,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(3, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0340_valid : lpqSparseCertificateCheck lpqOrder10Cert0340 = true := by
  decide +kernel

def lpqOrder10Cert0341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 914,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0341_valid : lpqSparseCertificateCheck lpqOrder10Cert0341 = true := by
  decide +kernel

def lpqOrder10Cert0342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 916,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0342_valid : lpqSparseCertificateCheck lpqOrder10Cert0342 = true := by
  decide +kernel

def lpqOrder10Cert0343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 917,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0343_valid : lpqSparseCertificateCheck lpqOrder10Cert0343 = true := by
  decide +kernel

def lpqOrder10Cert0344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 918,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0344_valid : lpqSparseCertificateCheck lpqOrder10Cert0344 = true := by
  decide +kernel

def lpqOrder10Cert0345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 919,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (6, 9)],
  demands := [(3, 6), (4, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0345_valid : lpqSparseCertificateCheck lpqOrder10Cert0345 = true := by
  decide +kernel

def lpqOrder10Cert0346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 920,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 6), (3, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0346_valid : lpqSparseCertificateCheck lpqOrder10Cert0346 = true := by
  decide +kernel

def lpqOrder10Cert0347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 921,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)],
  demands := [(3, 6), (4, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0347_valid : lpqSparseCertificateCheck lpqOrder10Cert0347 = true := by
  decide +kernel

def lpqOrder10Cert0348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 922,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0348_valid : lpqSparseCertificateCheck lpqOrder10Cert0348 = true := by
  decide +kernel

def lpqOrder10Cert0349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 923,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0349_valid : lpqSparseCertificateCheck lpqOrder10Cert0349 = true := by
  decide +kernel

def lpqOrder10Cert0350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 924,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0350_valid : lpqSparseCertificateCheck lpqOrder10Cert0350 = true := by
  decide +kernel

def lpqOrder10Cert0351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 925,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)],
  demands := [(4, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0351_valid : lpqSparseCertificateCheck lpqOrder10Cert0351 = true := by
  decide +kernel

def lpqOrder10Cert0352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 926,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0352_valid : lpqSparseCertificateCheck lpqOrder10Cert0352 = true := by
  decide +kernel

def lpqOrder10Cert0353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 927,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0353_valid : lpqSparseCertificateCheck lpqOrder10Cert0353 = true := by
  decide +kernel

def lpqOrder10Cert0354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 928,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0354_valid : lpqSparseCertificateCheck lpqOrder10Cert0354 = true := by
  decide +kernel

def lpqOrder10Cert0355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 929,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0355_valid : lpqSparseCertificateCheck lpqOrder10Cert0355 = true := by
  decide +kernel

def lpqOrder10Cert0356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 931,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0356_valid : lpqSparseCertificateCheck lpqOrder10Cert0356 = true := by
  decide +kernel

def lpqOrder10Cert0357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 932,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0357_valid : lpqSparseCertificateCheck lpqOrder10Cert0357 = true := by
  decide +kernel

def lpqOrder10Cert0358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 933,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 7), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0358_valid : lpqSparseCertificateCheck lpqOrder10Cert0358 = true := by
  decide +kernel

def lpqOrder10Cert0359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 934,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0359_valid : lpqSparseCertificateCheck lpqOrder10Cert0359 = true := by
  decide +kernel

end Erdos23
