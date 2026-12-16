module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10011,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3408_valid : lpqSparseCertificateCheck lpqOrder10Cert3408 = true := by
  decide +kernel

def lpqOrder10Cert3409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10012,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3409_valid : lpqSparseCertificateCheck lpqOrder10Cert3409 = true := by
  decide +kernel

def lpqOrder10Cert3410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10013,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3410_valid : lpqSparseCertificateCheck lpqOrder10Cert3410 = true := by
  decide +kernel

def lpqOrder10Cert3411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10017,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3411_valid : lpqSparseCertificateCheck lpqOrder10Cert3411 = true := by
  decide +kernel

def lpqOrder10Cert3412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10018,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(0, 3), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3412_valid : lpqSparseCertificateCheck lpqOrder10Cert3412 = true := by
  decide +kernel

def lpqOrder10Cert3413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10019,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3413_valid : lpqSparseCertificateCheck lpqOrder10Cert3413 = true := by
  decide +kernel

def lpqOrder10Cert3414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10020,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3414_valid : lpqSparseCertificateCheck lpqOrder10Cert3414 = true := by
  decide +kernel

def lpqOrder10Cert3415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10021,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (2, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3415_valid : lpqSparseCertificateCheck lpqOrder10Cert3415 = true := by
  decide +kernel

def lpqOrder10Cert3416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10022,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3416_valid : lpqSparseCertificateCheck lpqOrder10Cert3416 = true := by
  decide +kernel

def lpqOrder10Cert3417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10023,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3417_valid : lpqSparseCertificateCheck lpqOrder10Cert3417 = true := by
  decide +kernel

def lpqOrder10Cert3418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10031,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3418_valid : lpqSparseCertificateCheck lpqOrder10Cert3418 = true := by
  decide +kernel

def lpqOrder10Cert3419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10032,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3419_valid : lpqSparseCertificateCheck lpqOrder10Cert3419 = true := by
  decide +kernel

def lpqOrder10Cert3420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10033,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3420_valid : lpqSparseCertificateCheck lpqOrder10Cert3420 = true := by
  decide +kernel

def lpqOrder10Cert3421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10034,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3421_valid : lpqSparseCertificateCheck lpqOrder10Cert3421 = true := by
  decide +kernel

def lpqOrder10Cert3422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10036,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3422_valid : lpqSparseCertificateCheck lpqOrder10Cert3422 = true := by
  decide +kernel

def lpqOrder10Cert3423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10037,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3423_valid : lpqSparseCertificateCheck lpqOrder10Cert3423 = true := by
  decide +kernel

def lpqOrder10Cert3424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10038,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3424_valid : lpqSparseCertificateCheck lpqOrder10Cert3424 = true := by
  decide +kernel

def lpqOrder10Cert3425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10040,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3425_valid : lpqSparseCertificateCheck lpqOrder10Cert3425 = true := by
  decide +kernel

def lpqOrder10Cert3426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10041,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3426_valid : lpqSparseCertificateCheck lpqOrder10Cert3426 = true := by
  decide +kernel

def lpqOrder10Cert3427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10042,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3427_valid : lpqSparseCertificateCheck lpqOrder10Cert3427 = true := by
  decide +kernel

def lpqOrder10Cert3428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10043,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3428_valid : lpqSparseCertificateCheck lpqOrder10Cert3428 = true := by
  decide +kernel

def lpqOrder10Cert3429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10045,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(294, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3429_valid : lpqSparseCertificateCheck lpqOrder10Cert3429 = true := by
  decide +kernel

def lpqOrder10Cert3430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10046,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3430_valid : lpqSparseCertificateCheck lpqOrder10Cert3430 = true := by
  decide +kernel

def lpqOrder10Cert3431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10047,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3431_valid : lpqSparseCertificateCheck lpqOrder10Cert3431 = true := by
  decide +kernel

end Erdos23
