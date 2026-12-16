module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10096,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3456_valid : lpqSparseCertificateCheck lpqOrder10Cert3456 = true := by
  decide +kernel

def lpqOrder10Cert3457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10097,
  edges := [(0, 4), (0, 5), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (3, 9), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3457_valid : lpqSparseCertificateCheck lpqOrder10Cert3457 = true := by
  decide +kernel

def lpqOrder10Cert3458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10098,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3458_valid : lpqSparseCertificateCheck lpqOrder10Cert3458 = true := by
  decide +kernel

def lpqOrder10Cert3459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10099,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(38, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3459_valid : lpqSparseCertificateCheck lpqOrder10Cert3459 = true := by
  decide +kernel

def lpqOrder10Cert3460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10100,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3460_valid : lpqSparseCertificateCheck lpqOrder10Cert3460 = true := by
  decide +kernel

def lpqOrder10Cert3461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10101,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3461_valid : lpqSparseCertificateCheck lpqOrder10Cert3461 = true := by
  decide +kernel

def lpqOrder10Cert3462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10106,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 3), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3462_valid : lpqSparseCertificateCheck lpqOrder10Cert3462 = true := by
  decide +kernel

def lpqOrder10Cert3463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10107,
  edges := [(0, 4), (0, 5), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 3), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3463_valid : lpqSparseCertificateCheck lpqOrder10Cert3463 = true := by
  decide +kernel

def lpqOrder10Cert3464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10108,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3464_valid : lpqSparseCertificateCheck lpqOrder10Cert3464 = true := by
  decide +kernel

def lpqOrder10Cert3465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10109,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3465_valid : lpqSparseCertificateCheck lpqOrder10Cert3465 = true := by
  decide +kernel

def lpqOrder10Cert3466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10110,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3466_valid : lpqSparseCertificateCheck lpqOrder10Cert3466 = true := by
  decide +kernel

def lpqOrder10Cert3467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10111,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3467_valid : lpqSparseCertificateCheck lpqOrder10Cert3467 = true := by
  decide +kernel

def lpqOrder10Cert3468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10112,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3468_valid : lpqSparseCertificateCheck lpqOrder10Cert3468 = true := by
  decide +kernel

def lpqOrder10Cert3469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10113,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3469_valid : lpqSparseCertificateCheck lpqOrder10Cert3469 = true := by
  decide +kernel

def lpqOrder10Cert3470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10117,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3470_valid : lpqSparseCertificateCheck lpqOrder10Cert3470 = true := by
  decide +kernel

def lpqOrder10Cert3471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10118,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3471_valid : lpqSparseCertificateCheck lpqOrder10Cert3471 = true := by
  decide +kernel

def lpqOrder10Cert3472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10119,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3472_valid : lpqSparseCertificateCheck lpqOrder10Cert3472 = true := by
  decide +kernel

def lpqOrder10Cert3473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10120,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3473_valid : lpqSparseCertificateCheck lpqOrder10Cert3473 = true := by
  decide +kernel

def lpqOrder10Cert3474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10121,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3474_valid : lpqSparseCertificateCheck lpqOrder10Cert3474 = true := by
  decide +kernel

def lpqOrder10Cert3475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10122,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3475_valid : lpqSparseCertificateCheck lpqOrder10Cert3475 = true := by
  decide +kernel

def lpqOrder10Cert3476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10123,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3476_valid : lpqSparseCertificateCheck lpqOrder10Cert3476 = true := by
  decide +kernel

def lpqOrder10Cert3477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10124,
  edges := [(0, 5), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3477_valid : lpqSparseCertificateCheck lpqOrder10Cert3477 = true := by
  decide +kernel

def lpqOrder10Cert3478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10125,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3478_valid : lpqSparseCertificateCheck lpqOrder10Cert3478 = true := by
  decide +kernel

def lpqOrder10Cert3479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10126,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3479_valid : lpqSparseCertificateCheck lpqOrder10Cert3479 = true := by
  decide +kernel

end Erdos23
