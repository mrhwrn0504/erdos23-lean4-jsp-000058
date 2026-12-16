module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0120 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 367,
  edges := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  demands := [(2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(31, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0120_valid : lpqSparseCertificateCheck lpqK7Order9Cert0120 = true := by
  decide +kernel

def lpqK7Order9Cert0121 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 368,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0121_valid : lpqSparseCertificateCheck lpqK7Order9Cert0121 = true := by
  decide +kernel

def lpqK7Order9Cert0122 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 369,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0122_valid : lpqSparseCertificateCheck lpqK7Order9Cert0122 = true := by
  decide +kernel

def lpqK7Order9Cert0123 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 371,
  edges := [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0123_valid : lpqSparseCertificateCheck lpqK7Order9Cert0123 = true := by
  decide +kernel

def lpqK7Order9Cert0124 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 376,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ))), (255, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0124_valid : lpqSparseCertificateCheck lpqK7Order9Cert0124 = true := by
  decide +kernel

def lpqK7Order9Cert0125 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 377,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8)],
  demands := [(0, 2), (0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(202, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0125_valid : lpqSparseCertificateCheck lpqK7Order9Cert0125 = true := by
  decide +kernel

def lpqK7Order9Cert0126 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 378,
  edges := [(0, 3), (1, 2), (1, 7), (1, 8), (2, 4), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0126_valid : lpqSparseCertificateCheck lpqK7Order9Cert0126 = true := by
  decide +kernel

def lpqK7Order9Cert0127 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 379,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0127_valid : lpqSparseCertificateCheck lpqK7Order9Cert0127 = true := by
  decide +kernel

def lpqK7Order9Cert0128 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 380,
  edges := [(0, 5), (0, 6), (1, 4), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (6, 7), (6, 8)],
  demands := [(2, 7), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0128_valid : lpqSparseCertificateCheck lpqK7Order9Cert0128 = true := by
  decide +kernel

def lpqK7Order9Cert0129 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 381,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0129_valid : lpqSparseCertificateCheck lpqK7Order9Cert0129 = true := by
  decide +kernel

def lpqK7Order9Cert0130 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 382,
  edges := [(0, 4), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0130_valid : lpqSparseCertificateCheck lpqK7Order9Cert0130 = true := by
  decide +kernel

def lpqK7Order9Cert0131 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 386,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0131_valid : lpqSparseCertificateCheck lpqK7Order9Cert0131 = true := by
  decide +kernel

def lpqK7Order9Cert0132 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 387,
  edges := [(0, 3), (0, 4), (1, 2), (1, 7), (1, 8), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0132_valid : lpqSparseCertificateCheck lpqK7Order9Cert0132 = true := by
  decide +kernel

def lpqK7Order9Cert0133 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 388,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0133_valid : lpqSparseCertificateCheck lpqK7Order9Cert0133 = true := by
  decide +kernel

def lpqK7Order9Cert0134 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 394,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0134_valid : lpqSparseCertificateCheck lpqK7Order9Cert0134 = true := by
  decide +kernel

def lpqK7Order9Cert0135 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 395,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2), (0, 5), (1, 2), (1, 4), (2, 3)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (4 : ℚ))), (2, ((25 : ℚ) / (4 : ℚ))), (58, ((25 : ℚ) / (4 : ℚ))), (85, ((25 : ℚ) / (4 : ℚ))), (115, ((25 : ℚ) / (4 : ℚ))), (255, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((225 : ℚ) / (4 : ℚ))
}
theorem lpqK7Order9Cert0135_valid : lpqSparseCertificateCheck lpqK7Order9Cert0135 = true := by
  decide +kernel

def lpqK7Order9Cert0136 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 396,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 3)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (3, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0136_valid : lpqSparseCertificateCheck lpqK7Order9Cert0136 = true := by
  decide +kernel

def lpqK7Order9Cert0137 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 397,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0137_valid : lpqSparseCertificateCheck lpqK7Order9Cert0137 = true := by
  decide +kernel

def lpqK7Order9Cert0138 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 398,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0138_valid : lpqSparseCertificateCheck lpqK7Order9Cert0138 = true := by
  decide +kernel

def lpqK7Order9Cert0139 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 399,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0139_valid : lpqSparseCertificateCheck lpqK7Order9Cert0139 = true := by
  decide +kernel

def lpqK7Order9Cert0140 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 400,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0140_valid : lpqSparseCertificateCheck lpqK7Order9Cert0140 = true := by
  decide +kernel

def lpqK7Order9Cert0141 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 406,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0141_valid : lpqSparseCertificateCheck lpqK7Order9Cert0141 = true := by
  decide +kernel

def lpqK7Order9Cert0142 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 407,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0142_valid : lpqSparseCertificateCheck lpqK7Order9Cert0142 = true := by
  decide +kernel

def lpqK7Order9Cert0143 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 408,
  edges := [(0, 8), (1, 7), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 4), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0143_valid : lpqSparseCertificateCheck lpqK7Order9Cert0143 = true := by
  decide +kernel

end Erdos23
