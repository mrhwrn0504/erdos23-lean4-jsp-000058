module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0120 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 284,
  edges := [(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 4), (0, 5), (1, 3), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(92, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0120_valid : lpqSparseCertificateCheck lpqK8Cert0120 = true := by
  decide +kernel

def lpqK8Cert0121 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 285,
  edges := [(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 7), (1, 5), (1, 6), (2, 3)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(116, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0121_valid : lpqSparseCertificateCheck lpqK8Cert0121 = true := by
  decide +kernel

def lpqK8Cert0122 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 286,
  edges := [(0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0122_valid : lpqSparseCertificateCheck lpqK8Cert0122 = true := by
  decide +kernel

def lpqK8Cert0123 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 291,
  edges := [(0, 4), (1, 4), (1, 6), (2, 5), (2, 7), (3, 5), (3, 7), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0123_valid : lpqSparseCertificateCheck lpqK8Cert0123 = true := by
  decide +kernel

def lpqK8Cert0124 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 292,
  edges := [(0, 5), (1, 2), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0124_valid : lpqSparseCertificateCheck lpqK8Cert0124 = true := by
  decide +kernel

def lpqK8Cert0125 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 293,
  edges := [(0, 1), (1, 2), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(124, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0125_valid : lpqSparseCertificateCheck lpqK8Cert0125 = true := by
  decide +kernel

def lpqK8Cert0126 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 299,
  edges := [(0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0126_valid : lpqSparseCertificateCheck lpqK8Cert0126 = true := by
  decide +kernel

def lpqK8Cert0127 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 300,
  edges := [(0, 6), (1, 2), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0127_valid : lpqSparseCertificateCheck lpqK8Cert0127 = true := by
  decide +kernel

def lpqK8Cert0128 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 306,
  edges := [(0, 2), (1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0128_valid : lpqSparseCertificateCheck lpqK8Cert0128 = true := by
  decide +kernel

def lpqK8Cert0129 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 314,
  edges := [(0, 3), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0129_valid : lpqSparseCertificateCheck lpqK8Cert0129 = true := by
  decide +kernel

def lpqK8Cert0130 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 315,
  edges := [(0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0130_valid : lpqSparseCertificateCheck lpqK8Cert0130 = true := by
  decide +kernel

def lpqK8Cert0131 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 316,
  edges := [(0, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 3), (0, 4), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(125, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0131_valid : lpqSparseCertificateCheck lpqK8Cert0131 = true := by
  decide +kernel

def lpqK8Cert0132 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 317,
  edges := [(0, 2), (1, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(125, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0132_valid : lpqSparseCertificateCheck lpqK8Cert0132 = true := by
  decide +kernel

def lpqK8Cert0133 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 321,
  edges := [(0, 1), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 4), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(126, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0133_valid : lpqSparseCertificateCheck lpqK8Cert0133 = true := by
  decide +kernel

def lpqK8Cert0134 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 323,
  edges := [(0, 1), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0134_valid : lpqSparseCertificateCheck lpqK8Cert0134 = true := by
  decide +kernel

def lpqK8Cert0135 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 324,
  edges := [(0, 4), (1, 2), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0135_valid : lpqSparseCertificateCheck lpqK8Cert0135 = true := by
  decide +kernel

def lpqK8Cert0136 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 325,
  edges := [(0, 5), (1, 2), (1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0136_valid : lpqSparseCertificateCheck lpqK8Cert0136 = true := by
  decide +kernel

def lpqK8Cert0137 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 326,
  edges := [(0, 1), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 6), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(126, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0137_valid : lpqSparseCertificateCheck lpqK8Cert0137 = true := by
  decide +kernel

def lpqK8Cert0138 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 331,
  edges := [(0, 1), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0138_valid : lpqSparseCertificateCheck lpqK8Cert0138 = true := by
  decide +kernel

def lpqK8Cert0139 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 332,
  edges := [(0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0139_valid : lpqSparseCertificateCheck lpqK8Cert0139 = true := by
  decide +kernel

def lpqK8Cert0140 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 334,
  edges := [(0, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0140_valid : lpqSparseCertificateCheck lpqK8Cert0140 = true := by
  decide +kernel

def lpqK8Cert0141 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 335,
  edges := [(0, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0141_valid : lpqSparseCertificateCheck lpqK8Cert0141 = true := by
  decide +kernel

def lpqK8Cert0142 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 339,
  edges := [(0, 6), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0142_valid : lpqSparseCertificateCheck lpqK8Cert0142 = true := by
  decide +kernel

def lpqK8Cert0143 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 340,
  edges := [(0, 7), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0143_valid : lpqSparseCertificateCheck lpqK8Cert0143 = true := by
  decide +kernel

end Erdos23
