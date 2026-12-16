module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0096 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 318,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0096_valid : lpqSparseCertificateCheck lpqK7Order9Cert0096 = true := by
  decide +kernel

def lpqK7Order9Cert0097 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 319,
  edges := [(0, 6), (1, 5), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0097_valid : lpqSparseCertificateCheck lpqK7Order9Cert0097 = true := by
  decide +kernel

def lpqK7Order9Cert0098 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 320,
  edges := [(0, 5), (1, 3), (2, 4), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0098_valid : lpqSparseCertificateCheck lpqK7Order9Cert0098 = true := by
  decide +kernel

def lpqK7Order9Cert0099 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 321,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0099_valid : lpqSparseCertificateCheck lpqK7Order9Cert0099 = true := by
  decide +kernel

def lpqK7Order9Cert0100 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 322,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0100_valid : lpqSparseCertificateCheck lpqK7Order9Cert0100 = true := by
  decide +kernel

def lpqK7Order9Cert0101 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 325,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0101_valid : lpqSparseCertificateCheck lpqK7Order9Cert0101 = true := by
  decide +kernel

def lpqK7Order9Cert0102 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 326,
  edges := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0102_valid : lpqSparseCertificateCheck lpqK7Order9Cert0102 = true := by
  decide +kernel

def lpqK7Order9Cert0103 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 327,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6)],
  demands := [(0, 2), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0103_valid : lpqSparseCertificateCheck lpqK7Order9Cert0103 = true := by
  decide +kernel

def lpqK7Order9Cert0104 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 328,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 3), (4, 5)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(235, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0104_valid : lpqSparseCertificateCheck lpqK7Order9Cert0104 = true := by
  decide +kernel

def lpqK7Order9Cert0105 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 329,
  edges := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0105_valid : lpqSparseCertificateCheck lpqK7Order9Cert0105 = true := by
  decide +kernel

def lpqK7Order9Cert0106 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 331,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4)],
  demands := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0106_valid : lpqSparseCertificateCheck lpqK7Order9Cert0106 = true := by
  decide +kernel

def lpqK7Order9Cert0107 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 332,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0107_valid : lpqSparseCertificateCheck lpqK7Order9Cert0107 = true := by
  decide +kernel

def lpqK7Order9Cert0108 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 333,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0108_valid : lpqSparseCertificateCheck lpqK7Order9Cert0108 = true := by
  decide +kernel

def lpqK7Order9Cert0109 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 334,
  edges := [(0, 5), (1, 2), (1, 4), (2, 3), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0109_valid : lpqSparseCertificateCheck lpqK7Order9Cert0109 = true := by
  decide +kernel

def lpqK7Order9Cert0110 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 335,
  edges := [(0, 2), (1, 2), (1, 3), (1, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0110_valid : lpqSparseCertificateCheck lpqK7Order9Cert0110 = true := by
  decide +kernel

def lpqK7Order9Cert0111 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 336,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0111_valid : lpqSparseCertificateCheck lpqK7Order9Cert0111 = true := by
  decide +kernel

def lpqK7Order9Cert0112 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 337,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0112_valid : lpqSparseCertificateCheck lpqK7Order9Cert0112 = true := by
  decide +kernel

def lpqK7Order9Cert0113 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 338,
  edges := [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0113_valid : lpqSparseCertificateCheck lpqK7Order9Cert0113 = true := by
  decide +kernel

def lpqK7Order9Cert0114 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 342,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [(0, 3), (0, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0114_valid : lpqSparseCertificateCheck lpqK7Order9Cert0114 = true := by
  decide +kernel

def lpqK7Order9Cert0115 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 347,
  edges := [(0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0115_valid : lpqSparseCertificateCheck lpqK7Order9Cert0115 = true := by
  decide +kernel

def lpqK7Order9Cert0116 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 348,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0116_valid : lpqSparseCertificateCheck lpqK7Order9Cert0116 = true := by
  decide +kernel

def lpqK7Order9Cert0117 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 355,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 2), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0117_valid : lpqSparseCertificateCheck lpqK7Order9Cert0117 = true := by
  decide +kernel

def lpqK7Order9Cert0118 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 358,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0118_valid : lpqSparseCertificateCheck lpqK7Order9Cert0118 = true := by
  decide +kernel

def lpqK7Order9Cert0119 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 362,
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0119_valid : lpqSparseCertificateCheck lpqK7Order9Cert0119 = true := by
  decide +kernel

end Erdos23
