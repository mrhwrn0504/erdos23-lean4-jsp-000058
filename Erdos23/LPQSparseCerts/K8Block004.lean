module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0096 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 227,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0096_valid : lpqSparseCertificateCheck lpqK8Cert0096 = true := by
  decide +kernel

def lpqK8Cert0097 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 228,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0097_valid : lpqSparseCertificateCheck lpqK8Cert0097 = true := by
  decide +kernel

def lpqK8Cert0098 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 229,
  edges := [(0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0098_valid : lpqSparseCertificateCheck lpqK8Cert0098 = true := by
  decide +kernel

def lpqK8Cert0099 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 230,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0099_valid : lpqSparseCertificateCheck lpqK8Cert0099 = true := by
  decide +kernel

def lpqK8Cert0100 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 234,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (119, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0100_valid : lpqSparseCertificateCheck lpqK8Cert0100 = true := by
  decide +kernel

def lpqK8Cert0101 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 236,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0101_valid : lpqSparseCertificateCheck lpqK8Cert0101 = true := by
  decide +kernel

def lpqK8Cert0102 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 238,
  edges := [(0, 3), (1, 4), (2, 7), (3, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 7), (1, 5), (2, 3), (3, 4)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(75, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0102_valid : lpqSparseCertificateCheck lpqK8Cert0102 = true := by
  decide +kernel

def lpqK8Cert0103 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 239,
  edges := [(0, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0103_valid : lpqSparseCertificateCheck lpqK8Cert0103 = true := by
  decide +kernel

def lpqK8Cert0104 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 245,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0104_valid : lpqSparseCertificateCheck lpqK8Cert0104 = true := by
  decide +kernel

def lpqK8Cert0105 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 246,
  edges := [(0, 4), (1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0105_valid : lpqSparseCertificateCheck lpqK8Cert0105 = true := by
  decide +kernel

def lpqK8Cert0106 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 247,
  edges := [(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 2), (0, 5), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(123, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0106_valid : lpqSparseCertificateCheck lpqK8Cert0106 = true := by
  decide +kernel

def lpqK8Cert0107 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 248,
  edges := [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ))), (91, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0107_valid : lpqSparseCertificateCheck lpqK8Cert0107 = true := by
  decide +kernel

def lpqK8Cert0108 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 254,
  edges := [(0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7)],
  demands := [(0, 7), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0108_valid : lpqSparseCertificateCheck lpqK8Cert0108 = true := by
  decide +kernel

def lpqK8Cert0109 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 256,
  edges := [(0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0109_valid : lpqSparseCertificateCheck lpqK8Cert0109 = true := by
  decide +kernel

def lpqK8Cert0110 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 259,
  edges := [(0, 2), (1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0110_valid : lpqSparseCertificateCheck lpqK8Cert0110 = true := by
  decide +kernel

def lpqK8Cert0111 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 260,
  edges := [(0, 2), (1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 7), (1, 6), (2, 3)],
  weights := [49, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ))), (125, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0111_valid : lpqSparseCertificateCheck lpqK8Cert0111 = true := by
  decide +kernel

def lpqK8Cert0112 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 261,
  edges := [(0, 2), (1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 6)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0112_valid : lpqSparseCertificateCheck lpqK8Cert0112 = true := by
  decide +kernel

def lpqK8Cert0113 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 265,
  edges := [(0, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0113_valid : lpqSparseCertificateCheck lpqK8Cert0113 = true := by
  decide +kernel

def lpqK8Cert0114 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 268,
  edges := [(0, 6), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0114_valid : lpqSparseCertificateCheck lpqK8Cert0114 = true := by
  decide +kernel

def lpqK8Cert0115 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 269,
  edges := [(0, 5), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0115_valid : lpqSparseCertificateCheck lpqK8Cert0115 = true := by
  decide +kernel

def lpqK8Cert0116 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 270,
  edges := [(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 7), (1, 2), (1, 6), (2, 5), (3, 4)],
  weights := [49, 25, 49, 25, 25, 25],
  dualCuts := [(85, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0116_valid : lpqSparseCertificateCheck lpqK8Cert0116 = true := by
  decide +kernel

def lpqK8Cert0117 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 271,
  edges := [(0, 2), (1, 6), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 5), (0, 6), (1, 2), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(121, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0117_valid : lpqSparseCertificateCheck lpqK8Cert0117 = true := by
  decide +kernel

def lpqK8Cert0118 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 277,
  edges := [(0, 6), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0118_valid : lpqSparseCertificateCheck lpqK8Cert0118 = true := by
  decide +kernel

def lpqK8Cert0119 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 278,
  edges := [(0, 4), (1, 5), (2, 4), (2, 7), (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 5), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0119_valid : lpqSparseCertificateCheck lpqK8Cert0119 = true := by
  decide +kernel

end Erdos23
