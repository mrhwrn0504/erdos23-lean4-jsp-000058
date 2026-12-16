module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 421,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0096_valid : lpqSparseCertificateCheck lpqOrder10Cert0096 = true := by
  decide +kernel

def lpqOrder10Cert0097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 422,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 25],
  dualCuts := [(446, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0097_valid : lpqSparseCertificateCheck lpqOrder10Cert0097 = true := by
  decide +kernel

def lpqOrder10Cert0098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 423,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0098_valid : lpqSparseCertificateCheck lpqOrder10Cert0098 = true := by
  decide +kernel

def lpqOrder10Cert0099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 424,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0099_valid : lpqSparseCertificateCheck lpqOrder10Cert0099 = true := by
  decide +kernel

def lpqOrder10Cert0100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 425,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0100_valid : lpqSparseCertificateCheck lpqOrder10Cert0100 = true := by
  decide +kernel

def lpqOrder10Cert0101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 431,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 2), (1, 3), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0101_valid : lpqSparseCertificateCheck lpqOrder10Cert0101 = true := by
  decide +kernel

def lpqOrder10Cert0102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 436,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0102_valid : lpqSparseCertificateCheck lpqOrder10Cert0102 = true := by
  decide +kernel

def lpqOrder10Cert0103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 444,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0103_valid : lpqSparseCertificateCheck lpqOrder10Cert0103 = true := by
  decide +kernel

def lpqOrder10Cert0104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 445,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0104_valid : lpqSparseCertificateCheck lpqOrder10Cert0104 = true := by
  decide +kernel

def lpqOrder10Cert0105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 446,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0105_valid : lpqSparseCertificateCheck lpqOrder10Cert0105 = true := by
  decide +kernel

def lpqOrder10Cert0106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 447,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0106_valid : lpqSparseCertificateCheck lpqOrder10Cert0106 = true := by
  decide +kernel

def lpqOrder10Cert0107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 448,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0107_valid : lpqSparseCertificateCheck lpqOrder10Cert0107 = true := by
  decide +kernel

def lpqOrder10Cert0108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 449,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0108_valid : lpqSparseCertificateCheck lpqOrder10Cert0108 = true := by
  decide +kernel

def lpqOrder10Cert0109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 471,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0109_valid : lpqSparseCertificateCheck lpqOrder10Cert0109 = true := by
  decide +kernel

def lpqOrder10Cert0110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 472,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0110_valid : lpqSparseCertificateCheck lpqOrder10Cert0110 = true := by
  decide +kernel

def lpqOrder10Cert0111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 474,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0111_valid : lpqSparseCertificateCheck lpqOrder10Cert0111 = true := by
  decide +kernel

def lpqOrder10Cert0112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 475,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0112_valid : lpqSparseCertificateCheck lpqOrder10Cert0112 = true := by
  decide +kernel

def lpqOrder10Cert0113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 477,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0113_valid : lpqSparseCertificateCheck lpqOrder10Cert0113 = true := by
  decide +kernel

def lpqOrder10Cert0114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 478,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0114_valid : lpqSparseCertificateCheck lpqOrder10Cert0114 = true := by
  decide +kernel

def lpqOrder10Cert0115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 483,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0115_valid : lpqSparseCertificateCheck lpqOrder10Cert0115 = true := by
  decide +kernel

def lpqOrder10Cert0116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 484,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0116_valid : lpqSparseCertificateCheck lpqOrder10Cert0116 = true := by
  decide +kernel

def lpqOrder10Cert0117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 485,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0117_valid : lpqSparseCertificateCheck lpqOrder10Cert0117 = true := by
  decide +kernel

def lpqOrder10Cert0118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 487,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(1, 2), (1, 3), (1, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0118_valid : lpqSparseCertificateCheck lpqOrder10Cert0118 = true := by
  decide +kernel

def lpqOrder10Cert0119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 488,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0119_valid : lpqSparseCertificateCheck lpqOrder10Cert0119 = true := by
  decide +kernel

end Erdos23
