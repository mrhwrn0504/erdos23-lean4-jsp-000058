module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9176,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3096_valid : lpqSparseCertificateCheck lpqOrder10Cert3096 = true := by
  decide +kernel

def lpqOrder10Cert3097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9177,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3097_valid : lpqSparseCertificateCheck lpqOrder10Cert3097 = true := by
  decide +kernel

def lpqOrder10Cert3098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9180,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3098_valid : lpqSparseCertificateCheck lpqOrder10Cert3098 = true := by
  decide +kernel

def lpqOrder10Cert3099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9233,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3099_valid : lpqSparseCertificateCheck lpqOrder10Cert3099 = true := by
  decide +kernel

def lpqOrder10Cert3100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9234,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3100_valid : lpqSparseCertificateCheck lpqOrder10Cert3100 = true := by
  decide +kernel

def lpqOrder10Cert3101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9235,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3101_valid : lpqSparseCertificateCheck lpqOrder10Cert3101 = true := by
  decide +kernel

def lpqOrder10Cert3102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9239,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3102_valid : lpqSparseCertificateCheck lpqOrder10Cert3102 = true := by
  decide +kernel

def lpqOrder10Cert3103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9240,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (3, 9), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3103_valid : lpqSparseCertificateCheck lpqOrder10Cert3103 = true := by
  decide +kernel

def lpqOrder10Cert3104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9241,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3104_valid : lpqSparseCertificateCheck lpqOrder10Cert3104 = true := by
  decide +kernel

def lpqOrder10Cert3105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3105_valid : lpqSparseCertificateCheck lpqOrder10Cert3105 = true := by
  decide +kernel

def lpqOrder10Cert3106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9243,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3106_valid : lpqSparseCertificateCheck lpqOrder10Cert3106 = true := by
  decide +kernel

def lpqOrder10Cert3107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9248,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3107_valid : lpqSparseCertificateCheck lpqOrder10Cert3107 = true := by
  decide +kernel

def lpqOrder10Cert3108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9249,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3108_valid : lpqSparseCertificateCheck lpqOrder10Cert3108 = true := by
  decide +kernel

def lpqOrder10Cert3109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9250,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3109_valid : lpqSparseCertificateCheck lpqOrder10Cert3109 = true := by
  decide +kernel

def lpqOrder10Cert3110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9251,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3110_valid : lpqSparseCertificateCheck lpqOrder10Cert3110 = true := by
  decide +kernel

def lpqOrder10Cert3111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9252,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3111_valid : lpqSparseCertificateCheck lpqOrder10Cert3111 = true := by
  decide +kernel

def lpqOrder10Cert3112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9255,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3112_valid : lpqSparseCertificateCheck lpqOrder10Cert3112 = true := by
  decide +kernel

def lpqOrder10Cert3113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9256,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3113_valid : lpqSparseCertificateCheck lpqOrder10Cert3113 = true := by
  decide +kernel

def lpqOrder10Cert3114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9257,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3114_valid : lpqSparseCertificateCheck lpqOrder10Cert3114 = true := by
  decide +kernel

def lpqOrder10Cert3115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9258,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3115_valid : lpqSparseCertificateCheck lpqOrder10Cert3115 = true := by
  decide +kernel

def lpqOrder10Cert3116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9259,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3116_valid : lpqSparseCertificateCheck lpqOrder10Cert3116 = true := by
  decide +kernel

def lpqOrder10Cert3117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9264,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3117_valid : lpqSparseCertificateCheck lpqOrder10Cert3117 = true := by
  decide +kernel

def lpqOrder10Cert3118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9266,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3118_valid : lpqSparseCertificateCheck lpqOrder10Cert3118 = true := by
  decide +kernel

def lpqOrder10Cert3119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9268,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3119_valid : lpqSparseCertificateCheck lpqOrder10Cert3119 = true := by
  decide +kernel

end Erdos23
