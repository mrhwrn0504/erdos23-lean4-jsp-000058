module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3181,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  demands := [(2, 8), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1104_valid : lpqSparseCertificateCheck lpqOrder10Cert1104 = true := by
  decide +kernel

def lpqOrder10Cert1105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3182,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1105_valid : lpqSparseCertificateCheck lpqOrder10Cert1105 = true := by
  decide +kernel

def lpqOrder10Cert1106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3199,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(274, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1106_valid : lpqSparseCertificateCheck lpqOrder10Cert1106 = true := by
  decide +kernel

def lpqOrder10Cert1107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3200,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1107_valid : lpqSparseCertificateCheck lpqOrder10Cert1107 = true := by
  decide +kernel

def lpqOrder10Cert1108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3201,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1108_valid : lpqSparseCertificateCheck lpqOrder10Cert1108 = true := by
  decide +kernel

def lpqOrder10Cert1109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3202,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1109_valid : lpqSparseCertificateCheck lpqOrder10Cert1109 = true := by
  decide +kernel

def lpqOrder10Cert1110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3203,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(262, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1110_valid : lpqSparseCertificateCheck lpqOrder10Cert1110 = true := by
  decide +kernel

def lpqOrder10Cert1111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3204,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1111_valid : lpqSparseCertificateCheck lpqOrder10Cert1111 = true := by
  decide +kernel

def lpqOrder10Cert1112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3205,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1112_valid : lpqSparseCertificateCheck lpqOrder10Cert1112 = true := by
  decide +kernel

def lpqOrder10Cert1113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3206,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1113_valid : lpqSparseCertificateCheck lpqOrder10Cert1113 = true := by
  decide +kernel

def lpqOrder10Cert1114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3210,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 5), (1, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 49, 25],
  dualCuts := [(140, ((24 : ℚ) / (1 : ℚ))), (272, ((24 : ℚ) / (1 : ℚ))), (338, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1114_valid : lpqSparseCertificateCheck lpqOrder10Cert1114 = true := by
  decide +kernel

def lpqOrder10Cert1115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3216,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 3), (0, 9), (1, 3), (1, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1115_valid : lpqSparseCertificateCheck lpqOrder10Cert1115 = true := by
  decide +kernel

def lpqOrder10Cert1116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3220,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (8, 9)],
  demands := [(0, 5), (1, 5), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1116_valid : lpqSparseCertificateCheck lpqOrder10Cert1116 = true := by
  decide +kernel

def lpqOrder10Cert1117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3222,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 3), (1, 3)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1117_valid : lpqSparseCertificateCheck lpqOrder10Cert1117 = true := by
  decide +kernel

def lpqOrder10Cert1118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3225,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1118_valid : lpqSparseCertificateCheck lpqOrder10Cert1118 = true := by
  decide +kernel

def lpqOrder10Cert1119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3226,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1119_valid : lpqSparseCertificateCheck lpqOrder10Cert1119 = true := by
  decide +kernel

def lpqOrder10Cert1120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3236,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1120_valid : lpqSparseCertificateCheck lpqOrder10Cert1120 = true := by
  decide +kernel

def lpqOrder10Cert1121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3238,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1121_valid : lpqSparseCertificateCheck lpqOrder10Cert1121 = true := by
  decide +kernel

def lpqOrder10Cert1122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3239,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1122_valid : lpqSparseCertificateCheck lpqOrder10Cert1122 = true := by
  decide +kernel

def lpqOrder10Cert1123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3241,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ))), (3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1123_valid : lpqSparseCertificateCheck lpqOrder10Cert1123 = true := by
  decide +kernel

def lpqOrder10Cert1124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3242,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1124_valid : lpqSparseCertificateCheck lpqOrder10Cert1124 = true := by
  decide +kernel

def lpqOrder10Cert1125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3243,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1125_valid : lpqSparseCertificateCheck lpqOrder10Cert1125 = true := by
  decide +kernel

def lpqOrder10Cert1126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3244,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1126_valid : lpqSparseCertificateCheck lpqOrder10Cert1126 = true := by
  decide +kernel

def lpqOrder10Cert1127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3245,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1127_valid : lpqSparseCertificateCheck lpqOrder10Cert1127 = true := by
  decide +kernel

end Erdos23
