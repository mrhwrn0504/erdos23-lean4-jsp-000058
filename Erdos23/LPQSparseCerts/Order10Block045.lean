module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3127,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1080_valid : lpqSparseCertificateCheck lpqOrder10Cert1080 = true := by
  decide +kernel

def lpqOrder10Cert1081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3129,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1081_valid : lpqSparseCertificateCheck lpqOrder10Cert1081 = true := by
  decide +kernel

def lpqOrder10Cert1082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3130,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1082_valid : lpqSparseCertificateCheck lpqOrder10Cert1082 = true := by
  decide +kernel

def lpqOrder10Cert1083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3131,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1083_valid : lpqSparseCertificateCheck lpqOrder10Cert1083 = true := by
  decide +kernel

def lpqOrder10Cert1084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3132,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1084_valid : lpqSparseCertificateCheck lpqOrder10Cert1084 = true := by
  decide +kernel

def lpqOrder10Cert1085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3133,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1085_valid : lpqSparseCertificateCheck lpqOrder10Cert1085 = true := by
  decide +kernel

def lpqOrder10Cert1086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3134,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1086_valid : lpqSparseCertificateCheck lpqOrder10Cert1086 = true := by
  decide +kernel

def lpqOrder10Cert1087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3137,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1087_valid : lpqSparseCertificateCheck lpqOrder10Cert1087 = true := by
  decide +kernel

def lpqOrder10Cert1088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3138,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1088_valid : lpqSparseCertificateCheck lpqOrder10Cert1088 = true := by
  decide +kernel

def lpqOrder10Cert1089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3139,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1089_valid : lpqSparseCertificateCheck lpqOrder10Cert1089 = true := by
  decide +kernel

def lpqOrder10Cert1090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3140,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1090_valid : lpqSparseCertificateCheck lpqOrder10Cert1090 = true := by
  decide +kernel

def lpqOrder10Cert1091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3141,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1091_valid : lpqSparseCertificateCheck lpqOrder10Cert1091 = true := by
  decide +kernel

def lpqOrder10Cert1092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3142,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1092_valid : lpqSparseCertificateCheck lpqOrder10Cert1092 = true := by
  decide +kernel

def lpqOrder10Cert1093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3143,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1093_valid : lpqSparseCertificateCheck lpqOrder10Cert1093 = true := by
  decide +kernel

def lpqOrder10Cert1094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3144,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1094_valid : lpqSparseCertificateCheck lpqOrder10Cert1094 = true := by
  decide +kernel

def lpqOrder10Cert1095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3145,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1095_valid : lpqSparseCertificateCheck lpqOrder10Cert1095 = true := by
  decide +kernel

def lpqOrder10Cert1096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3146,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1096_valid : lpqSparseCertificateCheck lpqOrder10Cert1096 = true := by
  decide +kernel

def lpqOrder10Cert1097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3147,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1097_valid : lpqSparseCertificateCheck lpqOrder10Cert1097 = true := by
  decide +kernel

def lpqOrder10Cert1098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3152,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1098_valid : lpqSparseCertificateCheck lpqOrder10Cert1098 = true := by
  decide +kernel

def lpqOrder10Cert1099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3153,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1099_valid : lpqSparseCertificateCheck lpqOrder10Cert1099 = true := by
  decide +kernel

def lpqOrder10Cert1100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3154,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1100_valid : lpqSparseCertificateCheck lpqOrder10Cert1100 = true := by
  decide +kernel

def lpqOrder10Cert1101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3155,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1101_valid : lpqSparseCertificateCheck lpqOrder10Cert1101 = true := by
  decide +kernel

def lpqOrder10Cert1102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3156,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1102_valid : lpqSparseCertificateCheck lpqOrder10Cert1102 = true := by
  decide +kernel

def lpqOrder10Cert1103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3158,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1103_valid : lpqSparseCertificateCheck lpqOrder10Cert1103 = true := by
  decide +kernel

end Erdos23
