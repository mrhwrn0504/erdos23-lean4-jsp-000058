module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3082,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1056_valid : lpqSparseCertificateCheck lpqOrder10Cert1056 = true := by
  decide +kernel

def lpqOrder10Cert1057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3083,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1057_valid : lpqSparseCertificateCheck lpqOrder10Cert1057 = true := by
  decide +kernel

def lpqOrder10Cert1058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3084,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1058_valid : lpqSparseCertificateCheck lpqOrder10Cert1058 = true := by
  decide +kernel

def lpqOrder10Cert1059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3089,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(2, 3), (4, 6), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1059_valid : lpqSparseCertificateCheck lpqOrder10Cert1059 = true := by
  decide +kernel

def lpqOrder10Cert1060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3091,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1060_valid : lpqSparseCertificateCheck lpqOrder10Cert1060 = true := by
  decide +kernel

def lpqOrder10Cert1061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3095,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1061_valid : lpqSparseCertificateCheck lpqOrder10Cert1061 = true := by
  decide +kernel

def lpqOrder10Cert1062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3096,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1062_valid : lpqSparseCertificateCheck lpqOrder10Cert1062 = true := by
  decide +kernel

def lpqOrder10Cert1063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3097,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1063_valid : lpqSparseCertificateCheck lpqOrder10Cert1063 = true := by
  decide +kernel

def lpqOrder10Cert1064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3098,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1064_valid : lpqSparseCertificateCheck lpqOrder10Cert1064 = true := by
  decide +kernel

def lpqOrder10Cert1065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3102,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1065_valid : lpqSparseCertificateCheck lpqOrder10Cert1065 = true := by
  decide +kernel

def lpqOrder10Cert1066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3105,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1066_valid : lpqSparseCertificateCheck lpqOrder10Cert1066 = true := by
  decide +kernel

def lpqOrder10Cert1067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3106,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1067_valid : lpqSparseCertificateCheck lpqOrder10Cert1067 = true := by
  decide +kernel

def lpqOrder10Cert1068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3107,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1068_valid : lpqSparseCertificateCheck lpqOrder10Cert1068 = true := by
  decide +kernel

def lpqOrder10Cert1069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3108,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1069_valid : lpqSparseCertificateCheck lpqOrder10Cert1069 = true := by
  decide +kernel

def lpqOrder10Cert1070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3109,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1070_valid : lpqSparseCertificateCheck lpqOrder10Cert1070 = true := by
  decide +kernel

def lpqOrder10Cert1071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3114,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1071_valid : lpqSparseCertificateCheck lpqOrder10Cert1071 = true := by
  decide +kernel

def lpqOrder10Cert1072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3115,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1072_valid : lpqSparseCertificateCheck lpqOrder10Cert1072 = true := by
  decide +kernel

def lpqOrder10Cert1073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3116,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1073_valid : lpqSparseCertificateCheck lpqOrder10Cert1073 = true := by
  decide +kernel

def lpqOrder10Cert1074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3117,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1074_valid : lpqSparseCertificateCheck lpqOrder10Cert1074 = true := by
  decide +kernel

def lpqOrder10Cert1075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3118,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1075_valid : lpqSparseCertificateCheck lpqOrder10Cert1075 = true := by
  decide +kernel

def lpqOrder10Cert1076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3119,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1076_valid : lpqSparseCertificateCheck lpqOrder10Cert1076 = true := by
  decide +kernel

def lpqOrder10Cert1077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3120,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1077_valid : lpqSparseCertificateCheck lpqOrder10Cert1077 = true := by
  decide +kernel

def lpqOrder10Cert1078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3125,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1078_valid : lpqSparseCertificateCheck lpqOrder10Cert1078 = true := by
  decide +kernel

def lpqOrder10Cert1079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3126,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1079_valid : lpqSparseCertificateCheck lpqOrder10Cert1079 = true := by
  decide +kernel

end Erdos23
