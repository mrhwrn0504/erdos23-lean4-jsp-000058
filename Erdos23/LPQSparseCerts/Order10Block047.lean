module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3249,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (2, 9), (3, 7), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25, 49],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ))), (445, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1128_valid : lpqSparseCertificateCheck lpqOrder10Cert1128 = true := by
  decide +kernel

def lpqOrder10Cert1129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3250,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1129_valid : lpqSparseCertificateCheck lpqOrder10Cert1129 = true := by
  decide +kernel

def lpqOrder10Cert1130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3255,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(2, 3), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(282, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1130_valid : lpqSparseCertificateCheck lpqOrder10Cert1130 = true := by
  decide +kernel

def lpqOrder10Cert1131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3256,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1131_valid : lpqSparseCertificateCheck lpqOrder10Cert1131 = true := by
  decide +kernel

def lpqOrder10Cert1132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3257,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1132_valid : lpqSparseCertificateCheck lpqOrder10Cert1132 = true := by
  decide +kernel

def lpqOrder10Cert1133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3259,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1133_valid : lpqSparseCertificateCheck lpqOrder10Cert1133 = true := by
  decide +kernel

def lpqOrder10Cert1134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3261,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 7), (2, 6), (3, 6), (4, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1134_valid : lpqSparseCertificateCheck lpqOrder10Cert1134 = true := by
  decide +kernel

def lpqOrder10Cert1135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3263,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1135_valid : lpqSparseCertificateCheck lpqOrder10Cert1135 = true := by
  decide +kernel

def lpqOrder10Cert1136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3270,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (1, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1136_valid : lpqSparseCertificateCheck lpqOrder10Cert1136 = true := by
  decide +kernel

def lpqOrder10Cert1137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3271,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4), (2, 5), (3, 4), (4, 5), (6, 7), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(309, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1137_valid : lpqSparseCertificateCheck lpqOrder10Cert1137 = true := by
  decide +kernel

def lpqOrder10Cert1138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3272,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 4), (2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(202, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1138_valid : lpqSparseCertificateCheck lpqOrder10Cert1138 = true := by
  decide +kernel

def lpqOrder10Cert1139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3273,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1139_valid : lpqSparseCertificateCheck lpqOrder10Cert1139 = true := by
  decide +kernel

def lpqOrder10Cert1140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3274,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1140_valid : lpqSparseCertificateCheck lpqOrder10Cert1140 = true := by
  decide +kernel

def lpqOrder10Cert1141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3275,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (37, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1141_valid : lpqSparseCertificateCheck lpqOrder10Cert1141 = true := by
  decide +kernel

def lpqOrder10Cert1142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3276,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1142_valid : lpqSparseCertificateCheck lpqOrder10Cert1142 = true := by
  decide +kernel

def lpqOrder10Cert1143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3277,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1143_valid : lpqSparseCertificateCheck lpqOrder10Cert1143 = true := by
  decide +kernel

def lpqOrder10Cert1144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3278,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 2), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1144_valid : lpqSparseCertificateCheck lpqOrder10Cert1144 = true := by
  decide +kernel

def lpqOrder10Cert1145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3279,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1145_valid : lpqSparseCertificateCheck lpqOrder10Cert1145 = true := by
  decide +kernel

def lpqOrder10Cert1146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3280,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1146_valid : lpqSparseCertificateCheck lpqOrder10Cert1146 = true := by
  decide +kernel

def lpqOrder10Cert1147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3291,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (205, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1147_valid : lpqSparseCertificateCheck lpqOrder10Cert1147 = true := by
  decide +kernel

def lpqOrder10Cert1148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3299,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1148_valid : lpqSparseCertificateCheck lpqOrder10Cert1148 = true := by
  decide +kernel

def lpqOrder10Cert1149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3300,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1149_valid : lpqSparseCertificateCheck lpqOrder10Cert1149 = true := by
  decide +kernel

def lpqOrder10Cert1150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3301,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1150_valid : lpqSparseCertificateCheck lpqOrder10Cert1150 = true := by
  decide +kernel

def lpqOrder10Cert1151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3302,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1151_valid : lpqSparseCertificateCheck lpqOrder10Cert1151 = true := by
  decide +kernel

end Erdos23
