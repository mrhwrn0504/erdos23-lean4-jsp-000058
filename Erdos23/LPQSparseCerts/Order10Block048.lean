module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3303,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1152_valid : lpqSparseCertificateCheck lpqOrder10Cert1152 = true := by
  decide +kernel

def lpqOrder10Cert1153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3304,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1153_valid : lpqSparseCertificateCheck lpqOrder10Cert1153 = true := by
  decide +kernel

def lpqOrder10Cert1154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3305,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1154_valid : lpqSparseCertificateCheck lpqOrder10Cert1154 = true := by
  decide +kernel

def lpqOrder10Cert1155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3306,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1155_valid : lpqSparseCertificateCheck lpqOrder10Cert1155 = true := by
  decide +kernel

def lpqOrder10Cert1156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3310,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1156_valid : lpqSparseCertificateCheck lpqOrder10Cert1156 = true := by
  decide +kernel

def lpqOrder10Cert1157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3311,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1157_valid : lpqSparseCertificateCheck lpqOrder10Cert1157 = true := by
  decide +kernel

def lpqOrder10Cert1158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3315,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 49, 25, 25, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (280, ((49 : ℚ) / (2 : ℚ))), (478, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((147 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1158_valid : lpqSparseCertificateCheck lpqOrder10Cert1158 = true := by
  decide +kernel

def lpqOrder10Cert1159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3316,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1159_valid : lpqSparseCertificateCheck lpqOrder10Cert1159 = true := by
  decide +kernel

def lpqOrder10Cert1160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3317,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1160_valid : lpqSparseCertificateCheck lpqOrder10Cert1160 = true := by
  decide +kernel

def lpqOrder10Cert1161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3318,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1161_valid : lpqSparseCertificateCheck lpqOrder10Cert1161 = true := by
  decide +kernel

def lpqOrder10Cert1162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3320,
  edges := [(0, 6), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 5), (3, 4), (3, 5), (3, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (152, ((49 : ℚ) / (2 : ℚ))), (478, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1162_valid : lpqSparseCertificateCheck lpqOrder10Cert1162 = true := by
  decide +kernel

def lpqOrder10Cert1163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3321,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 3), (1, 3), (3, 9), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1163_valid : lpqSparseCertificateCheck lpqOrder10Cert1163 = true := by
  decide +kernel

def lpqOrder10Cert1164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3322,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1164_valid : lpqSparseCertificateCheck lpqOrder10Cert1164 = true := by
  decide +kernel

def lpqOrder10Cert1165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3323,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1165_valid : lpqSparseCertificateCheck lpqOrder10Cert1165 = true := by
  decide +kernel

def lpqOrder10Cert1166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3324,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 2), (0, 3), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1166_valid : lpqSparseCertificateCheck lpqOrder10Cert1166 = true := by
  decide +kernel

def lpqOrder10Cert1167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3325,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ))), (304, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1167_valid : lpqSparseCertificateCheck lpqOrder10Cert1167 = true := by
  decide +kernel

def lpqOrder10Cert1168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3326,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 49, 49, 25, 25, 25, 49, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1168_valid : lpqSparseCertificateCheck lpqOrder10Cert1168 = true := by
  decide +kernel

def lpqOrder10Cert1169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3327,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1169_valid : lpqSparseCertificateCheck lpqOrder10Cert1169 = true := by
  decide +kernel

def lpqOrder10Cert1170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3328,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 2), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1170_valid : lpqSparseCertificateCheck lpqOrder10Cert1170 = true := by
  decide +kernel

def lpqOrder10Cert1171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3329,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1171_valid : lpqSparseCertificateCheck lpqOrder10Cert1171 = true := by
  decide +kernel

def lpqOrder10Cert1172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3330,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((24 : ℚ) / (1 : ℚ))), (342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1172_valid : lpqSparseCertificateCheck lpqOrder10Cert1172 = true := by
  decide +kernel

def lpqOrder10Cert1173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3331,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1173_valid : lpqSparseCertificateCheck lpqOrder10Cert1173 = true := by
  decide +kernel

def lpqOrder10Cert1174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3332,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(340, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1174_valid : lpqSparseCertificateCheck lpqOrder10Cert1174 = true := by
  decide +kernel

def lpqOrder10Cert1175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3333,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1175_valid : lpqSparseCertificateCheck lpqOrder10Cert1175 = true := by
  decide +kernel

end Erdos23
