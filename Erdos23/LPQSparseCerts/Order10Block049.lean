module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3336,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 49, 81, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((1 : ℚ) / (1 : ℚ))), (70, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((31 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1176_valid : lpqSparseCertificateCheck lpqOrder10Cert1176 = true := by
  decide +kernel

def lpqOrder10Cert1177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3337,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ))), (69, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1177_valid : lpqSparseCertificateCheck lpqOrder10Cert1177 = true := by
  decide +kernel

def lpqOrder10Cert1178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3338,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1178_valid : lpqSparseCertificateCheck lpqOrder10Cert1178 = true := by
  decide +kernel

def lpqOrder10Cert1179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3339,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1179_valid : lpqSparseCertificateCheck lpqOrder10Cert1179 = true := by
  decide +kernel

def lpqOrder10Cert1180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3340,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 49, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ))), (478, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1180_valid : lpqSparseCertificateCheck lpqOrder10Cert1180 = true := by
  decide +kernel

def lpqOrder10Cert1181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3341,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1181_valid : lpqSparseCertificateCheck lpqOrder10Cert1181 = true := by
  decide +kernel

def lpqOrder10Cert1182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3342,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1182_valid : lpqSparseCertificateCheck lpqOrder10Cert1182 = true := by
  decide +kernel

def lpqOrder10Cert1183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3343,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1183_valid : lpqSparseCertificateCheck lpqOrder10Cert1183 = true := by
  decide +kernel

def lpqOrder10Cert1184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3344,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (142, ((49 : ℚ) / (2 : ℚ))), (414, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1184_valid : lpqSparseCertificateCheck lpqOrder10Cert1184 = true := by
  decide +kernel

def lpqOrder10Cert1185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3350,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (5, 8), (7, 9)],
  demands := [(1, 4), (1, 5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1185_valid : lpqSparseCertificateCheck lpqOrder10Cert1185 = true := by
  decide +kernel

def lpqOrder10Cert1186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3351,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1186_valid : lpqSparseCertificateCheck lpqOrder10Cert1186 = true := by
  decide +kernel

def lpqOrder10Cert1187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3352,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (7, 9)],
  demands := [(1, 5), (2, 6), (2, 8), (3, 6), (3, 8), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1187_valid : lpqSparseCertificateCheck lpqOrder10Cert1187 = true := by
  decide +kernel

def lpqOrder10Cert1188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3353,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(1, 4), (1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1188_valid : lpqSparseCertificateCheck lpqOrder10Cert1188 = true := by
  decide +kernel

def lpqOrder10Cert1189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3354,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(0, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1189_valid : lpqSparseCertificateCheck lpqOrder10Cert1189 = true := by
  decide +kernel

def lpqOrder10Cert1190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3355,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1190_valid : lpqSparseCertificateCheck lpqOrder10Cert1190 = true := by
  decide +kernel

def lpqOrder10Cert1191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3359,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (142, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1191_valid : lpqSparseCertificateCheck lpqOrder10Cert1191 = true := by
  decide +kernel

def lpqOrder10Cert1192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3360,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1192_valid : lpqSparseCertificateCheck lpqOrder10Cert1192 = true := by
  decide +kernel

def lpqOrder10Cert1193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3361,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1193_valid : lpqSparseCertificateCheck lpqOrder10Cert1193 = true := by
  decide +kernel

def lpqOrder10Cert1194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3362,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1194_valid : lpqSparseCertificateCheck lpqOrder10Cert1194 = true := by
  decide +kernel

def lpqOrder10Cert1195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3363,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1195_valid : lpqSparseCertificateCheck lpqOrder10Cert1195 = true := by
  decide +kernel

def lpqOrder10Cert1196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3365,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1196_valid : lpqSparseCertificateCheck lpqOrder10Cert1196 = true := by
  decide +kernel

def lpqOrder10Cert1197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3366,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1197_valid : lpqSparseCertificateCheck lpqOrder10Cert1197 = true := by
  decide +kernel

def lpqOrder10Cert1198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3367,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1198_valid : lpqSparseCertificateCheck lpqOrder10Cert1198 = true := by
  decide +kernel

def lpqOrder10Cert1199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3368,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1199_valid : lpqSparseCertificateCheck lpqOrder10Cert1199 = true := by
  decide +kernel

end Erdos23
