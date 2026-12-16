module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 329,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0072_valid : lpqSparseCertificateCheck lpqOrder10Cert0072 = true := by
  decide +kernel

def lpqOrder10Cert0073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 330,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0073_valid : lpqSparseCertificateCheck lpqOrder10Cert0073 = true := by
  decide +kernel

def lpqOrder10Cert0074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 335,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9), (8, 9)],
  demands := [(1, 6), (1, 8), (2, 7), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0074_valid : lpqSparseCertificateCheck lpqOrder10Cert0074 = true := by
  decide +kernel

def lpqOrder10Cert0075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 340,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9), (7, 8), (8, 9)],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0075_valid : lpqSparseCertificateCheck lpqOrder10Cert0075 = true := by
  decide +kernel

def lpqOrder10Cert0076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 353,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0076_valid : lpqSparseCertificateCheck lpqOrder10Cert0076 = true := by
  decide +kernel

def lpqOrder10Cert0077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 354,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0077_valid : lpqSparseCertificateCheck lpqOrder10Cert0077 = true := by
  decide +kernel

def lpqOrder10Cert0078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 355,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0078_valid : lpqSparseCertificateCheck lpqOrder10Cert0078 = true := by
  decide +kernel

def lpqOrder10Cert0079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 356,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0079_valid : lpqSparseCertificateCheck lpqOrder10Cert0079 = true := by
  decide +kernel

def lpqOrder10Cert0080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 357,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0080_valid : lpqSparseCertificateCheck lpqOrder10Cert0080 = true := by
  decide +kernel

def lpqOrder10Cert0081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 363,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0081_valid : lpqSparseCertificateCheck lpqOrder10Cert0081 = true := by
  decide +kernel

def lpqOrder10Cert0082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 365,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0082_valid : lpqSparseCertificateCheck lpqOrder10Cert0082 = true := by
  decide +kernel

def lpqOrder10Cert0083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 367,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0083_valid : lpqSparseCertificateCheck lpqOrder10Cert0083 = true := by
  decide +kernel

def lpqOrder10Cert0084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 384,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((49 : ℚ) / (2 : ℚ))), (69, ((1 : ℚ) / (2 : ℚ))), (132, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0084_valid : lpqSparseCertificateCheck lpqOrder10Cert0084 = true := by
  decide +kernel

def lpqOrder10Cert0085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 385,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0085_valid : lpqSparseCertificateCheck lpqOrder10Cert0085 = true := by
  decide +kernel

def lpqOrder10Cert0086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 386,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0086_valid : lpqSparseCertificateCheck lpqOrder10Cert0086 = true := by
  decide +kernel

def lpqOrder10Cert0087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 394,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0087_valid : lpqSparseCertificateCheck lpqOrder10Cert0087 = true := by
  decide +kernel

def lpqOrder10Cert0088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 395,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0088_valid : lpqSparseCertificateCheck lpqOrder10Cert0088 = true := by
  decide +kernel

def lpqOrder10Cert0089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 398,
  edges := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0089_valid : lpqSparseCertificateCheck lpqOrder10Cert0089 = true := by
  decide +kernel

def lpqOrder10Cert0090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 415,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (134, ((25 : ℚ) / (2 : ℚ))), (312, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0090_valid : lpqSparseCertificateCheck lpqOrder10Cert0090 = true := by
  decide +kernel

def lpqOrder10Cert0091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 416,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49, 49, 49, 25],
  dualCuts := [(313, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0091_valid : lpqSparseCertificateCheck lpqOrder10Cert0091 = true := by
  decide +kernel

def lpqOrder10Cert0092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 417,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0092_valid : lpqSparseCertificateCheck lpqOrder10Cert0092 = true := by
  decide +kernel

def lpqOrder10Cert0093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 418,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(4, ((1 : ℚ) / (2 : ℚ))), (314, ((49 : ℚ) / (2 : ℚ))), (446, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0093_valid : lpqSparseCertificateCheck lpqOrder10Cert0093 = true := by
  decide +kernel

def lpqOrder10Cert0094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 419,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (5, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0094_valid : lpqSparseCertificateCheck lpqOrder10Cert0094 = true := by
  decide +kernel

def lpqOrder10Cert0095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 420,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(313, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0095_valid : lpqSparseCertificateCheck lpqOrder10Cert0095 = true := by
  decide +kernel

end Erdos23
