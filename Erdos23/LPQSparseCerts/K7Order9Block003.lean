module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0072 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 271,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6)],
  demands := [(2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0072_valid : lpqSparseCertificateCheck lpqK7Order9Cert0072 = true := by
  decide +kernel

def lpqK7Order9Cert0073 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 272,
  edges := [(0, 6), (1, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (210, ((25 : ℚ) / (2 : ℚ))), (255, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0073_valid : lpqSparseCertificateCheck lpqK7Order9Cert0073 = true := by
  decide +kernel

def lpqK7Order9Cert0074 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 273,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 7), (0, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(212, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0074_valid : lpqSparseCertificateCheck lpqK7Order9Cert0074 = true := by
  decide +kernel

def lpqK7Order9Cert0075 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 274,
  edges := [(0, 5), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0075_valid : lpqSparseCertificateCheck lpqK7Order9Cert0075 = true := by
  decide +kernel

def lpqK7Order9Cert0076 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 275,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (3, 5), (3, 6)],
  weights := [49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(243, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0076_valid : lpqSparseCertificateCheck lpqK7Order9Cert0076 = true := by
  decide +kernel

def lpqK7Order9Cert0077 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 276,
  edges := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0077_valid : lpqSparseCertificateCheck lpqK7Order9Cert0077 = true := by
  decide +kernel

def lpqK7Order9Cert0078 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 277,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(3, 5), (3, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0078_valid : lpqSparseCertificateCheck lpqK7Order9Cert0078 = true := by
  decide +kernel

def lpqK7Order9Cert0079 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 278,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0079_valid : lpqSparseCertificateCheck lpqK7Order9Cert0079 = true := by
  decide +kernel

def lpqK7Order9Cert0080 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 281,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0080_valid : lpqSparseCertificateCheck lpqK7Order9Cert0080 = true := by
  decide +kernel

def lpqK7Order9Cert0081 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 288,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0081_valid : lpqSparseCertificateCheck lpqK7Order9Cert0081 = true := by
  decide +kernel

def lpqK7Order9Cert0082 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 289,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0082_valid : lpqSparseCertificateCheck lpqK7Order9Cert0082 = true := by
  decide +kernel

def lpqK7Order9Cert0083 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 290,
  edges := [(0, 1), (0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0083_valid : lpqSparseCertificateCheck lpqK7Order9Cert0083 = true := by
  decide +kernel

def lpqK7Order9Cert0084 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 291,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0084_valid : lpqSparseCertificateCheck lpqK7Order9Cert0084 = true := by
  decide +kernel

def lpqK7Order9Cert0085 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 300,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (19, ((1 : ℚ) / (2 : ℚ))), (204, ((49 : ℚ) / (2 : ℚ))), (255, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0085_valid : lpqSparseCertificateCheck lpqK7Order9Cert0085 = true := by
  decide +kernel

def lpqK7Order9Cert0086 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 301,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 2), (1, 5), (1, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0086_valid : lpqSparseCertificateCheck lpqK7Order9Cert0086 = true := by
  decide +kernel

def lpqK7Order9Cert0087 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 303,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 7), (1, 8), (2, 3), (4, 5)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (21, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0087_valid : lpqSparseCertificateCheck lpqK7Order9Cert0087 = true := by
  decide +kernel

def lpqK7Order9Cert0088 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 304,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0088_valid : lpqSparseCertificateCheck lpqK7Order9Cert0088 = true := by
  decide +kernel

def lpqK7Order9Cert0089 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 306,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 4), (3, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4), (1, 2), (2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0089_valid : lpqSparseCertificateCheck lpqK7Order9Cert0089 = true := by
  decide +kernel

def lpqK7Order9Cert0090 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 307,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0090_valid : lpqSparseCertificateCheck lpqK7Order9Cert0090 = true := by
  decide +kernel

def lpqK7Order9Cert0091 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 309,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 2), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0091_valid : lpqSparseCertificateCheck lpqK7Order9Cert0091 = true := by
  decide +kernel

def lpqK7Order9Cert0092 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 310,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0092_valid : lpqSparseCertificateCheck lpqK7Order9Cert0092 = true := by
  decide +kernel

def lpqK7Order9Cert0093 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 311,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(226, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0093_valid : lpqSparseCertificateCheck lpqK7Order9Cert0093 = true := by
  decide +kernel

def lpqK7Order9Cert0094 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 316,
  edges := [(0, 6), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  demands := [(0, 7), (0, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(192, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0094_valid : lpqSparseCertificateCheck lpqK7Order9Cert0094 = true := by
  decide +kernel

def lpqK7Order9Cert0095 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 317,
  edges := [(0, 6), (1, 5), (2, 3), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0095_valid : lpqSparseCertificateCheck lpqK7Order9Cert0095 = true := by
  decide +kernel

end Erdos23
