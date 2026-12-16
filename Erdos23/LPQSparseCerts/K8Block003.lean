module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0072 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 193,
  edges := [(0, 1), (0, 5), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0072_valid : lpqSparseCertificateCheck lpqK8Cert0072 = true := by
  decide +kernel

def lpqK8Cert0073 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 195,
  edges := [(0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0073_valid : lpqSparseCertificateCheck lpqK8Cert0073 = true := by
  decide +kernel

def lpqK8Cert0074 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 198,
  edges := [(0, 5), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0074_valid : lpqSparseCertificateCheck lpqK8Cert0074 = true := by
  decide +kernel

def lpqK8Cert0075 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 202,
  edges := [(0, 7), (1, 7), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 2), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0075_valid : lpqSparseCertificateCheck lpqK8Cert0075 = true := by
  decide +kernel

def lpqK8Cert0076 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 203,
  edges := [(0, 7), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0076_valid : lpqSparseCertificateCheck lpqK8Cert0076 = true := by
  decide +kernel

def lpqK8Cert0077 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 204,
  edges := [(0, 4), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(118, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0077_valid : lpqSparseCertificateCheck lpqK8Cert0077 = true := by
  decide +kernel

def lpqK8Cert0078 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 206,
  edges := [(0, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0078_valid : lpqSparseCertificateCheck lpqK8Cert0078 = true := by
  decide +kernel

def lpqK8Cert0079 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 208,
  edges := [(0, 7), (1, 4), (1, 5), (2, 4), (2, 7), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0079_valid : lpqSparseCertificateCheck lpqK8Cert0079 = true := by
  decide +kernel

def lpqK8Cert0080 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 209,
  edges := [(0, 7), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0080_valid : lpqSparseCertificateCheck lpqK8Cert0080 = true := by
  decide +kernel

def lpqK8Cert0081 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 210,
  edges := [(0, 3), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (127, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0081_valid : lpqSparseCertificateCheck lpqK8Cert0081 = true := by
  decide +kernel

def lpqK8Cert0082 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 211,
  edges := [(0, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0082_valid : lpqSparseCertificateCheck lpqK8Cert0082 = true := by
  decide +kernel

def lpqK8Cert0083 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 212,
  edges := [(0, 5), (1, 5), (1, 6), (2, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0083_valid : lpqSparseCertificateCheck lpqK8Cert0083 = true := by
  decide +kernel

def lpqK8Cert0084 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 214,
  edges := [(0, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0084_valid : lpqSparseCertificateCheck lpqK8Cert0084 = true := by
  decide +kernel

def lpqK8Cert0085 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 215,
  edges := [(0, 7), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0085_valid : lpqSparseCertificateCheck lpqK8Cert0085 = true := by
  decide +kernel

def lpqK8Cert0086 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 216,
  edges := [(0, 6), (1, 3), (1, 7), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0086_valid : lpqSparseCertificateCheck lpqK8Cert0086 = true := by
  decide +kernel

def lpqK8Cert0087 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 217,
  edges := [(0, 4), (1, 4), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0087_valid : lpqSparseCertificateCheck lpqK8Cert0087 = true := by
  decide +kernel

def lpqK8Cert0088 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 218,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0088_valid : lpqSparseCertificateCheck lpqK8Cert0088 = true := by
  decide +kernel

def lpqK8Cert0089 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 219,
  edges := [(0, 4), (0, 7), (1, 4), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0089_valid : lpqSparseCertificateCheck lpqK8Cert0089 = true := by
  decide +kernel

def lpqK8Cert0090 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 220,
  edges := [(0, 3), (1, 6), (1, 7), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0090_valid : lpqSparseCertificateCheck lpqK8Cert0090 = true := by
  decide +kernel

def lpqK8Cert0091 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 221,
  edges := [(0, 4), (0, 6), (1, 4), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 5), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0091_valid : lpqSparseCertificateCheck lpqK8Cert0091 = true := by
  decide +kernel

def lpqK8Cert0092 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 222,
  edges := [(0, 3), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0092_valid : lpqSparseCertificateCheck lpqK8Cert0092 = true := by
  decide +kernel

def lpqK8Cert0093 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 223,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0093_valid : lpqSparseCertificateCheck lpqK8Cert0093 = true := by
  decide +kernel

def lpqK8Cert0094 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 225,
  edges := [(0, 7), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0094_valid : lpqSparseCertificateCheck lpqK8Cert0094 = true := by
  decide +kernel

def lpqK8Cert0095 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 226,
  edges := [(0, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0095_valid : lpqSparseCertificateCheck lpqK8Cert0095 = true := by
  decide +kernel

end Erdos23
