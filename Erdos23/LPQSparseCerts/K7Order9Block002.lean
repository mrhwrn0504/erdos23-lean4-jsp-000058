module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0048 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 194,
  edges := [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0048_valid : lpqSparseCertificateCheck lpqK7Order9Cert0048 = true := by
  decide +kernel

def lpqK7Order9Cert0049 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 202,
  edges := [(0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(241, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0049_valid : lpqSparseCertificateCheck lpqK7Order9Cert0049 = true := by
  decide +kernel

def lpqK7Order9Cert0050 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 203,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0050_valid : lpqSparseCertificateCheck lpqK7Order9Cert0050 = true := by
  decide +kernel

def lpqK7Order9Cert0051 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 213,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  demands := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (226, ((25 : ℚ) / (2 : ℚ))), (247, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0051_valid : lpqSparseCertificateCheck lpqK7Order9Cert0051 = true := by
  decide +kernel

def lpqK7Order9Cert0052 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 214,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4)],
  demands := [(0, 4), (0, 6), (0, 7), (0, 8), (1, 5), (2, 6), (2, 7), (2, 8)],
  weights := [25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(233, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0052_valid : lpqSparseCertificateCheck lpqK7Order9Cert0052 = true := by
  decide +kernel

def lpqK7Order9Cert0053 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 215,
  edges := [(0, 3), (1, 2), (1, 5), (2, 4), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0053_valid : lpqSparseCertificateCheck lpqK7Order9Cert0053 = true := by
  decide +kernel

def lpqK7Order9Cert0054 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 216,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (5, 6), (5, 7), (5, 8)],
  demands := [(2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(245, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0054_valid : lpqSparseCertificateCheck lpqK7Order9Cert0054 = true := by
  decide +kernel

def lpqK7Order9Cert0055 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 217,
  edges := [(0, 3), (0, 5), (1, 2), (1, 5), (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0055_valid : lpqSparseCertificateCheck lpqK7Order9Cert0055 = true := by
  decide +kernel

def lpqK7Order9Cert0056 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 220,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 1), (1, 2), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0056_valid : lpqSparseCertificateCheck lpqK7Order9Cert0056 = true := by
  decide +kernel

def lpqK7Order9Cert0057 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 224,
  edges := [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0057_valid : lpqSparseCertificateCheck lpqK7Order9Cert0057 = true := by
  decide +kernel

def lpqK7Order9Cert0058 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 231,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5)],
  demands := [(0, 6), (0, 7), (0, 8), (2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0058_valid : lpqSparseCertificateCheck lpqK7Order9Cert0058 = true := by
  decide +kernel

def lpqK7Order9Cert0059 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 232,
  edges := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0059_valid : lpqSparseCertificateCheck lpqK7Order9Cert0059 = true := by
  decide +kernel

def lpqK7Order9Cert0060 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 233,
  edges := [(0, 4), (0, 5), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [(0, 1), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0060_valid : lpqSparseCertificateCheck lpqK7Order9Cert0060 = true := by
  decide +kernel

def lpqK7Order9Cert0061 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 234,
  edges := [(0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(232, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0061_valid : lpqSparseCertificateCheck lpqK7Order9Cert0061 = true := by
  decide +kernel

def lpqK7Order9Cert0062 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 235,
  edges := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0062_valid : lpqSparseCertificateCheck lpqK7Order9Cert0062 = true := by
  decide +kernel

def lpqK7Order9Cert0063 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 239,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  demands := [(0, 1), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0063_valid : lpqSparseCertificateCheck lpqK7Order9Cert0063 = true := by
  decide +kernel

def lpqK7Order9Cert0064 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 241,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0064_valid : lpqSparseCertificateCheck lpqK7Order9Cert0064 = true := by
  decide +kernel

def lpqK7Order9Cert0065 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 252,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (4, 5)],
  weights := [49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (237, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0065_valid : lpqSparseCertificateCheck lpqK7Order9Cert0065 = true := by
  decide +kernel

def lpqK7Order9Cert0066 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 253,
  edges := [(0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3), (1, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0066_valid : lpqSparseCertificateCheck lpqK7Order9Cert0066 = true := by
  decide +kernel

def lpqK7Order9Cert0067 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 254,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0067_valid : lpqSparseCertificateCheck lpqK7Order9Cert0067 = true := by
  decide +kernel

def lpqK7Order9Cert0068 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 259,
  edges := [(0, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 5), (0, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(249, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0068_valid : lpqSparseCertificateCheck lpqK7Order9Cert0068 = true := by
  decide +kernel

def lpqK7Order9Cert0069 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 260,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0069_valid : lpqSparseCertificateCheck lpqK7Order9Cert0069 = true := by
  decide +kernel

def lpqK7Order9Cert0070 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 262,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0070_valid : lpqSparseCertificateCheck lpqK7Order9Cert0070 = true := by
  decide +kernel

def lpqK7Order9Cert0071 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 270,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4)],
  demands := [(0, 1), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49],
  dualCuts := [(53, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0071_valid : lpqSparseCertificateCheck lpqK7Order9Cert0071 = true := by
  decide +kernel

end Erdos23
