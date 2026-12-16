module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 241,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0048_valid : lpqSparseCertificateCheck lpqOrder10Cert0048 = true := by
  decide +kernel

def lpqOrder10Cert0049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 248,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0049_valid : lpqSparseCertificateCheck lpqOrder10Cert0049 = true := by
  decide +kernel

def lpqOrder10Cert0050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 252,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0050_valid : lpqSparseCertificateCheck lpqOrder10Cert0050 = true := by
  decide +kernel

def lpqOrder10Cert0051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 261,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0051_valid : lpqSparseCertificateCheck lpqOrder10Cert0051 = true := by
  decide +kernel

def lpqOrder10Cert0052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 263,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0052_valid : lpqSparseCertificateCheck lpqOrder10Cert0052 = true := by
  decide +kernel

def lpqOrder10Cert0053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 265,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 4), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0053_valid : lpqSparseCertificateCheck lpqOrder10Cert0053 = true := by
  decide +kernel

def lpqOrder10Cert0054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 267,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0054_valid : lpqSparseCertificateCheck lpqOrder10Cert0054 = true := by
  decide +kernel

def lpqOrder10Cert0055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 271,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0055_valid : lpqSparseCertificateCheck lpqOrder10Cert0055 = true := by
  decide +kernel

def lpqOrder10Cert0056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 272,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0056_valid : lpqSparseCertificateCheck lpqOrder10Cert0056 = true := by
  decide +kernel

def lpqOrder10Cert0057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 273,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0057_valid : lpqSparseCertificateCheck lpqOrder10Cert0057 = true := by
  decide +kernel

def lpqOrder10Cert0058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 274,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0058_valid : lpqSparseCertificateCheck lpqOrder10Cert0058 = true := by
  decide +kernel

def lpqOrder10Cert0059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 284,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(439, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0059_valid : lpqSparseCertificateCheck lpqOrder10Cert0059 = true := by
  decide +kernel

def lpqOrder10Cert0060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 286,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0060_valid : lpqSparseCertificateCheck lpqOrder10Cert0060 = true := by
  decide +kernel

def lpqOrder10Cert0061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 288,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0061_valid : lpqSparseCertificateCheck lpqOrder10Cert0061 = true := by
  decide +kernel

def lpqOrder10Cert0062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 290,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0062_valid : lpqSparseCertificateCheck lpqOrder10Cert0062 = true := by
  decide +kernel

def lpqOrder10Cert0063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 291,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0063_valid : lpqSparseCertificateCheck lpqOrder10Cert0063 = true := by
  decide +kernel

def lpqOrder10Cert0064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 295,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (7, 9)],
  weights := [25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0064_valid : lpqSparseCertificateCheck lpqOrder10Cert0064 = true := by
  decide +kernel

def lpqOrder10Cert0065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 297,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0065_valid : lpqSparseCertificateCheck lpqOrder10Cert0065 = true := by
  decide +kernel

def lpqOrder10Cert0066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 298,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0066_valid : lpqSparseCertificateCheck lpqOrder10Cert0066 = true := by
  decide +kernel

def lpqOrder10Cert0067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 309,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0067_valid : lpqSparseCertificateCheck lpqOrder10Cert0067 = true := by
  decide +kernel

def lpqOrder10Cert0068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 310,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0068_valid : lpqSparseCertificateCheck lpqOrder10Cert0068 = true := by
  decide +kernel

def lpqOrder10Cert0069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 326,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (158, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0069_valid : lpqSparseCertificateCheck lpqOrder10Cert0069 = true := by
  decide +kernel

def lpqOrder10Cert0070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 327,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  demands := [(0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(289, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0070_valid : lpqSparseCertificateCheck lpqOrder10Cert0070 = true := by
  decide +kernel

def lpqOrder10Cert0071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 328,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  demands := [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0071_valid : lpqSparseCertificateCheck lpqOrder10Cert0071 = true := by
  decide +kernel

end Erdos23
