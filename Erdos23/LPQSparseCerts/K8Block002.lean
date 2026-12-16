module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0048 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 154,
  edges := [(0, 5), (1, 5), (2, 6), (3, 4), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(110, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0048_valid : lpqSparseCertificateCheck lpqK8Cert0048 = true := by
  decide +kernel

def lpqK8Cert0049 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 156,
  edges := [(0, 6), (1, 6), (2, 3), (2, 4), (3, 7), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(78, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0049_valid : lpqSparseCertificateCheck lpqK8Cert0049 = true := by
  decide +kernel

def lpqK8Cert0050 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 159,
  edges := [(0, 5), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)],
  demands := [(0, 6), (1, 6), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(110, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0050_valid : lpqSparseCertificateCheck lpqK8Cert0050 = true := by
  decide +kernel

def lpqK8Cert0051 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 161,
  edges := [(0, 6), (1, 6), (2, 7), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 3), (1, 3)],
  weights := [25, 25],
  dualCuts := [(94, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0051_valid : lpqSparseCertificateCheck lpqK8Cert0051 = true := by
  decide +kernel

def lpqK8Cert0052 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 162,
  edges := [(0, 6), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0052_valid : lpqSparseCertificateCheck lpqK8Cert0052 = true := by
  decide +kernel

def lpqK8Cert0053 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 164,
  edges := [(0, 3), (1, 4), (2, 7), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 6), (1, 2), (1, 5), (3, 4)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((1 : ℚ) / (2 : ℚ))), (41, ((49 : ℚ) / (2 : ℚ))), (107, ((1 : ℚ) / (2 : ℚ))), (127, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0053_valid : lpqSparseCertificateCheck lpqK8Cert0053 = true := by
  decide +kernel

def lpqK8Cert0054 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 165,
  edges := [(0, 2), (1, 7), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 5), (0, 6), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(117, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0054_valid : lpqSparseCertificateCheck lpqK8Cert0054 = true := by
  decide +kernel

def lpqK8Cert0055 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 166,
  edges := [(0, 7), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0055_valid : lpqSparseCertificateCheck lpqK8Cert0055 = true := by
  decide +kernel

def lpqK8Cert0056 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 169,
  edges := [(0, 6), (1, 7), (2, 3), (2, 4), (3, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 4), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0056_valid : lpqSparseCertificateCheck lpqK8Cert0056 = true := by
  decide +kernel

def lpqK8Cert0057 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 170,
  edges := [(0, 5), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0057_valid : lpqSparseCertificateCheck lpqK8Cert0057 = true := by
  decide +kernel

def lpqK8Cert0058 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 172,
  edges := [(0, 2), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 3), (0, 4)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0058_valid : lpqSparseCertificateCheck lpqK8Cert0058 = true := by
  decide +kernel

def lpqK8Cert0059 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 173,
  edges := [(0, 7), (1, 2), (1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0059_valid : lpqSparseCertificateCheck lpqK8Cert0059 = true := by
  decide +kernel

def lpqK8Cert0060 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 174,
  edges := [(0, 7), (1, 2), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0060_valid : lpqSparseCertificateCheck lpqK8Cert0060 = true := by
  decide +kernel

def lpqK8Cert0061 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 175,
  edges := [(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 4), (1, 2)],
  weights := [25, 25, 25, 25],
  dualCuts := [(123, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0061_valid : lpqSparseCertificateCheck lpqK8Cert0061 = true := by
  decide +kernel

def lpqK8Cert0062 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 176,
  edges := [(0, 2), (1, 6), (2, 3), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 4), (0, 5), (1, 3), (2, 6)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(121, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0062_valid : lpqSparseCertificateCheck lpqK8Cert0062 = true := by
  decide +kernel

def lpqK8Cert0063 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 180,
  edges := [(0, 6), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0063_valid : lpqSparseCertificateCheck lpqK8Cert0063 = true := by
  decide +kernel

def lpqK8Cert0064 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 181,
  edges := [(0, 7), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0064_valid : lpqSparseCertificateCheck lpqK8Cert0064 = true := by
  decide +kernel

def lpqK8Cert0065 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 182,
  edges := [(0, 6), (1, 2), (1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0065_valid : lpqSparseCertificateCheck lpqK8Cert0065 = true := by
  decide +kernel

def lpqK8Cert0066 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 183,
  edges := [(0, 6), (1, 2), (1, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 3), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0066_valid : lpqSparseCertificateCheck lpqK8Cert0066 = true := by
  decide +kernel

def lpqK8Cert0067 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 188,
  edges := [(0, 1), (1, 2), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(124, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0067_valid : lpqSparseCertificateCheck lpqK8Cert0067 = true := by
  decide +kernel

def lpqK8Cert0068 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 189,
  edges := [(0, 1), (0, 2), (1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0068_valid : lpqSparseCertificateCheck lpqK8Cert0068 = true := by
  decide +kernel

def lpqK8Cert0069 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 190,
  edges := [(0, 5), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)],
  demands := [(0, 6), (1, 6)],
  weights := [25, 25],
  dualCuts := [(110, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0069_valid : lpqSparseCertificateCheck lpqK8Cert0069 = true := by
  decide +kernel

def lpqK8Cert0070 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 191,
  edges := [(0, 1), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 3), (0, 4)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0070_valid : lpqSparseCertificateCheck lpqK8Cert0070 = true := by
  decide +kernel

def lpqK8Cert0071 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 192,
  edges := [(0, 1), (0, 2), (1, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0071_valid : lpqSparseCertificateCheck lpqK8Cert0071 = true := by
  decide +kernel

end Erdos23
