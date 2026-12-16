module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0024 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 97,
  edges := [(0, 5), (1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0024_valid : lpqSparseCertificateCheck lpqK8Cert0024 = true := by
  decide +kernel

def lpqK8Cert0025 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 98,
  edges := [(0, 5), (1, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(38, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0025_valid : lpqSparseCertificateCheck lpqK8Cert0025 = true := by
  decide +kernel

def lpqK8Cert0026 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 99,
  edges := [(0, 4), (1, 6), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6), (1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0026_valid : lpqSparseCertificateCheck lpqK8Cert0026 = true := by
  decide +kernel

def lpqK8Cert0027 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 103,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7)],
  demands := [(0, 7), (1, 7), (2, 6), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0027_valid : lpqSparseCertificateCheck lpqK8Cert0027 = true := by
  decide +kernel

def lpqK8Cert0028 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 106,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0028_valid : lpqSparseCertificateCheck lpqK8Cert0028 = true := by
  decide +kernel

def lpqK8Cert0029 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 110,
  edges := [(0, 3), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6), (1, 2), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(123, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0029_valid : lpqSparseCertificateCheck lpqK8Cert0029 = true := by
  decide +kernel

def lpqK8Cert0030 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 112,
  edges := [(0, 2), (1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0030_valid : lpqSparseCertificateCheck lpqK8Cert0030 = true := by
  decide +kernel

def lpqK8Cert0031 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 114,
  edges := [(0, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0031_valid : lpqSparseCertificateCheck lpqK8Cert0031 = true := by
  decide +kernel

def lpqK8Cert0032 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 115,
  edges := [(0, 5), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0032_valid : lpqSparseCertificateCheck lpqK8Cert0032 = true := by
  decide +kernel

def lpqK8Cert0033 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 116,
  edges := [(0, 2), (1, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6), (1, 2)],
  weights := [25, 25],
  dualCuts := [(125, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0033_valid : lpqSparseCertificateCheck lpqK8Cert0033 = true := by
  decide +kernel

def lpqK8Cert0034 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 121,
  edges := [(0, 1), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0034_valid : lpqSparseCertificateCheck lpqK8Cert0034 = true := by
  decide +kernel

def lpqK8Cert0035 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 122,
  edges := [(0, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0035_valid : lpqSparseCertificateCheck lpqK8Cert0035 = true := by
  decide +kernel

def lpqK8Cert0036 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 128,
  edges := [(0, 7), (1, 7), (2, 7), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7)],
  demands := [(0, 3), (1, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(60, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0036_valid : lpqSparseCertificateCheck lpqK8Cert0036 = true := by
  decide +kernel

def lpqK8Cert0037 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 129,
  edges := [(0, 7), (1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0037_valid : lpqSparseCertificateCheck lpqK8Cert0037 = true := by
  decide +kernel

def lpqK8Cert0038 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 135,
  edges := [(0, 3), (1, 7), (2, 7), (3, 4), (4, 5), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 6), (1, 4), (2, 4), (3, 7)],
  weights := [49, 49, 25, 25, 25, 25],
  dualCuts := [(99, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0038_valid : lpqSparseCertificateCheck lpqK8Cert0038 = true := by
  decide +kernel

def lpqK8Cert0039 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 137,
  edges := [(0, 3), (1, 7), (2, 7), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0039_valid : lpqSparseCertificateCheck lpqK8Cert0039 = true := by
  decide +kernel

def lpqK8Cert0040 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 138,
  edges := [(0, 7), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 2), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0040_valid : lpqSparseCertificateCheck lpqK8Cert0040 = true := by
  decide +kernel

def lpqK8Cert0041 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 139,
  edges := [(0, 7), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0041_valid : lpqSparseCertificateCheck lpqK8Cert0041 = true := by
  decide +kernel

def lpqK8Cert0042 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 142,
  edges := [(0, 4), (1, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (38, ((25 : ℚ) / (2 : ℚ))), (119, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0042_valid : lpqSparseCertificateCheck lpqK8Cert0042 = true := by
  decide +kernel

def lpqK8Cert0043 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 145,
  edges := [(0, 4), (1, 6), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 6), (1, 4), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(103, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0043_valid : lpqSparseCertificateCheck lpqK8Cert0043 = true := by
  decide +kernel

def lpqK8Cert0044 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 146,
  edges := [(0, 5), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0044_valid : lpqSparseCertificateCheck lpqK8Cert0044 = true := by
  decide +kernel

def lpqK8Cert0045 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 150,
  edges := [(0, 4), (1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0045_valid : lpqSparseCertificateCheck lpqK8Cert0045 = true := by
  decide +kernel

def lpqK8Cert0046 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 152,
  edges := [(0, 7), (1, 7), (2, 3), (2, 5), (3, 6), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 2), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0046_valid : lpqSparseCertificateCheck lpqK8Cert0046 = true := by
  decide +kernel

def lpqK8Cert0047 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 153,
  edges := [(0, 7), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0047_valid : lpqSparseCertificateCheck lpqK8Cert0047 = true := by
  decide +kernel

end Erdos23
