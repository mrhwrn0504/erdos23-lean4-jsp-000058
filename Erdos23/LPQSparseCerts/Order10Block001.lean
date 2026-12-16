module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 118,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0024_valid : lpqSparseCertificateCheck lpqOrder10Cert0024 = true := by
  decide +kernel

def lpqOrder10Cert0025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 131,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0025_valid : lpqSparseCertificateCheck lpqOrder10Cert0025 = true := by
  decide +kernel

def lpqOrder10Cert0026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 132,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0026_valid : lpqSparseCertificateCheck lpqOrder10Cert0026 = true := by
  decide +kernel

def lpqOrder10Cert0027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 133,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0027_valid : lpqSparseCertificateCheck lpqOrder10Cert0027 = true := by
  decide +kernel

def lpqOrder10Cert0028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 162,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(130, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0028_valid : lpqSparseCertificateCheck lpqOrder10Cert0028 = true := by
  decide +kernel

def lpqOrder10Cert0029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 164,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0029_valid : lpqSparseCertificateCheck lpqOrder10Cert0029 = true := by
  decide +kernel

def lpqOrder10Cert0030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 171,
  edges := [(0, 7), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(1, 7), (2, 7)],
  weights := [25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0030_valid : lpqSparseCertificateCheck lpqOrder10Cert0030 = true := by
  decide +kernel

def lpqOrder10Cert0031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 182,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0031_valid : lpqSparseCertificateCheck lpqOrder10Cert0031 = true := by
  decide +kernel

def lpqOrder10Cert0032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 183,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0032_valid : lpqSparseCertificateCheck lpqOrder10Cert0032 = true := by
  decide +kernel

def lpqOrder10Cert0033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 184,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0033_valid : lpqSparseCertificateCheck lpqOrder10Cert0033 = true := by
  decide +kernel

def lpqOrder10Cert0034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 185,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0034_valid : lpqSparseCertificateCheck lpqOrder10Cert0034 = true := by
  decide +kernel

def lpqOrder10Cert0035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 186,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0035_valid : lpqSparseCertificateCheck lpqOrder10Cert0035 = true := by
  decide +kernel

def lpqOrder10Cert0036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 196,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 9), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0036_valid : lpqSparseCertificateCheck lpqOrder10Cert0036 = true := by
  decide +kernel

def lpqOrder10Cert0037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 199,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0037_valid : lpqSparseCertificateCheck lpqOrder10Cert0037 = true := by
  decide +kernel

def lpqOrder10Cert0038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 202,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0038_valid : lpqSparseCertificateCheck lpqOrder10Cert0038 = true := by
  decide +kernel

def lpqOrder10Cert0039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 221,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0039_valid : lpqSparseCertificateCheck lpqOrder10Cert0039 = true := by
  decide +kernel

def lpqOrder10Cert0040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 223,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0040_valid : lpqSparseCertificateCheck lpqOrder10Cert0040 = true := by
  decide +kernel

def lpqOrder10Cert0041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 225,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0041_valid : lpqSparseCertificateCheck lpqOrder10Cert0041 = true := by
  decide +kernel

def lpqOrder10Cert0042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 228,
  edges := [(0, 7), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(1, 7), (2, 7), (3, 7)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0042_valid : lpqSparseCertificateCheck lpqOrder10Cert0042 = true := by
  decide +kernel

def lpqOrder10Cert0043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 236,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0043_valid : lpqSparseCertificateCheck lpqOrder10Cert0043 = true := by
  decide +kernel

def lpqOrder10Cert0044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 237,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0044_valid : lpqSparseCertificateCheck lpqOrder10Cert0044 = true := by
  decide +kernel

def lpqOrder10Cert0045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 238,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0045_valid : lpqSparseCertificateCheck lpqOrder10Cert0045 = true := by
  decide +kernel

def lpqOrder10Cert0046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 239,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0046_valid : lpqSparseCertificateCheck lpqOrder10Cert0046 = true := by
  decide +kernel

def lpqOrder10Cert0047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 240,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0047_valid : lpqSparseCertificateCheck lpqOrder10Cert0047 = true := by
  decide +kernel

end Erdos23
