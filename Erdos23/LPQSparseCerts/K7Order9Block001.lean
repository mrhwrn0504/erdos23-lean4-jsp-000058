module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0024 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 122,
  edges := [(0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0024_valid : lpqSparseCertificateCheck lpqK7Order9Cert0024 = true := by
  decide +kernel

def lpqK7Order9Cert0025 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 127,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0025_valid : lpqSparseCertificateCheck lpqK7Order9Cert0025 = true := by
  decide +kernel

def lpqK7Order9Cert0026 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 132,
  edges := [(0, 3), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [(4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0026_valid : lpqSparseCertificateCheck lpqK7Order9Cert0026 = true := by
  decide +kernel

def lpqK7Order9Cert0027 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 133,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  demands := [(0, 6), (0, 7), (0, 8), (1, 2), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(226, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0027_valid : lpqSparseCertificateCheck lpqK7Order9Cert0027 = true := by
  decide +kernel

def lpqK7Order9Cert0028 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 134,
  edges := [(0, 5), (1, 4), (2, 3), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0028_valid : lpqSparseCertificateCheck lpqK7Order9Cert0028 = true := by
  decide +kernel

def lpqK7Order9Cert0029 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 135,
  edges := [(0, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [(0, 1), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0029_valid : lpqSparseCertificateCheck lpqK7Order9Cert0029 = true := by
  decide +kernel

def lpqK7Order9Cert0030 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 136,
  edges := [(0, 3), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0030_valid : lpqSparseCertificateCheck lpqK7Order9Cert0030 = true := by
  decide +kernel

def lpqK7Order9Cert0031 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 143,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3)],
  demands := [(0, 4), (0, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0031_valid : lpqSparseCertificateCheck lpqK7Order9Cert0031 = true := by
  decide +kernel

def lpqK7Order9Cert0032 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 147,
  edges := [(0, 1), (0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0032_valid : lpqSparseCertificateCheck lpqK7Order9Cert0032 = true := by
  decide +kernel

def lpqK7Order9Cert0033 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 158,
  edges := [(0, 3), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6)],
  demands := [(0, 1), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(193, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0033_valid : lpqSparseCertificateCheck lpqK7Order9Cert0033 = true := by
  decide +kernel

def lpqK7Order9Cert0034 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 160,
  edges := [(0, 3), (1, 2), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2), (1, 3), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0034_valid : lpqSparseCertificateCheck lpqK7Order9Cert0034 = true := by
  decide +kernel

def lpqK7Order9Cert0035 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 162,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0035_valid : lpqSparseCertificateCheck lpqK7Order9Cert0035 = true := by
  decide +kernel

def lpqK7Order9Cert0036 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 163,
  edges := [(0, 2), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (3, 4), (3, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0036_valid : lpqSparseCertificateCheck lpqK7Order9Cert0036 = true := by
  decide +kernel

def lpqK7Order9Cert0037 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 167,
  edges := [(0, 4), (1, 2), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0037_valid : lpqSparseCertificateCheck lpqK7Order9Cert0037 = true := by
  decide +kernel

def lpqK7Order9Cert0038 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 168,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0038_valid : lpqSparseCertificateCheck lpqK7Order9Cert0038 = true := by
  decide +kernel

def lpqK7Order9Cert0039 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 169,
  edges := [(0, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 1), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0039_valid : lpqSparseCertificateCheck lpqK7Order9Cert0039 = true := by
  decide +kernel

def lpqK7Order9Cert0040 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 170,
  edges := [(0, 3), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0040_valid : lpqSparseCertificateCheck lpqK7Order9Cert0040 = true := by
  decide +kernel

def lpqK7Order9Cert0041 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 180,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (1, 2), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0041_valid : lpqSparseCertificateCheck lpqK7Order9Cert0041 = true := by
  decide +kernel

def lpqK7Order9Cert0042 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 182,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (1, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0042_valid : lpqSparseCertificateCheck lpqK7Order9Cert0042 = true := by
  decide +kernel

def lpqK7Order9Cert0043 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 184,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0043_valid : lpqSparseCertificateCheck lpqK7Order9Cert0043 = true := by
  decide +kernel

def lpqK7Order9Cert0044 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 186,
  edges := [(0, 5), (1, 4), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0044_valid : lpqSparseCertificateCheck lpqK7Order9Cert0044 = true := by
  decide +kernel

def lpqK7Order9Cert0045 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 187,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0045_valid : lpqSparseCertificateCheck lpqK7Order9Cert0045 = true := by
  decide +kernel

def lpqK7Order9Cert0046 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 191,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0046_valid : lpqSparseCertificateCheck lpqK7Order9Cert0046 = true := by
  decide +kernel

def lpqK7Order9Cert0047 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 193,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0047_valid : lpqSparseCertificateCheck lpqK7Order9Cert0047 = true := by
  decide +kernel

end Erdos23
