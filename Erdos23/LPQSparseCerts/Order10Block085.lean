module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4936,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2040_valid : lpqSparseCertificateCheck lpqOrder10Cert2040 = true := by
  decide +kernel

def lpqOrder10Cert2041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2041_valid : lpqSparseCertificateCheck lpqOrder10Cert2041 = true := by
  decide +kernel

def lpqOrder10Cert2042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4938,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2042_valid : lpqSparseCertificateCheck lpqOrder10Cert2042 = true := by
  decide +kernel

def lpqOrder10Cert2043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4939,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2043_valid : lpqSparseCertificateCheck lpqOrder10Cert2043 = true := by
  decide +kernel

def lpqOrder10Cert2044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4940,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2044_valid : lpqSparseCertificateCheck lpqOrder10Cert2044 = true := by
  decide +kernel

def lpqOrder10Cert2045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4941,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2045_valid : lpqSparseCertificateCheck lpqOrder10Cert2045 = true := by
  decide +kernel

def lpqOrder10Cert2046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4942,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2046_valid : lpqSparseCertificateCheck lpqOrder10Cert2046 = true := by
  decide +kernel

def lpqOrder10Cert2047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4943,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2047_valid : lpqSparseCertificateCheck lpqOrder10Cert2047 = true := by
  decide +kernel

def lpqOrder10Cert2048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4944,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2048_valid : lpqSparseCertificateCheck lpqOrder10Cert2048 = true := by
  decide +kernel

def lpqOrder10Cert2049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4945,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2049_valid : lpqSparseCertificateCheck lpqOrder10Cert2049 = true := by
  decide +kernel

def lpqOrder10Cert2050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4946,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2050_valid : lpqSparseCertificateCheck lpqOrder10Cert2050 = true := by
  decide +kernel

def lpqOrder10Cert2051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4947,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2051_valid : lpqSparseCertificateCheck lpqOrder10Cert2051 = true := by
  decide +kernel

def lpqOrder10Cert2052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4948,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2052_valid : lpqSparseCertificateCheck lpqOrder10Cert2052 = true := by
  decide +kernel

def lpqOrder10Cert2053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4949,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2053_valid : lpqSparseCertificateCheck lpqOrder10Cert2053 = true := by
  decide +kernel

def lpqOrder10Cert2054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4950,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2054_valid : lpqSparseCertificateCheck lpqOrder10Cert2054 = true := by
  decide +kernel

def lpqOrder10Cert2055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4951,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2055_valid : lpqSparseCertificateCheck lpqOrder10Cert2055 = true := by
  decide +kernel

def lpqOrder10Cert2056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4952,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2056_valid : lpqSparseCertificateCheck lpqOrder10Cert2056 = true := by
  decide +kernel

def lpqOrder10Cert2057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2057_valid : lpqSparseCertificateCheck lpqOrder10Cert2057 = true := by
  decide +kernel

def lpqOrder10Cert2058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4954,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2058_valid : lpqSparseCertificateCheck lpqOrder10Cert2058 = true := by
  decide +kernel

def lpqOrder10Cert2059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4955,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2059_valid : lpqSparseCertificateCheck lpqOrder10Cert2059 = true := by
  decide +kernel

def lpqOrder10Cert2060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4956,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2060_valid : lpqSparseCertificateCheck lpqOrder10Cert2060 = true := by
  decide +kernel

def lpqOrder10Cert2061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4957,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2061_valid : lpqSparseCertificateCheck lpqOrder10Cert2061 = true := by
  decide +kernel

def lpqOrder10Cert2062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4958,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2062_valid : lpqSparseCertificateCheck lpqOrder10Cert2062 = true := by
  decide +kernel

def lpqOrder10Cert2063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4959,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2063_valid : lpqSparseCertificateCheck lpqOrder10Cert2063 = true := by
  decide +kernel

end Erdos23
