module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5027,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2112_valid : lpqSparseCertificateCheck lpqOrder10Cert2112 = true := by
  decide +kernel

def lpqOrder10Cert2113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5028,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2113_valid : lpqSparseCertificateCheck lpqOrder10Cert2113 = true := by
  decide +kernel

def lpqOrder10Cert2114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5029,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2114_valid : lpqSparseCertificateCheck lpqOrder10Cert2114 = true := by
  decide +kernel

def lpqOrder10Cert2115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5030,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2115_valid : lpqSparseCertificateCheck lpqOrder10Cert2115 = true := by
  decide +kernel

def lpqOrder10Cert2116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5031,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2116_valid : lpqSparseCertificateCheck lpqOrder10Cert2116 = true := by
  decide +kernel

def lpqOrder10Cert2117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5032,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2117_valid : lpqSparseCertificateCheck lpqOrder10Cert2117 = true := by
  decide +kernel

def lpqOrder10Cert2118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5033,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2118_valid : lpqSparseCertificateCheck lpqOrder10Cert2118 = true := by
  decide +kernel

def lpqOrder10Cert2119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5034,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2119_valid : lpqSparseCertificateCheck lpqOrder10Cert2119 = true := by
  decide +kernel

def lpqOrder10Cert2120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5035,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2120_valid : lpqSparseCertificateCheck lpqOrder10Cert2120 = true := by
  decide +kernel

def lpqOrder10Cert2121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5036,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2121_valid : lpqSparseCertificateCheck lpqOrder10Cert2121 = true := by
  decide +kernel

def lpqOrder10Cert2122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5037,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2122_valid : lpqSparseCertificateCheck lpqOrder10Cert2122 = true := by
  decide +kernel

def lpqOrder10Cert2123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5038,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2123_valid : lpqSparseCertificateCheck lpqOrder10Cert2123 = true := by
  decide +kernel

def lpqOrder10Cert2124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5039,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2124_valid : lpqSparseCertificateCheck lpqOrder10Cert2124 = true := by
  decide +kernel

def lpqOrder10Cert2125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5040,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2125_valid : lpqSparseCertificateCheck lpqOrder10Cert2125 = true := by
  decide +kernel

def lpqOrder10Cert2126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5041,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2126_valid : lpqSparseCertificateCheck lpqOrder10Cert2126 = true := by
  decide +kernel

def lpqOrder10Cert2127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5042,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2127_valid : lpqSparseCertificateCheck lpqOrder10Cert2127 = true := by
  decide +kernel

def lpqOrder10Cert2128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5043,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2128_valid : lpqSparseCertificateCheck lpqOrder10Cert2128 = true := by
  decide +kernel

def lpqOrder10Cert2129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5044,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2129_valid : lpqSparseCertificateCheck lpqOrder10Cert2129 = true := by
  decide +kernel

def lpqOrder10Cert2130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5045,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2130_valid : lpqSparseCertificateCheck lpqOrder10Cert2130 = true := by
  decide +kernel

def lpqOrder10Cert2131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5046,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2131_valid : lpqSparseCertificateCheck lpqOrder10Cert2131 = true := by
  decide +kernel

def lpqOrder10Cert2132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5047,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2132_valid : lpqSparseCertificateCheck lpqOrder10Cert2132 = true := by
  decide +kernel

def lpqOrder10Cert2133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5048,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2133_valid : lpqSparseCertificateCheck lpqOrder10Cert2133 = true := by
  decide +kernel

def lpqOrder10Cert2134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5049,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2134_valid : lpqSparseCertificateCheck lpqOrder10Cert2134 = true := by
  decide +kernel

def lpqOrder10Cert2135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5050,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2135_valid : lpqSparseCertificateCheck lpqOrder10Cert2135 = true := by
  decide +kernel

end Erdos23
