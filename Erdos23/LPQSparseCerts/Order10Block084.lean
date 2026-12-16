module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4909,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2016_valid : lpqSparseCertificateCheck lpqOrder10Cert2016 = true := by
  decide +kernel

def lpqOrder10Cert2017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4910,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2017_valid : lpqSparseCertificateCheck lpqOrder10Cert2017 = true := by
  decide +kernel

def lpqOrder10Cert2018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4911,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2018_valid : lpqSparseCertificateCheck lpqOrder10Cert2018 = true := by
  decide +kernel

def lpqOrder10Cert2019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4912,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2019_valid : lpqSparseCertificateCheck lpqOrder10Cert2019 = true := by
  decide +kernel

def lpqOrder10Cert2020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4914,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2020_valid : lpqSparseCertificateCheck lpqOrder10Cert2020 = true := by
  decide +kernel

def lpqOrder10Cert2021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4915,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2021_valid : lpqSparseCertificateCheck lpqOrder10Cert2021 = true := by
  decide +kernel

def lpqOrder10Cert2022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4916,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2022_valid : lpqSparseCertificateCheck lpqOrder10Cert2022 = true := by
  decide +kernel

def lpqOrder10Cert2023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4917,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2023_valid : lpqSparseCertificateCheck lpqOrder10Cert2023 = true := by
  decide +kernel

def lpqOrder10Cert2024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4918,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2024_valid : lpqSparseCertificateCheck lpqOrder10Cert2024 = true := by
  decide +kernel

def lpqOrder10Cert2025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4919,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2025_valid : lpqSparseCertificateCheck lpqOrder10Cert2025 = true := by
  decide +kernel

def lpqOrder10Cert2026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4920,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2026_valid : lpqSparseCertificateCheck lpqOrder10Cert2026 = true := by
  decide +kernel

def lpqOrder10Cert2027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4921,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2027_valid : lpqSparseCertificateCheck lpqOrder10Cert2027 = true := by
  decide +kernel

def lpqOrder10Cert2028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4922,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2028_valid : lpqSparseCertificateCheck lpqOrder10Cert2028 = true := by
  decide +kernel

def lpqOrder10Cert2029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4924,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2029_valid : lpqSparseCertificateCheck lpqOrder10Cert2029 = true := by
  decide +kernel

def lpqOrder10Cert2030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4925,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2030_valid : lpqSparseCertificateCheck lpqOrder10Cert2030 = true := by
  decide +kernel

def lpqOrder10Cert2031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4926,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2031_valid : lpqSparseCertificateCheck lpqOrder10Cert2031 = true := by
  decide +kernel

def lpqOrder10Cert2032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4927,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2032_valid : lpqSparseCertificateCheck lpqOrder10Cert2032 = true := by
  decide +kernel

def lpqOrder10Cert2033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4928,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2033_valid : lpqSparseCertificateCheck lpqOrder10Cert2033 = true := by
  decide +kernel

def lpqOrder10Cert2034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4929,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2034_valid : lpqSparseCertificateCheck lpqOrder10Cert2034 = true := by
  decide +kernel

def lpqOrder10Cert2035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4930,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2035_valid : lpqSparseCertificateCheck lpqOrder10Cert2035 = true := by
  decide +kernel

def lpqOrder10Cert2036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4931,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2036_valid : lpqSparseCertificateCheck lpqOrder10Cert2036 = true := by
  decide +kernel

def lpqOrder10Cert2037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4932,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2037_valid : lpqSparseCertificateCheck lpqOrder10Cert2037 = true := by
  decide +kernel

def lpqOrder10Cert2038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4933,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2038_valid : lpqSparseCertificateCheck lpqOrder10Cert2038 = true := by
  decide +kernel

def lpqOrder10Cert2039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2039_valid : lpqSparseCertificateCheck lpqOrder10Cert2039 = true := by
  decide +kernel

end Erdos23
