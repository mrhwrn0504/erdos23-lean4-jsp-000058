module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4851,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1968_valid : lpqSparseCertificateCheck lpqOrder10Cert1968 = true := by
  decide +kernel

def lpqOrder10Cert1969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4852,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1969_valid : lpqSparseCertificateCheck lpqOrder10Cert1969 = true := by
  decide +kernel

def lpqOrder10Cert1970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4853,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 7)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (88, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1970_valid : lpqSparseCertificateCheck lpqOrder10Cert1970 = true := by
  decide +kernel

def lpqOrder10Cert1971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4854,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1971_valid : lpqSparseCertificateCheck lpqOrder10Cert1971 = true := by
  decide +kernel

def lpqOrder10Cert1972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4855,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1972_valid : lpqSparseCertificateCheck lpqOrder10Cert1972 = true := by
  decide +kernel

def lpqOrder10Cert1973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4856,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1973_valid : lpqSparseCertificateCheck lpqOrder10Cert1973 = true := by
  decide +kernel

def lpqOrder10Cert1974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 4), (1, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1974_valid : lpqSparseCertificateCheck lpqOrder10Cert1974 = true := by
  decide +kernel

def lpqOrder10Cert1975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1975_valid : lpqSparseCertificateCheck lpqOrder10Cert1975 = true := by
  decide +kernel

def lpqOrder10Cert1976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4859,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1976_valid : lpqSparseCertificateCheck lpqOrder10Cert1976 = true := by
  decide +kernel

def lpqOrder10Cert1977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4860,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (6, 7), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1977_valid : lpqSparseCertificateCheck lpqOrder10Cert1977 = true := by
  decide +kernel

def lpqOrder10Cert1978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4861,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1978_valid : lpqSparseCertificateCheck lpqOrder10Cert1978 = true := by
  decide +kernel

def lpqOrder10Cert1979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4862,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1979_valid : lpqSparseCertificateCheck lpqOrder10Cert1979 = true := by
  decide +kernel

def lpqOrder10Cert1980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4863,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1980_valid : lpqSparseCertificateCheck lpqOrder10Cert1980 = true := by
  decide +kernel

def lpqOrder10Cert1981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4864,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1981_valid : lpqSparseCertificateCheck lpqOrder10Cert1981 = true := by
  decide +kernel

def lpqOrder10Cert1982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4865,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(410, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1982_valid : lpqSparseCertificateCheck lpqOrder10Cert1982 = true := by
  decide +kernel

def lpqOrder10Cert1983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4866,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1983_valid : lpqSparseCertificateCheck lpqOrder10Cert1983 = true := by
  decide +kernel

def lpqOrder10Cert1984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4867,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1984_valid : lpqSparseCertificateCheck lpqOrder10Cert1984 = true := by
  decide +kernel

def lpqOrder10Cert1985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4871,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1985_valid : lpqSparseCertificateCheck lpqOrder10Cert1985 = true := by
  decide +kernel

def lpqOrder10Cert1986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4872,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1986_valid : lpqSparseCertificateCheck lpqOrder10Cert1986 = true := by
  decide +kernel

def lpqOrder10Cert1987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4873,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1987_valid : lpqSparseCertificateCheck lpqOrder10Cert1987 = true := by
  decide +kernel

def lpqOrder10Cert1988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4874,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1988_valid : lpqSparseCertificateCheck lpqOrder10Cert1988 = true := by
  decide +kernel

def lpqOrder10Cert1989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4875,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1989_valid : lpqSparseCertificateCheck lpqOrder10Cert1989 = true := by
  decide +kernel

def lpqOrder10Cert1990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4876,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1990_valid : lpqSparseCertificateCheck lpqOrder10Cert1990 = true := by
  decide +kernel

def lpqOrder10Cert1991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4877,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1991_valid : lpqSparseCertificateCheck lpqOrder10Cert1991 = true := by
  decide +kernel

end Erdos23
