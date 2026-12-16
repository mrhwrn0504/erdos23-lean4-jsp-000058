module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11159,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3888_valid : lpqSparseCertificateCheck lpqOrder10Cert3888 = true := by
  decide +kernel

def lpqOrder10Cert3889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11160,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3889_valid : lpqSparseCertificateCheck lpqOrder10Cert3889 = true := by
  decide +kernel

def lpqOrder10Cert3890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11162,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3890_valid : lpqSparseCertificateCheck lpqOrder10Cert3890 = true := by
  decide +kernel

def lpqOrder10Cert3891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11165,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3891_valid : lpqSparseCertificateCheck lpqOrder10Cert3891 = true := by
  decide +kernel

def lpqOrder10Cert3892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11166,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3892_valid : lpqSparseCertificateCheck lpqOrder10Cert3892 = true := by
  decide +kernel

def lpqOrder10Cert3893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11167,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3893_valid : lpqSparseCertificateCheck lpqOrder10Cert3893 = true := by
  decide +kernel

def lpqOrder10Cert3894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11168,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3894_valid : lpqSparseCertificateCheck lpqOrder10Cert3894 = true := by
  decide +kernel

def lpqOrder10Cert3895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11169,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7)],
  demands := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3895_valid : lpqSparseCertificateCheck lpqOrder10Cert3895 = true := by
  decide +kernel

def lpqOrder10Cert3896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11179,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 3), (1, 2), (1, 3), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(166, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3896_valid : lpqSparseCertificateCheck lpqOrder10Cert3896 = true := by
  decide +kernel

def lpqOrder10Cert3897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11181,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 2), (2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3897_valid : lpqSparseCertificateCheck lpqOrder10Cert3897 = true := by
  decide +kernel

def lpqOrder10Cert3898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11182,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3898_valid : lpqSparseCertificateCheck lpqOrder10Cert3898 = true := by
  decide +kernel

def lpqOrder10Cert3899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11184,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3899_valid : lpqSparseCertificateCheck lpqOrder10Cert3899 = true := by
  decide +kernel

def lpqOrder10Cert3900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11185,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3900_valid : lpqSparseCertificateCheck lpqOrder10Cert3900 = true := by
  decide +kernel

def lpqOrder10Cert3901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11186,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3901_valid : lpqSparseCertificateCheck lpqOrder10Cert3901 = true := by
  decide +kernel

def lpqOrder10Cert3902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11187,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3902_valid : lpqSparseCertificateCheck lpqOrder10Cert3902 = true := by
  decide +kernel

def lpqOrder10Cert3903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11188,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(6, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3903_valid : lpqSparseCertificateCheck lpqOrder10Cert3903 = true := by
  decide +kernel

def lpqOrder10Cert3904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11189,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3904_valid : lpqSparseCertificateCheck lpqOrder10Cert3904 = true := by
  decide +kernel

def lpqOrder10Cert3905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11190,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3905_valid : lpqSparseCertificateCheck lpqOrder10Cert3905 = true := by
  decide +kernel

def lpqOrder10Cert3906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11191,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3906_valid : lpqSparseCertificateCheck lpqOrder10Cert3906 = true := by
  decide +kernel

def lpqOrder10Cert3907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11232,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3907_valid : lpqSparseCertificateCheck lpqOrder10Cert3907 = true := by
  decide +kernel

def lpqOrder10Cert3908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11235,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3908_valid : lpqSparseCertificateCheck lpqOrder10Cert3908 = true := by
  decide +kernel

def lpqOrder10Cert3909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11236,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3909_valid : lpqSparseCertificateCheck lpqOrder10Cert3909 = true := by
  decide +kernel

def lpqOrder10Cert3910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11237,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3910_valid : lpqSparseCertificateCheck lpqOrder10Cert3910 = true := by
  decide +kernel

def lpqOrder10Cert3911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11238,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3911_valid : lpqSparseCertificateCheck lpqOrder10Cert3911 = true := by
  decide +kernel

end Erdos23
