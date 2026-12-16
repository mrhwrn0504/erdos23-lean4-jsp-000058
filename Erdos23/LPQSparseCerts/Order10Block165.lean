module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11619,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3960_valid : lpqSparseCertificateCheck lpqOrder10Cert3960 = true := by
  decide +kernel

def lpqOrder10Cert3961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11620,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3961_valid : lpqSparseCertificateCheck lpqOrder10Cert3961 = true := by
  decide +kernel

def lpqOrder10Cert3962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11639,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (5, 9)],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3962_valid : lpqSparseCertificateCheck lpqOrder10Cert3962 = true := by
  decide +kernel

def lpqOrder10Cert3963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11641,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3963_valid : lpqSparseCertificateCheck lpqOrder10Cert3963 = true := by
  decide +kernel

def lpqOrder10Cert3964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11656,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3964_valid : lpqSparseCertificateCheck lpqOrder10Cert3964 = true := by
  decide +kernel

def lpqOrder10Cert3965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11657,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3965_valid : lpqSparseCertificateCheck lpqOrder10Cert3965 = true := by
  decide +kernel

def lpqOrder10Cert3966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11658,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3966_valid : lpqSparseCertificateCheck lpqOrder10Cert3966 = true := by
  decide +kernel

def lpqOrder10Cert3967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11659,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3967_valid : lpqSparseCertificateCheck lpqOrder10Cert3967 = true := by
  decide +kernel

def lpqOrder10Cert3968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11660,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3968_valid : lpqSparseCertificateCheck lpqOrder10Cert3968 = true := by
  decide +kernel

def lpqOrder10Cert3969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11661,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3969_valid : lpqSparseCertificateCheck lpqOrder10Cert3969 = true := by
  decide +kernel

def lpqOrder10Cert3970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11671,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3970_valid : lpqSparseCertificateCheck lpqOrder10Cert3970 = true := by
  decide +kernel

def lpqOrder10Cert3971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11672,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3971_valid : lpqSparseCertificateCheck lpqOrder10Cert3971 = true := by
  decide +kernel

def lpqOrder10Cert3972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11673,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3972_valid : lpqSparseCertificateCheck lpqOrder10Cert3972 = true := by
  decide +kernel

def lpqOrder10Cert3973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11674,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3973_valid : lpqSparseCertificateCheck lpqOrder10Cert3973 = true := by
  decide +kernel

def lpqOrder10Cert3974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11675,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3974_valid : lpqSparseCertificateCheck lpqOrder10Cert3974 = true := by
  decide +kernel

def lpqOrder10Cert3975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11676,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3975_valid : lpqSparseCertificateCheck lpqOrder10Cert3975 = true := by
  decide +kernel

def lpqOrder10Cert3976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11677,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3976_valid : lpqSparseCertificateCheck lpqOrder10Cert3976 = true := by
  decide +kernel

def lpqOrder10Cert3977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11679,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3977_valid : lpqSparseCertificateCheck lpqOrder10Cert3977 = true := by
  decide +kernel

def lpqOrder10Cert3978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11682,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3978_valid : lpqSparseCertificateCheck lpqOrder10Cert3978 = true := by
  decide +kernel

def lpqOrder10Cert3979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11683,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3979_valid : lpqSparseCertificateCheck lpqOrder10Cert3979 = true := by
  decide +kernel

def lpqOrder10Cert3980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11684,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3980_valid : lpqSparseCertificateCheck lpqOrder10Cert3980 = true := by
  decide +kernel

def lpqOrder10Cert3981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11685,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3981_valid : lpqSparseCertificateCheck lpqOrder10Cert3981 = true := by
  decide +kernel

def lpqOrder10Cert3982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11686,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3982_valid : lpqSparseCertificateCheck lpqOrder10Cert3982 = true := by
  decide +kernel

def lpqOrder10Cert3983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11687,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3983_valid : lpqSparseCertificateCheck lpqOrder10Cert3983 = true := by
  decide +kernel

end Erdos23
