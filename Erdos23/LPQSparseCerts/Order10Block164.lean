module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11380,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3936_valid : lpqSparseCertificateCheck lpqOrder10Cert3936 = true := by
  decide +kernel

def lpqOrder10Cert3937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11381,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3937_valid : lpqSparseCertificateCheck lpqOrder10Cert3937 = true := by
  decide +kernel

def lpqOrder10Cert3938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11382,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3938_valid : lpqSparseCertificateCheck lpqOrder10Cert3938 = true := by
  decide +kernel

def lpqOrder10Cert3939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11408,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3939_valid : lpqSparseCertificateCheck lpqOrder10Cert3939 = true := by
  decide +kernel

def lpqOrder10Cert3940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11411,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3940_valid : lpqSparseCertificateCheck lpqOrder10Cert3940 = true := by
  decide +kernel

def lpqOrder10Cert3941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11461,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3941_valid : lpqSparseCertificateCheck lpqOrder10Cert3941 = true := by
  decide +kernel

def lpqOrder10Cert3942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11462,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3942_valid : lpqSparseCertificateCheck lpqOrder10Cert3942 = true := by
  decide +kernel

def lpqOrder10Cert3943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11559,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3943_valid : lpqSparseCertificateCheck lpqOrder10Cert3943 = true := by
  decide +kernel

def lpqOrder10Cert3944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11561,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3944_valid : lpqSparseCertificateCheck lpqOrder10Cert3944 = true := by
  decide +kernel

def lpqOrder10Cert3945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11562,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3945_valid : lpqSparseCertificateCheck lpqOrder10Cert3945 = true := by
  decide +kernel

def lpqOrder10Cert3946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11563,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3946_valid : lpqSparseCertificateCheck lpqOrder10Cert3946 = true := by
  decide +kernel

def lpqOrder10Cert3947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11564,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3947_valid : lpqSparseCertificateCheck lpqOrder10Cert3947 = true := by
  decide +kernel

def lpqOrder10Cert3948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11591,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3948_valid : lpqSparseCertificateCheck lpqOrder10Cert3948 = true := by
  decide +kernel

def lpqOrder10Cert3949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11592,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3949_valid : lpqSparseCertificateCheck lpqOrder10Cert3949 = true := by
  decide +kernel

def lpqOrder10Cert3950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11601,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3950_valid : lpqSparseCertificateCheck lpqOrder10Cert3950 = true := by
  decide +kernel

def lpqOrder10Cert3951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11603,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3951_valid : lpqSparseCertificateCheck lpqOrder10Cert3951 = true := by
  decide +kernel

def lpqOrder10Cert3952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11604,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3952_valid : lpqSparseCertificateCheck lpqOrder10Cert3952 = true := by
  decide +kernel

def lpqOrder10Cert3953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11605,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3953_valid : lpqSparseCertificateCheck lpqOrder10Cert3953 = true := by
  decide +kernel

def lpqOrder10Cert3954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11606,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3954_valid : lpqSparseCertificateCheck lpqOrder10Cert3954 = true := by
  decide +kernel

def lpqOrder10Cert3955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11611,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3955_valid : lpqSparseCertificateCheck lpqOrder10Cert3955 = true := by
  decide +kernel

def lpqOrder10Cert3956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11612,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3956_valid : lpqSparseCertificateCheck lpqOrder10Cert3956 = true := by
  decide +kernel

def lpqOrder10Cert3957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3957_valid : lpqSparseCertificateCheck lpqOrder10Cert3957 = true := by
  decide +kernel

def lpqOrder10Cert3958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11617,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3958_valid : lpqSparseCertificateCheck lpqOrder10Cert3958 = true := by
  decide +kernel

def lpqOrder10Cert3959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11618,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3959_valid : lpqSparseCertificateCheck lpqOrder10Cert3959 = true := by
  decide +kernel

end Erdos23
