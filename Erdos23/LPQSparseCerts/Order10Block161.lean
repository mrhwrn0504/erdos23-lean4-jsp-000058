module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11013,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8)],
  demands := [(0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3864_valid : lpqSparseCertificateCheck lpqOrder10Cert3864 = true := by
  decide +kernel

def lpqOrder10Cert3865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11020,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3865_valid : lpqSparseCertificateCheck lpqOrder10Cert3865 = true := by
  decide +kernel

def lpqOrder10Cert3866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11021,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3866_valid : lpqSparseCertificateCheck lpqOrder10Cert3866 = true := by
  decide +kernel

def lpqOrder10Cert3867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11022,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3867_valid : lpqSparseCertificateCheck lpqOrder10Cert3867 = true := by
  decide +kernel

def lpqOrder10Cert3868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11023,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3868_valid : lpqSparseCertificateCheck lpqOrder10Cert3868 = true := by
  decide +kernel

def lpqOrder10Cert3869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11026,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3869_valid : lpqSparseCertificateCheck lpqOrder10Cert3869 = true := by
  decide +kernel

def lpqOrder10Cert3870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11067,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (5, 9)],
  demands := [(0, 5), (1, 4), (2, 4), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(435, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3870_valid : lpqSparseCertificateCheck lpqOrder10Cert3870 = true := by
  decide +kernel

def lpqOrder10Cert3871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11069,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3871_valid : lpqSparseCertificateCheck lpqOrder10Cert3871 = true := by
  decide +kernel

def lpqOrder10Cert3872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11070,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3872_valid : lpqSparseCertificateCheck lpqOrder10Cert3872 = true := by
  decide +kernel

def lpqOrder10Cert3873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11075,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3873_valid : lpqSparseCertificateCheck lpqOrder10Cert3873 = true := by
  decide +kernel

def lpqOrder10Cert3874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11076,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3874_valid : lpqSparseCertificateCheck lpqOrder10Cert3874 = true := by
  decide +kernel

def lpqOrder10Cert3875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11077,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3875_valid : lpqSparseCertificateCheck lpqOrder10Cert3875 = true := by
  decide +kernel

def lpqOrder10Cert3876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11078,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3876_valid : lpqSparseCertificateCheck lpqOrder10Cert3876 = true := by
  decide +kernel

def lpqOrder10Cert3877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11094,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3877_valid : lpqSparseCertificateCheck lpqOrder10Cert3877 = true := by
  decide +kernel

def lpqOrder10Cert3878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11095,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3878_valid : lpqSparseCertificateCheck lpqOrder10Cert3878 = true := by
  decide +kernel

def lpqOrder10Cert3879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11132,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 2), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3879_valid : lpqSparseCertificateCheck lpqOrder10Cert3879 = true := by
  decide +kernel

def lpqOrder10Cert3880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11133,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3880_valid : lpqSparseCertificateCheck lpqOrder10Cert3880 = true := by
  decide +kernel

def lpqOrder10Cert3881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11134,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(1, 2), (2, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3881_valid : lpqSparseCertificateCheck lpqOrder10Cert3881 = true := by
  decide +kernel

def lpqOrder10Cert3882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11135,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3882_valid : lpqSparseCertificateCheck lpqOrder10Cert3882 = true := by
  decide +kernel

def lpqOrder10Cert3883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11136,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3883_valid : lpqSparseCertificateCheck lpqOrder10Cert3883 = true := by
  decide +kernel

def lpqOrder10Cert3884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11137,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3884_valid : lpqSparseCertificateCheck lpqOrder10Cert3884 = true := by
  decide +kernel

def lpqOrder10Cert3885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11138,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3885_valid : lpqSparseCertificateCheck lpqOrder10Cert3885 = true := by
  decide +kernel

def lpqOrder10Cert3886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11139,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3886_valid : lpqSparseCertificateCheck lpqOrder10Cert3886 = true := by
  decide +kernel

def lpqOrder10Cert3887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11156,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3887_valid : lpqSparseCertificateCheck lpqOrder10Cert3887 = true := by
  decide +kernel

end Erdos23
