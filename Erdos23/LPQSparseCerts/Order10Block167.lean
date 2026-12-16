module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert4008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11984,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4008_valid : lpqSparseCertificateCheck lpqOrder10Cert4008 = true := by
  decide +kernel

def lpqOrder10Cert4009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11990,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4009_valid : lpqSparseCertificateCheck lpqOrder10Cert4009 = true := by
  decide +kernel

def lpqOrder10Cert4010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12008,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4010_valid : lpqSparseCertificateCheck lpqOrder10Cert4010 = true := by
  decide +kernel

def lpqOrder10Cert4011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12011,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4011_valid : lpqSparseCertificateCheck lpqOrder10Cert4011 = true := by
  decide +kernel

def lpqOrder10Cert4012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12012,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4012_valid : lpqSparseCertificateCheck lpqOrder10Cert4012 = true := by
  decide +kernel

def lpqOrder10Cert4013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4013_valid : lpqSparseCertificateCheck lpqOrder10Cert4013 = true := by
  decide +kernel

def lpqOrder10Cert4014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12015,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4014_valid : lpqSparseCertificateCheck lpqOrder10Cert4014 = true := by
  decide +kernel

def lpqOrder10Cert4015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12022,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4015_valid : lpqSparseCertificateCheck lpqOrder10Cert4015 = true := by
  decide +kernel

def lpqOrder10Cert4016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12023,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4016_valid : lpqSparseCertificateCheck lpqOrder10Cert4016 = true := by
  decide +kernel

def lpqOrder10Cert4017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12028,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4017_valid : lpqSparseCertificateCheck lpqOrder10Cert4017 = true := by
  decide +kernel

def lpqOrder10Cert4018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12069,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4018_valid : lpqSparseCertificateCheck lpqOrder10Cert4018 = true := by
  decide +kernel

def lpqOrder10Cert4019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12119,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4019_valid : lpqSparseCertificateCheck lpqOrder10Cert4019 = true := by
  decide +kernel

def lpqOrder10Cert4020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12133,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((100 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4020_valid : lpqSparseCertificateCheck lpqOrder10Cert4020 = true := by
  decide +kernel

def lpqOrder10Cert4021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12135,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4021_valid : lpqSparseCertificateCheck lpqOrder10Cert4021 = true := by
  decide +kernel

def lpqOrder10Cert4022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12136,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4022_valid : lpqSparseCertificateCheck lpqOrder10Cert4022 = true := by
  decide +kernel

def lpqOrder10Cert4023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12137,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4023_valid : lpqSparseCertificateCheck lpqOrder10Cert4023 = true := by
  decide +kernel

def lpqOrder10Cert4024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12140,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4024_valid : lpqSparseCertificateCheck lpqOrder10Cert4024 = true := by
  decide +kernel

def lpqOrder10Cert4025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12144,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (5, 7), (5, 9)],
  demands := [(2, 5), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4025_valid : lpqSparseCertificateCheck lpqOrder10Cert4025 = true := by
  decide +kernel

def lpqOrder10Cert4026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12145,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4026_valid : lpqSparseCertificateCheck lpqOrder10Cert4026 = true := by
  decide +kernel

def lpqOrder10Cert4027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12146,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4027_valid : lpqSparseCertificateCheck lpqOrder10Cert4027 = true := by
  decide +kernel

def lpqOrder10Cert4028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12147,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4028_valid : lpqSparseCertificateCheck lpqOrder10Cert4028 = true := by
  decide +kernel

def lpqOrder10Cert4029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12148,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4029_valid : lpqSparseCertificateCheck lpqOrder10Cert4029 = true := by
  decide +kernel

def lpqOrder10Cert4030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12167,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4030_valid : lpqSparseCertificateCheck lpqOrder10Cert4030 = true := by
  decide +kernel

def lpqOrder10Cert4031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12168,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4031_valid : lpqSparseCertificateCheck lpqOrder10Cert4031 = true := by
  decide +kernel

end Erdos23
